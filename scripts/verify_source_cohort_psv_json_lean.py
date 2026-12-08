#!/usr/bin/env python3
"""Five-stage end-to-end mechanical read-and-check verifier for ext/D201 (answering 01-3, 03-1, 03-2, 12-3, 10-3 & extending 07-3; total = 580 checks):
  Stage 0b (01-3 Independent Upstream Source Totals: 14 checks): queries live
      cBioPortal /api/studies/<id> allSampleCount (--live-source-api) AND verifies
      against a SHA-256-sealed receipt snapshot across 12 TCGA/cBioPortal cohorts
      (379, 182, 200, 672, 25775, 25040, 500, 570, plus Wave 52: TGCT 149, PCPG 178,
      ACC 92, MESO 87) plus Riihimaki 2018 PMC6246954 MD5 and merged #142 K562 (244).
  Stage 0a (12-3 Cohort Filters & Complete-Patient Counts: 32 checks): mechanically
      rebuilds and verifies complete-patient / entity counts and declared inclusion
      filters directly from committed PSV & JSON rows on origin/main across Wave 49,
      Wave 50, Wave 51, and Wave 52 (D183-D188, D190-D192, D194-D196).
  Stage 1 (10-3 PSV -> JSON: 106 checks): 48 D178-D184 + 18 Wave 50 (D186-D188) +
      20 Wave 51 (D190-D192) + 20 Wave 52 (D194-D196) mechanical PSV->JSON recomputations.
  Stage 2 (07-3 / 10-3 JSON -> Lean: 428 checks): M54 (47) + M55 (83) + M56 (81) +
      M57 (62) + M58 (67) + M59 (88) = 428 literal checks plus exhaustive
      single-occurrence rogue-literal check across M59 (SocrateAI/NullShareGatingAndWave52Bounds.lean).
  Stage 3 (Negative Sensitivity: 4/4 mutations): --override-source, --override-psv,
      and mutated M59 .lean (including single-occurrence literal mutation) trigger exit 1.

Usage:
    python3 -B -P verify_source_cohort_psv_json_lean.py \
        --repo /path/to/repo \
        --m59-lean /path/to/SocrateAI/NullShareGatingAndWave52Bounds.lean \
        [--m58-lean /path/to/SocrateAI/SourceTotalAndWave51Bounds.lean] \
        [--live-source-api] \
        [--override-source STUDY_ID=INT_COUNT] \
        [--override-psv D195=/path/to/mutated.psv] \
        [--git-ref origin/main] [--out-json /path/to/audit.json]
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import urllib.request
import math
import re
import statistics
import subprocess
import tempfile
import sys
from pathlib import Path


def strip_comments(src: str) -> str:
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--.*", "", src)
    return src


def extract_theorem_statements(src: str) -> dict[str, str]:
    clean = strip_comments(src)
    out: dict[str, str] = {}
    pat = re.compile(r"(?m)^\s*(?:private\s+)?theorem\s+([\w.']+)(.*?):=\s*(?:by\b|⟨)", re.S)
    for m in pat.finditer(clean):
        out[m.group(1)] = m.group(2)
    return out


def parse_lean_literal_value(lit_expr: str) -> Fraction:
    s = lit_expr.strip()
    neg = False
    if s.startswith("-(") and s.endswith(")"):
        neg = True
        s = s[2:-1].strip()
    elif s.startswith("-"):
        neg = True
        s = s[1:].strip()
    m_rat = re.fullmatch(r"\(?\s*\(\s*(\d+)\s*:\s*ℝ\s*\)\s*/\s*(\d+)\s*\)?", s)
    if m_rat:
        val = Fraction(int(m_rat.group(1)), int(m_rat.group(2)))
        return -val if neg else val
    m_nat = re.fullmatch(r"\(?\s*(\d+)\s*(?::\s*[ℕℝ])?\s*\)?", s)
    if m_nat:
        val = Fraction(int(m_nat.group(1)), 1)
        return -val if neg else val
    raise ValueError(f"Unsupported Lean literal expression: {lit_expr!r}")


def traverse_json(obj, path: list):
    cur = obj
    for key in path:
        if isinstance(key, tuple) and key[0] == "find":
            _, field, target = key
            matches = [item for item in cur if item.get(field) == target]
            if len(matches) != 1:
                raise KeyError(f"Expected 1 match for {field}={target}, found {len(matches)}")
            cur = matches[0]
        else:
            cur = cur[key]
    return cur


def parse_psv_rows(psv_text: str) -> list[dict[str, str]]:
    lines = [l for l in psv_text.splitlines() if l.strip()]
    hdr = lines[0].split("|")
    rows = []
    for l in lines[1:]:
        parts = l.split("|")
        rows.append(dict(zip(hdr, parts)))
    return rows


def exact_wilcoxon_two_sided_pure(diffs: list[float]) -> float:
    nz = [d for d in diffs if abs(d) > 1e-15]
    n = len(nz)
    if n == 0:
        return 1.0
    abs_vals = [abs(x) for x in nz]
    order = sorted(range(n), key=lambda i: abs_vals[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and abs(abs_vals[order[j + 1]] - abs_vals[order[i]]) <= 1e-15:
            j += 1
        avg = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    tot_r = sum(ranks)
    w_plus = sum(ranks[idx] for idx in range(n) if nz[idx] > 0)
    w_stat = min(w_plus, tot_r - w_plus)
    total = 1 << n
    extreme = 0
    for mask in range(total):
        s_plus = 0.0
        for idx in range(n):
            if (mask >> idx) & 1:
                s_plus += ranks[idx]
        if min(s_plus, tot_r - s_plus) <= w_stat + 1e-12:
            extreme += 1
    return extreme / total


def run_stage1_psv_to_json(load_json, load_psv) -> dict:
    """Stage 1 (10-3): Mechanically recompute JSON values directly from raw PSV rows."""
    checks = []

    def rec(cid, pkg, psv_path, jpath, metric_label, recomputed_val, json_val, tol=1e-7):
        r_f = float(recomputed_val)
        j_f = float(json_val)
        diff = abs(r_f - j_f)
        checks.append({
            "check_id": cid,
            "stage": "stage1_psv_to_json",
            "merged_package": pkg,
            "psv_path": psv_path,
            "json_path": jpath,
            "metric_label": metric_label,
            "psv_recomputed": r_f,
            "json_value": j_f,
            "abs_diff": diff,
            "tol": tol,
            "matched": bool(diff <= tol),
        })

    # --- D178 ---
    p178 = "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology_summary.psv"
    j178 = "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json"
    r178 = parse_psv_rows(load_psv("D178", p178))
    o178 = load_json(j178)
    coh178 = [r for r in r178 if r["record_type"] == "partA_cptac_buffering_cohort"]
    rec("S1_01", "D178", p178, j178, "buffering_4cohort_total_complex_obs",
        sum(int(r["n_units"]) for r in coh178),
        o178["part_a_cptac_5cohort_close_05_3"]["buffering_4cohort_pooled"]["total_complex_obs"], 0.0)
    rec("S1_02", "D178", p178, j178, "buffering_4cohort_mean_of_means",
        statistics.mean(float(r["metric_1"]) for r in coh178),
        o178["part_a_cptac_5cohort_close_05_3"]["buffering_4cohort_pooled"]["cohort_mean_of_means"], 1e-7)
    ribo178 = [r for r in r178 if r["record_type"] == "partB_cesc_gene" and r["group_or_contrast"] == "Ribosome_RPL_RPS"]
    ribo178_dk = [float(r["metric_3"]) for r in ribo178]
    rec("S1_03", "D178", p178, j178, "cesc_test1_n_genes",
        len(ribo178), o178["part_b_fresh_cesc_topology_05_2"]["test1_ribosome_curvature"]["n_genes"], 0.0)
    rec("S1_04", "D178", p178, j178, "cesc_test1_n_positive",
        sum(1 for x in ribo178_dk if x > 0), o178["part_b_fresh_cesc_topology_05_2"]["test1_ribosome_curvature"]["n_positive"], 0.0)
    obs_dk178 = statistics.mean(ribo178_dk)
    rec("S1_05", "D178", p178, j178, "cesc_test1_mean_delta_kappa",
        obs_dk178, o178["part_b_fresh_cesc_topology_05_2"]["test1_ribosome_curvature"]["mean_delta_kappa"], 1e-7)
    t1d178 = [float(r["metric_1"]) for r in r178 if r["record_type"] == "partB_test1_matched_null_draw"]
    rec("S1_06", "D178", p178, j178, "cesc_test1_null_mean_delta_kappa",
        statistics.mean(t1d178), o178["part_b_fresh_cesc_topology_05_2"]["test1_ribosome_curvature"]["null_mean_delta_kappa"], 1e-7)
    rec("S1_07", "D178", p178, j178, "cesc_test1_empirical_p_upper",
        (sum(1 for x in t1d178 if x >= obs_dk178) + 1) / (len(t1d178) + 1),
        o178["part_b_fresh_cesc_topology_05_2"]["test1_ribosome_curvature"]["empirical_p_upper"], 1e-12)
    t2d178 = [float(r["metric_1"]) for r in r178 if r["record_type"] == "partB_test2_matched_null_draw"]
    rec("S1_08", "D178", p178, j178, "cesc_test2_null_mean_rho",
        statistics.mean(t2d178), o178["part_b_fresh_cesc_topology_05_2"]["test2_epigenetic_silencing"]["null_mean_rho_meth_mrna"], 1e-7)

    # --- D179 ---
    p179 = "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology_summary.psv"
    j179 = "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json"
    r179 = parse_psv_rows(load_psv("D179", p179))
    o179 = load_json(j179)
    for idx_m, mname in enumerate(("M2_RNA32_Only", "M1_Meth32_Only", "M0_CNA32_Only"), 9):
        vals = [float(r["metric_1"]) for r in r179 if r["record_type"] == "partA_observed_target_model" and r["model_or_contrast"] == mname]
        rec(f"S1_{idx_m:02d}", "D179", p179, j179, f"kirp_pooled_{mname}_mean_rho",
            statistics.mean(vals), o179["part_a_oos_ablation"]["pooled_models"][mname]["mean_rho"], 1e-7)
    c1n179 = [float(r["metric_1"]) for r in r179 if r["record_type"] == "partA_pooled_contrast_null_draw" and r["model_or_contrast"] == "C1_Rev_RNA_over_Meth"]
    c1_obs179 = o179["part_a_oos_ablation"]["pooled_contrasts_family6"][0]["mean_delta_rho"]
    rec("S1_12", "D179", p179, j179, "kirp_C1_null_mean_delta",
        statistics.mean(c1n179), o179["part_a_oos_ablation"]["pooled_contrasts_family6"][0]["null_mean_delta"], 1e-7)
    rec("S1_13", "D179", p179, j179, "kirp_C1_empirical_p",
        (sum(1 for x in c1n179 if x >= c1_obs179) + 1) / (len(c1n179) + 1),
        o179["part_a_oos_ablation"]["pooled_contrasts_family6"][0]["empirical_p"], 1e-12)
    chr179 = [r for r in r179 if r["record_type"] == "partB_kirp_gene_topology" and r["model_or_contrast"] in ("Chr7_Hallmark", "Chr17_Hallmark")]
    rec("S1_14", "D179", p179, j179, "kirp_chr7_17_n_genes",
        len(chr179), o179["part_b_chr7_chr17_topology"]["n_chr7_chr17_genes"], 0.0)
    rec("S1_15", "D179", p179, j179, "kirp_chr7_17_mean_delta_kappa",
        statistics.mean(float(r["metric_3"]) for r in chr179), o179["part_b_chr7_chr17_topology"]["mean_delta_kappa"], 1e-7)
    tn179 = [float(r["metric_1"]) for r in r179 if r["record_type"] == "partB_topology_null_draw"]
    rec("S1_16", "D179", p179, j179, "kirp_partB_unstruct_null_mean",
        statistics.mean(tn179), o179["part_b_chr7_chr17_topology"]["null_mean_delta_kappa"], 1e-7)

    # --- D180 ---
    p180 = "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature_summary.psv"
    j180 = "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json"
    r180 = parse_psv_rows(load_psv("D180", p180))
    o180 = load_json(j180)
    for idx_m, mname in enumerate(("M2_RNA32_Only", "M1_Meth32_Only", "M0_CNA32_Only"), 17):
        vals = [float(r["value_primary"]) for r in r180 if r["row_type"] == "sarc_target_model" and r["metric_name"] == mname]
        jval = traverse_json(o180, ["part_a_fresh_sarc_multimodal_oos", "pooled_model_null_summary", ("find", "model", mname), "obs_pooled_mean_rho"])
        rec(f"S1_{idx_m:02d}", "D180", p180, j180, f"sarc_pooled_{mname}_mean_rho", statistics.mean(vals), jval, 1e-7)
    c1n180 = [float(r["value_primary"]) for r in r180 if r["row_type"] == "sarc_pooled_null_contrast_draw" and r["metric_name"] == "M3_Iso-M0_CNA"]
    rec("S1_20", "D180", p180, j180, "sarc_C1_M3_Iso-M0_CNA_null_mean",
        statistics.mean(c1n180), o180["part_a_fresh_sarc_multimodal_oos"]["pooled_contrasts_reverse_first_02_1"][0]["null_mean_delta_rho"], 1e-7)
    cna_p180 = [float(r["value_primary"]) for r in r180 if r["row_type"] == "sarc_partb_boundary_perm_draw" and r["entity"] == "G_CNA"]
    rec("S1_21", "D180", p180, j180, "sarc_G_CNA_null_min_delta_kappa",
        min(cna_p180), o180["part_b_patient_graph_boundary_curvature_05_2"]["graphs"]["G_CNA"]["null_min_delta_kappa"], 1e-7)
    rec("S1_22", "D180", p180, j180, "sarc_G_CNA_null_mean_delta_kappa",
        statistics.mean(cna_p180), o180["part_b_patient_graph_boundary_curvature_05_2"]["graphs"]["G_CNA"]["null_mean_delta_kappa"], 1e-7)
    mrna_p180 = [float(r["value_primary"]) for r in r180 if r["row_type"] == "sarc_partb_boundary_perm_draw" and r["entity"] == "G_mRNA"]
    mrna_obs180 = o180["part_b_patient_graph_boundary_curvature_05_2"]["graphs"]["G_mRNA"]["delta_kappa_boundary"]
    rec("S1_23", "D180", p180, j180, "sarc_G_mRNA_empirical_p_lower",
        (sum(1 for x in mrna_p180 if x <= mrna_obs180) + 1) / (len(mrna_p180) + 1),
        o180["part_b_patient_graph_boundary_curvature_05_2"]["graphs"]["G_mRNA"]["empirical_p_lower"], 1e-12)

    # --- D182 ---
    p182 = "results/ext_d182_curvature_close_and_structure_matched_nulls_summary.psv"
    j182 = "results/ext_d182_curvature_close_and_structure_matched_nulls.json"
    r182 = parse_psv_rows(load_psv("D182", p182))
    o182 = load_json(j182)
    cesc182 = [float(r["metric_3"]) for r in r182 if r["record_type"] == "partB_cesc_gene_topology" and r["group_or_null_type"] == "Ribosome_RPL_RPS"]
    obs_cesc182 = statistics.mean(cesc182)
    rec("S1_24", "D182", p182, j182, "d182_cesc_obs_mean_delta_kappa",
        obs_cesc182, o182["part_b_test1_cesc_module_null_07_1"]["observed"]["mean_delta_kappa"], 1e-7)
    cmod182 = [float(r["metric_1"]) for r in r182 if r["record_type"] == "partB_cesc_module_null_draw"]
    rec("S1_25", "D182", p182, j182, "d182_cesc_module_null_mean",
        statistics.mean(cmod182), o182["part_b_test1_cesc_module_null_07_1"]["structure_matched_module_null"]["mean_delta_kappa"], 1e-7)
    rec("S1_26", "D182", p182, j182, "d182_cesc_module_null_sd",
        statistics.stdev(cmod182), o182["part_b_test1_cesc_module_null_07_1"]["structure_matched_module_null"]["sd_delta_kappa"], 1e-7)
    rec("S1_27", "D182", p182, j182, "d182_cesc_module_null_emp_p",
        (sum(1 for x in cmod182 if x >= obs_cesc182) + 1) / (len(cmod182) + 1),
        o182["part_b_test1_cesc_module_null_07_1"]["structure_matched_module_null"]["empirical_p_upper"], 1e-12)
    kirp182 = [float(r["metric_3"]) for r in r182 if r["record_type"] == "partB_kirp_gene_topology" and r["group_or_null_type"] in ("Chr7_Hallmark", "Chr17_Hallmark")]
    obs_kirp182 = statistics.mean(kirp182)
    rec("S1_28", "D182", p182, j182, "d182_kirp_v699_obs_mean_delta_kappa",
        obs_kirp182, o182["part_b_test2_kirp_chromosome_null_07_1"]["observed"]["mean_delta_kappa"], 1e-7)
    kchr182 = [float(r["metric_1"]) for r in r182 if r["record_type"] == "partB_kirp_chr_null_draw"]
    rec("S1_29", "D182", p182, j182, "d182_kirp_v699_chr_null_mean",
        statistics.mean(kchr182), o182["part_b_test2_kirp_chromosome_null_07_1"]["structure_matched_chromosome_null"]["mean_delta_kappa"], 1e-7)
    rec("S1_30", "D182", p182, j182, "d182_kirp_v699_chr_null_sd",
        statistics.stdev(kchr182), o182["part_b_test2_kirp_chromosome_null_07_1"]["structure_matched_chromosome_null"]["sd_delta_kappa"], 1e-7)
    rec("S1_31", "D182", p182, j182, "d182_kirp_v699_chr_null_emp_p",
        (sum(1 for x in kchr182 if x >= obs_kirp182) + 1) / (len(kchr182) + 1),
        o182["part_b_test2_kirp_chromosome_null_07_1"]["structure_matched_chromosome_null"]["empirical_p_upper"], 1e-12)

    # --- D183 ---
    p183 = "results/ext_d183_orgagemma_v3_ontology_met500_pog570_summary.psv"
    j183 = "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json"
    r183 = parse_psv_rows(load_psv("D183", p183))
    o183 = load_json(j183)
    units183 = [r for r in r183 if r["record_type"] == "partB_external_unit_model"]
    tv_by_model: dict[str, dict[tuple[str, str], float]] = {}
    for r in units183:
        tv_by_model.setdefault(r["model_or_comparator"], {})[(r["scope"], r["entity_or_subtype"])] = float(r["metric_1"])
    sp183 = o183["part_b_external_transfer_met500_pog570"]["scope_pooled"]
    rec("S1_32", "D183", p183, j183, "d183_pooled_v3_Biop_mean_tv",
        statistics.mean(tv_by_model["OrgaGemma_v3_Biop_Fine"].values()), sp183["models"]["OrgaGemma_v3_Biop_Fine"]["mean_tv"], 1e-7)
    rec("S1_33", "D183", p183, j183, "d183_pooled_LOO_NoModel_mean_tv",
        statistics.mean(tv_by_model["LOO_NoModel"].values()), sp183["models"]["LOO_NoModel"]["mean_tv"], 1e-7)
    rec("S1_34", "D183", p183, j183, "d183_pooled_v3_Clin_mean_tv",
        statistics.mean(tv_by_model["OrgaGemma_v3_Clin_Fine"].values()), sp183["models"]["OrgaGemma_v3_Clin_Fine"]["mean_tv"], 1e-7)
    unit_keys = sorted(tv_by_model["OrgaGemma_v3_Biop_Fine"].keys())
    loo_gains = [tv_by_model["LOO_NoModel"][k] - tv_by_model["OrgaGemma_v3_Biop_Fine"][k] for k in unit_keys]
    rec("S1_35", "D183", p183, j183, "d183_pooled_LOO_minus_v3Biop_wins",
        sum(1 for g in loo_gains if g > 0), sp183["contrasts_v3_biop_over_comparators"]["LOO_NoModel"]["wins_pos_tv"], 0.0)
    rec("S1_36", "D183", p183, j183, "d183_pooled_LOO_minus_v3Biop_wilcoxon_p",
        exact_wilcoxon_two_sided_pure(loo_gains), sp183["contrasts_v3_biop_over_comparators"]["LOO_NoModel"]["wilcoxon_two_sided_p"], 1e-12)
    clin_gains = [tv_by_model["OrgaGemma_v3_Clin_Fine"][k] - tv_by_model["OrgaGemma_v3_Biop_Fine"][k] for k in unit_keys]
    rec("S1_37", "D183", p183, j183, "d183_pooled_v3Clin_minus_v3Biop_wins",
        sum(1 for g in clin_gains if g > 0), sp183["contrasts_v3_biop_over_comparators"]["OrgaGemma_v3_Clin_Fine"]["wins_pos_tv"], 0.0)
    n1_183 = [float(r["metric_1"]) for r in r183 if r["record_type"] == "partB_null1_primary_label_perm_draw"]
    rec("S1_38", "D183", p183, j183, "d183_null1_mean_tv_gain",
        statistics.mean(n1_183), o183["part_b_external_transfer_met500_pog570"]["null1_primary_label_perm"]["null_mean_tv_gain_vs_loo"], 1e-7)
    n2_183 = [float(r["metric_1"]) for r in r183 if r["record_type"] == "partB_null2_within_coarse_perm_draw"]
    v2_gain_obs = statistics.mean(tv_by_model["OrgaGemma_v2_Coarse"][k] - tv_by_model["OrgaGemma_v3_Biop_Fine"][k] for k in unit_keys)
    rec("S1_39", "D183", p183, j183, "d183_null2_mean_tv_gain",
        statistics.mean(n2_183), o183["part_b_external_transfer_met500_pog570"]["null2_within_coarse_organ_perm"]["null_mean_tv_gain_vs_v2_all"], 1e-7)
    rec("S1_40", "D183", p183, j183, "d183_null2_empirical_p_upper",
        (sum(1 for x in n2_183 if x >= v2_gain_obs) + 1) / (len(n2_183) + 1),
        o183["part_b_external_transfer_met500_pog570"]["null2_within_coarse_organ_perm"]["empirical_p_upper"], 1e-12)

    # --- D184 ---
    p184 = "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer_summary.psv"
    j184 = "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json"
    r184 = parse_psv_rows(load_psv("D184", p184))
    o184 = load_json(j184)
    for idx_m, mname in enumerate(("M0_CoarseOrgan_Only", "M1_FineSubtype_Only", "M3_v3_Genomic"), 41):
        vals = [float(r["value"]) for r in r184 if r["row_type"] == "part_a_model_site" and r["model_or_contrast"] == mname]
        rec(f"S1_{idx_m:02d}", "D184", p184, j184, f"d184_msk_met_{mname}_mean_auroc",
            statistics.mean(vals), o184["part_a_msk_met_cv"]["models"][mname]["mean_auroc"], 1e-7)
    c3_sites = [float(r["value"]) for r in r184 if r["row_type"] == "part_a_contrast_site" and r["model_or_contrast"] == "C3_Forward_Genomics_over_FineSubtype"]
    c3_obs184 = statistics.mean(c3_sites)
    c3_j184 = o184["part_a_msk_met_cv"]["contrasts"]["C3_Forward_Genomics_over_FineSubtype"]
    rec("S1_44", "D184", p184, j184, "d184_C3_mean_delta_auroc", c3_obs184, c3_j184["mean_delta_auroc"], 1e-7)
    n1_184 = [float(r["value"]) for r in r184 if r["row_type"] == "part_a_null_pooled" and r["model_or_contrast"] == "C3_Forward_Genomics_over_FineSubtype" and r["null_type"] == "null1_freq_matched_nondriver"]
    rec("S1_45", "D184", p184, j184, "d184_C3_null1_mean_delta_auroc",
        statistics.mean(n1_184), c3_j184["null1_freq_matched_nondriver"]["mean_delta_auroc"], 1e-7)
    rec("S1_46", "D184", p184, j184, "d184_C3_null1_emp_p_rank9",
        (sum(1 for x in n1_184 if x >= c3_obs184) + 1) / (len(n1_184) + 1),
        c3_j184["null1_freq_matched_nondriver"]["p_emp_auroc"], 1e-12)
    n2_184 = [float(r["value"]) for r in r184 if r["row_type"] == "part_a_null_pooled" and r["model_or_contrast"] == "C3_Forward_Genomics_over_FineSubtype" and r["null_type"] == "null2_within_subtype_shuffle"]
    rec("S1_47", "D184", p184, j184, "d184_C3_null2_mean_delta_auroc",
        statistics.mean(n2_184), c3_j184["null2_within_subtype_shuffle"]["mean_delta_auroc"], 1e-7)
    pb_n184 = [float(r["value"]) for r in r184 if r["row_type"] == "part_b_null_pooled" and r["model_or_contrast"] == "v3_Genomic_minus_v3_FineSubtype"]
    rec("S1_48", "D184", p184, j184, "d184_chord_partB_null_mean_delta_auroc",
        statistics.mean(pb_n184),
        o184["part_b_chord_transfer"]["contrasts"]["v3_Genomic_minus_v3_FineSubtype"]["null_within_subtype_shuffle"]["mean_delta_auroc"], 1e-7)

    matched = sum(1 for c in checks if c["matched"])
    return {
        "n_matched": matched,
        "n_total": len(checks),
        "mismatches": len(checks) - matched,
        "max_abs_diff": max(c["abs_diff"] for c in checks),
        "passed": bool(matched == len(checks)),
        "rows": checks,
    }


# Stage 2 declarative literal manifest (M54: 47 + M55: 83 + M56: 81 + M57: 62 + M58: 67 + M59: 88 = 428 JSON -> Lean checks)
CHECK_SPECS_M54_M55 = [
    # --- Module #54 (D181 on origin/main): 47 literals ---
    ("M54", "d170_canonical8_three_stage_gain_literal_check", "M54_L01", "(302382 : ℝ) / 1000000", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_b_panel_summaries", "canonical_8", "mean_rho_m2_iso"], 5.1e-7, "canonical_8.mean_rho_m2_iso"),
    ("M54", "d170_canonical8_three_stage_gain_literal_check", "M54_L02", "(316395 : ℝ) / 1000000", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_b_panel_summaries", "canonical_8", "mean_rho_m2b_dual"], 5.1e-7, "canonical_8.mean_rho_m2b_dual"),
    ("M54", "d170_canonical8_three_stage_gain_literal_check", "M54_L03", "(318369 : ℝ) / 1000000", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_b_panel_summaries", "canonical_8", "mean_rho_m3_prop"], 5.1e-7, "canonical_8.mean_rho_m3_prop"),
    ("M54", "d170_canonical8_reverse_ablation_literal_identity", "M54_L04", "(205664 : ℝ) / 1000000", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_b_panel_summaries", "canonical_8", "mean_rho_m1_mut12"], 5.1e-7, "canonical_8.mean_rho_m1_mut12"),
    ("M54", "d170_unseen_pool_266_drug_partition_literal", "M54_L05", "266", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_a_unseen_pool_audit_02_1", "total_live_ccle_drugs"], 0.0, "unseen_pool.total_live_ccle_drugs"),
    ("M54", "d170_unseen_pool_266_drug_partition_literal", "M54_L06", "16", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_a_unseen_pool_audit_02_1", "zero_mention_pre_d160_count"], 0.0, "unseen_pool.zero_mention_pre_d160_count"),
    ("M54", "d170_unseen_pool_266_drug_partition_literal", "M54_L07", "12", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_a_unseen_pool_audit_02_1", "d160_modeled_count_among_pre_d160_zero"], 0.0, "unseen_pool.d160_modeled_count"),
    ("M54", "d170_unseen_pool_266_drug_partition_literal", "M54_L08", "4", "D170",
     "results/ext_d170_ccle_reverse_ablation_dual_alpha_unseen_audit.json",
     ["part_a_unseen_pool_audit_02_1", "never_modeled_pre_d160_zero_count"], 0.0, "unseen_pool.never_modeled_count"),
    ("M54", "d171_part_a_n5_wilcoxon_and_m4_bh_literal_closure", "M54_L09", "(625 : ℝ) / 10000", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_a_spatial_lr_power_and_closure_02_3", "power_table", 0, "wilcoxon_min_attainable_p"], 0.0, "part_a.power_table[0].wilcoxon_min_p"),
    ("M54", "d171_part_a_n5_wilcoxon_and_m4_bh_literal_closure", "M54_L10", "(1 : ℝ) / 4", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_a_spatial_lr_power_and_closure_02_3", "power_table", 0, "wilcoxon_q_bh_m4"], 0.0, "part_a.power_table[0].wilcoxon_q_bh_m4"),
    ("M54", "d171_part_b_n4_wilcoxon_and_m5_bh_literal_cap", "M54_L11", "(125 : ℝ) / 1000", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_b_metabric_pooled_summary", "contrasts_wilcoxon_family_m5", "M2b_Dual-M1_DNA24", "wilcoxon_min_attainable_p_n4"], 0.0, "part_b.wilcoxon_min_p_n4"),
    ("M54", "d171_part_b_metabric_asymmetry_literal_multiple", "M54_L12", "(87530 : ℝ) / 1000000", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_b_metabric_pooled_summary", "contrasts_wilcoxon_family_m5", "M2b_Dual-M1_DNA24", "mean"], 5.1e-7, "part_b.M2b_Dual-M1_DNA24.mean"),
    ("M54", "d171_part_b_metabric_asymmetry_literal_multiple", "M54_L13", "(1178 : ℝ) / 1000000", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_b_metabric_pooled_summary", "contrasts_wilcoxon_family_m5", "M2b_Dual-M0_RNA40", "mean"], 5.1e-7, "part_b.M2b_Dual-M0_RNA40.mean"),
    ("M54", "d171_part_a_d167_negative_contrast_exceeds_mde80_literal", "M54_L14", "-((15498 : ℝ) / 1000000)", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_a_spatial_lr_power_and_closure_02_3", "power_table", 0, "mean_delta_rho"], 5.1e-7, "part_a.power_table[0].mean_delta_rho"),
    ("M54", "d171_part_a_d167_negative_contrast_exceeds_mde80_literal", "M54_L15", "(14338 : ℝ) / 1000000", "D171",
     "results/ext_d171_lr_paracrine_close_and_metabric_multimodal_epistasis.json",
     ["part_a_spatial_lr_power_and_closure_02_3", "power_table", 0, "mde_80_two_sided_alpha05"], 5.1e-7, "part_a.power_table[0].mde_80"),
    ("M54", "d172_four_family_79_subunit_weighted_mean_literal", "M54_L16", "(391022 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "family_breakdown_4family_bh_fdr", 0, "mean_buffering_index"], 5.1e-7, "d172.RPL.mean_buffering_index"),
    ("M54", "d172_four_family_79_subunit_weighted_mean_literal", "M54_L17", "(331829 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "family_breakdown_4family_bh_fdr", 1, "mean_buffering_index"], 5.1e-7, "d172.RPS.mean_buffering_index"),
    ("M54", "d172_four_family_79_subunit_weighted_mean_literal", "M54_L18", "(416089 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "family_breakdown_4family_bh_fdr", 2, "mean_buffering_index"], 5.1e-7, "d172.PSM.mean_buffering_index"),
    ("M54", "d172_four_family_79_subunit_weighted_mean_literal", "M54_L19", "(377639 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "family_breakdown_4family_bh_fdr", 3, "mean_buffering_index"], 5.1e-7, "d172.CCT.mean_buffering_index"),
    ("M54", "d172_four_family_79_subunit_weighted_mean_literal", "M54_L20", "(372127 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "complex_mean_buffering_index"], 5.1e-7, "d172.complex_mean_buffering_index"),
    ("M54", "d172_complex_minus_background_excess_literal", "M54_L21", "(411913 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "complex_mean_rho_cna_mrna"], 5.1e-7, "d172.complex_mean_rho_cna_mrna"),
    ("M54", "d172_complex_minus_background_excess_literal", "M54_L22", "(39786 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "complex_mean_rho_cna_prot"], 5.1e-7, "d172.complex_mean_rho_cna_prot"),
    ("M54", "d172_complex_minus_background_excess_literal", "M54_L23", "(117246 : ℝ) / 1000000", "D172",
     "results/ext_d172_cptac_proteogenomic_cna_buffering_oos.json",
     ["part_b_stoichiometric_cna_buffering", "background_mean_buffering_index"], 5.1e-7, "d172.background_mean_buffering_index"),
    ("M54", "d175_three_organ_complex_positive_fraction_literal", "M54_L24", "314", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["part_a_pooled_3organ_buffering", "total_complex_gene_obs"], 0.0, "d175.total_complex_gene_obs"),
    ("M54", "d175_three_organ_complex_positive_fraction_literal", "M54_L25", "293", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["part_a_pooled_3organ_buffering", "total_pos_buffering"], 0.0, "d175.total_pos_buffering"),
    ("M54", "d175_three_organ_buffering_mean_and_null_separation_literal", "M54_L26", "(324188 : ℝ) / 1000000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["cohorts", 0, "part_a_buffering", "complex_mean_buffering"], 5.1e-7, "d175.brca.complex_mean_buffering"),
    ("M54", "d175_three_organ_buffering_mean_and_null_separation_literal", "M54_L27", "(305003 : ℝ) / 1000000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["cohorts", 1, "part_a_buffering", "complex_mean_buffering"], 5.1e-7, "d175.gbm.complex_mean_buffering"),
    ("M54", "d175_three_organ_buffering_mean_and_null_separation_literal", "M54_L28", "(134921 : ℝ) / 1000000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["cohorts", 2, "part_a_buffering", "complex_mean_buffering"], 5.1e-7, "d175.brain.complex_mean_buffering"),
    ("M54", "d175_three_organ_buffering_mean_and_null_separation_literal", "M54_L29", "(254704 : ℝ) / 1000000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["part_a_pooled_3organ_buffering", "mean_buffering_across_3cohorts"], 5.1e-7, "d175.mean_buffering_across_3cohorts"),
    ("M54", "d175_part_b_topology_pooled_deficit_literal", "M54_L30", "(25347 : ℝ) / 10000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["cohorts", 0, "part_b_topology", "complex_mean_delta_kappa"], 5.1e-5, "d175.brca.complex_mean_delta_kappa"),
    ("M54", "d175_part_b_topology_pooled_deficit_literal", "M54_L31", "(49013 : ℝ) / 10000", "D175",
     "results/ext_d175_fresh_3cohort_cptac_cna_buffering_and_topology.json",
     ["part_b_pooled_3organ_topology", "pooled_matched_null_mean"], 5.1e-5, "d175.part_b.pooled_matched_null_mean"),
    ("M54", "d174_part_a_n8_ll15_bracket_and_underpowered_literal", "M54_L32", "(36996 : ℝ) / 1000000", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_a_ccle_power_close_03_1", "power_table", 1, "paired_sd"], 5.1e-7, "d174.power_table[1].paired_sd"),
    ("M54", "d174_part_a_n8_ll15_bracket_and_underpowered_literal", "M54_L33", "(42768 : ℝ) / 1000000", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_a_ccle_power_close_03_1", "power_table", 1, "mde_80_two_sided_005"], 5.1e-7, "d174.power_table[1].mde_80"),
    ("M54", "d174_part_a_n8_ll15_bracket_and_underpowered_literal", "M54_L34", "(24188 : ℝ) / 1000000", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_a_ccle_power_close_03_1", "power_table", 1, "mean_delta_rho"], 5.1e-7, "d174.power_table[1].mean_delta_rho"),
    ("M54", "d174_part_a_n12_pooled_excess_sign_flip_literal", "M54_L35", "-((6682 : ℝ) / 1000000)", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_a_ccle_power_close_03_1", "power_table", 13, "mean_delta_rho"], 5.1e-7, "d174.power_table[13].mean_delta_rho"),
    ("M54", "d174_part_a_n12_pooled_excess_sign_flip_literal", "M54_L36", "-((8252 : ℝ) / 1000000)", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_a_ccle_power_close_03_1", "power_table", 15, "mean_delta_rho"], 5.1e-7, "d174.power_table[15].mean_delta_rho"),
    ("M54", "d174_part_b_thca_modality_ranking_and_null_literal", "M54_L37", "(280324 : ℝ) / 1000000", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_b_fresh_thca_epigenetic_ablation", "pooled_contrasts", ("find", "contrast", "M3_Iso-M0_Meth"), "mean_delta_rho"], 5.1e-7, "d174.thca.M3_Iso-M0_Meth.mean_delta_rho"),
    ("M54", "d174_part_b_thca_modality_ranking_and_null_literal", "M54_L38", "(267305 : ℝ) / 1000000", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_b_fresh_thca_epigenetic_ablation", "pooled_contrasts", ("find", "contrast", "M3_Iso-M0_Meth"), "null_mean_delta_rho"], 5.1e-7, "d174.thca.M3_Iso-M0_Meth.null_mean"),
    ("M54", "d174_part_b_thca_modality_ranking_and_null_literal", "M54_L39", "(82 : ℝ) / 201", "D174",
     "results/ext_d174_ccle_power_close_and_fresh_thca_epigenetic_ablation.json",
     ["part_b_fresh_thca_epigenetic_ablation", "pooled_contrasts", ("find", "contrast", "M3_Iso-M0_Meth"), "empirical_p"], 1e-12, "d174.thca.M3_Iso-M0_Meth.empirical_p"),
    ("M54", "d176_three_layer_hierarchy_and_sub_null_literal", "M54_L40", "(737780 : ℝ) / 1000000", "D176",
     "results/ext_d176_fresh_cptac_phosphoproteome_multimodal_ablation.json",
     ["pooled_model_summary", "M1_TotalProt_Only", "mean_rho"], 5.1e-7, "d176.M1_TotalProt_Only.mean_rho"),
    ("M54", "d176_three_layer_hierarchy_and_sub_null_literal", "M54_L41", "(694072 : ℝ) / 1000000", "D176",
     "results/ext_d176_fresh_cptac_phosphoproteome_multimodal_ablation.json",
     ["pooled_model_summary", "M2_Phospho_Only", "mean_rho"], 5.1e-7, "d176.M2_Phospho_Only.mean_rho"),
    ("M54", "d176_three_layer_hierarchy_and_sub_null_literal", "M54_L42", "(637806 : ℝ) / 1000000", "D176",
     "results/ext_d176_fresh_cptac_phosphoproteome_multimodal_ablation.json",
     ["pooled_model_summary", "M0_mRNA_Only", "mean_rho"], 5.1e-7, "d176.M0_mRNA_Only.mean_rho"),
    ("M54", "d176_c2_forward_phospho_bh_q4_literal", "M54_L43", "(20 : ℝ) / 201", "D176",
     "results/ext_d176_fresh_cptac_phosphoproteome_multimodal_ablation.json",
     ["pooled_contrasts_family4", "C2_Fwd_Phospho_over_Prot", "null_b200_audit", "empirical_p"], 1e-12, "d176.C2.empirical_p"),
    ("M54", "d176_c2_forward_phospho_bh_q4_literal", "M54_L44", "(80 : ℝ) / 201", "D176",
     "results/ext_d176_fresh_cptac_phosphoproteome_multimodal_ablation.json",
     ["pooled_contrasts_family4", "C2_Fwd_Phospho_over_Prot", "q_bh_family4"], 1e-12, "d176.C2.q_bh_family4"),
    ("M54", "cumulative_54module_library_and_cptac_ledger_literal", "M54_L45", "54", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_modules"], 0.0, "d181.cumulative_modules"),
    ("M54", "cumulative_54module_library_and_cptac_ledger_literal", "M54_L46", "890", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_public_theorems_and_lemmas"], 0.0, "d181.cumulative_theorems"),
    ("M54", "cumulative_54module_library_and_cptac_ledger_literal", "M54_L47", "288", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_public_definitions"], 0.0, "d181.cumulative_definitions"),

    # --- Module #55 (D185 on origin/main): 83 literals ---
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L01", "79", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 0, "n_complex"], 0.0, "d178.luad.n_complex"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L02", "82", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 1, "n_complex"], 0.0, "d178.brca.n_complex"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L03", "117", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 2, "n_complex"], 0.0, "d178.gbm.n_complex"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L04", "115", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 3, "n_complex"], 0.0, "d178.brain.n_complex"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L05", "393", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_pooled", "total_complex_obs"], 0.0, "d178.total_complex_obs"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L06", "79", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 0, "n_positive"], 0.0, "d178.luad.n_positive"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L07", "78", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 1, "n_positive"], 0.0, "d178.brca.n_positive"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L08", "113", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 2, "n_positive"], 0.0, "d178.gbm.n_positive"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L09", "102", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 3, "n_positive"], 0.0, "d178.brain.n_positive"),
    ("M55", "d178_four_cohort_buffering_counts_and_pos_rate_literal", "M55_L10", "372", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_pooled", "n_positive"], 0.0, "d178.n_positive"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L11", "(372127 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 0, "mean_buffering"], 5.1e-7, "d178.luad.mean_buffering"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L12", "(324188 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 1, "mean_buffering"], 5.1e-7, "d178.brca.mean_buffering"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L13", "(305003 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 2, "mean_buffering"], 5.1e-7, "d178.gbm.mean_buffering"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L14", "(134921 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_table", 3, "mean_buffering"], 5.1e-7, "d178.brain.mean_buffering"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L15", "(284060 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_pooled", "cohort_mean_of_means"], 5.1e-7, "d178.cohort_mean_of_means"),
    ("M55", "d178_four_cohort_mean_buffering_and_null_ratio_literal", "M55_L16", "(112184 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "buffering_4cohort_pooled", "null_4cohort_mean"], 5.1e-7, "d178.null_4cohort_mean"),
    ("M55", "d178_ll15_reverse_and_forward_mde80_underpower_literal", "M55_L17", "(14949 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "oos_8task_power_table", ("find", "contrast", "Reverse_Ablation__excess_over_rand32"), "mean"], 5.1e-7, "d178.rev_excess.mean"),
    ("M55", "d178_ll15_reverse_and_forward_mde80_underpower_literal", "M55_L18", "(35810 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "oos_8task_power_table", ("find", "contrast", "Reverse_Ablation__excess_over_rand32"), "mde_80"], 5.1e-7, "d178.rev_excess.mde_80"),
    ("M55", "d178_ll15_reverse_and_forward_mde80_underpower_literal", "M55_L19", "(1611 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "oos_8task_power_table", ("find", "contrast", "Forward_Ablation__excess_over_rand32"), "mean"], 5.1e-7, "d178.fwd_excess.mean"),
    ("M55", "d178_ll15_reverse_and_forward_mde80_underpower_literal", "M55_L20", "(28020 : ℝ) / 1000000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_a_cptac_5cohort_close_05_3", "oos_8task_power_table", ("find", "contrast", "Forward_Ablation__excess_over_rand32"), "mde_80"], 5.1e-7, "d178.fwd_excess.mde_80"),
    ("M55", "d178_cesc_test1_ribosome_pos_rate_and_q2_literal", "M55_L21", "66", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test1_ribosome_curvature", "n_genes"], 0.0, "d178.cesc.test1.n_genes"),
    ("M55", "d178_cesc_test1_ribosome_pos_rate_and_q2_literal", "M55_L22", "(63 : ℕ)", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test1_ribosome_curvature", "n_positive"], 0.0, "d178.cesc.test1.n_positive"),
    ("M55", "d178_cesc_test1_ribosome_pos_rate_and_q2_literal", "M55_L23", "(711905 : ℝ) / 10000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test1_ribosome_curvature", "mean_delta_kappa"], 5.1e-5, "d178.cesc.test1.mean_delta_kappa"),
    ("M55", "d178_cesc_test1_ribosome_pos_rate_and_q2_literal", "M55_L24", "(26491 : ℝ) / 10000", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test1_ribosome_curvature", "null_mean_delta_kappa"], 5.1e-5, "d178.cesc.test1.null_mean_delta_kappa"),
    ("M55", "d178_cesc_test1_ribosome_pos_rate_and_q2_literal", "M55_L25", "(1 : ℝ) / 201", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test1_ribosome_curvature", "q_bh_2"], 1e-12, "d178.cesc.test1.q_bh_2"),
    ("M55", "d178_cesc_test2_silencing_neg_rate_and_q2_literal", "M55_L26", "44", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test2_epigenetic_silencing", "n_genes"], 0.0, "d178.cesc.test2.n_genes"),
    ("M55", "d178_cesc_test2_silencing_neg_rate_and_q2_literal", "M55_L27", "(36 : ℕ)", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test2_epigenetic_silencing", "n_negative"], 0.0, "d178.cesc.test2.n_negative"),
    ("M55", "d178_cesc_test2_silencing_neg_rate_and_q2_literal", "M55_L28", "-((192200 : ℝ) / 1000000)", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test2_epigenetic_silencing", "mean_rho_meth_mrna"], 5.1e-7, "d178.cesc.test2.mean_rho_meth_mrna"),
    ("M55", "d178_cesc_test2_silencing_neg_rate_and_q2_literal", "M55_L29", "-((87609 : ℝ) / 1000000)", "D178",
     "results/ext_d178_cptac_5cohort_close_and_fresh_cesc_topology.json",
     ["part_b_fresh_cesc_topology_05_2", "test2_epigenetic_silencing", "null_mean_rho_meth_mrna"], 5.1e-7, "d178.cesc.test2.null_mean_rho"),
    ("M55", "d179_kirp_modality_hierarchy_and_span_literal", "M55_L30", "(594122 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_models", "M2_RNA32_Only", "mean_rho"], 5.1e-7, "d179.M2_RNA32_Only.mean_rho"),
    ("M55", "d179_kirp_modality_hierarchy_and_span_literal", "M55_L31", "(399244 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_models", "M1_Meth32_Only", "mean_rho"], 5.1e-7, "d179.M1_Meth32_Only.mean_rho"),
    ("M55", "d179_kirp_modality_hierarchy_and_span_literal", "M55_L32", "(374217 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_models", "M0_CNA32_Only", "mean_rho"], 5.1e-7, "d179.M0_CNA32_Only.mean_rho"),
    ("M55", "d179_kirp_c1_reverse_null_and_q6_literal", "M55_L33", "(164540 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 0, "mean_delta_rho"], 5.1e-7, "d179.C1.mean_delta_rho"),
    ("M55", "d179_kirp_c1_reverse_null_and_q6_literal", "M55_L34", "(124768 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 0, "null_mean_delta"], 5.1e-7, "d179.C1.null_mean_delta"),
    ("M55", "d179_kirp_c1_reverse_null_and_q6_literal", "M55_L35", "(30 : ℝ) / 201", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 0, "empirical_p"], 1e-12, "d179.C1.empirical_p"),
    ("M55", "d179_kirp_c1_reverse_null_and_q6_literal", "M55_L36", "(60 : ℝ) / 201", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 0, "q_bh_6"], 1e-12, "d179.C1.q_bh_6"),
    ("M55", "d179_d180_four_target_wilcoxon_floor_07_4_literal", "M55_L37", "(1 : ℝ) / 8", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_contrasts_reverse_first_02_1", 0, "wilcoxon_min_attainable_p_n4"], 0.0, "d180.wilcoxon_min_p_n4"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L38", "(23 : ℕ)", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "n_chr7_genes"], 0.0, "d179.part_b.n_chr7_genes"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L39", "26", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "n_chr17_genes"], 0.0, "d179.part_b.n_chr17_genes"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L40", "49", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "n_chr7_chr17_genes"], 0.0, "d179.part_b.n_chr7_chr17_genes"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L41", "650", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "n_background_genes"], 0.0, "d179.part_b.n_background_genes"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L42", "699", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "n_total_nodes"], 0.0, "d179.part_b.n_total_nodes"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L43", "(519124 : ℝ) / 10000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "mean_kappa_cna"], 5.1e-5, "d179.part_b.mean_kappa_cna"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L44", "-((216964 : ℝ) / 10000)", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "mean_kappa_mrna"], 5.1e-5, "d179.part_b.mean_kappa_mrna"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L45", "(736089 : ℝ) / 10000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "mean_delta_kappa"], 5.1e-5, "d179.part_b.mean_delta_kappa"),
    ("M55", "d179_kirp_chr7_chr17_count_and_curvature_excess_literal", "M55_L46", "(441602 : ℝ) / 10000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_b_chr7_chr17_topology", "null_mean_delta_kappa"], 5.1e-5, "d179.part_b.null_mean_delta_kappa"),
    ("M55", "d179_kirp_forward_contrasts_sub_null_literal", "M55_L47", "-((30339 : ℝ) / 1000000)", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 2, "mean_delta_rho"], 5.1e-7, "d179.C3.mean_delta_rho"),
    ("M55", "d179_kirp_forward_contrasts_sub_null_literal", "M55_L48", "(17843 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 2, "null_mean_delta"], 5.1e-7, "d179.C3.null_mean_delta"),
    ("M55", "d179_kirp_forward_contrasts_sub_null_literal", "M55_L49", "-((18218 : ℝ) / 1000000)", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 3, "mean_delta_rho"], 5.1e-7, "d179.C4.mean_delta_rho"),
    ("M55", "d179_kirp_forward_contrasts_sub_null_literal", "M55_L50", "(5410 : ℝ) / 1000000", "D179",
     "results/ext_d179_fresh_kirp_epigenetic_cna_rppa_topology.json",
     ["part_a_oos_ablation", "pooled_contrasts_family6", 3, "null_mean_delta"], 5.1e-7, "d179.C4.null_mean_delta"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L51", "77", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Leiomyosarcoma"], 0.0, "d180.subtype_counts.LMS"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L52", "53", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Dedifferentiated Liposarcoma"], 0.0, "d180.subtype_counts.DDLPS"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L53", "48", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Undifferentiated Pleomorphic Sarcoma/Malignant Fibrous Histiocytoma/High-Grade Spindle Cell Sarcoma"], 0.0, "d180.subtype_counts.UPS"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L54", "22", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Myxofibrosarcoma"], 0.0, "d180.subtype_counts.MFS"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L55", "9", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Malignant Peripheral Nerve Sheath Tumor"], 0.0, "d180.subtype_counts.MPNST"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L56", "6", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "subtype_counts", "Synovial Sarcoma"], 0.0, "d180.subtype_counts.SS"),
    ("M55", "d180_sarc_215_six_subtype_partition_literal", "M55_L57", "215", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "n_patients"], 0.0, "d180.G_CNA.n_patients"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L58", "1595", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "n_edges"], 0.0, "d180.G_CNA.n_edges"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L59", "(948 : ℕ)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "n_inter_edges"], 0.0, "d180.G_CNA.n_inter_edges"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L60", "647", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "n_intra_edges"], 0.0, "d180.G_CNA.n_intra_edges"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L61", "1479", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "n_edges"], 0.0, "d180.G_mRNA.n_edges"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L62", "(641 : ℕ)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "n_inter_edges"], 0.0, "d180.G_mRNA.n_inter_edges"),
    ("M55", "d180_sarc_gcna_gmrna_edge_partitions_and_asymmetry_literal", "M55_L63", "838", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "n_intra_edges"], 0.0, "d180.G_mRNA.n_intra_edges"),
    ("M55", "d180_sarc_gcna_boundary_deficit_below_min_null_literal", "M55_L64", "-((171487 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "mean_kappa_inter"], 5.1e-5, "d180.G_CNA.mean_kappa_inter"),
    ("M55", "d180_sarc_gcna_boundary_deficit_below_min_null_literal", "M55_L65", "-((154699 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "mean_kappa_intra"], 5.1e-5, "d180.G_CNA.mean_kappa_intra"),
    ("M55", "d180_sarc_gcna_boundary_deficit_below_min_null_literal", "M55_L66", "-((16333 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "null_min_delta_kappa"], 5.1e-5, "d180.G_CNA.null_min_delta_kappa"),
    ("M55", "d180_sarc_gcna_boundary_deficit_below_min_null_literal", "M55_L67", "(41 : ℝ) / 10000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "null_mean_delta_kappa"], 5.1e-5, "d180.G_CNA.null_mean_delta_kappa"),
    ("M55", "d180_sarc_gcna_lower_tail_q2_pass_literal", "M55_L68", "(2 : ℝ) / 201", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_CNA", "q_bh_lower_m2"], 1e-12, "d180.G_CNA.q_bh_lower_m2"),
    ("M55", "d180_sarc_gmrna_lower_tail_rank34_non_sig_literal", "M55_L69", "(34 : ℝ) / 201", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "empirical_p_lower"], 1e-12, "d180.G_mRNA.empirical_p_lower"),
    ("M55", "d180_sarc_gmrna_lower_tail_rank34_non_sig_literal", "M55_L70", "-((13936 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "null_min_delta_kappa"], 5.1e-5, "d180.G_mRNA.null_min_delta_kappa"),
    ("M55", "d180_sarc_gmrna_lower_tail_rank34_non_sig_literal", "M55_L71", "-((90718 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "mean_kappa_inter"], 5.1e-5, "d180.G_mRNA.mean_kappa_inter"),
    ("M55", "d180_sarc_gmrna_lower_tail_rank34_non_sig_literal", "M55_L72", "-((85107 : ℝ) / 10000)", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_b_patient_graph_boundary_curvature_05_2", "graphs", "G_mRNA", "mean_kappa_intra"], 5.1e-5, "d180.G_mRNA.mean_kappa_intra"),
    ("M55", "d180_sarc_modality_hierarchy_and_reverse_excess_literal", "M55_L73", "(443432 : ℝ) / 1000000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_model_null_summary", ("find", "model", "M2_RNA32_Only"), "obs_pooled_mean_rho"], 5.1e-7, "d180.M2_RNA32_Only.obs_mean_rho"),
    ("M55", "d180_sarc_modality_hierarchy_and_reverse_excess_literal", "M55_L74", "(274530 : ℝ) / 1000000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_model_null_summary", ("find", "model", "M1_Meth32_Only"), "obs_pooled_mean_rho"], 5.1e-7, "d180.M1_Meth32_Only.obs_mean_rho"),
    ("M55", "d180_sarc_modality_hierarchy_and_reverse_excess_literal", "M55_L75", "(138502 : ℝ) / 1000000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_model_null_summary", ("find", "model", "M0_CNA32_Only"), "obs_pooled_mean_rho"], 5.1e-7, "d180.M0_CNA32_Only.obs_mean_rho"),
    ("M55", "d180_sarc_modality_hierarchy_and_reverse_excess_literal", "M55_L76", "(280113 : ℝ) / 1000000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_contrasts_reverse_first_02_1", 0, "mean_delta_rho"], 5.1e-7, "d180.C1.mean_delta_rho"),
    ("M55", "d180_sarc_modality_hierarchy_and_reverse_excess_literal", "M55_L77", "(195261 : ℝ) / 1000000", "D180",
     "results/ext_d180_fresh_sarc_cna_meth_rppa_and_boundary_curvature.json",
     ["part_a_fresh_sarc_multimodal_oos", "pooled_contrasts_reverse_first_02_1", 0, "null_mean_delta_rho"], 5.1e-7, "d180.C1.null_mean_delta_rho"),
    ("M55", "d181_similarity_headroom_below_caps_literal", "M55_L78", "(2941 : ℝ) / 10000", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_default"], 5.1e-5, "d181.max_skeleton_jaccard_default"),
    ("M55", "d181_similarity_headroom_below_caps_literal", "M55_L79", "(3265 : ℝ) / 10000", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_normalized"], 5.1e-5, "d181.max_skeleton_jaccard_normalized"),
    ("M55", "d181_similarity_headroom_below_caps_literal", "M55_L80", "(6400 : ℝ) / 10000", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["prior_diff_and_declaration_audit", "max_statement_jaccard"], 5.1e-5, "d181.max_statement_jaccard"),
    ("M55", "cumulative_55module_library_counts_literal", "M55_L81", "(54 : ℕ)", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_modules"], 0.0, "d181.cumulative_modules"),
    ("M55", "cumulative_55module_library_counts_literal", "M55_L82", "(890 : ℕ)", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_public_theorems_and_lemmas"], 0.0, "d181.cumulative_theorems"),
    ("M55", "cumulative_55module_library_counts_literal", "M55_L83", "(288 : ℕ)", "D181",
     "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json",
     ["library_summary", "cumulative_public_definitions"], 0.0, "d181.cumulative_defs"),
]

CHECK_SPECS_M56 = [
    # --- Module #56 (new in D189): Merged #142 + Wave 49 D182-D185 (81 literals across 20 theorems) ---
    # T01: c142_confirm_cellgemma_minus_loo_negative_literal (5)
    ("M56", "c142_confirm_cellgemma_minus_loo_negative_literal", "M56_L01", "180", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["n_complete"], 0.0, "t4_confirm.n_complete"),
    ("M56", "c142_confirm_cellgemma_minus_loo_negative_literal", "M56_L02", "(210267 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["mean_r", "model"], 5.1e-7, "t4_confirm.mean_r.model"),
    ("M56", "c142_confirm_cellgemma_minus_loo_negative_literal", "M56_L03", "(214946 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["mean_r", "observed_mean_leave_one_out"], 5.1e-7, "t4_confirm.mean_r.loo"),
    ("M56", "c142_confirm_cellgemma_minus_loo_negative_literal", "M56_L04", "-((4679 : ℝ) / 1000000)", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["model_minus", "observed_mean_leave_one_out", "mean"], 5.1e-7, "t4_confirm.model_minus_loo.mean"),
    ("M56", "c142_confirm_cellgemma_minus_loo_negative_literal", "M56_L05", "(68 : ℝ) / 180", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["model_minus", "observed_mean_leave_one_out", "share_positive"], 1e-12, "t4_confirm.model_minus_loo.share_positive"),
    # T02: c142_t4_repeat_cellgemma_minus_loo_negative_literal (6)
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L06", "64", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["n_complete"], 0.0, "t4_repeat.n_complete"),
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L07", "(191248 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "model"], 5.1e-7, "t4_repeat.mean_r.model"),
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L08", "(199009 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "observed_mean_leave_one_out"], 5.1e-7, "t4_repeat.mean_r.loo"),
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L09", "-((7761 : ℝ) / 1000000)", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["model_minus", "observed_mean_leave_one_out", "mean"], 5.1e-7, "t4_repeat.model_minus_loo.mean"),
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L10", "-((734 : ℝ) / 1000000)", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["model_minus", "observed_mean_leave_one_out", "ci95", 1], 5.1e-7, "t4_repeat.model_minus_loo.ci95_hi"),
    ("M56", "c142_t4_repeat_cellgemma_minus_loo_negative_literal", "M56_L11", "(22 : ℝ) / 64", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["model_minus", "observed_mean_leave_one_out", "share_positive"], 1e-12, "t4_repeat.model_minus_loo.share_positive"),
    # T03: c142_secondary_mean_shift_gains_positive_literal (6)
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L12", "(199499 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["mean_r", "mean_shift"], 5.1e-7, "t4_confirm.mean_r.mean_shift"),
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L13", "(10768 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["model_minus", "mean_shift", "mean"], 1.1e-6, "t4_confirm.model_minus_mean_shift.mean"),
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L14", "(7394 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["model_minus", "mean_shift", "ci95", 0], 5.1e-7, "t4_confirm.model_minus_mean_shift.ci95_lo"),
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L15", "(182371 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "mean_shift"], 5.1e-7, "t4_repeat.mean_r.mean_shift"),
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L16", "(8878 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["model_minus", "mean_shift", "mean"], 5.1e-7, "t4_repeat.model_minus_mean_shift.mean"),
    ("M56", "c142_secondary_mean_shift_gains_positive_literal", "M56_L17", "(3607 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["model_minus", "mean_shift", "ci95", 0], 5.1e-7, "t4_repeat.model_minus_mean_shift.ci95_lo"),
    # T04: c142_t4_repeat_monotone_decode_averaging_ladder_literal (3)
    ("M56", "c142_t4_repeat_monotone_decode_averaging_ladder_literal", "M56_L18", "(183251 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "model_1_decode"], 5.1e-7, "t4_repeat.mean_r.model_1_decode"),
    ("M56", "c142_t4_repeat_monotone_decode_averaging_ladder_literal", "M56_L19", "(189087 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "model_2_decodes"], 5.1e-7, "t4_repeat.mean_r.model_2_decodes"),
    ("M56", "c142_t4_repeat_monotone_decode_averaging_ladder_literal", "M56_L20", "(191248 : ℝ) / 1000000", "PR142_t4_repeat",
     "results/t4_replicate_k562_cell0_20261207_result.json", ["mean_r", "model"], 5.1e-7, "t4_repeat.mean_r.model_3_decodes"),
    # T05: c142_confirm_separating_arm_averaging_not_cells_literal (3)
    ("M56", "c142_confirm_separating_arm_averaging_not_cells_literal", "M56_L21", "(40 : ℕ)", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["cells_or_averaging", "n"], 0.0, "t4_confirm.cells_or_averaging.n"),
    ("M56", "c142_confirm_separating_arm_averaging_not_cells_literal", "M56_L22", "(11108 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["cells_or_averaging", "gain_3cells", "mean"], 5.1e-7, "t4_confirm.gain_3cells.mean"),
    ("M56", "c142_confirm_separating_arm_averaging_not_cells_literal", "M56_L23", "(11164 : ℝ) / 1000000", "PR142_confirm",
     "results/t4_confirm_k562_20261207_result.json", ["cells_or_averaging", "gain_3seeds_cell0", "mean"], 5.1e-7, "t4_confirm.gain_3seeds_cell0.mean"),
    # T06: d182_cesc_greedy_module_null_ratio_and_floor_literal (3)
    ("M56", "d182_cesc_greedy_module_null_ratio_and_floor_literal", "M56_L24", "(711905 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test1_cesc_module_null_07_1", "observed", "mean_delta_kappa"], 5.1e-5, "d182.cesc.obs_mean_delta_kappa"),
    ("M56", "d182_cesc_greedy_module_null_ratio_and_floor_literal", "M56_L25", "(121451 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test1_cesc_module_null_07_1", "structure_matched_module_null", "mean_delta_kappa"], 5.1e-5, "d182.cesc.matched_null_mean"),
    ("M56", "d182_cesc_greedy_module_null_ratio_and_floor_literal", "M56_L26", "(1 : ℝ) / 201", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test1_cesc_module_null_07_1", "structure_matched_module_null", "empirical_p_upper"], 1e-12, "d182.cesc.matched_emp_p"),
    # T07: d182_kirp_v699_primary_chr_null_and_sd_inflation_literal (5)
    ("M56", "d182_kirp_v699_primary_chr_null_and_sd_inflation_literal", "M56_L27", "(736089 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "observed", "mean_delta_kappa"], 5.1e-5, "d182.kirp699.obs_mean_delta_kappa"),
    ("M56", "d182_kirp_v699_primary_chr_null_and_sd_inflation_literal", "M56_L28", "(442545 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "structure_matched_chromosome_null", "mean_delta_kappa"], 5.1e-5, "d182.kirp699.chr_null_mean"),
    ("M56", "d182_kirp_v699_primary_chr_null_and_sd_inflation_literal", "M56_L29", "(70312 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "structure_matched_chromosome_null", "sd_delta_kappa"], 5.1e-5, "d182.kirp699.chr_null_sd"),
    ("M56", "d182_kirp_v699_primary_chr_null_and_sd_inflation_literal", "M56_L30", "(39683 : ℝ) / 10000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "sensitivity_comparators", "unstructured_random_sd_delta_kappa"], 5.1e-5, "d182.kirp699.unstruct_sd"),
    ("M56", "d182_kirp_v699_primary_chr_null_and_sd_inflation_literal", "M56_L81", "(1 : ℝ) / 201", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "structure_matched_chromosome_null", "empirical_p_upper"], 1e-12, "d182.kirp699.chr_null_emp_p"),
    # T08: d182_kirp_v1420_universe_expansion_flip_literal (4)
    ("M56", "d182_kirp_v1420_universe_expansion_flip_literal", "M56_L31", "(699 : ℕ)", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "universe", "n_total_nodes"], 0.0, "d182.kirp699.n_total_nodes"),
    ("M56", "d182_kirp_v1420_universe_expansion_flip_literal", "M56_L32", "1420", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "expanded_universe_sensitivity", "n_total_nodes"], 0.0, "d182.kirp1420.n_total_nodes"),
    ("M56", "d182_kirp_v1420_universe_expansion_flip_literal", "M56_L33", "(70 : ℝ) / 201", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "expanded_universe_sensitivity", "chr_matched_emp_p_upper"], 1e-12, "d182.kirp1420.chr_matched_emp_p"),
    ("M56", "d182_kirp_v1420_universe_expansion_flip_literal", "M56_L34", "(79003 : ℝ) / 100000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_b_test2_kirp_chromosome_null_07_1", "expanded_universe_sensitivity", "mwu_vs_bg_p"], 5.1e-6, "d182.kirp1420.mwu_vs_bg_p"),
    # T09: d182_d180_narrow_margin_below_005_literal (3)
    ("M56", "d182_d180_narrow_margin_below_005_literal", "M56_L35", "-((167887 : ℝ) / 100000)", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_a_curvature_family_close_07_2", "d180_cna_obs"], 5.1e-6, "d182.d180_cna_obs"),
    ("M56", "d182_d180_narrow_margin_below_005_literal", "M56_L36", "-((163335 : ℝ) / 100000)", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_a_curvature_family_close_07_2", "d180_cna_null_min"], 5.1e-6, "d182.d180_cna_null_min"),
    ("M56", "d182_d180_narrow_margin_below_005_literal", "M56_L37", "(4552 : ℝ) / 100000", "D182",
     "results/ext_d182_curvature_close_and_structure_matched_nulls.json",
     ["part_a_curvature_family_close_07_2", "d180_cna_margin_beyond_min_null"], 1.1e-5, "d182.d180_cna_margin"),
    # T10: d183_pooled_loo_gain_and_wilcoxon_non_sig_literal (7)
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L38", "14", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "n_units"], 0.0, "d183.pooled.n_units"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L39", "9", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "LOO_NoModel", "wins_pos_tv"], 0.0, "d183.loo.wins_pos_tv"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L40", "5", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "LOO_NoModel", "losses_tv"], 0.0, "d183.loo.losses_tv"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L41", "(37056 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "models", "LOO_NoModel", "mean_tv"], 5.1e-6, "d183.pooled.LOO_mean_tv"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L42", "(30171 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "models", "OrgaGemma_v3_Biop_Fine", "mean_tv"], 5.1e-6, "d183.pooled.v3Biop_mean_tv"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L43", "(6885 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "LOO_NoModel", "mean_tv_gain"], 5.1e-6, "d183.pooled.loo_tv_gain"),
    ("M56", "d183_pooled_loo_gain_and_wilcoxon_non_sig_literal", "M56_L44", "(277 : ℝ) / 2048", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "LOO_NoModel", "wilcoxon_two_sided_p"], 1e-12, "d183.pooled.loo_wilcoxon_p"),
    # T11: d183_observable_matching_clin_vs_biop_penalty_literal (3)
    ("M56", "d183_observable_matching_clin_vs_biop_penalty_literal", "M56_L45", "12", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "OrgaGemma_v3_Clin_Fine", "wins_pos_tv"], 0.0, "d183.clin.wins_pos_tv"),
    ("M56", "d183_observable_matching_clin_vs_biop_penalty_literal", "M56_L46", "(43054 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "models", "OrgaGemma_v3_Clin_Fine", "mean_tv"], 5.1e-6, "d183.pooled.v3Clin_mean_tv"),
    ("M56", "d183_observable_matching_clin_vs_biop_penalty_literal", "M56_L47", "(12883 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "scope_pooled", "contrasts_v3_biop_over_comparators", "OrgaGemma_v3_Clin_Fine", "mean_tv_gain"], 1.1e-5, "d183.pooled.clin_tv_gain"),
    # T12: d183_within_coarse_organ_fine_null_rank44_literal (3)
    ("M56", "d183_within_coarse_organ_fine_null_rank44_literal", "M56_L48", "(1264 : ℝ) / 100000", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "null2_within_coarse_organ_perm", "obs_mean_tv_gain_vs_v2_all"], 5.1e-6, "d183.null2.obs_gain"),
    ("M56", "d183_within_coarse_organ_fine_null_rank44_literal", "M56_L49", "-((838 : ℝ) / 100000)", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "null2_within_coarse_organ_perm", "null_mean_tv_gain_vs_v2_all"], 5.1e-6, "d183.null2.null_mean"),
    ("M56", "d183_within_coarse_organ_fine_null_rank44_literal", "M56_L50", "(44 : ℝ) / 201", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "null2_within_coarse_organ_perm", "empirical_p_upper"], 1e-12, "d183.null2.empirical_p_upper"),
    # T13: d184_msk_met_auroc_ladder_and_null1_excess_literal (7)
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L51", "19991", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "n_patients"], 0.0, "d184.part_a.n_patients"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L52", "(73431 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "models", "M0_CoarseOrgan_Only", "mean_auroc"], 5.1e-6, "d184.M0_Coarse.mean_auroc"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L53", "(74378 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "models", "M1_FineSubtype_Only", "mean_auroc"], 5.1e-6, "d184.M1_Fine.mean_auroc"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L54", "(75604 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "models", "M3_v3_Genomic", "mean_auroc"], 5.1e-6, "d184.M3_Genomic.mean_auroc"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L55", "(1226 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "contrasts", "C3_Forward_Genomics_over_FineSubtype", "mean_delta_auroc"], 5.1e-6, "d184.C3.mean_delta_auroc"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L56", "(1167 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "contrasts", "C3_Forward_Genomics_over_FineSubtype", "null1_freq_matched_nondriver", "mean_delta_auroc"], 5.1e-6, "d184.C3.null1_mean"),
    ("M56", "d184_msk_met_auroc_ladder_and_null1_excess_literal", "M56_L57", "(18 : ℝ) / 201", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "contrasts", "C3_Forward_Genomics_over_FineSubtype", "null1_freq_matched_nondriver", "q_bh_auroc_m4"], 1e-12, "d184.C3.null1_q_bh_m4"),
    # T14: d184_chord_disjoint_auroc_ladder_and_tv_drop_literal (8)
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L58", "(2358 : ℕ)", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "n_eval_patients"], 0.0, "d184.chord.n_eval_patients"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L59", "(73332 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v2_Coarse", "macro_auroc"], 5.1e-6, "d184.chord.v2_Coarse.macro_auroc"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L60", "(74425 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v3_FineSubtype", "macro_auroc"], 5.1e-6, "d184.chord.v3_Fine.macro_auroc"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L61", "(77650 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v3_Genomic", "macro_auroc"], 5.1e-6, "d184.chord.v3_Genomic.macro_auroc"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L62", "(4318 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "contrasts", "v3_Genomic_minus_v2_Coarse", "delta_macro_auroc"], 5.1e-6, "d184.chord.delta_v3G_v2C"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L63", "(11550 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v2_Coarse", "weighted_subtype_tv"], 5.1e-6, "d184.chord.v2_Coarse.tv"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L64", "(10240 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v3_FineSubtype", "weighted_subtype_tv"], 5.1e-6, "d184.chord.v3_Fine.tv"),
    ("M56", "d184_chord_disjoint_auroc_ladder_and_tv_drop_literal", "M56_L65", "(9921 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "models", "v3_Genomic", "weighted_subtype_tv"], 5.1e-6, "d184.chord.v3_Genomic.tv"),
    # T15: d184_n5_wilcoxon_floor_07_4_and_null2_q4_literal (3)
    ("M56", "d184_n5_wilcoxon_floor_07_4_and_null2_q4_literal", "M56_L66", "(1 : ℝ) / 16", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "wilcoxon_n5_floor_07_4"], 0.0, "d184.wilcoxon_n5_floor"),
    ("M56", "d184_n5_wilcoxon_floor_07_4_and_null2_q4_literal", "M56_L67", "(25 : ℝ) / 100000", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "contrasts", "C3_Forward_Genomics_over_FineSubtype", "null2_within_subtype_shuffle", "mean_delta_auroc"], 5.1e-6, "d184.C3.null2_mean"),
    ("M56", "d184_n5_wilcoxon_floor_07_4_and_null2_q4_literal", "M56_L68", "(2 : ℝ) / 201", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "contrasts", "C3_Forward_Genomics_over_FineSubtype", "null2_within_subtype_shuffle", "q_bh_auroc_m4"], 1e-12, "d184.C3.null2_q_bh_m4"),
    # T16-T20: D185 & cross-wave ledger (12 literals -> total M56 = 81)
    ("M56", "d185_transcription_130_sum_and_zero_error_literal", "M56_L69", "47", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["transcription_audit_07_3", "m54_matched"], 0.0, "d185.m54_matched"),
    ("M56", "d185_transcription_130_sum_and_zero_error_literal", "M56_L70", "83", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["transcription_audit_07_3", "m55_matched"], 0.0, "d185.m55_matched"),
    ("M56", "d185_transcription_130_sum_and_zero_error_literal", "M56_L71", "130", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["transcription_audit_07_3", "total_matched"], 0.0, "d185.total_matched"),
    ("M56", "d185_sensitivity_single_digit_detection_literal", "M56_L72", "(129 : ℝ) / 130", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["transcription_audit_07_3", "sensitivity_check", "perturbed_matched"], 0.0, "d185.sensitivity.perturbed_matched_ratio"),
    ("M56", "cumulative_56module_library_and_v4341_counts_literal", "M56_L73", "(55 : ℕ)", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["library_summary", "cumulative_modules"], 0.0, "d185.cumulative_modules"),
    ("M56", "cumulative_56module_library_and_v4341_counts_literal", "M56_L74", "(910 : ℕ)", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["library_summary", "cumulative_public_theorems_and_lemmas"], 0.0, "d185.cumulative_theorems"),
    ("M56", "cumulative_56module_library_and_v4341_counts_literal", "M56_L75", "(298 : ℕ)", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["library_summary", "cumulative_public_definitions"], 0.0, "d185.cumulative_defs"),
    ("M56", "d185_similarity_headroom_strictly_below_caps_literal", "M56_L76", "(3793 : ℝ) / 10000", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_default"], 5.1e-5, "d185.max_skel_default"),
    ("M56", "d185_similarity_headroom_strictly_below_caps_literal", "M56_L77", "(3714 : ℝ) / 10000", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_normalized"], 5.1e-5, "d185.max_skel_norm"),
    ("M56", "d185_similarity_headroom_strictly_below_caps_literal", "M56_L78", "(6154 : ℝ) / 10000", "D185",
     "results/ext_d185_lean4_v4341_55module_transcription_checked.json",
     ["prior_diff_and_declaration_audit", "max_statement_jaccard"], 5.1e-5, "d185.max_stmt_jaccard"),
    ("M56", "cross_wave_c142_and_d183_sample_totals_literal", "M56_L79", "500", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "harmonization_stats", "MET500", "n_total_samples"], 0.0, "d183.MET500.n_total_samples"),
    ("M56", "cross_wave_c142_and_d183_sample_totals_literal", "M56_L80", "570", "D183",
     "results/ext_d183_orgagemma_v3_ontology_met500_pog570.json",
     ["part_b_external_transfer_met500_pog570", "harmonization_stats", "POG570", "n_total_samples"], 0.0, "d183.POG570.n_total_samples"),
]



def run_stage0_cohort_counts(load_json, load_psv) -> dict:
    """Stage 0 (12-3): Mechanically rebuild & verify cohort filters and complete-patient counts."""
    checks = []

    def rec(cid, pkg, cohort, filt, source_ref, rebuilt_val, expected_val):
        r_i = int(rebuilt_val)
        e_i = int(expected_val)
        checks.append({
            "check_id": cid,
            "stage": "stage0_cohort_counts",
            "merged_package": pkg,
            "cohort": cohort,
            "inclusion_filter": filt,
            "source_ref": source_ref,
            "rebuilt_count": r_i,
            "expected_count": e_i,
            "abs_diff": abs(r_i - e_i),
            "matched": bool(r_i == e_i),
        })

    # --- D186 BeatAML (225 patients, 6 targets) + PR #142 K562 (180 + 64 = 244, 0 overlap) ---
    p186 = "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer_summary.psv"
    j186 = "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json"
    r186 = parse_psv_rows(load_psv("D186", p186))
    o186 = load_json(j186)
    c1 = load_json("results/t4_confirm_k562_20261207_result.json")
    c2 = load_json("results/t4_replicate_k562_cell0_20261207_result.json")

    beat_pt_rows = [r for r in r186 if r["record_type"] == "part_b_per_target"]
    beat_targets = sorted(set(r["entity_or_target"] for r in beat_pt_rows))
    beat_n_vals = sorted(set(int(r["n_units"]) for r in beat_pt_rows))
    beat_n_rebuilt = beat_n_vals[0] if len(beat_n_vals) == 1 else -1
    beat_n_json = int(o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top32"]["n_patients"])
    rec("S0_01", "D186", "aml_ohsu_2018_BeatAML",
        "RNA-seq CPM intersect WES intersect all 6 myeloid targets non-null (1:1 patients)",
        f"{p186}:part_b_per_target.n_units", beat_n_rebuilt, beat_n_json)
    rec("S0_02", "D186", "aml_ohsu_2018_BeatAML",
        "Distinct complete myeloid clinical & somatic targets in BeatAML 5-fold CV",
        f"{p186}:part_b_per_target.entity_or_target", len(beat_targets),
        len(o186["part_b_beataml_myeloid_transfer"]["target_metadata"]))

    k562_conf_n = len(c1["per_perturbation_r"]["model"])
    k562_rep_n = len(c2["per_perturbation_r"]["model"])
    k562_psv_pool = [int(r["n_units"]) for r in r186 if r["record_type"] == "part_a_cellgemma_contrast" and r["scope"] == "Pooled_244"]
    rec("S0_03", "D186/PR142", "K562_PerturbSeq_Confirm",
        "Complete K562 knockdowns in merged #142 t4_confirm_k562_20261207_result.json",
        "results/t4_confirm_k562_20261207_result.json:per_perturbation_r.model",
        k562_conf_n, o186["part_a_cellgemma_k562_pooled_audit"]["n_confirm_genes"])
    rec("S0_04", "D186/PR142", "K562_PerturbSeq_Repeat",
        "Complete K562 knockdowns in merged #142 t4_replicate_k562_cell0_20261207_result.json",
        "results/t4_replicate_k562_cell0_20261207_result.json:per_perturbation_r.model",
        k562_rep_n, o186["part_a_cellgemma_k562_pooled_audit"]["n_second_set_genes"])
    rec("S0_05", "D186/PR142", "K562_PerturbSeq_Pooled",
        "Strictly disjoint pooled K562 knockdowns (180 confirm + 64 repeat, 0 overlap)",
        f"{p186}:part_a_cellgemma_contrast(Pooled_244).n_units",
        k562_psv_pool[0] if (k562_psv_pool and len(set(k562_psv_pool)) == 1 and k562_psv_pool[0] == k562_conf_n + k562_rep_n) else -1,
        o186["part_a_cellgemma_k562_pooled_audit"]["n_pooled_unique_genes"])

    # --- D188 LAML (163 complete patients, 6 targets, 42 silencing genes in V=600 & V=1200) ---
    p188 = "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity_summary.psv"
    j188 = "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json"
    r188 = parse_psv_rows(load_psv("D188", p188))
    o188 = load_json(j188)

    laml_t_rows = [r for r in r188 if r["record_type"] == "partA_observed_target_model"]
    laml_n_vals = sorted(set(int(r["n_units"]) for r in laml_t_rows))
    laml_targets = sorted(set(r["entity"] for r in laml_t_rows))
    rec("S0_06", "D188", "laml_tcga_pub",
        "HM450 intersect mRNA intersect GISTIC CNA intersect sequenced intersect all 6 targets non-null (1:1 patients)",
        f"{p188}:partA_observed_target_model.n_units",
        laml_n_vals[0] if len(laml_n_vals) == 1 else -1,
        o188["provenance"]["n_complete_patients"])
    rec("S0_07", "D188", "laml_tcga_pub",
        "Distinct complete myeloid targets in TCGA-LAML 5-fold CV",
        f"{p188}:partA_observed_target_model.entity",
        len(laml_targets), o188["part_a_multimodal_oos"]["n_targets"])

    sil_narrow = [r for r in r188 if r["record_type"] == "partB_gene_cis_rho" and r["universe"] == "V_narrow_600" and r["model_or_contrast"] == "silencing_panel"]
    v_narrow_all = [r for r in r188 if r["record_type"] == "partB_gene_cis_rho" and r["universe"] == "V_narrow_600"]
    v_broad_all = [r for r in r188 if r["record_type"] == "partB_gene_cis_rho" and r["universe"] == "V_broad_1200"]
    rec("S0_08", "D188", "laml_tcga_pub_PartB",
        "Complete curated AML promoter-silencing genes with finite HM450 & mRNA",
        f"{p188}:partB_gene_cis_rho(V_narrow_600,silencing_panel)",
        len(sil_narrow), o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_narrow_600"]["n_silencing_genes"])
    rec("S0_09", "D188", "laml_tcga_pub_PartB",
        "Narrow gene universe card(V_narrow) (42 silencing + 558 background)",
        f"{p188}:partB_gene_cis_rho(V_narrow_600)",
        len(v_narrow_all), o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_narrow_600"]["universe_size"])
    rec("S0_10", "D188", "laml_tcga_pub_PartB",
        "Broad gene universe card(V_broad) (42 silencing + 1158 background)",
        f"{p188}:partB_gene_cis_rho(V_broad_1200)",
        len(v_broad_all), o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_broad_1200"]["universe_size"])

    # --- D187 MSK-42 fine subtypes / 24 coarse organs + MET500 (500) + POG570 (570) ---
    p187 = "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil_summary.psv"
    j187 = "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json"
    r187 = parse_psv_rows(load_psv("D187", p187))
    o187 = load_json(j187)
    sub187 = [r for r in r187 if r["record_type"] == "part_a_subtype_anat_residual"]
    rec("S0_11", "D187", "MSK-MET_42_Subtypes",
        "MSK-MET fine subtypes with >=30 clinical & >=30 biopsy samples",
        f"{p187}:part_a_subtype_anat_residual",
        len(sub187), o187["part_a_anat_prior_and_seed_soil"]["n_major_subtypes"])
    rec("S0_12", "D187", "MSK-MET_Coarse_Organs",
        "Distinct coarse primary organ families spanning the 42 MSK-MET fine subtypes",
        f"{j187}:part_a_anat_prior_and_seed_soil.per_subtype_rows",
        len(set(x["coarse_organ"] for x in o187["part_a_anat_prior_and_seed_soil"]["per_subtype_rows"])),
        o187["part_a_anat_prior_and_seed_soil"]["n_unique_coarse_organs"])

    # --- D184 MSK-MET CV (19,991, min_subtype_n=100) & CHORD-only (2,358, 0 overlap) ---
    j184 = "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json"
    o184 = load_json(j184)
    rec("S0_13", "D184", "MSK-MET_CV_19991",
        "MSK-MET patients in fine subtypes with min_subtype_n >= 100 and complete 5-site labels",
        f"{j184}:part_a_msk_met_cv.n_patients",
        o184["part_a_msk_met_cv"]["n_patients"], 19991)
    chord_sub_sum = sum(int(r["n_eval"]) for r in o184["part_b_chord_transfer"]["per_subtype_rows"])
    rec("S0_14", "D184", "MSK-CHORD_Only_2358",
        "Strictly patient-disjoint MSK-CHORD-only patients (0 overlap with MSK-MET) summed across 10 shared fine subtypes",
        f"{j184}:part_b_chord_transfer.per_subtype_rows.n_eval",
        chord_sub_sum, o184["part_b_chord_transfer"]["n_eval_patients"])

    # --- D183 & D187 MET500 (500) + POG570 (570) external cohorts ---
    p183 = "results/ext_d183_orgagemma_v3_ontology_met500_pog570_summary.psv"
    r183 = parse_psv_rows(load_psv("D183", p183))
    units_183 = sorted(set((r["scope"], r["entity_or_subtype"]) for r in r183 if r["record_type"] == "partB_external_unit_model" and r["scope"] in ("MET500", "POG570")))
    rec("S0_15", "D183/D187", "MET500_External",
        "Unique MET500 metastatic biopsy patients (0 overlap with MSK-MET or POG570)",
        f"{j187}:provenance_and_overlap.met500_unique_patients",
        o187["provenance_and_overlap"]["met500_unique_patients"], 500)
    rec("S0_16", "D183/D187", "POG570_External_and_14Units",
        "Unique POG570 metastatic biopsy patients (570) + D183 14 pooled evaluation units verified in PSV",
        f"{j187}:provenance_and_overlap.pog570_unique_patients & {p183}:partB_external_unit_model",
        o187["provenance_and_overlap"]["pog570_unique_patients"] if len(units_183) == 14 else -1, 570)

    n_matched = sum(1 for c in checks if c["matched"])
    return {
        "n_matched": n_matched,
        "n_total": len(checks),
        "mismatches": len(checks) - n_matched,
        "passed": bool(n_matched == len(checks)),
        "rows": checks,
    }


def append_wave50_stage1_checks(stage1: dict, load_json, load_psv) -> dict:
    """Extend Stage 1 (48 D178-D184 checks) with 18 Wave 50 (D186, D187, D188) PSV->JSON checks."""
    checks = list(stage1["rows"])

    def rec(cid, pkg, psv_path, jpath, metric_label, recomputed_val, json_val, tol=1e-7):
        r_f = float(recomputed_val)
        j_f = float(json_val)
        diff = abs(r_f - j_f)
        checks.append({
            "check_id": cid,
            "stage": "stage1_psv_to_json",
            "merged_package": pkg,
            "psv_path": psv_path,
            "json_path": jpath,
            "metric_label": metric_label,
            "psv_recomputed": r_f,
            "json_value": j_f,
            "abs_diff": diff,
            "tol": tol,
            "matched": bool(diff <= tol),
        })

    # --- D186 (6 checks: S1_49..S1_54) ---
    p186 = "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer_summary.psv"
    j186 = "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json"
    r186 = parse_psv_rows(load_psv("D186", p186))
    o186 = load_json(j186)

    pool_c = [r for r in r186 if r["record_type"] == "part_a_cellgemma_contrast" and r["scope"] == "Pooled_244" and r["model_or_comparator"] == "CellGemma_3decodes_minus_LOO_ObservedMean"][0]
    rec("S1_49", "D186", p186, j186, "k562_pooled244_cellgemma_minus_loo",
        float(pool_c["metric_1"]),
        o186["part_a_cellgemma_k562_pooled_audit"]["contrasts_by_scope"]["Pooled_244"][0]["mean_diff"], 1e-7)

    t32_pt = [float(r["metric_1"]) for r in r186 if r["record_type"] == "part_b_per_target" and r["universe"] == "K562_Top32"]
    t32_obs = statistics.mean(t32_pt)
    rec("S1_50", "D186", p186, j186, "beataml_top32_obs_mean_r2",
        t32_obs, o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top32"]["headline_vs_matched_null"]["obs_mean_r2"], 1e-7)

    t32_nd = [float(r["metric_1"]) for r in r186 if r["record_type"] == "part_b_matched_null_pooled_draw" and r["universe"] == "K562_Top32"]
    rec("S1_51", "D186", p186, j186, "beataml_top32_matched_null_mean_r2",
        statistics.mean(t32_nd), o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top32"]["headline_vs_matched_null"]["null_mean_r2"], 1e-7)
    rec("S1_52", "D186", p186, j186, "beataml_top32_matched_null_emp_p",
        (sum(1 for x in t32_nd if x >= t32_obs) + 1) / (len(t32_nd) + 1),
        o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top32"]["headline_vs_matched_null"]["empirical_p_upper"], 1e-12)

    t64_pt = [float(r["metric_1"]) for r in r186 if r["record_type"] == "part_b_per_target" and r["universe"] == "K562_Top64"]
    t64_obs = statistics.mean(t64_pt)
    rec("S1_53", "D186", p186, j186, "beataml_top64_obs_mean_r2",
        t64_obs, o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top64"]["headline_vs_matched_null"]["obs_mean_r2"], 1e-7)
    t64_nd = [float(r["metric_1"]) for r in r186 if r["record_type"] == "part_b_matched_null_pooled_draw" and r["universe"] == "K562_Top64"]
    rec("S1_54", "D186", p186, j186, "beataml_top64_matched_null_mean_r2",
        statistics.mean(t64_nd), o186["part_b_beataml_myeloid_transfer"]["universes"]["K562_Top64"]["headline_vs_matched_null"]["null_mean_r2"], 1e-7)

    # --- D187 (6 checks: S1_55..S1_60) ---
    p187 = "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil_summary.psv"
    j187 = "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json"
    r187 = parse_psv_rows(load_psv("D187", p187))
    o187 = load_json(j187)
    sub187 = [r for r in r187 if r["record_type"] == "part_a_subtype_anat_residual"]
    anat_tvs = [float(r["metric_1"]) for r in sub187]
    loo_tvs = [float(r["metric_2"]) for r in sub187]
    gains_187 = [float(r["metric_3"]) for r in sub187]
    rec("S1_55", "D187", p187, j187, "msk42_anat_prior_mean_tv",
        statistics.mean(anat_tvs), o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["mean_tv_anat"], 1e-7)
    rec("S1_56", "D187", p187, j187, "msk42_loo_mean_tv",
        statistics.mean(loo_tvs), o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["mean_tv_loo"], 1e-7)
    obs_gain187 = statistics.mean(gains_187)
    rec("S1_57", "D187", p187, j187, "msk42_anat_vs_loo_mean_tv_gain",
        obs_gain187, o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["mean_tv_gain"], 1e-7)
    rec("S1_58", "D187", p187, j187, "msk42_anat_vs_loo_wins",
        sum(1 for g in gains_187 if g > 0.0), o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["wins"], 0.0)
    cb_nd = [float(r["metric_1"]) for r in r187 if r["record_type"] == "part_a_coarse_block_null_draw"]
    rec("S1_59", "D187", p187, j187, "msk42_coarse_block_null_mean_gain",
        statistics.mean(cb_nd), o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["null_coarse_block_mean_gain"], 1e-7)
    rec("S1_60", "D187", p187, j187, "msk42_coarse_block_null_emp_p",
        (sum(1 for x in cb_nd if x >= obs_gain187) + 1) / (len(cb_nd) + 1),
        o187["part_a_anat_prior_and_seed_soil"]["headline_anat_vs_loo"]["empirical_p_upper"], 1e-12)

    # --- D188 (6 checks: S1_61..S1_66) ---
    p188 = "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity_summary.psv"
    j188 = "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json"
    r188 = parse_psv_rows(load_psv("D188", p188))
    o188 = load_json(j188)
    m1_32 = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partA_observed_target_model" and r["universe"] == "panel_32g" and r["model_or_contrast"] == "M1_Meth_Only"]
    rec("S1_61", "D188", p188, j188, "laml_32g_M1_Meth_Only_mean_rho",
        statistics.mean(m1_32), o188["part_a_multimodal_oos"]["universes"]["panel_32g"]["pooled_models"]["M1_Meth_Only"]["mean_rho"], 1e-7)
    c32_nd = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partA_pooled_contrast_null_draw" and r["universe"] == "panel_32g" and r["model_or_contrast"] == "M3_Iso-M0_CNA"]
    rec("S1_62", "D188", p188, j188, "laml_32g_M3_Iso_M0_CNA_null_mean",
        statistics.mean(c32_nd),
        [x for x in o188["part_a_multimodal_oos"]["universes"]["panel_32g"]["pooled_contrasts_reverse_first"] if x["contrast"] == "M3_Iso-M0_CNA"][0]["null_mean_delta"], 1e-7)
    c64_nd = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partA_pooled_contrast_null_draw" and r["universe"] == "panel_64g" and r["model_or_contrast"] == "M3_Iso-M0_CNA"]
    rec("S1_63", "D188", p188, j188, "laml_64g_M3_Iso_M0_CNA_null_mean",
        statistics.mean(c64_nd),
        [x for x in o188["part_a_multimodal_oos"]["universes"]["panel_64g"]["pooled_contrasts_reverse_first"] if x["contrast"] == "M3_Iso-M0_CNA"][0]["null_mean_delta"], 1e-7)
    sil_obs = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partB_gene_cis_rho" and r["universe"] == "V_narrow_600" and r["model_or_contrast"] == "silencing_panel"]
    sil_mean = statistics.mean(sil_obs)
    rec("S1_64", "D188", p188, j188, "laml_partB_42genes_obs_mean_rho",
        sil_mean, o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_narrow_600"]["obs_mean_rho"], 1e-7)
    vn_nd = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partB_matched_null_draw" and r["universe"] == "V_narrow_600"]
    rec("S1_65", "D188", p188, j188, "laml_partB_V600_matched_null_mean",
        statistics.mean(vn_nd), o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_narrow_600"]["matched_null_mean_rho"], 1e-7)
    vb_nd = [float(r["metric_1"]) for r in r188 if r["record_type"] == "partB_matched_null_draw" and r["universe"] == "V_broad_1200"]
    rec("S1_66", "D188", p188, j188, "laml_partB_V1200_matched_null_mean",
        statistics.mean(vb_nd), o188["part_b_epigenetic_silencing_sensitivity"]["universes"]["V_broad_1200"]["matched_null_mean_rho"], 1e-7)

    n_matched = sum(1 for c in checks if c["matched"])
    return {
        "n_matched": n_matched,
        "n_total": len(checks),
        "mismatches": len(checks) - n_matched,
        "max_abs_diff": max(c["abs_diff"] for c in checks),
        "passed": bool(n_matched == len(checks)),
        "rows": checks,
    }


CHECK_SPECS_M57 = [
    # T01: d186_pooled_244_k562_minus_loo_negative_literal
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_01", "180",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_confirm_genes"], 0.0, "d186.part_a.n_confirm_genes"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_02", "64",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_second_set_genes"], 0.0, "d186.part_a.n_second_set_genes"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_03", "0",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_overlap_genes"], 0.0, "d186.part_a.n_overlap_genes"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_04", "244",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_pooled_unique_genes"], 0.0, "d186.part_a.n_pooled_unique_genes"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_05", "(205278 : ℝ) / 1000000",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "target_mean_r"], 1e-6, "d186.pooled244.target_mean_r"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_06", "(210766 : ℝ) / 1000000",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "comp_mean_r"], 1e-6, "d186.pooled244.comp_mean_r"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_07", "-((5488 : ℝ) / 1000000)",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "mean_diff"], 1e-6, "d186.pooled244.mean_diff"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_08", "-((1477 : ℝ) / 1000000)",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "ci95_high"], 1e-6, "d186.pooled244.ci95_high"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_09", "90",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "wins"], 0.0, "d186.pooled244.wins"),
    ("M57", "d186_pooled_244_k562_minus_loo_negative_literal", "M57_10", "(1068 : ℝ) / 1000000",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "contrasts_by_scope", "Pooled_244", 0, "wilcoxon_p"], 1e-6, "d186.pooled244.wilcoxon_p"),

    # T02: d186_beataml_225_top32_vs_top64_null_bounds_literal
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_11", "6",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top32", "n_targets"], 0.0, "d186.beataml.n_targets"),
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_12", "225",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top32", "n_patients"], 0.0, "d186.beataml.n_patients"),
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_13", "81",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top32", "headline_vs_matched_null", "hits_upper"], 0.0, "d186.top32.hits_upper"),
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_14", "(252497 : ℝ) / 1000000",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top64", "headline_vs_matched_null", "obs_mean_r2"], 1e-6, "d186.top64.obs_mean_r2"),
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_15", "(283159 : ℝ) / 1000000",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top64", "headline_vs_matched_null", "null_mean_r2"], 1e-6, "d186.top64.null_mean_r2"),
    ("M57", "d186_beataml_225_top32_vs_top64_null_bounds_literal", "M57_16", "171",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top64", "headline_vs_matched_null", "hits_upper"], 0.0, "d186.top64.hits_upper"),

    # T03: d187_msk42_anat_prior_vs_loo_tv_gain_literal
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_17", "24",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "n_unique_coarse_organs"], 0.0, "d187.n_unique_coarse_organs"),
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_18", "42",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "n_major_subtypes"], 0.0, "d187.n_major_subtypes"),
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_19", "(204589 : ℝ) / 1000000",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "headline_anat_vs_loo", "mean_tv_anat"], 1e-6, "d187.mean_tv_anat"),
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_20", "(256176 : ℝ) / 1000000",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "headline_anat_vs_loo", "mean_tv_loo"], 1e-6, "d187.mean_tv_loo"),
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_21", "31",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "headline_anat_vs_loo", "wins"], 0.0, "d187.wins"),
    ("M57", "d187_msk42_anat_prior_vs_loo_tv_gain_literal", "M57_22", "(191811 : ℝ) / 1000000",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["msk_nested_cv_blend_tuning", "lambda_star_msk_cv_tv"], 1e-6, "d187.lambda_star_msk_cv_tv"),

    # T04: d188_laml_163_meth_only_and_reverse_cna_null_literal
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_23", "163",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_complete_patients"], 0.0, "d188.n_complete_patients"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_24", "200",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_sequenced_samples"], 0.0, "d188.n_sequenced_samples"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_25", "(403641 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_32g", "pooled_models", "M1_Meth_Only", "null_mean_rho"], 1e-6, "d188.32g.M1_Meth.null_mean_rho"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_26", "(482435 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_32g", "pooled_models", "M1_Meth_Only", "mean_rho"], 1e-6, "d188.32g.M1_Meth.mean_rho"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_27", "(373977 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_32g", "pooled_contrasts_reverse_first", ("find", "contrast", "M3_Iso-M0_CNA"), "mean_delta_rho"], 1e-6, "d188.32g.M3_Iso-M0_CNA.obs"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_28", "(389653 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_32g", "pooled_contrasts_reverse_first", ("find", "contrast", "M3_Iso-M0_CNA"), "null_mean_delta"], 1e-6, "d188.32g.M3_Iso-M0_CNA.null"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_29", "(367195 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_64g", "pooled_contrasts_reverse_first", ("find", "contrast", "M3_Iso-M0_CNA"), "mean_delta_rho"], 1e-6, "d188.64g.M3_Iso-M0_CNA.obs"),
    ("M57", "d188_laml_163_meth_only_and_reverse_cna_null_literal", "M57_30", "(428249 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_a_multimodal_oos", "universes", "panel_64g", "pooled_contrasts_reverse_first", ("find", "contrast", "M3_Iso-M0_CNA"), "null_mean_delta"], 1e-6, "d188.64g.M3_Iso-M0_CNA.null"),

    # T05: d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_31", "42",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_narrow_600", "n_silencing_genes"], 0.0, "d188.partB.n_silencing_genes"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_32", "600",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_narrow_600", "universe_size"], 0.0, "d188.partB.V_narrow_600"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_33", "1200",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_broad_1200", "universe_size"], 0.0, "d188.partB.V_broad_1200"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_34", "-((336847 : ℝ) / 1000000)",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_narrow_600", "obs_mean_rho"], 1e-6, "d188.partB.obs_mean_rho"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_35", "-((272281 : ℝ) / 1000000)",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_narrow_600", "matched_null_mean_rho"], 1e-6, "d188.partB.V600.matched_null"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_36", "(468432 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_narrow_600", "mwu_p_two_sided"], 1e-6, "d188.partB.V600.mwu_p"),
    ("M57", "d188_laml_silencing_42_narrow_vs_broad_mwu_flip_literal", "M57_37", "(8839 : ℝ) / 1000000",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["part_b_epigenetic_silencing_sensitivity", "universes", "V_broad_1200", "mwu_p_two_sided"], 1e-6, "d188.partB.V1200.mwu_p"),

    # T06: d189_end_to_end_259_sum_and_zero_mismatch_literal
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_38", "47",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "stage2_json_to_lean", "m54_matched"], 0.0, "d189.stage2.m54_matched"),
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_39", "83",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "stage2_json_to_lean", "m55_matched"], 0.0, "d189.stage2.m55_matched"),
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_40", "81",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "stage2_json_to_lean", "m56_matched"], 0.0, "d189.stage2.m56_matched"),
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_41", "211",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "stage2_json_to_lean", "n_matched"], 0.0, "d189.stage2.n_matched"),
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_42", "48",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "stage1_psv_to_json", "n_matched"], 0.0, "d189.stage1.n_matched"),
    ("M57", "d189_end_to_end_259_sum_and_zero_mismatch_literal", "M57_43", "259",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["end_to_end_verifier_10_3", "total_end_to_end_matched"], 0.0, "d189.total_end_to_end_matched"),

    # T07: d183_d184_d187_cross_cohort_patient_counts_literal
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_44", "100",
     "D184", "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "min_subtype_n"], 0.0, "d184.min_subtype_n"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_45", "19991",
     "D184", "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "n_patients"], 0.0, "d184.n_patients"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_46", "2358",
     "D184", "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "n_eval_patients"], 0.0, "d184.chord.n_eval_patients"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_47", "500",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["provenance_and_overlap", "met500_unique_patients"], 0.0, "d187.met500_unique_patients"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_48", "570",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["provenance_and_overlap", "pog570_unique_patients"], 0.0, "d187.pog570_unique_patients"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_49", "42",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "n_major_subtypes"], 0.0, "d187.t7.n_major_subtypes"),
    ("M57", "d183_d184_d187_cross_cohort_patient_counts_literal", "M57_50", "24",
     "D187", "results/ext_d187_orgagemma_v3_anat_prior_and_seed_soil.json",
     ["part_a_anat_prior_and_seed_soil", "n_unique_coarse_organs"], 0.0, "d187.t7.n_unique_coarse_organs"),

    # T08: wave50_cohort_retention_ratios_unit_bounds_literal
    ("M57", "wave50_cohort_retention_ratios_unit_bounds_literal", "M57_51", "163",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_complete_patients"], 0.0, "d188.t8.n_complete_patients"),
    ("M57", "wave50_cohort_retention_ratios_unit_bounds_literal", "M57_52", "200",
     "D188", "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_sequenced_samples"], 0.0, "d188.t8.n_sequenced_samples"),
    ("M57", "wave50_cohort_retention_ratios_unit_bounds_literal", "M57_53", "180",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_confirm_genes"], 0.0, "d186.t8.n_confirm_genes"),
    ("M57", "wave50_cohort_retention_ratios_unit_bounds_literal", "M57_54", "244",
     "D186", "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_a_cellgemma_k562_pooled_audit", "n_pooled_unique_genes"], 0.0, "d186.t8.n_pooled_unique_genes"),

    # T09: cumulative_57module_library_and_v4341_counts_literal
    ("M57", "cumulative_57module_library_and_v4341_counts_literal", "M57_55", "56",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["library_summary", "cumulative_modules"], 0.0, "d189.cumulative_modules"),
    ("M57", "cumulative_57module_library_and_v4341_counts_literal", "M57_56", "930",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["library_summary", "cumulative_public_theorems_and_lemmas"], 0.0, "d189.cumulative_theorems"),
    ("M57", "cumulative_57module_library_and_v4341_counts_literal", "M57_57", "308",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["library_summary", "cumulative_public_definitions"], 0.0, "d189.cumulative_defs"),
    ("M57", "cumulative_57module_library_and_v4341_counts_literal", "M57_58", "4",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["library_summary", "prior_public_structures_count"], 0.0, "d189.prior_public_structures_count"),

    # T10: d189_similarity_headroom_and_axioms_60_literal
    ("M57", "d189_similarity_headroom_and_axioms_60_literal", "M57_59", "(3158 : ℝ) / 10000",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_default"], 1e-4, "d189.max_skeleton_jaccard_default"),
    ("M57", "d189_similarity_headroom_and_axioms_60_literal", "M57_60", "(3714 : ℝ) / 10000",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["prior_diff_and_declaration_audit", "max_skeleton_jaccard_normalized"], 1e-4, "d189.max_skeleton_jaccard_normalized"),
    ("M57", "d189_similarity_headroom_and_axioms_60_literal", "M57_61", "(6500 : ℝ) / 10000",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["prior_diff_and_declaration_audit", "max_statement_jaccard"], 1e-4, "d189.max_statement_jaccard"),
    ("M57", "d189_similarity_headroom_and_axioms_60_literal", "M57_62", "20",
     "D189", "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json",
     ["library_summary", "new_public_theorems_and_lemmas"], 0.0, "d189.new_public_theorems_and_lemmas"),
]



# =============================================================================
# D197 FIVE-STAGE EXTENSION (REV-2026-12-08-01 / 01-3 + Wave 51 + Module #58)
# =============================================================================

SOURCE_TOTALS_RECEIPT_CANONICAL = '{"cbioportal_api_base":"https://www.cbioportal.org/api/studies","cbioportal_studies":{"acc_tcga_pan_can_atlas_2018":92,"aml_ohsu_2018":672,"brca_mbcproject_2022":379,"esca_tcga_pan_can_atlas_2018":182,"laml_tcga_pub":200,"meso_tcga_pan_can_atlas_2018":87,"metastatic_solid_tumors_mich_2017":500,"msk_chord_2024":25040,"msk_met_2021":25775,"pcpg_tcga_pan_can_atlas_2018":178,"pog570_bcgsc_2020":570,"tgct_tcga_pan_can_atlas_2018":149},"generated_date":"2026-12-08","merged_pr142_k562_pooled":244,"origin_main_commit":"6ac035c2a1d3b173628ad56e5cbb24735b6c59a0","riihimaki_2018_pmc6246954_md5":"0bd85829a7704e390776d76915f22e07","schema":"organon_01_3_source_totals_receipt_v2_wave52"}'
SOURCE_TOTALS_RECEIPT_SHA256 = '25666411c88bf5726d4d433be6051e4cc36fc1855d1d4eb0b2585b890375c4bd'

CHECK_SPECS_M58 = [
    # Theorem 1: source_totals_five_cbioportal_cohorts_literal
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_mbc_src", "379", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["provenance_and_overlap", "brca_mbcproject_2022", "samples_expected"], 0.0, "d190.mbc.samples_expected"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_mbc_ret", "166", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b1_mbcproject_2022", "cohort_filter_chain_12_3", "anytime_mapped_ge1_site_patients"], 0.0, "d190.mbc.anytime_166"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_esca_src", "182", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["provenance", "n_all_samples"], 0.0, "d192.esca.n_all_samples"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_esca_ret", "181", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["provenance", "n_complete_patients"], 0.0, "d192.esca.n_complete_patients"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_laml_src", "200", "D188",
     "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_sequenced_samples"], 0.0, "d188.laml.n_sequenced_samples"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_laml_ret", "163", "D188",
     "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
     ["provenance", "n_complete_patients"], 0.0, "d188.laml.n_complete_patients"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_beat_src", "672", "D186",
     "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "clinical_provenance_15_3", "all_sample_count_declared"], 0.0, "d186.beataml.all_sample_count"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_beat_ret", "225", "D186",
     "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
     ["part_b_beataml_myeloid_transfer", "universes", "K562_Top32", "n_patients"], 0.0, "d186.beataml.n_patients"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_msk_src", "25775", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["provenance_and_overlap", "msk_met_2021", "samples_expected"], 0.0, "d190.msk_met.samples_expected"),
    ("M58", "source_totals_five_cbioportal_cohorts_literal", "M58_T01_msk_ret", "19991", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_a_msk_met_cv", "n_patients"], 0.0, "d184.part_a.n_patients"),

    # Theorem 2: source_totals_chord_met500_pog570_k562_literal
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_chord_src", "25040", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["provenance_and_overlap", "msk_chord_2024", "samples_expected"], 0.0, "d190.msk_chord.samples_expected"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_chord_ret", "2358", "D184",
     "results/ext_d184_orgagemma_v3_genomic_and_chord_transfer.json",
     ["part_b_chord_transfer", "n_eval_patients"], 0.0, "d184.chord.n_eval_patients"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_met500_src", "500", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["provenance_and_overlap", "metastatic_solid_tumors_mich_2017", "samples_expected"], 0.0, "d190.met500.samples_expected"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_pog570_src", "570", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["provenance_and_overlap", "pog570_bcgsc_2020", "samples_expected"], 0.0, "d190.pog570.samples_expected"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_k562_conf", "180", "D191",
     "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json",
     ["part_a_cellgemma_diagnosis", "n_confirm_180"], 0.0, "d191.k562.n_confirm_180"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_k562_rep", "64", "D191",
     "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json",
     ["part_a_cellgemma_diagnosis", "n_cell0_64"], 0.0, "d191.k562.n_cell0_64"),
    ("M58", "source_totals_chord_met500_pog570_k562_literal", "M58_T02_k562_pool", "244", "D191",
     "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json",
     ["part_a_cellgemma_diagnosis", "n_pooled_244"], 0.0, "d191.k562.n_pooled_244"),

    # Theorem 3: d190_entropy_null1_null2_vs_anatprior_literal
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_anat_tv", "(204589 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "observed_anat_vs_loo", "mean_tv_anat"], 1e-6, "d190.part_a.mean_tv_anat"),
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_null1_tv", "(244316 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "null_1_marginal_entropy_wrong_drainage", "mean_tv"], 1e-6, "d190.part_a.null1_mean_tv"),
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_null1_excess", "(39727 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "null_1_marginal_entropy_wrong_drainage", "anat_excess_over_null1"], 1e-6, "d190.part_a.anat_excess_over_null1"),
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_null2_tv", "(252484 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "null_2_within_cavity_archetype_perm", "mean_tv"], 1e-6, "d190.part_a.null2_mean_tv"),
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_null2_excess", "(47895 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "null_2_within_cavity_archetype_perm", "anat_excess_over_null2"], 1e-6, "d190.part_a.anat_excess_over_null2"),
    ("M58", "d190_entropy_null1_null2_vs_anatprior_literal", "M58_T03_loo_tv", "(256176 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_a_strict_nulls_12_1", "observed_anat_vs_loo", "mean_tv_loo"], 1e-6, "d190.part_a.mean_tv_loo"),

    # Theorem 4: d190_mbcproject_anytime_and_riihimaki_exp12_literal
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_mbc_phys", "(45005 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b1_mbcproject_2022", "anytime_prd_primary", "all_mapped_patients", "models_strongest_first", 0, "cohort_agg_tv"], 1e-6, "d190.mbc.anytime.physblend_tv"),
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_mbc_anat", "(64362 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b1_mbcproject_2022", "anytime_prd_primary", "all_mapped_patients", "models_strongest_first", 1, "cohort_agg_tv"], 1e-6, "d190.mbc.anytime.anatprior_tv"),
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_mbc_loo", "(272862 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b1_mbcproject_2022", "anytime_prd_primary", "all_mapped_patients", "models_strongest_first", 7, "cohort_agg_tv"], 1e-6, "d190.mbc.anytime.loo_tv"),
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_rii_phys", "(129091 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b2_riihimaki_2018", "Expanded_12", "models_strongest_first", 0, "mean_tv"], 1e-6, "d190.riihimaki.exp12.physblend_tv"),
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_rii_anat", "(167829 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b2_riihimaki_2018", "Expanded_12", "models_strongest_first", 5, "mean_tv"], 1e-6, "d190.riihimaki.exp12.anatprior_tv"),
    ("M58", "d190_mbcproject_anytime_and_riihimaki_exp12_literal", "M58_T04_rii_loo", "(337432 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b2_riihimaki_2018", "Expanded_12", "models_strongest_first", 7, "mean_tv"], 1e-6, "d190.riihimaki.exp12.loo_tv"),

    # Theorem 5: d190_external_chord_vs_met500_pog570_literal
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_chord_lam0", "(217831 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "CHORD_ONLY_min50", "lambda_curve", 0, "mean_tv"], 1e-6, "d190.chord_min50.lam0_tv"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_chord_loo", "(392554 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "CHORD_ONLY_min50", "loo_mean_tv"], 1e-6, "d190.chord_min50.loo_tv"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_chord_gain", "(174723 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "CHORD_ONLY_min50", "lambda_curve", 0, "mean_gain_vs_loo"], 1e-6, "d190.chord_min50.gain_vs_loo"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_chord_wilc", "(15625 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "CHORD_ONLY_min50", "lambda_curve", 0, "wilcoxon_p_vs_loo"], 1e-6, "d190.chord_min50.wilcoxon_p"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_metpog_lam0", "(368388 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "MET500_POG570_min8", "lambda_curve", 0, "mean_tv"], 1e-6, "d190.met500_pog570_min8.lam0_tv"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_metpog_loo", "(370563 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "MET500_POG570_min8", "loo_mean_tv"], 1e-6, "d190.met500_pog570_min8.loo_tv"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_metpog_gain", "(2175 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "MET500_POG570_min8", "lambda_curve", 0, "mean_gain_vs_loo"], 1e-6, "d190.met500_pog570_min8.gain_vs_loo"),
    ("M58", "d190_external_chord_vs_met500_pog570_literal", "M58_T05_metpog_wilc", "(807739 : ℝ) / 1000000", "D190",
     "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
     ["part_b3_external_biopsy_lambda", "scopes", "MET500_POG570_min8", "lambda_curve", 0, "wilcoxon_p_vs_loo"], 1e-6, "d190.met500_pog570_min8.wilcoxon_p"),

    # Theorem 6: d192_esca_split_edge_bf_and_m4_flip_literal
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_escc", "94", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["provenance", "n_escc"], 0.0, "d192.esca.n_escc"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_eac", "87", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["provenance", "n_eac"], 0.0, "d192.esca.n_eac"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_esca_all", "182", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["provenance", "n_all_samples"], 0.0, "d192.esca.n_all_samples"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_del_cross", "-((567143 : ℝ) / 1000000)", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "Delaunay", "edge_metrics", "edge_balanced_forman", "obs_cross_edge_mean"], 1e-6, "d192.del.edge_bf.cross_mean"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_del_same", "(96853 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "Delaunay", "edge_metrics", "edge_balanced_forman", "obs_same_edge_mean"], 1e-6, "d192.del.edge_bf.same_mean"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_del_diff", "-((663996 : ℝ) / 1000000)", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "Delaunay", "edge_metrics", "edge_balanced_forman", "obs_diff_cross_minus_same"], 1e-6, "d192.del.edge_bf.diff"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_knn_cross", "(390833 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "kNN_k8", "edge_metrics", "edge_balanced_forman", "obs_cross_edge_mean"], 1e-6, "d192.knn.edge_bf.cross_mean"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_knn_same", "(729466 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "kNN_k8", "edge_metrics", "edge_balanced_forman", "obs_same_edge_mean"], 1e-6, "d192.knn.edge_bf.same_mean"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_knn_diff", "-((338633 : ℝ) / 1000000)", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_b_riesz_a2_manifold", "graphs", "kNN_k8", "edge_metrics", "edge_balanced_forman", "obs_diff_cross_minus_same"], 1e-6, "d192.knn.edge_bf.diff"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_m4_rank32", "1", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "32g", "contrasts", "M4_RNA_Plus_Meth-M2_RNA", "rank"], 0.0, "d192.32g.m4_m2.rank"),
    ("M58", "d192_esca_split_edge_bf_and_m4_flip_literal", "M58_T06_m4_rank64", "44", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "64g", "contrasts", "M4_RNA_Plus_Meth-M2_RNA", "rank"], 0.0, "d192.64g.m4_m2.rank"),

    # Theorem 7: d191_mbcproject_116_and_xhillock_flip_literal
    ("M58", "d191_mbcproject_116_and_xhillock_flip_literal", "M58_T07_mbc_src", "379", "D191",
     "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json",
     ["part_b_xhillock_hdc_vsa_mbcproject", "cohort_filter_chain_12_3", "total_samples"], 0.0, "d191.mbc.total_samples"),
    ("M58", "d191_mbcproject_116_and_xhillock_flip_literal", "M58_T07_mbc_116", "116", "D191",
     "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json",
     ["part_b_xhillock_hdc_vsa_mbcproject", "cohort_filter_chain_12_3", "complete_patients_all_8_targets"], 0.0, "d191.mbc.complete_116"),

    # Theorem 8: d193_four_stage_355_and_57modules_literal
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_s0_16", "16", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage0_cohort_counts", "n_matched"], 0.0, "d193.stage0.n_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_s1_66", "66", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage1_psv_to_json", "n_matched"], 0.0, "d193.stage1.n_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_s2_273", "273", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage2_json_to_lean", "n_matched"], 0.0, "d193.stage2.n_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_tot_355", "355", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "total_end_to_end_matched"], 0.0, "d193.total_end_to_end_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_m54_47", "47", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage2_json_to_lean", "m54_matched"], 0.0, "d193.stage2.m54_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_m55_83", "83", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage2_json_to_lean", "m55_matched"], 0.0, "d193.stage2.m55_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_m56_81", "81", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage2_json_to_lean", "m56_matched"], 0.0, "d193.stage2.m56_matched"),
    ("M58", "d193_four_stage_355_and_57modules_literal", "M58_T08_m57_62", "62", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["four_stage_verifier_12_3", "stage2_json_to_lean", "m57_matched"], 0.0, "d193.stage2.m57_matched"),

    # Theorem 9: d197_library_58modules_970thms_328defs_literal
    ("M58", "d197_library_58modules_970thms_328defs_literal", "M58_T09_prior_57", "57", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["library_summary", "cumulative_modules"], 0.0, "d193.library.cumulative_modules"),
    ("M58", "d197_library_58modules_970thms_328defs_literal", "M58_T09_prior_950", "950", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["library_summary", "cumulative_public_theorems_and_lemmas"], 0.0, "d193.library.cumulative_thms"),
    ("M58", "d197_library_58modules_970thms_328defs_literal", "M58_T09_prior_318", "318", "D193",
     "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json",
     ["library_summary", "cumulative_public_definitions"], 0.0, "d193.library.cumulative_defs"),

    # Theorem 10: d192_esca_m3_m0_matched_null_failure_literal
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_32g_obs", "(63587 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "32g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "obs_mean_delta"], 1e-6, "d192.32g.m3_m0.obs_mean_delta"),
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_32g_null", "(115554 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "32g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "null_mean_delta"], 1e-6, "d192.32g.m3_m0.null_mean_delta"),
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_32g_rank", "186", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "32g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "rank"], 0.0, "d192.32g.m3_m0.rank"),
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_64g_obs", "(57416 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "64g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "obs_mean_delta"], 1e-6, "d192.64g.m3_m0.obs_mean_delta"),
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_64g_null", "(93891 : ℝ) / 1000000", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "64g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "null_mean_delta"], 1e-6, "d192.64g.m3_m0.null_mean_delta"),
    ("M58", "d192_esca_m3_m0_matched_null_failure_literal", "M58_T10_64g_rank", "184", "D192",
     "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
     ["part_a_multimodal_oos", "universes", "64g", "contrasts", "M3_RNA_Plus_CNA-M0_CNA", "rank"], 0.0, "d192.64g.m3_m0.rank"),
]


CHECK_SPECS_M59 = [
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_01",
        "2358",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "n_patients"
        ],
        0.0,
        "d194.chord.n_patients"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_02",
        "(654831 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            0,
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h0_brier"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_03",
        "(649014 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "winner_null_controls",
            "Null_2_FreqMatchedNonDriverEpistasis",
            "null_brier_mean"
        ],
        1e-06,
        "d194.chord.null2_brier_mean"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_04",
        "(643697 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "selected_winner",
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h4_brier"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_05",
        "-((11134 : \u211d) / 1000000)",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "selected_winner",
            "vs_h0",
            "delta_brier"
        ],
        1e-06,
        "d194.chord.h4_delta_brier"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_06",
        "(645817 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            1,
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h8_brier"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_07",
        "(652593 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            3,
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h2_brier"
    ],
    [
        "M59",
        "d194_h4_null2_share_decomposition_literal",
        "M59_08",
        "(690007 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "winner_null_controls",
            "Null_1_WithinSubtypeGenomicShuffle",
            "null_brier_mean"
        ],
        1e-06,
        "d194.chord.null1_brier_mean"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_09",
        "166",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "cohort_filter_metadata",
            "brca_mbcproject_2022",
            "n_anytime_prd"
        ],
        0.0,
        "d194.mbcp.n_anytime_prd"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_10",
        "242",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "cohort_filter_metadata",
            "brca_mbcproject_2022",
            "n_abst_medr"
        ],
        0.0,
        "d194.mbcp.n_abst_medr"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_11",
        "(720581 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "winner_null_controls",
            "Null_1_WithinSubtypeGenomicShuffle",
            "null_auroc_mean"
        ],
        1e-06,
        "d194.chord.null1_auroc_mean"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_12",
        "(776638 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            0,
            "ext_metrics",
            "macro_auroc"
        ],
        1e-06,
        "d194.chord.h0_auroc"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_13",
        "(782671 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "winner_null_controls",
            "Null_2_FreqMatchedNonDriverEpistasis",
            "null_auroc_mean"
        ],
        1e-06,
        "d194.chord.null2_auroc_mean"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_14",
        "(786514 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "selected_winner",
            "ext_metrics",
            "macro_auroc"
        ],
        1e-06,
        "d194.chord.h4_auroc"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_15",
        "(91920 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "selected_winner",
            "ext_metrics",
            "weighted_tv"
        ],
        1e-06,
        "d194.chord.h4_weighted_tv"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_16",
        "(99206 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            0,
            "ext_metrics",
            "weighted_tv"
        ],
        1e-06,
        "d194.chord.h0_weighted_tv"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_17",
        "(100237 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "winner_null_controls",
            "Null_2_FreqMatchedNonDriverEpistasis",
            "wilcoxon_p_brier_vs_null_mean"
        ],
        1e-06,
        "d194.chord.null2_wilc_p"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_18",
        "(275807 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_mbcp_2022",
            "observables",
            "ANYTIME_PRD",
            "winner_vs_h0",
            "winner_brier"
        ],
        1e-06,
        "d194.mbcp.anytime.h4_brier"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_19",
        "(277379 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_mbcp_2022",
            "observables",
            "ANYTIME_PRD",
            "winner_vs_h0",
            "h0_brier"
        ],
        1e-06,
        "d194.mbcp.anytime.h0_brier"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_20",
        "(379602 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_mbcp_2022",
            "observables",
            "ABST_MedR",
            "winner_vs_h0",
            "winner_brier"
        ],
        1e-06,
        "d194.mbcp.medr.h4_brier"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_21",
        "(380332 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_mbcp_2022",
            "observables",
            "ABST_MedR",
            "winner_vs_h0",
            "h0_brier"
        ],
        1e-06,
        "d194.mbcp.medr.h0_brier"
    ],
    [
        "M59",
        "d194_chord_auroc_tv_and_mbcp_null_literal",
        "M59_22",
        "(921446 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_mbcp_2022",
            "observables",
            "ABST_MedR",
            "winner_vs_h0",
            "wilcoxon_p_brier"
        ],
        1e-06,
        "d194.mbcp.medr.wilc_p"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_23",
        "149",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "tgct_tcga_pan_can_atlas_2018",
            "upstream_all_sample_count"
        ],
        0.0,
        "d195.tgct.upstream_all"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_24",
        "178",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "pcpg_tcga_pan_can_atlas_2018",
            "upstream_all_sample_count"
        ],
        0.0,
        "d195.pcpg.upstream_all"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_25",
        "160",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "pcpg_tcga_pan_can_atlas_2018",
            "n_complete_unique_patients"
        ],
        0.0,
        "d195.pcpg.n_complete"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_26",
        "63",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "tgct_tcga_pan_can_atlas_2018",
            "n_histology_positive"
        ],
        0.0,
        "d195.tgct.n_seminoma"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_27",
        "86",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "tgct_tcga_pan_can_atlas_2018",
            "n_histology_negative"
        ],
        0.0,
        "d195.tgct.n_nonseminoma"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_28",
        "133",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "pcpg_tcga_pan_can_atlas_2018",
            "n_histology_positive"
        ],
        0.0,
        "d195.pcpg.n_pheo"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_29",
        "27",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohort_filter_metadata",
            "pcpg_tcga_pan_can_atlas_2018",
            "n_histology_negative"
        ],
        0.0,
        "d195.pcpg.n_para"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_30",
        "(259223 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "null_mean_rho"
        ],
        1e-06,
        "d195.pcpg.32g.m3_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_31",
        "(343937 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "mean_rho"
        ],
        1e-06,
        "d195.pcpg.32g.m3_obs"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_32",
        "(301805 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "null_mean_rho"
        ],
        1e-06,
        "d195.pcpg.64g.m3_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_33",
        "(371286 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "mean_rho"
        ],
        1e-06,
        "d195.pcpg.64g.m3_obs"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_34",
        "(384642 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "mean_rho"
        ],
        1e-06,
        "d195.tgct.32g.m3_obs"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_35",
        "(403263 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "null_mean_rho"
        ],
        1e-06,
        "d195.tgct.32g.m3_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_36",
        "(416200 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "mean_rho"
        ],
        1e-06,
        "d195.tgct.64g.m3_obs"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_37",
        "(429957 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "null_mean_rho"
        ],
        1e-06,
        "d195.tgct.64g.m3_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_38",
        "2",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "rank_1"
        ],
        0.0,
        "d195.pcpg.32g.m3_rank"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_39",
        "153",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_32g",
            "models",
            "M3_RNA_Plus_CNA",
            "rank_1"
        ],
        0.0,
        "d195.tgct.32g.m3_rank"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_40",
        "1",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "rank_1"
        ],
        0.0,
        "d195.pcpg.64g.m3_rank"
    ],
    [
        "M59",
        "d195_tgct_pcpg_source_totals_and_m3_lead_literal",
        "M59_41",
        "157",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_a_multimodal_oos",
            "panel_64g",
            "models",
            "M3_RNA_Plus_CNA",
            "rank_1"
        ],
        0.0,
        "d195.tgct.64g.m3_rank"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_42",
        "41",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "n_cross_edges"
        ],
        0.0,
        "d195.tgct.del.n_cross"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_43",
        "238",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "n_same_edges"
        ],
        0.0,
        "d195.tgct.del.n_same"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_44",
        "59",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "n_cross_edges"
        ],
        0.0,
        "d195.pcpg.del.n_cross"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_45",
        "-((375339 : \u211d) / 1000000)",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_cross_mean"
        ],
        1e-06,
        "d195.tgct.del.bf_cross"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_46",
        "-((264256 : \u211d) / 1000000)",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_same_mean"
        ],
        1e-06,
        "d195.tgct.del.bf_same"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_47",
        "-((111083 : \u211d) / 1000000)",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_diff"
        ],
        1e-06,
        "d195.tgct.del.bf_diff"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_48",
        "-((3341 : \u211d) / 1000000)",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "null_mean"
        ],
        1e-06,
        "d195.tgct.del.bf_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_49",
        "(21034 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "TGCT",
            "part_b_histology_boundary",
            "kNN_k8",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_diff"
        ],
        1e-06,
        "d195.tgct.knn.bf_diff"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_50",
        "(31971 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "null_mean"
        ],
        1e-06,
        "d195.pcpg.del.bf_null"
    ],
    [
        "M59",
        "d195_tgct_pcpg_delaunay_bf_contrast_literal",
        "M59_51",
        "(37330 : \u211d) / 1000000",
        "D195",
        "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
        [
            "cohorts",
            "PCPG",
            "part_b_histology_boundary",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_diff"
        ],
        1e-06,
        "d195.pcpg.del.bf_diff"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_52",
        "92",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "provenance",
            "source_api_all_sample_count"
        ],
        0.0,
        "d196.acc.upstream_all"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_53",
        "76",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "provenance",
            "sample_list_counts",
            "complete_3way_unique_patients"
        ],
        0.0,
        "d196.acc.n_complete"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_54",
        "87",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "provenance",
            "source_api_all_sample_count"
        ],
        0.0,
        "d196.meso.upstream_all"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_55",
        "37",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "geometry_counts",
            "n_interior_vertices"
        ],
        0.0,
        "d196.acc.n_interior"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_56",
        "56",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "geometry_counts",
            "n_interior_vertices"
        ],
        0.0,
        "d196.meso.n_interior"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_57",
        "-((119517 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "matched_null_mean_rho"
        ],
        1e-06,
        "d196.acc.v600.null"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_58",
        "-((77538 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "obs_mean_rho"
        ],
        1e-06,
        "d196.acc.obs_rho"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_59",
        "-((94888 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_a_promoter_silencing",
            "universes",
            "V_broad_1200",
            "matched_null_mean_rho"
        ],
        1e-06,
        "d196.acc.v1200.null"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_60",
        "-((114472 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "obs_mean_rho"
        ],
        1e-06,
        "d196.meso.obs_rho"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_61",
        "-((108367 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "matched_null_mean_rho"
        ],
        1e-06,
        "d196.meso.v600.null"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_62",
        "-((86777 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_broad_1200",
            "matched_null_mean_rho"
        ],
        1e-06,
        "d196.meso.v1200.null"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_63",
        "(412935 : \u211d) / 1000000",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "matched_empirical_p_lower"
        ],
        1e-06,
        "d196.meso.v600.emp_p"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_64",
        "(208955 : \u211d) / 1000000",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_broad_1200",
            "matched_empirical_p_lower"
        ],
        1e-06,
        "d196.meso.v1200.emp_p"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_65",
        "42",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_broad_1200",
            "matched_rank_lower"
        ],
        0.0,
        "d196.meso.v1200.rank"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_66",
        "83",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "matched_rank_lower"
        ],
        0.0,
        "d196.meso.v600.rank"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_67",
        "140",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_a_promoter_silencing",
            "universes",
            "V_broad_1200",
            "matched_rank_lower"
        ],
        0.0,
        "d196.acc.v1200.rank"
    ],
    [
        "M59",
        "d196_acc_meso_source_totals_and_silencing_null_literal",
        "M59_68",
        "177",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_a_promoter_silencing",
            "universes",
            "V_narrow_600",
            "matched_rank_lower"
        ],
        0.0,
        "d196.acc.v600.rank"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_69",
        "47",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "n_obs_cross_edges"
        ],
        0.0,
        "d196.acc.del.n_cross"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_70",
        "37",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "n_obs_same_edges"
        ],
        0.0,
        "d196.acc.del.n_same"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_71",
        "41",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "n_obs_cross_edges"
        ],
        0.0,
        "d196.meso.del.n_cross"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_72",
        "98",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "n_obs_same_edges"
        ],
        0.0,
        "d196.meso.del.n_same"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_73",
        "-((100009 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_diff_cross_minus_same"
        ],
        1e-06,
        "d196.acc.del.bf_diff"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_74",
        "-((3156 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "null_mean_diff"
        ],
        1e-06,
        "d196.acc.del.bf_null"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_75",
        "(79602 : \u211d) / 1000000",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "ACC",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "emp_p_directional"
        ],
        1e-06,
        "d196.acc.del.bf_emp_p"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_76",
        "-((56263 : \u211d) / 1000000)",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "obs_diff_cross_minus_same"
        ],
        1e-06,
        "d196.meso.del.bf_diff"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_77",
        "(18290 : \u211d) / 1000000",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "null_mean_diff"
        ],
        1e-06,
        "d196.meso.del.bf_null"
    ],
    [
        "M59",
        "d196_acc_meso_delaunay_bf_null_literal",
        "M59_78",
        "(89552 : \u211d) / 1000000",
        "D196",
        "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
        [
            "cohorts",
            "MESO",
            "part_b_riesz_a2_and_balanced_forman",
            "graphs",
            "Delaunay",
            "edge_cross_vs_same",
            "edge_balanced_forman",
            "emp_p_directional"
        ],
        1e-06,
        "d196.meso.del.bf_emp_p"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_79",
        "10",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "five_stage_verifier_01_3",
            "stage0b_independent_source_totals",
            "n_matched"
        ],
        0.0,
        "d197.stage0b_matched"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_80",
        "24",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "five_stage_verifier_01_3",
            "stage0a_cohort_counts",
            "n_matched"
        ],
        0.0,
        "d197.stage0a_matched"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_81",
        "86",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "five_stage_verifier_01_3",
            "stage1_psv_to_json",
            "n_matched"
        ],
        0.0,
        "d197.stage1_matched"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_82",
        "340",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "five_stage_verifier_01_3",
            "stage2_json_to_lean",
            "n_matched"
        ],
        0.0,
        "d197.stage2_matched"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_83",
        "460",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "five_stage_verifier_01_3",
            "total_end_to_end_matched"
        ],
        0.0,
        "d197.total_matched"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_84",
        "58",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "library_summary",
            "cumulative_modules"
        ],
        0.0,
        "d197.cumulative_modules"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_85",
        "970",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "library_summary",
            "cumulative_public_theorems_and_lemmas"
        ],
        0.0,
        "d197.cumulative_thms"
    ],
    [
        "M59",
        "d197_five_stage_460_and_58modules_literal",
        "M59_86",
        "328",
        "D197",
        "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json",
        [
            "library_summary",
            "cumulative_public_definitions"
        ],
        0.0,
        "d197.cumulative_defs"
    ],
    [
        "M59",
        "d194_h4_gated_residual_convexity_instance",
        "M59_87",
        "(643697 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "selected_winner",
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h4_brier_thm10"
    ],
    [
        "M59",
        "d194_h4_gated_residual_convexity_instance",
        "M59_88",
        "(654831 : \u211d) / 1000000",
        "D194",
        "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
        [
            "phase2_external_msk_chord",
            "models",
            0,
            "ext_metrics",
            "brier"
        ],
        1e-06,
        "d194.chord.h0_brier_thm10"
    ]
]


def query_cbioportal_study_count(study_id: str) -> int:
    url = f"https://www.cbioportal.org/api/studies/{study_id}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Python-urllib/3.11", "Accept": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    return int(data["allSampleCount"])


def run_stage0b_independent_source_totals(
    load_json,
    live_source_api: bool = False,
    source_overrides: dict | None = None,
) -> dict:
    """Stage 0b (01-3): Verify 14 independent upstream source totals (10 from D197 + 4 Wave 52 TCGA studies)."""
    source_overrides = source_overrides or {}
    receipt_digest = hashlib.sha256(SOURCE_TOTALS_RECEIPT_CANONICAL.encode("utf-8")).hexdigest()
    receipt_valid = (receipt_digest == SOURCE_TOTALS_RECEIPT_SHA256)
    receipt = json.loads(SOURCE_TOTALS_RECEIPT_CANONICAL)
    rows = []

    cbio_specs = [
        ("S0B_01", "brca_mbcproject_2022", "D190/D191/D194",
         "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
         ["provenance_and_overlap", "brca_mbcproject_2022", "samples_expected"],
         "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
         ["cohort_filter_metadata", "brca_mbcproject_2022", "upstream_all_sample_count"]),
        ("S0B_02", "esca_tcga_pan_can_atlas_2018", "D192",
         "results/ext_d192_dualscale_riesz_a2_esca_histology.json",
         ["provenance", "n_all_samples"], None, None),
        ("S0B_03", "laml_tcga_pub", "D188",
         "results/ext_d188_fresh_laml_epigenetic_multimodal_sensitivity.json",
         ["provenance", "n_sequenced_samples"], None, None),
        ("S0B_04", "aml_ohsu_2018", "D186",
         "results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json",
         ["part_b_beataml_myeloid_transfer", "clinical_provenance_15_3", "all_sample_count_declared"], None, None),
        ("S0B_05", "msk_met_2021", "D183/D184/D187/D190/D194",
         "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
         ["provenance_and_overlap", "msk_met_2021", "samples_expected"],
         "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
         ["cohort_filter_metadata", "msk_met_2021", "upstream_all_sample_count"]),
        ("S0B_06", "msk_chord_2024", "D184/D187/D190/D194",
         "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
         ["provenance_and_overlap", "msk_chord_2024", "samples_expected"],
         "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json",
         ["cohort_filter_metadata", "msk_chord_2024", "upstream_all_sample_count"]),
        ("S0B_07", "metastatic_solid_tumors_mich_2017", "D183/D187/D190",
         "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
         ["provenance_and_overlap", "metastatic_solid_tumors_mich_2017", "samples_expected"], None, None),
        ("S0B_08", "pog570_bcgsc_2020", "D183/D187/D190",
         "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json",
         ["provenance_and_overlap", "pog570_bcgsc_2020", "samples_expected"], None, None),
        ("S0B_11", "tgct_tcga_pan_can_atlas_2018", "D195",
         "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
         ["cohort_filter_metadata", "tgct_tcga_pan_can_atlas_2018", "upstream_all_sample_count"], None, None),
        ("S0B_12", "pcpg_tcga_pan_can_atlas_2018", "D195",
         "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json",
         ["cohort_filter_metadata", "pcpg_tcga_pan_can_atlas_2018", "upstream_all_sample_count"], None, None),
        ("S0B_13", "acc_tcga_pan_can_atlas_2018", "D196",
         "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
         ["cohorts", "ACC", "provenance", "source_api_all_sample_count"], None, None),
        ("S0B_14", "meso_tcga_pan_can_atlas_2018", "D196",
         "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json",
         ["cohorts", "MESO", "provenance", "source_api_all_sample_count"], None, None),
    ]

    for cid, study_id, pkgs, j1, kp1, j2, kp2 in cbio_specs:
        sealed_val = int(receipt["cbioportal_studies"][study_id])
        if study_id in source_overrides:
            upstream_val = int(source_overrides[study_id])
            source_mode = "override_mutation_test"
        elif live_source_api:
            upstream_val = query_cbioportal_study_count(study_id)
            source_mode = "live_cbioportal_api"
        else:
            upstream_val = sealed_val
            source_mode = "sha256_sealed_receipt"

        pkg_val_1 = int(traverse_json(load_json(j1), kp1))
        pkg_val_2 = int(traverse_json(load_json(j2), kp2)) if (j2 and kp2) else pkg_val_1
        matched = bool(receipt_valid and upstream_val == sealed_val and upstream_val == pkg_val_1 and upstream_val == pkg_val_2)
        rows.append({
            "check_id": cid,
            "stage": "stage0b_independent_source_totals",
            "source_entity": study_id,
            "merged_packages": pkgs,
            "verification_mode": source_mode,
            "upstream_source_total": upstream_val,
            "sealed_receipt_total": sealed_val,
            "declared_package_total": pkg_val_1,
            "abs_diff": abs(upstream_val - pkg_val_1),
            "matched": matched,
        })

    # S0B_09: Riihimaki 2018 PMC6246954 MD5
    rii_main = load_json("results/orgagemma_indep_sites_20261206.json")
    d190 = load_json("results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json")
    rii_md5_main = str(rii_main["source"]["md5"])
    rii_md5_d190 = str(d190["part_b2_riihimaki_2018"]["source_md5"])
    rii_md5_sealed = str(receipt["riihimaki_2018_pmc6246954_md5"])
    rii_ok = bool(receipt_valid and rii_md5_main == rii_md5_d190 == rii_md5_sealed)
    rows.append({
        "check_id": "S0B_09",
        "stage": "stage0b_independent_source_totals",
        "source_entity": "Riihimaki_2018_PMC6246954_MD5",
        "merged_packages": "main_gate/D190",
        "verification_mode": "origin_main_gate_md5_vs_d190",
        "upstream_source_total": rii_md5_main,
        "sealed_receipt_total": rii_md5_sealed,
        "declared_package_total": rii_md5_d190,
        "abs_diff": 0 if rii_ok else 1,
        "matched": rii_ok,
    })

    # S0B_10: Merged PR #142 K562 (180 + 64 = 244)
    c1 = load_json("results/t4_confirm_k562_20261207_result.json")
    c2 = load_json("results/t4_replicate_k562_cell0_20261207_result.json")
    d186 = load_json("results/ext_d186_cellgemma_loo_audit_and_fresh_beataml_transfer.json")
    d191 = load_json("results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json")
    k1 = len(c1["per_perturbation_r"]["model"])
    k2 = len(c2["per_perturbation_r"]["model"])
    k_sum = k1 + k2
    d186_k = int(d186["part_a_cellgemma_k562_pooled_audit"]["n_pooled_unique_genes"])
    d191_k = int(d191["part_a_cellgemma_diagnosis"]["n_pooled_244"])
    k_sealed = int(receipt["merged_pr142_k562_pooled"])
    k_ok = bool(receipt_valid and k1 == 180 and k2 == 64 and k_sum == k_sealed == d186_k == d191_k)
    rows.append({
        "check_id": "S0B_10",
        "stage": "stage0b_independent_source_totals",
        "source_entity": "merged_PR142_K562_180_plus_64",
        "merged_packages": "PR142/D186/D191",
        "verification_mode": "origin_main_pr142_json_sum",
        "upstream_source_total": k_sum,
        "sealed_receipt_total": k_sealed,
        "declared_package_total": d191_k,
        "abs_diff": abs(k_sum - d191_k),
        "matched": k_ok,
    })

    rows.sort(key=lambda r: int(r["check_id"].split("_")[1]))
    n_matched = sum(1 for r in rows if r["matched"])
    return {
        "instruction_id": "01-3",
        "live_source_api_queried": bool(live_source_api),
        "source_receipt_sha256": receipt_digest,
        "source_receipt_valid": receipt_valid,
        "n_matched": n_matched,
        "n_total": len(rows),
        "mismatches": len(rows) - n_matched,
        "passed": bool(n_matched == len(rows) and receipt_valid),
        "rows": rows,
    }


def append_wave51_stage0a_cohort_counts(stage0: dict, load_json, load_psv) -> dict:
    """Extend Stage 0a cohort-count rebuilds to Wave 51 (D190, D191, D192): +8 checks -> 24/24."""
    checks = list(stage0["rows"])

    def rec(cid, pkg, cohort, filt, source_ref, rebuilt_val, expected_val):
        r_i = int(rebuilt_val)
        e_i = int(expected_val)
        checks.append({
            "check_id": cid,
            "stage": "stage0a_cohort_counts",
            "merged_package": pkg,
            "cohort": cohort,
            "inclusion_filter": filt,
            "source_ref": source_ref,
            "rebuilt_count": r_i,
            "expected_count": e_i,
            "abs_diff": abs(r_i - e_i),
            "matched": bool(r_i == e_i),
        })

    # D190
    p190 = "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior_summary.psv"
    j190 = "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json"
    r190 = parse_psv_rows(load_psv("D190", p190))
    o190 = load_json(j190)
    mbc_any_all = sorted(set(int(r["n_units"]) for r in r190 if r["record_type"] == "PART_B1_MODEL" and r["scope"] == "PART_B1_ANYTIME_PRD" and r["threshold"] == "all_mapped_patients"))
    mbc_any_pure = sorted(set(int(r["n_units"]) for r in r190 if r["record_type"] == "PART_B1_MODEL" and r["scope"] == "PART_B1_ANYTIME_PRD" and r["threshold"] == "idc_ilc_pure_histology"))
    mbc_medr_all = sorted(set(int(r["n_units"]) for r in r190 if r["record_type"] == "PART_B1_MODEL" and r["scope"] == "PART_B1_ABST_MedR" and r["threshold"] == "all_mapped_patients"))
    rii_exp12 = sorted(set(int(r["n_units"]) for r in r190 if r["record_type"] == "PART_B2_MODEL" and r["threshold"] == "Expanded_12"))
    rec("S0_17", "D190", "brca_mbcproject_2022_ANYTIME_all",
        "Unique MBCProject patients with >=1 TRUE across 6 canonical ANYTIME_CANCER_LOC_* compartments (from source 379 samples / 301 patients)",
        f"{p190}:PART_B1_MODEL(ANYTIME_PRD,all_mapped_patients).n_units",
        mbc_any_all[0] if len(mbc_any_all) == 1 else -1,
        o190["part_b1_mbcproject_2022"]["cohort_filter_chain_12_3"]["anytime_mapped_ge1_site_patients"])
    rec("S0_18", "D190", "brca_mbcproject_2022_ANYTIME_pure_IDC_ILC",
        "Pure IDC/ILC subset of ANYTIME mapped MBCProject patients",
        f"{p190}:PART_B1_MODEL(ANYTIME_PRD,pure_idc_ilc_patients).n_units",
        mbc_any_pure[0] if len(mbc_any_pure) == 1 else -1,
        o190["part_b1_mbcproject_2022"]["cohort_filter_chain_12_3"]["anytime_pure_idc_ilc_patients"])
    rec("S0_19", "D190", "brca_mbcproject_2022_MEDR_ABST",
        "Abstracted medical-record MBCProject patients with >=1 mapped metastatic site",
        f"{p190}:PART_B1_MODEL(MEDR_ABST,all_mapped_patients).n_units",
        mbc_medr_all[0] if len(mbc_medr_all) == 1 else -1,
        o190["part_b1_mbcproject_2022"]["cohort_filter_chain_12_3"]["medr_abst_mapped_ge1_site_patients"])
    rec("S0_20", "D190", "Riihimaki_2018_Expanded_12",
        "External Swedish registry primary cancer types (Expanded_12, PMC6246954)",
        f"{p190}:PART_B2_MODEL(Expanded_12).n_units",
        rii_exp12[0] if len(rii_exp12) == 1 else -1,
        o190["part_b2_riihimaki_2018"]["Expanded_12"]["n_primaries"])

    # D191
    p191 = "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff_summary.psv"
    j191 = "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json"
    r191 = parse_psv_rows(load_psv("D191", p191))
    o191 = load_json(j191)
    f191_rows = [r for r in r191 if r["record_type"] == "COHORT_FILTER_12_3"]
    mbc_116_rebuilt = int(f191_rows[0]["metric_3"]) if len(f191_rows) == 1 else -1
    k562_191_rows = [int(r["n_units"]) for r in r191 if r["record_type"] == "PART_A_STRATUM" and r["threshold"] == "Pooled_244"]
    rec("S0_21", "D191", "brca_mbcproject_2022_RNA_8targets",
        "Unique RNA-seq MBCProject patients complete on all 8 targets (from source 379 samples -> 157 RNA -> 120 unique -> 116 complete)",
        f"{p191}:COHORT_FILTER_12_3.metric_3",
        mbc_116_rebuilt,
        o191["part_b_xhillock_hdc_vsa_mbcproject"]["cohort_filter_chain_12_3"]["complete_patients_all_8_targets"])
    rec("S0_22", "D191", "K562_Pooled_244",
        "Disjoint pooled merged #142 K562 knockdowns (180 + 64 = 244) in D191 Part A",
        f"{p191}:PART_A_STRATUM(Pooled_244).n_units",
        k562_191_rows[0] if (k562_191_rows and len(set(k562_191_rows)) == 1) else -1,
        o191["part_a_cellgemma_diagnosis"]["n_pooled_244"])

    # D192
    p192 = "results/ext_d192_dualscale_riesz_a2_esca_histology_summary.psv"
    j192 = "results/ext_d192_dualscale_riesz_a2_esca_histology.json"
    r192 = parse_psv_rows(load_psv("D192", p192))
    o192 = load_json(j192)
    esca_pt_n = sorted(set(int(r["n_units"]) for r in r192 if r["record_type"] == "partA_observed_target_model"))
    esca_int_rows = [r for r in r192 if r["record_type"] == "partB_interior_patient_geom"]
    rec("S0_23", "D192", "esca_tcga_pan_can_atlas_2018",
        "Complete 3-way mRNA intersect HM450 intersect log2CNA unique 1:1 patients (94 ESCC + 87 EAC from source 182 samples)",
        f"{p192}:partA_observed_target_model.n_units",
        esca_pt_n[0] if len(esca_pt_n) == 1 else -1,
        o192["provenance"]["n_complete_patients"])
    rec("S0_24", "D192", "esca_tcga_pan_can_atlas_2018_PartB_interior",
        "Interior 2D PCA manifold vertices after strict convex-hull + 1-hop exclusion (row count of partB_interior_patient_geom)",
        f"{p192}:count(partB_interior_patient_geom)",
        len(esca_int_rows),
        o192["part_b_riesz_a2_manifold"]["n_interior"])

    n_m = sum(1 for c in checks if c["matched"])
    return {
        "n_matched": n_m,
        "n_total": len(checks),
        "mismatches": len(checks) - n_m,
        "passed": bool(n_m == len(checks)),
        "rows": checks,
    }


def append_wave51_stage1_checks(stage1: dict, load_json, load_psv) -> dict:
    """Extend Stage 1 PSV->JSON recomputations to Wave 51 (D190, D191, D192): +20 checks -> 86/86."""
    checks = list(stage1["rows"])

    def add_c(cid, pkg, field, psv_val, json_val, tol=1e-6):
        pv, jv = float(psv_val), float(json_val)
        ad = abs(pv - jv)
        checks.append({
            "check_id": cid,
            "stage": "stage1_psv_to_json",
            "merged_package": pkg,
            "metric_label": field,
            "psv_recomputed": pv,
            "json_value": jv,
            "abs_diff": ad,
            "tol": tol,
            "matched": bool(ad <= tol),
        })

    # --- D190 (8 checks) ---
    r190 = parse_psv_rows(load_psv("D190", "results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior_summary.psv"))
    o190 = load_json("results/ext_d190_orgagemma_v3_entropy_null_and_external_anatprior.json")
    for cid, thr, jkey in [
        ("W51_01", "Null_1_MarginalEntropyWrongDrainage", "null_1_marginal_entropy_wrong_drainage"),
        ("W51_02", "Null_2_WithinCavityArchetypePerm", "null_2_within_cavity_archetype_perm"),
        ("W51_03", "Null_3_UnstratifiedGlobalMarginalRef", "null_3_unstratified_global_marginal_ref"),
    ]:
        draws = [float(r["metric_1"]) for r in r190 if r["record_type"] == "NULL_DRAW" and r["scope"] == "PART_A_MSK_42_CLIN" and r["threshold"] == thr]
        assert len(draws) == 200, f"Expected 200 D190 draws for {thr}, got {len(draws)}"
        add_c(cid, "D190", f"part_a.{jkey}.mean_tv", sum(draws) / len(draws), o190["part_a_strict_nulls_12_1"][jkey]["mean_tv"], 1e-6)
    anat_row = [r for r in r190 if r["record_type"] == "PART_A_MODEL" and r["model_or_comparator"] == "AnatPrior_Only"][0]
    loo_row = [r for r in r190 if r["record_type"] == "PART_A_MODEL" and r["model_or_comparator"] == "LOO_NoModel"][0]
    add_c("W51_04", "D190", "part_a.mean_tv_anat", float(anat_row["metric_1"]), o190["part_a_strict_nulls_12_1"]["observed_anat_vs_loo"]["mean_tv_anat"], 1e-6)
    add_c("W51_05", "D190", "part_a.mean_tv_loo", float(loo_row["metric_1"]), o190["part_a_strict_nulls_12_1"]["observed_anat_vs_loo"]["mean_tv_loo"], 1e-6)
    mbc_phys = [r for r in r190 if r["record_type"] == "PART_B1_MODEL" and r["scope"] == "PART_B1_ANYTIME_PRD" and r["threshold"] == "all_mapped_patients" and r["model_or_comparator"] == "PhysBlend_Biop_lam025"][0]
    mbc_loo = [r for r in r190 if r["record_type"] == "PART_B1_MODEL" and r["scope"] == "PART_B1_ANYTIME_PRD" and r["threshold"] == "all_mapped_patients" and r["model_or_comparator"] == "LOO_NoModel"][0]
    rii_phys = [r for r in r190 if r["record_type"] == "PART_B2_MODEL" and r["threshold"] == "Expanded_12" and r["model_or_comparator"] == "PhysBlend_Biop_lam025"][0]
    add_c("W51_06", "D190", "part_b1.anytime.physblend_tv", float(mbc_phys["metric_1"]), o190["part_b1_mbcproject_2022"]["anytime_prd_primary"]["all_mapped_patients"]["models_strongest_first"][0]["cohort_agg_tv"], 1e-6)
    add_c("W51_07", "D190", "part_b1.anytime.loo_tv", float(mbc_loo["metric_1"]), o190["part_b1_mbcproject_2022"]["anytime_prd_primary"]["all_mapped_patients"]["models_strongest_first"][7]["cohort_agg_tv"], 1e-6)
    add_c("W51_08", "D190", "part_b2.riihimaki_exp12.physblend_tv", float(rii_phys["metric_1"]), o190["part_b2_riihimaki_2018"]["Expanded_12"]["models_strongest_first"][0]["mean_tv"], 1e-6)

    # --- D191 (4 checks) ---
    r191 = parse_psv_rows(load_psv("D191", "results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff_summary.psv"))
    o191 = load_json("results/ext_d191_cellgemma_v2_cpu_hdc_vsa_and_t4_handoff.json")
    p244 = [r for r in r191 if r["record_type"] == "PART_A_STRATUM" and r["threshold"] == "Pooled_244" and r["model_or_comparator"] == "CellGemma_minus_LOO"][0]
    add_c("W51_09", "D191", "part_a.pooled_244.cg_minus_loo_mean", float(p244["metric_1"]), o191["part_a_cellgemma_diagnosis"]["strata_summary"]["Pooled_244"]["cg_minus_loo_mean"], 1e-6)
    xh_d1024_k32 = [float(r["metric_1"]) for r in r191 if r["record_type"] == "NULL_DRAW" and r["threshold"] == "D1024_K32" and r["model_or_comparator"] == "M2_XHillock_HDC_VSA"]
    xh_d4096_k64 = [float(r["metric_1"]) for r in r191 if r["record_type"] == "NULL_DRAW" and r["threshold"] == "D4096_K64" and r["model_or_comparator"] == "M2_XHillock_HDC_VSA"]
    assert len(xh_d1024_k32) == 200 and len(xh_d4096_k64) == 200
    add_c("W51_10", "D191", "part_b.D1024_K32.xhillock.null_mean_r2", sum(xh_d1024_k32) / 200.0, o191["part_b_xhillock_hdc_vsa_mbcproject"]["universes"]["D1024_K32"]["vs_matched_null"]["M2_XHillock_HDC_VSA"]["null_mean_r2"], 1e-6)
    add_c("W51_11", "D191", "part_b.D4096_K64.xhillock.null_mean_r2", sum(xh_d4096_k64) / 200.0, o191["part_b_xhillock_hdc_vsa_mbcproject"]["universes"]["D4096_K64"]["vs_matched_null"]["M2_XHillock_HDC_VSA"]["null_mean_r2"], 1e-6)
    obs_xh64 = float(o191["part_b_xhillock_hdc_vsa_mbcproject"]["universes"]["D4096_K64"]["vs_matched_null"]["M2_XHillock_HDC_VSA"]["obs_mean_r2"])
    hits_xh64 = sum(1 for v in xh_d4096_k64 if v >= obs_xh64 - 1e-12)
    add_c("W51_12", "D191", "part_b.D4096_K64.xhillock.hits_upper", hits_xh64, o191["part_b_xhillock_hdc_vsa_mbcproject"]["universes"]["D4096_K64"]["vs_matched_null"]["M2_XHillock_HDC_VSA"]["hits_upper"], 0.0)

    # --- D192 (8 checks) ---
    r192 = parse_psv_rows(load_psv("D192", "results/ext_d192_dualscale_riesz_a2_esca_histology_summary.psv"))
    o192 = load_json("results/ext_d192_dualscale_riesz_a2_esca_histology.json")
    for cid_m, cid_r, u_k, c_k in [
        ("W51_13", "W51_14", "32g", "M3_RNA_Plus_CNA-M0_CNA"),
        ("W51_15", "W51_16", "32g", "M4_RNA_Plus_Meth-M2_RNA"),
        ("W51_17", "W51_18", "64g", "M4_RNA_Plus_Meth-M2_RNA"),
    ]:
        draws = [float(r["metric_1"]) for r in r192 if r["record_type"] == "partA_matched_null_contrast_draw" and r["universe_or_graph"] == u_k and r["model_or_metric"] == c_k]
        assert len(draws) == 200
        c_obj = o192["part_a_multimodal_oos"]["universes"][u_k]["contrasts"][c_k]
        add_c(cid_m, "D192", f"part_a.{u_k}.{c_k}.null_mean_delta", sum(draws) / 200.0, c_obj["null_mean_delta"], 1e-6)
        rk = sum(1 for v in draws if v >= float(c_obj["obs_mean_delta"]) - 1e-12) + 1
        add_c(cid_r, "D192", f"part_a.{u_k}.{c_k}.rank", rk, c_obj["rank"], 0.0)

    del_bf_sum = [r for r in r192 if r["record_type"] == "partB2_edge_contrast_summary" and r["universe_or_graph"] == "Delaunay" and r["model_or_metric"] == "edge_balanced_forman"][0]
    del_bf_draws = [float(r["metric_1"]) for r in r192 if r["record_type"] == "partB2_edge_degree_null_draw" and r["universe_or_graph"] == "Delaunay" and r["model_or_metric"] == "edge_balanced_forman"]
    assert len(del_bf_draws) == 200
    add_c("W51_19", "D192", "part_b.Delaunay.edge_bf.obs_diff", float(del_bf_sum["metric_1"]), o192["part_b_riesz_a2_manifold"]["graphs"]["Delaunay"]["edge_metrics"]["edge_balanced_forman"]["obs_diff_cross_minus_same"], 1e-6)
    add_c("W51_20", "D192", "part_b.Delaunay.edge_bf.null_mean_diff", sum(del_bf_draws) / 200.0, o192["part_b_riesz_a2_manifold"]["graphs"]["Delaunay"]["edge_metrics"]["edge_balanced_forman"]["null_mean_diff"], 1e-6)

    n_m = sum(1 for c in checks if c["matched"])
    max_ad = max(c["abs_diff"] for c in checks) if checks else 0.0
    return {
        "n_matched": n_m,
        "n_total": len(checks),
        "mismatches": len(checks) - n_m,
        "max_abs_diff": max_ad,
        "passed": bool(n_m == len(checks)),
        "rows": checks,
    }



def append_wave52_stage0a_cohort_counts(stage0a: dict, load_json, load_psv) -> dict:
    """Extend Stage 0a cohort-count rebuilds to Wave 52 (D194, D195, D196): +8 checks -> 32/32."""
    checks = list(stage0a["rows"])

    def rec(cid, pkg, cohort, filt, source_ref, rebuilt_val, expected_val):
        r_i = int(rebuilt_val)
        e_i = int(expected_val)
        checks.append({
            "check_id": cid,
            "stage": "stage0a_cohort_counts",
            "merged_package": pkg,
            "cohort": cohort,
            "inclusion_filter": filt,
            "source_ref": source_ref,
            "rebuilt_count": r_i,
            "expected_count": e_i,
            "abs_diff": abs(r_i - e_i),
            "matched": bool(r_i == e_i),
        })

    # D194 (3 checks: 2358 MSK-CHORD, 166 MBCProject ANYTIME_PRD, 242 MBCProject ABST_MedR)
    p194 = "results/ext_d194_orgagemma_v4_epistatic_vascular_external_summary.psv"
    j194 = "results/ext_d194_orgagemma_v4_epistatic_vascular_external.json"
    r194 = parse_psv_rows(load_psv("D194", p194))
    o194 = load_json(j194)
    def d194_cf(scope, metric):
        vals = [int(float(r["value"])) for r in r194 if r["section"] == "cohort_filter_metadata" and r["scope"] == scope and r["metric"] == metric]
        return vals[0] if len(vals) == 1 else -1

    rec("S0_25", "D194", "msk_chord_2024_disjoint",
        "Patient-disjoint MSK-CHORD complete 6-site metastasis biopsies (0 overlap with MSK-MET; from source 25040)",
        f"{p194}:cohort_filter_metadata(msk_chord_2024,n_biopsy_complete)",
        d194_cf("msk_chord_2024", "n_biopsy_complete"),
        o194["phase2_external_msk_chord"]["n_patients"])
    rec("S0_26", "D194", "brca_mbcproject_2022_ANYTIME_PRD",
        "MBCProject unique patients with >=1 mapped ANYTIME_PRD metastatic site (from source 379 samples)",
        f"{p194}:cohort_filter_metadata(brca_mbcproject_2022,n_anytime_prd)",
        d194_cf("brca_mbcproject_2022", "n_anytime_prd"),
        o194["cohort_filter_metadata"]["brca_mbcproject_2022"]["n_anytime_prd"])
    rec("S0_27", "D194", "brca_mbcproject_2022_ABST_MedR",
        "MBCProject abstracted medical-record patients with >=1 mapped metastatic site (from source 379 samples)",
        f"{p194}:cohort_filter_metadata(brca_mbcproject_2022,n_abst_medr)",
        d194_cf("brca_mbcproject_2022", "n_abst_medr"),
        o194["cohort_filter_metadata"]["brca_mbcproject_2022"]["n_abst_medr"])

    # D195 (2 checks: 149 TGCT, 160 PCPG)
    p195 = "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal_summary.psv"
    j195 = "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json"
    r195 = parse_psv_rows(load_psv("D195", p195))
    o195 = load_json(j195)
    def d195_cf(scope, metric):
        vals = [int(float(r["value"])) for r in r195 if r["section"] == "cohort_filter_metadata" and r["scope"] == scope and r["metric"] == metric]
        return vals[0] if len(vals) == 1 else -1

    rec("S0_28", "D195", "tgct_tcga_pan_can_atlas_2018",
        "Complete 3-way (mRNA intersect HM450 intersect log2CNA) unique TGCT patients (from source 149)",
        f"{p195}:cohort_filter_metadata(tgct_tcga_pan_can_atlas_2018,n_complete_unique_patients)",
        d195_cf("tgct_tcga_pan_can_atlas_2018", "n_complete_unique_patients"),
        o195["cohort_filter_metadata"]["tgct_tcga_pan_can_atlas_2018"]["n_complete_unique_patients"])
    rec("S0_29", "D195", "pcpg_tcga_pan_can_atlas_2018",
        "Complete 3-way (mRNA intersect HM450 intersect log2CNA) unique PCPG patients (from source 178)",
        f"{p195}:cohort_filter_metadata(pcpg_tcga_pan_can_atlas_2018,n_complete_unique_patients)",
        d195_cf("pcpg_tcga_pan_can_atlas_2018", "n_complete_unique_patients"),
        o195["cohort_filter_metadata"]["pcpg_tcga_pan_can_atlas_2018"]["n_complete_unique_patients"])

    # D196 (3 checks: 76 ACC, 87 MESO, 56 MESO interior)
    p196 = "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing_summary.psv"
    j196 = "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json"
    r196 = parse_psv_rows(load_psv("D196", p196))
    o196 = load_json(j196)
    def d196_cf(cohort, entity):
        vals = [int(float(r["n_units"])) for r in r196 if r["section"] == "cohort_filter_metadata" and r["cohort"] == cohort and r["entity"] == entity]
        return vals[0] if len(vals) == 1 else -1

    meso_pos = d196_cf("MESO", "partb_group_pos")
    meso_neg = d196_cf("MESO", "partb_group_neg")
    rec("S0_30", "D196", "acc_tcga_pan_can_atlas_2018",
        "Complete 3-way (mRNA intersect HM450 intersect log2CNA) unique ACC patients (from source 92)",
        f"{p196}:cohort_filter_metadata(ACC,complete_3way_patients)",
        d196_cf("ACC", "complete_3way_patients"),
        o196["cohorts"]["ACC"]["provenance"]["sample_list_counts"]["complete_3way_unique_patients"])
    rec("S0_31", "D196", "meso_tcga_pan_can_atlas_2018",
        "Complete 3-way (mRNA intersect HM450 intersect log2CNA) unique MESO patients (from source 87)",
        f"{p196}:cohort_filter_metadata(MESO,complete_3way_patients)",
        d196_cf("MESO", "complete_3way_patients"),
        o196["cohorts"]["MESO"]["provenance"]["sample_list_counts"]["complete_3way_unique_patients"])
    rec("S0_32", "D196", "meso_tcga_PartB_split_sum",
        "Part B Epithelioid + Non-Epithelioid split sum (62 + 25 = 87) matching complete MESO cohort",
        f"{p196}:cohort_filter_metadata(MESO,partb_group_pos+neg)",
        meso_pos + meso_neg if (meso_pos > 0 and meso_neg > 0) else -1,
        o196["cohorts"]["MESO"]["provenance"]["sample_list_counts"]["complete_3way_unique_patients"])

    n_m = sum(1 for c in checks if c["matched"])
    return {
        "n_matched": n_m,
        "n_total": len(checks),
        "mismatches": len(checks) - n_m,
        "passed": bool(n_m == len(checks)),
        "rows": checks,
    }


def append_wave52_stage1_checks(stage1: dict, load_json, load_psv) -> dict:
    """Extend Stage 1 PSV->JSON recomputations to Wave 52 (D194, D195, D196): +20 checks -> 106/106."""
    checks = list(stage1["rows"])

    def add_c(cid, pkg, field, psv_val, json_val, tol=1e-6):
        pv, jv = float(psv_val), float(json_val)
        ad = abs(pv - jv)
        checks.append({
            "check_id": cid,
            "stage": "stage1_psv_to_json",
            "merged_package": pkg,
            "metric_label": field,
            "psv_recomputed": pv,
            "json_value": jv,
            "abs_diff": ad,
            "tol": tol,
            "matched": bool(ad <= tol),
        })

    # --- D194 (6 checks) ---
    r194 = parse_psv_rows(load_psv("D194", "results/ext_d194_orgagemma_v4_epistatic_vascular_external_summary.psv"))
    o194 = load_json("results/ext_d194_orgagemma_v4_epistatic_vascular_external.json")
    h0_b = [float(r["value"]) for r in r194 if r["section"] == "phase2_ext_msk_chord" and r["scope"] == "H0_Baseline_v3Genomic_Ridge" and r["metric"] == "ext_brier"][0]
    h4_b = [float(r["value"]) for r in r194 if r["section"] == "phase2_ext_msk_chord" and r["scope"] == "H4_Epistatic_Subtype_x_Driver_Interactions" and r["metric"] == "ext_brier"][0]
    add_c("W52_01", "D194", "chord.h0_brier", h0_b, o194["phase2_external_msk_chord"]["models"][0]["ext_metrics"]["brier"], 1e-6)
    add_c("W52_02", "D194", "chord.h4_brier", h4_b, o194["phase2_external_msk_chord"]["selected_winner"]["ext_metrics"]["brier"], 1e-6)
    n1_draws = [float(r["value"]) for r in r194 if r["section"] == "null_draw" and r["scope"] == "Null_1_WithinSubtypeGenomicShuffle" and r["metric"].endswith("_brier")]
    n2_draws = [float(r["value"]) for r in r194 if r["section"] == "null_draw" and r["scope"] == "Null_2_FreqMatchedNonDriverEpistasis" and r["metric"].endswith("_brier")]
    assert len(n1_draws) == 200 and len(n2_draws) == 200
    add_c("W52_03", "D194", "chord.null1_brier_mean", sum(n1_draws) / 200.0, o194["phase2_external_msk_chord"]["winner_null_controls"]["Null_1_WithinSubtypeGenomicShuffle"]["null_brier_mean"], 1e-6)
    add_c("W52_04", "D194", "chord.null2_brier_mean", sum(n2_draws) / 200.0, o194["phase2_external_msk_chord"]["winner_null_controls"]["Null_2_FreqMatchedNonDriverEpistasis"]["null_brier_mean"], 1e-6)
    hits_n2 = sum(1 for v in n2_draws if v <= h4_b + 1e-12)
    add_c("W52_05", "D194", "chord.null2_hits_brier", hits_n2, o194["phase2_external_msk_chord"]["winner_null_controls"]["Null_2_FreqMatchedNonDriverEpistasis"]["hits_brier"], 0.0)
    mb_h4 = [float(r["value"]) for r in r194 if r["section"] == "phase2_ext_mbcp_ANYTIME_PRD" and r["scope"] == "H4_Epistatic_Subtype_x_Driver_Interactions" and r["metric"] == "soft_brier"][0]
    add_c("W52_06", "D194", "mbcp.anytime.h4_brier", mb_h4, o194["phase2_external_mbcp_2022"]["observables"]["ANYTIME_PRD"]["winner_vs_h0"]["winner_brier"], 1e-6)

    # --- D195 (8 checks) ---
    r195 = parse_psv_rows(load_psv("D195", "results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal_summary.psv"))
    o195 = load_json("results/ext_d195_fresh_tgct_pcpg_epigenetic_multimodal.json")
    for cid_m, cid_r, cname, plab in [
        ("W52_07", "W52_08", "PCPG", "panel_32g"),
        ("W52_09", "W52_10", "PCPG", "panel_64g"),
        ("W52_11", "W52_12", "TGCT", "panel_64g"),
    ]:
        sc = f"{cname}_{plab}_M3_RNA_Plus_CNA"
        draws = [float(r["value"]) for r in r195 if r["section"] == "part_a_null_draw" and r["scope"] == sc]
        assert len(draws) == 200, f"Expected 200 D195 draws for {sc}, got {len(draws)}"
        m_obj = o195["cohorts"][cname]["part_a_multimodal_oos"][plab]["models"]["M3_RNA_Plus_CNA"]
        add_c(cid_m, "D195", f"{cname}.{plab}.M3.null_mean_rho", sum(draws) / 200.0, m_obj["null_mean_rho"], 1e-6)
        rk = sum(1 for v in draws if v >= float(m_obj["mean_rho"]) - 1e-12) + 1
        add_c(cid_r, "D195", f"{cname}.{plab}.M3.rank_1", rk, m_obj["rank_1"], 0.0)
    tgct_bf_obs = [float(r["value"]) for r in r195 if r["section"] == "part_b_edge" and r["scope"] == "TGCT_Delaunay" and r["metric"] == "edge_balanced_forman"][0]
    tgct_bf_draws = [float(r["value"]) for r in r195 if r["section"] == "part_b_null_draw" and r["scope"] == "TGCT_Delaunay_edge_edge_balanced_forman"]
    assert len(tgct_bf_draws) == 200
    add_c("W52_13", "D195", "TGCT.Delaunay.edge_bf.obs_diff", tgct_bf_obs, o195["cohorts"]["TGCT"]["part_b_histology_boundary"]["Delaunay"]["edge_cross_vs_same"]["edge_balanced_forman"]["obs_diff"], 1e-6)
    add_c("W52_14", "D195", "TGCT.Delaunay.edge_bf.null_mean", sum(tgct_bf_draws) / 200.0, o195["cohorts"]["TGCT"]["part_b_histology_boundary"]["Delaunay"]["edge_cross_vs_same"]["edge_balanced_forman"]["null_mean"], 1e-6)

    # --- D196 (6 checks) ---
    r196 = parse_psv_rows(load_psv("D196", "results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing_summary.psv"))
    o196 = load_json("results/ext_d196_fresh_acc_meso_riesz_a2_promoter_silencing.json")
    for cid, cname, univ in [
        ("W52_15", "ACC", "V_narrow_600"),
        ("W52_16", "ACC", "V_broad_1200"),
        ("W52_17", "MESO", "V_narrow_600"),
        ("W52_18", "MESO", "V_broad_1200"),
    ]:
        draws = [float(r["val_1"]) for r in r196 if r["section"] == "partA_matched_null_draw" and r["cohort"] == cname and r["universe_or_graph"] == univ]
        assert len(draws) == 200
        add_c(cid, "D196", f"{cname}.{univ}.matched_null_mean_rho", sum(draws) / 200.0, o196["cohorts"][cname]["part_a_promoter_silencing"]["universes"][univ]["matched_null_mean_rho"], 1e-6)
    for cid, cname in [("W52_19", "ACC"), ("W52_20", "MESO")]:
        draws = [float(r["val_1"]) for r in r196 if r["section"] == "partB_edge_null_draw" and r["cohort"] == cname and r["universe_or_graph"] == "Delaunay" and r["metric"] == "edge_balanced_forman"]
        assert len(draws) == 200
        add_c(cid, "D196", f"{cname}.Delaunay.edge_bf.null_mean_diff", sum(draws) / 200.0, o196["cohorts"][cname]["part_b_riesz_a2_and_balanced_forman"]["graphs"]["Delaunay"]["edge_cross_vs_same"]["edge_balanced_forman"]["null_mean_diff"], 1e-6)

    n_m = sum(1 for c in checks if c["matched"])
    max_ad = max(c["abs_diff"] for c in checks) if checks else 0.0
    return {
        "n_matched": n_m,
        "n_total": len(checks),
        "mismatches": len(checks) - n_m,
        "max_abs_diff": max_ad,
        "passed": bool(n_m == len(checks)),
        "rows": checks,
    }


def run_five_stage_audit(
    repo: Path,
    m59_lean: Path,
    m58_lean: Path | None = None,
    m57_lean: Path | None = None,
    m56_lean: Path | None = None,
    m55_lean: Path | None = None,
    m54_lean: Path | None = None,
    psv_overrides: dict | None = None,
    source_overrides: dict | None = None,
    live_source_api: bool = False,
    git_ref: str = "origin/main",
) -> dict:
    psv_overrides = psv_overrides or {}
    source_overrides = source_overrides or {}
    json_cache: dict[str, dict] = {}

    def load_main_json(rel_path: str) -> dict:
        if rel_path not in json_cache:
            txt = subprocess.check_output(["git", "-C", str(repo), "show", f"{git_ref}:{rel_path}"], text=True)
            json_cache[rel_path] = json.loads(txt)
        return json_cache[rel_path]

    def load_psv(pkg: str, rel_path: str) -> str:
        if pkg in psv_overrides:
            return Path(psv_overrides[pkg]).read_text(encoding="utf-8")
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{git_ref}:{rel_path}"], text=True)

    # Stage 0b: Independent Upstream Source Totals (14/14: 10 from D197 + 4 Wave 52 TCGA studies)
    stage0b = run_stage0b_independent_source_totals(
        load_main_json, live_source_api=live_source_api, source_overrides=source_overrides
    )

    # Stage 0a: CohortCounts rebuilt from PSV & JSON (16 D193 + 8 Wave 51 + 8 Wave 52 = 32)
    stage0_base = run_stage0_cohort_counts(load_main_json, load_psv)
    stage0_w51 = append_wave51_stage0a_cohort_counts(stage0_base, load_main_json, load_psv)
    stage0a = append_wave52_stage0a_cohort_counts(stage0_w51, load_main_json, load_psv)

    # Stage 1: PSV -> JSON recomputations (48 D189 + 18 Wave 50 + 20 Wave 51 + 20 Wave 52 = 106)
    stage1_base = run_stage1_psv_to_json(load_main_json, load_psv)
    stage1_w50 = append_wave50_stage1_checks(stage1_base, load_main_json, load_psv)
    stage1_w51 = append_wave51_stage1_checks(stage1_w50, load_main_json, load_psv)
    stage1 = append_wave52_stage1_checks(stage1_w51, load_main_json, load_psv)

    # Stage 2: JSON -> Lean across M54..M59 + exhaustive M59 rogue-literal scan
    def load_prior_lean(explicit_path: Path | None, d_json: str, vf_key: str) -> str:
        if explicit_path is not None and explicit_path.exists():
            return explicit_path.read_text(encoding="utf-8")
        return load_main_json(d_json)["verbatim_files"][vf_key]

    m54_src = load_prior_lean(m54_lean, "results/ext_d181_lean4_v4341_54module_kernel_number_checks.json", "SocrateAI/KernelInstantiatedMergedNumberChecks.lean")
    m55_src = load_prior_lean(m55_lean, "results/ext_d185_lean4_v4341_55module_transcription_checked.json", "SocrateAI/TranscriptionCheckedWave48Bounds.lean")
    m56_src = load_prior_lean(m56_lean, "results/ext_d189_lean4_v4341_56module_psv_json_lean_verifier.json", "SocrateAI/EndToEndPsvJsonLeanBounds.lean")
    m57_src = load_prior_lean(m57_lean, "results/ext_d193_lean4_v4341_57module_cohort_count_verifier.json", "SocrateAI/CohortCountAndDualScaleRieszBounds.lean")
    m58_src = load_prior_lean(m58_lean, "results/ext_d197_lean4_v4341_58module_source_totals_verifier.json", "SocrateAI/SourceTotalAndWave51Bounds.lean")
    m59_src = m59_lean.read_text(encoding="utf-8")

    thms_by_mod = {
        "M54": extract_theorem_statements(m54_src),
        "M55": extract_theorem_statements(m55_src),
        "M56": extract_theorem_statements(m56_src),
        "M57": extract_theorem_statements(m57_src),
        "M58": extract_theorem_statements(m58_src),
        "M59": extract_theorem_statements(m59_src),
    }

    rows_s2 = []
    counts = {"M54": [0, 0], "M55": [0, 0], "M56": [0, 0], "M57": [0, 0], "M58": [0, 0], "M59": [0, 0]}
    all_specs = CHECK_SPECS_M54_M55 + CHECK_SPECS_M56 + CHECK_SPECS_M57 + CHECK_SPECS_M58 + CHECK_SPECS_M59
    for mod_tag, thm_name, lit_id, lean_expr, pkg, jpath, kpath, tol, flabel in all_specs:
        stmt = thms_by_mod[mod_tag].get(thm_name, "")
        if re.fullmatch(r"\d+", lean_expr):
            present = bool(stmt and re.search(r"(?<!\d)" + re.escape(lean_expr) + r"(?!\d)", stmt))
        else:
            present = bool(stmt and (lean_expr in stmt))
        lean_frac = parse_lean_literal_value(lean_expr)
        lean_float = float(lean_frac)
        merged_obj = load_main_json(jpath)
        merged_raw = traverse_json(merged_obj, kpath)
        if flabel == "d185.sensitivity.perturbed_matched_ratio":
            merged_float = float(merged_raw) / float(merged_obj["transcription_audit_07_3"]["sensitivity_check"]["perturbed_total"])
        else:
            merged_float = float(merged_raw)
        abs_diff = abs(lean_float - merged_float)
        matched = bool(present and abs_diff <= tol)
        counts[mod_tag][1] += 1
        counts[mod_tag][0] += int(matched)
        rows_s2.append({
            "literal_id": lit_id,
            "module": mod_tag,
            "theorem": thm_name,
            "lean_literal_expr": lean_expr,
            "literal_present_in_lean": present,
            "lean_rational": f"{lean_frac.numerator}/{lean_frac.denominator}" if lean_frac.denominator != 1 else str(lean_frac.numerator),
            "lean_value": lean_float,
            "merged_package": pkg,
            "merged_json_path": jpath,
            "merged_field_label": flabel,
            "merged_value": merged_float,
            "abs_diff": abs_diff,
            "rounding_tol": tol,
            "matched": matched,
        })

    # Exhaustive rogue-literal single-occurrence scan across M59
    checked_m59_by_thm: dict[str, set[str]] = {}
    for _, thm_name, _, lean_expr, *_ in CHECK_SPECS_M59:
        norm_expr = re.sub(r"\s+", " ", lean_expr.strip())
        core = re.sub(r"^-\(\((.*)\)\)$", r"\1", norm_expr)
        core = re.sub(r"^-\((.*)\)$", r"\1", core)
        checked_m59_by_thm.setdefault(thm_name, set()).add(core)
    rogue_m59_literals = []
    rat_pat = re.compile(r"\(\s*\d+\s*:\s*ℝ\s*\)\s*/\s*(?:10000|1000000)\b")
    for thm_name, stmt in thms_by_mod["M59"].items():
        allowed = checked_m59_by_thm.get(thm_name, set())
        for m_rat in rat_pat.finditer(stmt):
            tok = re.sub(r"\s+", " ", m_rat.group(0).strip())
            if tok not in allowed:
                rogue_m59_literals.append({"theorem": thm_name, "rogue_literal": tok})

    s2_matched = sum(v[0] for v in counts.values())
    s2_total = sum(v[1] for v in counts.values())
    stage2 = {
        "m54_matched": counts["M54"][0], "m54_total": counts["M54"][1],
        "m55_matched": counts["M55"][0], "m55_total": counts["M55"][1],
        "m56_matched": counts["M56"][0], "m56_total": counts["M56"][1],
        "m57_matched": counts["M57"][0], "m57_total": counts["M57"][1],
        "m58_matched": counts["M58"][0], "m58_total": counts["M58"][1],
        "m59_matched": counts["M59"][0], "m59_total": counts["M59"][1],
        "n_matched": s2_matched,
        "n_total": s2_total,
        "mismatches": (s2_total - s2_matched) + len(rogue_m59_literals),
        "rogue_literals_detected": len(rogue_m59_literals),
        "rogue_m59_literals": rogue_m59_literals,
        "max_abs_diff": max(r["abs_diff"] for r in rows_s2),
        "all_present_in_lean": all(r["literal_present_in_lean"] for r in rows_s2),
        "passed": bool(s2_matched == s2_total and len(rogue_m59_literals) == 0),
        "rows": rows_s2,
    }

    passed = bool(stage0b["passed"] and stage0a["passed"] and stage1["passed"] and stage2["passed"])
    tot_m = stage0b["n_matched"] + stage0a["n_matched"] + stage1["n_matched"] + stage2["n_matched"]
    tot_n = stage0b["n_total"] + stage0a["n_total"] + stage1["n_total"] + stage2["n_total"]
    summary_line = (
        f"FIVE_STAGE_CHECK: {'PASS' if passed else 'FAIL'} "
        f"(Stage0b SourceTotals: {stage0b['n_matched']}/{stage0b['n_total']}; "
        f"Stage0a CohortCounts: {stage0a['n_matched']}/{stage0a['n_total']}; "
        f"Stage1 PSV->JSON: {stage1['n_matched']}/{stage1['n_total']}; "
        f"Stage2 JSON->Lean: M54 {stage2['m54_matched']}/{stage2['m54_total']}, "
        f"M55 {stage2['m55_matched']}/{stage2['m55_total']}, "
        f"M56 {stage2['m56_matched']}/{stage2['m56_total']}, "
        f"M57 {stage2['m57_matched']}/{stage2['m57_total']}, "
        f"M58 {stage2['m58_matched']}/{stage2['m58_total']}, "
        f"M59 {stage2['m59_matched']}/{stage2['m59_total']}, "
        f"total {stage2['n_matched']}/{stage2['n_total']}, "
        f"rogue_m59={stage2['rogue_literals_detected']})"
    )
    return {
        "instruction_ids": ["01-3", "03-1", "03-2", "12-3", "10-3", "07-3"],
        "git_ref_checked": git_ref,
        "stage0b_independent_source_totals": stage0b,
        "stage0a_cohort_counts": stage0a,
        "stage1_psv_to_json": stage1,
        "stage2_json_to_lean": stage2,
        "total_end_to_end_matched": tot_m,
        "total_end_to_end_checked": tot_n,
        "passed": passed,
        "summary_line": summary_line,
    }


def run_selftest(repo_root: Path, git_ref: str = "HEAD") -> int:
    """Self-contained offline self-test (REV-2026-12-08-05 Instruction 05-1):
    1) Extracts verbatim Module #59 Lean source from committed D201 JSON on git_ref
       and verifies full 580/580 offline replay PASS (rogue_m59 == 0).
    2) Injects two negative 1-digit mutations (Stage 0b source total & Stage 2
       single-occurrence M59 Lean literal) and asserts both fail cleanly.
    """
    d201_rel = "results/ext_d201_lean4_v4341_59module_null_share_gating_verifier.json"
    raw = subprocess.check_output(
        ["git", "-C", str(repo_root), "show", f"{git_ref}:{d201_rel}"],
        text=True,
    )
    d201 = json.loads(raw)
    m59_src = d201["verbatim_files"]["SocrateAI/NullShareGatingAndWave52Bounds.lean"]
    with tempfile.TemporaryDirectory(prefix="five_stage_selftest_") as td:
        m59_path = Path(td) / "NullShareGatingAndWave52Bounds.lean"
        m59_path.write_text(m59_src, encoding="utf-8")

        res_ok = run_five_stage_audit(
            repo_root,
            m59_path,
            live_source_api=False,
            git_ref=git_ref,
        )
        if not res_ok["passed"] or res_ok["total_end_to_end_matched"] != res_ok["total_end_to_end_checked"]:
            print("SELFTEST FAIL (baseline):", res_ok["summary_line"], file=sys.stderr)
            return 1

        # Negative mutation 1: 1-digit Stage 0b source total override
        res_mut_src = run_five_stage_audit(
            repo_root,
            m59_path,
            source_overrides={"tgct_tcga_pan_can_atlas_2018": 150},
            live_source_api=False,
            git_ref=git_ref,
        )
        if res_mut_src["passed"]:
            print("SELFTEST FAIL: Stage 0b 1-digit mutation was not rejected", file=sys.stderr)
            return 1

        # Negative mutation 2: single-occurrence 1-digit Lean literal in M59
        mut_target = "((643697 : ℝ) / 1000000)"
        mut_repl = "((643698 : ℝ) / 1000000)"
        if mut_target not in m59_src:
            print("SELFTEST FAIL: expected M59 literal target missing", file=sys.stderr)
            return 1
        m59_mut_path = Path(td) / "NullShareGatingAndWave52Bounds_mut.lean"
        m59_mut_path.write_text(m59_src.replace(mut_target, mut_repl, 1), encoding="utf-8")
        res_mut_lean = run_five_stage_audit(
            repo_root,
            m59_mut_path,
            live_source_api=False,
            git_ref=git_ref,
        )
        if res_mut_lean["passed"] or res_mut_lean["stage2_json_to_lean"]["rogue_literals_detected"] < 1:
            print("SELFTEST FAIL: Stage 2 single-occurrence M59 mutation was not rejected", file=sys.stderr)
            return 1

    print(
        f"SELFTEST PASS ({res_ok['total_end_to_end_matched']}/{res_ok['total_end_to_end_checked']} "
        f"offline replay + 2/2 negative 1-digit mutations rejected; rogue_m59=0)"
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Five-stage end-to-end verifier moved to sim/ per REV-2026-12-08-05 (05-1)")
    ap.add_argument("--selftest", action="store_true", help="Run self-contained offline 580/580 + 2 negative-mutation self-test")
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--m59-lean", type=Path, default=None)
    ap.add_argument("--m58-lean", type=Path, default=None)
    ap.add_argument("--m57-lean", type=Path, default=None)
    ap.add_argument("--m56-lean", type=Path, default=None)
    ap.add_argument("--m55-lean", type=Path, default=None)
    ap.add_argument("--m54-lean", type=Path, default=None)
    ap.add_argument("--override-psv", action="append", default=[], help="PKG=/path/to/psv")
    ap.add_argument("--override-source", action="append", default=[], help="STUDY_ID=INT_COUNT")
    ap.add_argument("--live-source-api", action="store_true", help="Query live cBioPortal /api/studies/<id>")
    ap.add_argument("--git-ref", type=str, default="origin/main")
    ap.add_argument("--out-json", type=Path, default=None)
    args = ap.parse_args()

    if args.selftest:
        repo_root = args.repo if args.repo is not None else Path(__file__).resolve().parent.parent
        ref = args.git_ref if args.git_ref != "origin/main" else "HEAD"
        return run_selftest(repo_root, git_ref=ref)

    if args.repo is None or args.m59_lean is None:
        ap.error("--repo and --m59-lean are required unless --selftest is passed")

    psv_overrides = {}
    for item in args.override_psv:
        pkg, pstr = item.split("=", 1)
        psv_overrides[pkg] = Path(pstr)

    source_overrides = {}
    for item in args.override_source:
        sid, sval = item.split("=", 1)
        source_overrides[sid] = int(sval)

    res = run_five_stage_audit(
        args.repo,
        args.m59_lean,
        args.m58_lean,
        args.m57_lean,
        args.m56_lean,
        args.m55_lean,
        args.m54_lean,
        psv_overrides=psv_overrides,
        source_overrides=source_overrides,
        live_source_api=args.live_source_api,
        git_ref=args.git_ref,
    )
    if args.out_json is not None:
        args.out_json.write_text(json.dumps(res, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(res["summary_line"])
    if not res["passed"]:
        for r in res["stage0b_independent_source_totals"]["rows"]:
            if not r["matched"]:
                print("STAGE0B MISMATCH:", r, file=sys.stderr)
        for r in res["stage0a_cohort_counts"]["rows"]:
            if not r["matched"]:
                print("STAGE0A MISMATCH:", r, file=sys.stderr)
        for r in res["stage1_psv_to_json"]["rows"]:
            if not r["matched"]:
                print("STAGE1 MISMATCH:", r, file=sys.stderr)
        for r in res["stage2_json_to_lean"]["rows"]:
            if not r["matched"]:
                print("STAGE2 MISMATCH:", r, file=sys.stderr)
        for rg in res["stage2_json_to_lean"]["rogue_m59_literals"]:
            print("STAGE2 ROGUE M59 LITERAL:", rg, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
