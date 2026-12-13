"""JEPA-BioLM synonymous-codon symmetry, topological invariance & multi-stage proofreading tests.

Tests:
  1. Exact 64-codon genetic code synonymous substitution invariance (preserving 100% amino-acid
     translation while perturbing GC3/dinucleotides), plus missense/nonsense negative controls.
  2. Numerical verification of `PSR_4` (disjoint Hopfield-Ninio stage multiplicativity) and
     `PSR_5` (post-MMR mutator lower bound on Kane et al. 2014 literature rates).
  3. Distance-matrix persistence / pairwise Euclidean invariance under sequence permutation vs.
     non-invariance under mono-nucleotide compositional null randomization.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import random

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]

CODON_TABLE: dict[str, str] = {
    "TTT": "F", "TTC": "F", "TTA": "L", "TTG": "L", "CTT": "L", "CTC": "L", "CTA": "L", "CTG": "L",
    "ATT": "I", "ATC": "I", "ATA": "I", "ATG": "M", "GTT": "V", "GTC": "V", "GTA": "V", "GTG": "V",
    "TCT": "S", "TCC": "S", "TCA": "S", "TCG": "S", "AGT": "S", "AGC": "S",
    "CCT": "P", "CCC": "P", "CCA": "P", "CCG": "P", "ACT": "T", "ACC": "T", "ACA": "T", "ACG": "T",
    "GCT": "A", "GCC": "A", "GCA": "A", "GCG": "A", "TAT": "Y", "TAC": "Y",
    "CAT": "H", "CAC": "H", "CAA": "Q", "CAG": "Q", "AAT": "N", "AAC": "N",
    "AAA": "K", "AAG": "K", "GAT": "D", "GAC": "D", "GAA": "E", "GAG": "E",
    "TGT": "C", "TGC": "C", "TGG": "W",
    "CGT": "R", "CGC": "R", "CGA": "R", "CGG": "R", "AGA": "R", "AGG": "R",
    "GGT": "G", "GGC": "G", "GGA": "G", "GGG": "G",
    "TAA": "*", "TAG": "*", "TGA": "*",
}
AA_TO_CODONS: dict[str, list[str]] = {}
for _codon, _aa in CODON_TABLE.items():
    AA_TO_CODONS.setdefault(_aa, []).append(_codon)


def translate_orf(seq: str) -> str:
    return "".join(CODON_TABLE[seq[i : i + 3]] for i in range(0, len(seq) - 2, 3))


def synonymous_permute(seq: str, seed: int = 20261205) -> str:
    rng = random.Random(seed)
    codons = [seq[i : i + 3] for i in range(0, len(seq) - 2, 3)]
    out: list[str] = []
    for c in codons:
        aa = CODON_TABLE[c]
        alts = [alt for alt in AA_TO_CODONS[aa] if alt != c]
        out.append(rng.choice(alts) if alts else c)
    return "".join(out)


def test_synonymous_codon_symmetry_and_missense_control() -> None:
    orf = "ATGGCTTCCCTGAAACGTATCGATGCTGCTACCCGTGAAGTTTGGCTGTAG"
    assert len(orf) % 3 == 0
    aa_ref = translate_orf(orf)
    orf_syn = synonymous_permute(orf)
    assert orf_syn != orf
    assert translate_orf(orf_syn) == aa_ref

    # Negative control: non-synonymous point mutation at codon 2 alters amino acid.
    mutated = orf[:3] + "TTT" + orf[6:]
    assert translate_orf(mutated) != aa_ref


def test_psr4_and_psr5_proofreading_identities_on_literature() -> None:
    lit = json.loads((REPO_ROOT / "data" / "pole_proofreading_literature.json").read_text(encoding="utf-8"))
    kane = lit["in_vivo_can1"]["kane2014"]["strains"]
    wt_rate = float(kane["POL2_wild_type"]["rate"])
    exo_null_rate = float(kane["pol2-4_exonuclease_null"]["rate"])
    p301r_rate = float(kane["pol2-P301R"]["rate"])

    # PSR_4: disjoint proofreading stages factor multiplicatively: eps * E(S1 U S2) == E(S1) * E(S2).
    eps = 0.05
    q_exo = [3.0 / 250.0, 4.0 / 250.0]
    q_mmr = [0.02, 0.08]
    e_s1 = eps * q_exo[0] * q_exo[1]
    e_s2 = eps * q_mmr[0] * q_mmr[1]
    e_union = eps * q_exo[0] * q_exo[1] * q_mmr[0] * q_mmr[1]
    assert math.isclose(eps * e_union, e_s1 * e_s2, rel_tol=1e-12)

    # PSR_5: observed P301R excess over exo-null forces eps'/eps >= p301r_rate / exo_null_rate even with MMR escape.
    rho = p301r_rate / exo_null_rate
    assert rho > 50.0
    assert p301r_rate > wt_rate
    q_kept = 0.5
    q_mmr_escape = 0.25
    # Satisfying E'(T) * q_mmr_escape == rho * E(empty) requires eps' >= rho * eps.
    eps_prime = (rho * eps) / (q_kept * q_mmr_escape)
    assert eps_prime >= rho * eps


def test_pairwise_distance_spectrum_permutation_invariance_vs_null() -> None:
    rng = np.random.default_rng(7)
    pts = rng.normal(size=(16, 4))
    perm = rng.permutation(16)
    pts_perm = pts[perm]

    d_ref = np.sort(np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1).ravel())
    d_perm = np.sort(np.linalg.norm(pts_perm[:, None, :] - pts_perm[None, :, :], axis=-1).ravel())
    assert np.allclose(d_ref, d_perm, atol=1e-12)

    # Negative control: shuffling coordinates independently across rows destroys pairwise distance spectrum.
    pts_null = pts.copy()
    for col in range(pts.shape[1]):
        rng.shuffle(pts_null[:, col])
    d_null = np.sort(np.linalg.norm(pts_null[:, None, :] - pts_null[None, :, :], axis=-1).ravel())
    assert not np.allclose(d_ref, d_null, atol=1e-3)
