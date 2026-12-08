"""Tests for formal/ANSE/NullShareGatingAndWave52Bounds.lean and scripts/verify_source_cohort_psv_json_lean.py."""
from __future__ import annotations

import ast
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_null_share_gating_lean_structure_and_hygiene():
    lean_txt = (ROOT / "formal" / "ANSE" / "NullShareGatingAndWave52Bounds.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_txt
    assert "axiom " not in lean_txt
    assert "namespace ANSE.NullShareGatingAndWave52Bounds" in lean_txt
    theorems = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", lean_txt, re.M)
    defs = re.findall(r"^(?:noncomputable\s+)?def\s+([A-Za-z0-9_]+)", lean_txt, re.M)
    assert len(theorems) == 20, f"Expected 20 theorems/lemmas, got {len(theorems)}"
    assert len(defs) == 10, f"Expected 10 defs, got {len(defs)}"


def test_five_stage_verifier_ast_and_cli_help():
    ver_path = ROOT / "scripts" / "verify_source_cohort_psv_json_lean.py"
    src = ver_path.read_text(encoding="utf-8")
    ast.parse(src)
    assert "/Users/" not in src
    proc = subprocess.run(
        [sys.executable, "-B", "-P", str(ver_path), "--help"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "--selftest" in proc.stdout
