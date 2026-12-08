"""Tests for scripts/t4_cellgemma_v2_blend_gating_probe.py and scripts/orgagemma_v4_confidence_gated.py."""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_cellgemma_v2_t4_probe_selftest():
    probe = ROOT / "scripts" / "t4_cellgemma_v2_blend_gating_probe.py"
    proc = subprocess.run(
        [sys.executable, "-B", "-P", str(probe), "--selftest"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "CELLGEMMA_V2_T4_HANDOFF_SELFTEST: PASS" in proc.stdout


def test_orgagemma_v4_confidence_gated_ast_and_hygiene():
    src = (ROOT / "scripts" / "orgagemma_v4_confidence_gated.py").read_text(encoding="utf-8")
    ast.parse(src)
    assert "/Users/" not in src
    assert "C:\\\\" not in src
