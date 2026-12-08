"""Tests for xgudhi_tda/topological_organ_simulator.py (4-pillar OrgaSim-Topo CPU/GPU-ready simulator)."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MOD_PATH = ROOT / "xgudhi_tda" / "topological_organ_simulator.py"


def test_orgasim_topo_cli_selftest():
    proc = subprocess.run(
        [sys.executable, "-B", "-P", str(MOD_PATH), "--selftest"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "PASS" in proc.stdout
