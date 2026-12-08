"""Tests for xgudhi_tda/ricci_and_complex_primitives.py (Topping Def. 1 F5 exact unit checks + Hodge + ORC W1)."""
from __future__ import annotations

import importlib.util
import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MOD_PATH = ROOT / "xgudhi_tda" / "ricci_and_complex_primitives.py"


def _load_mod():
    spec = importlib.util.spec_from_file_location("ricci_and_complex_primitives", MOD_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def _torus_graph(n: int):
    adj = {r * n + c: set() for r in range(n) for c in range(n)}
    edges = []
    for r in range(n):
        for c in range(n):
            u = r * n + c
            for dr, dc in ((0, 1), (1, 0)):
                v = ((r + dr) % n) * n + ((c + dc) % n)
                adj[u].add(v)
                adj[v].add(u)
                edges.append((min(u, v), max(u, v)))
    return adj, sorted(set(edges))


def test_topping_def1_known_graphs_f5():
    mod = _load_mod()
    # C_4: d=2, tri=0, |S4|=2, gmax=1, dmax=2 => 1 + 1 - 2 + 2/(1*2) = +1.0
    adj_c4 = {0: {1, 3}, 1: {0, 2}, 2: {1, 3}, 3: {2, 0}}
    edges_c4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    bf_c4 = mod.balanced_forman_curvature(adj_c4, edges_c4)
    for e, val in bf_c4.items():
        assert math.isclose(val, 1.0, abs_tol=1e-12), f"C4 {e}: {val}"

    # 5x5 Z^2 torus: d=4, tri=0, |S4|=4, gmax=1, dmax=4 => 0.5 + 0.5 - 2 + 4/(1*4) = 0.0
    adj_t5, edges_t5 = _torus_graph(5)
    bf_t5 = mod.balanced_forman_curvature(adj_t5, edges_t5)
    for e, val in bf_t5.items():
        assert math.isclose(val, 0.0, abs_tol=1e-12), f"T5 {e}: {val}"

    # 4x4 Z^2 torus: d=4, tri=0, |S4|=6, gmax=1, dmax=4 => 0.5 + 0.5 - 2 + 6/(1*4) = +0.5
    adj_t4, edges_t4 = _torus_graph(4)
    bf_t4 = mod.balanced_forman_curvature(adj_t4, edges_t4)
    for e, val in bf_t4.items():
        assert math.isclose(val, 0.5, abs_tol=1e-12), f"T4 {e}: {val}"


def test_ollivier_ricci_w1_known_graphs():
    mod = _load_mod()
    # K_4 (alpha=0.5): exact ORC W_1 = +2/3
    adj_k4 = {i: {j for j in range(4) if j != i} for i in range(4)}
    edges_k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    orc_k4 = mod.ollivier_ricci_curvature_w1(adj_k4, edges_k4, alpha_lazy=0.5)
    for e, val in orc_k4.items():
        assert math.isclose(val, 2.0 / 3.0, abs_tol=1e-9), f"K4 {e}: {val}"

    # C_4 (alpha=0.5): exact ORC W_1 = +0.5
    adj_c4 = {0: {1, 3}, 1: {0, 2}, 2: {1, 3}, 3: {2, 0}}
    edges_c4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    orc_c4 = mod.ollivier_ricci_curvature_w1(adj_c4, edges_c4, alpha_lazy=0.5)
    for e, val in orc_c4.items():
        assert math.isclose(val, 0.5, abs_tol=1e-9), f"C4 {e}: {val}"


def test_ricci_module_cli_selftest():
    proc = subprocess.run(
        [sys.executable, "-B", "-P", str(MOD_PATH), "--selftest"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_lean_ricci_primitives_hygiene():
    lean_txt = (ROOT / "formal" / "ANSE" / "DiscreteRicciAndHodgePrimitives.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_txt
    assert "axiom " not in lean_txt
    assert "namespace ANSE.DiscreteRicciAndHodgePrimitives" in lean_txt
