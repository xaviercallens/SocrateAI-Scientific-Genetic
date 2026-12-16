"""Regression & Direction-D1 synthesis-ratio threshold tests (`SocrateAI-Scientific-Genetic`)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]


def compute_rescue_amplification_ratio(mutant_rate: int, exo_null_rate: int) -> Fraction:
    if mutant_rate < 0 or exo_null_rate <= 0:
        raise ValueError("Rates must satisfy mutant_rate >= 0 and exo_null_rate > 0")
    return Fraction(mutant_rate, exo_null_rate)


def test_exact_kane2014_interacting_stage_rescue_bound() -> None:
    lit = json.loads((REPO_ROOT / "data" / "pole_proofreading_literature.json").read_text(encoding="utf-8"))
    kane = lit["in_vivo_can1"]["kane2014"]["strains"]
    rho = compute_rescue_amplification_ratio(
        int(kane["pol2-P301R"]["rate"]),
        int(kane["pol2-4_exonuclease_null"]["rate"]),
    )
    assert rho == Fraction(575, 11)
    assert rho > 52
    assert rho < 53
    # Stage-removal model requires rho <= 1; strictly falsified
    assert not (rho <= 1)


def test_invivo_vs_invitro_inversion_and_negative_controls() -> None:
    lit = json.loads((REPO_ROOT / "data" / "pole_proofreading_literature.json").read_text(encoding="utf-8"))
    iv = lit["in_vitro_fidelity"]["base_substitution_error_rate"]
    invitro_rho = compute_rescue_amplification_ratio(int(iv["P301R"]), int(iv["exonuclease_null"]))
    assert invitro_rho < 1
    with pytest.raises(ValueError):
        compute_rescue_amplification_ratio(10, 0)
    with pytest.raises(ValueError):
        compute_rescue_amplification_ratio(-1, 44)
