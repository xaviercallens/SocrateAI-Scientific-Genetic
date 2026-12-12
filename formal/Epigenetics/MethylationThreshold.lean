/-
  MethylationThreshold.lean — G3.4, uniqueness of the steady state under
  reduced writer rates, 2026-11-20 (protocol/PREREG-G3.4-writer-threshold.md).
  Produced by a language model; no human has read these proofs.

  Model: program/MODEL.md (our mean-field reduction of a published model;
  transcription unchecked). Constants of the G3.1 witness with the four
  methylation rates multiplied by θ: k1 = θ·5243, k2 = θ·360, a = θ·14210,
  b = θ·11520; k3 = 2205, k4 = 4014, c = d = 8820.

  PROVED HERE: for every θ with 0 < θ ≤ 2/3, two steady states with u > 0
  are equal. NOT PROVED HERE: existence of that steady state, its stability,
  the exact thresholds (tier C, sim/threshold.py), anything for θ > 2/3.
  Nothing about a drug, a cell or a patient.

  F1, F2 are repeated verbatim from MethylationSwitch.lean.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ElenchusEpi.Methylation

/-- du/dt. Standard rates k1 (u→h), k3 (h→u); collaborative a (u→h helped by m), c (h→u helped by u). -/
def F1 (k1 k3 a c u m : ℝ) : ℝ := (k3 + c * u) * (1 - u - m) - (k1 + a * m) * u

/-- dm/dt. Standard rates k2 (h→m), k4 (m→h); collaborative b (h→m helped by m), d (m→h helped by u). -/
def F2 (k2 k4 b d u m : ℝ) : ℝ := (k2 + b * m) * (1 - u - m) - (k4 + d * u) * m

/-- A quartic whose four lower coefficients are ≤ 0, the constant one < 0, has at most one positive root. -/
theorem quartic_one_positive_root (c4 c3 c2 c1 c0 x y : ℝ)
    (h3 : c3 ≤ 0) (h2 : c2 ≤ 0) (h1 : c1 ≤ 0) (h0 : c0 < 0) (hx : 0 < x) (hy : 0 < y)
    (ex : c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0)
    (ey : c4 * y ^ 4 + c3 * y ^ 3 + c2 * y ^ 2 + c1 * y + c0 = 0) : x = y := by
  have id : (y - x) * (c3 * (x ^ 3 * y ^ 3) + c2 * (x ^ 2 * y ^ 2 * (x + y))
      + c1 * (x * y * (x ^ 2 + x * y + y ^ 2)) + c0 * ((x + y) * (x ^ 2 + y ^ 2))) = 0 := by
    linear_combination y ^ 4 * ex - x ^ 4 * ey
  have t3 : c3 * (x ^ 3 * y ^ 3) ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨h3, by positivity⟩)
  have t2 : c2 * (x ^ 2 * y ^ 2 * (x + y)) ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨h2, by positivity⟩)
  have t1 : c1 * (x * y * (x ^ 2 + x * y + y ^ 2)) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inr ⟨h1, by positivity⟩)
  have t0 : c0 * ((x + y) * (x ^ 2 + y ^ 2)) < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
  rcases mul_eq_zero.mp id with h | h
  · linarith
  · linarith

/-- Elimination of m: at a steady state, u is a root of an explicit quartic with coefficients in θ. -/
theorem steady_quartic (θ u m : ℝ)
    (e1 : F1 (θ * 5243) 2205 (θ * 14210) 8820 u m = 0)
    (e2 : F2 (θ * 360) 4014 (θ * 11520) 8820 u m = 0) :
    777924000 * (1856 * θ ^ 2 + 1421 * θ + 882) * u ^ 4
      + 4321800 * (181772 * θ ^ 3 - 566297 * θ ^ 2 + 18945 * θ - 7128) * u ^ 3
      + -432180 * (2488396 * θ ^ 3 - 3403669 * θ ^ 2 + 847062 * θ + 1055835) * u ^ 2
      + 5834430 * (87340 * θ ^ 2 - 13603 * θ - 30765) * u
      + -19516168350 = 0 := by
  unfold F1 at e1
  unfold F2 at e2
  linear_combination (2205 + 8820 * u + θ * 14210 * u) ^ 2 * e2
    - (163699200 * m * u * θ ^ 2 + 101606400 * m * u * θ + 25401600 * m * θ
        + 163699200 * u ^ 2 * θ ^ 2 + 125332200 * u ^ 2 * θ + 77792400 * u ^ 2
        - 218982960 * u * θ ^ 2 + 60214140 * u * θ + 54851580 * u + 793800 * θ + 8850870) * e1

/-- For every θ in (0, 2/3], two steady states with u > 0 are equal. -/
theorem unique_low_writer (θ u m u' m' : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 2 / 3)
    (hu : 0 < u) (hu' : 0 < u')
    (e1 : F1 (θ * 5243) 2205 (θ * 14210) 8820 u m = 0)
    (e2 : F2 (θ * 360) 4014 (θ * 11520) 8820 u m = 0)
    (e1' : F1 (θ * 5243) 2205 (θ * 14210) 8820 u' m' = 0)
    (e2' : F2 (θ * 360) 4014 (θ * 11520) 8820 u' m' = 0) : u = u' ∧ m = m' := by
  have hd : 0 ≤ 2 / 3 - θ := by linarith
  have c3 : 181772 * θ ^ 3 - 566297 * θ ^ 2 + 18945 * θ - 7128 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg θ) hd, sq_nonneg (θ - 1 / 47)]
  have c2 : 0 ≤ 2488396 * θ ^ 3 - 3403669 * θ ^ 2 + 847062 * θ + 1055835 := by
    nlinarith [mul_nonneg hθ.le hd, pow_pos hθ 3]
  have c1 : 87340 * θ ^ 2 - 13603 * θ - 30765 ≤ 0 := by
    nlinarith [mul_nonneg hθ.le hd]
  have huu : u = u' := by
    apply quartic_one_positive_root _ _ _ _ _ u u' _ _ _ _ hu hu'
      (steady_quartic θ u m e1 e2) (steady_quartic θ u' m' e1' e2')
    · exact mul_nonpos_iff.mpr (Or.inl ⟨by norm_num, c3⟩)
    · exact mul_nonpos_iff.mpr (Or.inr ⟨by norm_num, c2⟩)
    · exact mul_nonpos_iff.mpr (Or.inl ⟨by norm_num, c1⟩)
    · norm_num
  refine ⟨huu, ?_⟩
  subst huu
  have hD : 0 < 2205 + 8820 * u + θ * 14210 * u := by positivity
  have h : (m - m') * (2205 + 8820 * u + θ * 14210 * u) = 0 := by
    unfold F1 at e1 e1'
    linear_combination e1' - e1
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

end ElenchusEpi.Methylation

#print axioms ElenchusEpi.Methylation.quartic_one_positive_root
#print axioms ElenchusEpi.Methylation.steady_quartic
#print axioms ElenchusEpi.Methylation.unique_low_writer
