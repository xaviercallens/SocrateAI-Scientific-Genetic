/-
  MethylationInvariance.lean — sign conditions on the boundary of the state
  simplex and bounds on the velocity, for the three-state methylation mean
  field, 2026-12-12. Produced by a language model; no human has read these
  proofs.

  Purpose: give a numerical solver statements it can be checked against.
  The state is (u, m) with h = 1 - u - m, in the simplex u ≥ 0, m ≥ 0, h ≥ 0.

  PROVED HERE, for all non-negative rate constants:
    * on each face of the simplex the velocity does not point outward
      (`inward_u`, `inward_m`, `inward_h`), strictly so when the standard
      rates are positive and the point is not the opposite corner;
    * hence no steady state lies on the faces u = 0 or m = 0 away from that
      corner (`no_steady_u_face`, `no_steady_m_face`);
    * inside the simplex each velocity component is bounded by sums of rate
      constants (`F1_bounds`, `F2_bounds`).

  NOT PROVED HERE: that these sign conditions make the simplex forward
  invariant under the flow (Nagumo's tangency theorem, taken from the
  literature); existence or uniqueness of solutions; anything about a
  numerical method; anything about a cell.

  Use: a computed trajectory that leaves the simplex by more than its error
  tolerance, or whose velocity exceeds the bounds, reveals a solver or
  transcription error, not a property of the model.

  F1, F2 are repeated verbatim from MethylationSwitch.lean.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ElenchusEpi.Invariance

/-- du/dt. -/
def F1 (k1 k3 a c u m : ℝ) : ℝ := (k3 + c * u) * (1 - u - m) - (k1 + a * m) * u

/-- dm/dt. -/
def F2 (k2 k4 b d u m : ℝ) : ℝ := (k2 + b * m) * (1 - u - m) - (k4 + d * u) * m

/-- On the face u = 0 the velocity of u is non-negative. -/
theorem inward_u (k1 k3 a c m : ℝ) (h3 : 0 ≤ k3) (hm : m ≤ 1) : 0 ≤ F1 k1 k3 a c 0 m := by
  have h : F1 k1 k3 a c 0 m = k3 * (1 - m) := by unfold F1; ring
  rw [h]; exact mul_nonneg h3 (by linarith)

/-- On the face m = 0 the velocity of m is non-negative. -/
theorem inward_m (k2 k4 b d u : ℝ) (h2 : 0 ≤ k2) (hu : u ≤ 1) : 0 ≤ F2 k2 k4 b d u 0 := by
  have h : F2 k2 k4 b d u 0 = k2 * (1 - u) := by unfold F2; ring
  rw [h]; exact mul_nonneg h2 (by linarith)

/-- On the face h = 0 (u + m = 1) the velocity of h = 1 - u - m is non-negative. -/
theorem inward_h (k1 k2 k3 k4 a b c d u m : ℝ) (h1 : 0 ≤ k1) (h4 : 0 ≤ k4) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hs : u + m = 1) :
    F1 k1 k3 a c u m + F2 k2 k4 b d u m ≤ 0 := by
  have hz : 1 - u - m = 0 := by linarith
  have h : F1 k1 k3 a c u m + F2 k2 k4 b d u m = -((k1 + a * m) * u + (k4 + d * u) * m) := by
    unfold F1 F2; rw [hz]; ring
  rw [h]
  have p1 : 0 ≤ (k1 + a * m) * u := mul_nonneg (add_nonneg h1 (mul_nonneg ha hm)) hu
  have p2 : 0 ≤ (k4 + d * u) * m := mul_nonneg (add_nonneg h4 (mul_nonneg hd hu)) hm
  linarith

/-- Strict version on u = 0: with k3 > 0 and m < 1 the state moves into the simplex. -/
theorem inward_u_strict (k1 k3 a c m : ℝ) (h3 : 0 < k3) (hm : m < 1) : 0 < F1 k1 k3 a c 0 m := by
  have h : F1 k1 k3 a c 0 m = k3 * (1 - m) := by unfold F1; ring
  rw [h]; exact mul_pos h3 (by linarith)

/-- Strict version on m = 0. -/
theorem inward_m_strict (k2 k4 b d u : ℝ) (h2 : 0 < k2) (hu : u < 1) : 0 < F2 k2 k4 b d u 0 := by
  have h : F2 k2 k4 b d u 0 = k2 * (1 - u) := by unfold F2; ring
  rw [h]; exact mul_pos h2 (by linarith)

/-- No steady state on the face u = 0 away from the corner m = 1. -/
theorem no_steady_u_face (k1 k3 a c m : ℝ) (h3 : 0 < k3) (hm : m < 1) : F1 k1 k3 a c 0 m ≠ 0 :=
  ne_of_gt (inward_u_strict k1 k3 a c m h3 hm)

/-- No steady state on the face m = 0 away from the corner u = 1. -/
theorem no_steady_m_face (k2 k4 b d u : ℝ) (h2 : 0 < k2) (hu : u < 1) : F2 k2 k4 b d u 0 ≠ 0 :=
  ne_of_gt (inward_m_strict k2 k4 b d u h2 hu)

/-- In the simplex, du/dt lies between -(k1 + a) and k3 + c. -/
theorem F1_bounds (k1 k3 a c u m : ℝ) (h1 : 0 ≤ k1) (h3 : 0 ≤ k3) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hs : u + m ≤ 1) :
    -(k1 + a) ≤ F1 k1 k3 a c u m ∧ F1 k1 k3 a c u m ≤ k3 + c := by
  have hh : 0 ≤ 1 - u - m := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hh1 : 1 - u - m ≤ 1 := by linarith
  have A0 : 0 ≤ (k3 + c * u) * (1 - u - m) := mul_nonneg (add_nonneg h3 (mul_nonneg hc hu)) hh
  have B0 : 0 ≤ (k1 + a * m) * u := mul_nonneg (add_nonneg h1 (mul_nonneg ha hm)) hu
  have cu : c * u ≤ c := by nlinarith
  have am : a * m ≤ a := by nlinarith
  have A1 : (k3 + c * u) * (1 - u - m) ≤ k3 + c := by
    have : (k3 + c * u) * (1 - u - m) ≤ (k3 + c * u) * 1 :=
      mul_le_mul_of_nonneg_left hh1 (add_nonneg h3 (mul_nonneg hc hu))
    linarith
  have B1 : (k1 + a * m) * u ≤ k1 + a := by
    have : (k1 + a * m) * u ≤ (k1 + a * m) * 1 :=
      mul_le_mul_of_nonneg_left hu1 (add_nonneg h1 (mul_nonneg ha hm))
    linarith
  unfold F1
  constructor <;> linarith

/-- In the simplex, dm/dt lies between -(k4 + d) and k2 + b. -/
theorem F2_bounds (k2 k4 b d u m : ℝ) (h2 : 0 ≤ k2) (h4 : 0 ≤ k4) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hs : u + m ≤ 1) :
    -(k4 + d) ≤ F2 k2 k4 b d u m ∧ F2 k2 k4 b d u m ≤ k2 + b := by
  have hh : 0 ≤ 1 - u - m := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hh1 : 1 - u - m ≤ 1 := by linarith
  have A0 : 0 ≤ (k2 + b * m) * (1 - u - m) := mul_nonneg (add_nonneg h2 (mul_nonneg hb hm)) hh
  have B0 : 0 ≤ (k4 + d * u) * m := mul_nonneg (add_nonneg h4 (mul_nonneg hd hu)) hm
  have bm : b * m ≤ b := by nlinarith
  have du : d * u ≤ d := by nlinarith
  have A1 : (k2 + b * m) * (1 - u - m) ≤ k2 + b := by
    have : (k2 + b * m) * (1 - u - m) ≤ (k2 + b * m) * 1 :=
      mul_le_mul_of_nonneg_left hh1 (add_nonneg h2 (mul_nonneg hb hm))
    linarith
  have B1 : (k4 + d * u) * m ≤ k4 + d := by
    have : (k4 + d * u) * m ≤ (k4 + d * u) * 1 :=
      mul_le_mul_of_nonneg_left hm1 (add_nonneg h4 (mul_nonneg hd hu))
    linarith
  unfold F2
  constructor <;> linarith

end ElenchusEpi.Invariance
