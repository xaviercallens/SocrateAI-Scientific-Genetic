/-
  ToySwitch.lean — positive control of the G3 pipeline, 2026-11-17
  (protocol/PREREG-G3pc-toy-switch.md). Produced by a language model; no
  human has read these proofs.

  A one-variable polynomial switch: m is the fraction of marked nucleosomes,
      dm/dt = f a b m = a * m^2 * (1 - m) - b * m.
  Known, elementary mathematics (same form as Micheelsen et al. 2010, where
  bistability needs F > 4). Nothing here is a statement about a cell.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ElenchusEpi.Toy

/-- Velocity of the toy switch. -/
def f (a b m : ℝ) : ℝ := a * m ^ 2 * (1 - m) - b * m

/-- For a = 16, b = 3 the steady states are exactly 0, 1/4 and 3/4. -/
theorem toy_zeros (m : ℝ) : f 16 3 m = 0 ↔ m = 0 ∨ m = 1 / 4 ∨ m = 3 / 4 := by
  have h : f 16 3 m = -(m * ((4 * m - 1) * (4 * m - 3))) := by unfold f; ring
  rw [h, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h0 | h1 | h3)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h0 | h1 | h3)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- Below the threshold 1/4 the mark is lost. -/
theorem toy_neg_low (m : ℝ) (h0 : 0 < m) (h1 : m < 1 / 4) : f 16 3 m < 0 := by
  have h : f 16 3 m = -(m * ((1 - 4 * m) * (3 - 4 * m))) := by unfold f; ring
  rw [h]
  have : 0 < m * ((1 - 4 * m) * (3 - 4 * m)) :=
    mul_pos h0 (mul_pos (by linarith) (by linarith))
  linarith

/-- Between 1/4 and 3/4 the mark increases. -/
theorem toy_pos_mid (m : ℝ) (h1 : 1 / 4 < m) (h3 : m < 3 / 4) : 0 < f 16 3 m := by
  have h : f 16 3 m = m * ((4 * m - 1) * (3 - 4 * m)) := by unfold f; ring
  rw [h]
  exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- Above 3/4 the mark decreases. -/
theorem toy_neg_high (m : ℝ) (h3 : 3 / 4 < m) : f 16 3 m < 0 := by
  have h : f 16 3 m = -(m * ((4 * m - 1) * (4 * m - 3))) := by unfold f; ring
  rw [h]
  have : 0 < m * ((4 * m - 1) * (4 * m - 3)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  linarith

/-- If the writer is too weak (a < 4b), no positive steady state: no memory. -/
theorem no_memory_below (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < 4 * b)
    (hm : 0 < m) : f a b m < 0 := by
  have h : f a b m = m * (a * (m * (1 - m)) - b) := by unfold f; ring
  rw [h]
  have hq : m * (1 - m) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * m - 1)]
  have h2 : a * (m * (1 - m)) ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left hq ha
  have h3 : a * (m * (1 - m)) - b < 0 := by linarith
  exact mul_neg_of_pos_of_neg hm h3

/-- If the writer is strong enough (a > 4b), two positive steady states exist. -/
theorem memory_above (a b : ℝ) (hb : 0 < b) (hab : 4 * b < a) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < 1 ∧ f a b m₁ = 0 ∧ f a b m₂ = 0 := by
  have ha : 0 < a := by linarith
  set d : ℝ := 1 - 4 * b / a with hd
  have hd_pos : 0 < d := by
    rw [hd]
    have : 4 * b / a < 1 := by rw [div_lt_one ha]; exact hab
    linarith
  have hd_lt : d < 1 := by
    rw [hd]
    have : 0 < 4 * b / a := by positivity
    linarith
  set s : ℝ := Real.sqrt d with hs
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hs_lt : s < 1 := by nlinarith
  have key : a * (1 - s ^ 2) = 4 * b := by
    rw [hs_sq, hd]; field_simp; ring
  refine ⟨(1 - s) / 2, (1 + s) / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have h : f a b ((1 - s) / 2) = (1 - s) / 8 * (a * (1 - s ^ 2) - 4 * b) := by
      unfold f; ring
    rw [h, key]; ring
  · have h : f a b ((1 + s) / 2) = (1 + s) / 8 * (a * (1 - s ^ 2) - 4 * b) := by
      unfold f; ring
    rw [h, key]; ring

end ElenchusEpi.Toy

#print axioms ElenchusEpi.Toy.toy_zeros
#print axioms ElenchusEpi.Toy.toy_neg_low
#print axioms ElenchusEpi.Toy.toy_pos_mid
#print axioms ElenchusEpi.Toy.toy_neg_high
#print axioms ElenchusEpi.Toy.no_memory_below
#print axioms ElenchusEpi.Toy.memory_above
