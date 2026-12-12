/-
  MethylationNecessity.lean — G3.3, a necessary condition for bistability in
  the full eight-constant model, 2026-11-17 (protocol/PREREG-G3.3-necessity.md).
  Produced by a language model; no human has read these proofs.

  Model: program/MODEL.md (our mean-field reduction of a published model;
  transcription unchecked). a, b: the two steps by which methylated sites
  recruit methylation; c, d: the two steps by which unmethylated sites
  recruit demethylation.

  Result: with a = d = 0, b = c = 0, a = c = 0 or b = d = 0, there is at most
  one steady state in the open simplex. So more than one requires a*b > 0 or
  c*d > 0. Two exact witnesses show that each pair alone can suffice.

  NOT PROVED HERE: that negative trace and positive determinant imply
  asymptotic stability (imported); steady states on the boundary; anything
  about a cell. F1, F2, J11, J12, J21, J22 repeated verbatim from
  MethylationSwitch.lean.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt

namespace ElenchusEpi.Methylation

/-- du/dt. Standard rates k1 (u→h), k3 (h→u); collaborative a (u→h helped by m), c (h→u helped by u). -/
def F1 (k1 k3 a c u m : ℝ) : ℝ := (k3 + c * u) * (1 - u - m) - (k1 + a * m) * u

/-- dm/dt. Standard rates k2 (h→m), k4 (m→h); collaborative b (h→m helped by m), d (m→h helped by u). -/
def F2 (k2 k4 b d u m : ℝ) : ℝ := (k2 + b * m) * (1 - u - m) - (k4 + d * u) * m

/-- Jacobian entries, as polynomials. `jacobian_is_derivative` shows they are the partial derivatives. -/
def J11 (k1 k3 a c u m : ℝ) : ℝ := c * (1 - u - m) - (k3 + c * u) - (k1 + a * m)
def J12 (k3 a c u : ℝ) : ℝ := -(k3 + c * u) - a * u
def J21 (k2 b d m : ℝ) : ℝ := -(k2 + b * m) - d * m
def J22 (k2 k4 b d u m : ℝ) : ℝ := b * (1 - u - m) - (k2 + b * m) - (k4 + d * u)

/-- If P > 0 and P * x > 0 then x > 0. -/
theorem pos_of_pos_mul {P x : ℝ} (hP : 0 < P) (h : 0 < P * x) : 0 < x := by
  by_contra hx
  have hx' : x ≤ 0 := not_lt.mp hx
  nlinarith [mul_nonneg hP.le (neg_nonneg.mpr hx')]

/-- a = d = 0: at most one steady state in the open simplex. -/
theorem unique_of_a_d_zero (k1 k2 k3 k4 b c u m u' m' : ℝ)
    (h2 : 0 < k2) (h3 : 0 < k3) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 < u) (hm : 0 < m) (hs : u + m < 1) (hu' : 0 < u') (hm' : 0 < m') (hs' : u' + m' < 1)
    (e1 : F1 k1 k3 0 c u m = 0) (e2 : F2 k2 k4 b 0 u m = 0)
    (e1' : F1 k1 k3 0 c u' m' = 0) (e2' : F2 k2 k4 b 0 u' m' = 0) : u = u' ∧ m = m' := by
  unfold F1 at e1 e1'
  unfold F2 at e2 e2'
  have P1 : 0 < k1 - c * (1 - u - m) := by
    have e : u * (k1 - c * (1 - u - m)) = k3 * (1 - u - m) := by linear_combination -e1
    exact pos_of_pos_mul hu (by rw [e]; exact mul_pos h3 (by linarith))
  have P1' : 0 < k1 - c * (1 - u' - m') := by
    have e : u' * (k1 - c * (1 - u' - m')) = k3 * (1 - u' - m') := by linear_combination -e1'
    exact pos_of_pos_mul hu' (by rw [e]; exact mul_pos h3 (by linarith))
  have P2 : 0 < k4 - b * (1 - u - m) := by
    have e : m * (k4 - b * (1 - u - m)) = k2 * (1 - u - m) := by linear_combination -e2
    exact pos_of_pos_mul hm (by rw [e]; exact mul_pos h2 (by linarith))
  have P2' : 0 < k4 - b * (1 - u' - m') := by
    have e : m' * (k4 - b * (1 - u' - m')) = k2 * (1 - u' - m') := by linear_combination -e2'
    exact pos_of_pos_mul hm' (by rw [e]; exact mul_pos h2 (by linarith))
  have A : (k1 - c * (1 - u' - m')) * (u - u') = ((1 - u - m) - (1 - u' - m')) * (k3 + c * u) := by
    linear_combination e1' - e1
  have B : (k4 - b * (1 - u' - m')) * (m - m') = ((1 - u - m) - (1 - u' - m')) * (k2 + b * m) := by
    linear_combination e2' - e2
  have A' : (k1 - c * (1 - u - m)) * (u' - u) = ((1 - u' - m') - (1 - u - m)) * (k3 + c * u') := by
    linear_combination e1 - e1'
  have B' : (k4 - b * (1 - u - m)) * (m' - m) = ((1 - u' - m') - (1 - u - m)) * (k2 + b * m') := by
    linear_combination e2 - e2'
  have q1 : 0 < k3 + c * u := add_pos_of_pos_of_nonneg h3 (mul_nonneg hc hu.le)
  have q2 : 0 < k2 + b * m := add_pos_of_pos_of_nonneg h2 (mul_nonneg hb hm.le)
  have q1' : 0 < k3 + c * u' := add_pos_of_pos_of_nonneg h3 (mul_nonneg hc hu'.le)
  have q2' : 0 < k2 + b * m' := add_pos_of_pos_of_nonneg h2 (mul_nonneg hb hm'.le)
  rcases lt_trichotomy (u + m) (u' + m') with hlt | heq | hgt
  · exfalso
    have a1 : 0 < u - u' := pos_of_pos_mul P1' (by rw [A]; exact mul_pos (by linarith) q1)
    have a2 : 0 < m - m' := pos_of_pos_mul P2' (by rw [B]; exact mul_pos (by linarith) q2)
    linarith
  · have z : (1 - u - m) - (1 - u' - m') = 0 := by linarith
    have a1 : (k1 - c * (1 - u' - m')) * (u - u') = 0 := by rw [A, z]; ring
    have a2 : (k4 - b * (1 - u' - m')) * (m - m') = 0 := by rw [B, z]; ring
    constructor
    · rcases mul_eq_zero.mp a1 with h | h
      · linarith
      · linarith
    · rcases mul_eq_zero.mp a2 with h | h
      · linarith
      · linarith
  · exfalso
    have a1 : 0 < u' - u := pos_of_pos_mul P1 (by rw [A']; exact mul_pos (by linarith) q1')
    have a2 : 0 < m' - m := pos_of_pos_mul P2 (by rw [B']; exact mul_pos (by linarith) q2')
    linarith

/-- b = c = 0: at most one steady state in the open simplex. -/
theorem unique_of_b_c_zero (k1 k2 k3 k4 a d u m u' m' : ℝ)
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4) (ha : 0 ≤ a)
    (hu : 0 < u) (hm : 0 < m) (hu' : 0 < u') (hm' : 0 < m')
    (e1 : F1 k1 k3 a 0 u m = 0) (e2 : F2 k2 k4 0 d u m = 0)
    (e1' : F1 k1 k3 a 0 u' m' = 0) (e2' : F2 k2 k4 0 d u' m' = 0) : u = u' ∧ m = m' := by
  unfold F1 at e1 e1'
  unfold F2 at e2 e2'
  have R : m * (k3 * k4 + (k3 * d - k2 * a) * u) = k1 * k2 * u := by
    linear_combination k2 * e1 - k3 * e2
  have R' : m' * (k3 * k4 + (k3 * d - k2 * a) * u') = k1 * k2 * u' := by
    linear_combination k2 * e1' - k3 * e2'
  have D : 0 < k3 * k4 + (k3 * d - k2 * a) * u :=
    pos_of_pos_mul hm (by rw [R]; positivity)
  have D' : 0 < k3 * k4 + (k3 * d - k2 * a) * u' :=
    pos_of_pos_mul hm' (by rw [R']; positivity)
  have key : (m' - m) * ((k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u'))
      = k1 * k2 * k3 * k4 * (u' - u) := by
    linear_combination (k3 * k4 + (k3 * d - k2 * a) * u) * R' - (k3 * k4 + (k3 * d - k2 * a) * u') * R
  have DD : 0 < (k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u') := mul_pos D D'
  have K : 0 < k1 * k2 * k3 * k4 := by positivity
  have H : k3 * (1 - u - m) = (k1 + a * m) * u := by linear_combination e1
  have H' : k3 * (1 - u' - m') = (k1 + a * m') * u' := by linear_combination e1'
  rcases lt_trichotomy u u' with hlt | heq | hgt
  · exfalso
    have p : 0 < (m' - m) * ((k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u')) := by
      rw [key]; exact mul_pos K (by linarith)
    have mm : 0 < m' - m := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have mu : m * u ≤ m' * u' := by nlinarith
    have lt3 : k3 * (1 - u - m) < k3 * (1 - u' - m') := by
      rw [H, H']; nlinarith [mul_nonneg ha (sub_nonneg.mpr mu)]
    have := lt_of_mul_lt_mul_left lt3 h3.le
    linarith
  · subst heq
    have p : (m' - m) * ((k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u)) = 0 := by
      rw [key]; ring
    refine ⟨rfl, ?_⟩
    rcases mul_eq_zero.mp p with h | h
    · linarith
    · exact absurd h (ne_of_gt DD)
  · exfalso
    have p : 0 < (m - m') * ((k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u')) := by
      have : (m - m') * ((k3 * k4 + (k3 * d - k2 * a) * u) * (k3 * k4 + (k3 * d - k2 * a) * u'))
          = k1 * k2 * k3 * k4 * (u - u') := by linear_combination -key
      rw [this]; exact mul_pos K (by linarith)
    have mm : 0 < m - m' := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have mu : m' * u' ≤ m * u := by nlinarith
    have lt3 : k3 * (1 - u' - m') < k3 * (1 - u - m) := by
      rw [H, H']; nlinarith [mul_nonneg ha (sub_nonneg.mpr mu)]
    have := lt_of_mul_lt_mul_left lt3 h3.le
    linarith

/-- a = c = 0: at most one steady state in the open simplex. -/
theorem unique_of_a_c_zero (k1 k2 k3 k4 b d u m u' m' : ℝ)
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4)
    (hm : 0 < m) (hs : u + m < 1) (hm' : 0 < m') (hs' : u' + m' < 1)
    (e1 : F1 k1 k3 0 0 u m = 0) (e2 : F2 k2 k4 b d u m = 0)
    (e1' : F1 k1 k3 0 0 u' m' = 0) (e2' : F2 k2 k4 b d u' m' = 0) : u = u' ∧ m = m' := by
  unfold F1 at e1 e1'
  unfold F2 at e2 e2'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 - u - m := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = 1 - u' - m' := ⟨_, rfl⟩
  rw [← hh] at e1 e2
  rw [← hh'] at e1' e2'
  have hpos : 0 < h := by rw [hh]; linarith
  have hpos' : 0 < h' := by rw [hh']; linarith
  have R : m * (k1 * k4 + (d * k3 - b * k1) * h) = k1 * k2 * h := by
    linear_combination d * m * e1 - k1 * e2
  have R' : m' * (k1 * k4 + (d * k3 - b * k1) * h') = k1 * k2 * h' := by
    linear_combination d * m' * e1' - k1 * e2'
  have D : 0 < k1 * k4 + (d * k3 - b * k1) * h := pos_of_pos_mul hm (by rw [R]; positivity)
  have D' : 0 < k1 * k4 + (d * k3 - b * k1) * h' := pos_of_pos_mul hm' (by rw [R']; positivity)
  have key : (m' - m) * ((k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h'))
      = k1 * k2 * (k1 * k4) * (h' - h) := by
    linear_combination (k1 * k4 + (d * k3 - b * k1) * h) * R' - (k1 * k4 + (d * k3 - b * k1) * h') * R
  have DD : 0 < (k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h') := mul_pos D D'
  have K : 0 < k1 * k2 * (k1 * k4) := by positivity
  have U : k1 * (u' - u) = k3 * (h' - h) := by linear_combination e1 - e1'
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · exfalso
    have p : 0 < (m' - m) * ((k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h')) := by
      rw [key]; exact mul_pos K (by linarith)
    have mm : 0 < m' - m := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have uu : 0 < u' - u := pos_of_pos_mul h1 (by rw [U]; exact mul_pos h3 (by linarith))
    linarith
  · have p : (m' - m) * ((k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h')) = 0 := by
      rw [key, heq]; ring
    have q : k1 * (u' - u) = 0 := by rw [U, heq]; ring
    constructor
    · rcases mul_eq_zero.mp q with z | z
      · exact absurd z (ne_of_gt h1)
      · linarith
    · rcases mul_eq_zero.mp p with z | z
      · linarith
      · exact absurd z (ne_of_gt DD)
  · exfalso
    have p : 0 < (m - m') * ((k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h')) := by
      have : (m - m') * ((k1 * k4 + (d * k3 - b * k1) * h) * (k1 * k4 + (d * k3 - b * k1) * h'))
          = k1 * k2 * (k1 * k4) * (h - h') := by linear_combination -key
      rw [this]; exact mul_pos K (by linarith)
    have mm : 0 < m - m' := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have uu : 0 < u - u' := by
      have : k1 * (u - u') = k3 * (h - h') := by linear_combination -U
      exact pos_of_pos_mul h1 (by rw [this]; exact mul_pos h3 (by linarith))
    linarith

/-- b = d = 0: at most one steady state in the open simplex (mirror image of a = c = 0). -/
theorem unique_of_b_d_zero (k1 k2 k3 k4 a c u m u' m' : ℝ)
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4)
    (hu : 0 < u) (hs : u + m < 1) (hu' : 0 < u') (hs' : u' + m' < 1)
    (e1 : F1 k1 k3 a c u m = 0) (e2 : F2 k2 k4 0 0 u m = 0)
    (e1' : F1 k1 k3 a c u' m' = 0) (e2' : F2 k2 k4 0 0 u' m' = 0) : u = u' ∧ m = m' := by
  unfold F1 at e1 e1'
  unfold F2 at e2 e2'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 - u - m := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = 1 - u' - m' := ⟨_, rfl⟩
  rw [← hh] at e1 e2
  rw [← hh'] at e1' e2'
  have hpos : 0 < h := by rw [hh]; linarith
  have hpos' : 0 < h' := by rw [hh']; linarith
  have R : u * (k4 * k1 + (a * k2 - c * k4) * h) = k4 * k3 * h := by
    linear_combination a * u * e2 - k4 * e1
  have R' : u' * (k4 * k1 + (a * k2 - c * k4) * h') = k4 * k3 * h' := by
    linear_combination a * u' * e2' - k4 * e1'
  have D : 0 < k4 * k1 + (a * k2 - c * k4) * h := pos_of_pos_mul hu (by rw [R]; positivity)
  have D' : 0 < k4 * k1 + (a * k2 - c * k4) * h' := pos_of_pos_mul hu' (by rw [R']; positivity)
  have key : (u' - u) * ((k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h'))
      = k4 * k3 * (k4 * k1) * (h' - h) := by
    linear_combination (k4 * k1 + (a * k2 - c * k4) * h) * R' - (k4 * k1 + (a * k2 - c * k4) * h') * R
  have DD : 0 < (k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h') := mul_pos D D'
  have K : 0 < k4 * k3 * (k4 * k1) := by positivity
  have M : k4 * (m' - m) = k2 * (h' - h) := by linear_combination e2 - e2'
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · exfalso
    have p : 0 < (u' - u) * ((k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h')) := by
      rw [key]; exact mul_pos K (by linarith)
    have uu : 0 < u' - u := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have mm : 0 < m' - m := pos_of_pos_mul h4 (by rw [M]; exact mul_pos h2 (by linarith))
    linarith
  · have p : (u' - u) * ((k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h')) = 0 := by
      rw [key, heq]; ring
    have q : k4 * (m' - m) = 0 := by rw [M, heq]; ring
    constructor
    · rcases mul_eq_zero.mp p with z | z
      · linarith
      · exact absurd z (ne_of_gt DD)
    · rcases mul_eq_zero.mp q with z | z
      · exact absurd z (ne_of_gt h4)
      · linarith
  · exfalso
    have p : 0 < (u - u') * ((k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h')) := by
      have : (u - u') * ((k4 * k1 + (a * k2 - c * k4) * h) * (k4 * k1 + (a * k2 - c * k4) * h'))
          = k4 * k3 * (k4 * k1) * (h - h') := by linear_combination -key
      rw [this]; exact mul_pos K (by linarith)
    have uu : 0 < u - u' := by
      rw [mul_comm] at p
      exact pos_of_pos_mul DD p
    have mm : 0 < m - m' := by
      have : k4 * (m - m') = k2 * (h - h') := by linear_combination -M
      exact pos_of_pos_mul h4 (by rw [this]; exact mul_pos h2 (by linarith))
    linarith

/-- Sharpness: with c = d = 0 and a, b > 0, two distinct steady states with stable Jacobian signs. -/
theorem witness_cd_zero :
    ((0:ℝ) < 17/20 ∧ (0:ℝ) < 1/20 ∧ (17/20:ℝ) + 1/20 < 1 ∧ (0:ℝ) < 1/4 ∧ (0:ℝ) < 3/5 ∧ (1/4:ℝ) + 3/5 < 1
      ∧ (17/20:ℝ) ≠ 1/4) ∧
    F1 483 6545 5740 0 (17/20) (1/20) = 0 ∧ F2 164 902 5740 0 (17/20) (1/20) = 0 ∧
    F1 483 6545 5740 0 (1/4) (3/5) = 0 ∧ F2 164 902 5740 0 (1/4) (3/5) = 0 ∧
    J11 483 6545 5740 0 (17/20) (1/20) + J22 164 902 5740 0 (17/20) (1/20) < 0 ∧
    0 < J11 483 6545 5740 0 (17/20) (1/20) * J22 164 902 5740 0 (17/20) (1/20)
        - J12 6545 5740 0 (17/20) * J21 164 5740 0 (1/20) ∧
    J11 483 6545 5740 0 (1/4) (3/5) + J22 164 902 5740 0 (1/4) (3/5) < 0 ∧
    0 < J11 483 6545 5740 0 (1/4) (3/5) * J22 164 902 5740 0 (1/4) (3/5)
        - J12 6545 5740 0 (1/4) * J21 164 5740 0 (3/5) := by
  unfold F1 F2 J11 J12 J21 J22
  norm_num

/-- Sharpness: with a = b = 0 and c, d > 0, two distinct steady states with stable Jacobian signs. -/
theorem witness_ab_zero :
    ((0:ℝ) < 1/2 ∧ (0:ℝ) < 1/4 ∧ (1/2:ℝ) + 1/4 < 1 ∧ (0:ℝ) < 1/20 ∧ (0:ℝ) < 4/5 ∧ (1/20:ℝ) + 4/5 < 1
      ∧ (1/2:ℝ) ≠ 1/20) ∧
    F1 351 52 0 1300 (1/2) (1/4) = 0 ∧ F2 720 70 0 1300 (1/2) (1/4) = 0 ∧
    F1 351 52 0 1300 (1/20) (4/5) = 0 ∧ F2 720 70 0 1300 (1/20) (4/5) = 0 ∧
    J11 351 52 0 1300 (1/2) (1/4) + J22 720 70 0 1300 (1/2) (1/4) < 0 ∧
    0 < J11 351 52 0 1300 (1/2) (1/4) * J22 720 70 0 1300 (1/2) (1/4)
        - J12 52 0 1300 (1/2) * J21 720 0 1300 (1/4) ∧
    J11 351 52 0 1300 (1/20) (4/5) + J22 720 70 0 1300 (1/20) (4/5) < 0 ∧
    0 < J11 351 52 0 1300 (1/20) (4/5) * J22 720 70 0 1300 (1/20) (4/5)
        - J12 52 0 1300 (1/20) * J21 720 0 1300 (4/5) := by
  unfold F1 F2 J11 J12 J21 J22
  norm_num

end ElenchusEpi.Methylation

#print axioms ElenchusEpi.Methylation.pos_of_pos_mul
#print axioms ElenchusEpi.Methylation.unique_of_a_d_zero
#print axioms ElenchusEpi.Methylation.unique_of_b_c_zero
#print axioms ElenchusEpi.Methylation.unique_of_a_c_zero
#print axioms ElenchusEpi.Methylation.unique_of_b_d_zero
#print axioms ElenchusEpi.Methylation.witness_cd_zero
#print axioms ElenchusEpi.Methylation.witness_ab_zero
