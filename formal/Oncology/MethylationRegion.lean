/-
  MethylationRegion.lean — G3.2, exact bistability region of the symmetric
  sub-family, 2026-11-17 (protocol/PREREG-G3.2-region.md). Produced by a
  language model; no human has read these proofs.

  Model: program/MODEL.md (our mean-field reduction of a published model;
  transcription unchecked). Symmetric sub-family: k3 = k2, k4 = k1, c = b,
  d = a. Region R: k1 < b and 4*k1*k2*b < a*(b - k1)^2.

  NOT PROVED HERE: that negative trace and positive determinant imply
  asymptotic stability (imported). The symmetric sub-family is a slice of
  measure zero of the full parameter space. Nothing about a cell.

  F1, F2, J11, J12, J21, J22 are repeated verbatim from MethylationSwitch.lean,
  where the J's are proved to be the partial derivatives.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

/-- Symmetric sub-family: k3 = k2, k4 = k1, c = b, d = a. -/
def S1 (k1 k2 a b u m : ℝ) : ℝ := F1 k1 k2 a b u m
def S2 (k1 k2 a b u m : ℝ) : ℝ := F2 k2 k1 b a u m

/-- Trace and determinant of the Jacobian in the symmetric sub-family. -/
def trS (k1 k2 a b u m : ℝ) : ℝ := J11 k1 k2 a b u m + J22 k2 k1 b a u m
def detS (k1 k2 a b u m : ℝ) : ℝ :=
  J11 k1 k2 a b u m * J22 k2 k1 b a u m - J12 k2 a b u * J21 k2 b a m

/-- The region R. -/
def InR (k1 k2 a b : ℝ) : Prop := k1 < b ∧ 4 * k1 * k2 * b < a * (b - k1) ^ 2

/-- Off the diagonal, a steady state has b·h = k1. -/
theorem offdiag_h (k1 k2 a b u m : ℝ) (hne : u ≠ m)
    (e1 : S1 k1 k2 a b u m = 0) (e2 : S2 k1 k2 a b u m = 0) : b * (1 - u - m) = k1 := by
  have key : S1 k1 k2 a b u m - S2 k1 k2 a b u m = (b * (1 - u - m) - k1) * (u - m) := by
    unfold S1 S2 F1 F2; ring
  have h : (b * (1 - u - m) - k1) * (u - m) = 0 := by rw [← key, e1, e2]; ring
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact absurd (sub_eq_zero.mp h) hne

/-- 1. In R there are two mirror-image off-diagonal steady states in the open simplex. -/
theorem region_asym_exists (k1 k2 a b : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) (ha : 0 < a) (hb : 0 < b)
    (hR : InR k1 k2 a b) :
    ∃ u m : ℝ, 0 < m ∧ m < u ∧ u + m < 1 ∧
      S1 k1 k2 a b u m = 0 ∧ S2 k1 k2 a b u m = 0 ∧
      S1 k1 k2 a b m u = 0 ∧ S2 k1 k2 a b m u = 0 := by
  obtain ⟨hk, hd⟩ := hR
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (b - k1) / b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = k1 * k2 / (a * b) := ⟨_, rfl⟩
  have hbne : b ≠ 0 := hb.ne'
  have hane : a ≠ 0 := ha.ne'
  have hs_pos : 0 < s := by rw [hs]; exact div_pos (by linarith) hb
  have hsb : s * b = b - k1 := by rw [hs]; field_simp
  have hs_lt : s < 1 := by nlinarith
  have hPab : P * (a * b) = k1 * k2 := by rw [hP]; field_simp
  have hD : 0 < s ^ 2 - 4 * P := by
    have e : (s ^ 2 - 4 * P) * (a * b ^ 2) = a * (b - k1) ^ 2 - 4 * k1 * k2 * b := by
      have e1 : (s ^ 2 - 4 * P) * (a * b ^ 2) = a * (s * b) ^ 2 - 4 * b * (P * (a * b)) := by ring
      rw [e1, hsb, hPab]; ring
    have hpos : 0 < a * b ^ 2 := by positivity
    by_contra hneg
    push_neg at hneg
    have : (s ^ 2 - 4 * P) * (a * b ^ 2) ≤ 0 := by nlinarith
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (s ^ 2 - 4 * P) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hD
  have hr_sq : r ^ 2 = s ^ 2 - 4 * P := by rw [hr]; exact Real.sq_sqrt hD.le
  have hP_pos : 0 < P := by rw [hP]; positivity
  have hr_lt : r < s := by nlinarith
  have E1 : b * (1 - (s + r) / 2 - (s - r) / 2) = k1 := by
    have : b * (1 - (s + r) / 2 - (s - r) / 2) = b - s * b := by ring
    rw [this, hsb]; ring
  have E1' : b * (1 - (s - r) / 2 - (s + r) / 2) = k1 := by
    have : b * (1 - (s - r) / 2 - (s + r) / 2) = b - s * b := by ring
    rw [this, hsb]; ring
  have E2 : a * b * ((s + r) / 2 * ((s - r) / 2)) = k1 * k2 := by
    have : a * b * ((s + r) / 2 * ((s - r) / 2)) = (s ^ 2 - r ^ 2) / 4 * (a * b) := by ring
    rw [this, hr_sq]
    have : (s ^ 2 - (s ^ 2 - 4 * P)) / 4 * (a * b) = P * (a * b) := by ring
    rw [this, hPab]
  refine ⟨(s + r) / 2, (s - r) / 2, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have : b * S1 k1 k2 a b ((s + r) / 2) ((s - r) / 2) = 0 := by
      unfold S1 F1; linear_combination (k2 + b * ((s + r) / 2)) * E1 - E2
    exact (mul_eq_zero.mp this).resolve_left hbne
  · have : b * S2 k1 k2 a b ((s + r) / 2) ((s - r) / 2) = 0 := by
      unfold S2 F2; linear_combination (k2 + b * ((s - r) / 2)) * E1 - E2
    exact (mul_eq_zero.mp this).resolve_left hbne
  · have : b * S1 k1 k2 a b ((s - r) / 2) ((s + r) / 2) = 0 := by
      unfold S1 F1; linear_combination (k2 + b * ((s - r) / 2)) * E1' - E2
    exact (mul_eq_zero.mp this).resolve_left hbne
  · have : b * S2 k1 k2 a b ((s - r) / 2) ((s + r) / 2) = 0 := by
      unfold S2 F2; linear_combination (k2 + b * ((s + r) / 2)) * E1' - E2
    exact (mul_eq_zero.mp this).resolve_left hbne

/-- 2. Any off-diagonal steady state with positive coordinates has negative trace and positive determinant. -/
theorem asym_stable (k1 k2 a b u m : ℝ) (h2 : 0 < k2) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hm : 0 < m) (hne : u ≠ m)
    (e1 : S1 k1 k2 a b u m = 0) (e2 : S2 k1 k2 a b u m = 0) :
    trS k1 k2 a b u m < 0 ∧ 0 < detS k1 k2 a b u m := by
  have hh := offdiag_h k1 k2 a b u m hne e1 e2
  constructor
  · have e : trS k1 k2 a b u m = -2 * k2 - (a + b) * (u + m) := by
      unfold trS J11 J22; linear_combination 2 * hh
    rw [e]
    have : 0 < (a + b) * (u + m) := by positivity
    linarith
  · have e : detS k1 k2 a b u m = a * b * (u - m) ^ 2 := by
      unfold detS J11 J12 J21 J22
      linear_combination (-a * m - a * u - 2 * b * m - 2 * b * u + b - k1 - 2 * k2) * hh
    rw [e]
    have hsq : 0 < (u - m) ^ 2 := by
      have := sub_ne_zero.mpr hne
      positivity
    positivity

/-- 3. There is always a diagonal steady state (x, x) with 0 < x < 1/2. -/
theorem diag_exists (k1 k2 a b : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) (ha : 0 < a) (hb : 0 < b) :
    ∃ x : ℝ, 0 < x ∧ x < 1 / 2 ∧ S1 k1 k2 a b x x = 0 ∧ S2 k1 k2 a b x x = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * b + a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = b - 2 * k2 - k1 := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  have hrad : 0 < B ^ 2 + 4 * A * k2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (B ^ 2 + 4 * A * k2) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hrad
  have hr_sq : r ^ 2 = B ^ 2 + 4 * A * k2 := by rw [hr]; exact Real.sq_sqrt hrad.le
  have hAk : 0 < 4 * A * k2 := by positivity
  have hBr : 0 < B + r := by
    by_contra hc
    push_neg at hc
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (B + r) / (2 * A) := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hx]; exact div_pos hBr (by positivity)
  have h2A : 2 * A * x = B + r := by rw [hx]; field_simp
  have hg : A * x ^ 2 - B * x - k2 = 0 := by
    have e : 4 * A * (A * x ^ 2 - B * x - k2) = (2 * A * x - B) ^ 2 - (B ^ 2 + 4 * A * k2) := by ring
    have e0 : 4 * A * (A * x ^ 2 - B * x - k2) = 0 := by
      rw [e, h2A, ← hr_sq]; ring
    have h4A : (4 * A) ≠ 0 := by positivity
    exact (mul_eq_zero.mp e0).resolve_left h4A
  have hS : S1 k1 k2 a b x x = -(A * x ^ 2 - B * x - k2) := by
    unfold S1 F1; rw [hA, hB]; ring
  have hS' : S2 k1 k2 a b x x = -(A * x ^ 2 - B * x - k2) := by
    unfold S2 F2; rw [hA, hB]; ring
  refine ⟨x, hxpos, ?_, by rw [hS, hg]; ring, by rw [hS', hg]; ring⟩
  by_contra hc
  push_neg at hc
  have key : (x - 1 / 2) * (A * x / 2 + k2) = -x * (a / 4 + k1 / 2) := by
    rw [hA, hB] at hg
    rw [hA]
    linear_combination (1 / 2) * hg
  have l : 0 ≤ (x - 1 / 2) * (A * x / 2 + k2) := by
    apply mul_nonneg (by linarith)
    positivity
  have rgt : -x * (a / 4 + k1 / 2) < 0 := by
    have : 0 < x * (a / 4 + k1 / 2) := by positivity
    linarith
  linarith

/-- 4. In R, a diagonal steady state with x > 0 has a Jacobian of negative determinant: a saddle. -/
theorem diag_saddle (k1 k2 a b x : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) (ha : 0 < a) (hb : 0 < b)
    (hR : InR k1 k2 a b) (hx : 0 < x) (e : S1 k1 k2 a b x x = 0) :
    detS k1 k2 a b x x < 0 := by
  obtain ⟨hk, hd⟩ := hR
  have hg : (k2 + b * x) * (1 - 2 * x) - (k1 + a * x) * x = 0 := by
    have : S1 k1 k2 a b x x = (k2 + b * x) * (1 - 2 * x) - (k1 + a * x) * x := by
      unfold S1 F1; ring
    rw [← this]; exact e
  have hdet : detS k1 k2 a b x x
      = (b * (1 - 2 * x) - k1) * (b - k1 - 2 * k2 - (4 * b + 2 * a) * x) := by
    unfold detS J11 J12 J21 J22; ring
  have hneg : x * (b - k1 - 2 * k2 - (4 * b + 2 * a) * x) = -((2 * b + a) * x ^ 2 + k2) := by
    linear_combination hg
  have hsecond : b - k1 - 2 * k2 - (4 * b + 2 * a) * x < 0 := by
    by_contra hc
    push_neg at hc
    have p1 : 0 ≤ x * (b - k1 - 2 * k2 - (4 * b + 2 * a) * x) := mul_nonneg hx.le hc
    have p2 : 0 < (2 * b + a) * x ^ 2 + k2 := by positivity
    linarith
  have hfirst : 0 < b * (1 - 2 * x) - k1 := by
    by_contra hc
    push_neg at hc
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (b - k1) / (2 * b) := ⟨_, rfl⟩
    have hy2 : 2 * b * y = b - k1 := by rw [hy]; field_simp
    have hypos : 0 < y := by rw [hy]; exact div_pos (by linarith) (by positivity)
    have hyx : y ≤ x := by
      by_contra hlt
      push_neg at hlt
      nlinarith
    have id1 : x * ((k2 + b * y) * (1 - 2 * y) - (k1 + a * y) * y)
        = (x - y) * ((2 * b + a) * x * y + k2) := by
      linear_combination y * hg
    have id2 : 4 * b ^ 2 * ((k2 + b * y) * (1 - 2 * y) - (k1 + a * y) * y)
        = 4 * b * k1 * k2 - a * (b - k1) ^ 2 := by
      linear_combination (-2 * a * b * y - a * b + a * k1 - 4 * b ^ 2 * y - 4 * b * k2) * hy2
    have gneg : (k2 + b * y) * (1 - 2 * y) - (k1 + a * y) * y < 0 := by
      have hb2 : 0 < 4 * b ^ 2 := by positivity
      by_contra hge
      push_neg at hge
      have : 0 ≤ 4 * b ^ 2 * ((k2 + b * y) * (1 - 2 * y) - (k1 + a * y) * y) :=
        mul_nonneg hb2.le hge
      linarith
    have l : 0 ≤ (x - y) * ((2 * b + a) * x * y + k2) := by
      apply mul_nonneg (by linarith)
      positivity
    have rneg : x * ((k2 + b * y) * (1 - 2 * y) - (k1 + a * y) * y) < 0 :=
      mul_neg_of_pos_of_neg hx gneg
    linarith
  rw [hdet]
  exact mul_neg_of_pos_of_neg hfirst hsecond

/-- 5. Outside R (closure included), every steady state with positive coordinates is on the diagonal. -/
theorem no_asym_outside (k1 k2 a b u m : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hm : 0 < m)
    (e1 : S1 k1 k2 a b u m = 0) (e2 : S2 k1 k2 a b u m = 0)
    (hout : b ≤ k1 ∨ a * (b - k1) ^ 2 ≤ 4 * k1 * k2 * b) : u = m := by
  by_contra hne
  have hh := offdiag_h k1 k2 a b u m hne e1 e2
  have hsum : k2 * (1 - u - m) = a * u * m := by
    unfold S1 F1 at e1
    unfold S2 F2 at e2
    linear_combination (1 / 2) * e1 + (1 / 2) * e2 - ((u + m) / 2) * hh
  have hbum : b * (u + m) = b - k1 := by linarith
  have hk : k1 * k2 = a * b * (u * m) := by
    linear_combination b * hsum - k2 * hh
  rcases hout with hle | hle
  · have : 0 < b * (u + m) := by positivity
    linarith
  · have hsq : 0 < (u - m) ^ 2 := by
      have := sub_ne_zero.mpr hne
      positivity
    have e : a * b ^ 2 * (u - m) ^ 2 = a * (b - k1) ^ 2 - 4 * k1 * k2 * b := by
      have e' : a * b ^ 2 * (u - m) ^ 2 = a * (b * (u + m)) ^ 2 - 4 * b * (a * b * (u * m)) := by ring
      rw [e', hbum, ← hk]; ring
    have : 0 < a * b ^ 2 * (u - m) ^ 2 := by positivity
    linarith

/-- 6. The diagonal steady state with positive coordinate is unique. -/
theorem diag_unique (k1 k2 a b x y : ℝ) (h2 : 0 < k2) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y)
    (ex : S1 k1 k2 a b x x = 0) (ey : S1 k1 k2 a b y y = 0) : x = y := by
  unfold S1 F1 at ex ey
  have id : (x - y) * ((2 * b + a) * x * y + k2) = 0 := by
    linear_combination x * ey - y * ex
  have hpos : 0 < (2 * b + a) * x * y + k2 := by positivity
  rcases mul_eq_zero.mp id with h | h
  · linarith
  · linarith

end ElenchusEpi.Methylation

#print axioms ElenchusEpi.Methylation.offdiag_h
#print axioms ElenchusEpi.Methylation.region_asym_exists
#print axioms ElenchusEpi.Methylation.asym_stable
#print axioms ElenchusEpi.Methylation.diag_exists
#print axioms ElenchusEpi.Methylation.diag_saddle
#print axioms ElenchusEpi.Methylation.no_asym_outside
#print axioms ElenchusEpi.Methylation.diag_unique
