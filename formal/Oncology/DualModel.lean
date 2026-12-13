/-
  DualModel.lean — elementary properties of the formulas of the "dual"
  cancer-risk model, 2026-11-22.
  Produced by a language model; no human has read these proofs.

  These are properties of the formulas used in cellmodel/dual.py and of the
  simplified hazard of the student book. They are NOT statements about data,
  patients or the exact two-stage hazard with clone extinction.

  PROVED HERE (real numbers, elementary):
    1. growth exp(g·t): doubling time log 2 / g, doubling at regular intervals;
    2. risk 1 − exp(−H): in [0, 1), at most H, monotone in H;
    3. simplified hazard r·ρ·(exp(g·t) − 1)/g: depends on r and ρ only through
       their product (non-identifiability), positive, strictly increasing in
       age, linear in initiation; effect of doubling g (see NOTE below);
    4. dual layer M·exp(γ·x): neutral at γ = 0, positive, above M exactly when
       γ > 0 (for M, x > 0), two layers compose by adding exponents;
    5. shrunk recalibration (O/E)^(O/(O+k)): weight in (0, 1), factor 1 when
       O = E, between 1 and O/E otherwise (right direction, no overshoot),
       weight increasing in O, full recalibration O/E when k = 0;
    6. observed over expected: O/E = 1 iff O = E; scaling of the ratio.
  NOT PROVED HERE: anything about the fit of these formulas to any data, the
  exact two-stage (clonal expansion) hazard, calibration, or any biological
  or clinical claim.

  NOTE on item 3(e). The bracket exp(g·t) − 1 is multiplied by exp(g·t) + 1
  (> 2) when g is doubled (`bracket_ratio_double_growth`,
  `bracket_factor_gt_two`). The hazard itself also divides by g, so the hazard
  is multiplied by (exp(g·t) + 1)/2 (> 1) (`hazard_double_growth`,
  `hazard_double_growth_gt`), whereas doubling r multiplies it by exactly 2
  (`hazard_linear_initiation`). No general "growth matters more" theorem is
  claimed beyond these identities.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace DualModel

/-! ### 1. Growth and doubling -/

/-- Relative size of a clone growing at net rate g, after time t. -/
noncomputable def size (g t : ℝ) : ℝ := Real.exp (g * t)

/-- 1(a). The doubling time is log 2 / g. -/
theorem size_doubling_time (g : ℝ) (hg : g ≠ 0) : size g (Real.log 2 / g) = 2 := by
  unfold size
  have h : g * (Real.log 2 / g) = Real.log 2 := by field_simp
  rw [h]
  exact Real.exp_log (by norm_num)

/-- 1(b). The size doubles at regular intervals of log 2 / g. -/
theorem size_doubles (g t : ℝ) (hg : 0 < g) :
    size g (t + Real.log 2 / g) = 2 * size g t := by
  unfold size
  have h : g * (t + Real.log 2 / g) = g * t + Real.log 2 := by field_simp
  rw [h, Real.exp_add, Real.exp_log (by norm_num)]
  ring

/-! ### 2. Rate and risk -/

/-- Risk from a cumulative hazard H. -/
noncomputable def risk (H : ℝ) : ℝ := 1 - Real.exp (-H)

theorem risk_nonneg (H : ℝ) (hH : 0 ≤ H) : 0 ≤ risk H := by
  unfold risk
  have h : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem risk_lt_one (H : ℝ) (hH : 0 ≤ H) : risk H < 1 := by
  unfold risk
  have h : 0 < Real.exp (-H) := Real.exp_pos _
  linarith

theorem risk_le_hazard (H : ℝ) (hH : 0 ≤ H) : risk H ≤ H := by
  unfold risk
  have h : -H + 1 ≤ Real.exp (-H) := Real.add_one_le_exp (-H)
  linarith

theorem risk_mono (H₁ H₂ : ℝ) (h : H₁ ≤ H₂) : risk H₁ ≤ risk H₂ := by
  unfold risk
  have h' : Real.exp (-H₂) ≤ Real.exp (-H₁) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### 3. Simplified two-stage hazard -/

/-- Simplified hazard: initiation r, promotion/conversion ρ, net growth g, age t. -/
noncomputable def hazard (r ρ g t : ℝ) : ℝ := r * ρ * (Real.exp (g * t) - 1) / g

/-- 3(a). Non-identifiability: ages see only the product r·ρ. -/
theorem hazard_nonidentifiable (r ρ r' ρ' g t : ℝ) (h : r * ρ = r' * ρ') :
    hazard r ρ g t = hazard r' ρ' g t := by
  unfold hazard
  rw [h]

/-- 3(b). Positivity. -/
theorem hazard_pos (r ρ g t : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hg : 0 < g) (ht : 0 < t) :
    0 < hazard r ρ g t := by
  unfold hazard
  have h : 0 < Real.exp (g * t) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hg ht)
    linarith
  positivity

/-- 3(c). Strictly increasing in age. -/
theorem hazard_strictMono_age (r ρ g t₁ t₂ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hg : 0 < g)
    (ht : t₁ < t₂) : hazard r ρ g t₁ < hazard r ρ g t₂ := by
  unfold hazard
  have he : Real.exp (g * t₁) < Real.exp (g * t₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht hg)
  have hc : 0 < r * ρ / g := by positivity
  have e₁ : r * ρ * (Real.exp (g * t₁) - 1) / g = r * ρ / g * (Real.exp (g * t₁) - 1) := by ring
  have e₂ : r * ρ * (Real.exp (g * t₂) - 1) / g = r * ρ / g * (Real.exp (g * t₂) - 1) := by ring
  rw [e₁, e₂]
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- 3(d). Linear in initiation. -/
theorem hazard_linear_initiation (c r ρ g t : ℝ) :
    hazard (c * r) ρ g t = c * hazard r ρ g t := by
  unfold hazard
  ring

/-- 3(e). Doubling g multiplies the bracket exp(g·t) − 1 by exp(g·t) + 1. -/
theorem bracket_ratio_double_growth (g t : ℝ) (hg : 0 < g) (ht : 0 < t) :
    (Real.exp (2 * g * t) - 1) / (Real.exp (g * t) - 1) = Real.exp (g * t) + 1 := by
  have h1 : 1 < Real.exp (g * t) := Real.one_lt_exp_iff.mpr (mul_pos hg ht)
  have hne : Real.exp (g * t) - 1 ≠ 0 := by linarith
  have h2 : Real.exp (2 * g * t) = Real.exp (g * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, div_eq_iff hne]
  ring

/-- 3(e). That factor exceeds 2. -/
theorem bracket_factor_gt_two (g t : ℝ) (hg : 0 < g) (ht : 0 < t) :
    2 < Real.exp (g * t) + 1 := by
  have h1 : 1 < Real.exp (g * t) := Real.one_lt_exp_iff.mpr (mul_pos hg ht)
  linarith

/-- 3(e). On the hazard itself (which also divides by g), doubling g multiplies by (exp(g·t)+1)/2. -/
theorem hazard_double_growth (r ρ g t : ℝ) (hg : g ≠ 0) :
    hazard r ρ (2 * g) t = (Real.exp (g * t) + 1) / 2 * hazard r ρ g t := by
  unfold hazard
  have h2 : Real.exp (2 * g * t) = Real.exp (g * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  field_simp
  ring

/-- 3(e). For positive parameters, doubling g strictly increases the hazard. -/
theorem hazard_double_growth_gt (r ρ g t : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hg : 0 < g)
    (ht : 0 < t) : hazard r ρ g t < hazard r ρ (2 * g) t := by
  rw [hazard_double_growth r ρ g t hg.ne']
  have hp := hazard_pos r ρ g t hr hρ hg ht
  have h2 := bracket_factor_gt_two g t hg ht
  have h3 : 1 < (Real.exp (g * t) + 1) / 2 := by linarith
  have := mul_lt_mul_of_pos_right h3 hp
  linarith

/-! ### 4. Dual layer -/

/-- A rate M altered by a covariate x with coefficient γ. -/
noncomputable def dual (M γ x : ℝ) : ℝ := M * Real.exp (γ * x)

/-- 4(a). No alteration when the coefficient is zero. -/
theorem dual_zero_coeff (M x : ℝ) : dual M 0 x = M := by
  unfold dual
  rw [zero_mul, Real.exp_zero, mul_one]

/-- 4(b). Positivity. -/
theorem dual_pos (M γ x : ℝ) (hM : 0 < M) : 0 < dual M γ x := by
  unfold dual
  exact mul_pos hM (Real.exp_pos _)

/-- 4(c). For M > 0 and x > 0, the layer raises the rate exactly when γ > 0. -/
theorem dual_gt_iff (M γ x : ℝ) (hM : 0 < M) (hx : 0 < x) : 0 < γ ↔ M < dual M γ x := by
  unfold dual
  constructor
  · intro hγ
    have h1 : 1 < Real.exp (γ * x) := Real.one_lt_exp_iff.mpr (mul_pos hγ hx)
    have := mul_lt_mul_of_pos_left h1 hM
    linarith
  · intro h
    have h1 : 1 < Real.exp (γ * x) := by
      by_contra hc
      have hc : Real.exp (γ * x) ≤ 1 := not_lt.mp hc
      have := mul_le_mul_of_nonneg_left hc hM.le
      linarith
    have h2 : 0 < γ * x := Real.one_lt_exp_iff.mp h1
    by_contra hc
    have hc : γ ≤ 0 := not_lt.mp hc
    have := mul_nonneg (neg_nonneg.mpr hc) hx.le
    linarith

/-- 4(d). Two layers compose by adding exponents. -/
theorem dual_compose (M γ₁ x₁ γ₂ x₂ : ℝ) :
    dual (dual M γ₁ x₁) γ₂ x₂ = M * Real.exp (γ₁ * x₁ + γ₂ * x₂) := by
  unfold dual
  rw [Real.exp_add]
  ring

/-! ### 5. Self-adjustment (shrunk recalibration) -/

/-- Shrinkage weight: O observed events, k shrinkage constant. -/
noncomputable def weight (O k : ℝ) : ℝ := O / (O + k)

/-- Recalibration factor: (O/E) raised to the real power `weight O k`. -/
noncomputable def factor (O E k : ℝ) : ℝ := (O / E) ^ (weight O k)

/-- 5(a). -/
theorem weight_pos_lt_one (O k : ℝ) (hO : 0 < O) (hk : 0 < k) :
    0 < weight O k ∧ weight O k < 1 := by
  unfold weight
  have h : 0 < O + k := by linarith
  exact ⟨div_pos hO h, (div_lt_one h).mpr (by linarith)⟩

/-- 5(b). No correction when observed equals expected. -/
theorem factor_eq_one_of_eq (O E k : ℝ) (hE : 0 < E) (h : O = E) : factor O E k = 1 := by
  unfold factor
  rw [h, div_self hE.ne', Real.one_rpow]

/-- 5(c). Too many observed: correction upward, without overshoot. -/
theorem factor_of_lt (O E k : ℝ) (hO : 0 < O) (hE : 0 < E) (hk : 0 < k) (h : E < O) :
    1 < factor O E k ∧ factor O E k < O / E := by
  obtain ⟨hw0, hw1⟩ := weight_pos_lt_one O k hO hk
  have hx : 1 < O / E := (one_lt_div hE).mpr h
  unfold factor
  refine ⟨Real.one_lt_rpow hx hw0, ?_⟩
  have := Real.rpow_lt_rpow_of_exponent_lt hx hw1
  rwa [Real.rpow_one] at this

/-- 5(d). Too few observed: correction downward, without overshoot. -/
theorem factor_of_gt (O E k : ℝ) (hO : 0 < O) (hE : 0 < E) (hk : 0 < k) (h : O < E) :
    O / E < factor O E k ∧ factor O E k < 1 := by
  obtain ⟨hw0, hw1⟩ := weight_pos_lt_one O k hO hk
  have hx0 : 0 < O / E := div_pos hO hE
  have hx1 : O / E < 1 := (div_lt_one hE).mpr h
  unfold factor
  refine ⟨?_, Real.rpow_lt_one hx0.le hx1 hw0⟩
  have := Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hw1
  rwa [Real.rpow_one] at this

/-- 5(e). More events, more trust: the weight is strictly increasing in O. -/
theorem weight_strictMono (O₁ O₂ k : ℝ) (hO : 0 < O₁) (hk : 0 < k) (h : O₁ < O₂) :
    weight O₁ k < weight O₂ k := by
  unfold weight
  have h1 : 0 < O₁ + k := by linarith
  have h2 : 0 < O₂ + k := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- 5(f). Without shrinkage (k = 0) the recalibration is full. -/
theorem factor_no_shrinkage (O E : ℝ) (hO : 0 < O) (hE : 0 < E) : factor O E 0 = O / E := by
  unfold factor weight
  rw [add_zero, div_self hO.ne', Real.rpow_one]

/-! ### 6. Observed over expected -/

theorem ratio_eq_one_iff (O E : ℝ) (hE : 0 < E) : O / E = 1 ↔ O = E :=
  div_eq_one_iff_eq hE.ne'

/-- Scaling the model by c > 0 divides the ratio by c. -/
theorem ratio_scale (O E c : ℝ) (hE : 0 < E) (hc : 0 < c) : O / (c * E) = (O / E) / c := by
  field_simp

end DualModel

#print axioms DualModel.size_doubling_time
#print axioms DualModel.size_doubles
#print axioms DualModel.risk_nonneg
#print axioms DualModel.risk_lt_one
#print axioms DualModel.risk_le_hazard
#print axioms DualModel.risk_mono
#print axioms DualModel.hazard_nonidentifiable
#print axioms DualModel.hazard_pos
#print axioms DualModel.hazard_strictMono_age
#print axioms DualModel.hazard_linear_initiation
#print axioms DualModel.bracket_ratio_double_growth
#print axioms DualModel.bracket_factor_gt_two
#print axioms DualModel.hazard_double_growth
#print axioms DualModel.hazard_double_growth_gt
#print axioms DualModel.dual_zero_coeff
#print axioms DualModel.dual_pos
#print axioms DualModel.dual_gt_iff
#print axioms DualModel.dual_compose
#print axioms DualModel.weight_pos_lt_one
#print axioms DualModel.factor_eq_one_of_eq
#print axioms DualModel.factor_of_lt
#print axioms DualModel.factor_of_gt
#print axioms DualModel.weight_strictMono
#print axioms DualModel.factor_no_shrinkage
#print axioms DualModel.ratio_eq_one_iff
#print axioms DualModel.ratio_scale
