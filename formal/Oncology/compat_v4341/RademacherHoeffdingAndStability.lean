import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Module #40: Finite-Sample Empirical Rademacher Complexity, Massart's Finite-Class Lemma,
# Hoeffding / Sub-Gaussian Concentration Calculus, and Bousquet-Elisseeff Algorithmic Stability

Abstract mathematical formalization over `ℝ`, `Finset`, and real calculus (`HasDerivAt`,
`monotoneOn_of_deriv_nonneg`, `convexOn_exp`). Compiles standalone against Mathlib only;
zero `sorry`, zero `admit`, zero `norm_num`, zero `private` declarations, and zero
empirical or clinical statements.
-/

namespace SocrateAI.RademacherHoeffdingAndStability

open Finset

/-! ### Core Definitions (8 brand-new objects; zero counterparts in Modules #1-#39) -/

/-- Finite-sample weighted empirical Rademacher complexity over sign draws `S` and class `F`. -/
def empRad {τ κ : Type*} (S : Finset τ) (w : τ → ℝ) (F : Finset κ) (hF : F.Nonempty)
    (Z : κ → τ → ℝ) : ℝ :=
  ∑ σ ∈ S, w σ * F.sup' hF (fun f => Z f σ)

/-- Coordinate-sum empirical Rademacher average driven by sign assignments `σSign`. -/
def radAvg {τ κ ι : Type*} (S : Finset τ) (w : τ → ℝ) (σSign : τ → ι → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (eval : κ → ι → ℝ) (s : Finset ι) : ℝ :=
  empRad S w F hF (fun f τ0 => ∑ i ∈ s, σSign τ0 i * eval f i)

/-- Two-point exponential moment generating function on `{a, b}` with mass `p` on `a`. -/
noncomputable def twoPointMGF (p a b t : ℝ) : ℝ :=
  p * Real.exp (t * a) + (1 - p) * Real.exp (t * b)

/-- Sub-Gaussian exponential envelope `exp(t^2 * Rsq / 2)`. -/
noncomputable def subGaussBound (Rsq t : ℝ) : ℝ :=
  Real.exp (t ^ 2 * Rsq / 2)

/-- Hoeffding Bernoulli cumulant generating function `ψ(h) = -p h + log(1 - p + p e^h)`. -/
noncomputable def hoeffdingCGF (p h : ℝ) : ℝ :=
  -p * h + Real.log (1 - p + p * Real.exp h)

/-- First derivative of Hoeffding's CGF: `ψ'(h) = -p + (p e^h) / (1 - p + p e^h)`. -/
noncomputable def hoeffdingCGFDeriv (p h : ℝ) : ℝ :=
  -p + (p * Real.exp h) / (1 - p + p * Real.exp h)

/-- Empirical average risk over a finite sample `s`. -/
noncomputable def empRisk {ι : Type*} (s : Finset ι) (loss : ι → ℝ) : ℝ :=
  (∑ i ∈ s, loss i) / (s.card : ℝ)

/-- Uniform `β`-stability pointwise bound between two loss profiles on `s`. -/
def unifStableBound {ι : Type*} (β : ℝ) (L₁ L₂ : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, |L₁ i - L₂ i| ≤ β

/-! ### Group 1: Finite-Sample Empirical Rademacher Complexity & Massart's Lemma (7 theorems) -/

/-- Theorem 1: Nonnegativity of `empRad` when the class contains a zero element. -/
theorem empRad_nonneg_of_zero_mem {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z : κ → τ → ℝ)
    (hw : ∀ σ ∈ S, 0 ≤ w σ) (hzero : ∃ f₀ ∈ F, ∀ σ ∈ S, Z f₀ σ = 0) :
    0 ≤ empRad S w F hF Z := by
  rcases hzero with ⟨f₀, hf₀, hZ0⟩
  unfold empRad
  refine Finset.sum_nonneg fun σ hσ => mul_nonneg (hw σ hσ) ?_
  calc
    (0 : ℝ) = Z f₀ σ := (hZ0 σ hσ).symm
    _ ≤ F.sup' hF (fun f => Z f σ) := Finset.le_sup' (fun f => Z f σ) hf₀

/-- Theorem 2: Nonnegative homogeneity of `empRad` under scalar multiplication `c ≥ 0`. -/
theorem empRad_scale_nonneg_eq {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z : κ → τ → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    empRad S w F hF (fun f σ => c * Z f σ) = c * empRad S w F hF Z := by
  unfold empRad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsup : F.sup' hF (fun f => c * Z f σ) = c * F.sup' hF (fun f => Z f σ) := by
    apply le_antisymm
    · refine Finset.sup'_le hF _ fun f hf => ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun f => Z f σ) hf) hc
    · obtain ⟨f₀, hf₀, heq⟩ := Finset.exists_mem_eq_sup' hF (fun f => Z f σ)
      rw [heq]
      exact Finset.le_sup' (fun f => c * Z f σ) hf₀
  rw [hsup]
  ring

/-- Theorem 3: Exact translation invariance of `empRad` under any zero-weighted shift `g`. -/
theorem empRad_shift_invariant_eq {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z : κ → τ → ℝ) (g : τ → ℝ)
    (hg : ∑ σ ∈ S, w σ * g σ = 0) :
    empRad S w F hF (fun f σ => Z f σ + g σ) = empRad S w F hF Z := by
  unfold empRad
  have hterm : ∀ σ ∈ S,
      w σ * F.sup' hF (fun f => Z f σ + g σ) =
        w σ * F.sup' hF (fun f => Z f σ) + w σ * g σ := by
    intro σ _
    have hsup : F.sup' hF (fun f => Z f σ + g σ) = F.sup' hF (fun f => Z f σ) + g σ := by
      apply le_antisymm
      · refine Finset.sup'_le hF _ fun f hf => ?_
        exact add_le_add (Finset.le_sup' (fun f => Z f σ) hf) le_rfl
      · obtain ⟨f₀, hf₀, heq⟩ := Finset.exists_mem_eq_sup' hF (fun f => Z f σ)
        rw [heq]
        exact Finset.le_sup' (fun f => Z f σ + g σ) hf₀
    rw [hsup, mul_add]
  calc
    ∑ σ ∈ S, w σ * F.sup' hF (fun f => Z f σ + g σ)
        = ∑ σ ∈ S, (w σ * F.sup' hF (fun f => Z f σ) + w σ * g σ) := Finset.sum_congr rfl hterm
    _ = (∑ σ ∈ S, w σ * F.sup' hF (fun f => Z f σ)) + ∑ σ ∈ S, w σ * g σ := Finset.sum_add_distrib
    _ = ∑ σ ∈ S, w σ * F.sup' hF (fun f => Z f σ) := by rw [hg, add_zero]

/-- Theorem 4: Subadditivity of `empRad` under pointwise addition of empirical processes. -/
theorem empRad_subadditive_add {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z₁ Z₂ : κ → τ → ℝ)
    (hw : ∀ σ ∈ S, 0 ≤ w σ) :
    empRad S w F hF (fun f σ => Z₁ f σ + Z₂ f σ) ≤
      empRad S w F hF Z₁ + empRad S w F hF Z₂ := by
  unfold empRad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ hσ => ?_
  have hsup : F.sup' hF (fun f => Z₁ f σ + Z₂ f σ) ≤
      F.sup' hF (fun f => Z₁ f σ) + F.sup' hF (fun f => Z₂ f σ) := by
    refine Finset.sup'_le hF _ fun f hf => ?_
    exact add_le_add (Finset.le_sup' (fun f => Z₁ f σ) hf) (Finset.le_sup' (fun f => Z₂ f σ) hf)
  calc
    w σ * F.sup' hF (fun f => Z₁ f σ + Z₂ f σ)
        ≤ w σ * (F.sup' hF (fun f => Z₁ f σ) + F.sup' hF (fun f => Z₂ f σ)) :=
          mul_le_mul_of_nonneg_left hsup (hw σ hσ)
    _ = w σ * F.sup' hF (fun f => Z₁ f σ) + w σ * F.sup' hF (fun f => Z₂ f σ) := mul_add _ _ _

/-- Theorem 5: Monotonicity of `empRad` under enlarging the function class `F₁ ⊆ F₂`. -/
theorem empRad_monotone_subset {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F₁ F₂ : Finset κ) (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (hsub : F₁ ⊆ F₂)
    (Z : κ → τ → ℝ) (hw : ∀ σ ∈ S, 0 ≤ w σ) :
    empRad S w F₁ hF₁ Z ≤ empRad S w F₂ hF₂ Z := by
  unfold empRad
  refine Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left ?_ (hw σ hσ)
  exact Finset.sup'_le hF₁ _ fun f hf => Finset.le_sup' (fun f => Z f σ) (hsub hf)

/-- Theorem 6: Massart's Finite-Class Lemma (MGF form) via Jensen's inequality on `Real.exp`. -/
theorem massart_finite_class_mgf_bound {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z : κ → τ → ℝ) (Rsq lam : ℝ)
    (hw : ∀ σ ∈ S, 0 ≤ w σ) (hw_sum : ∑ σ ∈ S, w σ = 1) (hlam : 0 < lam)
    (hmgf : ∀ f ∈ F, ∑ σ ∈ S, w σ * Real.exp (lam * Z f σ) ≤ subGaussBound Rsq lam) :
    empRad S w F hF Z ≤ Real.log (F.card : ℝ) / lam + lam * Rsq / 2 := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hexp_bound : Real.exp (lam * empRad S w F hF Z) ≤
      (F.card : ℝ) * Real.exp (lam ^ 2 * Rsq / 2) := by
    have h1 : lam * empRad S w F hF Z =
        ∑ σ ∈ S, w σ * (lam * F.sup' hF (fun f => Z f σ)) := by
      unfold empRad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    have hjensen : Real.exp (∑ σ ∈ S, w σ * (lam * F.sup' hF (fun f => Z f σ))) ≤
        ∑ σ ∈ S, w σ * Real.exp (lam * F.sup' hF (fun f => Z f σ)) := by
      simpa [smul_eq_mul] using
        convexOn_exp.map_sum_le hw hw_sum (fun σ _ => Set.mem_univ (lam * F.sup' hF (fun f => Z f σ)))
    have hsup_le_sum : ∀ σ ∈ S,
        Real.exp (lam * F.sup' hF (fun f => Z f σ)) ≤ ∑ f ∈ F, Real.exp (lam * Z f σ) := by
      intro σ _
      obtain ⟨f₀, hf₀, heq⟩ := Finset.exists_mem_eq_sup' hF (fun f => Z f σ)
      rw [heq]
      classical
      rw [← Finset.add_sum_erase _ _ hf₀]
      linarith [Finset.sum_nonneg (fun f (_ : f ∈ F.erase f₀) => (Real.exp_pos (lam * Z f σ)).le)]
    calc
      Real.exp (lam * empRad S w F hF Z)
          = Real.exp (∑ σ ∈ S, w σ * (lam * F.sup' hF (fun f => Z f σ))) := by rw [h1]
      _ ≤ ∑ σ ∈ S, w σ * Real.exp (lam * F.sup' hF (fun f => Z f σ)) := hjensen
      _ ≤ ∑ σ ∈ S, w σ * (∑ f ∈ F, Real.exp (lam * Z f σ)) :=
          Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hsup_le_sum σ hσ) (hw σ hσ)
      _ = ∑ σ ∈ S, ∑ f ∈ F, w σ * Real.exp (lam * Z f σ) :=
          Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
      _ = ∑ f ∈ F, ∑ σ ∈ S, w σ * Real.exp (lam * Z f σ) := Finset.sum_comm
      _ ≤ ∑ _f ∈ F, subGaussBound Rsq lam := Finset.sum_le_sum fun f hf => hmgf f hf
      _ = (F.card : ℝ) * Real.exp (lam ^ 2 * Rsq / 2) := by
          unfold subGaussBound
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlog : lam * empRad S w F hF Z ≤ Real.log (F.card : ℝ) + lam ^ 2 * Rsq / 2 := by
    have hle := Real.log_le_log (Real.exp_pos _) hexp_bound
    rw [Real.log_exp, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hle
    exact hle
  have hdiv : empRad S w F hF Z ≤ (Real.log (F.card : ℝ) + lam ^ 2 * Rsq / 2) / lam :=
    (le_div_iff₀' hlam).mpr hlog
  have halg : (Real.log (F.card : ℝ) + lam ^ 2 * Rsq / 2) / lam =
      Real.log (F.card : ℝ) / lam + lam * Rsq / 2 := by
    field_simp [ne_of_gt hlam]
  linarith

/-- Theorem 7: Optimal-temperature Massart square-root bound `empRad ≤ R √(2 log |F|)`. -/
theorem massart_finite_class_sqrt_bound {τ κ : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (Z : κ → τ → ℝ) (R : ℝ)
    (hw : ∀ σ ∈ S, 0 ≤ w σ) (hw_sum : ∑ σ ∈ S, w σ = 1)
    (hcard : 2 ≤ F.card) (hR : 0 < R)
    (hmgf : ∀ f ∈ F, ∀ lam : ℝ, 0 < lam →
      ∑ σ ∈ S, w σ * Real.exp (lam * Z f σ) ≤ subGaussBound (R ^ 2) lam) :
    empRad S w F hF Z ≤ R * Real.sqrt (2 * Real.log (F.card : ℝ)) := by
  have hcard_gt1 : (1 : ℝ) < (F.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog_pos : 0 < Real.log (F.card : ℝ) := Real.log_pos hcard_gt1
  have h2log_pos : 0 < 2 * Real.log (F.card : ℝ) := by linarith
  set lam := Real.sqrt (2 * Real.log (F.card : ℝ)) / R
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr h2log_pos) hR
  have hbase := massart_finite_class_mgf_bound S w F hF Z (R ^ 2) lam hw hw_sum hlam_pos
    (fun f hf => hmgf f hf lam hlam_pos)
  have hsq : Real.sqrt (2 * Real.log (F.card : ℝ)) ^ 2 = 2 * Real.log (F.card : ℝ) :=
    Real.sq_sqrt h2log_pos.le
  have hs_ne : Real.sqrt (2 * Real.log (F.card : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h2log_pos)
  have halg : Real.log (F.card : ℝ) / lam + lam * R ^ 2 / 2 =
      R * Real.sqrt (2 * Real.log (F.card : ℝ)) := by
    dsimp [lam]
    have hmul1 : Real.log (F.card : ℝ) / (Real.sqrt (2 * Real.log (F.card : ℝ)) / R) =
        R * Real.log (F.card : ℝ) / Real.sqrt (2 * Real.log (F.card : ℝ)) := by
      field_simp [ne_of_gt hR, hs_ne]
    have hmul2 : (Real.sqrt (2 * Real.log (F.card : ℝ)) / R) * R ^ 2 / 2 =
        R * Real.sqrt (2 * Real.log (F.card : ℝ)) / 2 := by
      field_simp [ne_of_gt hR]
    rw [hmul1, hmul2]
    have hfirst : R * Real.log (F.card : ℝ) / Real.sqrt (2 * Real.log (F.card : ℝ)) =
        R * Real.sqrt (2 * Real.log (F.card : ℝ)) / 2 := by
      have h2ne : (2 : ℝ) ≠ 0 := by linarith
      rw [div_eq_div_iff hs_ne h2ne]
      nlinarith [hsq]
    linarith
  linarith

/-! ### Group 2: Hoeffding Convexity, CGF Calculus, Symmetric Rademacher MGF & Chernoff Tails (7 theorems) -/

/-- Theorem 8: Hoeffding bounded-interval exponential convexity bound on `[a, b]`. -/
theorem exp_bounded_interval_convex_bound {a b x t : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    Real.exp (t * x) ≤
      ((b - x) / (b - a)) * Real.exp (t * a) + ((x - a) / (b - a)) * Real.exp (t * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have hp2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div]
    have hnum : (b - x) + (x - a) = b - a := by ring
    rw [hnum, div_self (ne_of_gt hba)]
  have hcomb : ((b - x) / (b - a)) * (t * a) + ((x - a) / (b - a)) * (t * b) = t * x := by
    field_simp [ne_of_gt hba]
    ring
  have hcv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hp1 hp2 hsum
  simpa [smul_eq_mul, hcomb] using hcv

/-- Theorem 9: Elementary Bernoulli variance ceiling `u (1 - u) ≤ 1/4`. -/
theorem bernoulli_var_le_quarter (u : ℝ) : u * (1 - u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- Theorem 10: Exact first and second derivatives of Hoeffding's CGF and `ψ''(h) ≤ 1/4`. -/
theorem hoeffding_cgf_second_deriv_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : ℝ) :
    HasDerivAt (hoeffdingCGF p) (hoeffdingCGFDeriv p h) h ∧
    HasDerivAt (hoeffdingCGFDeriv p)
      ((p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2) h ∧
    (p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2 ≤ 1 / 4 := by
  have hD_pos : 0 < 1 - p + p * Real.exp h := by
    have h1 : 0 < 1 - p := sub_pos.mpr hp1
    have h2 : 0 < p * Real.exp h := mul_pos hp0 (Real.exp_pos h)
    linarith
  have hD_ne : 1 - p + p * Real.exp h ≠ 0 := ne_of_gt hD_pos
  have h_num : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp h) h := by
    simpa using (Real.hasDerivAt_exp h).const_mul p
  have h_den : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp h) h := by
    simpa using h_num.const_add (1 - p)
  have hd1 : HasDerivAt (hoeffdingCGF p) (hoeffdingCGFDeriv p h) h := by
    have hlin : HasDerivAt (fun x => -p * x) (-p) h := by
      simpa using (hasDerivAt_id h).const_mul (-p)
    have hlog : HasDerivAt (fun x => Real.log (1 - p + p * Real.exp x))
        ((p * Real.exp h) / (1 - p + p * Real.exp h)) h :=
      h_den.log hD_ne
    exact hlin.add hlog
  have hd2 : HasDerivAt (hoeffdingCGFDeriv p)
      ((p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2) h := by
    have hq := h_num.div h_den hD_ne
    have hconst : HasDerivAt (fun _ : ℝ => -p) 0 h := hasDerivAt_const h (-p)
    have hsum := hconst.add hq
    have hval : 0 + ((p * Real.exp h) * (1 - p + p * Real.exp h) -
        (p * Real.exp h) * (p * Real.exp h)) / (1 - p + p * Real.exp h) ^ 2 =
        (p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2 := by
      ring
    rw [hval] at hsum
    exact hsum
  have hle : (p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2 ≤ 1 / 4 := by
    set u := (p * Real.exp h) / (1 - p + p * Real.exp h)
    have hu : u * (1 - u) = (p * (1 - p) * Real.exp h) / (1 - p + p * Real.exp h) ^ 2 := by
      dsimp [u]
      field_simp [hD_ne]
      ring
    rw [← hu]
    exact bernoulli_var_le_quarter u
  exact ⟨hd1, hd2, hle⟩

/-- Theorem 11: Second-order calculus proof of symmetric Rademacher sub-Gaussianity
    `(exp u + exp (-u)) / 2 ≤ exp (u^2 / 2)` for all `u : ℝ`. -/
theorem symmetric_rademacher_mgf_le_subGauss (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log ((Real.exp x + Real.exp (-x)) / 2)
  let g' : ℝ → ℝ := fun x => x - (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
  have hsum_pos : ∀ x : ℝ, 0 < Real.exp x + Real.exp (-x) := fun x =>
    add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hdiv := hsq.div_const 2
      have hval : 2 * x / 2 = x := by ring
      rw [hval] at hdiv
      exact hdiv
    have he1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
      have hc := (Real.hasDerivAt_exp (-x)).comp x hneg
      have hval : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
      rw [hval] at hc
      exact hc
    have hhalf : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x - Real.exp (-x)) / 2) x := by
      have ha := (he1.add he2).div_const 2
      have hval : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
      rw [hval] at ha
      exact ha
    have hhalf_ne : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := by
      have hp := hsum_pos x
      linarith
    have hlog := hhalf.log hhalf_ne
    have hsimp : ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2) =
        (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
      have hp := ne_of_gt (hsum_pos x)
      field_simp [hp]
    rw [hsimp] at hlog
    exact h1.sub hlog
  have hderiv_g' : ∀ x : ℝ, HasDerivAt g'
      (((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) ^ 2) x := by
    intro x
    have he1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
      have hc := (Real.hasDerivAt_exp (-x)).comp x hneg
      have hval : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
      rw [hval] at hc
      exact hc
    have hnum : HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y))
        (Real.exp x + Real.exp (-x)) x := by
      have hs := he1.sub he2
      have hval : Real.exp x - -Real.exp (-x) = Real.exp x + Real.exp (-x) := by ring
      rw [hval] at hs
      exact hs
    have hden : HasDerivAt (fun y : ℝ => Real.exp y + Real.exp (-y))
        (Real.exp x - Real.exp (-x)) x := by
      have ha := he1.add he2
      have hval : Real.exp x + -Real.exp (-x) = Real.exp x - Real.exp (-x) := by ring
      rw [hval] at ha
      exact ha
    have hq := hnum.div hden (ne_of_gt (hsum_pos x))
    have hsub := (hasDerivAt_id x).sub hq
    have halg : 1 - ((Real.exp x + Real.exp (-x)) * (Real.exp x + Real.exp (-x)) -
        (Real.exp x - Real.exp (-x)) * (Real.exp x - Real.exp (-x))) /
        (Real.exp x + Real.exp (-x)) ^ 2 =
        ((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) ^ 2 := by
      have hp := ne_of_gt (hsum_pos x)
      field_simp [hp]
      ring
    rw [halg] at hsub
    exact hsub
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hg'_mono : MonotoneOn g' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hderiv_g' x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv_g' x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv_g' x).deriv]
      exact sq_nonneg _
  have hg'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x := by
    intro x hx
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [← hg'0]
    exact hg'_mono hmem0 hx hx
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hderiv_g x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv_g x).deriv]
      exact hg'_nonneg x (le_of_lt (by simpa [interior_Ici] using hx))
  have hg_nonneg_of_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := by
    intro x hx
    have hg0 : g 0 = 0 := by
      simp [g]
    rw [← hg0]
    exact hg_mono hmem0 hx hx
  have hg_nonneg : 0 ≤ g u := by
    rcases le_total 0 u with hu | hu
    · exact hg_nonneg_of_nonneg u hu
    · have hneg : 0 ≤ g (-u) := hg_nonneg_of_nonneg (-u) (neg_nonneg.mpr hu)
      have heven : g (-u) = g u := by
        dsimp [g]
        rw [neg_sq, neg_neg, add_comm (Real.exp (-u)) (Real.exp u)]
      rwa [heven] at hneg
  have hlog_le : Real.log ((Real.exp u + Real.exp (-u)) / 2) ≤ u ^ 2 / 2 := by
    dsimp [g] at hg_nonneg
    linarith
  have hpos_half : 0 < (Real.exp u + Real.exp (-u)) / 2 := by
    have hp := hsum_pos u
    linarith
  calc
    (Real.exp u + Real.exp (-u)) / 2
        = Real.exp (Real.log ((Real.exp u + Real.exp (-u)) / 2)) := (Real.exp_log hpos_half).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-- Theorem 12: Product sub-Gaussian variance-proxy additivity across independent coordinates. -/
theorem subGauss_product_sum_bound {ι : Type*} (s : Finset ι) (M v : ι → ℝ) (t : ℝ)
    (hprod : ∏ i ∈ s, M i ≤ ∏ i ∈ s, subGaussBound (v i) t) :
    ∏ i ∈ s, M i ≤ subGaussBound (∑ i ∈ s, v i) t := by
  have heq : ∏ i ∈ s, subGaussBound (v i) t = subGaussBound (∑ i ∈ s, v i) t := by
    unfold subGaussBound
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  rwa [heq] at hprod

/-- Theorem 13: Finite-sample weighted Chernoff-Markov exponential tail inequality. -/
theorem chernoff_markov_exp_tail_bound {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (w X : Ω → ℝ) (ε t : ℝ) (hw : ∀ ω ∈ S, 0 ≤ w ω) (ht : 0 < t) :
    (∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω) ≤
      Real.exp (-t * ε) * ∑ ω ∈ S, w ω * Real.exp (t * X ω) := by
  have hexp_pos : 0 < Real.exp (t * ε) := Real.exp_pos _
  have h1 : Real.exp (t * ε) * (∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω) ≤
      ∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω * Real.exp (t * X ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hmem : ω ∈ S := (Finset.mem_filter.mp hω).1
    have hge : ε ≤ X ω := (Finset.mem_filter.mp hω).2
    have hexp_le : Real.exp (t * ε) ≤ Real.exp (t * X ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht.le)
    calc
      Real.exp (t * ε) * w ω = w ω * Real.exp (t * ε) := mul_comm _ _
      _ ≤ w ω * Real.exp (t * X ω) := mul_le_mul_of_nonneg_left hexp_le (hw ω hmem)
  have h2 : ∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω * Real.exp (t * X ω) ≤
      ∑ ω ∈ S, w ω * Real.exp (t * X ω) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
    intro ω hω _
    exact mul_nonneg (hw ω hω) (Real.exp_pos _).le
  have h3 : Real.exp (t * ε) * (∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω) ≤
      ∑ ω ∈ S, w ω * Real.exp (t * X ω) := le_trans h1 h2
  calc
    ∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω
        = Real.exp (-t * ε) * (Real.exp (t * ε) * ∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hz : -t * ε + t * ε = 0 := by ring
          rw [hz, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t * ε) * ∑ ω ∈ S, w ω * Real.exp (t * X ω) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- Theorem 14: Optimal-exponent sub-Gaussian Chernoff tail `≤ exp(-ε^2 / (2 Rsq))`. -/
theorem subGauss_optimal_chernoff_tail_bound {Ω : Type*} [DecidableEq Ω] (S : Finset Ω)
    (w X : Ω → ℝ) (ε Rsq : ℝ) (hw : ∀ ω ∈ S, 0 ≤ w ω) (hε : 0 < ε) (hRsq : 0 < Rsq)
    (hmgf : ∀ t : ℝ, 0 < t → ∑ ω ∈ S, w ω * Real.exp (t * X ω) ≤ subGaussBound Rsq t) :
    (∑ ω ∈ S.filter (fun ω => ε ≤ X ω), w ω) ≤ Real.exp (-(ε ^ 2) / (2 * Rsq)) := by
  set t := ε / Rsq
  have ht : 0 < t := div_pos hε hRsq
  have hch := chernoff_markov_exp_tail_bound S w X ε t hw ht
  have hstep : Real.exp (-t * ε) * ∑ ω ∈ S, w ω * Real.exp (t * X ω) ≤
      Real.exp (-t * ε) * subGaussBound Rsq t :=
    mul_le_mul_of_nonneg_left (hmgf t ht) (Real.exp_pos _).le
  have hcomb : Real.exp (-t * ε) * subGaussBound Rsq t = Real.exp (-(ε ^ 2) / (2 * Rsq)) := by
    unfold subGaussBound
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hRsq]
    ring
  linarith

/-! ### Group 3: Bousquet-Elisseeff Algorithmic `β`-Stability & Cross-Group Bridges (6 theorems) -/

/-- Theorem 15: Exact Bousquet-Elisseeff replace-one empirical risk sensitivity
    `|empRisk s L₁ - empRisk s L₂| ≤ M / |s| + ((|s| - 1) / |s|) * β`. -/
theorem empRisk_replace_one_diff_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (L₁ L₂ : ι → ℝ) (M β : ℝ)
    (h1_lo : 0 ≤ L₁ i₀) (h1_hi : L₁ i₀ ≤ M) (h2_lo : 0 ≤ L₂ i₀) (h2_hi : L₂ i₀ ≤ M)
    (hstab : unifStableBound β L₁ L₂ (s.erase i₀)) :
    |empRisk s L₁ - empRisk s L₂| ≤
      M / (s.card : ℝ) + (((s.card : ℝ) - 1) / (s.card : ℝ)) * β := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hdiff_i0 : |L₁ i₀ - L₂ i₀| ≤ M := by
    rw [abs_le]
    constructor <;> linarith
  have hsum_split : (∑ i ∈ s, L₁ i) - (∑ i ∈ s, L₂ i) =
      (L₁ i₀ - L₂ i₀) + ∑ i ∈ s.erase i₀, (L₁ i - L₂ i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase s (fun i => L₁ i - L₂ i) hi₀]
  have hcard_erase : ((s.erase i₀).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi₀]
    have h1 : 1 ≤ s.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  have habs_erase : |∑ i ∈ s.erase i₀, (L₁ i - L₂ i)| ≤ ((s.card : ℝ) - 1) * β := by
    calc
      |∑ i ∈ s.erase i₀, (L₁ i - L₂ i)|
          ≤ ∑ i ∈ s.erase i₀, |L₁ i - L₂ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s.erase i₀, β := Finset.sum_le_sum fun i hi => hstab i hi
      _ = ((s.erase i₀).card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((s.card : ℝ) - 1) * β := by rw [hcard_erase]
  have habs_num : |(∑ i ∈ s, L₁ i) - (∑ i ∈ s, L₂ i)| ≤ M + ((s.card : ℝ) - 1) * β := by
    rw [hsum_split]
    exact le_trans (abs_add_le _ _) (add_le_add hdiff_i0 habs_erase)
  have hrisk_eq : empRisk s L₁ - empRisk s L₂ =
      ((∑ i ∈ s, L₁ i) - (∑ i ∈ s, L₂ i)) / (s.card : ℝ) := by
    unfold empRisk
    rw [sub_div]
  rw [hrisk_eq, abs_div, abs_of_pos hcard_pos]
  calc
    |(∑ i ∈ s, L₁ i) - (∑ i ∈ s, L₂ i)| / (s.card : ℝ)
        ≤ (M + ((s.card : ℝ) - 1) * β) / (s.card : ℝ) :=
          div_le_div_of_nonneg_right habs_num hcard_pos.le
    _ = M / (s.card : ℝ) + (((s.card : ℝ) - 1) / (s.card : ℝ)) * β := by
          field_simp [ne_of_gt hcard_pos]

/-- Theorem 16: Coarse Bousquet-Elisseeff bounded-difference sensitivity `≤ M / |s| + β`. -/
theorem empRisk_replace_one_coarse_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (L₁ L₂ : ι → ℝ) (M β : ℝ) (hβ : 0 ≤ β)
    (h1_lo : 0 ≤ L₁ i₀) (h1_hi : L₁ i₀ ≤ M) (h2_lo : 0 ≤ L₂ i₀) (h2_hi : L₂ i₀ ≤ M)
    (hstab : unifStableBound β L₁ L₂ (s.erase i₀)) :
    |empRisk s L₁ - empRisk s L₂| ≤ M / (s.card : ℝ) + β := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hfine := empRisk_replace_one_diff_bound s i₀ hi₀ L₁ L₂ M β h1_lo h1_hi h2_lo h2_hi hstab
  have hfrac : ((s.card : ℝ) - 1) / (s.card : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]
    linarith
  have hmul : (((s.card : ℝ) - 1) / (s.card : ℝ)) * β ≤ 1 * β :=
    mul_le_mul_of_nonneg_right hfrac hβ
  linarith

/-- Theorem 17: Leave-one-out empirical generalization gap bounded by uniform stability `β`. -/
theorem loo_expected_gap_le_stability {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L_test L_train : ι → ℝ) (β : ℝ)
    (hgap : ∀ i ∈ s, L_test i - L_train i ≤ β) :
    empRisk s L_test - empRisk s L_train ≤ β := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  unfold empRisk
  rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hcard_pos]
  calc
    ∑ i ∈ s, (L_test i - L_train i) ≤ ∑ _i ∈ s, β := Finset.sum_le_sum hgap
    _ = (s.card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = β * (s.card : ℝ) := mul_comm _ _

/-- Theorem 18: Exact McDiarmid variance-proxy sum for uniform stability sensitivity `c_i = M/|s| + β`. -/
theorem mcdiarmid_sum_sq_sensitivity_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ι → ℝ) (M β : ℝ) (hc : ∀ i ∈ s, c i = M / (s.card : ℝ) + β) :
    ∑ i ∈ s, (c i) ^ 2 / 4 = (M + (s.card : ℝ) * β) ^ 2 / (4 * (s.card : ℝ)) := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hs.card_pos)
  calc
    ∑ i ∈ s, (c i) ^ 2 / 4
        = ∑ _i ∈ s, (M / (s.card : ℝ) + β) ^ 2 / 4 :=
          Finset.sum_congr rfl fun i hi => by rw [hc i hi]
    _ = (s.card : ℝ) * ((M / (s.card : ℝ) + β) ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (M + (s.card : ℝ) * β) ^ 2 / (4 * (s.card : ℝ)) := by
          field_simp [hcard_ne]

/-- Theorem 19 (Cross-Group Bridge 1, Group 3 <-> Group 2): Two-sided high-probability
    generalization tail bound for a `β`-stable algorithm with bounded-difference coordinates. -/
theorem stable_algorithm_two_sided_chernoff_bound {Ω ι : Type*} [DecidableEq Ω]
    (S : Finset Ω) (s : Finset ι) (hs : s.Nonempty) (w G : Ω → ℝ) (c : ι → ℝ)
    (M β ε : ℝ) (hw : ∀ ω ∈ S, 0 ≤ w ω) (hε : 0 < ε) (hMB : 0 < M + (s.card : ℝ) * β)
    (hc : ∀ i ∈ s, c i = M / (s.card : ℝ) + β)
    (hmgf_pos : ∀ t : ℝ, 0 < t →
      ∃ M_i : ι → ℝ,
        ∑ ω ∈ S, w ω * Real.exp (t * G ω) ≤ ∏ i ∈ s, M_i i ∧
        ∏ i ∈ s, M_i i ≤ ∏ i ∈ s, subGaussBound ((c i) ^ 2 / 4) t)
    (hmgf_neg : ∀ t : ℝ, 0 < t →
      ∃ M_i : ι → ℝ,
        ∑ ω ∈ S, w ω * Real.exp (t * (-G ω)) ≤ ∏ i ∈ s, M_i i ∧
        ∏ i ∈ s, M_i i ≤ ∏ i ∈ s, subGaussBound ((c i) ^ 2 / 4) t) :
    (∑ ω ∈ S.filter (fun ω => ε ≤ |G ω|), w ω) ≤
      2 * Real.exp (-(2 * (s.card : ℝ) * ε ^ 2) / (M + (s.card : ℝ) * β) ^ 2) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set Rsq := (M + (s.card : ℝ) * β) ^ 2 / (4 * (s.card : ℝ))
  have hRsq_pos : 0 < Rsq := div_pos (sq_pos_of_pos hMB) (by linarith)
  have hsum_c : ∑ i ∈ s, (c i) ^ 2 / 4 = Rsq := mcdiarmid_sum_sq_sensitivity_eq s hs c M β hc
  have hupper_mgf : ∀ t : ℝ, 0 < t → ∑ ω ∈ S, w ω * Real.exp (t * G ω) ≤ subGaussBound Rsq t := by
    intro t ht
    rcases hmgf_pos t ht with ⟨M_i, hle1, hle2⟩
    have hprod := subGauss_product_sum_bound s M_i (fun i => (c i) ^ 2 / 4) t hle2
    rw [hsum_c] at hprod
    exact le_trans hle1 hprod
  have hlower_mgf : ∀ t : ℝ, 0 < t → ∑ ω ∈ S, w ω * Real.exp (t * (-G ω)) ≤ subGaussBound Rsq t := by
    intro t ht
    rcases hmgf_neg t ht with ⟨M_i, hle1, hle2⟩
    have hprod := subGauss_product_sum_bound s M_i (fun i => (c i) ^ 2 / 4) t hle2
    rw [hsum_c] at hprod
    exact le_trans hle1 hprod
  have htail_pos := subGauss_optimal_chernoff_tail_bound S w G ε Rsq hw hε hRsq_pos hupper_mgf
  have htail_neg := subGauss_optimal_chernoff_tail_bound S w (fun ω => -G ω) ε Rsq hw hε hRsq_pos hlower_mgf
  have hsub : S.filter (fun ω => ε ≤ |G ω|) ⊆
      S.filter (fun ω => ε ≤ G ω) ∪ S.filter (fun ω => ε ≤ -G ω) := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨hmem, habs⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt 0 (G ω) with hg | hg
    · left
      exact ⟨hmem, by rwa [abs_of_nonneg hg] at habs⟩
    · right
      exact ⟨hmem, by rwa [abs_of_neg hg] at habs⟩
  have hunion : (∑ ω ∈ S.filter (fun ω => ε ≤ |G ω|), w ω) ≤
      (∑ ω ∈ S.filter (fun ω => ε ≤ G ω), w ω) +
      (∑ ω ∈ S.filter (fun ω => ε ≤ -G ω), w ω) := by
    have hle_u : (∑ ω ∈ S.filter (fun ω => ε ≤ |G ω|), w ω) ≤
        ∑ ω ∈ S.filter (fun ω => ε ≤ G ω) ∪ S.filter (fun ω => ε ≤ -G ω), w ω := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro ω hω _
      rcases Finset.mem_union.mp hω with h1 | h2
      · exact hw ω (Finset.mem_filter.mp h1).1
      · exact hw ω (Finset.mem_filter.mp h2).1
    have hadd_u : ∑ ω ∈ S.filter (fun ω => ε ≤ G ω) ∪ S.filter (fun ω => ε ≤ -G ω), w ω ≤
        (∑ ω ∈ S.filter (fun ω => ε ≤ G ω), w ω) +
        (∑ ω ∈ S.filter (fun ω => ε ≤ -G ω), w ω) := by
      have hnonneg : 0 ≤ ∑ ω ∈ S.filter (fun ω => ε ≤ G ω) ∩ S.filter (fun ω => ε ≤ -G ω), w ω :=
        Finset.sum_nonneg fun ω hω => hw ω (Finset.mem_filter.mp (Finset.mem_inter.mp hω).1).1
      have hiu := Finset.sum_union_inter (s₁ := S.filter (fun ω => ε ≤ G ω))
        (s₂ := S.filter (fun ω => ε ≤ -G ω)) (f := w)
      linarith
    exact le_trans hle_u hadd_u
  have hexp_eq : -(ε ^ 2) / (2 * Rsq) =
      -(2 * (s.card : ℝ) * ε ^ 2) / (M + (s.card : ℝ) * β) ^ 2 := by
    dsimp [Rsq]
    field_simp [ne_of_gt hMB, ne_of_gt hcard_pos]
    ring
  rw [← hexp_eq]
  linarith

/-- Theorem 20 (Cross-Group Bridge 2, Group 1 <-> Group 2): End-to-end Massart-Rademacher
    complexity bound `O(B √(log |F| / n))` derived directly from coordinate-wise bounded
    evaluations `|eval f i| ≤ B` and factorized symmetric Rademacher MGFs via
    `symmetric_rademacher_mgf_le_subGauss`, `subGauss_product_sum_bound`, and
    `massart_finite_class_mgf_bound`. -/
theorem massart_rademacher_bounded_eval_bridge {τ κ ι : Type*} (S : Finset τ) (w : τ → ℝ)
    (F : Finset κ) (hF : F.Nonempty) (s : Finset ι) (hs : s.Nonempty)
    (Z : κ → τ → ℝ) (eval : κ → ι → ℝ) (B : ℝ)
    (hw : ∀ σ ∈ S, 0 ≤ w σ) (hw_sum : ∑ σ ∈ S, w σ = 1)
    (hcard : 2 ≤ F.card) (hB : 0 < B)
    (heval_bdd : ∀ f ∈ F, ∀ i ∈ s, |eval f i| ≤ B)
    (hfactor : ∀ f ∈ F, ∀ lam : ℝ, 0 < lam →
      ∑ σ ∈ S, w σ * Real.exp (lam * Z f σ) ≤
        ∏ i ∈ s, ((Real.exp (lam * (eval f i / (s.card : ℝ))) +
          Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2)) :
    empRad S w F hF Z ≤ B * Real.sqrt (2 * Real.log (F.card : ℝ) / (s.card : ℝ)) := by
  have hcard_s_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_F_gt1 : (1 : ℝ) < (F.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog_pos : 0 < Real.log (F.card : ℝ) := Real.log_pos hcard_F_gt1
  have hRsq_eq : ∑ _i ∈ s, (B / (s.card : ℝ)) ^ 2 = B ^ 2 / (s.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hcard_s_pos]
  have hmgf_derived : ∀ f ∈ F, ∀ lam : ℝ, 0 < lam →
      ∑ σ ∈ S, w σ * Real.exp (lam * Z f σ) ≤ subGaussBound (B ^ 2 / (s.card : ℝ)) lam := by
    intro f hf lam hlam
    have hterm_le : ∀ i ∈ s,
        (Real.exp (lam * (eval f i / (s.card : ℝ))) +
            Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2 ≤
          subGaussBound ((B / (s.card : ℝ)) ^ 2) lam := by
      intro i hi
      have hstep1 := symmetric_rademacher_mgf_le_subGauss (lam * (eval f i / (s.card : ℝ)))
      have hsq_le : (eval f i) ^ 2 ≤ B ^ 2 := by
        have habs := heval_bdd f hf i hi
        nlinarith [sq_abs (eval f i), abs_nonneg (eval f i)]
      have harg_le : (lam * (eval f i / (s.card : ℝ))) ^ 2 / 2 ≤
          lam ^ 2 * (B / (s.card : ℝ)) ^ 2 / 2 := by
        have hdiv_le : (eval f i / (s.card : ℝ)) ^ 2 ≤ (B / (s.card : ℝ)) ^ 2 := by
          rw [div_pow, div_pow]
          exact div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
        have hl2 : 0 ≤ lam ^ 2 := sq_nonneg lam
        have hmul : lam ^ 2 * (eval f i / (s.card : ℝ)) ^ 2 ≤ lam ^ 2 * (B / (s.card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv_le hl2
        have hrew : (lam * (eval f i / (s.card : ℝ))) ^ 2 =
            lam ^ 2 * (eval f i / (s.card : ℝ)) ^ 2 := mul_pow _ _ 2
        linarith
      exact le_trans hstep1 (Real.exp_le_exp.mpr harg_le)
    have hprod_le :
        ∏ i ∈ s, ((Real.exp (lam * (eval f i / (s.card : ℝ))) +
            Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2) ≤
          ∏ _i ∈ s, subGaussBound ((B / (s.card : ℝ)) ^ 2) lam := by
      classical
      have haux : ∀ t : Finset ι, t ⊆ s →
          ∏ i ∈ t, ((Real.exp (lam * (eval f i / (s.card : ℝ))) +
              Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2) ≤
            ∏ _i ∈ t, subGaussBound ((B / (s.card : ℝ)) ^ 2) lam := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert a t ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_mem : a ∈ s := hsub (Finset.mem_insert_self a t)
          have ht_sub : t ⊆ s := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          have h1 := hterm_le a ha_mem
          have h2 := ih ht_sub
          have hnn1 : 0 ≤ ∏ i ∈ t, ((Real.exp (lam * (eval f i / (s.card : ℝ))) +
              Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2) :=
            Finset.prod_nonneg fun i _ => by
              have hp := add_pos (Real.exp_pos (lam * (eval f i / (s.card : ℝ))))
                (Real.exp_pos (-(lam * (eval f i / (s.card : ℝ)))))
              linarith
          have hnn2 : 0 ≤ subGaussBound ((B / (s.card : ℝ)) ^ 2) lam := (Real.exp_pos _).le
          exact mul_le_mul h1 h2 hnn1 hnn2
      exact haux s (Finset.Subset.refl s)
    have hagg := subGauss_product_sum_bound s
      (fun i => (Real.exp (lam * (eval f i / (s.card : ℝ))) +
        Real.exp (-(lam * (eval f i / (s.card : ℝ))))) / 2)
      (fun _ => (B / (s.card : ℝ)) ^ 2) lam hprod_le
    rw [hRsq_eq] at hagg
    exact le_trans (hfactor f hf lam hlam) hagg
  set q := 2 * Real.log (F.card : ℝ) / (s.card : ℝ)
  have hq_pos : 0 < q := div_pos (by linarith) hcard_s_pos
  set lam := Real.sqrt q * (s.card : ℝ) / B
  have hlam_pos : 0 < lam := div_pos (mul_pos (Real.sqrt_pos.mpr hq_pos) hcard_s_pos) hB
  have hmass := massart_finite_class_mgf_bound S w F hF Z (B ^ 2 / (s.card : ℝ)) lam hw hw_sum
    hlam_pos (fun f hf => hmgf_derived f hf lam hlam_pos)
  have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have h2ne : (2 : ℝ) ≠ 0 := by linarith
  have hq_def : 2 * Real.log (F.card : ℝ) = q * (s.card : ℝ) := by
    dsimp [q]
    rw [div_mul_cancel₀ _ (ne_of_gt hcard_s_pos)]
  have hterm1 : Real.log (F.card : ℝ) / lam = B * Real.sqrt q / 2 := by
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    rw [div_eq_div_iff hlam_ne h2ne]
    dsimp [lam]
    have hmul_b : B * Real.sqrt q * (Real.sqrt q * (s.card : ℝ) / B) =
        Real.sqrt q ^ 2 * (s.card : ℝ) := by
      have hB_ne : B ≠ 0 := ne_of_gt hB
      rw [← mul_div_assoc, div_eq_iff hB_ne]
      ring
    rw [hmul_b, hsq_q, ← hq_def]
    ring
  have hterm2 : lam * (B ^ 2 / (s.card : ℝ)) / 2 = B * Real.sqrt q / 2 := by
    dsimp [lam]
    have hB_ne : B ≠ 0 := ne_of_gt hB
    have hs_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_s_pos
    have hprod_eq : (Real.sqrt q * (s.card : ℝ) / B) * (B ^ 2 / (s.card : ℝ)) = B * Real.sqrt q := by
      have hden : B * (s.card : ℝ) ≠ 0 := mul_ne_zero hB_ne hs_ne
      rw [div_mul_div_comm, div_eq_iff hden]
      ring
    rw [hprod_eq]
  linarith

end SocrateAI.RademacherHoeffdingAndStability
