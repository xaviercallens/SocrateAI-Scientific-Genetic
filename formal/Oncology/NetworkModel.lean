/-
  NetworkModel.lean — elementary properties of the formulas of the network
  model R (callens_maurin/res.py), 2026-11-23.
  Produced by a language model; no human has read these proofs.

  These are properties of formulas, NOT statements about data, patients,
  immune function or any SIR table.

  PROVED HERE (real numbers, elementary):
    1. the factor 1 + Γ(1 − E) is 1 at the immunocompetent reference E = 1
       (R changes nothing there), at least 1 when E ≤ 1 and Γ ≥ 0, and
       strictly decreasing in E when Γ > 0;
    2. a larger margin Γ gives a larger factor for any E < 1;
    3. the sensitivity s = (SIR − 1)/(SIR − E_d) inverts
       SIR = (1 − s·E_d)/(1 − s) (for SIR ≠ E_d and E_d ≠ 1);
    4. with E_d = 0, the margin form with Γ = SIR − 1 equals the exact
       one-organ form (1 − s·E)/(1 − s) with s = 1 − 1/SIR;
    5. in the chain M → R → D, a dual layer with coefficient 0 leaves
       M × R unchanged, and R at E = 1 leaves M unchanged.
  NOT PROVED HERE: that any organ has a given sensitivity, that E can be
  measured, or any biological or clinical claim.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace NetworkModel

/-- R's factor on M's hazard. -/
noncomputable def modifier (Γ E : ℝ) : ℝ := 1 + Γ * (1 - E)

/-- Exact factor for one organ of sensitivity `s`. -/
noncomputable def siteModifier (s E : ℝ) : ℝ := (1 - s * E) / (1 - s)

/-- Sensitivity of an organ from its SIR under the deficit `Ed`. -/
noncomputable def sensitivity (sir Ed : ℝ) : ℝ := (sir - 1) / (sir - Ed)

theorem modifier_at_reference (Γ : ℝ) : modifier Γ 1 = 1 := by
  unfold modifier; ring

theorem modifier_ge_one {Γ E : ℝ} (hΓ : 0 ≤ Γ) (hE : E ≤ 1) : 1 ≤ modifier Γ E := by
  unfold modifier
  have : 0 ≤ Γ * (1 - E) := mul_nonneg hΓ (by linarith)
  linarith

theorem modifier_strictAnti {Γ E₁ E₂ : ℝ} (hΓ : 0 < Γ) (h : E₁ < E₂) :
    modifier Γ E₂ < modifier Γ E₁ := by
  unfold modifier
  have : Γ * (1 - E₂) < Γ * (1 - E₁) := by
    apply mul_lt_mul_of_pos_left _ hΓ; linarith
  linarith

theorem modifier_mono_margin {Γ₁ Γ₂ E : ℝ} (h : Γ₁ < Γ₂) (hE : E < 1) :
    modifier Γ₁ E < modifier Γ₂ E := by
  unfold modifier
  have : Γ₁ * (1 - E) < Γ₂ * (1 - E) := by
    apply mul_lt_mul_of_pos_right h; linarith
  linarith

theorem sensitivity_inverts_sir {sir Ed : ℝ} (h1 : sir - Ed ≠ 0) (h2 : Ed ≠ 1) :
    siteModifier (sensitivity sir Ed) Ed = sir := by
  unfold siteModifier sensitivity
  have h3 : (1 : ℝ) - Ed ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have hden : 1 - (sir - 1) / (sir - Ed) = (1 - Ed) / (sir - Ed) := by
    field_simp; ring
  rw [hden]
  field_simp
  ring

theorem margin_form_eq_site_form {sir E : ℝ} (hs : sir ≠ 0) :
    modifier (sir - 1) E = siteModifier (sensitivity sir 0) E := by
  unfold modifier siteModifier sensitivity
  have hden : 1 - (sir - 1) / (sir - 0) = 1 / sir := by
    field_simp; ring
  rw [hden]
  field_simp
  ring

theorem chain_dual_zero (m Γ E x : ℝ) :
    m * modifier Γ E * Real.exp (0 * x) = m * modifier Γ E := by
  simp

theorem chain_reference (m Γ : ℝ) : m * modifier Γ 1 = m := by
  rw [modifier_at_reference]; ring

end NetworkModel

#print axioms NetworkModel.modifier_at_reference
#print axioms NetworkModel.modifier_ge_one
#print axioms NetworkModel.modifier_strictAnti
#print axioms NetworkModel.modifier_mono_margin
#print axioms NetworkModel.sensitivity_inverts_sir
#print axioms NetworkModel.margin_form_eq_site_form
#print axioms NetworkModel.chain_dual_zero
#print axioms NetworkModel.chain_reference
