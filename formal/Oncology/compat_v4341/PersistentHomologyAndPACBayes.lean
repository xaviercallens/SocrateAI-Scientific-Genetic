import Mathlib

/-!
# SocrateAI Module #39: Discrete KL Divergence, Donsker-Varadhan PAC-Bayes,
# Persistence Bijection Matching & Persistent Entropy

Standalone Lean 4 formalization over `ℝ`, `Finset`, `Fintype`, and `Equiv.Perm`
importing Mathlib only. Makes no empirical, biological, or clinical claims.

## Structure
- **Group 1 (Theorems 1–13): Discrete KL Divergence, Shannon Entropy, Log-Sum Inequality,
  Jensen-Shannon Divergence & Donsker-Varadhan PAC-Bayes Variational Theory.**
  Defines `discKL`, `shannonH`, `jsDiv`, and `gibbsZ`; proves Gibbs' inequality, exact
  equality characterization on strictly positive supports, Shannon maximum-entropy identity
  and bound, 2-bin and general finite-set Log-Sum inequalities, Jensen-Shannon symmetry,
  nonnegativity, and `Real.log 2` upper bound, the Donsker-Varadhan change-of-measure
  inequality, exact attainment by the Gibbs-tilted posterior, and temperature-scaled
  PAC-Bayes linear expectation bounds.
- **Group 2 (Theorems 14–17): Finite-Bijection Persistence Matching & Persistent Entropy.**
  Defines `PersFeature`, `persLen`, `persCost`, `permMatchCost`, `persWeight`, and
  `persEntropy`; proves bijection-matching inverse symmetry, permutation-composition
  triangle inequality, bijection-matched total-persistence stability, and persistent
  entropy nonnegativity.
- **Group 3 (Theorems 18–20): Cross-Group Bridges (Persistence Diagrams <-> KL / PAC-Bayes).**
  Proves (18) the exact equality characterization of maximum persistent entropy via
  KL divergence to the uniform distribution, (19) the two-sided temperature-scaled
  PAC-Bayes stability bound for posterior expected persistence lifetimes, and (20) the
  disjoint-subdiagram coarse-graining KL data-processing contraction for normalized
  persistence-lifetime distributions.
-/

namespace SocrateAI.PersistentHomologyAndPACBayes

open scoped BigOperators

/-! ## Group 1: Discrete KL Divergence, Shannon Entropy, Log-Sum, Jensen-Shannon & PAC-Bayes -/

/-- Discrete Kullback-Leibler divergence `∑ i ∈ s, P i * log (P i / Q i)` over a finite set `s`. -/
noncomputable def discKL {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, P i * Real.log (P i / Q i)

/-- Discrete Shannon entropy `-∑ i ∈ s, P i * log (P i)` over a finite set `s`. -/
noncomputable def shannonH {ι : Type*} (s : Finset ι) (P : ι → ℝ) : ℝ :=
  -(∑ i ∈ s, P i * Real.log (P i))

/-- Discrete Jensen-Shannon divergence with midpoint mixture `M i = (P i + Q i) / 2`. -/
noncomputable def jsDiv {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  (discKL s P (fun i => (P i + Q i) / 2) + discKL s Q (fun i => (P i + Q i) / 2)) / 2

/-- Discrete exponential moment (Gibbs partition function) `∑ i ∈ s, Q i * exp (f i)`. -/
noncomputable def gibbsZ {ι : Type*} (s : Finset ι) (Q f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Q i * Real.exp (f i)

/-- 1. Self-divergence identity: `discKL s P P = 0` on strictly positive weights. -/
theorem discKL_self_eq_zero {ι : Type*} (s : Finset ι) (P : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) :
    discKL s P P = 0 := by
  unfold discKL
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [div_self (ne_of_gt (hP i hi)), Real.log_one, mul_zero]

/-- 2. Gibbs' inequality: for normalized strictly positive distributions `P, Q` on `s`,
    `0 ≤ discKL s P Q`. -/
theorem gibbs_inequality_discKL_nonneg {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    0 ≤ discKL s P Q := by
  unfold discKL
  have hterm : ∀ i ∈ s, P i - Q i ≤ P i * Real.log (P i / Q i) := by
    intro i hi
    have hpi : 0 < P i := hP i hi
    have hqi : 0 < Q i := hQ i hi
    have hlog : Real.log (Q i / P i) ≤ Q i / P i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqi hpi)
    have hmul : P i * Real.log (Q i / P i) ≤ P i * (Q i / P i - 1) :=
      mul_le_mul_of_nonneg_left hlog hpi.le
    have hneg : Real.log (Q i / P i) = -Real.log (P i / Q i) := by
      rw [← Real.log_inv, inv_div]
    have hsimp : P i * (Q i / P i - 1) = Q i - P i := by
      field_simp [ne_of_gt hpi]
    rw [hneg, hsimp] at hmul
    linarith
  have hsum : ∑ i ∈ s, (P i - Q i) ≤ ∑ i ∈ s, P i * Real.log (P i / Q i) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hsumP, hsumQ, sub_self] at hsum
  exact hsum

/-- 3. Exact equality characterization of Gibbs' inequality: under normalized strictly
    positive distributions `P, Q` on `s`, `discKL s P Q = 0 ↔ ∀ i ∈ s, P i = Q i`. -/
theorem discKL_eq_zero_iff_eq_on_support {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    discKL s P Q = 0 ↔ ∀ i ∈ s, P i = Q i := by
  constructor
  · intro hzero i hi
    have hgap_nonneg : ∀ j ∈ s, 0 ≤ P j * Real.log (P j / Q j) - (P j - Q j) := by
      intro j hj
      have hpj : 0 < P j := hP j hj
      have hqj : 0 < Q j := hQ j hj
      have hlog : Real.log (Q j / P j) ≤ Q j / P j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqj hpj)
      have hmul : P j * Real.log (Q j / P j) ≤ P j * (Q j / P j - 1) :=
        mul_le_mul_of_nonneg_left hlog hpj.le
      have hneg : Real.log (Q j / P j) = -Real.log (P j / Q j) := by
        rw [← Real.log_inv, inv_div]
      have hsimp : P j * (Q j / P j - 1) = Q j - P j := by
        field_simp [ne_of_gt hpj]
      rw [hneg, hsimp] at hmul
      linarith
    have hsum_zero : ∑ j ∈ s, (P j * Real.log (P j / Q j) - (P j - Q j)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumP, hsumQ, sub_self, sub_zero]
      exact hzero
    have hterm_zero : P i * Real.log (P i / Q i) - (P i - Q i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hsum_zero i hi
    by_contra hne
    have hpi : 0 < P i := hP i hi
    have hqi : 0 < Q i := hQ i hi
    have hratio_ne : Q i / P i ≠ 1 := by
      intro h1
      apply hne
      have h2 : Q i = P i := (div_eq_one_iff_eq (ne_of_gt hpi)).mp h1
      exact h2.symm
    have hstrict : Real.log (Q i / P i) < Q i / P i - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hqi hpi) hratio_ne
    have hmul : P i * Real.log (Q i / P i) < P i * (Q i / P i - 1) :=
      mul_lt_mul_of_pos_left hstrict hpi
    have hneg : Real.log (Q i / P i) = -Real.log (P i / Q i) := by
      rw [← Real.log_inv, inv_div]
    have hsimp : P i * (Q i / P i - 1) = Q i - P i := by
      field_simp [ne_of_gt hpi]
    rw [hneg, hsimp] at hmul
    linarith
  · intro heq
    unfold discKL
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [heq i hi, div_self (ne_of_gt (hQ i hi)), Real.log_one, mul_zero]

/-- 4. Exact Shannon maximum-entropy decomposition identity: for normalized positive `P`
    on nonempty `s`, `shannonH s P = log |s| - discKL s P (fun _ => 1 / |s|)`. -/
theorem shannonH_eq_log_card_sub_kl_uniform {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P : ι → ℝ) (hP : ∀ i ∈ s, 0 < P i) (hsumP : ∑ i ∈ s, P i = 1) :
    shannonH s P = Real.log (s.card : ℝ) - discKL s P (fun _ => 1 / (s.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  unfold shannonH discKL
  have hterm : ∀ i ∈ s,
      P i * Real.log (P i / (1 / (s.card : ℝ))) =
        P i * Real.log (P i) + P i * Real.log (s.card : ℝ) := by
    intro i hi
    have hpi : 0 < P i := hP i hi
    have hdiv : P i / (1 / (s.card : ℝ)) = P i * (s.card : ℝ) := by
      field_simp [ne_of_gt hcard_pos]
    rw [hdiv, Real.log_mul (ne_of_gt hpi) (ne_of_gt hcard_pos)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsumP, one_mul]
  ring

/-- 5. Maximum Shannon entropy bound: `shannonH s P ≤ Real.log (s.card : ℝ)`. -/
theorem shannonH_le_log_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P : ι → ℝ) (hP : ∀ i ∈ s, 0 < P i) (hsumP : ∑ i ∈ s, P i = 1) :
    shannonH s P ≤ Real.log (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hU_pos : ∀ i ∈ s, 0 < (1 / (s.card : ℝ)) := fun _ _ => div_pos one_pos hcard_pos
  have hU_sum : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
  have hkl := gibbs_inequality_discKL_nonneg s P (fun _ => 1 / (s.card : ℝ)) hP hU_pos hsumP hU_sum
  rw [shannonH_eq_log_card_sub_kl_uniform s hs P hP hsumP]
  linarith

/-- 6. Two-bin Log-Sum Inequality (coarse-graining data-processing step): for positive
    `a₁, a₂, b₁, b₂`, `(a₁ + a₂) * log ((a₁ + a₂) / (b₁ + b₂)) ≤ a₁ * log (a₁ / b₁) + a₂ * log (a₂ / b₂)`. -/
theorem kl_two_bin_log_sum_ineq {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
  have hA : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  have hB : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  have h1 : Real.log ((b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂))) ≤
      (b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (mul_pos hb₁ hA) (mul_pos ha₁ hB))
  have h2 : Real.log ((b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂))) ≤
      (b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (mul_pos hb₂ hA) (mul_pos ha₂ hB))
  have hm1 : a₁ * Real.log ((b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂))) ≤
      a₁ * ((b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂)) - 1) :=
    mul_le_mul_of_nonneg_left h1 ha₁.le
  have hm2 : a₂ * Real.log ((b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂))) ≤
      a₂ * ((b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂)) - 1) :=
    mul_le_mul_of_nonneg_left h2 ha₂.le
  have hlog1 : Real.log ((b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂))) =
      Real.log ((a₁ + a₂) / (b₁ + b₂)) - Real.log (a₁ / b₁) := by
    have heq : (b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂)) = ((a₁ + a₂) / (b₁ + b₂)) / (a₁ / b₁) := by
      field_simp [ne_of_gt ha₁, ne_of_gt hb₁, ne_of_gt hB]
    rw [heq, Real.log_div (ne_of_gt (div_pos hA hB)) (ne_of_gt (div_pos ha₁ hb₁))]
  have hlog2 : Real.log ((b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂))) =
      Real.log ((a₁ + a₂) / (b₁ + b₂)) - Real.log (a₂ / b₂) := by
    have heq : (b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂)) = ((a₁ + a₂) / (b₁ + b₂)) / (a₂ / b₂) := by
      field_simp [ne_of_gt ha₂, ne_of_gt hb₂, ne_of_gt hB]
    rw [heq, Real.log_div (ne_of_gt (div_pos hA hB)) (ne_of_gt (div_pos ha₂ hb₂))]
  have hrhs : a₁ * ((b₁ * (a₁ + a₂)) / (a₁ * (b₁ + b₂)) - 1) +
      a₂ * ((b₂ * (a₁ + a₂)) / (a₂ * (b₁ + b₂)) - 1) = 0 := by
    field_simp [ne_of_gt ha₁, ne_of_gt ha₂, ne_of_gt hB]
    ring
  rw [hlog1] at hm1
  rw [hlog2] at hm2
  linarith

/-- 7. General Finite-Set Log-Sum Inequality: for any nonempty `s` and strictly positive
    `a, b : ι → ℝ`, `(∑ a) * log ((∑ a) / (∑ b)) ≤ ∑ a_i * log (a_i / b_i)`. -/
theorem kl_finset_log_sum_ineq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 < A := Finset.sum_pos ha hs
  have hB : 0 < B := Finset.sum_pos hb hs
  have hP_pos : ∀ i ∈ s, 0 < a i / A := fun i hi => div_pos (ha i hi) hA
  have hQ_pos : ∀ i ∈ s, 0 < b i / B := fun i hi => div_pos (hb i hi) hB
  have hP_sum : ∑ i ∈ s, a i / A = 1 := by
    rw [← Finset.sum_div, div_self (ne_of_gt hA)]
  have hQ_sum : ∑ i ∈ s, b i / B = 1 := by
    rw [← Finset.sum_div, div_self (ne_of_gt hB)]
  have hkl := gibbs_inequality_discKL_nonneg s (fun i => a i / A) (fun i => b i / B)
    hP_pos hQ_pos hP_sum hQ_sum
  unfold discKL at hkl
  have hmul : 0 ≤ A * ∑ i ∈ s, (a i / A) * Real.log ((a i / A) / (b i / B)) :=
    mul_nonneg hA.le hkl
  rw [Finset.mul_sum] at hmul
  have hrewrite : ∀ i ∈ s,
      A * ((a i / A) * Real.log ((a i / A) / (b i / B))) =
        a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
    intro i hi
    have hdiv : (a i / A) / (b i / B) = (a i / b i) / (A / B) := by
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt (hb i hi)]
    rw [hdiv, Real.log_div (ne_of_gt (div_pos (ha i hi) (hb i hi))) (ne_of_gt (div_pos hA hB))]
    field_simp [ne_of_gt hA]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, ← Finset.sum_mul] at hmul
  linarith

/-- 8. Jensen-Shannon divergence symmetry and nonnegativity on normalized positive weights. -/
theorem jsDiv_symm_and_nonneg {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    jsDiv s P Q = jsDiv s Q P ∧ 0 ≤ jsDiv s P Q := by
  have hM_pos : ∀ i ∈ s, 0 < (P i + Q i) / 2 := fun i hi =>
    div_pos (add_pos (hP i hi) (hQ i hi)) two_pos
  have hM_sum : ∑ i ∈ s, (P i + Q i) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsumP, hsumQ]
    ring
  have h1 := gibbs_inequality_discKL_nonneg s P (fun i => (P i + Q i) / 2) hP hM_pos hsumP hM_sum
  have h2 := gibbs_inequality_discKL_nonneg s Q (fun i => (P i + Q i) / 2) hQ hM_pos hsumQ hM_sum
  constructor
  · unfold jsDiv discKL
    have hcomm : ∀ i ∈ s, (P i + Q i) / 2 = (Q i + P i) / 2 := fun _ _ => by ring
    have hc1 : ∑ i ∈ s, P i * Real.log (P i / ((P i + Q i) / 2)) =
        ∑ i ∈ s, P i * Real.log (P i / ((Q i + P i) / 2)) :=
      Finset.sum_congr rfl (fun i hi => by rw [hcomm i hi])
    have hc2 : ∑ i ∈ s, Q i * Real.log (Q i / ((P i + Q i) / 2)) =
        ∑ i ∈ s, Q i * Real.log (Q i / ((Q i + P i) / 2)) :=
      Finset.sum_congr rfl (fun i hi => by rw [hcomm i hi])
    rw [hc1, hc2]; ring
  · unfold jsDiv; linarith

/-- 9. Lin's boundedness theorem for Jensen-Shannon divergence: for any normalized
    strictly positive distributions `P, Q`, `jsDiv s P Q ≤ Real.log 2`. -/
theorem jsDiv_le_log_two {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    jsDiv s P Q ≤ Real.log 2 := by
  unfold jsDiv discKL
  have hboundP : ∀ i ∈ s, P i * Real.log (P i / ((P i + Q i) / 2)) ≤ P i * Real.log 2 := by
    intro i hi
    have hpi : 0 < P i := hP i hi
    have hqi : 0 < Q i := hQ i hi
    have hmp : 0 < (P i + Q i) / 2 := div_pos (add_pos hpi hqi) two_pos
    have hle : P i / ((P i + Q i) / 2) ≤ 2 := by
      rw [div_le_iff₀ hmp]
      linarith
    have hlog : Real.log (P i / ((P i + Q i) / 2)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos hpi hmp) hle
    exact mul_le_mul_of_nonneg_left hlog hpi.le
  have hboundQ : ∀ i ∈ s, Q i * Real.log (Q i / ((P i + Q i) / 2)) ≤ Q i * Real.log 2 := by
    intro i hi
    have hpi : 0 < P i := hP i hi
    have hqi : 0 < Q i := hQ i hi
    have hmp : 0 < (P i + Q i) / 2 := div_pos (add_pos hpi hqi) two_pos
    have hle : Q i / ((P i + Q i) / 2) ≤ 2 := by
      rw [div_le_iff₀ hmp]
      linarith
    have hlog : Real.log (Q i / ((P i + Q i) / 2)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos hqi hmp) hle
    exact mul_le_mul_of_nonneg_left hlog hqi.le
  have hsP : ∑ i ∈ s, P i * Real.log (P i / ((P i + Q i) / 2)) ≤ Real.log 2 := by
    calc ∑ i ∈ s, P i * Real.log (P i / ((P i + Q i) / 2))
        ≤ ∑ i ∈ s, P i * Real.log 2 := Finset.sum_le_sum hboundP
      _ = (∑ i ∈ s, P i) * Real.log 2 := (Finset.sum_mul _ _ _).symm
      _ = Real.log 2 := by rw [hsumP, one_mul]
  have hsQ : ∑ i ∈ s, Q i * Real.log (Q i / ((P i + Q i) / 2)) ≤ Real.log 2 := by
    calc ∑ i ∈ s, Q i * Real.log (Q i / ((P i + Q i) / 2))
        ≤ ∑ i ∈ s, Q i * Real.log 2 := Finset.sum_le_sum hboundQ
      _ = (∑ i ∈ s, Q i) * Real.log 2 := (Finset.sum_mul _ _ _).symm
      _ = Real.log 2 := by rw [hsumQ, one_mul]
  dsimp only
  linarith

/-- 10. Strict positivity of the Gibbs partition function `gibbsZ s Q f`. -/
theorem gibbsZ_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Q f : ι → ℝ) (hQ : ∀ i ∈ s, 0 < Q i) :
    0 < gibbsZ s Q f := by
  unfold gibbsZ
  exact Finset.sum_pos (fun i hi => mul_pos (hQ i hi) (Real.exp_pos (f i))) hs

/-- 11. Discrete Donsker-Varadhan / PAC-Bayes Change-of-Measure Variational Inequality:
    for normalized positive `P, Q` on nonempty `s` and any real-valued `f`,
    `∑ i ∈ s, P i * f i - discKL s P Q ≤ Real.log (gibbsZ s Q f)`. -/
theorem donsker_varadhan_variational_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P Q f : ι → ℝ) (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) :
    ∑ i ∈ s, P i * f i - discKL s P Q ≤ Real.log (gibbsZ s Q f) := by
  set Z := gibbsZ s Q f
  have hZ : 0 < Z := gibbsZ_pos s hs Q f hQ
  set Qtil : ι → ℝ := fun i => Q i * Real.exp (f i) / Z
  have hQtil_pos : ∀ i ∈ s, 0 < Qtil i := fun i hi =>
    div_pos (mul_pos (hQ i hi) (Real.exp_pos (f i))) hZ
  have hQtil_sum : ∑ i ∈ s, Qtil i = 1 := by
    show ∑ i ∈ s, Q i * Real.exp (f i) / Z = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  have hkl_nonneg : 0 ≤ discKL s P Qtil :=
    gibbs_inequality_discKL_nonneg s P Qtil hP hQtil_pos hsumP hQtil_sum
  have hdecomp : discKL s P Qtil = discKL s P Q - ∑ i ∈ s, P i * f i + Real.log Z := by
    unfold discKL
    have hterm : ∀ i ∈ s,
        P i * Real.log (P i / Qtil i) =
          P i * Real.log (P i / Q i) - P i * f i + P i * Real.log Z := by
      intro i hi
      have hpi : 0 < P i := hP i hi
      have hqi : 0 < Q i := hQ i hi
      have hexp : 0 < Real.exp (f i) := Real.exp_pos (f i)
      have hquot : P i / Qtil i = (P i / Q i) * Z / Real.exp (f i) := by
        show P i / (Q i * Real.exp (f i) / Z) = (P i / Q i) * Z / Real.exp (f i)
        field_simp [ne_of_gt hqi, ne_of_gt hexp, ne_of_gt hZ]
      rw [hquot,
          Real.log_div (ne_of_gt (mul_pos (div_pos hpi hqi) hZ)) (ne_of_gt hexp),
          Real.log_mul (ne_of_gt (div_pos hpi hqi)) (ne_of_gt hZ),
          Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsumP, one_mul]
  linarith

/-- 12. Exact attainment of the Donsker-Varadhan variational bound by the Gibbs-tilted
    posterior `P i = Q i * exp (f i) / gibbsZ s Q f`. -/
theorem donsker_varadhan_attained_by_gibbs {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Q f : ι → ℝ) (hQ : ∀ i ∈ s, 0 < Q i) :
    let Z := gibbsZ s Q f
    let P := fun i => Q i * Real.exp (f i) / Z
    ∑ i ∈ s, P i * f i - discKL s P Q = Real.log Z := by
  intro Z P
  have hZ : 0 < Z := gibbsZ_pos s hs Q f hQ
  have hsumP : ∑ i ∈ s, P i = 1 := by
    show ∑ i ∈ s, Q i * Real.exp (f i) / Z = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  unfold discKL
  have hterm : ∀ i ∈ s, P i * Real.log (P i / Q i) = P i * f i - P i * Real.log Z := by
    intro i hi
    have hqi : 0 < Q i := hQ i hi
    have hexp : 0 < Real.exp (f i) := Real.exp_pos (f i)
    have hdiv : P i / Q i = Real.exp (f i) / Z := by
      show (Q i * Real.exp (f i) / Z) / Q i = Real.exp (f i) / Z
      field_simp [ne_of_gt hqi, ne_of_gt hZ]
    rw [hdiv, Real.log_div (ne_of_gt hexp) (ne_of_gt hZ), Real.log_exp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumP, one_mul]
  ring

/-- 13. Temperature-scaled PAC-Bayes linear expectation bound: for any `λ > 0`,
    `∑ i ∈ s, P i * f i ≤ (discKL s P Q + Real.log (gibbsZ s Q (fun i => λ * f i))) / λ`. -/
theorem pacbayes_scaled_linear_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P Q f : ι → ℝ) (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) {lam : ℝ} (hlam : 0 < lam) :
    ∑ i ∈ s, P i * f i ≤
      (discKL s P Q + Real.log (gibbsZ s Q (fun i => lam * f i))) / lam := by
  have hdv := donsker_varadhan_variational_bound s hs P Q (fun i => lam * f i) hP hQ hsumP
  have hscale : ∑ i ∈ s, P i * (lam * f i) = lam * ∑ i ∈ s, P i * f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hscale] at hdv
  rw [le_div_iff₀ hlam]
  linarith

/-! ## Group 2: Finite-Bijection Persistence Matching & Persistent Entropy -/

/-- A persistence diagram feature `(birth, death)` with `birth ≤ death`. -/
structure PersFeature where
  birth : ℝ
  death : ℝ
  valid : birth ≤ death

/-- Lifetime (persistence) `death - birth` of a persistence diagram feature. -/
def persLen (p : PersFeature) : ℝ :=
  p.death - p.birth

/-- Pointwise `ℓ∞` transport cost between two persistence features in the birth-death plane. -/
def persCost (p q : PersFeature) : ℝ :=
  max |p.birth - q.birth| |p.death - q.death|

/-- Finite-bijection `ℓ1`-matching cost `∑ i, persCost (D₁ i) (D₂ (σ i))` over `Equiv.Perm ι`. -/
def permMatchCost {ι : Type*} [Fintype ι] (D₁ D₂ : ι → PersFeature) (σ : Equiv.Perm ι) : ℝ :=
  ∑ i, persCost (D₁ i) (D₂ (σ i))

/-- Normalized persistence-lifetime weight `persLen (D i) / ∑ j ∈ s, persLen (D j)`. -/
noncomputable def persWeight {ι : Type*} (s : Finset ι) (D : ι → PersFeature) (i : ι) : ℝ :=
  persLen (D i) / (∑ j ∈ s, persLen (D j))

/-- Persistent entropy (Chintakunta / Rucco / Atienza): Shannon entropy of the normalized
    persistence-lifetime distribution over `s`. -/
noncomputable def persEntropy {ι : Type*} (s : Finset ι) (D : ι → PersFeature) : ℝ :=
  shannonH s (persWeight s D)

/-- 14. Bijection-matching inverse symmetry: `permMatchCost D₂ D₁ σ.symm = permMatchCost D₁ D₂ σ`. -/
theorem permMatchCost_inv_eq {ι : Type*} [Fintype ι]
    (D₁ D₂ : ι → PersFeature) (σ : Equiv.Perm ι) :
    permMatchCost D₂ D₁ σ.symm = permMatchCost D₁ D₂ σ := by
  unfold permMatchCost
  have hsym : ∀ i : ι, persCost (D₂ (σ i)) (D₁ (σ.symm (σ i))) = persCost (D₁ i) (D₂ (σ i)) := by
    intro i
    simp only [Equiv.symm_apply_apply, persCost, abs_sub_comm]
  calc ∑ j, persCost (D₂ j) (D₁ (σ.symm j))
      = ∑ i, persCost (D₂ (σ i)) (D₁ (σ.symm (σ i))) :=
        (Equiv.sum_comp σ (fun j => persCost (D₂ j) (D₁ (σ.symm j)))).symm
    _ = ∑ i, persCost (D₁ i) (D₂ (σ i)) :=
        Finset.sum_congr rfl (fun i _ => hsym i)

/-- 15. Permutation-composition triangle inequality for bijection matching cost:
    `permMatchCost D₁ D₃ (σ.trans τ) ≤ permMatchCost D₁ D₂ σ + permMatchCost D₂ D₃ τ`. -/
theorem permMatchCost_comp_triangle {ι : Type*} [Fintype ι]
    (D₁ D₂ D₃ : ι → PersFeature) (σ τ : Equiv.Perm ι) :
    permMatchCost D₁ D₃ (σ.trans τ) ≤ permMatchCost D₁ D₂ σ + permMatchCost D₂ D₃ τ := by
  unfold permMatchCost
  have hreindex : ∑ i, persCost (D₂ (σ i)) (D₃ (τ (σ i))) =
      ∑ j, persCost (D₂ j) (D₃ (τ j)) :=
    Equiv.sum_comp σ (fun j => persCost (D₂ j) (D₃ (τ j)))
  rw [← hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Equiv.trans_apply, persCost]
  have hb : |(D₁ i).birth - (D₃ (τ (σ i))).birth| ≤
      |(D₁ i).birth - (D₂ (σ i)).birth| + |(D₂ (σ i)).birth - (D₃ (τ (σ i))).birth| := by
    have h := abs_add_le ((D₁ i).birth - (D₂ (σ i)).birth)
                         ((D₂ (σ i)).birth - (D₃ (τ (σ i))).birth)
    simpa [sub_add_sub_cancel] using h
  have hd : |(D₁ i).death - (D₃ (τ (σ i))).death| ≤
      |(D₁ i).death - (D₂ (σ i)).death| + |(D₂ (σ i)).death - (D₃ (τ (σ i))).death| := by
    have h := abs_add_le ((D₁ i).death - (D₂ (σ i)).death)
                         ((D₂ (σ i)).death - (D₃ (τ (σ i))).death)
    simpa [sub_add_sub_cancel] using h
  exact max_le
    (le_trans hb (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans hd (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- 16. Bijection-matched total-persistence stability: for any finite bijection `σ : Equiv.Perm ι`,
    `|(∑ i, persLen (D₁ i)) - (∑ i, persLen (D₂ i))| ≤ 2 * permMatchCost D₁ D₂ σ`. -/
theorem totalPersLen_perm_matching_stability {ι : Type*} [Fintype ι]
    (D₁ D₂ : ι → PersFeature) (σ : Equiv.Perm ι) :
    |(∑ i, persLen (D₁ i)) - (∑ i, persLen (D₂ i))| ≤ 2 * permMatchCost D₁ D₂ σ := by
  unfold permMatchCost
  have hreindex : ∑ i, persLen (D₂ i) = ∑ i, persLen (D₂ (σ i)) :=
    (Equiv.sum_comp σ (fun j => persLen (D₂ j))).symm
  rw [hreindex, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ i, (persLen (D₁ i) - persLen (D₂ (σ i)))|
      ≤ ∑ i, |persLen (D₁ i) - persLen (D₂ (σ i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * persCost (D₁ i) (D₂ (σ i)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        unfold persLen persCost
        have heq : ((D₁ i).death - (D₁ i).birth) - ((D₂ (σ i)).death - (D₂ (σ i)).birth) =
            ((D₁ i).death - (D₂ (σ i)).death) + ((D₂ (σ i)).birth - (D₁ i).birth) := by ring
        rw [heq]
        have h1 : |((D₁ i).death - (D₂ (σ i)).death) + ((D₂ (σ i)).birth - (D₁ i).birth)| ≤
            |(D₁ i).death - (D₂ (σ i)).death| + |(D₂ (σ i)).birth - (D₁ i).birth| :=
          abs_add_le _ _
        rw [abs_sub_comm (D₂ (σ i)).birth (D₁ i).birth] at h1
        have hbm : |(D₁ i).birth - (D₂ (σ i)).birth| ≤
            max |(D₁ i).birth - (D₂ (σ i)).birth| |(D₁ i).death - (D₂ (σ i)).death| :=
          le_max_left _ _
        have hdm : |(D₁ i).death - (D₂ (σ i)).death| ≤
            max |(D₁ i).birth - (D₂ (σ i)).birth| |(D₁ i).death - (D₂ (σ i)).death| :=
          le_max_right _ _
        linarith

/-- 17. Nonnegativity of persistent entropy for any nonempty diagram of positive-lifetime features. -/
theorem persEntropy_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (D : ι → PersFeature) (hL : ∀ i ∈ s, 0 < persLen (D i)) :
    0 ≤ persEntropy s D := by
  unfold persEntropy shannonH persWeight
  set Ltot := ∑ j ∈ s, persLen (D j)
  have hLtot : 0 < Ltot := Finset.sum_pos hL hs
  have hnonpos : ∑ i ∈ s, (persLen (D i) / Ltot) * Real.log (persLen (D i) / Ltot) ≤ 0 := by
    refine Finset.sum_nonpos (fun i hi => ?_)
    have hli : 0 < persLen (D i) := hL i hi
    have hle_tot : persLen (D i) ≤ Ltot :=
      Finset.single_le_sum (fun j hj => (hL j hj).le) hi
    have hwi_pos : 0 < persLen (D i) / Ltot := div_pos hli hLtot
    have hwi_le_one : persLen (D i) / Ltot ≤ 1 := (div_le_one hLtot).mpr hle_tot
    have hlog_nonpos : Real.log (persLen (D i) / Ltot) ≤ 0 :=
      Real.log_nonpos hwi_pos.le hwi_le_one
    exact mul_nonpos_of_nonneg_of_nonpos hwi_pos.le hlog_nonpos
  linarith

/-! ## Group 3: Cross-Group Bridges (Persistence Diagrams <-> KL Divergence & PAC-Bayes) -/

/-- 18. Cross-Group Bridge 1 (Group 2 <-> Group 1): Persistent entropy equals its maximum
    `Real.log (s.card : ℝ)` if and only if all diagram features share identical lifetime. -/
theorem persEntropy_eq_log_card_iff_equal_lifetimes {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (D : ι → PersFeature) (hL : ∀ i ∈ s, 0 < persLen (D i)) :
    persEntropy s D = Real.log (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, persLen (D i) = persLen (D j) := by
  set Ltot := ∑ j ∈ s, persLen (D j)
  have hLtot : 0 < Ltot := Finset.sum_pos hL hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hW_pos : ∀ i ∈ s, 0 < persWeight s D i := fun i hi => div_pos (hL i hi) hLtot
  have hW_sum : ∑ i ∈ s, persWeight s D i = 1 := by
    unfold persWeight
    rw [← Finset.sum_div, div_self (ne_of_gt hLtot)]
  have hU_pos : ∀ i ∈ s, 0 < (1 / (s.card : ℝ)) := fun _ _ => div_pos one_pos hcard_pos
  have hU_sum : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
  have hdecomp : persEntropy s D =
      Real.log (s.card : ℝ) - discKL s (persWeight s D) (fun _ => 1 / (s.card : ℝ)) :=
    shannonH_eq_log_card_sub_kl_uniform s hs (persWeight s D) hW_pos hW_sum
  constructor
  · intro hmax i hi j hj
    have hkl0 : discKL s (persWeight s D) (fun _ => 1 / (s.card : ℝ)) = 0 := by linarith
    have heqU := (discKL_eq_zero_iff_eq_on_support s (persWeight s D)
      (fun _ => 1 / (s.card : ℝ)) hW_pos hU_pos hW_sum hU_sum).mp hkl0
    have hwi : persLen (D i) / Ltot = 1 / (s.card : ℝ) := heqU i hi
    have hwj : persLen (D j) / Ltot = 1 / (s.card : ℝ) := heqU j hj
    have hdiv_eq : persLen (D i) / Ltot = persLen (D j) / Ltot := by rw [hwi, hwj]
    simpa [div_mul_cancel₀ _ (ne_of_gt hLtot)] using congrArg (· * Ltot) hdiv_eq
  · intro hall
    rcases hs with ⟨i₀, hi₀⟩
    have htot_eq : Ltot = (s.card : ℝ) * persLen (D i₀) := by
      calc Ltot = ∑ j ∈ s, persLen (D j) := rfl
        _ = ∑ _j ∈ s, persLen (D i₀) := Finset.sum_congr rfl (fun j hj => hall j hj i₀ hi₀)
        _ = (s.card : ℝ) * persLen (D i₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hWU : ∀ i ∈ s, persWeight s D i = 1 / (s.card : ℝ) := by
      intro i hi
      change persLen (D i) / Ltot = 1 / (s.card : ℝ)
      rw [hall i hi i₀ hi₀, htot_eq]
      field_simp [ne_of_gt (hL i₀ hi₀), ne_of_gt hcard_pos]
    have hkl0 : discKL s (persWeight s D) (fun _ => 1 / (s.card : ℝ)) = 0 :=
      (discKL_eq_zero_iff_eq_on_support s (persWeight s D)
        (fun _ => 1 / (s.card : ℝ)) hW_pos hU_pos hW_sum hU_sum).mpr hWU
    linarith

/-- 19. Cross-Group Bridge 2 (Group 1 <-> Group 2): Two-sided temperature-scaled PAC-Bayes
    stability bound for the posterior expected persistence lifetime shift between diagrams
    `D₁` and `D₂`. -/
theorem pacbayes_abs_persistence_lifetime_shift_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P Q : ι → ℝ) (D₁ D₂ : ι → PersFeature)
    (hP : ∀ i ∈ s, 0 < P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) {lam : ℝ} (hlam : 0 < lam) :
    |∑ i ∈ s, P i * persLen (D₁ i) - ∑ i ∈ s, P i * persLen (D₂ i)| ≤
      (discKL s P Q + Real.log (gibbsZ s Q (fun i => lam * (2 * persCost (D₁ i) (D₂ i))))) / lam := by
  have hsub : ∑ i ∈ s, P i * persLen (D₁ i) - ∑ i ∈ s, P i * persLen (D₂ i) =
      ∑ i ∈ s, P i * (persLen (D₁ i) - persLen (D₂ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsub]
  have habs_le : |∑ i ∈ s, P i * (persLen (D₁ i) - persLen (D₂ i))| ≤
      ∑ i ∈ s, P i * (2 * persCost (D₁ i) (D₂ i)) := by
    calc |∑ i ∈ s, P i * (persLen (D₁ i) - persLen (D₂ i))|
        ≤ ∑ i ∈ s, |P i * (persLen (D₁ i) - persLen (D₂ i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, P i * |persLen (D₁ i) - persLen (D₂ i)| := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [abs_mul, abs_of_pos (hP i hi)]
      _ ≤ ∑ i ∈ s, P i * (2 * persCost (D₁ i) (D₂ i)) := by
          refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hP i hi).le)
          unfold persLen persCost
          have heq : ((D₁ i).death - (D₁ i).birth) - ((D₂ i).death - (D₂ i).birth) =
              ((D₁ i).death - (D₂ i).death) + ((D₂ i).birth - (D₁ i).birth) := by ring
          rw [heq]
          have h1 : |((D₁ i).death - (D₂ i).death) + ((D₂ i).birth - (D₁ i).birth)| ≤
              |(D₁ i).death - (D₂ i).death| + |(D₂ i).birth - (D₁ i).birth| :=
            abs_add_le _ _
          rw [abs_sub_comm (D₂ i).birth (D₁ i).birth] at h1
          have hbm : |(D₁ i).birth - (D₂ i).birth| ≤
              max |(D₁ i).birth - (D₂ i).birth| |(D₁ i).death - (D₂ i).death| :=
            le_max_left _ _
          have hdm : |(D₁ i).death - (D₂ i).death| ≤
              max |(D₁ i).birth - (D₂ i).birth| |(D₁ i).death - (D₂ i).death| :=
            le_max_right _ _
          linarith
  have hpb := pacbayes_scaled_linear_bound s hs P Q (fun i => 2 * persCost (D₁ i) (D₂ i))
    hP hQ hsumP hlam
  exact le_trans habs_le hpb

/-- 20. Cross-Group Bridge 3 (Group 1 <-> Group 2): Coarse-graining KL data-processing
    contraction for persistence diagrams partitioned into two disjoint nonempty sub-diagrams
    `s₁, s₂`: the 2-bin KL divergence between sub-diagram total-persistence shares is bounded
    above by the fine-grained feature-level KL divergence `discKL (s₁ ∪ s₂) W₁ W₂`. -/
theorem persWeight_coarse_grain_kl_contraction {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (hdisj : Disjoint s₁ s₂)
    (D₁ D₂ : ι → PersFeature)
    (hL₁ : ∀ i ∈ s₁ ∪ s₂, 0 < persLen (D₁ i))
    (hL₂ : ∀ i ∈ s₁ ∪ s₂, 0 < persLen (D₂ i)) :
    let U := s₁ ∪ s₂
    let W₁ := persWeight U D₁
    let W₂ := persWeight U D₂
    (∑ i ∈ s₁, W₁ i) * Real.log ((∑ i ∈ s₁, W₁ i) / (∑ i ∈ s₁, W₂ i)) +
      (∑ i ∈ s₂, W₁ i) * Real.log ((∑ i ∈ s₂, W₁ i) / (∑ i ∈ s₂, W₂ i)) ≤
      discKL U W₁ W₂ := by
  intro U W₁ W₂
  have hU_ne : U.Nonempty := hs₁.mono Finset.subset_union_left
  have hLtot₁ : 0 < ∑ j ∈ U, persLen (D₁ j) := Finset.sum_pos hL₁ hU_ne
  have hLtot₂ : 0 < ∑ j ∈ U, persLen (D₂ j) := Finset.sum_pos hL₂ hU_ne
  have hW₁_s₁ : ∀ i ∈ s₁, 0 < W₁ i := fun i hi =>
    div_pos (hL₁ i (Finset.mem_union_left s₂ hi)) hLtot₁
  have hW₂_s₁ : ∀ i ∈ s₁, 0 < W₂ i := fun i hi =>
    div_pos (hL₂ i (Finset.mem_union_left s₂ hi)) hLtot₂
  have hW₁_s₂ : ∀ i ∈ s₂, 0 < W₁ i := fun i hi =>
    div_pos (hL₁ i (Finset.mem_union_right s₁ hi)) hLtot₁
  have hW₂_s₂ : ∀ i ∈ s₂, 0 < W₂ i := fun i hi =>
    div_pos (hL₂ i (Finset.mem_union_right s₁ hi)) hLtot₂
  have hls₁ := kl_finset_log_sum_ineq s₁ hs₁ W₁ W₂ hW₁_s₁ hW₂_s₁
  have hls₂ := kl_finset_log_sum_ineq s₂ hs₂ W₁ W₂ hW₁_s₂ hW₂_s₂
  unfold discKL
  have hunion : ∑ i ∈ U, W₁ i * Real.log (W₁ i / W₂ i) =
      (∑ i ∈ s₁, W₁ i * Real.log (W₁ i / W₂ i)) +
        (∑ i ∈ s₂, W₁ i * Real.log (W₁ i / W₂ i)) :=
    Finset.sum_union hdisj
  linarith

end SocrateAI.PersistentHomologyAndPACBayes
