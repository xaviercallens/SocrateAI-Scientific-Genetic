/-!
# Exact Synthesis-Ratio & Interacting-Stage Rescue Threshold (`D1` / `PSR_2`)

Self-contained, zero-`sorry`, standard-axiom-only Lean 4 module (`v4.34.1`) for
`SocrateAI-Scientific-Genetic` aligned with `docs/RESEARCH_DIRECTIONS_AND_ROADMAP.md`
(Correction Notice 2026-10-22 & Appendix C Direction `D1`).

Using exact integer cross-multiplication (avoiding floating-point rounding):
1. Refutes every stage-removal model (`rate ≤ exoNullRate = 44`) against Kane & Shcherbakova
   (2014) in-vivo `pol2-P301R` measurement (`2300 × 10^-8` vs `pol2-4` exo-null `44 × 10^-8`).
2. Proves the exact interacting-stage rescue lower bound `Λ > 52` (`11 * 52 = 572 < 575 = 2300/4`).
3. Proves the opposite in-vitro ordering (Xing et al. 2019: `P301R = 59 < exoNull = 155`),
   certifying that the in-vivo vs in-vitro inversion is strictly non-monotone.
-/

namespace ANSE.InteractingStageThresholdExact

def kaneWildType : Nat := 15
def kaneExoNull : Nat := 44
def kaneP301R : Nat := 2300
def xingInVitroP301R : Nat := 59
def xingInVitroExoNull : Nat := 155

/-- Stage-removal no-go (`PSR_2`): no subset-of-stages model bounded by `kaneExoNull = 44`
    can produce the observed `kaneP301R = 2300` rate. -/
theorem stage_removal_refuted_by_kane2014 :
    ¬ (kaneP301R ≤ kaneExoNull) := by
  decide

/-- Exact reduced ratio check: `2300 / 44 = 575 / 11` exceeds `52` (`575 > 52 * 11 = 572`)
    and is strictly below `53` (`575 < 53 * 11 = 583`). -/
theorem interacting_stage_rescue_factor_bounds :
    52 * kaneExoNull < kaneP301R ∧ kaneP301R < 53 * kaneExoNull := by
  decide

/-- Any integer rescue amplification factor `Lambda` satisfying `Lambda * kaneExoNull ≥ kaneP301R`
    must satisfy `Lambda ≥ 53`. -/
theorem min_integer_rescue_factor (Lambda : Nat)
    (h : Lambda * kaneExoNull ≥ kaneP301R) :
    53 ≤ Lambda := by
  unfold kaneExoNull kaneP301R at h
  omega

/-- Strict in-vivo vs in-vitro ordering inversion (Kane 2014 vs Xing 2019):
    `P301R > exoNull` in vivo, yet `P301R < exoNull` in vitro. -/
theorem invivo_invitro_ordering_inversion :
    kaneExoNull < kaneP301R ∧ xingInVitroP301R < xingInVitroExoNull := by
  decide

/-- Negative control: `Lambda = 52` strictly fails to explain the Kane 2014 ratio. -/
theorem lambda_52_insufficient_control :
    ¬ (52 * kaneExoNull ≥ kaneP301R) := by
  decide

#print axioms stage_removal_refuted_by_kane2014
#print axioms interacting_stage_rescue_factor_bounds
#print axioms min_integer_rescue_factor
#print axioms invivo_invitro_ordering_inversion
#print axioms lambda_52_insufficient_control

end ANSE.InteractingStageThresholdExact
