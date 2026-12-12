/-
  MethylationSwitch.lean — G3.1, exact bistability witness, 2026-11-17
  (protocol/PREREG-G2.1-G3.1-witness.md). Produced by a language model; no
  human has read these proofs.

  Object: the well-mixed mean field of a three-state CpG methylation model
  (unmethylated u, hemimethylated h = 1 - u - m, methylated m) with
  collaborative reactions, as transcribed in program/MODEL.md. The reduction
  is ours; the transcription is not checked by a human. Constants are chosen
  for exact arithmetic, not for biological realism.

  NOT PROVED HERE: that negative trace and positive determinant of the
  Jacobian imply asymptotic stability (Lyapunov's indirect method, imported
  from the literature); anything about a cell.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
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

/-- The four Jacobian entries are the partial derivatives of F1 and F2. -/
theorem jacobian_is_derivative (k1 k2 k3 k4 a b c d u m : ℝ) :
    HasDerivAt (fun x => F1 k1 k3 a c x m) (J11 k1 k3 a c u m) u ∧
    HasDerivAt (fun y => F1 k1 k3 a c u y) (J12 k3 a c u) m ∧
    HasDerivAt (fun x => F2 k2 k4 b d x m) (J21 k2 b d m) u ∧
    HasDerivAt (fun y => F2 k2 k4 b d u y) (J22 k2 k4 b d u m) m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => k3 + c * x) c u := by
      simpa using ((hasDerivAt_id u).const_mul c).const_add k3
    have h2 : HasDerivAt (fun x : ℝ => 1 - x - m) (-1) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).sub_const m
    have h3 : HasDerivAt (fun x : ℝ => (k1 + a * m) * x) (k1 + a * m) u := by
      simpa using (hasDerivAt_id u).const_mul (k1 + a * m)
    have h := (h1.mul h2).sub h3
    exact h.congr_deriv (by unfold J11; ring)
  · have h1 : HasDerivAt (fun y : ℝ => 1 - u - y) (-1) m := by
      simpa using (hasDerivAt_id m).const_sub (1 - u)
    have h2 : HasDerivAt (fun y : ℝ => (k1 + a * y) * u) (a * u) m := by
      simpa using (((hasDerivAt_id m).const_mul a).const_add k1).mul_const u
    have h := (h1.const_mul (k3 + c * u)).sub h2
    exact h.congr_deriv (by unfold J12; ring)
  · have h1 : HasDerivAt (fun x : ℝ => 1 - x - m) (-1) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).sub_const m
    have h2 : HasDerivAt (fun x : ℝ => (k4 + d * x) * m) (d * m) u := by
      simpa using (((hasDerivAt_id u).const_mul d).const_add k4).mul_const m
    have h := (h1.const_mul (k2 + b * m)).sub h2
    exact h.congr_deriv (by unfold J21; ring)
  · have h1 : HasDerivAt (fun y : ℝ => k2 + b * y) b m := by
      simpa using ((hasDerivAt_id m).const_mul b).const_add k2
    have h2 : HasDerivAt (fun y : ℝ => 1 - u - y) (-1) m := by
      simpa using (hasDerivAt_id m).const_sub (1 - u)
    have h3 : HasDerivAt (fun y : ℝ => (k4 + d * u) * y) (k4 + d * u) m := by
      simpa using (hasDerivAt_id m).const_mul (k4 + d * u)
    have h := (h1.mul h2).sub h3
    exact h.congr_deriv (by unfold J22; ring)

/-! ### The witness: k1 = 5243, k2 = 360, k3 = 2205, k4 = 4014, a = 14210,
b = 11520, c = 8820, d = 8820; P_lo = (1/2, 1/20), P_mid = (3/10, 1/5),
P_hi = (1/10, 1/2). -/

/-- The three points lie in the open simplex; P_lo is hypomethylated, P_hi hypermethylated. -/
theorem witness_in_simplex :
    ((0:ℝ) < 1/2 ∧ (0:ℝ) < 1/20 ∧ (1/2:ℝ) + 1/20 < 1 ∧ (1/20:ℝ) < 1/2) ∧
    ((0:ℝ) < 3/10 ∧ (0:ℝ) < 1/5 ∧ (3/10:ℝ) + 1/5 < 1) ∧
    ((0:ℝ) < 1/10 ∧ (0:ℝ) < 1/2 ∧ (1/10:ℝ) + 1/2 < 1 ∧ (1/10:ℝ) < 1/2) := by
  norm_num

/-- All three points are steady states, exactly. -/
theorem witness_steady :
    F1 5243 2205 14210 8820 (1/2) (1/20) = 0 ∧ F2 360 4014 11520 8820 (1/2) (1/20) = 0 ∧
    F1 5243 2205 14210 8820 (3/10) (1/5) = 0 ∧ F2 360 4014 11520 8820 (3/10) (1/5) = 0 ∧
    F1 5243 2205 14210 8820 (1/10) (1/2) = 0 ∧ F2 360 4014 11520 8820 (1/10) (1/2) = 0 := by
  unfold F1 F2
  norm_num

/-- At P_lo the Jacobian has negative trace and positive determinant. -/
theorem witness_stable_lo :
    J11 5243 2205 14210 8820 (1/2) (1/20) + J22 360 4014 11520 8820 (1/2) (1/20) < 0 ∧
    0 < J11 5243 2205 14210 8820 (1/2) (1/20) * J22 360 4014 11520 8820 (1/2) (1/20)
        - J12 2205 14210 8820 (1/2) * J21 360 11520 8820 (1/20) := by
  unfold J11 J12 J21 J22
  norm_num

/-- At P_hi the Jacobian has negative trace and positive determinant. -/
theorem witness_stable_hi :
    J11 5243 2205 14210 8820 (1/10) (1/2) + J22 360 4014 11520 8820 (1/10) (1/2) < 0 ∧
    0 < J11 5243 2205 14210 8820 (1/10) (1/2) * J22 360 4014 11520 8820 (1/10) (1/2)
        - J12 2205 14210 8820 (1/10) * J21 360 11520 8820 (1/2) := by
  unfold J11 J12 J21 J22
  norm_num

/-- At P_mid the Jacobian has negative determinant: a saddle. -/
theorem witness_saddle_mid :
    J11 5243 2205 14210 8820 (3/10) (1/5) * J22 360 4014 11520 8820 (3/10) (1/5)
        - J12 2205 14210 8820 (3/10) * J21 360 11520 8820 (1/5) < 0 := by
  unfold J11 J12 J21 J22
  norm_num

/-- Without collaboration (a = b = c = d = 0) and with positive standard rates,
there is at most one steady state: no bistability. -/
theorem no_collab_unique (k1 k2 k3 k4 u m u' m' : ℝ)
    (h1 : 0 < k1) (h2 : 0 < k2) (h3 : 0 < k3) (h4 : 0 < k4)
    (e1 : F1 k1 k3 0 0 u m = 0) (e2 : F2 k2 k4 0 0 u m = 0)
    (e1' : F1 k1 k3 0 0 u' m' = 0) (e2' : F2 k2 k4 0 0 u' m' = 0) :
    u = u' ∧ m = m' := by
  unfold F1 at e1 e1'
  unfold F2 at e2 e2'
  have a1 : k1 * (u - u') = -(k3 * ((u - u') + (m - m'))) := by linarith
  have a2 : k4 * (m - m') = -(k2 * ((u - u') + (m - m'))) := by linarith
  have hs : ((u - u') + (m - m')) * (k1 * k4 + k4 * k3 + k1 * k2) = 0 := by
    have b1 : k4 * (k1 * (u - u')) = -(k4 * k3 * ((u - u') + (m - m'))) := by rw [a1]; ring
    have b2 : k1 * (k4 * (m - m')) = -(k1 * k2 * ((u - u') + (m - m'))) := by rw [a2]; ring
    linarith
  have hpos : 0 < k1 * k4 + k4 * k3 + k1 * k2 := by positivity
  have s0 : (u - u') + (m - m') = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  have du : k1 * (u - u') = 0 := by rw [a1, s0]; ring
  have dm : k4 * (m - m') = 0 := by rw [a2, s0]; ring
  have du' : u - u' = 0 := by
    rcases mul_eq_zero.mp du with h | h
    · exact absurd h (ne_of_gt h1)
    · exact h
  have dm' : m - m' = 0 := by
    rcases mul_eq_zero.mp dm with h | h
    · exact absurd h (ne_of_gt h4)
    · exact h
  exact ⟨by linarith, by linarith⟩

end ElenchusEpi.Methylation

#print axioms ElenchusEpi.Methylation.jacobian_is_derivative
#print axioms ElenchusEpi.Methylation.witness_in_simplex
#print axioms ElenchusEpi.Methylation.witness_steady
#print axioms ElenchusEpi.Methylation.witness_stable_lo
#print axioms ElenchusEpi.Methylation.witness_stable_hi
#print axioms ElenchusEpi.Methylation.witness_saddle_mid
#print axioms ElenchusEpi.Methylation.no_collab_unique
