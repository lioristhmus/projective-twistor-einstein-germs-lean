module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedUpperShift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionDifferentiation

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOutputDegree
open scoped BigOperators

theorem normalized_pderiv_interior (p : ℕ) (w : List SpinIndex) (P : Poly)
    (a : SpinIndex) (hw : w.length < p) :
    pderiv a (normalized p w P) = (((p - w.length : ℕ) : ℂ)) • normalized p (a :: w) P := by
  have hx : (((p - w.length : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hw)
  simp only [normalized, (pderiv _).map_smul, List.length_cons,
    wordDerivative_cons_outer, Nat.descFactorial_succ, Nat.cast_mul, mul_inv_rev, smul_smul]
  congr 1
  calc
    _ = (((p.descFactorial w.length : ℕ) : ℂ))⁻¹ *
        ((((p - w.length : ℕ) : ℂ)) * (((p - w.length : ℕ) : ℂ))⁻¹) := by
      rw [mul_inv_cancel₀ hx, mul_one]
    _ = _ := by ring

/-- Include the saturated case: the remaining-slot coefficient is ZERO,
and the derivative of the original homogeneous constant output is zero. -/
theorem normalized_pderiv (p : ℕ) (w : List SpinIndex) (P : Poly)
    (hP : P.IsHomogeneous p) (a : SpinIndex) (hw : w.length ≤ p) :
    pderiv a (normalized p w P) = (((p - w.length : ℕ) : ℂ)) • normalized p (a :: w) P := by
  by_cases hs : w.length < p
  · exact normalized_pderiv_interior p w P a hs
  · have hz : p - w.length = 0 := by omega
    have hh : (normalized p w P).IsHomogeneous 0 := by
      simpa only [hz] using normalized_homogeneous p w P hP hw
    rw [hz, Nat.cast_zero, zero_smul]
    exact homogeneous_zero_derivative _ hh a

theorem selected_pderiv {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i))
    (v : Fin n) (s : Assignment e) (a : SpinIndex) :
    pderiv a (normalized (p v) (incidentWord D v s) (F v)) =
      (((p v - (incidentPorts D v).length : ℕ) : ℂ)) •
        normalized (p v) (a :: incidentWord D v s) (F v) := by
  simpa only [incidentWord_length] using normalized_pderiv (p v) (incidentWord D v s)
    (F v) (hF v) a (by rw [incidentWord_length]; exact hD v)

/-- The distinguished upper input contributes NO curl term, before any
absolute values or diagram coefficient bounds are taken. -/
theorem selected_upper_mixed_commute (p : ℕ) (w : List SpinIndex) (g : Poly) (a b : SpinIndex) :
    pderiv a (normalized p w (upper p g b)) = pderiv b (normalized p w (upper p g a)) := by
  rw [NormalizedUpperShift.normalized_upper, NormalizedUpperShift.normalized_upper]
  simp only [normalized, List.length_cons,
    wordDerivative_cons_outer, (pderiv _).map_smul]
  rw [pderiv_comm a b]

theorem finset_pderiv {ι : Type*} [DecidableEq ι] (a : SpinIndex) (S : Finset ι) (F : ι → Poly) :
    pderiv a (∏ i ∈ S, F i) = ∑ j ∈ S, pderiv a (F j) * ∏ i ∈ S.erase j, F i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hSum : (∑ j ∈ S, pderiv a (F j) * ∏ i ∈ (insert x S).erase j, F i) =
        F x * (∑ j ∈ S, pderiv a (F j) * ∏ i ∈ S.erase j, F i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjx : j ≠ x := by
        intro h
        subst j
        exact hx hj
      have hxe : x ∉ S.erase j := fun h => hx (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne (Ne.symm hjx), Finset.prod_insert hxe]
      ring
    rw [Finset.prod_insert hx, pderiv_mul, ih, Finset.sum_insert hx, Finset.erase_insert hx, hSum]

/-- Differentiate the SAME original diagram: every input j has its exact
remaining-slot coefficient p_j-h_j, including saturated coefficient zero. -/
theorem value_pderiv {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i)) (a : SpinIndex) :
    pderiv a (value D p F) = ∑ j : Fin n, (((p j - (incidentPorts D j).length : ℕ) : ℂ)) •
      focusedValue D j p F (fun w => normalized (p j) (a :: w) (F j)) := by
  unfold value focusedValue
  simp only [map_sum, pderiv_mul, edgeWeight, pderiv_C, zero_mul, zero_add,
    finset_pderiv, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [selected_pderiv D p F hD hF j s a]
  simp only [smul_mul_assoc, mul_smul_comm]
  apply congrArg (fun P : Poly => (((p j - (incidentPorts D j).length : ℕ) : ℂ)) • P)
  unfold remainingProduct
  ring

end ProjectiveTwistorEinsteinGerms.ContractionDifferentiation
end
