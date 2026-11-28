module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionDifferentiation
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionAddedEdgeValue
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionUpperLeakage

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOutputDegree ContractionEdgeAddition
open ContractionDifferentiation ContractionAddedEdgeValue
open scoped BigOperators

def eligibleInputs {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j ≠ v ∧ (incidentPorts D j).length < p j)

theorem upper_homogeneous (p : ℕ) (g : Poly) (hg : g.IsHomogeneous (p + 1)) (a : SpinIndex) :
    (upper p g a).IsHomogeneous p :=
  (homogeneousSubmodule SpinIndex ℂ p).smul_mem _ (pderiv_homogeneous_successor p g hg a)

theorem update_upper_homogeneous {n : ℕ} (p : Fin n → ℕ) (F : Fin n → Poly) (v : Fin n)
    (g : Poly) (hg : g.IsHomogeneous (p v + 1)) (hF : ∀ i, (F i).IsHomogeneous (p i))
    (c : SpinIndex) : ∀ i, (Function.update F v (upper (p v) g c) i).IsHomogeneous (p i) := by
  intro i
  by_cases hi : i = v
  · subst i
    rw [Function.update_self]
    exact upper_homogeneous (p v) g hg c
  · rw [Function.update_of_ne hi]
    exact hF i

theorem normalized_upper_pair (p : ℕ) (w : List SpinIndex) (g : Poly) :
    normalized p (0 :: w) (upper p g 1) = normalized p (1 :: w) (upper p g 0) := by
  rw [NormalizedUpperShift.normalized_upper, NormalizedUpperShift.normalized_upper]
  simp only [normalized, List.length_cons, wordDerivative_cons_outer]
  rw [pderiv_comm (1 : SpinIndex) 0]

def termCurl {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (v : Fin n) (g : Poly) (j : Fin n) : Poly :=
  focusedValue D j p (Function.update F v (upper (p v) g 1))
      (fun w => normalized (p j) (0 :: w) (Function.update F v (upper (p v) g 1) j)) -
    focusedValue D j p (Function.update F v (upper (p v) g 0))
      (fun w => normalized (p j) (1 :: w) (Function.update F v (upper (p v) g 0) j))

theorem termCurl_self {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (v : Fin n) (g : Poly) : termCurl D p F v g v = 0 := by
  simp only [termCurl, focusedValue, Function.update_self, remainingProduct_update,
    normalized_upper_pair, sub_self]

theorem termCurl_other {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (v j : Fin n) (g : Poly) (hjn : j ≠ v) :
    termCurl D p F v g j =
      value (addDiagram D v j) (Function.update p v (p v + 1)) (Function.update F v g) := by
  unfold termCurl focusedValue
  simp only [Function.update_of_ne hjn]
  rw [added_value_curl D p F v j g hjn, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [remainingProduct_pair D p F v j (upper (p v) g 1) hjn s,
    remainingProduct_pair D p F v j (upper (p v) g 0) hjn s,
    NormalizedUpperShift.normalized_upper, NormalizedUpperShift.normalized_upper]
  ring

theorem family_curl {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (v : Fin n) (g : Poly) (hg : g.IsHomogeneous (p v + 1)) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    pderiv 0 (value D p (Function.update F v (upper (p v) g 1))) -
      pderiv 1 (value D p (Function.update F v (upper (p v) g 0))) =
      ∑ j ∈ eligibleInputs D p v, (((p j - (incidentPorts D j).length : ℕ) : ℂ)) •
        value (addDiagram D v j) (Function.update p v (p v + 1)) (Function.update F v g) := by
  rw [value_pderiv D p _ hD (update_upper_homogeneous p F v g hg hF 1) 0,
    value_pderiv D p _ hD (update_upper_homogeneous p F v g hg hF 0) 1,
    ← Finset.sum_sub_distrib]
  simp only [eligibleInputs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_sub]
  change (((p j - (incidentPorts D j).length : ℕ) : ℂ)) • termCurl D p F v g j = _
  by_cases hjv : j = v
  · subst j
    rw [termCurl_self]
    simp
  · by_cases hfree : (incidentPorts D j).length < p j
    · have hgood : j ≠ v ∧ (incidentPorts D j).length < p j := ⟨hjv, hfree⟩
      rw [ite_eq_left hgood]
      rw [termCurl_other D p F v j g hjv]
    · have hz : p j - (incidentPorts D j).length = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hfree)
      have hn : ¬(j ≠ v ∧ (incidentPorts D j).length < p j) := fun h => hfree h.2
      simp only [ite_eq_right hn, hz, Nat.cast_zero, zero_smul]

theorem eligible_admissible {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v j : Fin n)
    (hD : Admissible D p) (hj : j ∈ eligibleInputs D p v) :
    Admissible (addDiagram D v j) (Function.update p v (p v + 1)) := by
  have h := (Finset.mem_filter.mp hj).2
  exact added_admissible D p v j h.1 h.2 hD

/-- Exact signed leakage coefficients on the ORIGINAL valid added-edge diagrams.
N is left general for this algebraic identity; source use sets N=outputDegree D p. -/
theorem inverse_strip_added_edges {n e : ℕ} (N : ℕ) (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v : Fin n) (g : Poly) (hg : g.IsHomogeneous (p v + 1))
    (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    -((N : ℂ))⁻¹ • strip N (fun c => value D p (Function.update F v (upper (p v) g c))) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) •
          value (addDiagram D v j) (Function.update p v (p v + 1)) (Function.update F v g) := by
  rw [strip, family_curl D p F v g hg hD hF, smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem residual_sum_le {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v : Fin n) :
    (∑ j ∈ eligibleInputs D p v, (p j - (incidentPorts D j).length)) ≤ outputDegree D p := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro j _; exact Finset.mem_univ j)
    (fun _ _ _ => Nat.zero_le _)

theorem coefficient_norm (N r : ℕ) :
    ‖(-(r : ℂ) / ((N : ℂ) * (((N + 1 : ℕ) : ℂ))))‖ =
      (r : ℝ) / ((N : ℝ) * (((N + 1 : ℕ) : ℝ))) := by
  simp only [Complex.norm_div, norm_neg, Complex.norm_mul, Complex.norm_natCast]

/-- Source total mass, using the SAME actual output degree N=sum(p_i-h_i). -/
theorem coefficient_mass {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v : Fin n)
    (hN : 0 < outputDegree D p) :
    (∑ j ∈ eligibleInputs D p v,
      ‖(-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
        (((outputDegree D p : ℕ) : ℂ) * (((outputDegree D p + 1 : ℕ) : ℂ))))‖) ≤
      1 / (((outputDegree D p + 1 : ℕ) : ℝ)) := by
  let N := outputDegree D p
  have hR : (∑ j ∈ eligibleInputs D p v, (((p j - (incidentPorts D j).length : ℕ) : ℝ))) ≤ (N : ℝ) := by
    exact_mod_cast residual_sum_le D p v
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hM0 : 0 < (((N + 1 : ℕ) : ℝ)) := by positivity
  change (∑ j ∈ eligibleInputs D p v,
    ‖(-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) / ((N : ℂ) * (((N + 1 : ℕ) : ℂ))))‖) ≤
      1 / (((N + 1 : ℕ) : ℝ))
  simp only [coefficient_norm]
  have hsum : (∑ j ∈ eligibleInputs D p v,
      (((p j - (incidentPorts D j).length : ℕ) : ℝ)) / ((N : ℝ) * (((N + 1 : ℕ) : ℝ)))) =
      (∑ j ∈ eligibleInputs D p v, (((p j - (incidentPorts D j).length : ℕ) : ℝ))) /
        ((N : ℝ) * (((N + 1 : ℕ) : ℝ))) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum]
  apply (div_le_iff₀ (mul_pos hN0 hM0)).mpr
  have hc : (1 / (((N + 1 : ℕ) : ℝ))) * ((N : ℝ) * (((N + 1 : ℕ) : ℝ))) = (N : ℝ) := by
    field_simp
  rw [hc]
  exact hR

end ProjectiveTwistorEinsteinGerms.ContractionUpperLeakage
end
