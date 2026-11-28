module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionGeneralValidity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedUpperShift

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOutputDegree
open scoped BigOperators

/-- Select the new upper slot with its ORIGINAL falling-factorial denominator. -/
theorem normalized_upper (p : ℕ) (w : List SpinIndex) (g : Poly) (a : SpinIndex) :
    normalized p w (upper p g a) = normalized (p + 1) (a :: w) g := by
  simp only [normalized, upper, wordDerivative_smul, wordDerivative,
    List.length_cons, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_inv_rev, smul_smul]

theorem contract_normalized_upper (p : ℕ) (w : List SpinIndex) (g : Poly)
    (hg : g.IsHomogeneous (p + 1)) (hw : w.length ≤ p) :
    contract (fun a => normalized p w (upper p g a)) = normalized (p + 1) w g := by
  simp only [normalized_upper]
  exact released_partner_cancel (p + 1) w g hg (by omega)

theorem remainingProduct_rank_update {a e : ℕ} (D : Diagram a e) (v : Fin a)
    (p : Fin a → ℕ) (F : Fin a → Poly) (n : ℕ) (s : Assignment e) :
    remainingProduct D v (Function.update p v n) F s = remainingProduct D v p F s := by
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ v := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne hne]

/-- Linear-shift insertion has EXACTLY unit coefficient on the same diagram,
with only the distinguished input degree raised by one. All loops are allowed. -/
theorem linear_shift_unit {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (F : Fin a → Poly) (v : Fin a) (g : Poly)
    (hg : g.IsHomogeneous (p v + 1)) (hD : Admissible D p) :
    contract (fun c => value D p (Function.update F v (upper (p v) g c))) =
      value D (Function.update p v (p v + 1)) (Function.update F v g) := by
  simp only [value_update_eq_focused]
  unfold focusedValue
  rw [contract_finite_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [contract_mul_left, remainingProduct_rank_update, Function.update_self]
  rw [contract_normalized_upper (p v) (incidentWord D v s) g hg (by
    rw [incidentWord_length]
    exact hD v)]

theorem admissible_raise {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (v : Fin a) (hD : Admissible D p) : Admissible D (Function.update p v (p v + 1)) := by
  intro i
  by_cases hi : i = v
  · subst i
    rw [Function.update_self]
    exact (hD v).trans (Nat.le_succ _)
  · rw [Function.update_of_ne hi]
    exact hD i

theorem outputDegree_raise {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (v : Fin a) (hD : Admissible D p) :
    outputDegree D (Function.update p v (p v + 1)) = outputDegree D p + 1 := by
  have hh : ∀ i : Fin a,
      Function.update p v (p v + 1) i - (incidentPorts D i).length =
        (p i - (incidentPorts D i).length) + (if i = v then 1 else 0) := by
    intro i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self, ite_true]
      have h := hD v
      omega
    · simp [Function.update, hi]
  have hs := congrArg (fun F : Fin a → ℕ => ∑ i : Fin a, F i) (funext hh)
  simpa [outputDegree, Finset.sum_add_distrib] using hs

end ProjectiveTwistorEinsteinGerms.NormalizedUpperShift
end
