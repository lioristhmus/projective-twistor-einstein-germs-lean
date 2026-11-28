module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOpeningFormula

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionOpeningValidity

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFormula

theorem deleted_loopFree {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (hD : LoopFree D) : LoopFree (deleteDiagram D e) := by
  intro j
  exact hD (e.succAbove j)

/-- Reducing the original input degree by one is valid after its incident
edge is actually deleted; every other degree bound is preserved. -/
theorem deleted_admissible {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    Admissible (deleteDiagram D e) (Function.update p (D.owner (e, q)) n) := by
  classical
  intro i
  by_cases hi : i = D.owner (e, q)
  · subst i
    have hl := congrArg List.length (deleted_endpoint_ports D e q he)
    simp only [List.length_map] at hl
    have ht : (e, q) ∈ incidentPorts D (D.owner (e, q)) :=
      (incidentPorts_mem D (D.owner (e, q)) (e, q)).mpr rfl
    have hl' := (List.perm_cons_erase ht).length_eq
    simp only [List.length_cons] at hl'
    have hb := hD (D.owner (e, q))
    rw [hp] at hb
    have hn : (incidentPorts (deleteDiagram D e) (D.owner (e, q))).length ≤ n := by omega
    simpa [Function.update] using hn
  · have hl := congrArg List.length (deleted_incident_ports D e i)
    simp only [List.length_map] at hl
    have hb : (incidentPorts (deleteDiagram D e) i).length ≤ p i := by
      calc
        _ = ((incidentPorts D i).filter (fun t => decide (t.1 ≠ e))).length := hl
        _ ≤ (incidentPorts D i).length := List.length_filter_le _ _
        _ ≤ p i := hD i
    simpa [Function.update, hi] using hb

theorem homogeneous_update {arity : ℕ} (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (v : Fin arity) (n : ℕ) (f : Poly) (hF : ∀ i, (F i).IsHomogeneous (p i))
    (hf : f.IsHomogeneous n) :
    ∀ i, ((Function.update F v f) i).IsHomogeneous ((Function.update p v n) i) := by
  intro i
  by_cases hi : i = v
  · subst i
    simpa [Function.update] using hf
  · simpa [Function.update, hi] using hF i

theorem lower_homogeneous (n : ℕ) (f : Poly) (hf : f.IsHomogeneous n) (c : SpinIndex) :
    (lower f c).IsHomogeneous (n + 1) := by
  unfold lower
  split_ifs
  · simpa only [Nat.one_add] using ((isHomogeneous_X ℂ (1 : SpinIndex)).mul hf).neg
  · simpa only [Nat.one_add] using (isHomogeneous_X ℂ (0 : SpinIndex)).mul hf

theorem original_replacement_homogeneous {arity : ℕ} (p : Fin arity → ℕ)
    (F : Fin arity → Poly) (v : Fin arity) (n : ℕ) (hp : p v = n + 1)
    (f : Poly) (hF : ∀ i, (F i).IsHomogeneous (p i)) (hf : f.IsHomogeneous n) :
    ∀ c i, ((Function.update F v (lower f c)) i).IsHomogeneous (p i) := by
  intro c i
  by_cases hi : i = v
  · subst i
    simpa [Function.update, hp] using lower_homogeneous n f hf c
  · simpa [Function.update, hi] using hF i

/-- The actual opened diagram never uses Lean's inverse-of-zero convention
to disguise an inadmissible normalized derivative. -/
theorem opened_normalizations_nonzero {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) (i : Fin arity) (s : Assignment k) :
    ((((Function.update p (D.owner (e, q)) n) i).descFactorial
      (incidentWord (deleteDiagram D e) i s).length : ℕ) : ℂ) ≠ 0 :=
  selected_normalizations_nonzero (deleteDiagram D e) _
    (deleted_admissible D e q p n hp hD he) i s

/-- The source's second opening identity on the SAME original replacement
diagram and actual deleted-edge values. Here N = m+1 is explicitly positive. -/
theorem original_loopfree_second_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hLoop : LoopFree D) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (m : ℕ) (a : SpinIndex) :
    (((m + 1 : ℕ) : ℂ))⁻¹ •
        contract (fun c => pderiv a (value D p (Function.update F v (lower f c)))) =
      ((((m + 2 : ℕ) : ℂ)) / (((m + 1 : ℕ) : ℂ))) •
          upper (m + 1) ((((n + 1 : ℕ) : ℂ))⁻¹ •
            ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum) a -
        (((m + 1 : ℕ) : ℂ))⁻¹ • value D p (Function.update F v (lower f a)) := by
  rw [normalized_opened_derivative, original_loopfree_opening D v p F n hp f hLoop hD hF]

end ProjectiveTwistorEinsteinGerms.ContractionOpeningValidity
end
