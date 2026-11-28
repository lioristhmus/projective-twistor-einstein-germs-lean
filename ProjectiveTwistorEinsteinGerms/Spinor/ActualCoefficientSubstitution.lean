module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpecifiedSpectatorInsertion
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicBilinearTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualCoefficientSubstitution

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal TensorAverageAdjoint DiagramBlockEmbedding AtomicFreeFactorExtension
open AtomicCrossEdgeMass
open scoped BigOperators

def inputEval {b : ℕ} (p q : Fin b → ℕ) (N M : ℕ)
    (U : ∀ k, MixedInput ℂ (p k) (q k)) :
    CoefficientMap p q N M →ₗ[ℂ] MixedInput ℂ N M where
  toFun B := B U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual outer and inner coefficient substitution, linear in EACH
coefficient, at the ORIGINAL specified position, with all other inputs fixed. -/
def source {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (U : ∀ k, MixedInput ℂ (degrees (fun i => P (v.succAbove i)) p k)
      (degrees (fun i => Q (v.succAbove i)) q k)) :
    CoefficientMap P Q L R →ₗ[ℂ] CoefficientMap p q N M →ₗ[ℂ] BiPoly where
  toFun B := (jointLinear L R).comp
    ((B.toLinearMap (insertFamily P Q v N M hp hq 0 (externalInputs _ _ p q U)) v).comp
      ((castLinear hp.symm hq.symm).comp (inputEval p q N M (innerInputs _ _ p q U))))
  map_add' B C := by
    apply LinearMap.ext
    intro D
    exact (jointLinear L R).map_add _ _
  map_smul' c B := by
    apply LinearMap.ext
    intro D
    exact (jointLinear L R).map_smul c _

theorem source_apply {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (U : ∀ k, MixedInput ℂ (degrees (fun i => P (v.succAbove i)) p k)
      (degrees (fun i => Q (v.succAbove i)) q k))
    (B : CoefficientMap P Q L R) (C : CoefficientMap p q N M) :
    source P Q v p q N M L R hp hq U B C =
      jointDiagonal L R (B (insertFamily P Q v N M hp hq
        (C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) := by
  change jointLinear L R (B (Function.update
    (insertFamily P Q v N M hp hq 0 (externalInputs _ _ p q U)) v
    (castLinear hp.symm hq.symm (C (innerInputs _ _ p q U))))) = _
  rw [jointLinear_apply, castLinear_apply]
  apply congrArg (fun V => jointDiagonal L R (B V))
  exact Fin.update_insertNth v _ _ _

/-- Application to the ORIGINAL coefficient spaces. The remaining input
is finite atom-pair representations with exact actual evaluation and cost;
no bound on the nonlinear composition itself is assumed. -/
theorem substitution_mass_le {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (rep : Atom P Q L R → Atom p q N M →
      (Atom (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) L R →₀ ℂ))
    (K : ℝ) (hK : 0 ≤ K) (hcost : ∀ A C, FiniteAtomicMass.coefficientMass (rep A C) ≤ K)
    (hrep : ∀ U A C, observation _ _ p q L R U
        (FiniteAtomicMass.synthesis atomMap (rep A C)) =
      jointDiagonal L R (atomMap A (insertFamily P Q v N M hp hq
        (atomMap C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))))
    (B : diagramSpan P Q L R) (C : diagramSpan p q N M)
    (T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R)
    (h : ∀ U, observation _ _ p q L R U T.val =
      jointDiagonal L R (B.val (insertFamily P Q v N M hp hq
        (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) :
    atomicMass T ≤ K * atomicMass B * atomicMass C := by
  have hb := AtomicBilinearTransport.mass_bilinear_of_eval
    (atomMap (p := P) (q := Q) (n := L) (m := R))
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees (fun i => P (v.succAbove i)) p)
      (q := degrees (fun i => Q (v.succAbove i)) q) (n := L) (m := R)) rep
    (observation _ _ p q L R) (source P Q v p q N M L R hp hq)
    (observation_separates _ _ p q L R)
    (by intro U A D; simpa only [source_apply] using hrep U A D)
    K hK hcost B C T (by intro U; simpa only [source_apply] using h U)
  simpa only [atomicMass] using hb

theorem substitution_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (rep : Atom P Q L R → Atom p q N M →
      (Atom (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) L R →₀ ℂ))
    (K : ℝ) (hK : 0 ≤ K) (hcost : ∀ A C, FiniteAtomicMass.coefficientMass (rep A C) ≤ K)
    (hrep : ∀ U A C, observation _ _ p q L R U
        (FiniteAtomicMass.synthesis atomMap (rep A C)) =
      jointDiagonal L R (atomMap A (insertFamily P Q v N M hp hq
        (atomMap C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))))
    (B : diagramSpan P Q L R) (C : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R,
      (∀ U, observation _ _ p q L R U T.val =
        jointDiagonal L R (B.val (insertFamily P Q v N M hp hq
          (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) ∧
      atomicMass T ≤ K * atomicMass B * atomicMass C := by
  have he := AtomicBilinearTransport.exists_bilinear_transfer
    (atomMap (p := P) (q := Q) (n := L) (m := R))
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees (fun i => P (v.succAbove i)) p)
      (q := degrees (fun i => Q (v.succAbove i)) q) (n := L) (m := R)) rep
    (observation _ _ p q L R) (source P Q v p q N M L R hp hq)
    (observation_separates _ _ p q L R)
    (by intro U A D; simpa only [source_apply] using hrep U A D) K hK hcost B C
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R := ⟨T.val, T.property⟩
  have ht : ∀ U, observation _ _ p q L R U T'.val =
      jointDiagonal L R (B.val (insertFamily P Q v N M hp hq
        (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) := by
    intro U
    simpa only [source_apply] using hT U
  exact ⟨T', ht, substitution_mass_le P Q v p q N M L R hp hq rep K hK hcost hrep B C T' ht⟩

end ProjectiveTwistorEinsteinGerms.ActualCoefficientSubstitution
end
