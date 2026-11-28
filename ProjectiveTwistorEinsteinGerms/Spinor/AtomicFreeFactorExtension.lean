module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramBlockEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicFreeFactorExtension

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal ActualFirstOpening ActualContractionTensor TensorAverageAdjoint
open AtomicShiftObservation AtomicMassTransfer AtomicRepresentationTransport
open DiagramBlockEmbedding FiniteTensorProduct
open scoped BigOperators

def multiplyLinear (P : BiPoly) : BiPoly →ₗ[ℂ] BiPoly where
  toFun Q := P * Q
  map_add' Q R := mul_add P Q R
  map_smul' c Q := by simp only [mul_smul_comm, RingHom.id_apply]

def source {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  (multiplyLinear (∏ i : Fin a, jointDiagonal (s i) (t i) (externalInputs s t p q U i))).comp
    (coefficientEval p q N M (innerInputs s t p q U))

def observation {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    CoefficientMap (degrees s p) (degrees t q)
      ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M) →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ U

theorem observation_separates {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (B C : CoefficientMap (degrees s p) (degrees t q)
      ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M))
    (h : ∀ U, observation s t p q N M U B = observation s t p q N M U C) : B = C := by
  apply MultilinearMap.ext
  intro U
  exact joint_diagonal_injective _ _ (h U)

def representation {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (A : Atom p q N M) :
    Atom (degrees s p) (degrees t q) ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M) →₀ ℂ :=
  Finsupp.single (embedAtom A s t) 1

theorem representation_mass {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (A : Atom p q N M) :
    FiniteAtomicMass.coefficientMass (representation s t A) = 1 := by
  rw [representation, coefficientMass_single]
  exact norm_one

theorem representation_eval {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) (A : Atom p q N M) :
    observation s t p q N M U
      (FiniteAtomicMass.synthesis (atomMap (p := degrees s p) (q := degrees t q)
        (n := (∑ i : Fin a, s i) + N) (m := (∑ i : Fin a, t i) + M)) (representation s t A)) =
      source s t p q N M U (atomMap A) := by
  change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (embedAtom A s t) 1) U) = _
  rw [synthesis_single, one_smul]
  exact embedAtom_actual A s t U

/-- Arbitrarily many untouched ordered inputs cost no extra atom factor. -/
theorem extension_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (B : diagramSpan p q N M)
    (T : diagramSpan (degrees s p) (degrees t q)
      ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M))
    (h : ∀ U, observation s t p q N M U T.val = source s t p q N M U B.val) :
    atomicMass T ≤ atomicMass B := by
  have hb := mass_transfer_of_eval
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ i : Fin a, s i) + N) (m := (∑ i : Fin a, t i) + M))
    (representation s t) (observation s t p q N M) (source s t p q N M)
    (observation_separates s t p q N M) (representation_eval s t p q N M)
    (1 : ℝ) (by positivity) (fun A => (representation_mass s t A).le) B T h
  simpa only [atomicMass, one_mul] using hb

theorem extension_exists {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees s p) (degrees t q)
      ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M),
      (∀ U, observation s t p q N M U T.val = source s t p q N M U B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have he := exists_transfer_of_atoms
    (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ i : Fin a, s i) + N) (m := (∑ i : Fin a, t i) + M))
    (representation s t) (observation s t p q N M) (source s t p q N M)
    (observation_separates s t p q N M) (representation_eval s t p q N M)
    (1 : ℝ) (by positivity) (fun A => (representation_mass s t A).le) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees s p) (degrees t q)
      ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M) := ⟨T.val, T.property⟩
  exact ⟨T', hT, extension_mass_le s t B T' hT⟩

/-- The replaced input is the ORIGINAL specified position, not a new
scalar input. All other original occurrences retain their relative order. -/
def insertFamily {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : p v = N) (hq : q v = M) (W : MixedInput ℂ N M)
    (U : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) :
    ∀ i, MixedInput ℂ (p i) (q i) :=
  Fin.insertNth v (castTensor hp.symm hq.symm W) U

theorem insert_joint_same {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : p v = N) (hq : q v = M) (W : MixedInput ℂ N M)
    (U : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) :
    jointDiagonal (p v) (q v) (insertFamily p q v N M hp hq W U v) = jointDiagonal N M W := by
  rw [insertFamily, Fin.insertNth_apply_same]
  exact FixedValenceShiftAtoms.cast_joint hp.symm hq.symm W

theorem insert_joint_other {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : p v = N) (hq : q v = M) (W : MixedInput ℂ N M)
    (U : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) (i : Fin a) :
    insertFamily p q v N M hp hq W U (v.succAbove i) = U i := by
  rw [insertFamily, Fin.insertNth_apply_succAbove]

theorem inserted_product_joint {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : p v = N) (hq : q v = M) (W : MixedInput ℂ N M)
    (U : ∀ i : Fin a, MixedInput ℂ (p (v.succAbove i)) (q (v.succAbove i))) :
    jointDiagonal _ _ (product p q (insertFamily p q v N M hp hq W U) (List.finRange (a + 1))) =
      (∏ i : Fin a, jointDiagonal _ _ (U i)) * jointDiagonal N M W := by
  rw [joint_product, ← Fin.prod_univ_def, Fin.prod_univ_succAbove _ v, insert_joint_same]
  simp only [insert_joint_other]
  exact mul_comm _ _

theorem inserted_output_rank {a : ℕ} (p : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N : ℕ) (hp : p v = N) :
    rankSum p (List.finRange (a + 1)) = (∑ i : Fin a, p (v.succAbove i)) + N := by
  rw [rankSum_list, ← Fin.sum_univ_def, Fin.sum_univ_succAbove _ v, hp]
  omega

/-- Derived actual specified-position product substitution in the exact
outside-plus-inside ordered coefficient space, with SAME infimum mass. -/
theorem actual_position_substitution_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ)
    (v : Fin (a + 1)) (p q : Fin b → ℕ) (N M : ℕ) (hp : P v = N) (hq : Q v = M)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q)
      ((∑ i : Fin a, P (v.succAbove i)) + N) ((∑ i : Fin a, Q (v.succAbove i)) + M),
      (∀ U, observation _ _ p q N M U T.val =
        jointDiagonal _ _ (product P Q
          (insertFamily P Q v N M hp hq (B.val (innerInputs _ _ p q U))
            (externalInputs _ _ p q U)) (List.finRange (a + 1)))) ∧
      atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hb⟩ := extension_exists (fun i => P (v.succAbove i)) (fun i => Q (v.succAbove i)) B
  refine ⟨T, ?_, hb⟩
  intro U
  rw [hT U, inserted_product_joint]
  rfl

end ProjectiveTwistorEinsteinGerms.AtomicFreeFactorExtension
end
