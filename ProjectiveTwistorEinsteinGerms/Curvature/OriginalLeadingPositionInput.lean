module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalGeneratorCoefficientSplit
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingHermitianBound
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorUpperIsometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingPositionInput

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalInlineListInsertion OriginalGeneratorCoefficientSplit
open OriginalLeadingHermitianBound OriginalHorizontalHighestInsertion
open FullTensorHermitianNorm AveragedTensorDiagonal TensorUpperIsometry
open ActualContractionTensor DiagramBlockEmbedding OuterPairRepresentationCore
open InlineCoefficientTransport AtomicFreeFactorExtension
open scoped BigOperators

/-- The next ORIGINAL record type, with an arbitrary-component dummy
label. Its full tensor input is unrestricted; the scalar remains scalar. -/
def raiseRecord : RecordVariable → RecordVariable
  | .inl _ => .inl ()
  | .inr ⟨r, c, _⟩ => .inr ⟨r + 1, (c, (0, 0))⟩

theorem raiseRecord_valences (r : ℕ) (q : ProjectionRow r) :
    (leftValence (raiseRecord (.inr ⟨r, q⟩)), rightValence (raiseRecord (.inr ⟨r, q⟩))) =
      (leftValence (.inr ⟨r, q⟩) + 1, rightValence (.inr ⟨r, q⟩) + 1) := by
  rcases q with ⟨c, k⟩
  fin_cases c <;> rfl

/-- The original actual leading insertion, rather than a chosen source
map. It is zero on the independent scalar and is the original insertPlus
or insertMinus on an unrestricted full higher-record tensor. -/
def leadingInput (cd : Index) (z : RecordVariable) :
    MixedInput ℂ (leftValence (raiseRecord z)) (rightValence (raiseRecord z)) →ₗ[ℂ]
      MixedInput ℂ (leftValence z) (rightValence z) := by
  rcases z with u | ⟨r, c, k⟩
  · exact 0
  · refine Fin.cases ?_ (fun c' => ?_) c
    · exact insertPlus cd r
    · have he : c' = 0 := by
        apply Fin.ext
        have hi := c'.isLt
        omega
      subst c'
      exact insertMinus cd r

theorem basisInsertion_component (cd : Index) (n m : ℕ)
    (W : MixedInput ℂ (n + 1) (m + 1)) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m i j (basisInsertion cd n m W) =
      mixedComponent ℂ (n + 1) (m + 1) (insertCount cd.1 i) (insertCount cd.2 j) W := by
  change mixedComponent ℂ n m i j ((mixedRecordLinearEquiv ℂ n m).symm
    (fun k => mixedComponent ℂ (n + 1) (m + 1) (insertCount cd.1 k.1)
      (insertCount cd.2 k.2) W)) = _
  exact mixedComponent_inverse ℂ n m _ i j

theorem singleton_componentWordRead (z : RecordVariable)
    (V : ∀ _ : Fin 1, MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable) :
    componentWordRead (fun _ : Fin 1 => z) V [x] = componentRead z (V 0) x := by
  have he := componentWordRead_ofFn (fun _ : Fin 1 => z) (fun _ => x) V
  simpa [List.ofFn_succ] using he

/-- BOTH original physical slot selections, with coefficient ONE. -/
theorem basisInsertion_upper_left_right (cd : Index) (n m : ℕ)
    (W : MixedInput ℂ (n + 1) (m + 1)) :
    basisInsertion cd n m W = leftUpper n m (rightUpper (n + 1) m W cd.2) cd.1 := by
  apply fullTensor_injective n m
  ext s
  calc
    fullTensor n m (basisInsertion cd n m W) s =
        tensorArray (n + 1) (m + 1) W (Fin.cons cd.1 s.1) (Fin.cons cd.2 s.2) :=
      fullTensor_basisInsertion_apply cd n m W s
    _ = tensorArray n m (leftUpper n m (rightUpper (n + 1) m W cd.2) cd.1) s.1 s.2 := by
      rw [leftUpper_components, rightUpper_components]

theorem basisInsertion_upper_right_left (cd : Index) (n m : ℕ)
    (W : MixedInput ℂ (n + 1) (m + 1)) :
    basisInsertion cd n m W = rightUpper n m (leftUpper n (m + 1) W cd.1) cd.2 := by
  apply fullTensor_injective n m
  ext s
  calc
    fullTensor n m (basisInsertion cd n m W) s =
        tensorArray (n + 1) (m + 1) W (Fin.cons cd.1 s.1) (Fin.cons cd.2 s.2) :=
      fullTensor_basisInsertion_apply cd n m W s
    _ = tensorArray n m (rightUpper n m (leftUpper n (m + 1) W cd.1) cd.2) s.1 s.2 := by
      rw [rightUpper_components, leftUpper_components]

private theorem wordMoment_atom {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (x : RecordVariable) (F : List RecordVariable → M) : wordMoment (atom x) F = F [x] := by
  simp [wordMoment, atom, word]

/-- The original positive full leading coefficient IS actual insertPlus,
including all component multiplicities and any dummy component label. -/
theorem leading_positive_coefficient (cd : Index) (r : ℕ)
    (q : Fin (r + 5) × Fin (r + 1)) (u : Fin (r + 6) × Fin (r + 2))
    (V : Fin 1 → MixedInput ℂ (r + 5) (r + 1)) :
    orderedCoefficient (fun _ : Fin 1 => .inr ⟨r + 1, ((0 : Fin 2), u)⟩) (r + 4) r
        (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((0 : Fin 2), q)⟩) s)) V =
      insertPlus cd r (V 0) := by
  apply mixedComponent_ext
  intro i j
  let z : RecordVariable := .inr ⟨r + 1, ((0 : Fin 2), u)⟩
  let x : RecordVariable := .inr ⟨r + 1, ((0 : Fin 2),
    (insertCount cd.1 i, insertCount cd.2 j))⟩
  have he := orderedCoefficient_component_read (fun _ : Fin 1 => z) (r + 4) r
    (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((0 : Fin 2), q)⟩) s)) V i j
  have hw : wordMoment (atom x) (componentWordRead (fun _ : Fin 1 => z) V) =
      componentRead z (V 0) x :=
    (wordMoment_atom x _).trans (singleton_componentWordRead z V x)
  have hx := componentRead_componentVariable z (V 0)
    (insertCount cd.1 i, insertCount cd.2 j)
  have hb := basisInsertion_component cd (r + 4) r (V 0) i j
  rw [basisInsertion_eq_insertPlus] at hb
  exact he.trans (hw.trans (hx.trans hb.symm))

/-- Negative physical count swap is retained on every full input. -/
theorem leading_negative_coefficient (cd : Index) (r : ℕ)
    (q : Fin (r + 5) × Fin (r + 1)) (u : Fin (r + 6) × Fin (r + 2))
    (V : Fin 1 → MixedInput ℂ (r + 1) (r + 5)) :
    orderedCoefficient (fun _ : Fin 1 => .inr ⟨r + 1, ((1 : Fin 2), u)⟩) r (r + 4)
        (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((1 : Fin 2), q)⟩) s)) V =
      insertMinus cd r (V 0) := by
  apply mixedComponent_ext
  intro i j
  let z : RecordVariable := .inr ⟨r + 1, ((1 : Fin 2), u)⟩
  let x : RecordVariable := .inr ⟨r + 1, ((1 : Fin 2),
    (insertCount cd.2 j, insertCount cd.1 i))⟩
  have he := orderedCoefficient_component_read (fun _ : Fin 1 => z) r (r + 4)
    (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((1 : Fin 2), q)⟩) s)) V i j
  have hw : wordMoment (atom x) (componentWordRead (fun _ : Fin 1 => z) V) =
      componentRead z (V 0) x :=
    (wordMoment_atom x _).trans (singleton_componentWordRead z V x)
  have hx := componentRead_componentVariable z (V 0)
    (insertCount cd.1 i, insertCount cd.2 j)
  have hb := basisInsertion_component cd r (r + 4) (V 0) i j
  rw [basisInsertion_eq_insertMinus] at hb
  exact he.trans (hw.trans (hx.trans hb.symm))

theorem leading_positive_mismatched_zero {a : ℕ} (inner : Fin a → RecordVariable)
    (cd : Index) (r : ℕ) (q : Fin (r + 5) × Fin (r + 1))
    (h : List.ofFn (fun i => recordType (inner i)) ≠ [.inr (r + 1, (0 : Fin 2))])
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) :
    orderedCoefficient inner (r + 4) r
      (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((0 : Fin 2), q)⟩) s)) V = 0 := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, map_zero]
  change wordMoment (atom (.inr ⟨r + 1, ((0 : Fin 2),
    (insertCount cd.1 i, insertCount cd.2 j))⟩)) _ = 0
  rw [wordMoment_atom]
  apply OriginalFinalTypeCoefficient.componentWordRead_ne_type
  exact h.symm

theorem leading_negative_mismatched_zero {a : ℕ} (inner : Fin a → RecordVariable)
    (cd : Index) (r : ℕ) (q : Fin (r + 5) × Fin (r + 1))
    (h : List.ofFn (fun i => recordType (inner i)) ≠ [.inr (r + 1, (1 : Fin 2))])
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) :
    orderedCoefficient inner r (r + 4)
      (fun s => leadingGenerator cd (componentVariable (.inr ⟨r, ((1 : Fin 2), q)⟩) s)) V = 0 := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, map_zero]
  change wordMoment (atom (.inr ⟨r + 1, ((1 : Fin 2),
    (insertCount cd.2 j, insertCount cd.1 i))⟩)) _ = 0
  rw [wordMoment_atom]
  apply OriginalFinalTypeCoefficient.componentWordRead_ne_type
  exact h.symm

theorem leading_scalar_coefficient_zero {a : ℕ} (inner : Fin a → RecordVariable) (cd : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (inner i)) (rightValence (inner i))) :
    orderedCoefficient inner 0 0
      (fun s => leadingGenerator cd (componentVariable (.inl ()) s)) V = 0 := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, map_zero]
  change wordMoment [] (componentWordRead inner V) = 0
  rfl

/-- Every selected original input label, including scalar zero, is
identified with the SAME actual leading map on a full raised-type input. -/
theorem leading_coefficient (cd : Index) (z : RecordVariable)
    (V : ∀ _ : Fin 1, MixedInput ℂ (leftValence (raiseRecord z)) (rightValence (raiseRecord z))) :
    orderedCoefficient (fun _ : Fin 1 => raiseRecord z) (leftValence z) (rightValence z)
        (fun s => leadingGenerator cd (componentVariable z s)) V = leadingInput cd z (V 0) := by
  rcases z with u | ⟨r, c, k⟩
  · cases u
    exact leading_scalar_coefficient_zero _ cd V
  · fin_cases c
    · exact leading_positive_coefficient cd r k (0, 0) V
    · exact leading_negative_coefficient cd r k (0, 0) V

/-- ENTIRE original fixed-position leading LIST coefficient equals the
original outer coefficient with actual leading insertion at that position.
Every independent inline input, all spectator occurrences and original
prefix/inner/suffix order are retained. No span/source/mass witness is assumed. -/
theorem positionPart_leading_actual {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (cd : Index) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i : Fin (a + 1), MixedInput ℂ
      (leftValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))
      (rightValence (wordAt v outer (fun _ : Fin 1 => raiseRecord (outer v)) i))) :
    let inner : Fin 1 → RecordVariable := fun _ => raiseRecord (outer v)
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    let Vin := innerInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U
    let Vext := externalInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U
    orderedCoefficient (wordAt v outer inner) n m
        (fun k => positionPart outer inner v (leadingGenerator cd) (P k)) V =
      orderedCoefficient outer n m P
        (insertFamily (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) v
          (leftValence (outer v)) (rightValence (outer v)) rfl rfl
          (leadingInput cd (outer v) (Vin 0)) Vext) := by
  dsimp only
  have he := positionPart_actual_inline outer (fun _ : Fin 1 => raiseRecord (outer v)) v
    (leadingGenerator cd) n m P V
  dsimp only at he
  rw [leading_coefficient] at he
  exact he

end ProjectiveTwistorEinsteinGerms.OriginalLeadingPositionInput
end
