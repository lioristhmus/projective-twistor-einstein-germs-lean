module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalWordTensorReadback

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalInlineListInsertion

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalSpecifiedCoefficientComposition AtomicFreeFactorExtension ActualContractionTensor
open DiagramBlockEmbedding OuterPairRepresentationCore InlineCoefficientTransport
open scoped BigOperators

private theorem castTensor_comp {n m n' m' n'' m'' : ℕ}
    (hn : n = n') (hm : m = m') (hn' : n' = n'') (hm' : m' = m'')
    (U : MixedInput ℂ n m) :
    castTensor hn' hm' (castTensor hn hm U) = castTensor (hn.trans hn') (hm.trans hm') U := by
  cases hn
  cases hm
  cases hn'
  cases hm'
  rfl

/-- Original component read is unchanged by equality-only tensor transport.
The original record label, component convention and normalization remain. -/
theorem componentRead_cast_label (z w : RecordVariable) (h : z = w)
    (U : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable) :
    componentRead w (castTensor (congrArg leftValence h) (congrArg rightValence h) U) x =
      componentRead z U x := by
  cases h
  rfl

section
variable {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
variable (inner : Fin b → RecordVariable) (v : Fin (a + 1))
variable (V : ∀ h : Fin (a + b), MixedInput ℂ
  (leftValence (wordAt v outer inner h)) (rightValence (wordAt v outer inner h)))
variable (s : ∀ h, Fin (leftValence (outer h) + 1) × Fin (rightValence (outer h) + 1))
variable (t : ∀ h, Fin (leftValence (inner h) + 1) × Fin (rightValence (inner h) + 1))

private theorem external_read (i : Fin a) :
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    componentRead
        (wordAt v outer inner (InlineOccurrenceOrder.equiv v (Fin.castAdd b i)))
        (V (InlineOccurrenceOrder.equiv v (Fin.castAdd b i)))
        (wordAt v (fun h => componentVariable (outer h) (s h))
          (fun h => componentVariable (inner h) (t h))
          (InlineOccurrenceOrder.equiv v (Fin.castAdd b i))) =
      mixedComponent ℂ (leftValence (outer (v.succAbove i)))
        (rightValence (outer (v.succAbove i))) (s (v.succAbove i)).1
          (s (v.succAbove i)).2
          (externalInputs _ _ (fun h => leftValence (inner h))
            (fun h => rightValence (inner h)) U i) := by
  dsimp only
  have hz : wordAt v outer inner (InlineOccurrenceOrder.equiv v (Fin.castAdd b i)) =
      outer (v.succAbove i) := by
    simp only [wordAt, Equiv.symm_apply_apply, Fin.append_left]
  have hx : wordAt v (fun h => componentVariable (outer h) (s h))
      (fun h => componentVariable (inner h) (t h))
      (InlineOccurrenceOrder.equiv v (Fin.castAdd b i)) =
        componentVariable (outer (v.succAbove i)) (s (v.succAbove i)) := by
    simp only [wordAt, Equiv.symm_apply_apply, Fin.append_left]
  rw [hx]
  have hc := componentRead_cast_label _ _ hz
    (V (InlineOccurrenceOrder.equiv v (Fin.castAdd b i)))
    (componentVariable (outer (v.succAbove i)) (s (v.succAbove i)))
  rw [componentRead_componentVariable] at hc
  simpa only [OriginalInsertionInline.pullInline, OriginalInsertionInline.pullInputs,
    externalInputs, castTensor_comp] using hc.symm

private theorem inner_read (i : Fin b) :
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    componentRead
        (wordAt v outer inner (InlineOccurrenceOrder.equiv v (Fin.natAdd a i)))
        (V (InlineOccurrenceOrder.equiv v (Fin.natAdd a i)))
        (wordAt v (fun h => componentVariable (outer h) (s h))
          (fun h => componentVariable (inner h) (t h))
          (InlineOccurrenceOrder.equiv v (Fin.natAdd a i))) =
      mixedComponent ℂ (leftValence (inner i)) (rightValence (inner i)) (t i).1 (t i).2
        (innerInputs _ _ (fun h => leftValence (inner h))
          (fun h => rightValence (inner h)) U i) := by
  dsimp only
  have hz : wordAt v outer inner (InlineOccurrenceOrder.equiv v (Fin.natAdd a i)) =
      inner i := by
    simp only [wordAt, Equiv.symm_apply_apply, Fin.append_right]
  have hx : wordAt v (fun h => componentVariable (outer h) (s h))
      (fun h => componentVariable (inner h) (t h))
      (InlineOccurrenceOrder.equiv v (Fin.natAdd a i)) = componentVariable (inner i) (t i) := by
    simp only [wordAt, Equiv.symm_apply_apply, Fin.append_right]
  rw [hx]
  have hc := componentRead_cast_label _ _ hz
    (V (InlineOccurrenceOrder.equiv v (Fin.natAdd a i))) (componentVariable (inner i) (t i))
  rw [componentRead_componentVariable] at hc
  simpa only [OriginalInsertionInline.pullInline, OriginalInsertionInline.pullInputs,
    innerInputs, castTensor_comp] using hc.symm

/-- The ORIGINAL splice read on EVERY independent inline input factors
as the unchanged external product times the original inner product.
Only the original occurrence equivalence and equality casts are used. -/
theorem splice_componentWordRead :
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    let Vin := innerInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    let Vext := externalInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    componentWordRead (wordAt v outer inner) V
        ((componentWord outer s).take v.val ++ componentWord inner t ++
          (componentWord outer s).drop (v.val + 1)) =
      externalCoordinates outer v s Vext * coordinateProduct inner t Vin := by
  dsimp only
  have hw := wordAt_list v (fun h => componentVariable (outer h) (s h))
    (fun h => componentVariable (inner h) (t h))
  change List.ofFn (wordAt v (fun h => componentVariable (outer h) (s h))
      (fun h => componentVariable (inner h) (t h))) =
    (componentWord outer s).take v.val ++ componentWord inner t ++
      (componentWord outer s).drop (v.val + 1) at hw
  rw [← hw, componentWordRead_ofFn]
  let f : Fin (a + b) → ℂ := fun j => componentRead (wordAt v outer inner j) (V j)
    (wordAt v (fun h => componentVariable (outer h) (s h))
      (fun h => componentVariable (inner h) (t h)) j)
  change (∏ j, f j) = _
  rw [← (InlineOccurrenceOrder.equiv v).prod_comp f, Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    exact external_read outer inner v V s t i
  · apply Finset.prod_congr rfl
    intro i _
    exact inner_read outer inner v V s t i
end

/-- The SAME original fixed-type positional LIST coefficient IS the
ACTUAL original full tensor insertion at its specified Fin position, on
EVERY independent input in prefix/inner/suffix order. No source, span,
mass, purity, normalization or noncancellation premise is supplied. -/
theorem positionPart_actual_inline {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (D : RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ h : Fin (a + b), MixedInput ℂ
      (leftValence (wordAt v outer inner h)) (rightValence (wordAt v outer inner h))) :
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence V
    let Vin := innerInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    let Vext := externalInputs _ _ (fun h => leftValence (inner h))
      (fun h => rightValence (inner h)) U
    orderedCoefficient (wordAt v outer inner) n m
        (fun k => positionPart outer inner v D (P k)) V =
      orderedCoefficient outer n m P
        (insertFamily (fun h => leftValence (outer h)) (fun h => rightValence (outer h)) v
          (leftValence (outer v)) (rightValence (outer v)) rfl rfl
          (orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
            (fun k => D (componentVariable (outer v) k)) Vin) Vext) := by
  dsimp only
  apply mixedComponent_ext
  intro i j
  rw [positionPart_coefficient_read]
  have he := original_inline_coefficient_component outer v inner n m P
    (fun k => D (componentVariable (outer v) k)) V i j
  dsimp only at he
  rw [he]
  simp_rw [splice_componentWordRead]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

end ProjectiveTwistorEinsteinGerms.OriginalInlineListInsertion
end
