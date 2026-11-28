module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalInlineListInsertion
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedTypePartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFinalTypeCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalInlineListInsertion
open AtomicFreeFactorExtension ActualContractionTensor DiagramBlockEmbedding
open OuterPairRepresentationCore InlineCoefficientTransport ActualABCAssembly ABCAtomicMass
open scoped BigOperators

/-- Original record type determines both physical spin ranks; component
counts are not part of the input type. The scalar retains rank zero. -/
theorem valences_eq_of_recordType (z w : RecordVariable) (h : recordType z = recordType w) :
    (leftValence z, rightValence z) = (leftValence w, rightValence w) := by
  rcases z with u | ⟨r, c, k⟩
  · rcases w with v | ⟨j, d, l⟩
    · cases u
      cases v
      rfl
    · cases h
  · rcases w with v | ⟨j, d, l⟩
    · cases h
    · have he : (r, c) = (j, d) := Sum.inr.inj h
      have hr : r = j := congrArg Prod.fst he
      subst j
      have hc : c = d := congrArg Prod.snd he
      subst d
      rfl

/-- Changing only the dummy component label preserves every original
component read after equality-only rank transport, including negative swap. -/
theorem componentRead_type_cast (z w : RecordVariable) (h : recordType z = recordType w)
    (U : MixedInput ℂ (leftValence z) (rightValence z)) (x : RecordVariable) :
    componentRead w
        (castTensor (congrArg Prod.fst (valences_eq_of_recordType z w h))
          (congrArg Prod.snd (valences_eq_of_recordType z w h)) U) x = componentRead z U x := by
  rcases z with u | ⟨r, c, k⟩
  · rcases w with v | ⟨j, d, l⟩
    · cases u
      cases v
      rfl
    · cases h
  · rcases w with v | ⟨j, d, l⟩
    · cases h
    · have he : (r, c) = (j, d) := Sum.inr.inj h
      have hr : r = j := congrArg Prod.fst he
      subst j
      have hc : c = d := congrArg Prod.snd he
      subst d
      rfl

def pullTypeInputs {a : ℕ} (z w : Fin a → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)) := fun i =>
  castTensor (congrArg Prod.fst (valences_eq_of_recordType (z i) (w i) (h i))).symm
    (congrArg Prod.snd (valences_eq_of_recordType (z i) (w i) (h i))).symm (V i)

/-- An incompatible ORIGINAL ordered type word has zero coefficient on
every full input. This includes different arities and scalar occurrences. -/
theorem componentWordRead_ne_type {a : ℕ} (z : Fin a → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (u : List RecordVariable) (h : typeWord u ≠ List.ofFn (fun i => recordType (z i))) :
    componentWordRead z V u = 0 := by
  classical
  unfold componentWordRead
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro he
  apply h
  rw [he, componentWord_typeWord]

theorem componentWordRead_type_transport {a : ℕ} (z w : Fin a → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i))
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i)))
    (u : List RecordVariable) :
    componentWordRead z (pullTypeInputs z w h V) u = componentWordRead w V u := by
  classical
  by_cases hu : u.length = a
  · subst a
    have hz := componentWordRead_ofFn z u.get (pullTypeInputs z w h V)
    have hw := componentWordRead_ofFn w u.get V
    rw [List.ofFn_get] at hz hw
    rw [hz, hw]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [pullTypeInputs] using
      componentRead_type_cast (w i) (z i) (h i).symm (V i) (u.get i)
  · have hz : typeWord u ≠ List.ofFn (fun i => recordType (z i)) := by
      intro he
      apply hu
      simpa only [typeWord, List.length_map, List.length_ofFn] using congrArg List.length he
    have hw : typeWord u ≠ List.ofFn (fun i => recordType (w i)) := by
      intro he
      apply hu
      simpa only [typeWord, List.length_map, List.length_ofFn] using congrArg List.length he
    rw [componentWordRead_ne_type z _ u hz, componentWordRead_ne_type w _ u hw]

/-- The SAME grouped tensor coefficient on every independent full input.
Only rank equalities change its input presentation; no rescaling occurs. -/
theorem orderedCoefficient_type_transport {a : ℕ} (z w : Fin a → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i)) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
    orderedCoefficient w n m P V = orderedCoefficient z n m P (pullTypeInputs z w h V) := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, orderedCoefficient_component_read]
  unfold wordMoment
  simp_rw [componentWordRead_type_transport]

theorem splice_typeWord {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1))
    (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
    (t : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)) :
    typeWord ((componentWord outer s).take v.val ++ componentWord inner t ++
        (componentWord outer s).drop (v.val + 1)) =
      List.ofFn (fun i => recordType (wordAt v outer inner i)) := by
  have hw := wordAt_list v (fun i => componentVariable (outer i) (s i))
    (fun i => componentVariable (inner i) (t i))
  change List.ofFn (wordAt v (fun i => componentVariable (outer i) (s i))
    (fun i => componentVariable (inner i) (t i))) =
      (componentWord outer s).take v.val ++ componentWord inner t ++
        (componentWord outer s).drop (v.val + 1) at hw
  rw [← hw]
  unfold typeWord
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_def]
  unfold wordAt
  generalize (InlineOccurrenceOrder.equiv v).symm j = q
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · simp only [Fin.append_left, recordType_componentVariable]
  · simp only [Fin.append_right, recordType_componentVariable]

/-- Every literal term in the original positional piece has exactly the
spliced ordered type word, even if its coefficient is zero. -/
theorem positionPart_typeWord {a b : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1))
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (q : ℂ × List RecordVariable) (hq : q ∈ positionPart outer inner v D P) :
    typeWord q.2 = List.ofFn (fun i => recordType (wordAt v outer inner i)) := by
  classical
  obtain ⟨o, ho, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
  have ho' : ∃ s, componentWord outer s = o.2 := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp ho).2
  have hu' : ∃ t, componentWord inner t = u.2 := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hu).2
  obtain ⟨s, hs⟩ := ho'
  obtain ⟨t, ht⟩ := hu'
  change typeWord (o.2.take v.val ++ u.2 ++ o.2.drop (v.val + 1)) = _
  rw [← hs, ← ht]
  exact splice_typeWord outer inner v s t

theorem matching_type_word_arity {a b : ℕ} (z : Fin a → RecordVariable)
    (w : Fin b → RecordVariable)
    (h : List.ofFn (fun i => recordType (z i)) = List.ofFn (fun i => recordType (w i))) : a = b := by
  simpa only [List.length_ofFn] using congrArg List.length h

/-- ALL target arities: an unmatched positional piece contributes zero
to the original full tensor coefficient. No cancellation is required. -/
theorem positionPart_mismatched_type_zero {a b c : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D : RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (h : List.ofFn (fun i => recordType (z i)) ≠
      List.ofFn (fun i => recordType (wordAt v outer inner i)))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z n m (fun k => positionPart outer inner v D (P k)) V = 0 := by
  classical
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read, wordMoment_positionPart]
  have hz (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
      (t : ∀ i, Fin (leftValence (inner i) + 1) × Fin (rightValence (inner i) + 1)) :
      componentWordRead z V ((componentWord outer s).take v.val ++ componentWord inner t ++
          (componentWord outer s).drop (v.val + 1)) = 0 := by
    apply componentWordRead_ne_type
    rw [splice_typeWord]
    exact h.symm
  simp only [hz, smul_zero, Finset.sum_const_zero, map_zero]

/-- A matched final type word gives the ACTUAL insertion on all full
target inputs, after equality-only ranks and original occurrence transport. -/
theorem positionPart_matching_actual {a b : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin (a + b) → RecordVariable)
    (h : ∀ i, recordType (wordAt v outer inner i) = recordType (z i))
    (D : RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : (Fin (n + 1) × Fin (m + 1)) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    let W := pullTypeInputs (wordAt v outer inner) z h V
    let U := OriginalInsertionInline.pullInline v outer inner leftValence rightValence W
    let Vin := innerInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U
    let Vext := externalInputs _ _ (fun i => leftValence (inner i))
      (fun i => rightValence (inner i)) U
    orderedCoefficient z n m (fun k => positionPart outer inner v D (P k)) V =
      orderedCoefficient outer n m P
        (insertFamily (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) v
          (leftValence (outer v)) (rightValence (outer v)) rfl rfl
          (orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
            (fun k => D (componentVariable (outer v) k)) Vin) Vext) := by
  dsimp only
  rw [orderedCoefficient_type_transport (wordAt v outer inner) z h]
  exact positionPart_actual_inline outer inner v D n m P _

/-- The original three ABC spans and BOTH raw and original Spencer-scaled
atomic masses transport exactly with the same ordered input types. This
does not assert that the original recursive Q coefficients already lie in them. -/
theorem exists_type_ABC_same {a : ℕ} (z w : Fin a → RecordVariable)
    (h : ∀ i, recordType (z i) = recordType (w i)) {n m : ℕ}
    (E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m) :
    ∃ T : Blocks (fun i => leftValence (w i)) (fun i => rightValence (w i)) n m,
      (∀ V, assemble T V = assemble E (pullTypeInputs z w h V)) ∧
      (∀ V, assemble (ABCSpencerMass.scale T) V =
        assemble (ABCSpencerMass.scale E) (pullTypeInputs z w h V)) ∧
      mass T = mass E ∧ mass (ABCSpencerMass.scale T) = mass (ABCSpencerMass.scale E) := by
  have hp : (fun i => leftValence (z i)) = (fun i => leftValence (w i)) :=
    funext (fun i => congrArg Prod.fst (valences_eq_of_recordType (z i) (w i) (h i)))
  have hq : (fun i => rightValence (z i)) = (fun i => rightValence (w i)) :=
    funext (fun i => congrArg Prod.snd (valences_eq_of_recordType (z i) (w i) (h i)))
  obtain ⟨T, he, hs, hm, hsm⟩ := OriginalInsertionInline.exists_reindex_same
    (Equiv.refl (Fin a)) _ _ _ _ hp hq E
  have hpull (V : ∀ i, MixedInput ℂ (leftValence (w i)) (rightValence (w i))) :
      OriginalInsertionInline.pullInputs (Equiv.refl (Fin a))
        (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (fun i => leftValence (w i)) (fun i => rightValence (w i)) hp hq V =
          pullTypeInputs z w h V := by
    funext i
    rfl
  refine ⟨T, ?_, ?_, hm, hsm⟩
  · intro V
    exact (he V).trans (congrArg (assemble E) (hpull V))
  · intro V
    exact (hs V).trans (congrArg (assemble (ABCSpencerMass.scale E)) (hpull V))

end ProjectiveTwistorEinsteinGerms.OriginalFinalTypeCoefficient
end
