module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalAllTypePositions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalInnerTypePartition

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalAllTypePositions OrderedSpencerRecursion
open scoped BigOperators

/-- A finite support common to EVERY original component of this selected
record type. No inner-support or noncancellation witness is supplied. -/
def innerTypeSupport (z : RecordVariable) (D : RecordVariable → Expansion RecordVariable) :
    Finset (List RecordType) := by
  classical
  exact Finset.univ.biUnion (fun s : Fin (leftValence z + 1) × Fin (rightValence z + 1) =>
    typeSupport (D (componentVariable z s)))

theorem innerTypeSupport_contains (z : RecordVariable)
    (D : RecordVariable → Expansion RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1))
    (t : ℂ × List RecordVariable) (ht : t ∈ D (componentVariable z s)) :
    typeWord t.2 ∈ innerTypeSupport z D := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨s, Finset.mem_univ _, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem typedPart_empty_of_not_support (P : Expansion RecordVariable) (u : List RecordType)
    (hu : u ∉ typeSupport P) : typedPart u P = [] := by
  classical
  cases heq : typedPart u P with
  | nil => rfl
  | cons t L =>
    exfalso
    apply hu
    have ht : t ∈ typedPart u P := by
      rw [heq]
      exact List.mem_cons_self
    have hP := (List.mem_filter.mp ht).1
    have he : typeWord t.2 = u := by
      have hf := (List.mem_filter.mp ht).2
      simpa only [decide_eq_true_eq] using hf
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, hP, he⟩)

/-- Any finite covering support gives the SAME original word moment.
Coverage is proved from the constructed common support in applications. -/
theorem wordMoment_type_cover {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P : Expansion RecordVariable) (S : Finset (List RecordType))
    (F : List RecordVariable → M) (hcover : ∀ t ∈ P, typeWord t.2 ∈ S) :
    wordMoment P F = ∑ u ∈ S, wordMoment (typedPart u P) F := by
  classical
  have hsub : typeSupport P ⊆ S := by
    intro u hu
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rw [← he]
    exact hcover t ht
  calc
    _ = ∑ u ∈ typeSupport P, wordMoment (typedPart u P) F :=
      (sum_typedParts P (fun t => t.1 • F t.2)).symm
    _ = _ := by
      apply Finset.sum_subset hsub
      intro u _ hu
      simp only [typedPart_empty_of_not_support P u hu, wordMoment, List.map_nil, List.sum_nil]

theorem componentWord_getD_default {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1))
    (v : Fin (a + 1)) (d : RecordVariable) :
    (componentWord outer s).getD v.val d = componentVariable (outer v) (s v) := by
  have hv : v.val < (componentWord outer s).length := by
    simpa only [componentWord, List.length_ofFn] using v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  simp only [componentWord, List.getElem_ofFn]

private theorem moment_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P Q : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (P ++ Q) F = wordMoment P F + wordMoment Q F := by
  simp only [wordMoment, List.map_append, List.sum_append]

private theorem moment_flatMap {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (L : List α) (G : α → Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (L.flatMap G) F = (L.map (fun x => wordMoment (G x) F)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, moment_append, List.map_cons, List.sum_cons, ih]

private theorem moment_scaled_map {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (P : Expansion RecordVariable) (c : ℂ) (g : List RecordVariable → List RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (P.map (fun t => (c * t.1, g t.2))) F =
      c • wordMoment P (fun w => F (g w)) := by
  induction P with
  | nil => simp [wordMoment]
  | cons t P ih =>
    change (c * t.1) • F (g t.2) + wordMoment (P.map (fun t => (c * t.1, g t.2))) F =
      c • (t.1 • F (g t.2) + wordMoment P (fun w => F (g w)))
    rw [ih, smul_add, smul_smul]

/-- One original outer fibre at its SAME native position, before inner
type selection. Every component and the original coefficient product remain. -/
theorem wordMoment_positionAt_selected {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (positionAt D v.val (selectedWords (componentWord outer) P)) F =
      ∑ s : (∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)),
        wordCoefficient P (componentWord outer s) •
          wordMoment (D (componentVariable (outer v) (s v)))
            (fun u => F ((componentWord outer s).take v.val ++ u ++
              (componentWord outer s).drop (v.val + 1))) := by
  classical
  have hmap (o : ℂ × List RecordVariable) :
      wordMoment ((D (o.2.getD v.val (.inl ()))).map (fun d =>
        (o.1 * d.1, o.2.take v.val ++ d.2 ++ o.2.drop (v.val + 1)))) F =
      o.1 • wordMoment (D (o.2.getD v.val (.inl ())))
        (fun u => F (o.2.take v.val ++ u ++ o.2.drop (v.val + 1))) :=
    moment_scaled_map _ o.1 (fun u => o.2.take v.val ++ u ++ o.2.drop (v.val + 1)) F
  rw [positionAt, moment_flatMap]
  simp_rw [hmap]
  change wordMoment (selectedWords (componentWord outer) P)
    (fun w => wordMoment (D (w.getD v.val (.inl ())))
      (fun u => F (w.take v.val ++ u ++ w.drop (v.val + 1)))) = _
  rw [wordMoment_selected _ (componentWord_injective outer)]
  simp_rw [componentWord_getD_default]

/-- ALL inner type fibres for one original outer fibre/position. The
finite common inner support and its coverage are CONSTRUCTED, not assumed. -/
theorem wordMoment_positionAt_inner_types {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (positionAt D v.val (selectedWords (componentWord outer) P)) F =
      ∑ u ∈ innerTypeSupport (outer v) D,
        wordMoment (positionPart outer (representativeWord u) v D P) F := by
  classical
  have hp (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)) :
      wordMoment (D (componentVariable (outer v) (s v)))
        (fun u => F ((componentWord outer s).take v.val ++ u ++
          (componentWord outer s).drop (v.val + 1))) =
        ∑ u ∈ innerTypeSupport (outer v) D,
          wordMoment (typedPart u (D (componentVariable (outer v) (s v))))
            (fun w => F ((componentWord outer s).take v.val ++ w ++
              (componentWord outer s).drop (v.val + 1))) :=
    wordMoment_type_cover _ _ _ (innerTypeSupport_contains (outer v) D (s v))
  rw [wordMoment_positionAt_selected]
  simp_rw [hp, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [← selectedWords_representative u,
    wordMoment_selected _ (componentWord_injective (representativeWord u)),
    Finset.smul_sum, smul_smul]
  exact (wordMoment_positionPart outer (representativeWord u) v D P F).symm

/-- The explicit finite inner/position formula for one original outer
type. Empty outer words have NO positions and contribute zero. -/
def allTypedPositionMoment {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) : List RecordType → M
  | [] => 0
  | z :: zs => ∑ i : Fin (zs.length + 1),
      ∑ u ∈ innerTypeSupport (representativeWord (z :: zs) i) D,
        wordMoment (positionPart (representativeWord (z :: zs)) (representativeWord u) i D P) F

/-- ENTIRE original derivative = ALL outer types, ALL original positions
and ALL inner types. Exact native multiplicities and coefficient products
remain; only additive summands are regrouped, never ordered input factors. -/
theorem wordMoment_derive_all_typed_positions {M : Type*}
    [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (derive D P) F =
      ∑ v ∈ typeSupport P, allTypedPositionMoment D P F v := by
  rw [wordMoment_derive_outer_types_positions]
  apply Finset.sum_congr rfl
  intro v _
  cases v with
  | nil => simp [allTypedPositionMoment]
  | cons z zs =>
    unfold allTypedPositionMoment
    apply Finset.sum_congr rfl
    intro i _
    rw [← selectedWords_representative (z :: zs) P]
    exact wordMoment_positionAt_inner_types (representativeWord (z :: zs)) i D P F

/-- Original finite-stage HQ, BOTH chiralities and every original row:
the whole source is the exact finite sum of the actual typed position pieces. -/
theorem original_HQ_all_typed_positions {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (h k : Index) (r : ℕ) (q : ProjectionRow r) (F : List RecordVariable → M) :
    wordMoment (derive (generator (stage r) k) (recursiveWord h r q)) F =
      ∑ v ∈ typeSupport (recursiveWord h r q),
        allTypedPositionMoment (generator (stage r) k) (recursiveWord h r q) F v :=
  wordMoment_derive_all_typed_positions (generator (stage r) k) (recursiveWord h r q) F

end ProjectiveTwistorEinsteinGerms.OriginalInnerTypePartition
end
