module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPositionListCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalAllTypePositions

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OrderedSpencerRecursion
open scoped BigOperators

/-- An original record of this SAME order/chirality, with zero component
counts. It is only a type representative, not a tensor restriction. -/
def typeRepresentative : RecordType → RecordVariable
  | .inl _ => .inl ()
  | .inr (r, c) => .inr ⟨r, c, (0, 0)⟩

theorem recordType_typeRepresentative (z : RecordType) :
    recordType (typeRepresentative z) = z := by
  rcases z with u | ⟨r, c⟩
  · cases u
    rfl
  · rfl

def representativeWord (v : List RecordType) : Fin v.length → RecordVariable :=
  fun i => typeRepresentative (v.get i)

theorem representativeWord_types (v : List RecordType) :
    List.ofFn (fun i => recordType (representativeWord v i)) = v := by
  simp only [representativeWord, recordType_typeRepresentative]
  exact List.ofFn_get v

/-- The canonical original type word gives EXACTLY the previously
constructed full component fibre, with all negative swaps/scalars retained. -/
theorem selectedWords_representative (v : List RecordType) (P : Expansion RecordVariable) :
    selectedWords (componentWord (representativeWord v)) P = typedPart v P := by
  rw [selectedWords_eq_typedPart, representativeWord_types]

/-- Literal specified-position native LIST. In every use below the
position is a Fin of the DERIVED original word length, so the default
lookup never creates a replacement record label. -/
def positionAt (D : RecordVariable → Expansion RecordVariable) (i : ℕ)
    (P : Expansion RecordVariable) : Expansion RecordVariable :=
  P.flatMap (fun o => (D (o.2.getD i (.inl ()))).map (fun d =>
    (o.1 * d.1, o.2.take i ++ d.2 ++ o.2.drop (i + 1))))

private def positionObservation {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (F : List RecordVariable → M)
    (o : ℂ × List RecordVariable) (i : ℕ) : M :=
  ((D (o.2.getD i (.inl ()))).map (fun d =>
    (o.1 * d.1) • F (o.2.take i ++ d.2 ++ o.2.drop (i + 1)))).sum

private theorem sum_flatMap_map {α β M : Type*} [AddCommMonoid M]
    (L : List α) (G : α → List β) (F : β → M) :
    ((L.flatMap G).map F).sum = (L.map (fun x => ((G x).map F).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem wordMoment_positionAt {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (i : ℕ)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (positionAt D i P) F =
      (P.map (fun o => positionObservation D F o i)).sum := by
  unfold wordMoment positionAt
  rw [sum_flatMap_map]
  simp only [List.map_map, Function.comp_def, positionObservation]

private theorem sum_list_finite_swap {α β M : Type*} [Fintype β] [AddCommMonoid M]
    (L : List α) (F : α → β → M) :
    (L.map (fun x => ∑ i, F x i)).sum = ∑ i, (L.map (fun x => F x i)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem positions_of_length {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (F : List RecordVariable → M)
    (o : ℂ × List RecordVariable) (L : ℕ) (hlen : o.2.length = L) :
    ((List.finRange o.2.length).map (fun i => ((D (o.2.get i)).map (fun d =>
      (o.1 * d.1) • F (o.2.take i.val ++ d.2 ++ o.2.drop (i.val + 1)))).sum)).sum =
      ∑ i : Fin L, positionObservation D F o i.val := by
  subst L
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  unfold positionObservation
  rw [List.getD_eq_get o.2 (.inl ()) i]

/-- All original eligible positions of a constant-length LIST are SUMMED,
not averaged. Empty words and zero/duplicate coefficients are included. -/
theorem wordMoment_derive_fixed_length {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) (L : ℕ)
    (hlen : ∀ o ∈ P, o.2.length = L) :
    wordMoment (derive D P) F = ∑ i : Fin L, wordMoment (positionAt D i.val P) F := by
  calc
    _ = (P.map (fun o => ((List.finRange o.2.length).map (fun i =>
        ((D (o.2.get i)).map (fun d =>
          (o.1 * d.1) • F (o.2.take i.val ++ d.2 ++ o.2.drop (i.val + 1)))).sum)).sum)).sum :=
      OriginalHQPositionList.derive_positions_sum D P (fun t => t.1 • F t.2)
    _ = (P.map (fun o => ∑ i : Fin L, positionObservation D F o i.val)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro o ho
      exact positions_of_length D F o L (hlen o ho)
    _ = ∑ i : Fin L, (P.map (fun o => positionObservation D F o i.val)).sum :=
      sum_list_finite_swap P _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (wordMoment_positionAt D i.val P F).symm

theorem typedPart_length (v : List RecordType) (P : Expansion RecordVariable)
    (o : ℂ × List RecordVariable) (ho : o ∈ typedPart v P) : o.2.length = v.length := by
  classical
  have he : typeWord o.2 = v := by
    have hf := (List.mem_filter.mp ho).2
    simpa only [decide_eq_true_eq] using hf
  have hl := congrArg List.length he
  simpa only [typeWord, List.length_map] using hl

/-- Exact outer-type partition of the ACTUAL native derive LIST under
any linear word observation. It does not require collecting polynomial
monomials or a noncancellation/span/mass witness premise. -/
theorem wordMoment_derive_outer_types {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (derive D P) F =
      ∑ v ∈ typeSupport P, wordMoment (derive D (typedPart v P)) F := by
  let G : (ℂ × List RecordVariable) → M := fun o =>
    ((List.finRange o.2.length).map (fun i => ((D (o.2.get i)).map (fun d =>
      (o.1 * d.1) • F (o.2.take i.val ++ d.2 ++ o.2.drop (i.val + 1)))).sum)).sum
  calc
    _ = (P.map G).sum :=
      OriginalHQPositionList.derive_positions_sum D P (fun t => t.1 • F t.2)
    _ = ∑ v ∈ typeSupport P, ((typedPart v P).map G).sum := (sum_typedParts P G).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact (OriginalHQPositionList.derive_positions_sum D (typedPart v P)
        (fun t => t.1 • F t.2)).symm

/-- Whole native derivative = ALL original outer type fibres and ALL
their eligible positions, with exact coefficient/term multiplicity.
The constant lengths and valid Fin positions are DERIVED, not assumed. -/
theorem wordMoment_derive_outer_types_positions {M : Type*}
    [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (derive D P) F = ∑ v ∈ typeSupport P,
      ∑ i : Fin v.length, wordMoment (positionAt D i.val (typedPart v P)) F := by
  rw [wordMoment_derive_outer_types]
  apply Finset.sum_congr rfl
  intro v _
  exact wordMoment_derive_fixed_length D (typedPart v P) F v.length (typedPart_length v P)

/-- Direct ALL-type/ALL-position accounting for the original finite-stage
HQ source, every rank and original row/chirality with independent Lambda. -/
theorem original_HQ_outer_types_positions {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (h k : Index) (r : ℕ) (q : ProjectionRow r) (F : List RecordVariable → M) :
    wordMoment (derive (generator (stage r) k) (recursiveWord h r q)) F =
      ∑ v ∈ typeSupport (recursiveWord h r q), ∑ i : Fin v.length,
        wordMoment (positionAt (generator (stage r) k) i.val
          (typedPart v (recursiveWord h r q))) F :=
  wordMoment_derive_outer_types_positions (generator (stage r) k) (recursiveWord h r q) F

end ProjectiveTwistorEinsteinGerms.OriginalAllTypePositions
end
