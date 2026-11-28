module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingTypeSupport
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCommonCoordinateSpencer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingFamilySpencer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalWordTensorReadback OriginalInnerTypePartition OriginalGeneratorCoefficientSplit
open OriginalAllTypePositions OrderedSpencerRecursion OriginalLeadingTypeSupport
open OriginalCommonCoordinateSpencer OriginalGroupedSpencerCoefficient OrderedSpencerLinear
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/-- Original non-scalar occurrence positions. This set is independent
of the source coordinate, the component label and the derivative direction. -/
def recordPositions (u : List RecordType) : Finset (Fin u.length) := by
  classical
  exact Finset.univ.filter (fun i => representativeWord u i ≠ .inl ())

/-- One original leading position: scalar zero or the unique next-rank
inner type, retaining all native coefficients and ordered input factors. -/
def slotMoment {M : Type*} [AddCommMonoid M] [Module ℂ M] :
    {a : ℕ} → (Fin a → RecordVariable) → Fin a → Index →
      Expansion RecordVariable → (List RecordVariable → M) → M
  | 0, _, v, _, _, _ => Fin.elim0 v
  | _ + 1, outer, v, cd, P, F =>
      match outer v with
      | .inl _ => 0
      | .inr ⟨r, q⟩ => wordMoment
          (positionPart outer (representativeWord [.inr (r + 1, q.1)]) v (leadingGenerator cd) P) F

theorem scalar_slot_moment {M : Type*} [AddCommMonoid M] [Module ℂ M] {a : ℕ}
    (outer : Fin a → RecordVariable) (v : Fin a) (hz : outer v = .inl ()) (cd : Index)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    slotMoment outer v cd P F = 0 := by
  cases a with
  | zero => exact Fin.elim0 v
  | succ a => simp only [slotMoment, hz]

theorem actual_slot_moment {M : Type*} [AddCommMonoid M] [Module ℂ M] {a : ℕ}
    (outer : Fin a → RecordVariable) (v : Fin a) (cd : Index)
    (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (positionAt (leadingGenerator cd) v.val (selectedWords (componentWord outer) P)) F =
      slotMoment outer v cd P F := by
  cases a with
  | zero => exact Fin.elim0 v
  | succ a =>
      cases hz : outer v with
      | inl u =>
          cases u
          simpa only [slotMoment, hz] using scalar_position_moment_zero outer v hz cd P F
      | inr x =>
          rcases x with ⟨r, q⟩
          simpa only [slotMoment, hz] using record_position_moment outer v r q hz cd P F

theorem recordPositions_card_le (u : List RecordType) :
    (recordPositions u).card ≤ u.length := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (recordPositions u))

/-- Common outer type support and non-scalar positions; there is no
inner-type sum or repeated coordinate-specific support construction. -/
def leadingFamilyMoment {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (h : ι → Index) (P : ι → Expansion RecordVariable) (F : List RecordVariable → M)
    (j : ι) (u : List RecordType) : M :=
  ∑ i ∈ recordPositions u, slotMoment (representativeWord u) i (h j) (P j) F

theorem all_positions_eq_records {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (h : ι → Index) (P : ι → Expansion RecordVariable) (F : List RecordVariable → M)
    (j : ι) (u : List RecordType) :
    (∑ i : Fin u.length, slotMoment (representativeWord u) i (h j) (P j) F) =
      leadingFamilyMoment h P F j u := by
  classical
  unfold leadingFamilyMoment
  symm
  apply Finset.sum_subset (Finset.subset_univ (recordPositions u))
  intro i _ hi
  have hz : representativeWord u i = .inl () := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
  exact scalar_slot_moment (representativeWord u) i hz (h j) (P j) F

/-- ENTIRE actual leading derivative, with one common outer support,
each eligible original position summed once and all scalar positions removed. -/
theorem whole_leading_family {ι M : Type*} [Fintype ι] [AddCommMonoid M] [Module ℂ M]
    (h : ι → Index) (P : ι → Expansion RecordVariable) (F : List RecordVariable → M) (j : ι) :
    wordMoment (derive (leadingGenerator (h j)) (P j)) F =
      ∑ u ∈ familyOuterSupport P, leadingFamilyMoment h P F j u := by
  rw [wordMoment_derive_outer_superset (leadingGenerator (h j)) (P j) F _
    (familyOuterSupport_subset P j)]
  apply Finset.sum_congr rfl
  intro u _
  rw [wordMoment_derive_fixed_length (leadingGenerator (h j)) (typedPart u (P j)) F
    u.length (typedPart_length u (P j))]
  simp_rw [← selectedWords_representative u (P j), actual_slot_moment]
  exact all_positions_eq_records h P F j u

def linearLeadingMoment {ι κ : Type*}
    (h : ι → Index) (P : ι → Expansion RecordVariable) (F : List RecordVariable → ℂ)
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) (u : List RecordType) : ℂ :=
  ∑ i ∈ recordPositions u,
    L (fun j => slotMoment (representativeWord u) i (h j) (P j) F) k

theorem linear_whole_leading_family {ι κ : Type*} [Fintype ι]
    (h : ι → Index) (P : ι → Expansion RecordVariable) (F : List RecordVariable → ℂ)
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment (derive (leadingGenerator (h j)) (P j)) F) k =
      ∑ u ∈ familyOuterSupport P, linearLeadingMoment h P F L k u := by
  have hr := funext (whole_leading_family h P F)
  rw [hr, linear_sum_coordinate]
  apply Finset.sum_congr rfl
  intro u _
  exact linear_sum_coordinate (recordPositions u) L _ k

/-- ACTUAL original M/Jstar/double readout, with the same original
averages and source order, on all source-coordinate leading derivatives. -/
theorem actual_spencer_leading_family (n m : ℕ)
    (h : SourceCoordinates n m → Index) (P : SourceCoordinates n m → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (MInput n m (JAdjointInput n m (doubleReadout n m
        (sourceMomentInput n m (fun j => leadingGenerator (h j)) P F))) ab) =
      ∑ u ∈ familyOuterSupport P,
        linearLeadingMoment h P F (spencerLinear n m) (ab, k) u := by
  have ha := actual_spencer_family_decomposition n m (fun j => leadingGenerator (h j)) P F ab k
  have hb := linear_whole_family_decomposition (fun j => leadingGenerator (h j)) P F
    (spencerLinear n m) (ab, k)
  exact ha.trans (hb.symm.trans (linear_whole_leading_family h P F (spencerLinear n m) (ab, k)))

theorem actual_spencer_leading_coefficient {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (h : SourceCoordinates n m → Index) (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (MInput n m (JAdjointInput n m (doubleReadout n m
        (fun b c => orderedCoefficient z n m
          (fun l => derive (leadingGenerator (h (b, c, l))) (P (b, c, l))) V))) ab) =
      ∑ u ∈ familyOuterSupport P,
        linearLeadingMoment h P (componentWordRead z V) (spencerLinear n m) (ab, k) u := by
  have he := actual_spencer_leading_family n m h P (componentWordRead z V) ab k
  rw [sourceMomentInput_coefficient] at he
  exact he

/-- Pointwise generator splitting is additive under the original
derive LIST observation, without asserting a literal LIST concatenation. -/
theorem wordMoment_derive_inner_append {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D E : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) :
    wordMoment (derive (fun z => D z ++ E z) P) F =
      wordMoment (derive D P) F + wordMoment (derive E P) F := by
  unfold wordMoment
  rw [OriginalHQPositionList.derive_positions_sum, OriginalHQPositionList.derive_positions_sum,
    OriginalHQPositionList.derive_positions_sum]
  simp only [List.map_append, List.sum_append, List.sum_map_add]

theorem generator_derive_split {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (R : Family) (cd : Index) (P : Expansion RecordVariable) (F : List RecordVariable → M) :
    wordMoment (derive (generator R cd) P) F =
      wordMoment (derive (leadingGenerator cd) P) F +
        wordMoment (derive (recursiveGenerator R cd) P) F := by
  have hd := funext (generator_append R cd)
  rw [hd, wordMoment_derive_inner_append]

/-- Full HQ derivative = collapsed original leading positions plus
the unchanged lower-Q derivative. No membership or mass premise is introduced. -/
theorem linear_generator_family_split {ι κ : Type*} [Fintype ι]
    (R : ι → Family) (h : ι → Index) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment (derive (generator (R j) (h j)) (P j)) F) k =
      (∑ u ∈ familyOuterSupport P, linearLeadingMoment h P F L k u) +
        L (fun j => wordMoment (derive (recursiveGenerator (R j) (h j)) (P j)) F) k := by
  have hs : (fun j => wordMoment (derive (generator (R j) (h j)) (P j)) F) =
      (fun j => wordMoment (derive (leadingGenerator (h j)) (P j)) F) +
        (fun j => wordMoment (derive (recursiveGenerator (R j) (h j)) (P j)) F) :=
    funext (fun j => generator_derive_split (R j) (h j) (P j) F)
  rw [hs, map_add]
  change L (fun j => wordMoment (derive (leadingGenerator (h j)) (P j)) F) k + _ = _
  rw [linear_whole_leading_family]

/-- Exact original HQ source coefficients through ACTUAL Spencer,
on EVERY independent full tensor input. Only scalar positions and impossible
leading inner types have been removed; the lower-Q term remains explicit. -/
theorem actual_spencer_generator_split {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (R : SourceCoordinates n m → Family) (h : SourceCoordinates n m → Index)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (MInput n m (JAdjointInput n m (doubleReadout n m
        (fun b c => orderedCoefficient z n m
          (fun l => derive (generator (R (b, c, l)) (h (b, c, l))) (P (b, c, l))) V))) ab) =
      (∑ u ∈ familyOuterSupport P, linearLeadingMoment h P (componentWordRead z V)
        (spencerLinear n m) (ab, k) u) +
      spencerLinear n m (fun j => wordMoment
        (derive (recursiveGenerator (R j) (h j)) (P j)) (componentWordRead z V)) (ab, k) := by
  have ha := actual_spencer_coefficient_family z n m (fun j => generator (R j) (h j)) P V ab k
  have hb := linear_whole_family_decomposition (fun j => generator (R j) (h j)) P
    (componentWordRead z V) (spencerLinear n m) (ab, k)
  exact ha.trans (hb.symm.trans (linear_generator_family_split R h P
    (componentWordRead z V) (spencerLinear n m) (ab, k)))

end ProjectiveTwistorEinsteinGerms.OriginalLeadingFamilySpencer
end
