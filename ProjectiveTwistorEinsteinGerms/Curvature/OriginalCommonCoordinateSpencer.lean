module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalInnerTypePartition
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalWordTensorReadback
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalFinalTypeCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCommonCoordinateSpencer

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalAllTypePositions OriginalInnerTypePartition OriginalWordTensorReadback
open OrderedSpencerLinear ActualSpencerFullTensor ActualSpencerAdjoint
open ActualSpencerComplementaryInverse OriginalUpperRowsTensorBridge
open scoped BigOperators

def familyOuterSupport {ι : Type*} [Fintype ι] (P : ι → Expansion RecordVariable) :
    Finset (List RecordType) := by
  classical
  exact Finset.univ.biUnion (fun j => typeSupport (P j))

theorem familyOuterSupport_subset {ι : Type*} [Fintype ι]
    (P : ι → Expansion RecordVariable) (j : ι) : typeSupport (P j) ⊆ familyOuterSupport P := by
  classical
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩

def familyInnerSupport {ι : Type*} [Fintype ι] (z : RecordVariable)
    (D : ι → RecordVariable → Expansion RecordVariable) : Finset (List RecordType) := by
  classical
  exact Finset.univ.biUnion (fun j => innerTypeSupport z (D j))

theorem familyInnerSupport_subset {ι : Type*} [Fintype ι] (z : RecordVariable)
    (D : ι → RecordVariable → Expansion RecordVariable) (j : ι) :
    innerTypeSupport z (D j) ⊆ familyInnerSupport z D := by
  classical
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩

theorem wordMoment_derive_outer_superset {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) (S : Finset (List RecordType)) (hS : typeSupport P ⊆ S) :
    wordMoment (derive D P) F = ∑ v ∈ S, wordMoment (derive D (typedPart v P)) F := by
  classical
  rw [wordMoment_derive_outer_types]
  apply Finset.sum_subset hS
  intro v _ hv
  rw [typedPart_empty_of_not_support P v hv]
  rfl

/-- Enlarge to one common finite inner support, preserving exact native
position multiplicity. The family construction below proves the inclusion. -/
theorem wordMoment_positionAt_inner_superset {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a : ℕ} (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (D : RecordVariable → Expansion RecordVariable) (P : Expansion RecordVariable)
    (F : List RecordVariable → M) (S : Finset (List RecordType))
    (hS : innerTypeSupport (outer v) D ⊆ S) :
    wordMoment (positionAt D v.val (selectedWords (componentWord outer) P)) F =
      ∑ u ∈ S, wordMoment (positionPart outer (representativeWord u) v D P) F := by
  classical
  have hp (s : ∀ i, Fin (leftValence (outer i) + 1) × Fin (rightValence (outer i) + 1)) :
      wordMoment (D (componentVariable (outer v) (s v)))
        (fun u => F ((componentWord outer s).take v.val ++ u ++
          (componentWord outer s).drop (v.val + 1))) =
        ∑ u ∈ S, wordMoment (typedPart u (D (componentVariable (outer v) (s v))))
          (fun w => F ((componentWord outer s).take v.val ++ w ++
            (componentWord outer s).drop (v.val + 1))) :=
    wordMoment_type_cover _ _ _ (fun t ht => hS (innerTypeSupport_contains (outer v) D (s v) t ht))
  rw [wordMoment_positionAt_selected]
  simp_rw [hp, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [← selectedWords_representative u,
    wordMoment_selected _ (componentWord_injective (representativeWord u)),
    Finset.smul_sum, smul_smul]
  exact (wordMoment_positionPart outer (representativeWord u) v D P F).symm

/-- All coordinates use the SAME outer/position/inner index sets. Empty
outer words have no positions. Only additive summands are regrouped. -/
def familyTypedMoment {ι M : Type*} [Fintype ι] [AddCommMonoid M] [Module ℂ M]
    (D : ι → RecordVariable → Expansion RecordVariable) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → M) (j : ι) : List RecordType → M
  | [] => 0
  | z :: zs => ∑ i : Fin (zs.length + 1),
      ∑ u ∈ familyInnerSupport (representativeWord (z :: zs) i) D,
        wordMoment (positionPart (representativeWord (z :: zs)) (representativeWord u)
          i (D j) (P j)) F

theorem whole_family_decomposition {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module ℂ M]
    (D : ι → RecordVariable → Expansion RecordVariable) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → M) (j : ι) :
    wordMoment (derive (D j) (P j)) F =
      ∑ v ∈ familyOuterSupport P, familyTypedMoment D P F j v := by
  rw [wordMoment_derive_outer_superset (D j) (P j) F _ (familyOuterSupport_subset P j)]
  apply Finset.sum_congr rfl
  intro v _
  rw [wordMoment_derive_fixed_length (D j) (typedPart v (P j)) F v.length
    (typedPart_length v (P j))]
  cases v with
  | nil => simp [familyTypedMoment]
  | cons z zs =>
    unfold familyTypedMoment
    apply Finset.sum_congr rfl
    intro i _
    rw [← selectedWords_representative (z :: zs) (P j)]
    exact wordMoment_positionAt_inner_superset (representativeWord (z :: zs)) i (D j) (P j) F
      _ (familyInnerSupport_subset (representativeWord (z :: zs) i) D j)

theorem linear_sum_coordinate {α ι κ : Type*} (S : Finset α)
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (f : α → ι → ℂ) (k : κ) :
    L (fun j => ∑ x ∈ S, f x j) k = ∑ x ∈ S, L (f x) k := by
  have hf : (fun j => ∑ x ∈ S, f x j) = ∑ x ∈ S, f x := by
    funext j
    simp only [Finset.sum_apply]
  rw [hf, map_sum, Finset.sum_apply]

def linearFamilyTypedMoment {ι κ : Type*} [Fintype ι]
    (D : ι → RecordVariable → Expansion RecordVariable) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    List RecordType → ℂ
  | [] => 0
  | z :: zs => ∑ i : Fin (zs.length + 1),
      ∑ u ∈ familyInnerSupport (representativeWord (z :: zs) i) D,
        L (fun j => wordMoment
          (positionPart (representativeWord (z :: zs)) (representativeWord u) i (D j) (P j)) F) k

/-- The SAME finite index sets pass through any original finite complex
linear coordinate map. No coordinate-dependent support is silently used. -/
theorem linear_whole_family_decomposition {ι κ : Type*} [Fintype ι]
    (D : ι → RecordVariable → Expansion RecordVariable) (P : ι → Expansion RecordVariable)
    (F : List RecordVariable → ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment (derive (D j) (P j)) F) k =
      ∑ v ∈ familyOuterSupport P, linearFamilyTypedMoment D P F L k v := by
  have hr : (fun j => wordMoment (derive (D j) (P j)) F) =
      (fun j => ∑ v ∈ familyOuterSupport P, familyTypedMoment D P F j v) :=
    funext (whole_family_decomposition D P F)
  rw [hr, linear_sum_coordinate]
  apply Finset.sum_congr rfl
  intro v _
  cases v with
  | nil =>
    simpa only [familyTypedMoment, linearFamilyTypedMoment, Pi.zero_def] using
      congrFun (map_zero L) k
  | cons z zs =>
    unfold familyTypedMoment linearFamilyTypedMoment
    calc
      _ = ∑ i : Fin (zs.length + 1), L (fun j =>
          ∑ u ∈ familyInnerSupport (representativeWord (z :: zs) i) D,
            wordMoment (positionPart (representativeWord (z :: zs)) (representativeWord u)
              i (D j) (P j)) F) k := linear_sum_coordinate Finset.univ L _ k
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact linear_sum_coordinate (familyInnerSupport (representativeWord (z :: zs) i) D) L _ k

/-- The original unrescaled full source tensor reconstructed from its
actual native component LIST moments. -/
def sourceMomentInput (n m : ℕ)
    (D : SourceCoordinates n m → RecordVariable → Expansion RecordVariable)
    (P : SourceCoordinates n m → Expansion RecordVariable) (F : List RecordVariable → ℂ) :
    Index → Index → MixedInput ℂ n m :=
  sourceInputLinear n m (fun s => wordMoment (derive (D s) (P s)) F)

/-- On every independent original input, this IS the same existing
orderedCoefficient of the native source lists, not an assumed source field. -/
theorem sourceMomentInput_coefficient {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (D : SourceCoordinates n m → RecordVariable → Expansion RecordVariable)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    sourceMomentInput n m D P (componentWordRead z V) =
      (fun b c => orderedCoefficient z n m (fun k => derive (D (b, c, k)) (P (b, c, k))) V) := by
  funext b c
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component_read]
  exact mixedComponent_inverse ℂ n m _ i j

/-- The ACTUAL original MInput/JAdjointInput/doubleReadout, including
all original basis/normalization conventions, commutes with the common
typed decomposition. Original source order is unchanged. -/
theorem actual_spencer_family_decomposition (n m : ℕ)
    (D : SourceCoordinates n m → RecordVariable → Expansion RecordVariable)
    (P : SourceCoordinates n m → Expansion RecordVariable) (F : List RecordVariable → ℂ)
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
        (MInput n m (JAdjointInput n m (doubleReadout n m (sourceMomentInput n m D P F))) ab) =
      ∑ v ∈ familyOuterSupport P,
        linearFamilyTypedMoment D P F (spencerLinear n m) (ab, k) v := by
  have hs : (fun s => wordMoment (derive (D s) (P s)) F) =
      (fun s : SourceCoordinates n m => mixedComponent ℂ n m s.2.2.1 s.2.2.2
        (sourceMomentInput n m D P F s.1 s.2.1)) := by
    funext s
    exact (mixedComponent_inverse ℂ n m
      (fun l => wordMoment (derive (D (s.1, s.2.1, l)) (P (s.1, s.2.1, l))) F)
      s.2.2.1 s.2.2.2).symm
  have he := linear_whole_family_decomposition D P F (spencerLinear n m) (ab, k)
  rw [hs, spencerLinear_actual n m (sourceMomentInput n m D P F) ab k] at he
  exact he

/-- Same actual Spencer statement directly on original full tensor
source coefficients, for EVERY independent input. No source/span/mass
witness, diagonal restriction or component rescaling is an input. -/
theorem actual_spencer_coefficient_family {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (D : SourceCoordinates n m → RecordVariable → Expansion RecordVariable)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
        (MInput n m (JAdjointInput n m (doubleReadout n m
          (fun b c => orderedCoefficient z n m
            (fun l => derive (D (b, c, l)) (P (b, c, l))) V))) ab) =
      ∑ v ∈ familyOuterSupport P,
        linearFamilyTypedMoment D P (componentWordRead z V) (spencerLinear n m) (ab, k) v := by
  have he := actual_spencer_family_decomposition n m D P (componentWordRead z V) ab k
  rw [sourceMomentInput_coefficient] at he
  exact he

/-- A positional piece with a mismatched final type contributes zero
through every original finite linear coordinate map. All source coordinates
use the same mismatch test and retain their original word order. -/
theorem linear_mismatched_position_zero {a b c : ℕ} {ι κ : Type*}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin c → RecordVariable)
    (D : ι → RecordVariable → Expansion RecordVariable) (P : ι → Expansion RecordVariable)
    (h : List.ofFn (fun i => recordType (z i)) ≠
      List.ofFn (fun i => recordType (InlineCoefficientTransport.wordAt v outer inner i)))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (k : κ) :
    L (fun j => wordMoment (positionPart outer inner v (D j) (P j))
      (componentWordRead z V)) k = 0 := by
  have hz (j : ι) :
      wordMoment (positionPart outer inner v (D j) (P j)) (componentWordRead z V) = 0 := by
    have he := OriginalFinalTypeCoefficient.positionPart_mismatched_type_zero
      outer inner v z (D j) 0 0 (fun _ => P j) h V
    have hc := congrArg (mixedComponent ℂ 0 0 (0 : Fin 1) (0 : Fin 1)) he
    simpa only [orderedCoefficient_component_read, map_zero] using hc
  have he : (fun j => wordMoment (positionPart outer inner v (D j) (P j))
      (componentWordRead z V)) = (0 : ι → ℂ) := funext hz
  rw [he]
  exact congrFun (map_zero L) k

end ProjectiveTwistorEinsteinGerms.OriginalCommonCoordinateSpencer
end
