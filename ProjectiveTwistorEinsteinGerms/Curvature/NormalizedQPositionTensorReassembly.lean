module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCoefficientRecurrence
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingPositionInput

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQPositionTensorReassembly

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient OriginalWordTensorReadback
open OriginalAllTypePositions OrderedSpencerRecursion
open OriginalGeneratorCoefficientSplit OriginalCommonCoordinateSpencer OriginalLeadingFamilySpencer
open OriginalNonlinearPositiveRankPositions OriginalLeadingPositionInput OrderedSpencerLinear
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge NormalizedSpencerCoefficientRecurrence
open scoped BigOperators

/-- The actual original M/Jstar/tau image of one ordered position, at
its physical source degrees. This also covers zero spin degrees. -/
def positionImage {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  MInput n m (JAdjointInput n m (tau n m (doubleReadout n m
    (fun cd ab => orderedCoefficient z n m
      (fun k => positionPart outer inner v (D cd) (P ab k)) V))))

/-- The source-coordinate order already includes the SAME outer-slot
exchange as tau. Every native tensor component is retained. -/
theorem positionImage_component {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
      (positionImage outer inner v z D n m P V ab) =
      spencerLinear n m (fun s => wordMoment
        (positionPart outer inner v (D s.2.1) (P s.1 s.2.2))
        (componentWordRead z V)) (ab, k) := by
  let F : Index → Index → MixedInput ℂ n m := fun a b =>
    orderedCoefficient z n m (fun l => positionPart outer inner v (D b) (P a l)) V
  have he := spencerLinear_actual n m F ab k
  have hc : (fun s : SourceCoordinates n m => mixedComponent ℂ n m s.2.2.1 s.2.2.2
      (F s.1 s.2.1)) = (fun s => wordMoment
        (positionPart outer inner v (D s.2.1) (P s.1 s.2.2)) (componentWordRead z V)) := by
    funext s
    exact orderedCoefficient_component_read z n m _ V s.2.2.1 s.2.2.2
  rw [hc] at he
  have ht : doubleReadoutLinear n m F = tau n m (doubleReadout n m
      (fun cd a => orderedCoefficient z n m
        (fun l => positionPart outer inner v (D cd) (P a l)) V)) := by
    ext s
    rfl
  rw [ht] at he
  exact he.symm

private theorem slotMoment_position {a : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (hz : outer v ≠ .inl ()) (cd : Index)
    (P : Expansion RecordVariable) (F : List RecordVariable → ℂ) :
    slotMoment outer v cd P F = wordMoment (positionPart outer
      (fun _ : Fin 1 => raiseRecord (outer v)) v (leadingGenerator cd) P) F := by
  cases hx : outer v with
  | inl u =>
      cases u
      exact False.elim (hz hx)
  | inr x =>
      rcases x with ⟨r, c, q⟩
      simp only [slotMoment, hx, raiseRecord]
      have hi : representativeWord [.inr (r + 1, c)] =
          (fun _ : Fin 1 => (.inr ⟨r + 1, (c, (0, 0))⟩ : RecordVariable)) := by
        funext i
        fin_cases i
        rfl
      rw [hi]

def leadingTypeImage {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    List RecordType → (Index → MixedInput ℂ (n + 1) (m + 1))
  | [] => 0
  | w :: ws => ∑ i ∈ recordPositions (w :: ws),
      positionImage (representativeWord (w :: ws))
        (fun _ : Fin 1 => raiseRecord (representativeWord (w :: ws) i)) i z
        (fun cd => leadingGenerator cd) n m P V

def recursiveTypeImage {d : ℕ} (z : Fin d → RecordVariable) (N n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    List RecordType → (Index → MixedInput ℂ (n + 1) (m + 1))
  | [] => 0
  | w :: ws => ∑ i ∈ nonlinearPositions (w :: ws),
      ∑ u ∈ familyInnerSupport (representativeWord (w :: ws) i)
        (fun s : SourceCoordinates n m =>
          recursiveGenerator (NormalizedSpencerCore.stage N) s.2.1),
        positionImage (representativeWord (w :: ws)) (representativeWord u) i z
          (fun cd => recursiveGenerator (NormalizedSpencerCore.stage N) cd)
          n m P V

theorem leadingTypeImage_component {d : ℕ} (z : Fin d → RecordVariable) (n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (u : List RecordType) (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2 (leadingTypeImage z n m P V u ab) =
      linearLeadingMoment (fun s => s.2.1) (fun s => P s.1 s.2.2)
        (componentWordRead z V) (spencerLinear n m) (ab, k) u := by
  classical
  cases u with
  | nil => simp [leadingTypeImage, linearLeadingMoment, recordPositions]
  | cons w ws =>
      simp only [leadingTypeImage, linearLeadingMoment, Finset.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hz : representativeWord (w :: ws) i ≠ .inl () := (Finset.mem_filter.mp hi).2
      rw [positionImage_component]
      apply congrArg (fun f => spencerLinear n m f (ab, k))
      funext s
      exact (slotMoment_position (representativeWord (w :: ws)) i hz s.2.1
        (P s.1 s.2.2) (componentWordRead z V)).symm

theorem recursiveTypeImage_component {d : ℕ} (z : Fin d → RecordVariable) (N n m : ℕ)
    (P : Index → Coordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
    (u : List RecordType) (ab : Index) (k : Coordinates (n + 1) (m + 1)) :
    mixedComponent ℂ (n + 1) (m + 1) k.1 k.2 (recursiveTypeImage z N n m P V u ab) =
      recursiveMoment (fun _ => N) (fun s => s.2.1) (fun s => P s.1 s.2.2)
        (componentWordRead z V) (spencerLinear n m) (ab, k) u := by
  classical
  cases u with
  | nil => simp [recursiveTypeImage, recursiveMoment]
  | cons w ws =>
      simp only [recursiveTypeImage, recursiveMoment, Finset.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro v _
      exact positionImage_component _ _ _ z _ n m P V ab k

theorem positive_coefficient_position_sum {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    (fun ab => positiveCoefficient z (r + 1) V ab) =
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        leadingTypeImage z (r + 4) r
          (fun a k => NormalizedSpencerCore.recursiveWord a r (0, k)) V u) +
      (∑ u ∈ familyOuterSupport (positiveOuter r),
        recursiveTypeImage z r (r + 4) r
          (fun a k => NormalizedSpencerCore.recursiveWord a r (0, k)) V u) +
      OrderedSpencerFullCoefficients.outputCoefficient z (r + 4) r
        (OrderedSpencerFullCoefficients.positiveCurvatureWords r) V := by
  funext ab
  apply mixedComponent_ext (n := r + 4 + 1) (m := r + 1) ℂ
  intro i j
  refine (positive_finite_positions z r ab V (i, j)).trans ?_
  simp only [Pi.add_apply, map_add, Finset.sum_apply, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · apply Finset.sum_congr rfl
    intro u _
    convert! (leadingTypeImage_component z (r + 4) r
      (fun a k => NormalizedSpencerCore.recursiveWord a r (0, k)) V u ab (i, j)).symm using 1
  · apply Finset.sum_congr rfl
    intro u _
    convert! (recursiveTypeImage_component z r (r + 4) r
      (fun a k => NormalizedSpencerCore.recursiveWord a r (0, k)) V u ab (i, j)).symm using 1

theorem negative_coefficient_position_sum {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    (fun ab => negativeCoefficient z (r + 1) V ab) =
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        leadingTypeImage z r (r + 4)
          (fun a k => NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))) V u) +
      (∑ u ∈ familyOuterSupport (negativeOuter r),
        recursiveTypeImage z r r (r + 4)
          (fun a k => NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))) V u) +
      OrderedSpencerFullCoefficients.outputCoefficient z r (r + 4)
        (OrderedSpencerFullCoefficients.negativeCurvatureWords r) V := by
  funext ab
  apply mixedComponent_ext (n := r + 1) (m := r + 4 + 1) ℂ
  intro i j
  refine (negative_finite_positions z r ab V (i, j)).trans ?_
  simp only [Pi.add_apply, map_add, Finset.sum_apply, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · apply Finset.sum_congr rfl
    intro u _
    convert! (leadingTypeImage_component z r (r + 4)
      (fun a k => NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))) V u ab (i, j)).symm using 1
  · apply Finset.sum_congr rfl
    intro u _
    convert! (recursiveTypeImage_component z r r (r + 4)
      (fun a k => NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))) V u ab (i, j)).symm using 1

end ProjectiveTwistorEinsteinGerms.NormalizedQPositionTensorReassembly
end
