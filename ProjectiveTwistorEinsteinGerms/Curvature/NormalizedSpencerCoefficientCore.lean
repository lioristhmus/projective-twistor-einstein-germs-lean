module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerFullCoefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedSpencerCoefficientRecurrence

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedCoefficient OrderedSpencerLinear
open OrderedBinaryTensorCoefficient

def positiveOuter (r : ℕ) (s : SourceCoordinates (r + 4) r) : Expansion RecordVariable :=
  NormalizedSpencerCore.recursiveWord s.1 r (0, s.2.2)

def negativeOuter (r : ℕ) (s : SourceCoordinates r (r + 4)) : Expansion RecordVariable :=
  NormalizedSpencerCore.recursiveWord s.1 r (1, (s.2.2.2, s.2.2.1))

theorem positiveOuter_stage (r : ℕ) (s : SourceCoordinates (r + 4) r) :
    NormalizedSpencerCore.stage r s.1 r (0, s.2.2) = positiveOuter r s :=
  NormalizedSpencerCore.stage_diagonal r r s.1 (0, s.2.2) (Nat.le_refl r)

theorem negativeOuter_stage (r : ℕ) (s : SourceCoordinates r (r + 4)) :
    NormalizedSpencerCore.stage r s.1 r (1, (s.2.2.2, s.2.2.1)) = negativeOuter r s :=
  NormalizedSpencerCore.stage_diagonal r r s.1 (1, (s.2.2.2, s.2.2.1)) (Nat.le_refl r)

/-- The EXISTING original orderedCoefficient applied to the normalized Q LIST. -/
def positiveCoefficient {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) : FreePlus ℂ r :=
  orderedCoefficient z (r + 4) r (fun k => NormalizedSpencerCore.recursiveWord ab r (0, k)) V

def negativeCoefficient {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) : FreeMinus ℂ r :=
  orderedCoefficient z r (r + 4)
    (fun k => NormalizedSpencerCore.recursiveWord ab r (1, (k.2, k.1))) V

theorem positive_zero {d : ℕ} (z : Fin d → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    positiveCoefficient z 0 V ab = 0 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [positiveCoefficient, orderedCoefficient_component_read, (mixedComponent ℂ 4 0 i j).map_zero]
  simp only [NormalizedSpencerCore.recursive_zero, wordMoment, List.map_nil, List.sum_nil]

theorem negative_zero {d : ℕ} (z : Fin d → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    negativeCoefficient z 0 V ab = 0 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [negativeCoefficient, orderedCoefficient_component_read, (mixedComponent ℂ 0 4 i j).map_zero]
  simp only [NormalizedSpencerCore.recursive_zero, wordMoment, List.map_nil, List.sum_nil]

theorem positive_successor {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    positiveCoefficient z (r + 1) V ab =
      OrderedSpencerFullCoefficients.outputCoefficient z (r + 4) r
        (NormalizedSpencerCore.positiveSource (NormalizedSpencerCore.stage r) r) V ab := by
  unfold positiveCoefficient OrderedSpencerFullCoefficients.outputCoefficient
  apply congrArg (fun P => orderedCoefficient z (r + 4 + 1) (r + 1) P V)
  funext k
  simp only [NormalizedSpencerCore.recursiveWord, NormalizedSpencerCore.stage,
    dite_true, NormalizedSpencerCore.step, ite_true]

theorem negative_successor {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    negativeCoefficient z (r + 1) V ab =
      OrderedSpencerFullCoefficients.outputCoefficient z r (r + 4)
        (NormalizedSpencerCore.negativeSource (NormalizedSpencerCore.stage r) r) V ab := by
  unfold negativeCoefficient OrderedSpencerFullCoefficients.outputCoefficient
  apply congrArg (fun P => orderedCoefficient z (r + 1) (r + 4 + 1) P V)
  funext k
  simp only [NormalizedSpencerCore.recursiveWord, NormalizedSpencerCore.stage,
    dite_true, NormalizedSpencerCore.step, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- Rank one contains ONLY the same negative-curvature Spencer coefficient. -/
theorem positive_one {d : ℕ} (z : Fin d → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    positiveCoefficient z 1 V ab =
      OrderedSpencerFullCoefficients.outputCoefficient z 4 0
        (OrderedSpencerFullCoefficients.positiveCurvatureWords 0) V ab := by
  rw [positive_successor z 0 V ab]
  apply congrArg (fun P => OrderedSpencerFullCoefficients.outputCoefficient z 4 0 P V ab)
  funext s
  simp only [NormalizedSpencerCore.positiveSource, NormalizedSpencerCore.stage,
    derive, List.flatMap_nil, subtract, List.nil_append,
    OrderedSpencerFullCoefficients.positiveCurvatureWords]

theorem negative_one {d : ℕ} (z : Fin d → RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    negativeCoefficient z 1 V ab =
      OrderedSpencerFullCoefficients.outputCoefficient z 0 4
        (OrderedSpencerFullCoefficients.negativeCurvatureWords 0) V ab := by
  rw [negative_successor z 0 V ab]
  apply congrArg (fun P => OrderedSpencerFullCoefficients.outputCoefficient z 0 4 P V ab)
  funext s
  simp only [NormalizedSpencerCore.negativeSource, NormalizedSpencerCore.stage,
    derive, List.flatMap_nil, subtract, List.nil_append,
    OrderedSpencerFullCoefficients.negativeCurvatureWords]

end ProjectiveTwistorEinsteinGerms.NormalizedSpencerCoefficientRecurrence
end
