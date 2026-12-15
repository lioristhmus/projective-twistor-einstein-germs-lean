module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Once the actual normalized contact map at amplitude zero has been
identified with the flat coordinate transition as a germ, the same stored
normalization has the flat multiplier and phase map on an actual open
overlap. The point-map germ is the sole extra identification used here. -/
def T_9_7_stored_zero_reference_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsLaunchAnalyticNormalization P a W B →
    ∀ (p : GenerationParam k), p ∈ B.nearby → ∀ (i j : K5Chart) (z : P9Pt),
    ModelSkyOverlap B.D i j z →
    let Y₀ := B.Y p 0
    let S₀ := B.ray p 0
    storedPoint Y₀ i j =ᶠ[𝓝 z] k5Transition i j →
    ∃ U : Set P9Pt, IsOpen U ∧ z ∈ U ∧ U ⊆ S₀.2.1 i j ∧ U ⊆ k5Overlap i j ∧
      Set.EqOn (S₀.2.2.1 i j) (k5Transition i j) U ∧
      Set.EqOn (Y₀ (.multiplier i j false)) (k5Multiplier i j) U ∧
      Set.EqOn (f1ContactSymplect (storedPoint Y₀ i j) (Y₀ (.multiplier i j false)))
        (f1ContactSymplect (k5Transition i j) (k5Multiplier i j))
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}

end ProjectiveTwistorEinsteinGerms.Cards

end
