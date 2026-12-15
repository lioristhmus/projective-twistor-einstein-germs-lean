module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The holomorphic skies, phase lifts and local modules on one retained
point neighbourhood. These are the data used to choose the geometric
comparison windows and the actual filtered module maps. -/
def h4HasLocalSkyModuleDataV1 {ι : Type} (O : IndependentOperatorTuple ι) (x0 : MPt) : Prop :=
  ∃ W ∈ 𝓝 x0, IsOpen W ∧
    (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) ∧
    ∀ x ∈ W,
      IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
        (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
        (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
        (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
      OpIsLocallyStandardModuleAtV2 O x

end ProjectiveTwistorEinsteinGerms.Cards

end
