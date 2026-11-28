module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- If `Fᵀ m F = η`, the frame change `M = trFrameMat F` (frame `(1, F, 1)` to coordinates)
carries the coordinate tractor form of `m` to the constant chart form: `Mᵀ H_m M = H_η`, and `M`
is invertible. -/
def T_4_2_tractor_frame_matrix : Prop :=
  ∀ (m F : Matrix Index Index ℂ), F.transpose * m * F = metric →
    (trFrameMat F).transpose * trFormMatAt m * trFrameMat F = trFormMatAt metric ∧
    (trFrameMat F).det ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
