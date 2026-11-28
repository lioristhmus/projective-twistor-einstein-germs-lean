module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- A marked normal Einstein metric on a ball carries a radially parallel orthonormal analytic
frame, equal to the marked frame at the mark, on a smaller positive ball (radial parallel
transport, a finite linear ODE along each ray). -/
def T_4_1_radial_frame_exists : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ), IsMarkedNormalEinsteinOn Λ g ρ →
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ ∧ ∃ F : Point → Matrix Index Index ℂ, IsRadialFrameOn g s F

end ProjectiveTwistorEinsteinGerms.Cards
