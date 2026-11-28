module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Along every ray `t ↦ t v` inside the ball (including `t = 0`), for a marked normal metric with
a radially parallel frame `F`: the ray is a geodesic, `Γ(t v)(v, v) = 0`, and `F` is parallel along
it, `DF(t v)[v] + Γ(t v)(v, F(t v)) = 0`. -/
def T_4_1_ray_geodesic_frame_identities : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ F →
    ∀ (v : Point) (t : ℂ), ‖t • v‖ < ρ →
      (∀ m : Index, ∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v) a b m *
          v a * v b = 0) ∧
      ∀ m k : Index,
        fderiv ℂ (fun y => F y m k) (t • v) v +
          ∑ a : Index, ∑ b : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v)
              a b m * v a * F (t • v) b k = 0

end ProjectiveTwistorEinsteinGerms.Cards
