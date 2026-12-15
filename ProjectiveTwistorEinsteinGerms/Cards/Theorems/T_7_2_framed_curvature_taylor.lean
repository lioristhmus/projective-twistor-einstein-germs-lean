module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- On the normal ball, with a radially parallel frame, the framed curvature at `x` is the sum of
its radial Taylor series: `∑ₙ (n!)⁻¹ ∑_w x^{w₁}⋯x^{wₙ} (∇_{w₁}⋯∇_{wₙ} R)_{abcd}(0)`. -/
def T_7_2_framed_curvature_taylor : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ a b c d : Index,
      HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ *
          ∑ w : Fin n → Index, (∏ i : Fin n, x (w i)) *
            ActualFullRiemannJets.riemannJet g n 0 (Sum.elim w ![a, b, c, d]))
        (framedCurvature g E x a b c d)

end ProjectiveTwistorEinsteinGerms.Cards
