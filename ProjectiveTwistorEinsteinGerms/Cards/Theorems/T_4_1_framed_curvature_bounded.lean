module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- For a marked normal metric with a radially parallel frame on a ball, the framed curvature
`R(F_a, F_b, F_c, F_d)` is analytic on that ball and bounded on a smaller positive ball. -/
def T_4_1_framed_curvature_bounded : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ F →
    (∀ a b c d : Index, AnalyticOnNhd ℂ (fun x =>
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            F x a' a * F x b' b * F x c' c * F x d' d) (Metric.ball (0 : Point) ρ)) ∧
    ∃ s K : ℝ, 0 < s ∧ s < ρ ∧ ∀ x : Point, ‖x‖ ≤ s → ∀ a b c d : Index,
      ‖∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            F x a' a * F x b' b * F x c' c * F x d' d‖ ≤ K

end ProjectiveTwistorEinsteinGerms.Cards
