module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Along the radial geodesic `t ↦ t v` of a marked normal metric, with a radially parallel
frame `F`, the `r`-th derivative at `t = 0` of the framed curvature `R(F_a, F_b, F_c, F_d)` is the
ordered covariant jet `∇^r R` at the mark contracted with `v` in every derivative slot. -/
def T_4_1_ray_jet_identity : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ F →
    ∀ (v : Point) (r : ℕ) (a b c d : Index),
      iteratedDeriv r (fun t : ℂ =>
          ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            ActualFullRiemannJets.riemannJet g 0 (t • v)
                (Sum.elim Fin.elim0 ![a', b', c', d']) *
              F (t • v) a' a * F (t • v) b' b * F (t • v) c' c * F (t • v) d' d) 0 =
        ∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
          ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d])

end ProjectiveTwistorEinsteinGerms.Cards
