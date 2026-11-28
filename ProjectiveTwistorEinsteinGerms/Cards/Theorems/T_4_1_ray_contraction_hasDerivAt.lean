module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- One derivative along the radial geodesic: for a marked normal metric with a radially
parallel frame `F` on the ball of radius `ρ`, the function
`t ↦ Σ_w v^{w₁}⋯v^{w_k} (∇^k R)(t v)(w; F_a, F_b, F_c, F_d)` has, at every `t` with `t v` in the
ball, the derivative `Σ_w v^{w₀}⋯v^{w_k} (∇^{k+1} R)(t v)(w; F_a, F_b, F_c, F_d)` (the new
derivative slot is the first one; rays are geodesics and `F` is parallel along them). -/
def T_4_1_ray_contraction_hasDerivAt : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ F →
    ∀ (v : Point) (k : ℕ) (a b c d : Index) (t : ℂ), ‖t • v‖ < ρ →
      HasDerivAt (fun s : ℂ =>
          ∑ w : Fin k → Index, (∏ i : Fin k, v (w i)) *
            ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
              ActualFullRiemannJets.riemannJet g k (s • v) (Sum.elim w ![a', b', c', d']) *
                F (s • v) a' a * F (s • v) b' b * F (s • v) c' c * F (s • v) d' d)
        (∑ w : Fin (k + 1) → Index, (∏ i : Fin (k + 1), v (w i)) *
            ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
              ActualFullRiemannJets.riemannJet g (k + 1) (t • v)
                  (Sum.elim w ![a', b', c', d']) *
                F (t • v) a' a * F (t • v) b' b * F (t • v) c' c * F (t • v) d' d) t

end ProjectiveTwistorEinsteinGerms.Cards
