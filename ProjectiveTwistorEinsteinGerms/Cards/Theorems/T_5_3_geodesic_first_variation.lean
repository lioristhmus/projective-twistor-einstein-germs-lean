module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The differential in the initial data of the given metric geodesic flow solves the
linearization of its actual Christoffel equation, with its two actual initial jets. -/
def T_5_3_geodesic_first_variation : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (r K T : ℝ),
    0 < T → IsGeodesicFlowOn g r K T γ →
    AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom r K T) →
    ∀ (x k dx dk : Point), ‖x‖ < r → ‖k‖ < K →
    let X := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2
    let V := fun q : Point × Point × ℂ => deriv (γ q.1 q.2.1) q.2.2
    let A := fun q : Point × Point × ℂ => -christoffelAction g (X q) (V q) (V q)
    let d := (dx,dk,(0:ℂ))
    let J := fun t : ℂ => fderiv ℂ X (x,k,t) d
    let L := fun t : ℂ => fderiv ℂ V (x,k,t) d
    J 0 = dx ∧ L 0 = dk ∧ ∀ t : ℂ, ‖t‖ < T →
      HasDerivAt J (L t) t ∧ HasDerivAt L (fderiv ℂ A (x,k,t) d) t

end ProjectiveTwistorEinsteinGerms.Cards
