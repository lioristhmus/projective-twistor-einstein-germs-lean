module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The initial-data derivative of the given metric geodesic satisfies the
covariant Jacobi equation with exactly the raised curvature of the trial metric.
B is the actual covariant derivative of the variation field. -/
def T_5_3_geodesic_covariant_jacobi : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ r K T : ℝ), IsHitFlowData g F γ ρ r K T →
    ∀ (x k dx dk : Point), ‖x‖ < r → ‖k‖ < K →
    let X := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2
    let V := fun q : Point × Point × ℂ => deriv (γ q.1 q.2.1) q.2.2
    let d := (dx,dk,(0:ℂ))
    let f := γ x k
    let v := deriv f
    let J := fun t : ℂ => fderiv ℂ X (x,k,t) d
    let L := fun t : ℂ => fderiv ℂ V (x,k,t) d
    let B := fun t => L t + christoffelAction g (f t) (J t) (v t)
    J 0 = dx ∧ B 0 = dk + christoffelAction g x dx k ∧
    ∀ t : ℂ, ‖t‖ < T →
      B t = L t + christoffelAction g (f t) (v t) (J t) ∧
      HasDerivAt J (B t - christoffelAction g (f t) (v t) (J t)) t ∧
      HasDerivAt B (-(christoffelAction g (f t) (v t) (B t)) -
        fun m => ∑ a, ∑ b, ∑ c, J t a * v t b * v t c * raisedCurvature g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (f t) a b c m) t

end ProjectiveTwistorEinsteinGerms.Cards
