module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The middle slot of the zero-parameter tractor transport of (0,v,0)
is actual Levi-Civita parallel transport, on the whole short time disc. -/
def T_5_3_parallel_tangent_projection : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (R K T : ℝ),
    IsTractorTransportOn 0 g R K T γ P → ∀ x k v : Point, ‖x‖ < R → ‖k‖ < K →
    let U := fun t => (P x k t).mulVec (trTheta v)
    trMu (U 0) = v ∧ ∀ t : ℂ, ‖t‖ < T →
      U t 5 = 0 ∧ HasDerivAt (fun s => trMu (U s))
        (-christoffelAction g (γ x k t) (deriv (γ x k) t) (trMu (U t))) t

end ProjectiveTwistorEinsteinGerms.Cards
