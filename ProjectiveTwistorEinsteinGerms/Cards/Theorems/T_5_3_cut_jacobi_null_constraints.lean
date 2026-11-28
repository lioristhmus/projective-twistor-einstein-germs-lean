module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The actual initial-data variation in the Hilbert contact plane stays
orthogonal to the affine null velocity, together with its true covariant
time derivative. The first equality uses nullness of the neighboring
initialized directions, and the second differentiates in the same
parallel null frame. -/
def T_5_3_cut_jacobi_null_constraints : Prop :=
  ∀ {ι : Type} (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (IsHitFlowData g F γ ρ R K T) →
    ∀ (e : ι ≃ Bool × Bool) (i : ι) (w v : Fin 5 → ℂ),
    (w ∈ canonChart R (e i)) →
    (DifferentiableAt ℂ (canonDir F (e i)) w) →
    (hilbertForm g F e i w v = 0) →
    ∀ (H : ℂ → Matrix Index Index ℂ),
    (let c := e i
    let b := hitBase c w
    let k := canonDir F c w
    let f := γ b k
    let J := fun t => fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (b,k,t)
      (hitBase c v,fderiv ℂ (canonDir F c) w v,0)
    let B := fun t => fderiv ℂ (fun a : Point × Point × ℂ => deriv (γ a.1 a.2.1) a.2.2) (b,k,t)
      (hitBase c v,fderiv ℂ (canonDir F c) w v,0) +
      christoffelAction g (f t) (J t) (deriv f t)
    (∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = deriv f t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (f t) * H t =
        Matrix.of (fun j l : Index => if l = Equiv.swap (0,0) (0,1) j then 1 else 0) ∧
      ∀ j : Index, HasDerivAt (fun s => (H s).col j)
        (-christoffelAction g (f t) (deriv f t) ((H t).col j)) t) →
    ∀ t : ℂ, ‖t‖ < T →
      metricPair (g (f t)) (deriv f t) (J t) = 0 ∧ metricPair (g (f t)) (deriv f t) (B t) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
