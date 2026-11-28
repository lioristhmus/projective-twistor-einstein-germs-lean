module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_cauchy_screen_coordinate

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The position and covariant velocity of an actual cut variation in
one parallel physical screen solve that screen's Jacobi system. Its
initial data are the screen projections of the physical cut variation. -/
def T_5_3_screen_jacobi_column_on_cut : Prop :=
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
    let η := γ b k
    let dx := hitBase c v
    let dk := fderiv ℂ (canonDir F c) w v
    let ν := dk + christoffelAction g b dx k
    let J := fun t => fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (b,k,t) (dx,dk,0)
    let B := fun t => fderiv ℂ (fun a : Point × Point × ℂ => deriv (γ a.1 a.2.1) a.2.2)
      (b,k,t) (dx,dk,0) + christoffelAction g (η t) (J t) (deriv η t)
    let j := fun t => cauchyScreenCoordinate (H t) (J t)
    let dj := fun t => cauchyScreenCoordinate (H t) (B t)
    (∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = deriv η t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (η t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0,0) (0,1) a then 1 else 0) ∧
      ∀ a : Index, HasDerivAt (fun s => (H s).col a)
        (-christoffelAction g (η t) (deriv η t) ((H t).col a)) t) →
    let Rκ := fun t => opticalScreenCurvature g (η t) (deriv η t) (fun l => (H t).col (1,l))
    j 0 = cauchyScreenCoordinate (H 0) dx ∧ dj 0 = cauchyScreenCoordinate (H 0) ν ∧
    ∀ t : ℂ, ‖t‖ < T → HasDerivAt j (dj t) t ∧ HasDerivAt dj (-((Rκ t).mulVec (j t))) t)

end ProjectiveTwistorEinsteinGerms.Cards
