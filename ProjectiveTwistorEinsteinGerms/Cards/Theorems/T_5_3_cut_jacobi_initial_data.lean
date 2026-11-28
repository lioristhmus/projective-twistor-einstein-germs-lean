module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The actual initialized cut variation supplies the position and
covariant velocity data in the same contact plane. The full null
pairings along the same physical ray give both initial constraints. -/
def T_5_3_cut_jacobi_initial_data : Prop :=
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
    let B := fun t => fderiv ℂ (fun a : Point × Point × ℂ => deriv (γ a.1 a.2.1) a.2.2) (b,k,t)
      (dx,dk,0) + christoffelAction g (η t) (J t) (deriv η t)
    (∀ t : ℂ, ‖t‖ < T → (H t).col (0,0) = deriv η t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (η t) * H t =
        Matrix.of (fun j l : Index => if l = Equiv.swap (0,0) (0,1) j then 1 else 0) ∧
      ∀ j : Index, HasDerivAt (fun s => (H s).col j)
        (-christoffelAction g (η t) (deriv η t) ((H t).col j)) t) →
    η 0 = b ∧ deriv η 0 = k ∧ J 0 = dx ∧ B 0 = ν ∧
    metricPair (g b) k dx = 0 ∧ metricPair (g b) k ν = 0)

end ProjectiveTwistorEinsteinGerms.Cards
