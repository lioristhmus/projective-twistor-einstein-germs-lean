module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_initial_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_null_constraints
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_covariant_jacobi

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_5_3_cut_jacobi_initial_data_v1.main (cauchyCutJacobiNullConstraints : T_5_3_cut_jacobi_null_constraints) (jacobi : T_5_3_geodesic_covariant_jacobi) {ι : Type}
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (flow : IsHitFlowData g F γ ρ R K T)
    (e : ι ≃ Bool × Bool) (i : ι) (w v : Fin 5 → ℂ)
    (retained : w ∈ canonChart R (e i)) (dK : DifferentiableAt ℂ (canonDir F (e i)) w)
    (contact : hilbertForm g F e i w v = 0) (H : ℂ → Matrix Index Index ℂ) :
    let c := e i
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
    metricPair (g b) k dx = 0 ∧ metricPair (g b) k ν = 0 := by
  intro c b k η dx dk ν J B frame
  have ⟨radius,buffer,_,_,_,_,geod,speed,_,_,_,_,_⟩ := flow
  have nr : ‖b‖ < R := retained.1
  have nk : ‖k‖ < K := speed c b (hitDir w) nr retained.2.1 retained.2.2
  have zT : ‖(0 : ℂ)‖ < T := by
    rw [norm_zero]
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) radius).trans_le buffer
  obtain ⟨point,velocity,_⟩ := geod.2 b k nr nk
  obtain ⟨position,covariant,_⟩ := jacobi g F γ ρ R K T flow b k dx dk nr nk
  have constraint := cauchyCutJacobiNullConstraints
    g F γ ρ R K T flow e i w v retained dK contact H frame 0 zT
  change metricPair (g (η 0)) (deriv η 0) (J 0) = 0 ∧ metricPair (g (η 0)) (deriv η 0) (B 0) = 0 at constraint
  rw [show η 0 = b from point, show deriv η 0 = k from velocity,
    show J 0 = dx from position, show B 0 = ν from covariant] at constraint
  exact ⟨point,velocity,position,covariant,constraint⟩

theorem S_5_3_cut_jacobi_initial_data_v1 (h1 : T_5_3_cut_jacobi_null_constraints) (h2 : T_5_3_geodesic_covariant_jacobi) : T_5_3_cut_jacobi_initial_data :=
  @S_5_3_cut_jacobi_initial_data_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
