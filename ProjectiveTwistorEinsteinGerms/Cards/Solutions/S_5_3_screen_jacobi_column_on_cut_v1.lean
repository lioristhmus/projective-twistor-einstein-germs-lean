module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_jacobi_column_on_cut
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_initial_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_null_constraints
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_screen_jacobi_ode
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_covariant_jacobi

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_5_3_screen_jacobi_column_on_cut_v1.main (cauchyCutJacobiInitialData : T_5_3_cut_jacobi_initial_data) (cauchyCutJacobiNullConstraints : T_5_3_cut_jacobi_null_constraints) (cauchyScreenJacobiODE : T_5_3_cauchy_screen_jacobi_ode) (jacobi : T_5_3_geodesic_covariant_jacobi) {ι : Type}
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
    ∀ t : ℂ, ‖t‖ < T → HasDerivAt j (dj t) t ∧ HasDerivAt dj (-((Rκ t).mulVec (j t))) t := by
  intro c b k η dx dk ν J B j dj frame Rκ
  have initial := cauchyCutJacobiInitialData
    g F γ ρ R K T flow e i w v retained dK contact H frame
  have conserved := cauchyCutJacobiNullConstraints
    g F γ ρ R K T flow e i w v retained dK contact H frame
  have nr : ‖b‖ < R := retained.1
  have nk : ‖k‖ < K := flow.2.2.2.2.2.2.2.1 c b (hitDir w) nr retained.2.1 retained.2.2
  have vari := (jacobi g F γ ρ R K T flow b k dx dk nr nk).2.2
  obtain ⟨_,_,pos,vel,_⟩ := initial
  refine ⟨congrArg (cauchyScreenCoordinate (H 0)) pos,congrArg (cauchyScreenCoordinate (H 0)) vel,?_⟩
  intro t ht
  have atRay := flow.2.2.2.2.2.2.2.2.1 b k t nr nk ht
  have metric := flow.2.2.2.2.1
  have symm : ∀ᶠ y in 𝓝 (η t), ∀ i j, g y i j = g y j i := by
    have within : ∀ᶠ y : Point in 𝓝 (η t), ‖y‖ < ρ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds atRay
    exact within.mono fun y hy => (metric y hy).2.1
  exact cauchyScreenJacobiODE g η (deriv η) J B H T frame t ht
    (metric _ atRay).1 (metric _ atRay).2.2 symm (conserved t ht).1 (vari t ht).2.1 (vari t ht).2.2

theorem S_5_3_screen_jacobi_column_on_cut_v1 (h1 : T_5_3_cut_jacobi_initial_data) (h2 : T_5_3_cut_jacobi_null_constraints) (h3 : T_5_3_cauchy_screen_jacobi_ode) (h4 : T_5_3_geodesic_covariant_jacobi) : T_5_3_screen_jacobi_column_on_cut :=
  @S_5_3_screen_jacobi_column_on_cut_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
