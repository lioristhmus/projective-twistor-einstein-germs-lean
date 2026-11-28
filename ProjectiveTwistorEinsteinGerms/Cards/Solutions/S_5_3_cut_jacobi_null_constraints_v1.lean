module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_null_constraints
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_hit_base_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_covariant_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_frame_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_tidal_frame_full

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_5_3_cut_jacobi_null_constraints_v1.cauchyHitBaseDeriv (cauchyHitBaseHasFDerivAt : T_5_3_cauchy_hit_base_fderiv) (c : Bool × Bool) (w v : Fin 5 → ℂ) :
    fderiv ℂ (hitBase c) w v = hitBase c v := by
  rw [(cauchyHitBaseHasFDerivAt c w).fderiv]
  funext j
  change hitCoordCLM c j v = hitBase c v j
  unfold hitCoordCLM hitBase
  split_ifs <;> simp

theorem S_5_3_cut_jacobi_null_constraints_v1.main (cauchyHitBaseHasFDerivAt : T_5_3_cauchy_hit_base_fderiv) (nulls : T_4_2_null_readout) (form : T_4_2_hilbert_form_holo) (hilbert : T_4_2_hilbert_jacobi) (jacobi : T_5_3_geodesic_covariant_jacobi) (coordinates : T_5_3_parallel_frame_coordinates) (frameRead : T_5_3_tidal_frame_full) {ι : Type}
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (flow : IsHitFlowData g F γ ρ R K T)
    (e : ι ≃ Bool × Bool) (i : ι) (w v : Fin 5 → ℂ)
    (retained : w ∈ canonChart R (e i)) (dK : DifferentiableAt ℂ (canonDir F (e i)) w)
    (contact : hilbertForm g F e i w v = 0)
    (H : ℂ → Matrix Index Index ℂ) :
    let c := e i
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
      metricPair (g (f t)) (deriv f t) (J t) = 0 ∧ metricPair (g (f t)) (deriv f t) (B t) = 0 := by
  intro c b k f J B frames
  have ⟨_,_,hρ,_,metric,radial,geod,speed,stay,analytic,_,preserve,_⟩ := flow
  have nr : ‖b‖ < R := retained.1
  have nk : ‖k‖ < K := speed c b (hitDir w) nr retained.2.1 retained.2.2
  let E := fun a : Point × Point => metricPair (g a.1) a.2 a.2
  have eA : DifferentiableAt ℂ E (b,k) := by
    unfold E metricPair dotProduct Matrix.mulVec
    apply DifferentiableAt.fun_sum
    intro j _
    refine (differentiableAt_pi.mp differentiable_snd.differentiableAt j).mul ?_
    apply DifferentiableAt.fun_sum
    intro l _
    have coeff : AnalyticAt ℂ (fun y : Point => g y j l) b := (metric b (nr.trans hρ)).1 j l
    have first : AnalyticAt ℂ (fun a : Point × Point => a.1) (b,k) := analyticAt_fst
    have entry : AnalyticAt ℂ (fun a : Point × Point => g a.1 j l) (b,k) :=
      coeff.comp_of_eq first (show (b,k).1 = b from rfl)
    exact entry.differentiableAt.mul (differentiableAt_pi.mp differentiable_snd.differentiableAt l)
  let data := fun a : Fin 5 → ℂ => (hitBase c a,canonDir F c a)
  have dataD := (cauchyHitBaseHasFDerivAt c w).prodMk dK.hasFDerivAt
  have baseNear : ∀ᶠ a in 𝓝 w, ‖hitBase c a‖ < R :=
    (cauchyHitBaseHasFDerivAt c w).continuousAt.norm.eventually_lt continuousAt_const nr
  have nullEnergy : E ∘ data =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [baseNear] with a ha
    let N := nullDir c (hitDir a)
    let A := F (hitBase c a)
    let G := g (hitBase c a)
    have gram : A.transpose * G * A = FixedTangent.metric := by
      apply (radial.2 _ _).2.1
      simpa only [Metric.mem_ball,dist_zero_right] using ha
    have transport : metricPair G (A.mulVec N) (A.mulVec N) =
        metricPair (A.transpose * G * A) N N := by
      symm
      unfold metricPair
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    change metricPair G (A.mulVec N) (A.mulVec N) = 0
    rw [transport,gram]
    exact nulls.1 c (hitDir a)
  have Eprime := nullEnergy.fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ (E ∘ data) w = _ at Eprime
  rw [(eA.hasFDerivAt.comp w dataD).fderiv,
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) w).fderiv] at Eprime
  have dir : fderiv ℂ E (b,k) (hitBase c v,fderiv ℂ (canonDir F c) w v) = 0 := by
    have h := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L v) Eprime
    change fderiv ℂ E (b,k)
      ((ContinuousLinearMap.pi (fun j : Index => hitCoordCLM c j)) v,
        fderiv ℂ (canonDir F c) w v) = 0 at h
    simpa only [← (cauchyHitBaseHasFDerivAt c w).fderiv,cauchyHitBaseDeriv cauchyHitBaseHasFDerivAt c w v] using h
  have read := (form g F γ ρ R K T R ι e flow le_rfl).1 i w v
  have orthogonal (t : ℂ) (ht : ‖t‖ < T) : metricPair (g (f t)) (deriv f t) (J t) = 0 := by
    have preserved := hilbert g γ ρ R K T metric hρ geod analytic stay
      (fun x k t hx hk ht => (preserve x k t hx hk ht).2) b k (hitBase c v)
      (fderiv ℂ (canonDir F c) w v) nr nk dir t ht
    exact preserved.trans (read.symm.trans contact)
  have proj (t : ℂ) (ht : ‖t‖ < T) (A : Point) :
      metricPair (g (f t)) (deriv f t) A = ((H t)⁻¹.mulVec A) (0,1) := by
    have h := (frameRead g (f t) (H t) (frames t ht).2.1 (frames t ht).2.2.1 A).1
    rwa [(frames t ht).1] at h
  intro t ht
  refine ⟨orthogonal t ht,?_⟩
  have jac := (jacobi g F γ ρ R K T flow b k (hitBase c v)
    (fderiv ℂ (canonDir F c) w v) nr nk).2.2 t ht
  have actual := coordinates g f (deriv f) H T
    (fun s hs => ⟨(frames s hs).2.1,(frames s hs).2.2.2⟩) J t (B t) ht jac.2.1
  have atCoord : HasDerivAt (fun s => ((H s)⁻¹.mulVec (J s)) (0,1))
      (((H t)⁻¹.mulVec (B t)) (0,1)) t := by
    exact (ContinuousLinearMap.proj ((0,1) : Index) : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t actual
  have near : ∀ᶠ s : ℂ in 𝓝 t, ‖s‖ < T :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds ht
  have zero : (fun s => ((H s)⁻¹.mulVec (J s)) (0,1)) =ᶠ[𝓝 t] fun _ => 0 :=
    near.mono fun s hs => (proj s hs (J s)).symm.trans (orthogonal s hs)
  rw [proj t ht (B t)]
  exact (atCoord.congr_of_eventuallyEq zero.symm).unique (hasDerivAt_const t (0:ℂ))

theorem S_5_3_cut_jacobi_null_constraints_v1 (h1 : T_5_3_cauchy_hit_base_fderiv) (h2 : T_4_2_null_readout) (h3 : T_4_2_hilbert_form_holo) (h4 : T_4_2_hilbert_jacobi) (h5 : T_5_3_geodesic_covariant_jacobi) (h6 : T_5_3_parallel_frame_coordinates) (h7 : T_5_3_tidal_frame_full) : T_5_3_cut_jacobi_null_constraints :=
  @S_5_3_cut_jacobi_null_constraints_v1.main h1 h2 h3 h4 h5 h6 h7

end ProjectiveTwistorEinsteinGerms.Cards
