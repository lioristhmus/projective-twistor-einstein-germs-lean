module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_material_sky_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_material_sky_hit_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_hit_readout_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_time_vector_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moving_transverse_time_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_time_jet_eq_on_of_launch_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_material_sky_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_material_sky_flow_time_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_canonical_transverse_hit_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology Matrix

private theorem fixedSkyPath_familyAnalytic (isOpen_materialSkyDomain : T_6_3_is_open_material_sky_domain) (materialSkyFlow_timeDerivative : T_6_3_material_sky_flow_time_derivative)
    {F : ℂ × Point → Matrix Index Index ℂ} {Γ : ℂ × (Point × Point × ℂ) → Point}
    {Ω : Set ℂ} {r T : ℝ} (hΩ : IsOpen Ω) {c : Bool × Bool} {x : Point} {z : ℂ × ℂ}
    (q : (0,x,z) ∈ materialSkyDomain Ω r)
    (h : AnalyticOnNhd ℂ (materialSkyFlow F Γ c)
      (materialSkyDomain Ω r ×ˢ ball 0 T)) {t : ℂ} (ht : t ∈ ball 0 T) :
    AnalyticAt ℂ (fixedMaterialSkyPath F Γ c x z) (0,t) ∧
      AnalyticAt ℂ (fixedMaterialSkyVelocity F Γ c x z) (0,t) := by
  let ins : ℂ × ℂ → MaterialSkyParameter ℂ × ℂ := fun u => ((u.1,x,z),u.2)
  have e : AnalyticAt ℂ ins (0,t) := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have mem : ins (0,t) ∈ materialSkyDomain Ω r ×ˢ ball 0 T := ⟨q,ht⟩
  have analytic := h _ mem
  refine ⟨analytic.comp (f := ins) e, ?_⟩
  let read : (MaterialSkyParameter ℂ × ℂ →L[ℂ] Point) →L[ℂ] Point :=
    ContinuousLinearMap.apply ℂ Point (0,1)
  have dt := (read.analyticAt _).comp (f := fderiv ℂ (materialSkyFlow F Γ c)) analytic.fderiv
  apply (dt.comp (f := ins) e).congr
  have openU : IsOpen (materialSkyDomain Ω r ×ˢ ball (0 : ℂ) T) :=
    (isOpen_materialSkyDomain hΩ r).prod isOpen_ball
  have near : ∀ᶠ p in 𝓝 (ins (0,t)), p ∈ materialSkyDomain Ω r ×ˢ ball (0 : ℂ) T :=
    openU.mem_nhds mem
  filter_upwards [e.continuousAt.tendsto.eventually near] with u hu
  exact (materialSkyFlow_timeDerivative (h _ hu)).deriv.symm

private theorem readPhysicalFrameDet {M A : Matrix Index Index ℂ}
    (ortho : Aᵀ * M * A = FixedTangent.metric) : A.det ≠ 0 := by
  intro hz
  have hd := congrArg Matrix.det ortho
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

/-- With the two actual flow families on one common uniform small box, compare
the selected old-angle branches at the same physical launch point. The
residue clocks are forced to agree by the physical pivot's injectivity. -/
private theorem actualMaterialSkyJets_on_common_box (jointMaterialSkyHitTime : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology BigOperators in ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [FiniteDimensional ℂ E], (T_4_2_hit_implicit) → (T_4_2_sky_branch_estimates) → (T_4_2_sky_branch) → (T_holo_osgood) → ∀ {Ω : Set E}, (IsOpen Ω) → ∀ (g : E → MetricField), ∀ (F : E × Point → Matrix Index Index ℂ), ∀ (Γ : E × (Point × Point × ℂ) → Point), ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ {r : ℝ}, ∀ {Tm : ℝ}, (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p,y)) (fun x k t => Γ (p,x,k,t)) ρ R K T) → (∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R)) → (AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom R K T)) → (0 < r) → (r ≤ R) → (3 * r ≤ Tm) → (Tm ≤ T) → ∀ (c : Bool × Bool), AnalyticOnNhd ℂ (materialSkyFlow F Γ c) (materialSkyDomain Ω r ×ˢ Metric.ball 0 Tm) ∧
    AnalyticOnNhd ℂ (fun q => (materialSkyBranch F Γ Tm r c q).2.2) (materialSkyDomain Ω r))) (actualMovingHitReadoutJets : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_jet_trunc_residue → T_6_jet_multivariate_comp_vec → T_6_3_actual_moving_hit_readout_jets) (actualMovingTimeVectorJets : T_6_jet_multivariate_comp_vec → T_6_3_actual_moving_time_vector_jets) (actualMovingTransverseTimeJets : T_6_3_canonical_transverse_hit_jet → T_6_jet_multivariate_comp_lift → T_6_jet_trunc_residue → T_6_jet_trunc_ring_hom → T_6_3_actual_moving_transverse_time_jets) (actualTimeJet_eqOn_of_launchGerm : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_actual_time_jet_eq_on_of_launch_germ) (isOpen_materialSkyDomain : T_6_3_is_open_material_sky_domain) (materialSkyFlow_timeDerivative : T_6_3_material_sky_flow_time_derivative)
    (hitImplicit : T_4_2_hit_implicit) (estimates : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    (transverse : T_6_3_canonical_transverse_hit_jet) (compLift : T_6_jet_multivariate_comp_lift)
    (compVec : T_6_jet_multivariate_comp_vec) (residue : T_6_jet_trunc_residue)
    (mul : T_6_jet_trunc_ring_hom) (inv : T_6_jet_trunc_inv)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    (N : ℕ) {Ω : Set ℂ} (openΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (g h : ℂ → MetricField) (F G : ℂ × Point → Matrix Index Index ℂ)
    (Γ Δ : ℂ × (Point × Point × ℂ) → Point) {ρ σ r K L T : ℝ}
    (dataF : ∀ ε ∈ Ω, IsHitFlowData (g ε) (fun y => F (ε,y)) (fun x v t => Γ (ε,x,v,t)) ρ r K T)
    (dataG : ∀ ε ∈ Ω, IsHitFlowData (h ε) (fun y => G (ε,y)) (fun x v t => Δ (ε,x,v,t)) σ r L T)
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun q => F q i j) (Ω ×ˢ ball 0 r))
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun q => G q i j) (Ω ×ˢ ball 0 r))
    (hΓ : AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom r K T))
    (hΔ : AnalyticOnNhd ℂ Δ (Ω ×ˢ flowDom r L T))
    (sameFrame : ∀ y ∈ ball (0 : Point) r, ∀ i j,
      jetTrunc N (fun ε => F (ε,y) i j) = jetTrunc N (fun ε => G (ε,y) i j))
    (c : Bool × Bool) (x : Point) (z : ℂ × ℂ) (hx : ‖x‖ < r / 5)
    (hz : ‖z.1‖ < 5 / 4) (hz' : ‖z.2‖ < 5 / 4)
    (launch : ∀ᶠ t in 𝓝 (0 : ℂ),
      jetTruncVec N (fun ε => fixedMaterialSkyPath F Γ c x z (ε,t)) =
        jetTruncVec N (fun ε => fixedMaterialSkyPath G Δ c x z (ε,t)) ∧
      jetTruncVec N (fun ε => fixedMaterialSkyVelocity F Γ c x z (ε,t)) =
        jetTruncVec N (fun ε => fixedMaterialSkyVelocity G Δ c x z (ε,t))) :
    let f := fun ε => materialSkyBranch F Γ T r c (ε,x,z)
    let k := fun ε => materialSkyBranch G Δ T r c (ε,x,z)
    jetTruncVec N (fun ε => (f ε).1) = jetTruncVec N (fun ε => (k ε).1) ∧
    jetTrunc N (fun ε => (f ε).2.1) = jetTrunc N (fun ε => (k ε).2.1) ∧
    jetTrunc N (fun ε => (f ε).2.2) = jetTrunc N (fun ε => (k ε).2.2) := by
  let f := fun ε => materialSkyBranch F Γ T r c (ε,x,z)
  let k := fun ε => materialSkyBranch G Δ T r c (ε,x,z)
  let τ := fun ε => (f ε).2.2
  let θ := fun ε => (k ε).2.2
  let A := fixedMaterialSkyPath F Γ c x z
  let B := fixedMaterialSkyPath G Δ c x z
  let V := fixedMaterialSkyVelocity F Γ c x z
  let W := fixedMaterialSkyVelocity G Δ c x z
  let ν : Index := (p1Hat c.1,p1Hat c.2)
  have hr := (dataF 0 h0).1
  have hT := (dataF 0 h0).2.1
  have posT : 0 < T := (mul_pos (by norm_num : (0:ℝ) < 3) hr).trans_le hT
  have q0 : (0,x,z) ∈ materialSkyDomain Ω r := ⟨h0,hx,hz,hz'⟩
  obtain ⟨ja, ta⟩ := jointMaterialSkyHitTime hitImplicit estimates branch osgood openΩ g F Γ dataF hF hΓ
    hr le_rfl hT le_rfl c
  obtain ⟨jb, tb⟩ := jointMaterialSkyHitTime hitImplicit estimates branch osgood openΩ h G Δ dataG hG hΔ
    hr le_rfl hT le_rfl c
  have aj (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) :
      AnalyticAt ℂ A (0,t) ∧ AnalyticAt ℂ V (0,t) :=
    (fixedSkyPath_familyAnalytic isOpen_materialSkyDomain materialSkyFlow_timeDerivative) openΩ q0 ja ht
  have bj (t : ℂ) (ht : t ∈ ball (0 : ℂ) T) :
      AnalyticAt ℂ B (0,t) ∧ AnalyticAt ℂ W (0,t) :=
    (fixedSkyPath_familyAnalytic isOpen_materialSkyDomain materialSkyFlow_timeDerivative) openΩ q0 jb ht
  have ins : AnalyticAt ℂ (fun ε : ℂ => (ε,x,z)) 0 := analyticAt_id.prod analyticAt_const
  have τa : AnalyticAt ℂ τ 0 := (ta _ q0).comp (f := fun ε => (ε,x,z)) ins
  have θa : AnalyticAt ℂ θ 0 := (tb _ q0).comp (f := fun ε => (ε,x,z)) ins
  let makeReadout (J : ℂ × Point → Matrix Index Index ℂ)
      (flow : ℂ × (Point × Point × ℂ) → Point) (ε : ℂ) : PhysicalHitReadout :=
    { frame := fun y => J (ε,y)
      path := fun y v t => flow (ε,y,v,t)
      x := x
      k := materialSkyVelocity J c (ε,x,z)
      w := (materialSkyBranch J flow T r c (ε,x,z)).1
      speed := (materialSkyBranch J flow T r c (ε,x,z)).2.1
      time := (materialSkyBranch J flow T r c (ε,x,z)).2.2
      buffer := T }
  let a := makeReadout F Γ
  let b := makeReadout G Δ
  have sky {m : ℂ → MetricField} {J : ℂ × Point → Matrix Index Index ℂ}
      {flow : ℂ × (Point × Point × ℂ) → Point} {d Bnd : ℝ}
      (data : ∀ ε ∈ Ω, IsHitFlowData (m ε) (fun y => J (ε,y)) (fun x v t => flow (ε,x,v,t)) d r Bnd T)
      (ε : ℂ) (he : ε ∈ Ω) :
      skyHits (makeReadout J flow ε).frame (makeReadout J flow ε).path T r x c z
        (makeReadout J flow ε).w (makeReadout J flow ε).speed (makeReadout J flow ε).time :=
    ((branch (m ε) _ _ d r Bnd T r T (data ε he) hr le_rfl hT le_rfl).1 x c z hx hz hz').1
  have valid {m : ℂ → MetricField} {J : ℂ × Point → Matrix Index Index ℂ}
      {flow : ℂ × (Point × Point × ℂ) → Point} {d Bnd : ℝ}
      (data : ∀ ε ∈ Ω, IsHitFlowData (m ε) (fun y => J (ε,y)) (fun x v t => flow (ε,x,v,t)) d r Bnd T)
      (ε : ℂ) (he : ε ∈ Ω) : (makeReadout J flow ε).valid c := by
    let H := makeReadout J flow ε
    have hh := sky data ε he
    have hp : H.point = hitBase c H.w := hh.2.2.2.1
    have inBall : H.point ∈ ball (0 : Point) r := by
      rw [hp]
      exact mem_ball_zero_iff.mpr hh.1.1
    have radial := (data ε he).2.2.2.2.2.1
    exact ⟨hh.2.2, readPhysicalFrameDet (radial.2 _ inBall).2.1, hh.2.1⟩
  have τT : τ 0 ∈ ball (0 : ℂ) T := mem_ball_zero_iff.mpr (sky dataF 0 h0).2.2.1
  have θT : θ 0 ∈ ball (0 : ℂ) T := mem_ball_zero_iff.mpr (sky dataG 0 h0).2.2.1
  have rootA : ∀ᶠ ε in 𝓝 (0 : ℂ), A (ε,τ ε) ν = 0 := by
    filter_upwards [openΩ.mem_nhds h0] with ε he
    have hp := congrFun (sky dataF ε he).2.2.2.1 ν
    simpa [A, τ, f, ν, fixedMaterialSkyPath, makeReadout, materialSkyFlow, materialSkyVelocity,
      materialSkyBranch, hitBase] using hp
  have rootB : ∀ᶠ ε in 𝓝 (0 : ℂ), B (ε,θ ε) ν = 0 := by
    filter_upwards [openΩ.mem_nhds h0] with ε he
    have hp := congrFun (sky dataG ε he).2.2.2.1 ν
    simpa [B, θ, k, ν, fixedMaterialSkyPath, makeReadout, materialSkyFlow, materialSkyVelocity,
      materialSkyBranch, hitBase] using hp
  have onDisc (P Q : ℂ × ℂ → Point)
      (left : ∀ t ∈ ball (0 : ℂ) T, AnalyticAt ℂ P (0,t))
      (right : ∀ t ∈ ball (0 : ℂ) T, AnalyticAt ℂ Q (0,t))
      (localEq : ∀ᶠ t in 𝓝 (0 : ℂ), jetTruncVec N (fun ε => P (ε,t)) = jetTruncVec N (fun ε => Q (ε,t))) :
      ∀ t ∈ ball (0 : ℂ) T, jetTruncVec N (fun ε => P (ε,t)) = jetTruncVec N (fun ε => Q (ε,t)) := by
    intro t ht
    funext i
    let coord : Point →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact actualTimeJet_eqOn_of_launchGerm commute reads basic N posT
      (fun u => P u i) (fun u => Q u i)
      (fun s hs => (coord.analyticAt _).comp (f := P) (left s hs))
      (fun s hs => (coord.analyticAt _).comp (f := Q) (right s hs))
      (localEq.mono fun s e => congrFun e i) ht
  have fixedP := onDisc A B (fun t ht => (aj t ht).1) (fun t ht => (bj t ht).1) (launch.mono fun _ h => h.1)
  have fixedV := onDisc V W (fun t ht => (aj t ht).2) (fun t ht => (bj t ht).2) (launch.mono fun _ h => h.2)
  have center : A (0,τ 0) ν = B (0,τ 0) ν :=
    (residue N (fun ε => A (ε,τ 0) ν)).symm.trans
      ((congrArg (Amplitude.residue N) (congrFun (fixedP _ τT) ν)).trans
        (residue N (fun ε => B (ε,τ 0) ν)))
  let v₀ := materialSkyVelocity G c ((0 : ℂ),x,z)
  have bound := estimates (h 0) (fun y => G (0,y)) (fun y v t => Δ (0,y,v,t))
    σ r L T r T (dataG 0 h0) hr le_rfl hT le_rfl x c z hx hz hz'
  have pivot : (15 : ℝ) / 16 ≤ ‖v₀ ν‖ := bound.2.2.1
  have xBall : ‖x‖ < r := by linarith
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,close,injective⟩ := dataG 0 h0
  have at0 : τ 0 = θ 0 := by
    apply injective ν x v₀ xBall bound.2.1 (lt_of_lt_of_le (by norm_num) pivot) _ _
      (mem_ball_zero_iff.mp τT) (mem_ball_zero_iff.mp θT)
    change B (0,τ 0) ν = B (0,θ 0) ν
    exact (center.symm.trans rootA.self_of_nhds).trans rootB.self_of_nhds.symm
  have trans : deriv (fun t => B (0,t) ν) (θ 0) ≠ 0 := by
    have hpath := materialSkyFlow_timeDerivative (jb ((0,x,z),θ 0) ⟨q0,θT⟩)
    have hcoord := (ContinuousLinearMap.proj ν : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt (θ 0) hpath
    have read : deriv (fun t => B (0,t) ν) (θ 0) =
        deriv (fun t => Δ (0,x,v₀,t)) (θ 0) ν := by
      rw [hpath.deriv]
      exact hcoord.deriv
    rw [read]
    have small := (close x v₀ (θ 0) xBall bound.2.1 (mem_ball_zero_iff.mp θT)).1
    have hcoordSmall : ‖deriv (fun t => Δ (0,x,v₀,t)) (θ 0) ν - v₀ ν‖ ≤ 1 / 100 :=
      (norm_le_pi_norm (deriv (fun t => Δ (0,x,v₀,t)) (θ 0) - v₀) ν).trans small
    intro hzero
    rw [hzero, zero_sub, norm_neg] at hcoordSmall
    linarith only [pivot,hcoordSmall]
  have nearτ : ∀ᶠ t in 𝓝 (τ 0), t ∈ ball (0 : ℂ) T := isOpen_ball.mem_nhds τT
  have locP := nearτ.mono fun t ht => fixedP t ht
  have locV := nearτ.mono fun t ht => fixedV t ht
  have clock := actualMovingTransverseTimeJets transverse compLift residue mul N c A B τ θ at0 τa θa
    (aj _ τT).1 (bj _ θT).1 trans rootA rootB locP
  have point := actualMovingTimeVectorJets compVec N A B τ θ τa θa (aj _ τT).1 (bj _ τT).1 locP clock
  have velo := actualMovingTimeVectorJets compVec N V W τ θ τa θa (aj _ τT).2 (bj _ τT).2 locV clock
  have nearΩ : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ Ω := openΩ.mem_nhds h0
  have liveF := nearΩ.mono (valid dataF)
  have liveG := nearΩ.mono (valid dataG)
  have y0 : (a 0).point ∈ ball (0 : Point) r := by
    have hh := sky dataF 0 h0
    change A (0,τ 0) ∈ ball (0 : Point) r
    have hp : A (0,τ 0) = hitBase c (a 0).w := hh.2.2.2.1
    rw [hp]
    exact mem_ball_zero_iff.mpr hh.1.1
  have τins : AnalyticAt ℂ (fun ε => (ε,τ ε)) 0 := analyticAt_id.prod τa
  have θins : AnalyticAt ℂ (fun ε => (ε,θ ε)) 0 := analyticAt_id.prod θa
  have nearY : ∀ᶠ y in 𝓝 (a 0).point, y ∈ ball (0 : Point) r := isOpen_ball.mem_nhds y0
  obtain ⟨coords,speed⟩ := actualMovingHitReadoutJets mul inv residue compVec N c
    (fun ε y => F (ε,y)) (fun ε y => G (ε,y)) a b (fun _ => rfl) (fun _ => rfl) liveF liveG
    ((aj _ τT).1.comp (f := fun ε => (ε,τ ε)) τins)
    ((bj _ θT).1.comp (f := fun ε => (ε,θ ε)) θins)
    ((aj _ τT).2.comp (f := fun ε => (ε,τ ε)) τins)
    ((bj _ θT).2.comp (f := fun ε => (ε,θ ε)) θins)
    point velo (fun i j => hF i j _ ⟨h0,y0⟩) (fun i j => hG i j _ ⟨h0,y0⟩)
    (nearY.mono sameFrame)
  exact ⟨coords,speed,clock⟩

/-- The card `T_6_3_actual_material_sky_jets_on_common_box`. -/
theorem S_6_3_actual_material_sky_jets_on_common_box_v1
    (h1 : T_6_2_joint_material_sky_hit_time)
    (h2 : T_6_3_actual_moving_hit_readout_jets)
    (h3 : T_6_3_actual_moving_time_vector_jets)
    (h4 : T_6_3_actual_moving_transverse_time_jets)
    (h5 : T_6_3_actual_time_jet_eq_on_of_launch_germ)
    (h6 : T_6_3_is_open_material_sky_domain)
    (h7 : T_6_3_material_sky_flow_time_derivative)
    (h8 : T_4_2_hit_implicit)
    (h9 : T_4_2_sky_branch_estimates)
    (h10 : T_4_2_sky_branch)
    (h11 : T_holo_osgood)
    (h12 : T_6_3_canonical_transverse_hit_jet)
    (h13 : T_6_jet_multivariate_comp_lift)
    (h14 : T_6_jet_multivariate_comp_vec)
    (h15 : T_6_jet_trunc_residue)
    (h16 : T_6_jet_trunc_ring_hom)
    (h17 : T_6_jet_trunc_inv)
    (h18 : T_6_amp_coeff_spatial_deriv)
    (h19 : T_6_jet_coeff_trunc_formula)
    (h20 : T_5_jet_coeff_basic) :
    T_6_3_actual_material_sky_jets_on_common_box := by
  unfold T_6_3_actual_material_sky_jets_on_common_box
  intro N Ω openΩ h0 g h F G Γ Δ ρ σ r K L T dataF dataG hF hG hΓ hΔ sameFrame c x z hx hz hz' launch
  exact @actualMaterialSkyJets_on_common_box (by unfold T_6_2_joint_material_sky_hit_time at h1; intro a1 a2 a3 a4 _c5 _c6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27; exact @h1 a1 a2 a3 a4 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27) (fun _ _ _ _ => h2) (fun _ => h3) (fun _ _ _ _ => h4) (fun _ _ _ => h5) h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 N Ω openΩ h0 g h F G Γ Δ ρ σ r K L T dataF dataG hF hG hΓ hΔ sameFrame c x z hx hz hz' launch

end ProjectiveTwistorEinsteinGerms.Cards
