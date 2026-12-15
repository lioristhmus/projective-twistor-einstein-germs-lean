module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_join_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_family_local_product_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_triple_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_mixed_angles_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix

/-- H.1 and H.4. At any retained generated direction, including a boundary
direction, the very same mixed contact edge sends the open model sky to
the original rooted angular graph. Reading the inverse edge on that
graph gives a jointly analytic left inverse. Keep one holomorphic square
root of the angular Jacobian on the resulting product. -/
private def T_9_12_mixed_angles_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (s₀ : H1PassiveParameterV1 k) (z₀ : P9Pt) (c : α) (r₀ : H3ModQ)
    (Δ₀ : Set (H1PassiveParameterV1 k)) (V₀ : Set H3ModQ)
    (angle : H1PassiveParameterV1 k × H3ModQ → H3ModQ)
    (f g : H1PassiveParameterV1 k → P9Pt → P9Pt) (ρ width : ℝ),
    let B := H1PassiveParameterV1 k
    let j := F.base.rootAtlas.index c
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let Z := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let q₀ := u z₀
    let ray := fun (s : B) (r : H3ModQ) => h912LegCoordV1 (O s.1 s.2) j (r 0,r 1)
    let χ := fun (s : B) (q : H3ModQ) => angle (s,q)
    let η := fun (s : B) (r : H3ModQ) => u (g s (ray s r))
    CompactModelSky z₀ → ((s₀,0),r₀) ∈ F.base.rootCore c →
    IsOpen Δ₀ → s₀ ∈ Δ₀ → IsOpen V₀ → q₀ ∈ V₀ →
    χ s₀ q₀ = r₀ → AnalyticOnNhd ℂ angle (Δ₀ ×ˢ V₀) →
    0 < ρ →
    AnalyticOnNhd ℂ (fun p : B × P9Pt => f p.1 p.2) (ball s₀ ρ ×ˢ ball z₀ ρ) →
    AnalyticOnNhd ℂ (fun p : B × P9Pt => g p.1 p.2) (ball s₀ ρ ×ˢ ball (f s₀ z₀) ρ) →
    (∀ s ∈ ball s₀ ρ, ∀ z ∈ ball z₀ ρ, g s (f s z) = z) →
    0 < width →
    (∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, CompactModelSky z →
      ray s (χ s (u z)) = f s z) →
    ∃ (Ω : Set B) (Xt Xs : Set H3ModQ) (J : B → H3ModQ → ℂ),
      IsOpen Ω ∧ s₀ ∈ Ω ∧ IsOpen Xt ∧ q₀ ∈ Xt ∧ IsOpen Xs ∧ χ s₀ q₀ ∈ Xs ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω ×ˢ Xt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω ×ˢ Xs) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => J p.1 p.2) (Ω ×ˢ Xt) ∧
      (∀ s ∈ Ω, LeftInvOn (η s) (χ s) Xt) ∧
      (∀ s ∈ Ω, ∀ q ∈ Xt, J s q ≠ 0 ∧ (J s q) ^ 2 =
        (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
         fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
      Ω ⊆ Δ₀ ∧ Ω ⊆ ball s₀ ρ ∧ Ω ⊆ ball s₀ width ∧
      Xt ⊆ V₀ ∧ MapsTo Z Xt (ball z₀ ρ) ∧ MapsTo Z Xt (ball z₀ width) ∧
      (∀ s ∈ Ω, MapsTo (χ s) Xt Xs) ∧
      (∀ s ∈ Ω, ∀ q ∈ Xt, f s (Z q) = ray s (χ s q)) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => ray p.1 p.2) (Ω ×ˢ Xs) ∧
      (∀ s ∈ Ω, MapsTo (ray s) Xs (ball (f s₀ z₀) ρ)) ∧
      (∀ s ∈ Ω, (s,0) ∈ F.base.rootAtlas.X c) ∧ Xs ⊆ F.base.rootAtlas.V c
end

-- Proof adapted from S_9_12_mixed_angles_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix BigOperators

-- The closed unit bidisc is the closure of the open unit ball for the
-- sup norm. Continue from an interior product about a nearby direction
-- to the entire ball about the specified parameter and direction.
private lemma angular_germ {k : ℕ} {x : H1PassiveParameterV1 k × H3ModQ}
    {a b : H1PassiveParameterV1 k × H3ModQ → P9Pt}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hx : x.2 ∈ Metric.closedBall (0 : H3ModQ) 1)
    (h : ∀ᶠ p : H1PassiveParameterV1 k × H3ModQ in 𝓝 x, p.2 ∈ Metric.closedBall (0 : H3ModQ) 1 → a p = b p) :
    a =ᶠ[𝓝 x] b := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (hb.eventually_analyticAt.and h))
  have han : AnalyticOnNhd ℂ a (Metric.ball x δ) := fun _ hz => (hsub hz).1
  have hbn : AnalyticOnNhd ℂ b (Metric.ball x δ) := fun _ hz => (hsub hz).2.1
  have hc : x.2 ∈ closure (Metric.ball (0 : H3ModQ) 1) := by
    rwa [closure_ball _ one_ne_zero]
  have ct : ContinuousAt (fun q : H3ModQ => (x.1,q)) x.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hh : (fun q : H3ModQ => (x.1,q)) ⁻¹' Metric.ball x δ ∈ 𝓝 x.2 :=
    ct.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  obtain ⟨r,hr,hi⟩ := mem_closure_iff_nhds.mp hc _ hh
  have hy : (x.1,r) ∈ Metric.ball x δ := hr
  have he : a =ᶠ[𝓝 (x.1,r)] b := by
    have hs : ∀ᶠ z : H1PassiveParameterV1 k × H3ModQ in 𝓝 (x.1,r),
        z.2 ∈ Metric.ball (0 : H3ModQ) 1 :=
      continuousAt_snd.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hi)
    filter_upwards [Metric.isOpen_ball.mem_nhds hy,hs] with z hz hs'
    exact (hsub hz).2.2 (Metric.ball_subset_closedBall hs')
  have hag := han.eqOn_of_preconnected_of_eventuallyEq hbn
    (convex_ball x δ).isPreconnected hy he
  exact eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    fun _ hz => hag hz

private lemma model_analytic (q : H3ModQ) :
    AnalyticAt ℂ (fun r : H3ModQ => (![0,0,r 0,0,r 1] : P9Pt)) q := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q

private lemma angle_analytic (z : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => (![w 2,w 4] : H3ModQ)) z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact (ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z
  · exact (ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z

-- Specialize the local Jacobian argument of the physical arrow tubes
-- to passive parameters. The inverse is the actual mixed angular read.
private abbrev angleProj (j : Fin 2) : H3ModQ →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j
private lemma local_root {k : ℕ} (Ω_B : Set (H1PassiveParameterV1 k))
    (p₀ : H1PassiveParameterV1 k) (V_t2 : Set H3ModQ) (q₀_tgt : H3ModQ)
    (χ χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
    (hΩBo : IsOpen Ω_B) (hp0B : p₀ ∈ Ω_B) (ho : IsOpen V_t2) (hq : q₀_tgt ∈ V_t2)
    (hχAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω_B ×ˢ V_t2))
    (hχInvAn : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2)
      (p₀,χ p₀ q₀_tgt))
    (hχ_props : ∀ p ∈ Ω_B, LeftInvOn (χInv p) (χ p) V_t2) :
    ∃ (Ω_C : Set (H1PassiveParameterV1 k)) (Z : Set H3ModQ)
        (J : H1PassiveParameterV1 k → H3ModQ → ℂ),
      IsOpen Ω_C ∧ p₀ ∈ Ω_C ∧ Ω_C ⊆ Ω_B ∧ IsOpen Z ∧ q₀_tgt ∈ Z ∧ Z ⊆ V_t2 ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω_C ×ˢ Z) ∧
      ∀ p ∈ Ω_C, ∀ q ∈ Z, J p q ≠ 0 ∧ (J p q) ^ 2 =
        (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) := by
  -- Analytic determinant `det(D_q χ p q)` and holomorphic square root `J p q`.
  let detFn : H1PassiveParameterV1 k × H3ModQ → ℂ := fun x =>
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![1, 0] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![0, 1] -
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![0, 1] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![1, 0]
  have hDetAn : AnalyticOnNhd ℂ detFn (Ω_B ×ˢ V_t2) := by
    have hPart : ∀ (j : Fin 2) (v : H3ModQ),
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => fderiv ℂ (fun w => χ x.1 w j) x.2 v) (Ω_B ×ˢ V_t2) := by
      intro j v x hx
      have hFj : AnalyticOnNhd ℂ (fun y : H1PassiveParameterV1 k × H3ModQ => χ y.1 y.2 j) (Ω_B ×ˢ V_t2) :=
        fun y hy => ((angleProj j).analyticAt _).comp (f := fun z : H1PassiveParameterV1 k × H3ModQ => χ z.1 z.2) (hχAn y hy)
      have hAn := ((ContinuousLinearMap.apply ℂ ℂ ((0 : H1PassiveParameterV1 k), v)).analyticAt _).comp
        ((hFj x hx).fderiv (𝕜 := ℂ))
      refine hAn.congr ?_
      filter_upwards [(hΩBo.prod ho).mem_nhds hx] with y hy
      have hC := (hFj y hy).differentiableAt.hasFDerivAt.comp y.2
        ((hasFDerivAt_const (𝕜 := ℂ) y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) y.2))
      exact (congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v) hC.fderiv).symm
    intro x hx
    exact ((hPart 0 ![1, 0] x hx).mul (hPart 1 ![0, 1] x hx)).sub
      ((hPart 0 ![0, 1] x hx).mul (hPart 1 ![1, 0] x hx))
  have hDet0Ne : detFn (p₀, q₀_tgt) ≠ 0 := by
    have hD1 : DifferentiableAt ℂ (χ p₀) q₀_tgt :=
      ((hχAn (p₀, q₀_tgt) ⟨hp0B, hq⟩).comp (f := fun w : H3ModQ => (p₀, w))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hD2 : DifferentiableAt ℂ (χInv p₀) (χ p₀ q₀_tgt) :=
      ((hχInvAn).comp
        (f := fun u : H3ModQ => (p₀, u)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hComp : (χInv p₀ ∘ χ p₀) =ᶠ[𝓝 q₀_tgt] id :=
      Filter.eventually_of_mem (ho.mem_nhds hq)
        (fun q hq => hχ_props p₀ hp0B hq)
    have hCLM : (fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt)).comp (fderiv ℂ (χ p₀) q₀_tgt) = ContinuousLinearMap.id ℂ H3ModQ :=
      (hD2.hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv.symm.trans (hComp.fderiv_eq.trans (hasFDerivAt_id q₀_tgt).fderiv)
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) i
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt) (Pi.single j 1) i
    have hMul : M2 * M1 = 1 := by
      ext i j
      have hBasis : fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) =
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 0) • Pi.single 0 1 +
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 1) • Pi.single 1 1 := by
        ext l; fin_cases l <;> simp
      have hEv := congrFun (congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L (Pi.single j 1)) hCLM) i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hEv
      rw [hBasis, map_add, map_smul, map_smul] at hEv
      simpa [M1, M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm] using hEv
    have hM1det : M1.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hMul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hCoord : ∀ (i : Fin 2) (v : H3ModQ), fderiv ℂ (fun w => χ p₀ w i) q₀_tgt v = fderiv ℂ (χ p₀) q₀_tgt v i :=
      fun i v => congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v)
        (((angleProj i).hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv)
    have he0 : (![1, 0] : H3ModQ) = Pi.single 0 1 := funext fun j => by fin_cases j <;> simp
    have he1 : (![0, 1] : H3ModQ) = Pi.single 1 1 := funext fun j => by fin_cases j <;> simp
    have hDetEq : detFn (p₀, q₀_tgt) = M1.det := by
      simp only [detFn, hCoord, he0, he1, M1, Matrix.det_fin_two, Matrix.of_apply]
    rwa [hDetEq]
  let d0 : ℂ := detFn (p₀, q₀_tgt)
  let c0 : ℂ := Complex.exp (Complex.log d0 / 2)
  have hc0Ne : c0 ≠ 0 := Complex.exp_ne_zero _
  have hc0Sq : c0 ^ 2 = d0 := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hDet0Ne]
  let g : ℂ → ℂ := fun z => z * z
  have hg : AnalyticAt ℂ g c0 := analyticAt_id.fun_mul analyticAt_id
  have hg' : deriv g c0 ≠ 0 := by
    have h : HasDerivAt g (1 * c0 + c0 * 1 : ℂ) c0 :=
      (hasDerivAt_id c0).fun_mul (hasDerivAt_id c0)
    rw [h.deriv, one_mul, mul_one, ← two_mul]
    exact mul_ne_zero (by norm_num) hc0Ne
  let β : ℂ → ℂ := hg.hasStrictDerivAt.localInverse g (deriv g c0) c0 hg'
  have hgc : g c0 = d0 := by rw [← hc0Sq,sq]
  have hloc : AnalyticAt ℂ β d0 := hgc ▸
    (show AnalyticAt ℂ β (g c0) from hg.analyticAt_localInverse hg')
  have hright : ∀ᶠ z : ℂ in 𝓝 d0, g (β z) = z := by
    rw [← hgc]
    exact hg.hasStrictDerivAt.eventually_right_inverse hg'
  have hs : {z | AnalyticAt ℂ β z ∧ g (β z) = z ∧ z ≠ 0} ∈ 𝓝 d0 :=
    hloc.eventually_analyticAt.and (hright.and (eventually_ne_nhds hDet0Ne))
  have hBallNhds : (Ω_B ×ˢ V_t2) ∩ detFn ⁻¹' {z | AnalyticAt ℂ β z ∧ g (β z) = z ∧ z ≠ 0}
      ∈ 𝓝 (p₀, q₀_tgt) :=
    inter_mem ((hΩBo.prod ho).mem_nhds ⟨hp0B,hq⟩)
      ((hDetAn _ ⟨hp0B,hq⟩).continuousAt hs)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hBallNhds
  obtain ⟨S_c, hSc, T_c, hTc, hSTc⟩ := hBallNhds
  obtain ⟨Ω_C, hΩcS, hΩCo, hp0C⟩ := _root_.mem_nhds_iff.mp hSc
  obtain ⟨ρ_t3, hρt3, hBt3T⟩ := Metric.mem_nhds_iff.mp hTc
  let V_t3 : Set H3ModQ := Metric.ball q₀_tgt ρ_t3
  have hΩC_B : Ω_C ⊆ Ω_B := fun p hp => (hSTc (Set.mk_mem_prod (hΩcS hp) (mem_of_mem_nhds hTc))).1.1
  have hVt3_sub : V_t3 ⊆ V_t2 := fun q hq => (hSTc (Set.mk_mem_prod (hΩcS hp0C) (hBt3T hq))).1.2

  let J : H1PassiveParameterV1 k → H3ModQ → ℂ := fun p q => β (detFn (p,q))
  have hInDom : ∀ x ∈ Ω_C ×ˢ V_t3, AnalyticAt ℂ β (detFn x) ∧
      g (β (detFn x)) = detFn x ∧ detFn x ≠ 0 :=
    fun _ hx => (hSTc (Set.mk_mem_prod (hΩcS hx.1) (hBt3T hx.2))).2
  refine ⟨Ω_C,V_t3,J,hΩCo,hp0C,hΩC_B,Metric.isOpen_ball,Metric.mem_ball_self hρt3,hVt3_sub,?_,?_⟩
  · intro x hx
    exact (hInDom x hx).1.comp (f := detFn) (hDetAn x ⟨hΩC_B hx.1,hVt3_sub hx.2⟩)
  · intro p hp q hq
    obtain ⟨_,hb,hn⟩ := hInDom (p,q) ⟨hp,hq⟩
    refine ⟨?_,by rw [sq]; exact hb⟩
    intro he
    apply hn
    exact hb.symm.trans (show J p q * J p q = 0 by rw [he,zero_mul])

-- Use the five coordinate actions on the retained generator, divided
-- by its nonzero symbol in exactly the supplied root chart.
private lemma ray_analytic (readout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (s₀ : H1PassiveParameterV1 k) (r₀ : H3ModQ)
    (hr : ((s₀,0),r₀) ∈ F.base.rootCore c) :
    AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × H3ModQ =>
      h912LegCoordV1 (O t.1.1 t.1.2) (F.base.rootAtlas.index c) (t.2 0,t.2 1)) (s₀,r₀) := by
  let P := F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c
  have ho : IsOpen P :=
    (F.base.rootAtlas.open_base c).prod (F.base.rootAtlas.open_angle c)
  have hp : ((s₀,0),r₀) ∈ P := (F.base.rootCore_actual c hr).2
  have hread := readout a Tin Rrad D L O sites F.base
  dsimp only at hread
  obtain ⟨hden,hratio⟩ := (hread.2 c).2.1
  have hold : AnalyticAt ℂ
      (fun p : H1PassivePointV1 k × H3ModQ =>
        let o := O p.1.1.1 p.1.1.2
        let i := F.base.rootAtlas.index c
        atlasCoord o.phiY
          (o.Q p.1.2 (o.modPatch i).1 (o.modPatch i).2 (p.2 0,p.2 1)) i) ((s₀,0),r₀) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hdiv : AnalyticAt ℂ
        (fun q : H1PassivePointV1 k × H3ModQ =>
          h1CoordSymbolActionReadV2 F.base c j q /
            opModPrincipal 0 (F.base.rootAtlas.standard c q.1 (F.base.localGenerator c q.1))
              (q.2 0,q.2 1) 1) ((s₀,0),r₀) :=
      (F.coord_action_an c j _ hp).div (hden _ hp) (hratio _ hp).1
    refine hdiv.congr ?_
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (hratio q hq).2 j
  have hins : AnalyticAt ℂ
      (fun t : H1PassiveParameterV1 k × H3ModQ => ((t.1,(0 : MPt)),t.2)) (s₀,r₀) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  exact hold.comp_of_eq hins rfl

open Metric in
private theorem S_9_12_mixed_angles_v1_projective_v1_v1
    (readout : T_h_1_relative_sky_contact_readout_v1_projective_v1) : T_9_12_mixed_angles_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F s₀ z₀ c r₀ Δ₀ V₀
    angle f g ρ width B j u Z q₀ ray χ η hz hr hΔ hs₀ hV hq₀ hχ₀ hχ hρ hf hg hleft hw hagree
  have hZu : Z q₀ = z₀ := by
    have h : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz.1
    funext i
    fin_cases i
    · exact h.1.symm
    · exact h.2.1.symm
    · rfl
    · exact h.2.2.symm
    · rfl
  have huZ (q : H3ModQ) : u (Z q) = q := by
    funext i
    fin_cases i <;> rfl
  have hclosed : q₀ ∈ closedBall (0 : H3ModQ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact hz.2.1
    · exact hz.2.2
  have hcenter : ray s₀ r₀ = f s₀ z₀ := by
    rw [← hχ₀]
    exact hagree s₀ (mem_ball_self hw) z₀ (mem_ball_self hw) hz
  let x : B × H3ModQ := (s₀,q₀)
  let y : B × H3ModQ := (s₀,r₀)
  have hR : AnalyticAt ℂ (fun p : B × H3ModQ => ray p.1 p.2) y :=
    ray_analytic readout F c s₀ r₀ hr
  have hG : AnalyticAt ℂ (fun p : B × H3ModQ => (p.1,ray p.1 p.2)) y :=
    analyticAt_fst.prod hR
  have hgy : (s₀,ray s₀ r₀) ∈ ball s₀ ρ ×ˢ ball (f s₀ z₀) ρ := by
    rw [hcenter]
    exact ⟨mem_ball_self hρ,mem_ball_self hρ⟩
  have hη : AnalyticAt ℂ (fun p : B × H3ModQ => η p.1 p.2) y := by
    have hgg : AnalyticAt ℂ (fun p : B × H3ModQ => g p.1 (ray p.1 p.2)) y :=
      (hg _ hgy).comp_of_eq hG rfl
    exact (angle_analytic _).comp_of_eq hgg rfl
  -- On the original side, retain one product on which the entire
  -- inverse word can be evaluated, with the original root still valid.
  have hX : AnalyticAt ℂ (fun p : B × H3ModQ => ((p.1,(0 : MPt)),p.2)) y :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hgood : ∀ᶠ p : B × H3ModQ in 𝓝 y,
      AnalyticAt ℂ (fun t : B × H3ModQ => η t.1 t.2) p ∧
      AnalyticAt ℂ (fun t : B × H3ModQ => ray t.1 t.2) p ∧
      (p.1,ray p.1 p.2) ∈ ball s₀ ρ ×ˢ ball (f s₀ z₀) ρ ∧
      ((p.1,0),p.2) ∈ F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c :=
    by
      have h1 : ∀ᶠ p : B × H3ModQ in 𝓝 y,
          (p.1,ray p.1 p.2) ∈ ball s₀ ρ ×ˢ ball (f s₀ z₀) ρ :=
        hG.continuousAt.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds hgy)
      have h2 : ∀ᶠ p : B × H3ModQ in 𝓝 y,
          ((p.1,0),p.2) ∈ F.base.rootAtlas.X c ×ˢ F.base.rootAtlas.V c :=
        hX.continuousAt.preimage_mem_nhds
          (((F.base.rootAtlas.open_base c).prod (F.base.rootAtlas.open_angle c)).mem_nhds
            (F.base.rootCore_actual c hr).2)
      exact hη.eventually_analyticAt.and (hR.eventually_analyticAt.and (h1.and h2))
  obtain ⟨Δs,Xs,oΔs,hs,oXs,hrs,hsource⟩ := mem_nhds_prod_iff'.mp hgood
  have hrs' : χ s₀ q₀ ∈ Xs := by rw [hχ₀]; exact hrs
  have hA : AnalyticAt ℂ (fun p : B × H3ModQ => (p.1,χ p.1 p.2)) x :=
    analyticAt_fst.prod (hχ _ ⟨hs₀,hq₀⟩)
  have hZ : AnalyticAt ℂ (fun p : B × H3ModQ => (p.1,Z p.2)) x :=
    analyticAt_fst.prod ((model_analytic q₀).comp_of_eq
      (analyticAt_snd : AnalyticAt ℂ Prod.snd x) rfl)
  let a₁ := fun p : B × H3ModQ => f p.1 (Z p.2)
  let a₂ := fun p : B × H3ModQ => ray p.1 (χ p.1 p.2)
  have hZmem {r : ℝ} (h : 0 < r) : (s₀,Z q₀) ∈ ball s₀ r ×ˢ ball z₀ r := by
    rw [hZu]
    exact ⟨mem_ball_self h,mem_ball_self h⟩
  have ha₁ : AnalyticAt ℂ a₁ x := (hf _ (hZmem hρ)).comp_of_eq hZ rfl
  have ha₂ : AnalyticAt ℂ a₂ x := hR.comp_of_eq hA (Prod.ext rfl hχ₀)
  have hwide : ∀ᶠ p : B × H3ModQ in 𝓝 x, (p.1,Z p.2) ∈ ball s₀ width ×ˢ ball z₀ width :=
    hZ.continuousAt.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds (hZmem hw))
  have hag : a₁ =ᶠ[𝓝 x] a₂ := by
    refine angular_germ ha₁ ha₂ hclosed ?_
    filter_upwards [hwide] with p hp
    intro hq
    rw [mem_closedBall,dist_zero_right] at hq
    have hbound := (pi_norm_le_iff_of_nonneg zero_le_one).mp hq
    have hsky : CompactModelSky (Z p.2) :=
      ⟨⟨rfl,rfl,rfl⟩,hbound 0,hbound 1⟩
    have he := hagree p.1 hp.1 (Z p.2) hp.2 hsky
    rw [huZ] at he
    exact he.symm
  -- Restrict after continuation. On this whole product the given
  -- contact inverse, followed by coordinate projection, inverts χ.
  have hsmall : ∀ᶠ p : B × H3ModQ in 𝓝 x,
      p ∈ Δ₀ ×ˢ V₀ ∧ (p.1,Z p.2) ∈ ball s₀ ρ ×ˢ ball z₀ ρ ∧
      (p.1,Z p.2) ∈ ball s₀ width ×ˢ ball z₀ width ∧
      (p.1,χ p.1 p.2) ∈ Δs ×ˢ Xs ∧ a₁ p = a₂ p :=
    by
      have h1 : ∀ᶠ p : B × H3ModQ in 𝓝 x, p ∈ Δ₀ ×ˢ V₀ :=
        (hΔ.prod hV).mem_nhds ⟨hs₀,hq₀⟩
      have h2 : ∀ᶠ p : B × H3ModQ in 𝓝 x, (p.1,Z p.2) ∈ ball s₀ ρ ×ˢ ball z₀ ρ :=
        hZ.continuousAt.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds (hZmem hρ))
      have h3 : ∀ᶠ p : B × H3ModQ in 𝓝 x, (p.1,χ p.1 p.2) ∈ Δs ×ˢ Xs :=
        hA.continuousAt.preimage_mem_nhds ((oΔs.prod oXs).mem_nhds ⟨hs,hrs'⟩)
      exact h1.and (h2.and (hwide.and (h3.and hag)))
  obtain ⟨Δt,T,oΔt,ht,oT,hqt,htarget⟩ := mem_nhds_prod_iff'.mp hsmall
  have hchi : AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Δt ×ˢ T) :=
    fun p hp => hχ p (htarget hp).1
  have hinv : ∀ s ∈ Δt, LeftInvOn (η s) (χ s) T := by
    intro s hs q hq
    have hh := htarget (mk_mem_prod hs hq)
    have he : f s (Z q) = ray s (χ s q) := hh.2.2.2.2
    change u (g s (ray s (χ s q))) = q
    rw [← he,hleft s hh.2.1.1 _ hh.2.1.2,huZ]
  have hi : AnalyticAt ℂ (fun p : B × H3ModQ => η p.1 p.2) (s₀,χ s₀ q₀) := by
    rw [hχ₀]
    exact hη
  obtain ⟨Ω,Xt,J,oΩ,hsΩ,subΩ,oXt,hqt',subXt,hJ,hsq⟩ :=
    local_root Δt s₀ T q₀ χ η oΔt ht oT hqt hchi hi hinv
  have hΩ (s) (hs : s ∈ Ω) := htarget (mk_mem_prod (subΩ hs) hqt)
  have hXt (q) (hq : q ∈ Xt) := htarget (mk_mem_prod ht (subXt hq))
  have hΩs : Ω ⊆ Δs := fun s h => (hΩ s h).2.2.2.1.1
  have hsrc := prod_mono hΩs (Subset.rfl : Xs ⊆ Xs)
  refine ⟨Ω,Xt,Xs,J,oΩ,hsΩ,oXt,hqt',oXs,hrs',hchi.mono (prod_mono subΩ subXt),
    fun _ hp => (hsource (hsrc hp)).1,hJ,fun s h _ hq => hinv s (subΩ h) (subXt hq),hsq,
    fun s h => (hΩ s h).1.1,fun s h => (hΩ s h).2.1.1,fun s h => (hΩ s h).2.2.1.1,
    fun q h => (hXt q h).1.2,fun q h => (hXt q h).2.1.2,fun q h => (hXt q h).2.2.1.2,
    ?_,?_,fun _ hp => (hsource (hsrc hp)).2.1,?_,?_,?_⟩
  · exact fun s h q hq => (htarget (mk_mem_prod (subΩ h) (subXt hq))).2.2.2.1.2
  · exact fun s h q hq => (htarget (mk_mem_prod (subΩ h) (subXt hq))).2.2.2.2
  · exact fun s h r he => (hsource (mk_mem_prod (hΩs h) he)).2.2.1.2
  · exact fun s h => (hsource (mk_mem_prod (hΩs h) hrs)).2.2.2.1
  · exact fun _ he => (hsource (mk_mem_prod hs he)).2.2.2.2


end ProjectiveStep0
end

-- Local proposition from T_9_12_mixed_frame_height_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix

/-- H.1 and H.4. Combine the given angular comparison, marked chart and
generated axis with the mixed contact lift on a single open product.
Retain the prescribed angular square root and all nonzero heights.
The central mark uses the original cone vector, sky frame and root.
For a comparison with the specified principal scalar, changing the
generated frame normalizes this scalar and its square. No regularity
of the generated frame, or existence of such a comparison, is assumed. -/
private def T_9_12_mixed_frame_height_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (s₀ : H1PassiveParameterV1 k) (z₀ : P9Pt) (a₁ : α) (r₀ : H3ModQ)
    {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F a₁ (s₀,0) r₀ B₀ U₀)
    (angle : H1PassiveParameterV1 k × H3ModQ → H3ModQ)
    (f g : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ),
    let B := H1PassiveParameterV1 k
    let Q := fun s : B => O s.1 s.2
    let j₀ := F.base.rootAtlas.index a₁
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let Z := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let q₀ := u z₀
    let ray := fun (s : B) (r : H3ModQ) => h912LegCoordV1 (Q s) j₀ (r 0,r 1)
    let χ := fun (s : B) (q : H3ModQ) => angle (s,q)
    let η := fun (s : B) (r : H3ModQ) => u (g s (ray s r))
    let j := fun s : B => I.phi (s,0)
    let h := fun s q => (j s (h1ChosenStraighteningAxisV1 q 1)).2 0
    let Φ := fun s => f1ContactSymplect (f s) (c s)
    let lam := fun s q => (c s (Z q) * h s (χ s q))⁻¹
    let e := fun s => (Q s).coneFrame 0
    let sky := fun p : B × H3ModQ => (Q p.1).skyFrame 0 j₀ (angle p 0,angle p 1)
    let line := fun p : B × H3ModQ =>
      (F.base.rootAtlas.line a₁).frame.line ((p.1,0),angle p) 1
    let old := fun s => e s * sky (s,q₀) / line (s,q₀)
    let m := fun s => c s z₀ * line (s,q₀) / (e s * sky (s,q₀))
    ∀ (Ωχ : Set B) (Yt Ys : Set H3ModQ) (R : B → H3ModQ → ℂ)
      (Bj Bi : Set B) (Vi : Set H3ModQ) (i : B → F1PhasePt → F1PhasePt)
      (ρ a₀ : ℝ) (Δ : Set B) (W : Set F1PhasePt),
    CompactModelSky z₀ → ((s₀,0),r₀) ∈ F.base.rootCore a₁ → χ s₀ q₀ = r₀ →
    IsOpen Ωχ → s₀ ∈ Ωχ → IsOpen Yt → q₀ ∈ Yt → IsOpen Ys → χ s₀ q₀ ∈ Ys →
    AnalyticOnNhd ℂ angle (Ωχ ×ˢ Yt) →
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ωχ ×ˢ Ys) →
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ωχ ×ˢ Yt) →
    (∀ s ∈ Ωχ, LeftInvOn (η s) (χ s) Yt) →
    (∀ s ∈ Ωχ, ∀ q ∈ Yt, R s q ≠ 0 ∧ (R s q) ^ 2 =
      (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
       fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) →
    (∀ s ∈ Ωχ, ∀ q ∈ Yt, f s (Z q) = ray s (χ s q)) →
    AnalyticOnNhd ℂ sky (Ωχ ×ˢ Yt) → AnalyticOnNhd ℂ line (Ωχ ×ˢ Yt) →
    (∀ p ∈ Ωχ ×ˢ Yt, sky p ≠ 0 ∧ line p ≠ 0) →
    IsOpen Bj → s₀ ∈ Bj →
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => h p.1 p.2) (Bj ×ˢ ball r₀ I.rV) →
    (∀ s ∈ Bj, ∀ r ∈ ball r₀ I.rV, h s r ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      j s (h1ChosenStraighteningAxisV1 r t) = f1ContactToPhase (ray s r) (h s r * t)) →
    IsOpen Bi → s₀ ∈ Bi → IsOpen Vi → q₀ ∈ Vi →
    (∀ q ∈ Vi, ∀ t : ℂ, t ≠ 0 → ∀ s ∈ Bi,
      i s (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (Z q) t) →
    0 < ρ → AnalyticOnNhd ℂ (fun p : B × P9Pt => c p.1 p.2) (ball s₀ ρ ×ˢ ball z₀ ρ) →
    (∀ s ∈ ball s₀ ρ, ∀ z ∈ ball z₀ ρ, c s z ≠ 0) →
    0 < a₀ → a₀ ≤ ρ → IsOpen Δ → s₀ ∈ Δ → Δ ⊆ ball s₀ ρ →
    (∀ s ∈ Δ, ∀ z ∈ ball z₀ a₀, ∀ t : ℂ, t ≠ 0 →
      f1ContactToPhase z t ∈ W ∧
      Φ s (f1ContactToPhase z t) = f1ContactToPhase (f s z) ((c s z)⁻¹ * t)) →
    ∃ (Ω : Set B) (Xt Xs : Set H3ModQ),
      IsOpen Ω ∧ s₀ ∈ Ω ∧ IsOpen Xt ∧ q₀ ∈ Xt ∧ IsOpen Xs ∧ χ s₀ q₀ ∈ Xs ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => χ p.1 p.2) (Ω ×ˢ Xt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => η p.1 p.2) (Ω ×ˢ Xs) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => R p.1 p.2) (Ω ×ˢ Xt) ∧
      AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω ×ˢ Xt) ∧
      (∀ s ∈ Ω, LeftInvOn (η s) (χ s) Xt) ∧
      (∀ s ∈ Ω, ∀ q ∈ Xt, R s q ≠ 0 ∧ (R s q) ^ 2 =
        (fderiv ℂ (fun w => χ s w 0) q ![1,0] * fderiv ℂ (fun w => χ s w 1) q ![0,1] -
         fderiv ℂ (fun w => χ s w 0) q ![0,1] * fderiv ℂ (fun w => χ s w 1) q ![1,0])) ∧
      i s₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W ∧
      (∀ q ∈ Xt, ∀ s ∈ Ω, lam s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        Φ s (i s (h1ChosenStraighteningAxisV1 q t)) =
          j s (h1ChosenStraighteningAxisV1 (χ s q) (lam s q * t))) ∧
      Ω ⊆ Ωχ ∧ Ω ⊆ Bj ∧ Ω ⊆ Bi ∧ Ω ⊆ Δ ∧
      Xt ⊆ Yt ∧ Xt ⊆ Vi ∧ Xs ⊆ Ys ∧ Xs ⊆ ball r₀ I.rV ∧
      MapsTo Z Xt (ball z₀ a₀) ∧ (∀ s ∈ Ω, MapsTo (χ s) Xt Xs) ∧
      (∀ s ∈ Ω, ∀ q ∈ Xt, f s (Z q) = ray s (χ s q) ∧
        ∀ t : ℂ, t ≠ 0 → i s (h1ChosenStraighteningAxisV1 q t) ∈ W) ∧
      AnalyticOnNhd ℂ old Ω ∧ AnalyticOnNhd ℂ m Ω ∧ (∀ s ∈ Ω, m s ≠ 0) ∧
      ∀ s ∈ Ω, e s ≠ 0 ∧ sky (s,q₀) ≠ 0 ∧ line (s,q₀) ≠ 0 ∧
        old s ≠ 0 ∧ m s = c s z₀ / old s ∧ m s * old s = c s z₀ ∧
        ∀ b : ℂ, b ≠ 0 →
          b⁻¹ * b = 1 ∧ (b⁻¹)^2 * b^2 = 1 ∧
          ∀ d : ℂ, (d = m s * b ↔ d * old s = c s z₀ * b) ∧
            (d = m s * b → d ≠ 0 ∧ b⁻¹ * d = m s ∧ (b⁻¹)^2 * d^2 = (m s)^2 ∧
            (b⁻¹ * d)^2 * (old s)^2 = (c s z₀)^2 ∧
            d⁻¹ * b = (m s)⁻¹ ∧ (d⁻¹)^2 * b^2 = ((m s)⁻¹)^2 ∧
            b * (b⁻¹ * d) = d ∧ (b⁻¹ * d) * (d⁻¹ * b) = 1)
end

-- Proof adapted from S_9_12_mixed_frame_height_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix

private lemma modelAnalytic (q : H3ModQ) :
    AnalyticAt ℂ (fun r : H3ModQ => (![0,0,r 0,0,r 1] : P9Pt)) q := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).analyticAt q

-- Use the old frame in the source and change the generated coordinates
-- in the target. The inverse acts in the opposite order.
private lemma frameChange (a m c : ℂ) (ha : a ≠ 0) (hm : m ≠ 0) (hmc : m * a = c)
    (b : ℂ) (hb : b ≠ 0) :
    b⁻¹ * b = 1 ∧ (b⁻¹)^2 * b^2 = 1 ∧
    ∀ d : ℂ, (d = m * b ↔ d * a = c * b) ∧
      (d = m * b → d ≠ 0 ∧ b⁻¹ * d = m ∧ (b⁻¹)^2 * d^2 = m^2 ∧
      (b⁻¹ * d)^2 * a^2 = c^2 ∧
      d⁻¹ * b = m⁻¹ ∧ (d⁻¹)^2 * b^2 = (m⁻¹)^2 ∧
      b * (b⁻¹ * d) = d ∧ (b⁻¹ * d) * (d⁻¹ * b) = 1) := by
  refine ⟨inv_mul_cancel₀ hb, by rw [← mul_pow, inv_mul_cancel₀ hb, one_pow], ?_⟩
  intro d
  have he : m * b * a = c * b := by rw [mul_right_comm, hmc]
  refine ⟨⟨fun hd => by rw [hd, he], fun hd => mul_right_cancel₀ ha (hd.trans he.symm)⟩, ?_⟩
  intro hd
  have h₁ : b⁻¹ * d = m := by rw [hd, mul_comm m b, inv_mul_cancel_left₀ hb]
  have h₂ : d⁻¹ * b = m⁻¹ := by rw [hd, mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  refine ⟨hd.symm ▸ mul_ne_zero hm hb, h₁, ?_, ?_, h₂, ?_, mul_inv_cancel_left₀ hb d, ?_⟩
  · rw [← mul_pow, h₁]
  · rw [← mul_pow, h₁, hmc]
  · rw [← mul_pow, h₂]
  · rw [h₁, h₂, mul_inv_cancel₀ hm]

-- Shrink only after fixing the angular root and both standard charts.
-- A lower bound for the cone vector is needed just at the retained
-- centre. Analyticity then keeps it nonzero throughout the product.
private theorem S_9_12_mixed_frame_height_v1_projective_v1_v1 : T_9_12_mixed_frame_height_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F s₀ z₀ a₁ r₀ B₀ U₀ I
    angle f g c B Q j₀ u Z q₀ ray χ η j h Φ lam e sky line old m
    Ωχ Yt Ys R Bj Bi Vi i ρ a₀ Δ W
    hz hr hχ₀ oχ hsχ ot hqt os hrs hχ hη hR hleft hsq heq hsky hline hframes
    oj hsj hh hj oi hsi ov hqv hi hρ hc hcne ha haρ oΔ hsΔ hΔ hΦ
  have hZu : Z q₀ = z₀ := by
    have h0 : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz.1
    funext l
    fin_cases l
    · exact h0.1.symm
    · exact h0.2.1.symm
    · rfl
    · exact h0.2.2.symm
    · rfl
  have hcore : (s₀,0) ∈ F.base.pointCore :=
    (F.base.labelledCore_actual _ _ (F.base.rootCore_actual a₁ hr).1).1
  have he (s : B) (hs : (s,0) ∈ F.base.pointParent) : AnalyticAt ℂ e s := by
    have hp : AnalyticAt ℂ (fun t : B => (t,(0 : MPt))) s :=
      analyticAt_id.prod analyticAt_const
    exact (F.base.coneVector_joint _ hs).comp_of_eq hp rfl
  obtain ⟨_,_,hlo,_,hb⟩ := F.base.coneVector_margins
  have he₀ : e s₀ ≠ 0 := norm_pos_iff.mp (hlo.trans_le (hb _ hcore).1)
  have heAn := he s₀ (F.base.pointCore_subset hcore)
  let Xs := Ys ∩ ball r₀ I.rV
  have oXs : IsOpen Xs := os.inter isOpen_ball
  have hrXs : χ s₀ q₀ ∈ Xs := ⟨hrs, by rw [hχ₀]; exact mem_ball_self I.pos_V⟩
  let x : B × H3ModQ := (s₀,q₀)
  have hsmall : ∀ᶠ p : B × H3ModQ in 𝓝 x,
      p ∈ Ωχ ×ˢ Yt ∧ p ∈ Bj ×ˢ Vi ∧ p.1 ∈ Bi ∧ p.1 ∈ Δ ∧
      AnalyticAt ℂ e p.1 ∧ e p.1 ≠ 0 ∧ Z p.2 ∈ ball z₀ a₀ ∧ χ p.1 p.2 ∈ Xs := by
    have h₁ : ∀ᶠ p : B × H3ModQ in 𝓝 x, p ∈ Ωχ ×ˢ Yt :=
      (oχ.prod ot).mem_nhds ⟨hsχ,hqt⟩
    have h₂ : ∀ᶠ p : B × H3ModQ in 𝓝 x, p ∈ Bj ×ˢ Vi :=
      (oj.prod ov).mem_nhds ⟨hsj,hqv⟩
    have h₃ : ∀ᶠ p : B × H3ModQ in 𝓝 x, p.1 ∈ Bi ∧ p.1 ∈ Δ ∧
        AnalyticAt ℂ e p.1 ∧ e p.1 ≠ 0 := by
      have hBi : ∀ᶠ s in 𝓝 s₀, s ∈ Bi := oi.mem_nhds hsi
      have hDel : ∀ᶠ s in 𝓝 s₀, s ∈ Δ := oΔ.mem_nhds hsΔ
      have hbase : ∀ᶠ s in 𝓝 s₀, s ∈ Bi ∧ s ∈ Δ ∧ AnalyticAt ℂ e s ∧ e s ≠ 0 :=
        hBi.and (hDel.and (heAn.eventually_analyticAt.and (heAn.continuousAt.eventually_ne he₀)))
      exact (continuousAt_fst : ContinuousAt Prod.fst x).preimage_mem_nhds hbase
    have h₄ : ∀ᶠ p : B × H3ModQ in 𝓝 x, Z p.2 ∈ ball z₀ a₀ := by
      have hZ : ContinuousAt (fun p : B × H3ModQ => Z p.2) x :=
        (modelAnalytic q₀).continuousAt.comp_of_eq
          (continuousAt_snd : ContinuousAt Prod.snd x) rfl
      exact hZ.preimage_mem_nhds (isOpen_ball.mem_nhds
        (show Z q₀ ∈ ball z₀ a₀ by rw [hZu]; exact mem_ball_self ha))
    have h₅ : ∀ᶠ p : B × H3ModQ in 𝓝 x, χ p.1 p.2 ∈ Xs :=
      (hχ x ⟨hsχ,hqt⟩).continuousAt.preimage_mem_nhds (oXs.mem_nhds hrXs)
    filter_upwards [h₁,h₂,h₃,h₄,h₅] with p hp hq hu hv hw
    exact ⟨hp,hq,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hv,hw⟩
  obtain ⟨Ω,Xt,oΩ,hsΩ,oXt,hqXt,hsub⟩ := mem_nhds_prod_iff'.mp hsmall
  have hΩ (s) (hs : s ∈ Ω) := hsub (mk_mem_prod hs hqXt)
  have hXt (q) (hq : q ∈ Xt) := hsub (mk_mem_prod hsΩ hq)
  have subχ : Ω ⊆ Ωχ := fun s hs => (hΩ s hs).1.1
  have subj : Ω ⊆ Bj := fun s hs => (hΩ s hs).2.1.1
  have subi : Ω ⊆ Bi := fun s hs => (hΩ s hs).2.2.1
  have subΔ : Ω ⊆ Δ := fun s hs => (hΩ s hs).2.2.2.1
  have subt : Xt ⊆ Yt := fun q hq => (hXt q hq).1.2
  have subv : Xt ⊆ Vi := fun q hq => (hXt q hq).2.1.2
  have hZ : MapsTo Z Xt (ball z₀ a₀) := fun q hq => (hXt q hq).2.2.2.2.2.2.1
  have hx (s) (hs : s ∈ Ω) : MapsTo (χ s) Xt Xs :=
    fun _ hq => (hsub (mk_mem_prod hs hq)).2.2.2.2.2.2.2
  have hcone (s) (hs : s ∈ Ω) : AnalyticAt ℂ e s ∧ e s ≠ 0 :=
    ⟨(hΩ s hs).2.2.2.2.1,(hΩ s hs).2.2.2.2.2.1⟩
  have hmul (s) (hs : s ∈ Ω) (q) (hq : q ∈ Xt) :
      c s (Z q) ≠ 0 ∧ h s (χ s q) ≠ 0 :=
    ⟨hcne s (hΔ (subΔ hs)) _ (ball_subset_ball haρ (hZ hq)),
      (hj s (subj hs) _ (hx s hs hq).2).1⟩
  have hlam : AnalyticOnNhd ℂ (fun p : B × H3ModQ => lam p.1 p.2) (Ω ×ˢ Xt) := by
    intro p hp
    have hZp : AnalyticAt ℂ (fun t : B × H3ModQ => (t.1,Z t.2)) p :=
      analyticAt_fst.prod ((modelAnalytic p.2).comp_of_eq
        (analyticAt_snd : AnalyticAt ℂ Prod.snd p) rfl)
    have hχp : AnalyticAt ℂ (fun t : B × H3ModQ => (t.1,χ t.1 t.2)) p :=
      analyticAt_fst.prod (hχ p (hsub hp).1)
    have hcp : AnalyticAt ℂ (fun t : B × H3ModQ => c t.1 (Z t.2)) p :=
      (hc (p.1,Z p.2) ⟨hΔ (subΔ hp.1),ball_subset_ball haρ (hZ hp.2)⟩).comp_of_eq hZp rfl
    have hhp : AnalyticAt ℂ (fun t : B × H3ModQ => h t.1 (χ t.1 t.2)) p :=
      (hh (p.1,χ p.1 p.2) ⟨subj hp.1,(hx p.1 hp.1 hp.2).2⟩).comp_of_eq hχp rfl
    have hn := hmul p.1 hp.1 p.2 hp.2
    exact (hcp.mul hhp).inv (mul_ne_zero hn.1 hn.2)
  have hW (s) (hs : s ∈ Ω) (q) (hq : q ∈ Xt) (t : ℂ) (ht : t ≠ 0) :
      i s (h1ChosenStraighteningAxisV1 q t) ∈ W := by
    rw [hi q (subv hq) t ht s (subi hs)]
    exact (hΦ s (subΔ hs) _ (hZ hq) t ht).1
  have harm (s) (hs : s ∈ Ω) :
      AnalyticAt ℂ old s ∧ AnalyticAt ℂ m s ∧ m s ≠ 0 ∧ old s ≠ 0 := by
    have hu : AnalyticAt ℂ (fun t : B => (t,q₀)) s := analyticAt_id.prod analyticAt_const
    have hv : AnalyticAt ℂ (fun t : B => (t,z₀)) s := analyticAt_id.prod analyticAt_const
    have hs' : (s,q₀) ∈ Ωχ ×ˢ Yt := ⟨subχ hs,hqt⟩
    have ha₁ : AnalyticAt ℂ (fun t => sky (t,q₀)) s := (hsky _ hs').comp_of_eq hu rfl
    have ha₂ : AnalyticAt ℂ (fun t => line (t,q₀)) s := (hline _ hs').comp_of_eq hu rfl
    have ha₃ : AnalyticAt ℂ (fun t => c t z₀) s :=
      (hc (s,z₀) ⟨hΔ (subΔ hs),mem_ball_self hρ⟩).comp_of_eq hv rfl
    have hn := hframes _ hs'
    have hden := mul_ne_zero (hcone s hs).2 hn.1
    have hnum := mul_ne_zero (hcne s (hΔ (subΔ hs)) z₀ (mem_ball_self hρ)) hn.2
    have hd := (hcone s hs).1.mul ha₁
    exact ⟨hd.div ha₂ hn.2, (ha₃.mul ha₂).div hd hden, div_ne_zero hnum hden,
      div_ne_zero hden hn.2⟩
  refine ⟨Ω,Xt,Xs,oΩ,hsΩ,oXt,hqXt,oXs,hrXs,
    fun p hp => hχ p (hsub hp).1,
    fun p hp => hη p ⟨subχ hp.1,hp.2.1⟩,
    fun p hp => hR p (hsub hp).1,hlam,?_,
    fun s hs q hq => hsq s (subχ hs) q (subt hq),
    hW s₀ hsΩ q₀ hqXt 1 one_ne_zero,?_,subχ,subj,subi,subΔ,subt,subv,
    inter_subset_left,inter_subset_right,hZ,hx,?_,
    fun s hs => (harm s hs).1,fun s hs => (harm s hs).2.1,
    fun s hs => (harm s hs).2.2.1,?_⟩
  · intro s hs q hq
    exact hleft s (subχ hs) (subt hq)
  · intro q hq s hs
    have hn := hmul s hs q hq
    have hl : lam s q ≠ 0 := inv_ne_zero (mul_ne_zero hn.1 hn.2)
    refine ⟨hl, ?_⟩
    intro t ht
    have hscale : h s (χ s q) * (lam s q * t) = (c s (Z q))⁻¹ * t := by
      change h s (χ s q) * ((c s (Z q) * h s (χ s q))⁻¹ * t) = _
      rw [mul_inv_rev, mul_assoc _ _ t, mul_inv_cancel_left₀ hn.2]
    rw [hi q (subv hq) t ht s (subi hs), (hΦ s (subΔ hs) _ (hZ hq) t ht).2,
      (hj s (subj hs) _ (hx s hs hq).2).2 _ (mul_ne_zero hl ht),
      heq s (subχ hs) q (subt hq), hscale]
  · intro s hs q hq
    exact ⟨heq s (subχ hs) q (subt hq), hW s hs q hq⟩
  · intro s hs
    have hn := hframes (s,q₀) ⟨subχ hs,hqt⟩
    have ho := (harm s hs).2.2.2
    have hm : m s = c s z₀ / old s := (div_div_eq_mul_div _ _ _).symm
    have hmc : m s * old s = c s z₀ := by rw [hm, div_mul_cancel₀ _ ho]
    exact ⟨(hcone s hs).2,hn.1,hn.2,ho,hm,hmc,
      frameChange (old s) (m s) (c s z₀) ho (harm s hs).2.2.1 hmc⟩


end ProjectiveStep1
end

-- Local proposition from T_9_12_mixed_chart_pull_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix

/-- H.1 and H.4. Restrict the given moving chart to the marked section.
Its two operators still act on arbitrary analytic symbol families on
smaller open products. The forward map is defined on the original tube,
and its right inverse law holds throughout the original reverse domain.
The smaller cones retain the marked axis and all its nonzero scales.
The multiplier on each ray is read from the given phase map. -/
private def T_9_12_mixed_chart_pull_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D Λ O sites)
    (c : α) (s₀ : H1PassiveParameterV1 k) (q₀ : H3ModQ)
    (Bi : Set (H1PassivePointV1 k)) (Ui : Set F1PhasePt)
    (I : Thm912MovingModuleChartV1Projective F c (s₀,0) q₀ Bi Ui),
    let p := fun s : H1PassiveParameterV1 k => (s,(0 : MPt))
    let V₀ := ball q₀ I.rV
    let T₀ := h3Tube V₀ I.rZ I.rTh
    let N := I.U_rev
    let j := fun s => I.phi (p s)
    let jInv := fun s => I.phiInv (p s)
    let kj := fun s => I.straight (p s)
    let kjInv := fun s => I.straightInv (p s)
    let ray := fun (s : H1PassiveParameterV1 k) (q : H3ModQ) =>
      h912LegCoordV1 (O s.1 s.2) (F.base.rootAtlas.index c) (q 0,q 1)
    let h := fun s q => (j s (h1ChosenStraighteningAxisV1 q 1)).2 0
    ∃ (B : Set (H1PassiveParameterV1 k)) (L W : Set F1PhasePt),
      IsOpen B ∧ s₀ ∈ B ∧ MapsTo p B I.Ω ∧
      h912InverseEdgeV1 B N T₀ L W j jInv kj kjInv ∧
      AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => j u.1 u.2) (B ×ˢ T₀) ∧
      AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => jInv u.1 u.2) (B ×ˢ N) ∧
      (∀ s ∈ B, ∀ x ∈ N, j s (jInv s x) = x) ∧
      h1ChosenStraighteningAxisV1 q₀ 1 ∈ W ∧
      j s₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ L ∧
      (∃ (Δ : Set (H1PassiveParameterV1 k)) (ρ : ℝ), IsOpen Δ ∧ s₀ ∈ Δ ∧ 0 < ρ ∧
        ∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (j s)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q₀ 0,0,0,q₀ 1] : P9Pt) ρ}) ∧
      AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × H3ModQ => h u.1 u.2) (B ×ˢ V₀) ∧
      (∀ s ∈ B, ∀ q ∈ V₀, h s q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        j s (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (ray s q) (h s q * t)) ∧
      (∀ s ∈ B, ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (ray s q₀) t ∈ L)
end

-- Proof adapted from S_9_12_mixed_chart_pull_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveStep2

open FixedTangent PlaneWaves CoordinateFields Set Metric
open scoped Topology Matrix BigOperators

-- A mapping condition on the marked section need not hold on a thickening
-- of the whole target cone. Around each marked pair take a smaller conic
-- rectangle, extend the input by projection, then pull the output back.
-- Gluing preserves the estimates on all compact products.
private theorem markedEdge
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (glue : T_h_4c2d_joint_family_local_product_gluing_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set (E × MPt)} {S T : Set F1PhasePt}
    {f : E × MPt → F1PhasePt → F1PhasePt} {A : E × MPt → F1ZSym → F1ZSym}
    (H : h912ForwardEdgeV1 Ω S T f A) :
    let e := fun s : E => (s,(0 : MPt))
    h912ForwardEdgeV1 (e ⁻¹' Ω) S T (fun s => f (e s)) (fun s => A (e s)) := by
  intro e
  have ce : Continuous e := continuous_id.prodMk continuous_const
  refine ⟨H.paramOpen.preimage ce,H.srcOpen,H.srcConic,H.tgtOpen,H.tgtConic,?_,
    fun _ hs => H.homog _ hs,fun _ hs => H.maps _ hs,fun _ hs => H.sheaf _ hs,?_⟩
  · exact H.cont.comp (f := fun x : E × F1PhasePt => (e x.1,x.2))
      ((ce.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hx => ⟨hx.1,hx.2⟩)
  intro Δ X Y hΔ dΩ oX cX sX oY cY sY map m P hP
  refine glue m Δ Y (fun s => A (e s) (P s)) hΔ oY cY ?_
  intro s hs q hq
  let R : Set (E × MPt) := Ω ∩ Prod.fst ⁻¹' Δ
  have oR : IsOpen R := H.paramOpen.inter (hΔ.preimage continuous_fst)
  obtain ⟨D,W,oD,heD,dR,oW,cW,hqW,wY,toX⟩ :=
    rect R Y X f oR oY cY oX cX (H.cont.mono (prod_mono inter_subset_left sY))
      (fun p hp z hz => H.homog p hp.1 z (sY hz)) (e s) ⟨dΩ hs,hs⟩ q hq (map s hs hq)
  have pin := pull.1 Prod.fst D Δ X m P oD (fun _ _ => analyticAt_fst)
    (fun _ hp => (dR hp).2) hP
  have out := H.transport D X W oD (dR.trans inter_subset_left) oX cX sX oW cW
    (wY.trans sY) toX m (fun p => P p.1) pin
  refine ⟨e ⁻¹' D,W,heD,hqW,fun _ hp => (dR hp).2,wY,?_⟩
  exact pull.1 e (e ⁻¹' D) D W m (fun p => A p (P p.1)) (oD.preimage ce)
    (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ hp => hp) out

private theorem markedAnalytic
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set (E × MPt)} {T : Set F1PhasePt}
    {f : E × MPt → F1PhasePt → F1PhasePt}
    (ha : AnalyticOnNhd ℂ (fun u : (E × MPt) × F1PhasePt => f u.1 u.2) (Ω ×ˢ T))
    {B : Set E} (hb : ∀ s ∈ B, (s,(0 : MPt)) ∈ Ω) :
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => f (u.1,0) u.2) (B ×ˢ T) := by
  intro u hu
  exact (ha ((u.1,0),u.2) ⟨hb u.1 hu.1,hu.2⟩).comp
    (f := fun v : E × F1PhasePt => ((v.1,(0 : MPt)),v.2))
    ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)

-- Restricting a symbol to the smaller cancellation cone does not change it.
private theorem qw912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

-- Fibrewise facts from the physical-arrow tube construction, now used
-- before any change of angular coordinates.
private lemma ot912_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOz : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    (isOpen_Iio (a := rZ)).preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hOv : IsOpen {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V} :=
    hVo.preimage (continuous_pi fun l => by
      fin_cases l
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have hC1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hC2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hO1 := hC1.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  have hO2 := hC2.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  convert (((hO0.inter hOv).inter hOz).inter hO1).inter hO2 using 1
  ext q; simp only [h3Tube, h3BaseQ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
  tauto

private lemma ot912_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}

-- Take the actual inverse from the full tube. Its moving image domain
-- is exactly the part of the given reverse domain over the full tube.
private lemma ot912_inverse (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) :
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let D' := I.U_rev ∩ I.phiInv p ⁻¹' T₀
    (∀ z ∈ T₀, I.phiInv p (I.phi p z) = z) ∧
    f1IsSheafLocalOpMap T₀ D' (I.straightInv p) (I.phiInv p) ∧
    (∀ U, IsOpen U → f1IsConic U → U ⊆ D' →
      ∀ m a, f1ZIsAnalytic m U a → f1ZEqOn U (I.straightInv p (I.straight p a)) a) ∧
    (∀ V, IsOpen V → f1IsConic V → V ⊆ T₀ →
      ∀ m a, f1ZIsAnalytic m V a → f1ZEqOn V (I.straight p (I.straightInv p a)) a) := by
  obtain ⟨P,hU,hi,A,ha⟩ := I.inverse p hp _ _ _ Metric.isOpen_ball Subset.rfl
    I.pos_Z le_rfl I.pos_Th le_rfl
  intro T₀ D'
  have h : P.U = D' := hU
  rw [← h, ← hi, ← ha]
  exact ⟨P.left_inv,A.backward,A.left_inv,A.right_inv⟩

private lemma ot912_out (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {Ω : Set (H1PassivePointV1 k)} {M T : Set F1PhasePt}
    (ho : IsOpen Ω) (hb : Ω ⊆ I.Ω) (hm : IsOpen M) (hmc : f1IsConic M) (hu : M ⊆ I.U_rev)
    (ht : IsOpen T) (htc : f1IsConic T) (hsub : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (hmap : ∀ p ∈ Ω, MapsTo (I.phi p) T M) :
    h912ForwardEdgeV1 Ω M T I.phi I.straight := by
  refine ⟨ho,hm,hmc,ht,htc,I.phase_an.continuousOn.mono (prod_mono hb hsub),?_,hmap,?_,?_⟩
  · intro p hp z hz
    obtain ⟨_,_,_,_,_,_,_,_,hom,_⟩ := I.chosen p (hb hp)
    exact hom z (hsub hz)
  · intro p hp S U hS hSc hSm hU hUc hUt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sh,_⟩ := I.chosen p (hb hp)
    exact sh S U hS hSc (hSm.trans (hu.trans (I.rev_op p (hb hp)))) hU hUc (hUt.trans hsub)
  · intro Δ S U hd hdΩ hs hsc hsm hU hUc hut h m P
    exact I.forward Δ S U m P hd (hdΩ.trans hb) hs hsc (hsm.trans hu)
      hU hUc (hut.trans hsub) h

private lemma ot912_back (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {Ω : Set (H1PassivePointV1 k)} {M T : Set F1PhasePt}
    (ho : IsOpen Ω) (hb : Ω ⊆ I.Ω) (hm : IsOpen M) (hmc : f1IsConic M) (hu : M ⊆ I.U_rev)
    (ht : IsOpen T) (htc : f1IsConic T) (hsub : T ⊆ h3Tube (Metric.ball q I.rV) I.rZ I.rTh)
    (hmap : ∀ p ∈ Ω, MapsTo (I.phiInv p) M T) :
    h912ForwardEdgeV1 Ω T M I.phiInv I.straightInv := by
  refine ⟨ho,ht,htc,hm,hmc,I.inverse_an.continuousOn.mono (prod_mono hb hu),
    fun p hp z hz => I.hom_inv p (hb hp) z (hu hz),hmap,?_,?_⟩
  · intro p hp S U hS hSc hSt hU hUc hUm
    exact (ot912_inverse I (hb hp)).2.1 S U hS hSc (hSt.trans hsub) hU hUc
      (fun _ hz => ⟨hu (hUm hz),hsub (hmap p hp (hUm hz))⟩)
  · intro Δ S U hd hdΩ hs hsc hst hU hUc hum h m P
    exact I.backward Δ S U m P hd (hdΩ.trans hb) hs hsc (hst.trans hsub)
      hU hUc (hum.trans hu) h

private theorem ost_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma ost_axis {q : H3ModQ} {W : Set H3ModQ} {z h : ℝ} {t : ℂ}
    (hq : q ∈ W) (hz : 0 < z) (hh : 0 < h) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube W z h := by
  refine ⟨ht, ?_, by simpa [h1ChosenStraighteningAxisV1] using hz,
    by simpa [h1ChosenStraighteningAxisV1] using hh, by simpa [h1ChosenStraighteningAxisV1] using hh⟩
  have he : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q :=
    funext fun i => by fin_cases i <;> rfl
  rwa [he]

private lemma ost_ax_scale (q : H3ModQ) (a t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q t).1, a • (h1ChosenStraighteningAxisV1 q t).2) =
      h1ChosenStraighteningAxisV1 q (a * t) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [h1ChosenStraighteningAxisV1]

private lemma ost_lam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {z h : ℝ} {G : E → F1PhasePt → F1PhasePt}
    (hz : 0 < z) (hh : 0 < h)
    (ha : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => G x.1 x.2) (Ω ×ˢ h3Tube V z h)) :
    AnalyticOnNhd ℂ (fun x : E × H3ModQ => (G x.1 (h1ChosenStraighteningAxisV1 x.2 1)).2 0)
      (Ω ×ˢ V) := by
  intro x hx
  have he : AnalyticAt ℂ (fun u : E × H3ModQ => h1ChosenStraighteningAxisV1 u.2 1) x := by
    refine (AnalyticAt.pi fun i => ?_).prod analyticAt_const
    fin_cases i
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (0 : Fin 2) : H3ModQ →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ E H3ModQ)).analyticAt x
    · exact ((ContinuousLinearMap.proj (1 : Fin 2) : H3ModQ →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ E H3ModQ)).analyticAt x
  have hg : AnalyticAt ℂ (fun u : E × H3ModQ => G u.1 (h1ChosenStraighteningAxisV1 u.2 1)) x :=
    (ha (x.1,_) ⟨hx.1,ost_axis hx.2 hz hh one_ne_zero⟩).comp
      (f := fun u : E × H3ModQ => (u.1,h1ChosenStraighteningAxisV1 u.2 1))
      (analyticAt_fst.prod he)
  exact (((ContinuousLinearMap.proj (0 : Fin 3) : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hg
private lemma ost_hom (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) :
    ∀ u ∈ h3Tube (Metric.ball q I.rV) I.rZ I.rTh, ∀ t : ℂ, t ≠ 0 →
      I.phi p (u.1,t • u.2) = ((I.phi p u).1,t • (I.phi p u).2) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := I.chosen p hp
  exact h

private lemma ost_chart_axis (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {p : H1PassivePointV1 k} (hp : p ∈ I.Ω) {z : H3ModQ} (hz : z ∈ Metric.ball q I.rV)
    {σ : P1P1Chart} (hσ : (O p.1.1 p.1.2).modPatch (F.base.rootAtlas.index c) = σ) :
    let Q := O p.1.1 p.1.2
    let y := atlasCoord Q.phiY (Q.Q p.2 σ.1 σ.2 (z 0,z 1)) (F.base.rootAtlas.index c)
    ∃ t, t ≠ 0 ∧ I.phi p (h1ChosenStraighteningAxisV1 z 1) = f1ContactToPhase y t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := I.chosen p hp
  have ht := h (h1ChosenStraighteningAxisV1 z 1)
    ⟨ost_axis hz I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  rw [hσ] at ht
  exact ht

-- On an open tube, test the contact coordinates at height one. The
-- normalized momenta and hence tube membership do not depend on height.
private theorem contactBall {q₀ : H3ModQ} {r z b : ℝ}
    (ho : IsOpen (h3Tube (ball q₀ r) z b))
    (ha : h1ChosenStraighteningAxisV1 q₀ 1 ∈ h3Tube (ball q₀ r) z b) :
    ∃ ρ : ℝ, 0 < ρ ∧
    {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q₀ 0,0,0,q₀ 1] : P9Pt) ρ} ⊆
      h3Tube (ball q₀ r) z b := by
  have hc : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 4
    · fin_cases i
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply 2)
      · exact continuous_const.mul (continuous_apply 3)
  have hin : f1ContactToPhase ![0,q₀ 0,0,0,q₀ 1] 1 ∈ h3Tube (ball q₀ r) z b := by
    simpa [f1ContactToPhase,h1ChosenStraighteningAxisV1] using ha
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (ho.mem_nhds hin))
  refine ⟨ρ,hρ,?_⟩
  intro x hx
  have h' : f1ContactToPhase (f1PhaseToContact x) 1 ∈ h3Tube (ball q₀ r) z b := hsub hx.2
  refine ⟨hx.1,h'.2.1,h'.2.2.1,?_,?_⟩
  · simpa [f1ContactToPhase,f1PhaseToContact] using h'.2.2.2.1
  · simpa [f1ContactToPhase,f1PhaseToContact] using h'.2.2.2.2

-- The normalization belongs to the actual chosen phase. Its value at
-- height one recovers the same ray on every nonzero scale.
private theorem chartRay (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    {u : H1PassiveParameterV1 k} (hu : (u,0) ∈ I.Ω) {v : H3ModQ} (hv : v ∈ ball q I.rV) :
    let j := I.phi (u,0)
    let h := (j (h1ChosenStraighteningAxisV1 v 1)).2 0
    let y := h912LegCoordV1 (O u.1 u.2) (F.base.rootAtlas.index c) (v 0,v 1)
    h ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → j (h1ChosenStraighteningAxisV1 v t) = f1ContactToPhase y (h * t) := by
  intro j h y
  obtain ⟨a,ha,ea⟩ := ost_chart_axis I hu hv rfl
  have eh : h = a := congrArg (fun z : F1PhasePt => z.2 0) ea
  rw [eh]
  refine ⟨ha,?_⟩
  intro t ht
  have e := ost_hom I hu _ (ost_axis hv I.pos_Z I.pos_Th one_ne_zero) t ht
  rw [ost_ax_scale,mul_one,ea,ost_lift_scale,mul_comm t a] at e
  exact e

/-- Take the reverse rectangle through the chosen image first, then the
forward rectangle through the axis. Restrict the two transports to the
marked section separately, using exactly these cones for cancellation. -/
private theorem S_9_12_mixed_chart_pull_v1_projective_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (glue : T_h_4c2d_joint_family_local_product_gluing_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1) :
    T_9_12_mixed_chart_pull_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D Λ O sites F c s₀ q₀ Bi Ui I
    p V₀ T₀ N j jInv kj kjInv ray h
  let a₀ := h1ChosenStraighteningAxisV1 q₀ 1
  have hq : q₀ ∈ V₀ := mem_ball_self I.pos_V
  have ha : a₀ ∈ T₀ := ost_axis hq I.pos_Z I.pos_Th one_ne_zero
  have h₀ : p s₀ ∈ I.Ω := I.mem_base
  have hx : I.phi (p s₀) a₀ ∈ N := I.maps _ h₀ ha
  have hinv : I.phiInv (p s₀) (I.phi (p s₀) a₀) ∈ T₀ := by
    rw [(ot912_inverse I h₀).1 a₀ ha]
    exact ha
  have oT : IsOpen T₀ := ot912_h3Tube_open isOpen_ball _ _
  have cT : f1IsConic T₀ := ot912_h3Tube_conic _ _ _
  obtain ⟨Ω₁,L,o₁,h₁,d₁,oL,cL,xL,lN,back⟩ :=
    rect I.Ω N T₀ I.phiInv I.open_base I.open_rev I.conic_rev oT cT
      I.inverse_an.continuousOn I.hom_inv _ h₀ _ hx hinv
  obtain ⟨Ω₂,W,o₂,h₂,d₂,oW,cW,aW,wT,fwd⟩ :=
    rect Ω₁ T₀ L I.phi o₁ oT cT oL cL
      (I.phase_an.continuousOn.mono (prod_mono d₁ Subset.rfl))
      (fun u hu => ost_hom I (d₁ hu)) _ h₁ _ ha xL
  have d := d₂.trans d₁
  let B := p ⁻¹' Ω₂
  have mem : s₀ ∈ B := h₂
  have mB : MapsTo p B I.Ω := fun _ hu => d hu
  have rev : ∀ u ∈ Ω₂, MapsTo (I.phiInv u) L T₀ := fun u hu => back u (d₂ hu)
  have jf : h912ForwardEdgeV1 B N T₀ j kj :=
    markedEdge rect glue pull (ot912_out I o₂ d I.open_rev I.conic_rev Subset.rfl oT cT
      Subset.rfl (fun u hu => I.maps u (d hu)))
  have jr : h912ForwardEdgeV1 B T₀ L jInv kjInv :=
    markedEdge rect glue pull (ot912_back I o₂ d oL cL lN oT cT Subset.rfl rev)
  have edge : h912InverseEdgeV1 B N T₀ L W j jInv kj kjInv := by
    refine ⟨jf,jr,lN,oW,cW,wT,fun u hu => fwd (p u) hu,
      fun u hu => (ot912_inverse I (mB hu)).1,?_,?_⟩
    · intro u hu X Y Z _ _ _ _ _ _ oZ cZ zL zX _ _ m P hP
      exact (ot912_inverse I (mB hu)).2.2.1 Z oZ cZ
        (fun _ hz => ⟨lN (zL hz),jr.maps u hu (zL hz)⟩)
        m P (qw912_analytic_mono oZ cZ zX hP)
    · intro u hu Y Z H _ _ _ _ _ _ oH cH hW hY _ _ m P hP
      exact (ot912_inverse I (mB hu)).2.2.2 H oH cH (hW.trans wT)
        m P (qw912_analytic_mono oH cH hY hP)
  have aj : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => j x.1 x.2)
      (B ×ˢ T₀) := markedAnalytic (f := I.phi) I.phase_an (fun _ hu => mB hu)
  have ar : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => jInv x.1 x.2)
      (B ×ˢ N) := markedAnalytic (f := I.phiInv) I.inverse_an (fun _ hu => mB hu)
  obtain ⟨ρ,hρ,hsub⟩ := contactBall oT ha
  refine ⟨B,L,W,jf.paramOpen,mem,mB,edge,aj,ar,fun u hu => I.right (p u) (mB hu),
    aW,xL,⟨B,ρ,jf.paramOpen,mem,hρ,?_⟩,ost_lam (G := j) I.pos_Z I.pos_Th aj,
    fun u hu _ hv => chartRay I (u := u) (mB hu) hv,?_⟩
  · intro u hu x hx
    obtain ⟨_,_,_,_,_,_,_,_,_,symp,_⟩ := I.chosen (p u) (mB hu)
    exact symp x (hsub hx)
  · intro u hu t ht
    have x := edge.innerMaps u hu aW
    obtain ⟨hn,he⟩ := chartRay I (u := u) (mB hu) hq
    change j u (h1ChosenStraighteningAxisV1 q₀ 1) ∈ L at x
    have e : j u (h1ChosenStraighteningAxisV1 q₀ 1) =
        f1ContactToPhase (ray u q₀) (h u q₀ * 1) := he 1 one_ne_zero
    rw [e,mul_one] at x
    have hh : h u q₀ ≠ 0 := hn
    have y := cL _ x (t / h u q₀) (div_ne_zero ht hh)
    rw [ost_lift_scale,div_mul_cancel₀ _ hh] at y
    exact y


end ProjectiveStep2
end

-- Proof adapted from S_9_12_mixed_join_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5500
namespace ProjectiveStep3

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Matrix Topology

-- A single radius in the model and parameter variables keeps both
-- module readings, even when the retained direction is on the boundary.
private lemma mixedJoinWidth {A : Type} [MetricSpace A] {s₀ : A} {z₀ : P9Pt}
    {width : ℝ} {Ω : Set A} {St Ss : Set H3ModQ} {angle : A × H3ModQ → H3ModQ}
    (u : P9Pt → H3ModQ) (hw : 0 < width) (hΩ : Ω ∈ 𝓝 s₀)
    (ht : St ∈ 𝓝 (u z₀)) (hs : Ss ∈ 𝓝 (angle (s₀,u z₀)))
    (cu : Continuous u) (ca : ContinuousAt angle (s₀,u z₀)) :
    ∃ w > 0, w ≤ width ∧ ball s₀ w ⊆ Ω ∧ MapsTo u (ball z₀ w) St ∧
      ∀ s ∈ ball s₀ w, ∀ z ∈ ball z₀ w, angle (s,u z) ∈ Ss := by
  let P := fun x : A × P9Pt => (x.1,u x.2)
  have cp : Continuous P := continuous_fst.prodMk (cu.comp continuous_snd)
  have box : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀),
      x.1 ∈ Ω ∧ u x.2 ∈ St ∧ angle (P x) ∈ Ss := by
    have hx : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), x.1 ∈ Ω :=
      continuousAt_fst.preimage_mem_nhds hΩ
    have hy : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), u x.2 ∈ St :=
      (cu.comp continuous_snd).continuousAt.preimage_mem_nhds ht
    have hb : angle ⁻¹' Ss ∈ 𝓝 (P (s₀,z₀)) := ca.preimage_mem_nhds hs
    have ha : P ⁻¹' (angle ⁻¹' Ss) ∈ 𝓝 (s₀,z₀) :=
      (show ContinuousAt P (s₀,z₀) from cp.continuousAt).preimage_mem_nhds hb
    filter_upwards [hx,hy,ha] with x a b c
    exact ⟨a,b,c⟩
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff.mp box
  let w := min width r
  have pw : 0 < w := lt_min hw hr
  have good (s) (hs : s ∈ ball s₀ w) (z) (hz : z ∈ ball z₀ w) :=
    hbox (y := (s,z)) (by
      rw [Prod.dist_eq]
      exact (max_lt (mem_ball.mp hs) (mem_ball.mp hz)).trans_le (min_le_right _ _))
  exact ⟨w,pw,min_le_left _ _,fun s hs => (good s hs _ (mem_ball_self pw)).1,
    fun z hz => (good _ (mem_ball_self pw) z hz).2.1,fun s hs z hz => (good s hs z hz).2.2⟩

/-- The angular graph determines the inverse reading. Quantize the
exchange inside the given mixed cone, and restrict the given original
chart to the marked section. Their ray laws determine the height.
Use the same mark and square root on the three-edge word, then take
a common positive width inside its two module domains. -/
private theorem S_9_12_mixed_join_v1_projective_v1_v1
    (angles : T_9_12_mixed_angles_v1_projective_v1)
    (pull : T_9_12_mixed_chart_pull_v1_projective_v1)
    (flat : T_9_12_mixed_flat_v1)
    (height : T_9_12_mixed_frame_height_v1_projective_v1)
    (triple : T_9_12_mixed_triple_v1) :
    T_9_12_mixed_join_v1_projective_v1 := by
  intro k ι V₁ E U C α β _ _ _ _ _ _ _ a Tin Rrad D Λ O sites F s₀ z₀ a₁ r₀ B₀ U₀ I
    Δ₀ V₀ angle f g c ρ width Δ a₀ L Tgt V W' kQ kInv
    B Q j₀ u Z q₀ ray χ η j h Φ lam e sky line old m Ψ site jInv kj kjInv Vj S₀
    exchange undo i iInv
    hz hr oΔ₀ hs₀ oV₀ hq₀ hχ₀ hχ hsky hline hframes hρ hf hg hc hcontact
    oΔ hsΔ hΔ ha haρ edge hΦ hΨ hphase hlift hw hagree
  obtain ⟨Ωχ,Yt,Ys,R,hA⟩ := angles F s₀ z₀ a₁ r₀ Δ₀ V₀ angle f g ρ width
    hz hr oΔ₀ hs₀ oV₀ hq₀ hχ₀ hχ hρ hf hg (fun s hs z hz' => (hcontact s hs z hz').1)
    hw hagree
  obtain ⟨Bj,Lj,Wj,hJ⟩ := pull F a₁ s₀ r₀ B₀ U₀ I
  have hZu : Z q₀ = z₀ := by
    have h0 : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz.1
    funext l
    fin_cases l
    · exact h0.1.symm
    · exact h0.2.1.symm
    · rfl
    · exact h0.2.2.symm
    · rfl
  have hx : f1ContactToPhase (Z q₀) 1 ∈ W' := by
    rw [hZu]
    exact (hlift s₀ hsΔ z₀ (mem_ball_self ha) 1 one_ne_zero).1
  obtain ⟨Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,hI⟩ :=
    flat.1 s₀ q₀ hz.2.1 hz.2.2 W' edge.innerOpen edge.innerConic hx
  have liou : ∀ s ∈ Δ, h1ChosenStraighteningLiouvilleV1 (Φ s) Tgt :=
    fun s hs => flat.2 (ball s₀ ρ) (ball z₀ ρ) Tgt f c hf hc
      (fun t ht z hz' => (hcontact t ht z hz').2) hphase s (hΔ hs)
  let Vi := ball q₀ ρi
  -- Project once, retaining the full conclusions for later restrictions.
  have ang := hA
  obtain ⟨oχ,sχ,ot,qt,os,rs,aχ,aη,aR,left,sq,subχ,_,_,subt,_,_,_,agree,_⟩ := ang
  have sub := prod_mono subχ subt
  have gen := hI
  obtain ⟨oi,si,_,ovi,_,qi,pai,pbi,_,ei,ia,ib,ri,wi,li,_,_,_,axes⟩ := gen
  have orig := hJ
  obtain ⟨oj,sj,_,ej,ja,jb,rj,wj,_,lj,ah,hj,_⟩ := orig
  obtain ⟨Ω₀,Xt,Xs,hH⟩ := height F s₀ z₀ a₁ r₀ I angle f g c Ωχ Yt Ys R Bj Bi Vi i ρ a₀ Δ W'
    hz hr hχ₀ oχ sχ ot qt os rs aχ aη aR left sq agree
    (hsky.mono sub) (hline.mono sub) (fun p hp => hframes p (sub hp))
    oj sj ah hj oi si ovi qi
    (fun q hq t ht s hs => ((axes q hq t ht).2.2 s hs).1)
    hρ hc (fun s hs z hz' => (hcontact s hs z hz').2.1) ha haρ oΔ hsΔ hΔ hlift
  refine ⟨Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,Bj,Lj,Wj,Ωχ,Yt,Ys,R,Ω₀,Xt,Xs,liou,hI,hJ,hA,hH,?_⟩
  obtain ⟨o₀,s₀',oXt,qXt,oXs,rXs,χa,ηa,Ra,la,inv,det,xw,hit,rest⟩ := hH
  have frames := rest.2.2.2.2.2.2.2.2.2.2.2
  have memj : χ s₀ q₀ ∈ Vj := by rw [hχ₀]; exact mem_ball_self I.pos_V
  -- Use the old centre equality only in the two pointed tests.
  obtain ⟨Ω,ρt,ρs,zt,ht,zs,hs,X,Y,M,N,hT,Ω',St,Rs,Ss,z,t,Bmod,Cmod,hM⟩ :=
    triple s₀ q₀ χ η R lam Ω₀ Xt Xs Vi Vj ai bi I.rZ I.rTh m
      o₀ s₀' oXt qXt oXs rXs χa ηa Ra la inv det
      ovi qi pai pbi si ei ia ib ri wi li
      isOpen_ball memj I.pos_Z I.pos_Th sj ej ja jb rj
      (by rw [hχ₀]; exact wj) (by rw [hχ₀]; exact lj)
      hsΔ edge hΦ hΨ liou xw hit frames.2.1 frames.2.2.1
  refine ⟨Ω,ρt,ρs,zt,ht,zs,hs,X,Y,M,N,hT,Ω',St,Rs,Ss,z,t,Bmod,Cmod,?_,hM⟩
  have cu : Continuous u := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_apply 2
    · exact continuous_apply 4
  obtain ⟨oΩ',sΩ',_,oSt,_,qSt,_,_,_,_,oSs,rSs,_⟩ := hM.1
  exact mixedJoinWidth (angle := angle) (z₀ := z₀) u hw (oΩ'.mem_nhds sΩ')
    (oSt.mem_nhds qSt) (oSs.mem_nhds rSs) cu (hχ _ ⟨hs₀,hq₀⟩).continuousAt


end ProjectiveStep3
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_mixed_join_v1_projective_v1_v1
    (arg0 : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (arg1 : T_h_4c2d_joint_conic_rectangle_v1)
    (arg2 : T_h_4c2d_joint_family_local_product_gluing_v1)
    (arg3 : T_9_12_coordinate_to_family_transport_v1)
    (arg4 : T_9_12_mixed_flat_v1)
    (arg5 : T_9_12_mixed_triple_v1) :
    T_9_12_mixed_join_v1_projective_v1 := by
  have aux0 : T_9_12_mixed_angles_v1_projective_v1 := @ProjectiveStep0.S_9_12_mixed_angles_v1_projective_v1_v1 (@arg0)
  have aux1 : T_9_12_mixed_frame_height_v1_projective_v1 := @ProjectiveStep1.S_9_12_mixed_frame_height_v1_projective_v1_v1
  have aux2 : T_9_12_mixed_chart_pull_v1_projective_v1 := @ProjectiveStep2.S_9_12_mixed_chart_pull_v1_projective_v1_v1 (@arg1) (@arg2) (@arg3)
  exact @ProjectiveStep3.S_9_12_mixed_join_v1_projective_v1_v1 (@aux0) (@aux2) (@arg4) (@aux1) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
