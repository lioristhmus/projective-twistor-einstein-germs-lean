module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_clock_fibres_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_hit_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_optical_columns_v6
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

private abbrev IncV6 := MPt × R4Z

private theorem inverseClockV6 {k : ℕ} {p : GenerationParam k} {v : IncV6}
    {Q : GenerationParam k × IncV6 → R4Y} {τ : GenerationParam k × IncV6 → ℂ}
    (ha : AnalyticAt ℂ Q (p,v)) (hb : AnalyticAt ℂ τ (p,v))
    (ht : ∀ w : IncV6, fderiv ℂ (fun u => Q (p,u)) v w = 0 → w ≠ 0 →
      fderiv ℂ (fun u => τ (p,u)) v w ≠ 0) :
    let A := fun z : GenerationParam k × IncV6 => ((z.1,Q z),τ z)
    ∃ B : (GenerationParam k × R4Y) × ℂ → IncV6,
      (∀ᶠ z in 𝓝 (p,v), B (A z) = z.2) ∧
      (∀ᶠ m in 𝓝 (A (p,v)), AnalyticAt ℂ B m ∧ A (m.1.1,B m) = m) := by
  intro A
  let o := (p,v)
  let L := fderiv ℂ A o
  have hA : AnalyticAt ℂ A o := (analyticAt_fst.prod ha).prod hb
  have hD : L = ((ContinuousLinearMap.fst ℂ (GenerationParam k) IncV6).prod
      (fderiv ℂ Q o)).prod (fderiv ℂ τ o) :=
    ((hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt).prodMk
      hb.differentiableAt.hasFDerivAt).fderiv
  have inj : Function.Injective L := by
    intro x y h
    let z := x - y
    have hz : L z = 0 := by rw [show z = x-y from rfl,map_sub,h,sub_self]
    rw [hD] at hz
    have hf : z.1 = 0 := congrArg Prod.fst (congrArg Prod.fst hz)
    have hq : fderiv ℂ Q o z = 0 := congrArg Prod.snd (congrArg Prod.fst hz)
    have hτ : fderiv ℂ τ o z = 0 := congrArg Prod.snd hz
    have hv : (0,z.2) = z := Prod.ext hf.symm rfl
    have heq : fderiv ℂ (fun u => Q (p,u)) v z.2 = fderiv ℂ Q o (0,z.2) :=
      congrArg (fun f : IncV6 →L[ℂ] R4Y => f z.2)
        (ha.differentiableAt.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv
    have het : fderiv ℂ (fun u => τ (p,u)) v z.2 = fderiv ℂ τ o (0,z.2) :=
      congrArg (fun f : IncV6 →L[ℂ] ℂ => f z.2)
        (hb.differentiableAt.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv
    rw [hv,hq] at heq
    rw [hv,hτ] at het
    exact sub_eq_zero.mp (Prod.ext hf (Classical.byContradiction fun hn => ht z.2 heq hn het))
  have dim : Module.finrank ℂ (GenerationParam k × IncV6) =
      Module.finrank ℂ ((GenerationParam k × R4Y) × ℂ) := by
    have hf : Module.finrank ℂ (MPt × R4Z) = Module.finrank ℂ (R4Y × ℂ) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
        Module.finrank_fin_fun, Module.finrank_self, Fintype.card_prod, Fintype.card_fin]
    rw [Module.finrank_prod, hf, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_prod, add_assoc]
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) dim).mp inj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have ed : HasFDerivAt A e.toContinuousLinearMap o := hA.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A e.toContinuousLinearMap o := ed.fderiv ▸ hA.hasStrictFDerivAt
  let g := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ g.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ g.symm (A o) := g.analyticAt_symm' h0 hA ed.fderiv
  refine ⟨fun m => (g.symm m).2,?_,?_⟩
  · filter_upwards [g.open_source.mem_nhds h0] with z hz
    exact congrArg Prod.snd (g.left_inv hz)
  filter_upwards [hg.eventually_analyticAt,g.open_target.mem_nhds (g.map_source h0)] with m hm h
  have he : A (g.symm m) = m := g.right_inv h
  have he₁ : (g.symm m).1 = m.1.1 := congrArg Prod.fst (congrArg Prod.fst he)
  exact ⟨analyticAt_snd.comp hm,by rw [← he₁]; exact he⟩

private theorem clockVelocityV6 {q : IncV6 → R4Y} {τ : IncV6 → ℂ}
    {η : ℂ → MPt} {ξ : ℂ → R4Z} {t : ℂ} {y : R4Y}
    (hη : AnalyticAt ℂ η t) (hξ : AnalyticAt ℂ ξ t)
    (hq : AnalyticAt ℂ q (η t,ξ t)) (hτ : AnalyticAt ℂ τ (η t,ξ t))
    (inj : Function.Injective (fderiv ℂ (fun z => q (η t,z)) (ξ t)))
    (h : ∀ᶠ u in 𝓝 t, q (η u,ξ u) = y ∧ τ (η u,ξ u) = u) :
    deriv η t ≠ 0 := by
  have hd : HasDerivAt (fun u => (η u,ξ u)) (deriv η t,deriv ξ t) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hη.differentiableAt.hasDerivAt.hasFDerivAt.prodMk
      hξ.differentiableAt.hasDerivAt.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro c
    simp
  have h₁ : q ∘ (fun u => (η u,ξ u)) =ᶠ[𝓝 t] fun _ => y := h.mono fun _ H => H.1
  have h₂ : τ ∘ (fun u => (η u,ξ u)) =ᶠ[𝓝 t] id := h.mono fun _ H => H.2
  have eq₁ := (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).deriv.symm.trans h₁.deriv_eq
  have eq₂ := (hτ.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).deriv.symm.trans h₂.deriv_eq
  intro h0
  rw [h0,deriv_const] at eq₁
  have e : fderiv ℂ (fun z => q (η t,z)) (ξ t) (deriv ξ t) =
      fderiv ℂ q (η t,ξ t) (0,deriv ξ t) :=
    congrArg (fun f : R4Z →L[ℂ] R4Y => f (deriv ξ t))
      (hq.differentiableAt.hasFDerivAt.comp (ξ t) (hasFDerivAt_prodMk_right (η t) (ξ t))).fderiv
  have hz : deriv ξ t = 0 := inj ((e.trans eq₁).trans (map_zero _).symm)
  rw [h0,hz,show ((0 : MPt),(0 : R4Z)) = (0 : IncV6) from rfl,map_zero,deriv_id] at eq₂
  exact zero_ne_one eq₂

private theorem markedNullV6 {m F : Matrix Index Index ℂ} {l : Point}
    (hF : F.transpose * m * F = FixedTangent.metric)
    (hn : l ≠ 0) (hz : metricPair m l l = 0) :
    F⁻¹.mulVec l ≠ 0 ∧ metricPair FixedTangent.metric (F⁻¹.mulVec l) (F⁻¹.mulVec l) = 0 := by
  have hdet : F.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one] at h
    have hd := congrArg Matrix.det hF
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
    rw [← hd, zero_mul] at h
    exact zero_ne_one h
  have hu : F.mulVec (F⁻¹.mulVec l) = l := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  constructor
  · intro h
    rw [h, Matrix.mulVec_zero] at hu
    exact hn hu.symm
  unfold metricPair at hz ⊢
  rw [← hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hu]
  exact hz

private theorem chartPairV6 (t c d : ℂ) :
    j4IsPrimitivePair c d ↔ j4IsPrimitivePair d (c-t*d) := by
  simp only [j4IsPrimitivePair, isUnit_iff_ne_zero]
  by_cases h : d = 0 <;> simp [h]

private theorem clockTractorV6 (Λ : ℂ) (m : Matrix Index Index ℂ) (l : Point) :
    trFormAt m (trI Λ) trX = 1 ∧ trFormAt m (trI Λ) (trTheta l) = 0 ∧
    trX ∈ j4AffineSlice m (trI Λ) l := by
  have h : trMu (trI Λ) = 0 := by
    funext p
    rcases p with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  have h₁ : trFormAt m (trI Λ) trX = 1 := by
    rw [trFormAt,h]
    simp [metricPair,trI,trX,trVec]
  have h₂ : trFormAt m (trI Λ) (trTheta l) = 0 := by
    rw [trFormAt,h]
    simp [metricPair,trI,trTheta,trVec]
  exact ⟨h₁,h₂,Submodule.subset_span (by simp),h₁⟩

set_option maxHeartbeats 2450000 in
set_option maxRecDepth 5000 in
/-- Use the vertical derivative to invert the incident clock, then apply the geodesic and Cauchy comparisons on the same disc. -/
theorem S_8_1_marked_clock_fibres_v6_v1
    (geo : T_5_7_d78_metric_ricci_bridge_v1)
    (jet : T_5_7_d78_projective_jet_and_root_v1)
    (flow : T_4_2_geodesic_hit_data)
    (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (cols : T_8_1_joint_optical_columns_v6) :
    T_8_1_marked_clock_fibres_v6 := by
  intro ι k Λ C g p a b z i N Q τ hC hg h0 hQ hτ hN hc o A w t₀
  have hE := (jet.2.2.1.2.2 Λ ι C hC).2 g hg
  obtain ⟨F,_,_,ρ,_,T,hρ,_,_,_,_,hF,_⟩ := flow Λ g hE
  have hframe := (hF ρ T hρ le_rfl le_rfl).1
  have lin := geo.2.2.2 ι C hC.1 hC.2.2.2.2.1 g hg
  let q := fun u : IncV6 => Q (p,u)
  let f := fun u : IncV6 => τ (p,u)
  let x := ((0 : MPt),z)
  have a₀ : AnalyticAt ℂ (fun u : IncV6 => (p,u)) x := analyticAt_const.prod analyticAt_id
  have aq : AnalyticAt ℂ q x := hQ.comp_of_eq a₀ rfl
  have af : AnalyticAt ℂ f x := hτ.comp_of_eq a₀ rfl
  have hq' : q =ᶠ[𝓝 x] fun u => atlasCoord C.phi (C.Q u.1 a b u.2) i :=
    (show ∀ᶠ u in 𝓝 x, u ∈ N from hN).mono fun u hu => (hc u hu).2.1
  have hf' : f =ᶠ[𝓝 x] fun u => C.tau u.1 a b u.2 i :=
    (show ∀ᶠ u in 𝓝 x, u ∈ N from hN).mono fun u hu => (hc u hu).2.2.symm
  have hv : ∀ u : IncV6, fderiv ℂ q x u = 0 → u ≠ 0 → fderiv ℂ f x u ≠ 0 := by
    rw [hq'.fderiv_eq,hf'.fderiv_eq]
    exact fun u => hC.2.2.2.2.1.self_of_nhds.2.2.2.2 a b z i
      (hc x (mem_of_mem_nhds hN)).1 u.1 u.2
  obtain ⟨B,hL,hR⟩ := inverseClockV6 hQ hτ hv
  have hB : B (A o) = x := hL.self_of_nhds
  have unit (m : (GenerationParam k × R4Y) × ℂ) :
      (1 : ℂ) ^ 2 * opticalDtV6 Prod.snd m = 1 := by
    change (1 : ℂ) ^ 2 * deriv id m.2 = 1
    simp
  obtain ⟨σ,hσ,fr,_⟩ := cols Prod.snd (A o) 1 analyticAt_snd (unit _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,uniq,_⟩ := fr.self_of_nhds
  have h₁ : (fun _ => (1 : ℂ)) =ᶠ[𝓝 (A o)] σ :=
    uniq (A o) id (fun _ => 1) continuousAt_id rfl continuousAt_const hσ.symm
      (Eventually.of_forall unit)
  have hr : ∀ᶠ m in 𝓝 (A o), AnalyticAt ℂ B m ∧ A (m.1.1,B m) = m ∧
      σ m = C.e0 ∧ IsJointOpticalFrameV6 Prod.snd σ m := by
    filter_upwards [hR,fr,h₁] with m hm hf he
    exact ⟨hm.1,hm.2,he.symm.trans h0.symm,hf⟩
  refine ⟨B,σ,ρ,F,hρ,hframe,hL,hr,?_⟩
  let P := fun m : R4Y × ℂ => ((p,m.1),m.2)
  have hP : Tendsto P (𝓝 (w,t₀)) (𝓝 (A o)) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hB' : Tendsto (B ∘ P) (𝓝 (w,t₀)) (𝓝 x) := by
    have ht := hr.self_of_nhds.1.continuousAt.tendsto.comp hP
    rw [hB] at ht
    exact ht
  have hfst : Tendsto (@Prod.fst MPt R4Z) (𝓝 x) (𝓝 0) := continuousAt_fst
  have nc : ∀ᶠ u in 𝓝 x, u ∈ N := hN
  have nh := nc.and (aq.eventually_analyticAt.and (af.eventually_analyticAt.and
    hq'.eventually_nhds))
  have ng := lin.and (hC.1.2.2.2.and (hE.2.2.2.and (isOpen_ball.eventually_mem
    (mem_ball_self hρ : (0 : Point) ∈ ball (0 : Point) ρ))))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
    ((hP.eventually hr).and (hB'.eventually (nh.and (hfst.eventually ng))))
  refine ⟨δ,hδ,?_⟩
  intro y hy η ξ D κ
  have inBall (t : ℂ) (ht : t ∈ D) : (y,t) ∈ ball (w,t₀) δ :=
    Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hy ht)
  have read (t : ℂ) (ht : t ∈ D) := hδ' (inBall t ht)
  have co (t : ℂ) (ht : t ∈ D) :
      q (η t,ξ t) = y ∧ f (η t,ξ t) = t := by
    have eq : A (p,η t,ξ t) = ((p,y),t) := (read t ht).1.2.1
    exact ⟨congrArg Prod.snd (congrArg Prod.fst eq),congrArg Prod.snd eq⟩
  have data (t : ℂ) (ht : t ∈ D) :
      AtlasInChart C.O (C.Q (η t) a b (ξ t)) i ∧
      atlasCoord C.phi (C.Q (η t) a b (ξ t)) i = y ∧ C.tau (η t) a b (ξ t) i = t := by
    obtain ⟨hi,he,ht'⟩ := hc (η t,ξ t) (read t ht).2.1.1
    exact ⟨hi,he.symm.trans (co t ht).1,ht'.trans (co t ht).2⟩
  have reg (t : ℂ) (ht : t ∈ D) : AnalyticAt ℂ η t ∧ AnalyticAt ℂ ξ t := by
    have at' : AnalyticAt ℂ (fun u : ℂ => ((p,y),u)) t := analyticAt_const.prod analyticAt_id
    have an := (read t ht).1.1.comp_of_eq at' rfl
    exact ⟨analyticAt_fst.comp an,analyticAt_snd.comp an⟩
  have curve (t : ℂ) (ht : t ∈ D) :
      deriv η t ≠ 0 ∧ metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
      HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t := by
    obtain ⟨_,⟨_,hq,hf,hqe⟩,hlin,hsky,_⟩ := read t ht
    have inj := hsky.2.1.2 a b (ξ t) i (data t ht).1
    have hz : (fun u => q (η t,u)) =ᶠ[𝓝 (ξ t)]
        fun u => atlasCoord C.phi (C.Q (η t) a b u) i :=
      (show q =ᶠ[𝓝 (η t,ξ t)] _ from hqe).comp_tendsto
        (show Tendsto (fun u => (η t,u)) (𝓝 (ξ t)) (𝓝 (η t,ξ t)) from
          continuousAt_const.prodMk continuousAt_id)
    have inz : Function.Injective (fderiv ℂ (fun u => q (η t,u)) (ξ t)) := by
      rw [hz.fderiv_eq]
      exact inj
    refine ⟨clockVelocityV6 (q := q) (τ := f) (y := y) (reg t ht).1 (reg t ht).2 hq hf inz
      ((isOpen_ball.eventually_mem ht).mono co),?_⟩
    refine hlin i y a b η ξ D t isOpen_ball ht rfl
      (fun s hs => (reg s hs).1.differentiableAt.differentiableWithinAt)
      (fun s hs => (reg s hs).2.differentiableAt.differentiableWithinAt)
      (fun s hs => ⟨(data s hs).1,(data s hs).2.1⟩) 1 one_ne_zero ?_
    intro u hu
    rw [(data u hu).2.2,(data t ht).2.2]
    ring
  have j := j4.1.1 g η D isOpen_ball curve
  have flat (t : ℂ) (ht : t ∈ D) : κ t = 0 := by
    have eq : Matrix.of (WaveMetricGeometry.ricci g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (η t)) = Λ • g (η t) :=
      Matrix.ext fun i j => (read t ht).2.2.2.2.1 i j
    have h := (j t ht).2.2.1
    dsimp only [κ]
    rw [h,eq]
    have hn := (curve t ht).2.1
    unfold metricPair at hn ⊢
    rw [Matrix.smul_mulVec,dotProduct_smul,hn,smul_zero,mul_zero]
  refine ⟨⟨isOpen_ball,?_⟩,⟨isOpen_ball,?_⟩,?_,?_⟩
  · intro t ht
    simp [opticalCauchyJet,flat t ht,hasDerivAt_const]
  · intro t ht
    simp [opticalCauchyJet,flat t ht,hasDerivAt_const]
    exact hasDerivAt_id t
  · intro c d t ht
    have dh : HasDerivAt (fun u : ℂ => c-u*d) (-d) t := by
      simpa using (((hasDerivAt_id t).mul_const d).const_sub c)
    have hp := ((j t ht).2.2.2.2.2.2 (fun _ => d) (fun u => c-u*d)
      (differentiableAt_const d) dh.differentiableAt).1
    have hz : metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) = 0 := flat t ht
    rw [hp,hz,deriv_const,dh.deriv]
    simp
  intro t ht v l l' μ
  obtain ⟨ha,he,hs,hJ⟩ := (read t ht).1
  have hm : η t ∈ ball (0 : Point) ρ := (read t ht).2.2.2.2.2
  obtain ⟨hv,hx,hθ⟩ := clockTractorV6 Λ (g (η t)) l
  have he' : A (p,v) = ((p,y),t) := he
  refine ⟨(read t ht).2.1.1,ha,he',by rw [he'],(data t ht).1,(data t ht).2.1,
    (data t ht).2.2,(reg t ht).1,(reg t ht).2,hm,(curve t ht).1,(curve t ht).2.1,
    (curve t ht).2.2,flat t ht,(j t ht).1,(j t ht).2.2.2.2.1,hv.trans h0.symm,hx,hθ,hs,hJ,
    ?_⟩
  obtain ⟨hn,hz⟩ := markedNullV6 (hframe.2 (η t) hm).2.1 (curve t ht).1 (curve t ht).2.1
  have hμ := (j4.2.2.1.2.2.2.2 l' hn hz).1
  obtain ⟨r,α,e,f,hr,hα,hμ',hd,he,hdet,_⟩ := j4.2.2.2.1.1 ℂ μ hμ
  obtain ⟨planes,hpt,_,_,_,_,char⟩ := j4.2.2.2.1.2.1 ℂ r α e f hr hd he hdet
  refine ⟨hμ,fun c d => ⟨by congr 1; ring,j4.2.2.1.2.2.1 d (c-t*d) l'⟩,?_,
    r,α,e,f,hμ',hr,hd,he,hdet,?_,?_⟩
  · rw [mul_one,sub_self,hμ']
    exact hpt
  · intro c d hcd
    rw [hμ']
    exact (planes d (c-t*d) ((chartPairV6 t c d).mp hcd)).2.2.2.2.2
  intro K
  rw [hμ',char K]
  constructor
  · rintro ⟨u,v',hp,heq⟩
    refine ⟨v'+t*u,u,(chartPairV6 t _ _).mpr ?_,?_⟩
    · rw [add_sub_cancel_right]
      exact hp
    rw [add_sub_cancel_right]
    exact heq
  rintro ⟨c,d,hcd,heq⟩
  exact ⟨d,c-t*d,(chartPairV6 t c d).mp hcd,heq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
