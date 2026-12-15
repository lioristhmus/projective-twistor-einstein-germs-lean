module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_ray_metric_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_ray_evaluation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_affine_section_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_solder_observation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 2200000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {k : ℕ}
private abbrev Sec (ι : Type) := Fin 6 → Bool → Bool → R4Z → ι → R4V
private abbrev J := FixedTangent.Index × Fin 6
private abbrev Read (s : RayTuple ι) (F : MPt → Sec ι)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (u v : MPt → R4V)
    (H : MPt → R4Mat) (x : MPt) :=
  IsRayFrameAt (r4O s) (r4Phi s) (r4Q s) (r4G s) (r4H s) (r4I s) (r4Y s)
    (r4T s) F A u v H x

private abbrev Valid (S : RayTuple ι) (x : MPt) (E : Sec ι) :=
  (∀ m, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E m)) ∧
  ∀ a b z i, r4Sees S x a b z i → LinearIndependent ℂ (fun m => E m a b z i)

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

private theorem gram (M H : R4Mat) (F : Fin 6 → R4V) (v w : R4V)
    (e : ∀ i j, M i j = bundleForm H (F i) (F j)) :
    bundleForm H (∑ i, v i • F i) (∑ j, w j • F j) = bundleForm M v w := by
  have hm : H.mulVec (∑ j, w j • F j) = ∑ j, w j • H.mulVec (F j) := by
    funext a
    simp only [Matrix.mulVec, dotProduct_sum, dotProduct_smul, Finset.sum_apply, Pi.smul_apply]
  unfold bundleForm
  rw [hm, sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_dotProduct,dotProduct_sum]
  change v i * _ = v i * _
  apply congrArg (v i * ·)
  change _ = ∑ j, M i j * w j
  apply Finset.sum_congr rfl
  intro j _
  rw [e i j,dotProduct_smul,mul_comm]
  rfl

private theorem swap (F E : Fin 6 → R4V) (M : R4Mat)
    (h : ∀ l, F l = ∑ m, M m l • E m) (v : R4V) :
    (∑ m, (∑ l, v l * M m l) • E m) = ∑ l, v l • F l := by
  simp only [h,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

private def thetaMatrix (M : R4Mat) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (v : MPt → R4V) (x : MPt) (j : J) : ℂ :=
  ∑ l, rayTheta A v x (Pi.single j.1 1) l * M j.2 l

private theorem expand (th : T_4_3_ray_theta_linear) (M : R4Mat)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (v : MPt → R4V) (x w : MPt) (m : Fin 6) :
    (∑ j, w j * thetaMatrix M A v x (j,m)) = ∑ l, rayTheta A v x w l * M m l := by
  rw [(th A v x w 0 0).2.2]
  simp only [thetaMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

private theorem fd (vel : T_4_3_fiber_frame_velocity)
    (s : RayTuple ι) (F A u v H x) (hf : Read s F A u v H x)
    (a b z i) (hi : r4Sees s x a b z i) (w : MPt × R4Z)
    (hz : fderiv ℂ (fun y : MPt × R4Z => r4Coord s y.1 a b y.2 i) (x,z) w = 0) :
    (∑ l, rayTheta A v x w.1 l • F x l a b z i) =
      fderiv ℂ (fun y : MPt × R4Z => ∑ l, v y.1 l • F y.1 l a b y.2 i) (x,z) w := by
  let r (t : ℂ) := (x,z) + t • w
  have hr : HasDerivAt r w 0 := by
    simpa only [one_smul,r] using (((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const w).const_add (x,z))
  have e : r 0 = (x,z) := by simp [r]
  have hx : HasDerivAt (fun t => (r t).1) w.1 0 := hr.fst
  have h := hf.2.2.2 a b z i hi
  have hd : DifferentiableAt ℂ (fun y : MPt × R4Z => ∑ l, v y.1 l • F y.1 l a b y.2 i) (x,z) :=
    DifferentiableAt.fun_sum fun l _ =>
      by
        have hu : DifferentiableAt ℂ (fun y : MPt × R4Z => v y.1 l) (x,z) :=
          DifferentiableAt.comp (𝕜 := ℂ) (g := fun u : MPt => v u l)
            (f := fun y : MPt × R4Z => y.1) (x,z)
            (differentiableAt_pi.mp hf.2.1 l) differentiableAt_fst
        exact hu.smul (h.2.1 l)
  have ha : HasDerivAt (fun t => v (r t).1) (fderiv ℂ v x w.1) 0 := by
    have hv : HasFDerivAt v (fderiv ℂ v x) (r 0).1 := by rw [e]; exact hf.2.1.hasFDerivAt
    exact hv.comp_hasDerivAt _ hx
  have hb (l) : HasDerivAt (fun t => F (r t).1 l a b (r t).2 i)
      (∑ j, A x j l w.1 • F (r 0).1 j a b (r 0).2 i) 0 := by
    rw [e,← h.2.2.2.2.2 _ _ hz l]
    have hv := (h.2.1 l).hasFDerivAt
    conv at hv => rhs; rw [← e]
    exact hv.comp_hasDerivAt _ hr
  have hder := vel (fun l t => F (r t).1 l a b (r t).2 i) _ _ _ _ ha hb
  rw [e] at hder
  have hh := hd.hasFDerivAt
  have vv : HasFDerivAt (fun y : MPt × R4Z => ∑ l, v y.1 l • F y.1 l a b y.2 i) (fderiv ℂ (fun y : MPt × R4Z => ∑ l, v y.1 l • F y.1 l a b y.2 i) (x,z)) (r 0) := by rw [e]; exact hh
  exact hder.unique (vv.comp_hasDerivAt _ hr)

private def observed (_s : RayTuple ι) (_x : MPt) (E : Sec ι) (C : J → ℂ) (i : ι)
    (j : FixedTangent.Index) : R4V :=
  ∑ m, C (j,m) • E m false false 0 i

private def readMetric (s : RayTuple ι) (x : MPt) (E : Sec ι) (C : J → ℂ) (i : ι) :=
  Matrix.of fun a b => bundleForm (r4H s i (r4Coord s x false false 0 i))
    (observed s x E C i a) (observed s x E C i b)

private theorem identify (co : T_4_3_sky_frame_const) (chart : T_4_3_sky_coord_chart)
    (vel : T_4_3_fiber_frame_velocity) (th : T_4_3_ray_theta_linear)
    (s : RayTuple ι) {l : ℂ} (h : IsRayObjectT l s) (i₀ : ι)
    (E : MPt → Sec ι) (C : MPt → J → ℂ) (Z : Bool → Bool → ι → MPt × R4Z → R4V)
    (he : ∀ᶠ x in 𝓝 (0 : MPt), Valid s x (E x) ∧ r4Sees s x false false 0 i₀)
    (hZ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ F A u v H, Read s F A u v H x →
        ∀ a b z i, r4Sees s x a b z i →
          Z a b i (x,z) = ∑ l, v x l • F x l a b z i)
    (hc : ∀ᶠ x in 𝓝 (0 : MPt), ∀ D : J → ℂ,
        (∀ a b z i, r4Sees s x a b z i →
          ∀ v : MPt × R4Z,
          fderiv ℂ (fun y : MPt × R4Z => r4Coord s y.1 a b y.2 i) (x,z) v = 0 →
          ∑ m, (∑ j, v.1 j * D (j,m)) • E x m a b z i =
            fderiv ℂ (Z a b i) (x,z) v) → C x = D) :
    let g := fun x => readMetric s x (E x) (C x) i₀
    RayRecoversT s g ∧ ∀ f, RayRecoversT s f → g =ᶠ[𝓝 (0 : MPt)] f := by
  have obj : IsRayObject l (r4U s) (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s)
      (r4G s) (r4H s) (r4I s) (r4Y s) (r4T s) := by
    rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
    exact h
  obtain ⟨D,⟨F₀,A₀,u₀,v₀,H₀,h₀,_⟩,_⟩ := obj
  obtain ⟨W,hw,hw'⟩ := D.1.2.2.1
  have eq (F A u v H) (hf : ∀ᶠ x in 𝓝 (0 : MPt), Read s F A u v H x) :
      (fun x => readMetric s x (E x) (C x) i₀) =ᶠ[𝓝 (0 : MPt)] rayMetric A v H := by
    filter_upwards [hf.eventually_nhds, hZ.eventually_nhds, hc, he, hw, D.1.2.2.2,
      chart _ _ _ _ _ _ _ D.1] with x fr zz cc ee wx sky charts
    have op (a b : Bool) (z : R4Z) : ∃ i, ∀ᶠ z' in 𝓝 z, r4Sees s x a b z' i := by
      obtain ⟨i,hi,_⟩ := hw' a b (x,z) ⟨wx,mem_univ _⟩
      exact ⟨i,((continuous_const.prodMk continuous_id).tendsto z :
        Tendsto (fun z' : R4Z => (x,z')) (𝓝 z) (𝓝 (x,z))).eventually hi⟩
    have hf' := fr.self_of_nhds
    obtain ⟨M,hM⟩ := co ι _ _ _ _ _ (E x) (F x) D.1.1 sky.1 op ee.1.1 hf'.1 ee.1.2
    have ce : C x = thetaMatrix M A v x := by
      apply cc
      intro a b z i hi w hz
      have eZ : Z a b i =ᶠ[𝓝 (x,z)] (fun y : MPt × R4Z =>
          ∑ l, v y.1 l • F y.1 l a b y.2 i) := by
        have ct : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
        filter_upwards [(charts _ _ _ _ hi).1, ct.eventually zz,ct.eventually fr] with y hy hz' hr
        exact hz' F A u v H hr _ _ _ _ hy
      rw [eZ.fderiv_eq]
      simp only [expand th]
      exact (swap _ _ M (hM _ _ _ _ hi) _).trans (fd vel s F A u v H x hf' a b z i hi w hz)
    have heval (j : FixedTangent.Index) :
        observed s x (E x) (C x) i₀ j =
          ∑ l, rayTheta A v x (Pi.single j 1) l • F x l false false 0 i₀ := by
      rw [ce]
      exact swap _ _ M (hM _ _ _ _ ee.2) _
    ext a b
    simp only [readMetric, rayMetric,Matrix.of_apply,heval]
    exact gram _ _ _ _ _ (hf'.2.2.2 _ _ _ _ ee.2).2.2.2.2.1
  have recog (f) : RayRecoversT s f ↔ RayRecovers (r4O s) (r4Phi s) (r4Q s)
      (r4G s) (r4H s) (r4I s) (r4Y s) (r4T s) f := by
    rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
    rfl
  have hx : ∀ᶠ x in 𝓝 (0 : MPt), Read s F₀ A₀ u₀ v₀ H₀ x := h₀.mono fun _ e => e.1
  refine ⟨(recog _).mpr ⟨F₀,A₀,u₀,v₀,H₀,hx,eq _ _ _ _ _ hx⟩,?_⟩
  intro f hr
  obtain ⟨F,A,u,v,H,hf,hf'⟩ := (recog _).mp hr
  exact (eq F A u v H hf).trans hf'.symm

private theorem reg (os : T_holo_osgood) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [FiniteDimensional ℂ P] {p : P}
    {f : P → R4V} (hs : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) : AnalyticAt ℂ f p :=
  analyticAt_pi_iff.mpr fun i => osa os (hs.mono fun _ h => differentiableAt_pi.mp h i)

private theorem sumReg (os : T_holo_osgood) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [FiniteDimensional ℂ P] (p : P) (f : P → R4V)
    (e : Fin 6 → P → R4V) (hf : AnalyticAt ℂ f p) (he : ∀ l, AnalyticAt ℂ (e l) p) :
    AnalyticAt ℂ (fun x => ∑ l, f x l • e l x) p := by
  apply reg os
  filter_upwards [hf.eventually_analyticAt,eventually_all.mpr (fun l => (he l).eventually_analyticAt)]
    with y hy hc
  exact DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_pi.mp hy.differentiableAt l).smul (hc l).differentiableAt

private theorem regGram (os : T_holo_osgood) {p : R4Base k}
    (M : R4Base k → R4Mat) (f g : R4Base k → R4V)
    (hm : ∀ i j, AnalyticAt ℂ (fun t => M t i j) p)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (fun t => bundleForm (M t) (f t) (g t)) p := by
  apply osa os
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hm i j).eventually_analyticAt]
      with t a b c
  simp only [bundleForm,Matrix.mulVec,dotProduct]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have hb : DifferentiableAt ℂ (fun u => ∑ j, M u i j * g u j) t :=
    DifferentiableAt.fun_sum fun j _ =>
      (c i j).differentiableAt.mul (differentiableAt_pi.mp b.differentiableAt j)
  exact (differentiableAt_pi.mp a.differentiableAt i).mul hb

theorem S_4_3_joint_ray_metric_v4_v1
    (e : T_4_3_joint_ray_evaluation_v4) (aff : T_4_3_joint_affine_section_v4)
    (sold : T_4_3_joint_solder_observation_v4) (co : T_4_3_sky_frame_const)
    (chart : T_4_3_sky_coord_chart) (vel : T_4_3_fiber_frame_velocity)
    (th : T_4_3_ray_theta_linear) (os : T_holo_osgood) : T_4_3_joint_ray_metric_v4 := by
  intro ι k Ω L S h p hp
  let o : R4Base k := (p,0)
  obtain ⟨E,hE⟩ := e S h p hp
  obtain ⟨X,hX,hX'⟩ := aff S h p hp E hE
  let Z (a b i) (t : R4Base k × R4Z) := ∑ l, X t.1 l • E t.1 l a b t.2 i
  have hz (a b z i) (hi : r4Sees (S p) 0 a b z i) : AnalyticAt ℂ (Z a b i) (o,z) :=
    sumReg os _ (fun t : R4Base k × R4Z => X t.1)
      (fun l t => E t.1 l a b t.2 i) (hX.comp (f := fun t : R4Base k × R4Z => t.1) (x := (o,z)) analyticAt_fst) (fun l => reg os (hE.2 _ _ _ _ _ hi))
  obtain ⟨C,hC,hC'⟩ := sold S h p hp E hE Z hz
  have hi : ∃ i, r4Sees (S p) 0 false false 0 i := by
    have obje := h.2.2.1 p hp
    generalize S p = s at *
    rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
    obtain ⟨W,hW,w⟩ := obje.1.1.2.2.1
    obtain ⟨i,hi,_⟩ := w false false (0,0) ⟨mem_of_mem_nhds hW,mem_univ _⟩
    exact ⟨i,hi.self_of_nhds⟩
  obtain ⟨i,hi⟩ := hi
  have h0 := (h.2.2.2 p hp).2 _ _ _ _ hi
  have az : AnalyticAt ℂ (fun y : R4Base k => (y,(0 : R4Z))) o :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun q x => readMetric (S q) x (E (q,x)) (C (q,x)) i,?_,?_⟩
  · have ha (j : FixedTangent.Index) : AnalyticAt ℂ
        (fun t : R4Base k => observed (S t.1) t.2 (E t) (C t) i j) o :=
      sumReg os o (fun t m => C t (j,m)) (fun m t => E t m false false 0 i)
        (analyticAt_pi_iff.mpr fun m => analyticAt_pi_iff.mp hC (j,m))
        fun m => (reg os (hE.2 m _ _ _ _ hi)).comp (f := fun y : R4Base k => (y,(0 : R4Z))) (x := o) az
    intro a b
    exact regGram os (fun t => r4H (S t.1) i (r4Coord (S t.1) t.2 false false 0 i))
      _ _ (fun m n => (h0.2.2.2.1 m n).comp_of_eq az rfl) (ha a) (ha b)
  · have hh := hE.1.and ((az.continuousAt.eventually h0.1).and hC')
    obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp hh
    filter_upwards [hu,h.1.mem_nhds hp,hX'] with q hq ho hq'
    refine identify co chart vel th _ (h.2.2.1 q ho) i (fun x => E (q,x))
      (fun x => C (q,x)) (fun a b j y => Z a b j ((q,y.1),y.2)) ?_ ?_ ?_
    · filter_upwards [hv] with x hx
      have a := sub (show (q,x) ∈ U ×ˢ V from ⟨hq,hx⟩)
      exact ⟨a.1,a.2.1⟩
    · exact hq'.mono fun _ hx => hx.2
    · filter_upwards [hv] with x hx
      exact (sub (show (q,x) ∈ U ×ˢ V from ⟨hq,hx⟩)).2.2

end ProjectiveTwistorEinsteinGerms.Cards
