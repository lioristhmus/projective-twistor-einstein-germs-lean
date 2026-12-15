module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_calibrated_affine_clock_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_solder_evaluation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} {k : ℕ}
private abbrev J := FixedTangent.Index
private abbrev Kod (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) (v : MPt) :=
  skyKod (r4Phi s) (r4Alpha s) (r4Q s) x v a b z i

private def K (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) : MPt →L[ℂ] ℂ :=
  (r4Alpha s i (r4Coord s x a b z i)).comp
    (fderiv ℂ (fun y : MPt => r4Coord s y a b z i) x)

private theorem linearSum (B : MPt →L[ℂ] ℂ) (v : MPt) :
    (∑ j, B (Pi.single j 1) * v j) = B v := by
  have e : ∑ j, v j • Pi.single j (1 : ℂ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = B (∑ j, v j • Pi.single j (1 : ℂ)) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg B e

private abbrev AtSky (s : RayTuple ι) (x : MPt) :=
  IsSkyAt (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s) x

private theorem nearSky {s : RayTuple ι} {l : ℂ} (h : IsRayObjectT l s) :
    ∀ᶠ x in 𝓝 (0 : MPt), AtSky s x ∧ ∀ a b z, ∃ i, r4Sees s x a b z i := by
  rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨W,hW,w⟩ := h.1.1.2.2.1
  filter_upwards [hW,h.1.1.2.2.2] with x hx sk
  refine ⟨sk,?_⟩
  intro a b z
  obtain ⟨i,hi,_⟩ := w a b (x,z) ⟨hx,mem_univ _⟩
  exact ⟨i,hi.self_of_nhds⟩

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

private theorem kodreg (os : T_holo_osgood) (S : GenerationParam k → RayTuple ι)
    (a b : Bool) (i : ι) (p : GenerationParam k) (z : R4Z)
    (h : AnalyticAt ℂ (r4Chart S a b i) ((p,0),z))
    (ha : AnalyticAt ℂ (fun w : R4Base k × R4Z =>
       r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) (v : MPt) :
    AnalyticAt ℂ (fun w : R4Base k × R4Z => K (S w.1.1) w.1.2 a b w.2 i v) ((p,0),z) := by
  let I : MPt →L[ℂ] R4Base k × R4Z :=
    ((ContinuousLinearMap.inr ℂ (GenerationParam k) MPt).prod 0)
  have form : ∀ᶠ w in 𝓝 ((p,(0 : MPt)),z),
      K (S w.1.1) w.1.2 a b w.2 i v =
        r4Alpha (S w.1.1) i (r4Chart S a b i w) (fderiv ℂ (r4Chart S a b i) w (I v)) := by
    filter_upwards [h.eventually_analyticAt] with w hw
    have inc : HasFDerivAt (fun x : MPt => ((w.1.1,x),w.2)) I w.1.2 :=
      (hasFDerivAt_prodMk_right w.1.1 w.1.2).prodMk (hasFDerivAt_const w.2 _)
    have eq : fderiv ℂ (fun x => r4Coord (S w.1.1) x a b w.2 i) w.1.2 =
        (fderiv ℂ (r4Chart S a b i) w).comp I :=
      (HasFDerivAt.comp (g := r4Chart S a b i) (g' := fderiv ℂ (r4Chart S a b i) w)
        (f := fun x : MPt => ((w.1.1,x),w.2)) w.1.2 hw.differentiableAt.hasFDerivAt inc).fderiv
    simp only [K,eq,ContinuousLinearMap.comp_apply]
  apply osa os
  filter_upwards [ha.eventually_analyticAt,h.fderiv.eventually_analyticAt,
    form.eventually_nhds] with w hw hd he
  exact (hw.differentiableAt.clm_apply
    (hd.differentiableAt.clm_apply (differentiableAt_const (I v)))).congr_of_eventuallyEq he
private theorem regGram (os : T_holo_osgood) {p : (R4Base k × R4Z)}
    (M : (R4Base k × R4Z) → R4Mat) (f g : (R4Base k × R4Z) → R4V)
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


private theorem witness (seg : T_4_3_sky_segre_frame) {s : RayTuple ι} {l : ℂ}
    (hs : IsRayObjectT l s) (a b z i) (hi : r4Sees s 0 a b z i) :
    ∃ j : J, K s 0 a b z i (Pi.single j 1) ≠ 0 := by
  obtain ⟨L,t,_,nn,eq⟩ := seg _ _ _ _ _ _ 0 (nearSky hs).self_of_nhds.1
  by_contra! he
  let u : MPt := Pi.single (p1Hat a,p1Hat b) 1
  have hv : K s 0 a b z i (L u) = 0 := by
    rw [← linearSum]
    simp [he]
  change skyKod (r4Phi s) (r4Alpha s) (r4Q s) 0 (L u) a b z i = 0 at hv
  rw [eq u _ _ _ _ hi] at hv
  have hw : (∑ j, nullDir (a,b) z j * u j) = 1 := by
    simp [u,Pi.single_apply,nullDir,p1Spinor]
  rw [hw,mul_one] at hv
  exact nn _ _ _ _ hi hv

private theorem identify {M : R4Mat} {X Y T B : R4V} {k : ℂ}
    (hk : k ≠ 0) (hf : ∃ a : ℂ, X = Y + a • T)
    (hh : bundleForm M T B = k) :
    X = Y + (bundleForm M (X - Y) B / k) • T := by
  obtain ⟨a,he⟩ := hf
  rw [he,add_sub_cancel_left]
  have h : bundleForm M (a • T) B = a * k := by
    rw [← hh]
    simp only [bundleForm,dotProduct,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [h,mul_div_cancel_right₀ _ hk]

private theorem dual {s : RayTuple ι} {V Tcal} (h : IsContactDualTranslation s V Tcal)
    (F A u v H) (hf : ∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt (r4O s) (r4Phi s) (r4Q s) (r4G s) (r4H s) (r4I s)
          (r4Y s) (r4T s) F A u v H x) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, r4Sees s x a b z i →
      let y := r4Coord s x a b z i
      y ∈ V i →
      (∃ t : ℂ, ∑ m, v x m • F x m a b z i = r4Y s i y + t • Tcal i y) ∧
      ∀ w, bundleForm (r4H s i y) (Tcal i y)
        (∑ m, rayTheta A v x w m • F x m a b z i) = K s x a b z i w := by
  rcases s with ⟨U,O,φ,α,c,Q,G,P,I,Y,T⟩
  obtain ⟨_,⟨r,_,hr⟩,hd⟩ := h
  filter_upwards [hf,hd F A u v H hf] with x hfx hdx
  intro a b z i hi y hy
  obtain ⟨t,ht⟩ := (hfx.2.2.2 a b z i hi).2.2.2.1
  obtain ⟨hn,he⟩ := hr i y hy
  refine ⟨⟨t / r i y,?_⟩,hdx a b z i hi hy⟩
  rw [he,smul_smul,div_mul_cancel₀ _ hn]
  exact ht

theorem S_8_1_joint_calibrated_affine_clock_v4_v1
    (joint : T_4_3_joint_solder_evaluation_v4) (seg : T_4_3_sky_segre_frame)
    (os : T_holo_osgood) : T_8_1_joint_calibrated_affine_clock_v4 := by
  intro ι k Ω L S h p hp ha a b z i hi
  obtain ⟨Z,B,hZ,hB⟩ := joint S h p hp
  obtain ⟨j,hj⟩ := witness seg (h.2.2.1 p hp) a b z i hi
  let o : R4Base k × R4Z := ((p,0),z)
  let D (w : R4Base k × R4Z) := K (S w.1.1) w.1.2 a b w.2 i (Pi.single j 1)
  let N (w : R4Base k × R4Z) := bundleForm
    (r4H (S w.1.1) i (r4Chart S a b i w))
    (Z a b i w - r4Y (S w.1.1) i (r4Chart S a b i w)) (B a b i j w)
  have hc := (h.2.2.2 _ hp).2 a b z i hi
  have hd : AnalyticAt ℂ D o := kodreg os S a b i p z hc.2.1 (ha a b z i hi) _
  have hn : AnalyticAt ℂ N o :=
    regGram os (fun w => r4H (S w.1.1) i (r4Chart S a b i w))
      (fun w => Z a b i w - r4Y (S w.1.1) i (r4Chart S a b i w)) (B a b i j)
      hc.2.2.2.1 ((hZ _ _ _ _ hi).1.sub hc.2.2.2.2.2.1) ((hZ _ _ _ _ hi).2 j)
  refine ⟨j,fun w => N w / D w,hj,hn.div hd hj,?_⟩
  have div : ∀ᶠ w in 𝓝 o, D w ≠ 0 := hd.continuousAt.eventually_ne hj
  have tend : Tendsto (fun t : GenerationParam k × MPt × R4Z => ((t.1,t.2.1),t.2.2))
      (𝓝 (p,0,z)) (𝓝 o) :=
    (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).prodMk
      (continuousAt_snd.comp continuousAt_snd)
  obtain ⟨U,hu,W,hw,sub⟩ := mem_nhds_prod_iff.mp (tend.eventually div)
  obtain ⟨P,hP,D',hD',incl⟩ := mem_nhds_prod_iff.mp hw
  refine ⟨D',hD',?_⟩
  filter_upwards [hB,hu] with q eq hq
  intro V Tcal cal F A u v H hf
  filter_upwards [hP,eq F A u v H hf,dual cal F A u v H hf] with x hx ey cy
  intro z' hz' h1 h2
  have hd' : D ((q,x),z') ≠ 0 :=
    sub (show (q,x,z') ∈ U ×ˢ W from ⟨hq,incl (show (x,z') ∈ P ×ˢ D' from ⟨hx,hz'⟩)⟩)
  obtain ⟨ex,he⟩ := cy a b z' i h1 h2
  have hh := ey a b z' i h1
  dsimp only [N]
  rw [hh.1,hh.2 j]
  exact identify hd' ex (he (Pi.single j 1))

end ProjectiveTwistorEinsteinGerms.Cards
