module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_ray_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

-- At a marked source hit, the pivot is zero at time zero. Injectivity
-- forces every actual hit in the target chart to have time zero too.
private theorem rayHit {g g' : MetricField} {F F' : Point → Matrix Index Index ℂ}
    {γ γ' : Point → Point → ℂ → Point} {ρ R K T : ℝ}
    (hEst : T_4_2_hit_estimates) (h : IsHitFlowData g F γ ρ R K T)
    (h' : IsHitFlowData g' F' γ' ρ R K T)
    {c d : Bool × Bool} {w w' : P9Pt} {s τ : ℂ}
    (hw : w ∈ canonChart R c) (hw' : w' ∈ canonChart R d)
    (h0 : hitBase c w = 0) (ht : canonHitAt F γ T (hitBase c w) (canonDir F c w) d w' s τ) :
    canonHitAt F' γ' T (hitBase c w) (canonDir F' c w) d w' s 0 := by
  obtain ⟨hA,_,hC⟩ := hEst _ _ _ _ _ _ _ h
  have hK := (hA c w hw.1 hw.2.1 hw.2.2).2.2
  have hK' := ((hEst _ _ _ _ _ _ _ h').1 c w hw.1 hw.2.1 hw.2.2).2.2
  have hp := (hC R T le_rfl le_rfl c d w w' s τ hw hw' ht).2.2.2
  obtain ⟨hR, hT, _, _, _, hF, hγ, _, _, _, _, _, hinj⟩ := h
  have hf' := h'.2.2.2.2.2.1.1
  have hγ' := h'.2.2.2.2.2.2.1
  have hinit := hγ.2 _ _ hw.1 hK
  have hinit' := hγ'.2 _ _ hw.1 hK'
  obtain ⟨ht, hy, hv⟩ := ht
  have hτ : τ = 0 := by
    refine hinj (p1Hat d.1,p1Hat d.2) _ _ hw.1 hK (by linarith) _ _ ht
      (by rw [norm_zero]; linarith) ?_
    rw [hy, hinit.1, h0]
    simp [hitBase]
  subst τ
  have h0' : hitBase d w' = 0 := hy.symm.trans (hinit.1.trans h0)
  refine ⟨ht,hinit'.1.trans (h0.trans h0'.symm),?_⟩
  rw [hinit'.2.1]
  rw [hinit.2.1] at hv
  simpa only [canonDir,h0,h0',hF.1,hf'] using hv

-- Thus the same physical target is available throughout the parameter
-- domain. Its membership in the moving Moser image will be local.
private theorem rayFixed {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k}
    (hEst : T_4_2_hit_estimates) (hW : IsCartanGenerationWitness P a W)
    {μ ν : H1PassiveParameterV1 k} (hμ : μ ∈ a.base ×ˢ closedBall (0 : ℂ) W.Tb)
    (hν : ν ∈ a.base ×ˢ closedBall (0 : ℂ) W.Tb)
    (i j : K5Chart) (w : P9Pt) (h0 : hitBase (P.physicalChart i) w = 0)
    (hw : w ∈ (W.ray μ.1 μ.2).2.1 i j) :
    w ∈ (W.ray ν.1 ν.2).2.1 i j ∧
    (W.ray ν.1 ν.2).2.2.1 i j w = (W.ray μ.1 μ.2).2.2.1 i j w := by
  obtain ⟨_,_,_,_,_,hAll⟩ := hW
  obtain ⟨_,_,_,h,_,hTr,hS,_⟩ := hAll _ hμ.1 _ hμ.2
  obtain ⟨_,_,_,h',_,hTr',hS',_⟩ := hAll _ hν.1 _ hν.2
  rw [hS] at hw
  rw [hS',hS]
  obtain ⟨hw',s,τ,ht,_⟩ := hTr i j w hw
  have hh := rayHit hEst h h' hw.1 hw' h0 ht
  have hm : w ∈ hitOverlap (W.frame ν.1 ν.2) (W.geodesic ν.1 ν.2) W.timeRadius W.chartRadius
      (P.physicalChart i) (P.physicalChart j) := ⟨hw.1,_,hw',s,0,hh⟩
  obtain ⟨_,_,_,_,hu⟩ := hTr' i j w hm
  exact ⟨hm,(hu _ _ _ hw' hh).1.symm⟩

-- A jointly analytic left inverse gives an open germ of the image.
private theorem rayRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {f g : E → E} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x))
    (h : ∀ᶠ z in 𝓝 x, g (f z) = z) : ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hd := (hg.differentiableAt.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (show g ∘ f =ᶠ[𝓝 x] id from h))
  have hleft (v : E) : fderiv ℂ g (f x) (fderiv ℂ f x v) = v :=
    congrArg (fun L : E →L[ℂ] E => L v) hd
  have hi : Function.Injective (fderiv ℂ f x).toLinearMap :=
    (show Function.LeftInverse (fderiv ℂ g (f x)) (fderiv ℂ f x) from hleft).injective
  have hs : (fderiv ℂ f x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)
  rw [← hf.hasStrictFDerivAt.map_nhds_eq_of_surj hs, eventually_map]
  exact h.mono fun _ he => congrArg f he

private theorem rayMoserImage {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hL : IsLaunchAnalyticNormalization P a W B)
    {μ : H1PassiveParameterV1 k} (hμ : μ ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc)
    (j : K5Chart) (w : P9Pt) (hw : w ∈ storedMoser (B.Y μ.1 μ.2) j false '' B.D.chart j) :
    ∀ᶠ ν : H1PassiveParameterV1 k in 𝓝 μ, w ∈ storedMoser (B.Y ν.1 ν.2) j false '' B.D.chart j := by
  let E := H1PassiveParameterV1 k
  let M := fun (b : Bool) (x : E × P9Pt) => storedMoser (B.Y x.1.1 x.1.2) j b x.2
  let f := fun (b : Bool) (x : E × P9Pt) => (x.1, M b x)
  obtain ⟨y,hy,rfl⟩ := hw
  obtain ⟨hn, hBuf, _, _, _, hAnal, _, _, hAll⟩ := hL
  obtain ⟨_,_,_,hOpen,_,hDom,_,_,_,_,hCore⟩ := hBuf
  have hPres (ν : E) (hν : ν ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc) (x : P9Pt)
      (hx : x ∈ B.D.chart j) :
      M true (f false (ν,x)) = x ∧
      ∀ d, M false (ν,x) ∈ B.D.core (.moser j true d) := by
    obtain ⟨_,_,h⟩ := (hAll _ hν.1 _ (ball_subset_closedBall hν.2)).2.1
    exact ⟨(h j x hx).2.2.1,(h j x hx).2.2.2.2.2.1⟩
  have hA (b : Bool) (x : P9Pt) (hx : ∀ d, x ∈ B.D.core (.moser j b d)) :
      AnalyticAt ℂ (f b) (μ,x) := by
    refine analyticAt_fst.prod (AnalyticAt.pi fun d => ?_)
    have hd := hAnal (.moser j b d)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser j b d))
        (fun p ε => B.Y p ε (.moser j b d)) at hd
    have hh : AnalyticAt ℂ (fun u : E × P9Pt => (u.1.1, u.1.2, u.2)) (μ,x) :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    exact (hd (μ.1,μ.2,x) ⟨hμ.1,ball_subset_closedBall hμ.2,
      (hCore (.moser j b d)).2.2.1 (hx d)⟩).comp_of_eq hh rfl
  have h1 := hA false y (fun d => hDom j d hy)
  have h2 := hA true _ (hPres μ hμ y hy).2
  have hleft : ∀ᶠ x : E × P9Pt in 𝓝 (μ,y), f true (f false x) = x :=
    eventually_of_mem (((hn.1.prod isOpen_ball).prod (hOpen j)).mem_nhds ⟨hμ,hy⟩)
      fun x hx => Prod.ext rfl (hPres x.1 hx.1 x.2 hx.2).1
  have hright := rayRight (f := f false) (g := f true) h1 h2 hleft
  have hj : Tendsto (fun ν : E => (ν,M false (μ,y))) (𝓝 μ) (𝓝 (f false (μ,y))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hy' : M true (f false (μ,y)) ∈ B.D.chart j := by rw [(hPres μ hμ y hy).1]; exact hy
  have hcont : ContinuousAt (M true) (f false (μ,y)) := h2.continuousAt.snd
  filter_upwards [hj.eventually hright, (hcont.tendsto.comp hj).eventually
    ((hOpen j).eventually_mem hy')] with ν hν hf
  exact ⟨_,hf,congrArg Prod.snd hν⟩

private theorem rayCenter {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hEst : T_4_2_hit_estimates) (hW : IsCartanGenerationWitness P a W)
    (hL : IsLaunchAnalyticNormalization P a W B)
    {μ : H1PassiveParameterV1 k} (hμ : μ ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc)
    {i j : K5Chart} {z : P9Pt} (hs : ModelSkyIn B.D z) (hz : z ∈ (B.ray μ.1 μ.2).2.1 i j) :
    ∀ᶠ ν : H1PassiveParameterV1 k in 𝓝 μ, z ∈ (B.ray ν.1 ν.2).2.1 i j := by
  let E := H1PassiveParameterV1 k
  let A := B.nearby ×ˢ ball (0 : ℂ) B.Tc
  let w := generationFlatToPhysical z
  have hw0 : hitBase (P.physicalChart i) w = 0 := by
    funext p
    obtain ⟨a,b,c⟩ := hs.1
    simp [w,hitBase,generationFlatToPhysical,a,b,c]
  have hCart (ν : E) (hν : ν ∈ A) : ν ∈ a.base ×ˢ closedBall (0 : ℂ) W.Tb :=
    ⟨hL.1.2.2 hν.1,ball_subset_closedBall (ball_subset_ball hL.2.2.2.1.le hν.2)⟩
  have he (ν : E) (hν : ν ∈ A) :
      z ∈ (B.ray ν.1 ν.2).2.1 i j ↔ z ∈ B.D.chart i ∧ w ∈ (W.ray ν.1 ν.2).2.1 i j ∧
        (W.ray ν.1 ν.2).2.2.1 i j w ∈ storedMoser (B.Y ν.1 ν.2) j false '' B.D.chart j := by
    obtain ⟨_,_,_,_,hG,_,hc,_,_,_,_,_,_,_,hCon⟩ :=
      hL.2.2.2.2.2.2.2.2 _ hν.1 _ (ball_subset_closedBall hν.2)
    rw [hCon i j]
    change (z ∈ B.D.chart i ∧ _) ↔ _
    refine and_congr_right fun hi => ?_
    have hU : z ∈ (B.ray ν.1 ν.2).1 i := by rw [hG.1]; exact hi
    rw [(hc.2.2.2.2.2.1 i z hU hs).1]
  obtain ⟨hiz, hw,himg⟩ := (he μ hμ).mp hz
  filter_upwards [((hL.1.1.prod isOpen_ball).eventually_mem hμ), rayMoserImage hL hμ j _ himg] with ν hν hy
  obtain ⟨hm,hEq⟩ := rayFixed hEst hW (hCart μ hμ) (hCart ν hν) i j w hw0 hw
  exact (he ν hν).mpr ⟨hiz,hm,by rw [hEq]; exact hy⟩

-- An analytic chart expression with its image in the target chart
-- extends along a ball by the closed-graph condition in IsHoloAtlas.
private theorem rayConnected
    {U : K5Chart → Set P9Pt} {O : K5Chart → K5Chart → Set P9Pt} {φ : K5Chart → K5Chart → P9Pt → P9Pt}
    (hAtlas : IsHoloAtlas 5 U O φ) (i j : K5Chart) (D : Set P9Pt) (F : P9Pt → P9Pt)
    (hDo : IsOpen D) (hD : IsPreconnected D) (hSrc : D ⊆ U i) (hTgt : MapsTo F D (U j))
    (hCont : ∀ y ∈ D, ContinuousAt F y) (hEq : EqOn (φ i j) F (O i j))
    (hSome : (D ∩ O i j).Nonempty) : D ⊆ O i j := by
  have hAll : D ⊆ D ∩ O i j := by
    obtain ⟨o, ho⟩ := hSome
    refine hD.subset_of_closure_inter_subset (hDo.inter (hAtlas.2.1 i j).1) ⟨o, ho.1, ho⟩ ?_
    rintro y ⟨hcl, hy⟩
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hcl
    have hg : Tendsto (fun m => φ i j (s m)) atTop (𝓝 (F y)) := by
      rw [show (fun m => φ i j (s m)) = (fun m => F (s m)) from funext fun m => hEq (hs m).2]
      exact (hCont y hy).tendsto.comp ht
    exact ⟨hy, (hAtlas.2.2.2.2.2.2.2 i j y (hSrc hy) (F y) (hTgt hy)
      ⟨s, fun m => (hs m).2, ht, hg⟩).1⟩
  exact fun _ hy => (hAll hy).2

-- Read the actual coordinate and the actual multiplier on the ray
-- overlap. Analyticity here is in the full parameter and chart point.
private theorem rayRead {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (i j : K5Chart) (μ : H1PassiveParameterV1 k) (y : P9Pt)
    (hp : μ.1 ∈ B.nearby) (ht : μ.2 ∈ closedBall (0 : ℂ) B.Tc)
    (hy : y ∈ (B.ray μ.1 μ.2).2.1 i j) :
    let F := fun (i j : K5Chart) (ν : H1PassiveParameterV1 k) => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun (ν : H1PassiveParameterV1 k) => B.Y ν.1 ν.2 (.multiplier i j false)
    AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => F i j x.1 x.2) (μ,y) ∧
      AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (μ,y) ∧
      c μ y ≠ 0 ∧ F i j μ y ∈ (B.ray μ.1 μ.2).2.1 j i ∧
      F j i μ (F i j μ y) = y ∧
      ∀ v : P9Pt, p81ContactForm (F i j μ y) (fderiv ℂ (F i j μ) y v) =
        c μ y * p81ContactForm y v := by
  intro F c
  obtain ⟨hLaunch, _, _, _, _, _, _, _, hCoc⟩ := hB
  obtain ⟨_, hBuffer, _, _, _, hStored, _, _, hNormalize⟩ := hLaunch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hBuffer
  obtain ⟨_, _, hChart, _, hGeom, _, _, _, hRay, _⟩ := hNormalize μ.1 hp μ.2 ht
  have hBack := (hCoc.2.2.2.2.1 μ.1 hp μ.2 ht).2.1 i j y hy
  have hAt := hGeom.2.2.2.2.2.2.2.1
  have hRead := hGeom.2.2.2.2.2.2.2.2.2
  have hSwap : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt =>
      (x.1.1, x.1.2, x.2)) (μ,y) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  refine ⟨?_, ?_, left_ne_zero_of_mul_eq_one (hRead i j y hy).2.2.1,
    hBack.1, hBack.2.1, ?_⟩
  · refine AnalyticAt.pi fun d => ?_
    have h := hStored (.contact i j d)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.contact i j d))
      (fun p ε => B.Y p ε (.contact i j d)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.contact i j d)).2.2.1
      ((hGeom.2.1 i j d hy).1)⟩).comp_of_eq hSwap rfl
  · have h := hStored (.multiplier i j false)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.multiplier i j false))
      (fun p ε => B.Y p ε (.multiplier i j false)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.multiplier i j false)).2.2.1
      (hGeom.2.2.2.1 i j false hy)⟩).comp_of_eq hSwap rfl
  · intro v
    let S := B.ray μ.1 μ.2
    have hC := hRay.1.1.2.1.2.2.2.2 i j y hy v
    have hMap := hAt.2.2.2.2.1 i j hy
    have he : S.2.2.1 i j =ᶠ[𝓝 y] F i j μ :=
      eventually_of_mem ((hAt.2.1 i j).1.mem_nhds hy) (fun z hz => (hRead i j z hz).1)
    rw [hChart.1 i y ((hAt.2.1 i j).2 hy), hChart.1 j _ ((hAt.2.1 j i).2 hMap),
      (hRead i j y hy).1, (hRead i j y hy).2.1, he.fderiv_eq] at hC
    exact hC


theorem S_9_12_generated_ray_germ_v1_v1 (hEst : T_4_2_hit_estimates) :
    T_9_12_generated_ray_germ_v1 := by
  intro k P a W B ℓ ℓMax K Cc hW hB μ hμ i j z hs hz E F c
  let A := B.nearby ×ˢ ball (0 : ℂ) B.Tc
  let f := fun (i j : K5Chart) (x : E × P9Pt) => (x.1,F i j x.1 x.2)
  have hG (ν : E) (hν : ν ∈ A) : IsStoredRayGeometry B.D (B.Y ν.1 ν.2) (B.ray ν.1 ν.2) :=
    (hB.1.2.2.2.2.2.2.2.2 _ hν.1 _ (ball_subset_closedBall hν.2)).2.2.2.2.1
  have hU := hG μ hμ
  have hAt := hU.2.2.2.2.2.2.2.1
  have hOpen := hB.1.2.1.2.2.2.1
  have hAo : IsOpen A := hB.1.1.1.prod isOpen_ball
  have hsrc : z ∈ B.D.chart i := by rw [← hU.1]; exact (hAt.2.1 i j).2 hz
  obtain ⟨han,_,_,hrev,_⟩ := rayRead hB i j μ z hμ.1 (ball_subset_closedBall hμ.2) hz
  have htar : F i j μ z ∈ B.D.chart j := by rw [← hU.1]; exact (hAt.2.1 j i).2 hrev
  have hret := rayCenter hEst hW hB.1 hμ hs hz
  have hGerm : ∀ᶠ x : E × P9Pt in 𝓝 (μ,z), x.1 ∈ A ∧ x.2 ∈ B.D.chart i ∧
      F i j x.1 x.2 ∈ B.D.chart j ∧ AnalyticAt ℂ (fun p : E × P9Pt => F i j p.1 p.2) x :=
    ((hAo.prod (hOpen i)).eventually_mem (show (μ,z) ∈ A ×ˢ B.D.chart i from ⟨hμ,hsrc⟩)).and
      (han.continuousAt.eventually ((hOpen j).eventually_mem htar) |>.and han.eventually_analyticAt)
      |>.mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  obtain ⟨s,hsm,t,htm,hst⟩ := mem_nhds_prod_iff.mp hGerm
  obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.mp htm
  have hReal : ∀ᶠ x : E × P9Pt in 𝓝 (μ,z),
      x.1 ∈ A ∧ x.2 ∈ (B.ray x.1.1 x.1.2).2.1 i j := by
    filter_upwards [prod_mem_nhds (inter_mem hsm hret) (ball_mem_nhds z hr)] with x hx
    have hm := (hst (show x ∈ s ×ˢ t from ⟨hx.1.1,hrt hx.2⟩)).1
    have geom := hG x.1 hm
    have hh (y : P9Pt) (hy : y ∈ ball z r) :=
      hst (show (x.1,y) ∈ s ×ˢ t from ⟨hx.1.1,hrt hy⟩)
    refine ⟨hm,rayConnected geom.2.2.2.2.2.2.2.1 i j (ball z r) (F i j x.1)
      isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ ?_
      (fun y hy => (geom.2.2.2.2.2.2.2.2.2 i j y hy).1)
      ⟨z, mem_ball_self hr, hx.1.2⟩ hx.2⟩
    · intro y hy
      rw [geom.1]
      exact (hh y hy).2.1
    · intro y hy
      rw [geom.1]
      exact (hh y hy).2.2.1
    · intro y hy
      exact ((hh y hy).2.2.2.comp (f := fun y : P9Pt => (x.1,y))
        (analyticAt_const.prod analyticAt_id)).continuousAt
  constructor
  · filter_upwards [hReal] with x h
    have hR := ((hG x.1 h.1).2.2.2.2.2.2.2.2.2 i j x.2 h.2)
    exact ⟨h.2,hR.1,hR.2.1,rayRead hB i j x.1 x.2 h.1.1 (ball_subset_closedBall h.1.2) h.2⟩
  have hF : AnalyticAt ℂ (f i j) (μ,z) := analyticAt_fst.prod han
  have hI : AnalyticAt ℂ (f j i) (f i j (μ,z)) :=
    analyticAt_fst.prod (rayRead hB j i μ _ hμ.1 (ball_subset_closedBall hμ.2) hrev).1
  have hl : ∀ᶠ x in 𝓝 (μ,z), f j i (f i j x) = x := by
    filter_upwards [hReal] with x h
    exact Prod.ext rfl (rayRead hB i j x.1 x.2 h.1.1 (ball_subset_closedBall h.1.2) h.2).2.2.2.2.1
  have hInv : f j i (f i j (μ,z)) = (μ,z) := hl.self_of_nhds
  have hBack := hI.continuousAt.eventually (show ∀ᶠ x in 𝓝 (f j i (f i j (μ,z))),
      x.1 ∈ A ∧ x.2 ∈ (B.ray x.1.1 x.1.2).2.1 i j from hInv.symm ▸ hReal)
  filter_upwards [rayRight hF hI hl,hBack] with x hR h
  have he : F i j x.1 (F j i x.1 x.2) = x.2 := congrArg Prod.snd hR
  have hm := (rayRead hB i j x.1 (F j i x.1 x.2) h.1.1 (ball_subset_closedBall h.1.2) h.2).2.2.2.1
  have hx : x.2 ∈ (B.ray x.1.1 x.1.2).2.1 j i := he ▸ hm
  exact ⟨hx,(rayRead hB j i x.1 x.2 h.1.1 (ball_subset_closedBall h.1.2) hx).1,he⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
