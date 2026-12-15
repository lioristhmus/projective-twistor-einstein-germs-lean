module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_traced_normalized_ray_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_physical_ray_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_on
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology
variable {ι : Type} {k : ℕ}

private lemma v5norm_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma v5norm_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {j : ι}
    (hs : AtlasSame O φ p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := v5norm_atlasSame_symm hA hs
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (hqp.2.symm ▸ hj)
  exact ⟨hm, hc.symm.trans (by simp only [atlasCoord, hqp.2])⟩

private abbrev rAtlas (S : RayTuple ι) :=
  IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S)
private theorem rOverlap {S : RayTuple ι} (h : rAtlas S)
    {q : ι × R4Y} {i j} (hi : AtlasInChart (r4O S) q i) (hj : AtlasInChart (r4O S) q j) :
    atlasCoord (r4Phi S) q i ∈ r4O S i j ∧
    r4Phi S i j (atlasCoord (r4Phi S) q i) = atlasCoord (r4Phi S) q j := by
  obtain ⟨_,_,_,_,map,inv,tri,_⟩ := h
  have m := map _ _ hi
  have e := inv _ _ _ hi
  have l := tri i q.1 j _ m (by rw [e]; exact hj)
  rw [e] at l
  exact ⟨l.1,l.2.symm⟩

private theorem v5norm_atlas {l : ℂ} {U : RayTuple K5Chart} (ho : IsRayObjectT l U) :
    rAtlas U := by
  rcases U with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  change IsRayObject l U O φ α c Q G H I Y T at ho
  exact ho.1.1.1

/-- A joint local left inverse forces a square total map to be open at the
point. This is applied with the parameter as its first component. -/
private theorem v5norm_open {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {f g : X → X} {x : X}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x))
    (hleft : g ∘ f =ᶠ[𝓝 x] id) : map f (𝓝 x) = 𝓝 (f x) := by
  let : CompleteSpace X := FiniteDimensional.complete ℂ X
  let L := fderiv ℂ f x
  have hComp := hg.differentiableAt.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt
  have hId := (hComp.congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id x)
  have hAct (v : X) : fderiv ℂ g (f x) (L v) = v :=
    congrArg (fun B : X →L[ℂ] X => B v) hId
  have hInj : Function.Injective L := fun u v h =>
    (hAct u).symm.trans ((congrArg (fderiv ℂ g (f x)) h).trans (hAct v))
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hInj
  exact hf.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hSurj)

private theorem v5norm_sight {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {A S : RayTuple K5Chart}
    (hat : rAtlas A)
    (hM : IsPrescribedMoser P (generationRayForms A) D Y)
    (hN : IsLaunchChartNormalization P D Y A S)
    (hG : IsStoredRayGeometry D Y S)
    (hP : IsPushedForwardSkies D Y A S) (hO : IsConjugateNormalizedOverlaps D Y A S)
    (x : MPt) (hx : x ∈ ball (0 : MPt) D.pointRadius) (a b : Bool) (u : R4Z) (i : K5Chart) :
    let y := storedEval Y true x
    let z : R4Z := (-u.1,-u.2)
    let t := r4Coord A y (!a) (!b) z i
    let w := r4Coord S x a b u i
    (r4Sees S x a b u i ↔
      r4Sees A y (!a) (!b) z i ∧ t ∈ storedMoser Y i false '' D.chart i) ∧
    (r4Sees S x a b u i → w = storedMoser Y i true t ∧
      storedMoser Y i false w = t ∧ w ∈ r4U S i ∧ r4Alpha S i w = k5AlphaCLM w) := by
  intro y z t w
  obtain ⟨_,_,hmm⟩ := hM
  rcases A with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,Y₀,T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y',T⟩
  obtain ⟨hu,_,_,_,_,_,_,hat',_⟩ := hG
  obtain ⟨hα,hφ,_⟩ := hN
  let old := Q₀ y (!a) (!b) z
  let new := Q x a b u
  obtain ⟨j,v,hv,hj,he,hs⟩ := hP x hx a b u
  have em : atlasCoord φ₀ old j = storedMoser Y j false v := he
  have hOld : storedMoser Y j false v ∈ O₀ j i ↔ AtlasInChart O₀ old i := by
    rw [← em]
    exact ⟨fun h => (hat.2.2.2.2.2.2.1 _ j i _ hj h).1,
      fun h => (rOverlap hat hj h).1⟩
  have hφ₀ (h : AtlasInChart O₀ old i) : φ₀ j i (storedMoser Y j false v) = t := by
    rw [← em]; exact (rOverlap hat hj h).2
  have hNew : AtlasInChart O new i ↔ v ∈ O j i :=
    ⟨fun h => (v5norm_atlasInChart_of_same hat' hs h).1, fun h =>
      (v5norm_atlasInChart_of_same hat' (v5norm_atlasSame_symm hat' hs) h).1⟩
  have hiff : AtlasInChart O new i ↔ AtlasInChart O₀ old i ∧
      t ∈ storedMoser Y i false '' D.chart i := by
    rw [hNew,hO j i]
    constructor
    · rintro ⟨_,h,h'⟩
      exact ⟨hOld.mp h, (hφ₀ (hOld.mp h)) ▸ h'⟩
    · rintro ⟨h,h'⟩
      exact ⟨hv,hOld.mpr h,(hφ₀ h).symm ▸ h'⟩
  refine ⟨hiff,fun h => ?_⟩
  obtain ⟨hv₀,u',hu',eu⟩ := hiff.mp h
  have hw : w = storedMoser Y i true t := by
    have e : φ j i v = w := (v5norm_atlasInChart_of_same hat' hs h).2
    exact e.symm.trans ((hφ j i v (hNew.mp h)).2.2.1.trans
      (congrArg (storedMoser Y i true) (hφ₀ hv₀)))
  have ew : w = u' := hw.trans (by rw [← eu]; exact (hmm _ _ hu').2.2.1)
  have hwU : w ∈ U i := by rw [hu,ew]; exact hu'
  exact ⟨hw,by rw [ew]; exact eu,hwU,hα _ _ hwU⟩

private theorem v5norm_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (GenerationParam k)} {T : ℝ} {V : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} {p : GenerationParam k} {x : E}
    (h : componentAnalyticOn U T V Z) (hp : p ∈ U)
    (h1 : (1 : ℂ) ∈ closedBall 0 T) (hx : x ∈ V) :
    AnalyticAt ℂ (fun q : GenerationParam k × E => Z q.1 1 q.2) (p,x) :=
  (h (p,1,x) ⟨hp,h1,hx⟩).comp_of_eq (analyticAt_fst.prod
    (analyticAt_const.prod analyticAt_snd)) rfl

private theorem v5norm_moser {B : AnalyticGenerationNormalization k}
    (hopen : IsOpen B.nearby) (dom : HasCommonSkyBuffer B.D)
    (h1 : (1 : ℂ) ∈ closedBall 0 B.Tc)
    (hreg : ∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s)
    (P : GenerationPresentation) (A : GenerationParam k → RayTuple K5Chart)
    (hM : ∀ p ∈ B.nearby, IsPrescribedMoser P (generationRayForms (A p)) B.D (B.Y p 1))
    {p : GenerationParam k} (hp : p ∈ B.nearby) {i : K5Chart} {u : P9Pt}
    (hu : u ∈ storedMoser (B.Y p 1) i false '' B.D.chart i) :
    (∀ᶠ t : GenerationParam k × P9Pt in 𝓝 (p,u),
      t.2 ∈ storedMoser (B.Y t.1 1) i false '' B.D.chart i) ∧
    AnalyticAt ℂ (fun t : GenerationParam k × P9Pt =>
      storedMoser (B.Y t.1 1) i true t.2) (p,u) := by
  obtain ⟨_,_,_,hchart,_,hcore,_,_,_,_,hcp⟩ := dom
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨_,_,hm⟩ := hM p hp
  let X := GenerationParam k × P9Pt
  let f := fun q : X => (q.1, storedMoser (B.Y q.1 1) i false q.2)
  let g := fun q : X => (q.1, storedMoser (B.Y q.1 1) i true q.2)
  have hF : AnalyticAt ℂ f (p,w) :=
    analyticAt_fst.prod (AnalyticAt.pi fun s => v5norm_slice (E := P9Pt)
      (Z := fun q ε => B.Y q ε (.moser i false s)) (V := B.D.parent (.moser i false s))
      (hreg (.moser i false s)) hp h1 ((hcp _).2.2.1 (hcore _ _ hw)))
  have hI : AnalyticAt ℂ (fun t : X => storedMoser (B.Y t.1 1) i true t.2) (f (p,w)) :=
    AnalyticAt.pi fun s => v5norm_slice (E := P9Pt)
      (Z := fun q ε => B.Y q ε (.moser i true s)) (V := B.D.parent (.moser i true s))
      (hreg (.moser i true s)) hp h1 ((hcp _).2.2.1 ((hm i w hw).2.2.2.2.2.1 s))
  have hnear : ∀ᶠ q : X in 𝓝 (p,w), q.1 ∈ B.nearby ∧ q.2 ∈ B.D.chart i :=
    (hopen.prod (hchart i)).mem_nhds ⟨hp,hw⟩
  have hgf : g ∘ f =ᶠ[𝓝 (p,w)] id := by
    filter_upwards [hnear] with q hq
    obtain ⟨_,_,hm'⟩ := hM q.1 hq.1
    exact Prod.ext rfl (hm' i q.2 hq.2).2.2.1
  refine ⟨?_,hI⟩
  have hmap := v5norm_open hF (g := g) (analyticAt_fst.prod hI) hgf
  change ∀ᶠ q : X in 𝓝 (f (p,w)), q.2 ∈ storedMoser (B.Y q.1 1) i false '' B.D.chart i
  rw [← hmap, eventually_map]
  exact hnear.mono fun q hq => ⟨q.2,hq.2,rfl⟩

private theorem v5norm_read {A S : RayTuple K5Chart} {Y : StoredRayTuple ℂ}
    (h : S = normalizedTractorCompletion Y A S)
    (i : K5Chart) {w v : P9Pt} (e : storedMoser Y i false w = v) :
    (∀ j, r4G S i j w = r4G A i j v) ∧
    r4H S i w = r4H A i v ∧ r4I S i w = r4I A i v ∧
    r4Y S i w = r4Y A i v ∧ r4T S i w = r4T A i v := by
  subst v
  rcases A with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact ⟨fun j => congrArg (fun s => r4G s i j w) h,
    congrArg (fun s => r4H s i w) h,congrArg (fun s => r4I s i w) h,
    congrArg (fun s => r4Y s i w) h,congrArg (fun s => r4T s i w) h⟩

private theorem v5norm_center {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (h : IsActualCentralStorage D Y S) :
    storedEval Y true 0 = 0 := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact h.2.1

set_option maxHeartbeats 400000 in
/-- First transport the actual moving sky through the inverse evaluation.
Openness of each total Moser map then permits chartwise pullback of the
traced completion, including the charts crossing a representative switch. -/
theorem S_6_2_traced_normalized_ray_family_v5_v1
    (hPhys : T_6_2_physical_ray_family_v5)
    (hSky : T_6_3_to7_launch_finite_sky_labels_on)
    (hFlat : T_6_3_analytic_at_generation_flat_model_form) :
    T_6_2_traced_normalized_ray_family_v5 := by
  intro k P a Tb Tin W B ha hL hW hB hTr S
  let A := fun q => W.ray q 1
  let Y := fun q => B.Y q 1
  let e := fun q : R4Base k => storedEval (Y q.1) true q.2
  have hA : IsIndependentRayFamilyV4 a.base a.label A := hPhys ha hL hW
  have hWit := hW.2.2.2.2.1
  obtain ⟨⟨hop,_,hsub⟩,dom,hTc,_,_,hreg,_,_,hamp⟩ := hB
  obtain ⟨_,_,_,htr⟩ := hTr
  have h1 : (1 : ℂ) ∈ closedBall 0 B.Tc := by
    rw [mem_closedBall, dist_zero_right, norm_one]; exact hTc.le
  have hw1 : (1 : ℂ) ∈ closedBall 0 W.Tb := by
    rw [mem_closedBall, dist_zero_right, norm_one]; exact hWit.1.le
  have hp1 := fun p hp => hamp p hp 1 h1
  have hobj : ∀ p ∈ B.nearby, IsRayObjectT (a.label p) (S p) := by
    intro p hp
    simpa only [one_mul] using (hp1 p hp).2.2.2.2.2.2.2.2.1
  have hregE (p : GenerationParam k) (hp : p ∈ B.nearby) :
      AnalyticAt ℂ e (p,0) ∧ e (p,0) = 0 := by
    obtain ⟨hpt,_,_,_,_,_,_,hball,_,_,hcp⟩ := dom
    refine ⟨AnalyticAt.pi fun s => ?_,v5norm_center (hp1 p hp).2.2.2.2.2.2.1⟩
    exact v5norm_slice (E := MPt) (Z := fun q ε => B.Y q ε (.evaluation true s))
      (V := B.D.parent (.evaluation true s)) (hreg (.evaluation true s)) hp h1
      ((hcp _).2.2.1 ((hball 0 (mem_ball_self hpt)).1 true s))
  have hcompat (p : GenerationParam k) (hp : p ∈ B.nearby) :
      ∀ᶠ t : R4Base k in 𝓝 (p,0),
        IsSkyChartCompatible (r4O (S t.1)) (r4Phi (S t.1)) (r4Q (S t.1) t.2) := by
    have hR := (hWit.2.2.2.2.2 p (hsub hp) 1 hw1).2.2.2.1.1
    have hz : ‖e (p,0)‖ < W.chartRadius / 5 := by
      rw [(hregE p hp).2,norm_zero]; exact div_pos hR (by norm_num)
    have hsmall := (hregE p hp).1.continuousAt.tendsto.norm.eventually (eventually_lt_nhds hz)
    have hdom : ∀ᶠ t : R4Base k in 𝓝 (p,0), t.1 ∈ B.nearby ∧
        t.2 ∈ ball (0 : MPt) B.D.pointRadius :=
      (hop.prod isOpen_ball).mem_nhds ⟨hp,mem_ball_self dom.1⟩
    filter_upwards [hdom,hsmall] with t ht hs
    obtain ⟨_,hM,hN,_,hG,_,_,_,_,_,_,_,_,hP,hO⟩ := hp1 t.1 ht.1
    obtain ⟨_,_,_,hD,_,hφ,heq,_⟩ := hWit.2.2.2.2.2 t.1 (hsub ht.1) 1 hw1
    rw [heq] at hM hN hP hO
    have H := hSky hD hφ hM hN hG hP hO
    change IsSkyChartCompatible (r4O (B.ray t.1 1)) (r4Phi (B.ray t.1 1)) (r4Q (B.ray t.1 1) t.2)
    rcases hr : B.ray t.1 1 with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    rw [hr] at H
    exact (H t.2 ht.2 hs).1
  have hiFam (p : GenerationParam k) (hp : p ∈ B.nearby) :
      IsRayIncidenceFamilyAtV4 S p := by
    refine ⟨hcompat p hp,?_⟩
    intro a₁ b z i hi
    let z' : R4Z := (-z.1,-z.2)
    let t₀ : R4Base k × R4Z := ((p,0),z)
    let u : R4Base k × R4Z → R4Base k × R4Z := fun t =>
      ((t.1.1,e t.1),-t.2.1,-t.2.2)
    let c := r4Chart A (!a₁) (!b) i
    let w := r4Chart S a₁ b i
    have eu : u t₀ = ((p,0),z') := Prod.ext (Prod.ext rfl (hregE p hp).2) rfl
    have tp : AnalyticAt ℂ (fun t : R4Base k × R4Z => t.1.1) t₀ :=
      (analyticAt_fst (p := t₀.1)).comp (analyticAt_fst (p := t₀))
    have hu : AnalyticAt ℂ u t₀ :=
      (tp.prod ((hregE p hp).1.comp_of_eq (analyticAt_fst (p := t₀)) rfl)).prod
        (((analyticAt_fst (p := z)).comp (analyticAt_snd (p := t₀))).neg.prod
          ((analyticAt_snd (p := z)).comp (analyticAt_snd (p := t₀))).neg)
    have hd : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀, t.1.1 ∈ B.nearby ∧
        t.1.2 ∈ ball (0 : MPt) B.D.pointRadius :=
      (continuous_fst.tendsto t₀).eventually
        (show ∀ᶠ q : R4Base k in 𝓝 t₀.1, q.1 ∈ B.nearby ∧ q.2 ∈ ball (0 : MPt) B.D.pointRadius
          from (hop.prod isOpen_ball).mem_nhds ⟨hp,mem_ball_self dom.1⟩)
    have sight := fun (q : GenerationParam k) (hq : q ∈ B.nearby) =>
      v5norm_sight (v5norm_atlas (hA.2.2.1 q (hsub hq))) (hp1 q hq).2.1 (hp1 q hq).2.2.1
        (hp1 q hq).2.2.2.2.1 (hp1 q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hp1 q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have sight0 := sight p hp 0 (mem_ball_self dom.1) a₁ b z
    have ha0 (j : K5Chart) (hj : r4Sees (S p) 0 a₁ b z j) :
        r4Sees (A p) 0 (!a₁) (!b) z' j := by
      have h : r4Sees (A p) (e (p,0)) (!a₁) (!b) z' j := ((sight0 j).1.mp hj).1
      rwa [(hregE p hp).2] at h
    have hiA := (hA.2.2.2 p (hsub hp)).2 (!a₁) (!b) z' i (ha0 i hi)
    have hc : AnalyticAt ℂ (fun t => c (u t)) t₀ := hiA.2.1.comp_of_eq hu eu
    have himg : c (u t₀) ∈ storedMoser (Y p) i false '' B.D.chart i :=
      ((sight0 i).1.mp hi).2
    have hmi := v5norm_moser hop dom h1 hreg P A (fun q hq => (hp1 q hq).2.1) hp himg
    have hv : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀,
        r4Sees (A t.1.1) (e t.1) (!a₁) (!b) (-t.2.1,-t.2.2) i :=
      by
        have h₀ := hiA.1
        rw [← eu] at h₀
        exact hu.continuousAt.eventually h₀
    have he : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀,
        r4Sees (S t.1.1) t.1.2 a₁ b t.2 i ∧
        w t = storedMoser (Y t.1.1) i true (c (u t)) ∧
        storedMoser (Y t.1.1) i false (w t) = c (u t) := by
      filter_upwards [hd,hv,(tp.prod hc).continuousAt.eventually hmi.1] with t ht hv' hm
      have h := sight _ ht.1 _ ht.2 a₁ b t.2 i
      have hh := h.1.mpr ⟨hv',hm⟩
      exact ⟨hh,(h.2 hh).1,(h.2 hh).2.1⟩
    have hn : AnalyticAt ℂ w t₀ :=
      (hmi.2.comp_of_eq (tp.prod hc) rfl).congr (he.mono fun _ h => h.2.1.symm)
    have hread := (hd.and he).mono fun t h =>
      v5norm_read (htr t.1.1 h.1.1 1 h1).1 i h.2.2.2
    obtain ⟨_,_,hG,hH,hI,hY,hT⟩ := hiA
    refine ⟨he.mono fun _ h => h.1,hn,?_,?_,?_,?_,?_⟩
    · intro j hj l m
      refine ((hG j (ha0 j hj) l m).comp_of_eq hu eu).congr ?_
      filter_upwards [hread] with t hr
      exact congrArg (fun M : R4Mat => M l m) (hr.1 j).symm
    · intro l m
      refine ((hH l m).comp_of_eq hu eu).congr ?_
      filter_upwards [hread] with t hr
      exact congrArg (fun M : R4Mat => M l m) hr.2.1.symm
    · exact (hI.comp_of_eq hu eu).congr (hread.mono fun _ h => h.2.2.1.symm)
    · exact (hY.comp_of_eq hu eu).congr (hread.mono fun _ h => h.2.2.2.1.symm)
    · exact (hT.comp_of_eq hu eu).congr (hread.mono fun _ h => h.2.2.2.2.symm)
  refine ⟨⟨hop,fun q hq => hL q (hsub hq),hobj,hiFam⟩,?_⟩
  intro p hp b c z i hi
  have h := (hiFam p hp).2 b c z i hi
  refine ((hFlat _).comp h.2.1).congr ?_
  have hd : ∀ᶠ t : R4Base k × R4Z in 𝓝 ((p,0),z), t.1.1 ∈ B.nearby ∧
      t.1.2 ∈ ball (0 : MPt) B.D.pointRadius :=
    (continuous_fst.tendsto (((p,0),z) : R4Base k × R4Z)).eventually
      (show ∀ᶠ q : R4Base k in 𝓝 (p,0), q.1 ∈ B.nearby ∧ q.2 ∈ ball (0 : MPt) B.D.pointRadius
        from (hop.prod isOpen_ball).mem_nhds ⟨hp,mem_ball_self dom.1⟩)
  filter_upwards [hd,h.1] with t ht hti
  obtain ⟨_,hM,hN,_,hG,_,_,_,_,_,_,_,_,hP,hO⟩ := hp1 t.1.1 ht.1
  exact ((v5norm_sight (v5norm_atlas (hA.2.2.1 _ (hsub ht.1))) hM hN hG hP hO
    _ ht.2 b c t.2 i).2 hti).2.2.2.symm

end ProjectiveTwistorEinsteinGerms.Cards
