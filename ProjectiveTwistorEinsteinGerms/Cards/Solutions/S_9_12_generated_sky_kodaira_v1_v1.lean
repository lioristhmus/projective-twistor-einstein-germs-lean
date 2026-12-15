module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_sky_kodaira_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

private theorem mskBack {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem mskJoin {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

/-- Change from the chart supplied by the pushforward to the actual
affine chart. Only inclusion of the affine overlaps is needed. -/
private theorem mskLift
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S₀ S : RayTuple K5Chart} {Λ : ℂ} {C : CalibratedAffineTuple K5Chart}
    (hR₀ : IsRayObjectT Λ S₀) (hR : IsRayObjectT Λ S)
    (hPush : IsPushedForwardSkies D Y S₀ S)
    (hOverlap : IsConjugateNormalizedOverlaps D Y S₀ S)
    (hN : IsLaunchChartNormalization P D Y S₀ S)
    (hM : ∀ i, ∀ z ∈ D.chart i, storedMoser Y i true (storedMoser Y i false z) = z)
    (hSub : ∀ i j, C.O i j ⊆ S.2.1 i j)
    (hRet : HasH5StoredSkyRestriction C S) (hD : 0 < D.pointRadius) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (q : ℂ × ℂ) (l : K5Chart),
      AtlasInChart C.O (C.Q x a b q) l →
      let y := atlasCoord C.phi (C.Q x a b q) l
      y ∈ D.chart l ∧ C.alpha l y = k5AlphaCLM y ∧
      AtlasSame S₀.2.1 S₀.2.2.1 (S₀.2.2.2.2.2.1 (storedEval Y true x)
        (!a) (!b) (-q.1,-q.2)) (l,storedMoser Y l false y) := by
  rcases S₀ with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,X₀,T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,X,T⟩
  have hA₀ : IsHoloAtlas 5 U₀ O₀ φ₀ := hR₀.1.1.1
  have hA : IsHoloAtlas 5 U O φ := hR.1.1.1
  obtain ⟨hφ,hα,hQ⟩ := hRet
  filter_upwards [hQ,ball_mem_nhds (0 : MPt) hD] with x hx hxd
  intro a b q l hl
  let y := atlasCoord C.phi (C.Q x a b q) l
  have hy : AtlasSame O φ (C.Q x a b q) (l,y) := by
    refine ⟨hSub _ _ hl,?_⟩
    change atlasCoord φ (C.Q x a b q) l = atlasCoord C.phi (C.Q x a b q) l
    rw [hφ]
  obtain ⟨j,z,hz,hj,hval,hz'⟩ := hPush x hxd a b q
  let old := Q₀ (storedEval Y true x) (!a) (!b) (-q.1,-q.2)
  have hj' : AtlasSame O₀ φ₀ old (j,storedMoser Y j false z) := ⟨hj,hval⟩
  have hjl : AtlasSame O φ (j,z) (l,y) :=
    mskJoin hA (mskBack hA hz') (mskJoin hA (mskBack hA (hx a b q)) hy)
  have hjlm : z ∈ O j l := hjl.1
  have hyU : y ∈ U l := (hA.2.1 l j).2 (mskBack hA hjl).1
  have hw := hjlm
  rw [hOverlap j l] at hw
  obtain ⟨-,h0,v,hv,hv'⟩ := hw
  have hφz : φ j l z = y := hjl.2
  have hyv : y = v := by
    rw [← hφz,(hN.2.1 j l z hjlm).2.2.1,← hv',hM l v hv]
  have hsame : AtlasSame O₀ φ₀ (j,storedMoser Y j false z) (l,storedMoser Y l false y) := by
    refine ⟨h0,?_⟩
    change φ₀ j l (storedMoser Y j false z) = storedMoser Y l false y
    rw [hyv,hv']
  have hyD : y ∈ D.chart l := by rw [hyv]; exact hv
  refine ⟨hyD,?_,mskJoin hA₀ hj' hsame⟩
  rw [hα]
  exact hN.1 l y hyU

private theorem mskAnalytic {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Set (GenerationParam k)} {Tc : ℝ} {V : Set E}
    {f : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn I Tc V f)
    {p : GenerationParam k} {ε : ℂ} {z : E}
    (hp : p ∈ I) (hε : ε ∈ closedBall (0 : ℂ) Tc) (hz : z ∈ V) :
    AnalyticAt ℂ (f p ε) z := by
  let r := fun x : E => (p,ε,x)
  have ht : AnalyticAt ℂ r z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (h (r z) ⟨hp,hε,hz⟩).comp ht

private theorem mskZero {D : GenerationDomains} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    (h : IsActualCentralStorage D Y S) : storedEval Y true 0 = 0 := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,X,T⟩
  exact h.2.1

/-- Differentiate the lifted incidence with the launch angle fixed. -/
private theorem mskChain {C : CalibratedAffineTuple K5Chart} {l : K5Chart} {x : MPt}
    {a b : Bool} {q : ℂ × ℂ} {f : P9Pt → P9Pt} {E : MPt → MPt} {r : MPt → P9Pt}
    {α : P9Pt → P9Pt →L[ℂ] ℂ} {μ σ : ℂ}
    (hE : DifferentiableAt ℂ E x) (hr : DifferentiableAt ℂ r (E x))
    (hq : DifferentiableAt ℂ (fun t => atlasCoord C.phi (C.Q t a b q) l) x)
    (hf : DifferentiableAt ℂ f (atlasCoord C.phi (C.Q x a b q) l))
    (he : ∀ᶠ t in 𝓝 x, r (E t) = f (atlasCoord C.phi (C.Q t a b q) l))
    (hc : ∀ v, σ * α (f (atlasCoord C.phi (C.Q x a b q) l))
      (fderiv ℂ f (atlasCoord C.phi (C.Q x a b q) l) v) =
        μ * C.alpha l (atlasCoord C.phi (C.Q x a b q) l) v) :
    ∀ v, μ * skyKod C.phi C.alpha C.Q x v a b q l =
      σ * α (r (E x)) (fderiv ℂ r (E x) (fderiv ℂ E x v)) := by
  let s := fun t => atlasCoord C.phi (C.Q t a b q) l
  have h : r ∘ E =ᶠ[𝓝 x] f ∘ s := he
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hr hE,fderiv_comp x hf hq] at hd
  intro v
  have hv := DFunLike.congr_fun hd v
  change fderiv ℂ r (E x) (fderiv ℂ E x v) =
    fderiv ℂ f (s x) (fderiv ℂ s x v) at hv
  rw [hv,he.self_of_nhds]
  exact (hc _).symm

/-- Pull the actual physical Kodaira formula back through the two
stored maps, with no identification of the chosen comparison map. -/
theorem S_9_12_generated_sky_kodaira_v1_v1
    (hChart : T_4_3_sky_coord_chart) (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist) : T_9_12_generated_sky_kodaira_v1 := by
  intro k P a W B hW hB p hp ε hε C hC hSub hRet Y E S e F γ T R
  obtain ⟨hbase,hBuf,_,hTc,_,hAn,_,_,hAt⟩ := hB
  obtain ⟨hDp,_,_,_,_,hMosCore,_,hGraphCore,_,_,hCore⟩ := hBuf
  obtain ⟨-,hMos,hN,-,-,-,hCent,-,hR,-,-,-,-,hPush,hConj⟩ := hAt p hp ε hε
  have hWε := hW.2.2.2.2.2 p (hbase.2.2 hp) ε (closedBall_subset_closedBall hTc.le hε)
  obtain ⟨-,-,-,hFlow,-,hHit,hRay,-,hR₀,-⟩ := hWε
  obtain ⟨flow,field,hm⟩ := hMos
  have hLift := mskLift hR₀ hR hPush hConj hN (fun i z hz => (hm i z hz).2.2.1)
    hSub hRet hDp
  have hE : AnalyticAt ℂ E 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hPar := (hCore (.evaluation true j)).2.2.1
      ((hGraphCore 0 (mem_ball_self hDp)).1 true j)
    have hs : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation true j))
        (fun p ε => B.Y p ε (.evaluation true j)) := hAn (.evaluation true j)
    exact mskAnalytic hs hp hε hPar
  have hZ : E 0 = 0 := mskZero hCent
  have hEt : Tendsto E (𝓝 0) (𝓝 0) := by simpa only [hZ] using hE.continuousAt.tendsto
  refine ⟨hE,hZ,?_⟩
  have hMa (l : K5Chart) (y : P9Pt) (hy : y ∈ B.D.chart l) :
      AnalyticAt ℂ (storedMoser Y l false) y := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hPar := (hCore (.moser l false j)).2.2.1 (hMosCore l j hy)
    have hs : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser l false j))
        (fun p ε => B.Y p ε (.moser l false j)) := hAn (.moser l false j)
    exact mskAnalytic hs hp hε hPar
  let O₀ := fun i j => hitOverlap F γ T R (e i) (e j)
  let φ₀ := hitTransition F γ T R e
  let Q₀ := skyFamily F γ T R e
  let α₀ := hilbertForm (W.metric p ε) F e
  let c₀ := hitContactScale F γ T e φ₀
  have hInc : IsSkyIncidence (fun i => canonChart R (e i)) O₀ φ₀ α₀ c₀ Q₀ := by
    rw [hRay] at hR₀
    exact hR₀.1.1
  have hKod' := hKod _ _ _ _ _ _ _ R T _ e _ hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl hHit
  have hTw' := hTwist _ _ _ _ _ _ _ R T _ e _ hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl hHit
  have hSmall : ∀ᶠ x in 𝓝 (0 : MPt), ‖E x‖ < R / 5 := by
    simpa only [mem_ball,dist_zero_right] using
      hEt.eventually (ball_mem_nhds (0 : MPt) (show 0 < R / 5 from div_pos hFlow.1 (by norm_num)))
  have hS : S = generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε) F γ
      (W.parallelTractor p ε) R T := hRay
  rw [hS]
  rw [hRay] at hLift hm
  filter_upwards [hLift.eventually_nhds,hE.eventually_analyticAt,hSmall,
    hChart _ _ _ _ _ _ _ hC,hEt.eventually (hChart _ _ _ _ _ _ _ hInc)]
    with x hL hEx hx hc h0
  intro a' b q l hl y u τ μ
  obtain ⟨hy,hα,hOld⟩ := hL.self_of_nhds a' b q l hl
  have hOldL : AtlasInChart O₀ (Q₀ (E x) (!a') (!b) u) l := hOld.1
  obtain ⟨hLocal,hq⟩ := hc a' b q l hl
  have hfix : DifferentiableAt ℂ (fun t : MPt => (t,q)) x :=
    (hasFDerivAt_prodMk_left x q).differentiableAt
  let r := fun t => atlasCoord φ₀ (Q₀ t (!a') (!b) u) l
  have hfixU : DifferentiableAt ℂ (fun t : MPt => (t,u)) (E x) :=
    (hasFDerivAt_prodMk_left (E x) u).differentiableAt
  have hr : DifferentiableAt ℂ r (E x) :=
    ((h0 (!a') (!b) u l hOldL).2.differentiableAt (by decide)).fun_comp' (E x) hfixU
  have he : ∀ᶠ t in 𝓝 x, r (E t) = storedMoser Y l false
      (atlasCoord C.phi (C.Q t a' b q) l) := by
    filter_upwards [hL,hfix.continuousAt.tendsto.eventually hLocal] with t ht ht'
    exact (ht a' b q l ht').2.2.2
  have hm' := hm l y hy
  have hn : μ ≠ 0 := left_ne_zero_of_mul_eq_one hm'.2.2.2.2.1
  refine ⟨hOld,hn,(hTw' _ hx).2 _ _ _ _ hOldL,?_⟩
  have hContact : ∀ v, generationHilbertFrameSign l *
      α₀ l (storedMoser Y l false y) (fderiv ℂ (storedMoser Y l false) y v) =
      μ * C.alpha l y v := by
    intro v
    change C.alpha l y = k5AlphaCLM y at hα
    rw [hα]
    exact hm'.2.2.2.1 v
  intro v
  rw [← hKod' _ hx (fderiv ℂ E x v) _ _ _ _ hOldL]
  exact mskChain (C := C) (l := l) (a := a') (b := b) (q := q) (α := α₀ l)
    (f := storedMoser Y l false) hEx.differentiableAt hr
    ((hq.differentiableAt (by decide)).fun_comp' x hfix)
    (hMa l y hy).differentiableAt he hContact v

end ProjectiveTwistorEinsteinGerms.Cards
end
