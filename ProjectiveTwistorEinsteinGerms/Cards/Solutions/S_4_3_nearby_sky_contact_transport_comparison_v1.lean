module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_nearby_sky_contact_transport_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_canonical_phase_with_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_projective_coverage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_family_patch_compatibility
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_phase_contact_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_patch_sky_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ordered_skies_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_projective_continuation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

private theorem nearby_sky_same_trans {κ : Type} {U O φ} (ha : IsHoloAtlas (ι := κ) 5 U O φ)
    {p q r : κ × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem nearby_sky_same_symm {κ : Type} {U O φ} (ha : IsHoloAtlas (ι := κ) 5 U O φ)
    {p q : κ × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 p.1 q.1 hp, he ▸ ha.2.2.2.2.2.1 p.1 q.1 p.2 hp⟩

private theorem nearby_sky_atlas_angle {ι : Type} {U O φ α c Q}
    (h : IsSkyIncidence (ι := ι) U O φ α c Q) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ i, IsAtlasHolAt O φ (Q x a b) z i := by
  obtain ⟨A,hA,hHol⟩ := h.2.2.1
  filter_upwards [show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ A from hA] with x hx
  intro a b z
  obtain ⟨i,hi⟩ := hHol a b (x,z) ⟨hx,Set.mem_univ _⟩
  let m := fun w : ℂ × ℂ => (x,w)
  have dm : DifferentiableAt ℂ m z := (differentiableAt_const x).prodMk differentiableAt_id
  refine ⟨i,dm.continuousAt.tendsto.eventually hi.1,?_⟩
  have d : DifferentiableAt ℂ (fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i) (x,z) := hi.2
  simpa only [m,Function.comp_def] using d.comp z dm

private theorem near_sky_projective_reflexive (s : Bool × Bool) (z : ℂ × ℂ) :
    P1P1Same s.1 s.2 z s.1 s.2 z := ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

theorem S_4_3_nearby_sky_contact_transport_comparison_v1 (hPhase : T_4_3_ray_canonical_phase_with_transport)
    (hPolar : T_4_3_phase_projective_coverage) (hBij : T_4_3_segre_projective_bijection)
    (hComp : T_4_3_fixed_family_patch_compatibility) (hGlue : T_4_3_fixed_phase_contact_glue)
    (hSeed : T_4_3_phase_patch_sky_seed) (hOrdered : T_4_3_ordered_skies_near)
    (hContinue : T_4_3_sky_projective_continuation) (hNear : T_4_3_whole_sky_atlas_neighbourhood) :
    T_4_3_nearby_sky_contact_transport_comparison := by
  intro Λ ι U O φ α c Q G H I Y T hObj g hRec κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' hCan
  obtain ⟨lab,F,γ,transport,ρ,r,r₁,K,Tm,hr₁,hr₅,hTm,hρ,hK,hF,hFlow,hg,hbound,hU,hstay,hQ,ho,
    hTractor,hpatch⟩ :=
    hPhase Λ ι U O φ α c Q G H I Y T hObj g hRec κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' hCan
  have hr : 0 < r := by linarith
  have hle : r₁ ≤ r := by linarith
  have hT : 0 < Tm := by linarith
  have hSmall : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ ball 0 r := ball_mem_nhds _ hr
  have hMetric : ∀ᶠ x in 𝓝 (0 : MPt), ‖x‖ < r ∧ (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0 :=
    hSmall.mono fun x hx =>
      ⟨mem_ball_zero_iff.mp hx,(hg x ((mem_ball_zero_iff.mp hx).trans hρ)).2⟩
  let Phase := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (i : ι) (d : Bool × Bool) (w : ℂ × ℂ) =>
    AtlasInChart O (Q x s.1 s.2 z) i ∧
    ∃ v : MPt, (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g x) v u = ν * skyKod φ α Q x u s.1 s.2 z i) ∧
      (∃ t : ℂ, t ≠ 0 ∧ v = t • (F x).mulVec (nullDir d w))
  let Vel := fun (P : RayIncidencePatch ι κ) (s : Bool × Bool) (u : MPt × (ℂ × ℂ)) =>
    deriv (fun t : ℂ => (P.box.symm (atlasCoord φ (Q u.1 s.1 s.2 u.2) P.sourceChart,t)).1)
      (u.1 (p1Hat (lab P.targetChart).1,p1Hat (lab P.targetChart).2))
  have localPolar {s : Bool × Bool} {z : ℂ × ℂ} {P : RayIncidencePatch ι κ}
      {D : MPt × (ℂ × ℂ) → ℂ × ℂ} (hs : P.sourceSpin = s)
      (hp : IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z)
      (hv : ∀ᶠ u in 𝓝 ((0 : MPt),z),
        (∃ ν : ℂ, ν ≠ 0 ∧ ∀ v, metricPair (g u.1) (Vel P s u) v =
          ν * skyKod φ α Q u.1 v s.1 s.2 u.2 P.sourceChart) ∧
        (∃ t : ℂ, t ≠ 0 ∧ Vel P s u = t • (F u.1).mulVec (nullDir (lab P.targetChart) (D u)))) :
      ∀ᶠ u in 𝓝 ((0 : MPt),z), Phase u.1 s u.2 P.sourceChart (lab P.targetChart) (D u) := by
    have hchart : ∀ᶠ u in 𝓝 ((0 : MPt),z), AtlasInChart O (Q u.1 s.1 s.2 u.2) P.sourceChart := by
      simpa only [hs] using hp.2.2.2.2.1
    filter_upwards [hchart,hv] with u hu h
    exact ⟨hu,Vel P s u,h.1,h.2⟩
  have loc : ∀ (s : Bool × Bool) (z : ℂ × ℂ), ∀ᶠ u in 𝓝 ((0 : MPt),z),
      ∃ i d w, Phase u.1 s u.2 i d w := by
    intro s z
    obtain ⟨P,D,t,hs,hp,_,_,_,_,h⟩ := hpatch s.1 s.2 z
    have hs' : P.sourceSpin = s := hs
    have p := localPolar (D := D) hs' hp (h.mono fun u hu =>
      ⟨hu.2.2.2.2,t u,hu.2.2.1,hu.2.2.2.1⟩)
    exact p.mono fun u hu => ⟨P.sourceChart,lab P.targetChart,D u,hu⟩
  obtain ⟨B,hFull,hWorks⟩ := hPolar ι U O φ α c Q g F r hObj.1.1 hF hMetric loc
  let R := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
    ∃ t : ℂ, t ≠ 0 ∧ B x (nullDir s z) = t • nullDir d w
  have basePolar (a b : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart O (Q 0 a b z) i)
      (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt)
      (hp : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod φ α Q 0 u a b z i)
      (hv : ∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) : R 0 (a,b) z d w := by
    exact hWorks.self_of_nhds (a,b) z i d w ⟨hi,v,hp,by simpa [hF.1] using hv⟩
  obtain ⟨sur,uniq⟩ := hBij (B 0) hFull.self_of_nhds
  have hCompatible := hComp Λ ι U O φ α c Q G H I Y T hObj g hRec
    κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' lab F γ ρ r K Tm hr hρ hT hF hFlow
    (fun x hx => ⟨(hg x hx).1,(hg x hx).2.2⟩) hbound hU ho (B 0) basePolar uniq
  have makePatch (s : Bool × Bool) (z : ℂ × ℂ) : ∃ P : RayIncidencePatch ι κ,
      P.sourceSpin = s ∧ IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z := by
    obtain ⟨P,_,_,hs,hp,_⟩ := hpatch s.1 s.2 z
    exact ⟨P,hs,hp⟩
  obtain ⟨V,W,f,bk,hV,hW,hf,hbk,hinv,hcontact,_,_,hlocal⟩ :=
    hGlue Λ ι U O φ α c Q G H I Y T hObj g κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' F lab
      (B 0) hF.1 basePolar sur uniq makePatch hCompatible
  have hOpen : ∀ i, IsOpen (V i) := fun i => (hV.1 i).1
  have cover := hNear ι U O φ α c Q V hObj.1.1 hV
  have ha := hObj.1.1.1
  have ha' := hObj'.1.1.1
  obtain ⟨s,z₀,hSeedDir⟩ := sur (false,false) (3/4,0)
  obtain ⟨P,D,t,hs,hP,dD,hD,hn₁,hn₂,hp⟩ := hpatch s.1 s.2 z₀
  have pol := localPolar (D := D) (show P.sourceSpin = s from hs) hP (hp.mono fun u hu =>
    ⟨hu.2.2.2.2,t u,hu.2.2.1,hu.2.2.2.1⟩)
  let d := lab P.targetChart
  have hAt₀ : R 0 s z₀ d (D (0,z₀)) :=
    hWorks.self_of_nhds s z₀ P.sourceChart d _ pol.self_of_nhds
  have spin : P1P1Same d.1 d.2 (D (0,z₀)) false false (3/4,0) :=
    (uniq s z₀ d _ s z₀ (false,false) _ hAt₀ hSeedDir).mp (near_sky_projective_reflexive s z₀)
  have match₀ := hSeed Λ ι U O φ α c Q G H I Y T hObj g hRec κ U' O' φ' α' Q' lab F γ ρ r r₁ K Tm
    ha' hr₁ hle hρ hT hF hFlow hg hstay hbound hU ho hQ P z₀ D t hP dD
    (by simpa only [hs] using hD) hn₁ hn₂ spin
    (by simpa only [hs] using hp.mono (fun _ h => h.2.2.2.1))
  have atSeed : ∀ᶠ u in 𝓝 ((0 : MPt),z₀),
      R u.1 s u.2 d (D u) ∧ AtlasMapsTo O φ O' φ' V f (Q u.1 s.1 s.2 u.2) (Q' u.1 d.1 d.2 (D u)) := by
    have bw := (continuous_fst.continuousAt (x := ((0 : MPt),z₀))).tendsto.eventually hWorks
    filter_upwards [match₀,hlocal P z₀ hP,pol,bw] with u hu hm hp hb
    refine ⟨hb s u.2 P.sourceChart d (D u) hp,?_⟩
    obtain ⟨p,hp,hVp,hs'⟩ := hm
    have hall := nearby_sky_same_trans ha' hs' hu
    exact ⟨p,by simpa only [hs] using hp,hVp,hall⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp atSeed
  have seedNear : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ z in 𝓝 z₀,
      ∃ (e : Bool × Bool) (w : ℂ × ℂ), R x s z e w ∧ AtlasMapsTo O φ O' φ' V f (Q x s.1 s.2 z) (Q' x e.1 e.2 w) := by
    filter_upwards [ball_mem_nhds (0 : MPt) hε] with x hx
    filter_upwards [ball_mem_nhds z₀ hε] with z hz
    have hm : (x,z) ∈ ball ((0 : MPt),z₀) ε := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hx,hz⟩
    exact ⟨d,D (x,z),hBall hm⟩
  have allMaps : ∀ᶠ x in 𝓝 (0 : MPt), ∀ s z d w, R x s z d w →
      AtlasMapsTo O φ O' φ' V f (Q x s.1 s.2 z) (Q' x d.1 d.2 w) := by
    filter_upwards [cover,hFull,seedNear,hObj.1.1.2.2.2,hObj'.1.1.2.2.2,
      nearby_sky_atlas_angle hObj.1.1,nearby_sky_atlas_angle hObj'.1.1]
      with x hc hb hseed hs hs' hd hd'
    exact hContinue ι κ U V O φ U' O' φ' ha ha' hOpen f hf (Q x) (Q' x) hs.1 hs'.1 hd hd' hc
      (B x) hb ⟨s,z₀,hseed⟩
  obtain ⟨P₀,D₀,t₀,hs₀,hP₀,dD₀,_,_,_,hp₀⟩ := hpatch false false (0,0)
  obtain ⟨P₁,D₁,t₁,hs₁,hP₁,dD₁,_,_,_,hp₁⟩ := hpatch false false (1,0)
  have pol₀ := localPolar (D := D₀) hs₀ hP₀ (hp₀.mono fun u hu =>
    ⟨hu.2.2.2.2,t₀ u,hu.2.2.1,hu.2.2.2.1⟩)
  have pol₁ := localPolar (D := D₁) hs₁ hP₁ (hp₁.mono fun u hu =>
    ⟨hu.2.2.2.2,t₁ u,hu.2.2.1,hu.2.2.2.1⟩)
  let u := fun x : MPt => D₀ (x,(0,0))
  let v := fun x : MPt => D₁ (x,(1,0))
  have markCont (z : ℂ × ℂ) : ContinuousAt (fun x : MPt => (x,z)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have atMark (D : MPt × (ℂ × ℂ) → ℂ × ℂ) (z : ℂ × ℂ)
      (hd : ContinuousAt D ((0 : MPt),z)) :
      ContinuousAt (fun x : MPt => D (x,z)) 0 := by
    change Tendsto (fun x : MPt => D (x,z)) (𝓝 (0 : MPt)) (𝓝 (D (0,z)))
    have hm : Tendsto (fun x : MPt => (x,z)) (𝓝 (0 : MPt)) (𝓝 ((0 : MPt),z)) :=
      (markCont z).tendsto
    have h : Tendsto (D ∘ fun x : MPt => (x,z)) (𝓝 (0 : MPt)) (𝓝 (D (0,z))) :=
      hd.tendsto.comp hm
    simpa only [Function.comp_def] using h
  have uCont : ContinuousAt u 0 := atMark D₀ (0,0) dD₀.continuousAt
  have vCont : ContinuousAt v 0 := atMark D₁ (1,0) dD₁.continuousAt
  have g₀ : g 0 = metric := by
    have hb : (0 : MPt) ∈ ball (0 : MPt) r := mem_ball_self hr
    simpa [hF.1] using (hF.2 0 hb).2.1
  have central {z : ℂ × ℂ} {i d w} (h : Phase 0 (false,false) z i d w) :
      ∃ t μ : ℂ, t ≠ 0 ∧ ∀ e, metricPair metric (t • nullDir d w) e =
        μ * skyKod φ α Q 0 e false false z i := by
    obtain ⟨_,k,⟨μ,_,hpol⟩,t,ht,hvel⟩ := h
    have hv : k = t • nullDir d w := by simpa [hF.1] using hvel
    exact ⟨t,μ,ht,fun e => by simpa only [g₀,hv] using hpol e⟩
  obtain ⟨a,μ,ha₀,hpMark₀⟩ := central pol₀.self_of_nhds
  obtain ⟨b,ν,hb₀,hpMark₁⟩ := central pol₁.self_of_nhds
  have near₀ : ∀ᶠ x in 𝓝 (0 : MPt), Phase x (false,false) (0,0) P₀.sourceChart (lab P₀.targetChart) (u x) :=
    (markCont (0,0)).tendsto.eventually pol₀
  have near₁ : ∀ᶠ x in 𝓝 (0 : MPt), Phase x (false,false) (1,0) P₁.sourceChart (lab P₁.targetChart) (v x) :=
    (markCont (1,0)).tendsto.eventually pol₁
  have pair : ∀ᶠ x in 𝓝 (0 : MPt), R x (false,false) (0,0) (lab P₀.targetChart) (u x) ∧
      R x (false,false) (1,0) (lab P₁.targetChart) (v x) := by
    filter_upwards [hWorks,near₀,near₁] with x hx h₀ h₁
    exact ⟨hx _ _ _ _ _ h₀,hx _ _ _ _ _ h₁⟩
  have order := hOrdered Λ ι U O φ α c Q G H I Y T hObj B P₀.sourceChart P₁.sourceChart
    (lab P₀.targetChart) (lab P₁.targetChart) u v pol₀.self_of_nhds.1 pol₁.self_of_nhds.1 uCont vCont
    ⟨a,b,μ,ν,ha₀,hb₀,hpMark₀,hpMark₁⟩ hFull pair
  have cutAgreement (P : RayIncidencePatch ι κ) (z : ℂ × ℂ)
      (hp : IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z) :
      let y₀ := atlasCoord φ (Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart
      ∀ᶠ y in 𝓝 y₀, AtlasMapsTo O φ O' φ' V f (P.sourceChart,y)
        (P.targetChart,P.forward y) := by
    let y₀ := atlasCoord φ (Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart
    change ∀ᶠ y in 𝓝 y₀, AtlasMapsTo O φ O' φ' V f (P.sourceChart,y)
      (P.targetChart,P.forward y)
    have hAt := hlocal P z hp
    obtain ⟨hs,he,_,hd,_,hc,_⟩ := hp
    have he₀ : P.box (0,z) = (y₀,0) := he (0,z)
    have hb₀ : P.box.symm (y₀,0) = (0,z) := he₀ ▸ P.box.left_inv hs
    have hSlice : Tendsto (fun u : Fin 5 → ℂ => (u,(0 : ℂ))) (𝓝 y₀) (𝓝 (y₀,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hLift : Tendsto (fun y : Fin 5 → ℂ => P.box.symm (y,0)) (𝓝 y₀) (𝓝 ((0 : MPt),z)) := by
      have h := hd.continuousAt.tendsto.comp hSlice
      rw [hb₀] at h
      exact h
    filter_upwards [hLift.eventually hAt,hc] with y hy hCut
    obtain ⟨q,hq,hVq,hfQ⟩ := hy
    let p := Q (P.box.symm (y,0)).1 P.sourceSpin.1 P.sourceSpin.2 (P.box.symm (y,0)).2
    have hs : AtlasSame O φ p (P.sourceChart,y) := hCut.2.1
    have hcoord : atlasCoord φ p P.sourceChart = y := hs.2
    have htarget : AtlasSame O' φ' (f q) (P.targetChart,P.forward (atlasCoord φ p P.sourceChart)) := hfQ
    rw [hcoord] at htarget
    exact ⟨q,nearby_sky_same_trans ha (nearby_sky_same_symm ha hs) hq,hVq,htarget⟩
  refine ⟨lab,F,γ,transport,ρ,r,r₁,K,Tm,hr₁,hr₅,hTm,hρ,hK,hF,hFlow,hg,hbound,hU,ho,hTractor,
    makePatch,hCompatible,V,W,f,bk,hV,hW,hf,hbk,hinv,hcontact,cutAgreement,?_⟩
  filter_upwards [order,allMaps,hObj'.1.1.2.2.2] with x hx hm hs'
  obtain ⟨r₁,r₂,hdir,hsur⟩ := hx
  refine ⟨r₁,r₂,?_,?_⟩
  · intro a b z
    have h := hm (a,b) z _ _ (hdir a b z)
    exact ⟨h,(hinv _ _).mp h⟩
  · intro d w
    obtain ⟨a,b,z,hs⟩ := hsur d w
    obtain ⟨p,hp,hV,hf⟩ := hm (a,b) z _ _ (hdir a b z)
    have h := nearby_sky_same_trans ha' hf (hs'.1 _ _ _ _ _ _ hs)
    have hw : AtlasMapsTo O φ O' φ' V f (Q x a b z) (Q' x d.1 d.2 w) := ⟨p,hp,hV,h⟩
    exact ⟨a,b,z,hs,hw,(hinv _ _).mp hw⟩

end ProjectiveTwistorEinsteinGerms.Cards
