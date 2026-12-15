module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_relative_germ_incidence_window_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped Topology

private abbrev Ang := ℂ × ℂ

/- The local angular read is the proof of cmReadIncidence in
   S_9_10_joint_compact_metric_v1_v1, keeping its actual chart membership as well. -/
private theorem giwSameChart {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × (Fin 5 → ℂ)}
    (same : AtlasSame C.O C.phi p q) (i : ι) :
    (AtlasInChart C.O p i ↔ AtlasInChart C.O q i) ∧
      (AtlasInChart C.O p i → atlasCoord C.phi p i = atlasCoord C.phi q i) := by
  have back : q.2 ∈ C.O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : C.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ C.O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (C.phi q.1 i) same.2)

private theorem giwSpinorAnalytic (a : Bool) (z : ℂ) : AnalyticAt ℂ (p1Spinor a) z := by
  refine AnalyticAt.pi fun j => ?_
  by_cases hj : j = p1Hat a
  · simpa [p1Spinor, hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
  · have he : (fun t => p1Spinor a t j) = id := by
      funext t
      simp [p1Spinor, hj]
    rw [he]
    exact analyticAt_id

/-- The original incidence chart can be any visible label, including labels
selected at the four corners. -/
private theorem giwReadIncidence {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {P : Set (E × MPt)} {C : E → CalibratedAffineTuple ι}
    {Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    (h : H1RelativeContactSkyCoordinatesV1 B P C Qh)
    (a b : Bool) (i : ι) (p : (E × MPt) × Ang) (hp : p.1 ∈ P)
    (hi : AtlasInChart (C p.1.1).O ((C p.1.1).Q p.1.2 a b p.2) i) :
    let y (i : ι) (q : (E × MPt) × Ang) := atlasCoord (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) i
    (∀ᶠ q : (E × MPt) × Ang in 𝓝 p, AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) i) ∧
    AnalyticAt ℂ (y i) p := by
  intro y
  let lift (q : (E × MPt) × Ang) : H1SkyHomogeneousPtV1 E :=
    (q.1, (p1Spinor a q.2.1, p1Spinor b q.2.2))
  have hΛ : (lift p).2.1 ≠ 0 := by
    intro he
    have hj := congrFun he (p1Hat a)
    simp [lift, p1Spinor] at hj
  have hPi : (lift p).2.2 ≠ 0 := by
    intro he
    have hj := congrFun he (p1Hat b)
    simp [lift, p1Spinor] at hj
  obtain ⟨j,hjVis,hjAn⟩ := h.homogeneous_read (lift p) hp hΛ hPi
  have ha : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2) p)
  have hb : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2.2) p :=
    analyticAt_snd.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2) p)
  have hLift : AnalyticAt ℂ lift p := analyticAt_fst.prod
    (((giwSpinorAnalytic a p.2.1).comp_of_eq ha rfl).prod ((giwSpinorAnalytic b p.2.2).comp_of_eq hb rfl))
  have hBase : ∀ᶠ q : (E × MPt) × Ang in 𝓝 p, q.1 ∈ P :=
    continuous_fst.continuousAt.preimage_mem_nhds (h.open_base.mem_nhds hp)
  have hRead : ∀ᶠ q in 𝓝 p, AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) j ∧
      y j q = atlasCoord (C q.1.1).phi (Qh (lift q)) j := by
    filter_upwards [hBase,hLift.continuousAt.preimage_mem_nhds hjVis] with q hq hqj
    have he := giwSameChart (C q.1.1) (h.atlas q.1 hq) (h.same_sky q.1 hq a b q.2) j
    exact ⟨he.1.mp hqj,(he.2 hqj).symm⟩
  have hJ : AnalyticAt ℂ (y j) p :=
    (analyticAt_congr (hRead.mono fun _ hh => hh.2)).mpr (hjAn.comp_of_eq hLift rfl)
  let rel (q : (E × MPt) × Ang) : E × (Fin 5 → ℂ) := (q.1.1,y j q)
  have hRel : rel p ∈ h1RelativeContactOverlapV1 B C j i := by
    have hs : AtlasSame (C p.1.1).O (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) (j,y j p) :=
      ⟨hRead.self_of_nhds.1,rfl⟩
    exact ⟨(h.parent hp).1,(giwSameChart (C p.1.1) (h.atlas p.1 hp) hs i).1.mp hi⟩
  have hRelAn : AnalyticAt ℂ rel p := (analyticAt_fst.comp analyticAt_fst).prod hJ
  have hCoord : ∀ᶠ q in 𝓝 p,
      AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) i ∧
        y i q = (C q.1.1).phi j i (y j q) := by
    filter_upwards [hBase,hRead,hRelAn.continuousAt.preimage_mem_nhds ((h.overlap_open j i).mem_nhds hRel)]
      with q hq hjq hiq
    have hs : AtlasSame (C q.1.1).O (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) (j,y j q) := ⟨hjq.1,rfl⟩
    have he := giwSameChart (C q.1.1) (h.atlas q.1 hq) hs i
    have hv := he.1.mpr hiq.2
    exact ⟨hv, he.2 hv⟩
  exact ⟨hCoord.mono (fun _ hq => hq.1),
    (analyticAt_congr (hCoord.mono (fun _ hq => hq.2))).mpr
      ((h.transition_an j i _ hRel).comp_of_eq hRelAn rfl)⟩

theorem S_h_4c2d_actual_relative_germ_incidence_window_v1_v1 :
    T_h_4c2d_actual_relative_germ_incidence_window_v1 := by
  intro k ι O Ω B P hRel A r hExact W hCapOpen
  let Par := H1PassiveParameterV1 k
  let C : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
  let X := H1PassivePointV1 k × Ang
  let getPar (x : Sigma A) : Par := x.2.val.1
  have hRespect (x y : Sigma A) (h : r.r x y) : getPar x = getPar y :=
    ((hExact x.1 y.1 x.2 y.2).mp h).1
  let πall : Quotient r → Par := Quotient.lift getPar hRespect
  let π (x : ↥W) : Par := πall x.val
  have hGetCont : Continuous getPar :=
    continuous_sigma (fun _ => continuous_fst.comp continuous_subtype_val)
  have hπall : Continuous πall := continuous_quot_lift hRespect hGetCont
  refine ⟨π, hπall.comp continuous_subtype_val, fun _ _ => rfl, ?_⟩
  intro a b i u₀ skyAt readAt liftAt hp₀ hVis hInside
  refine ⟨(hRel.sky u₀.1 hp₀).2.2.2.2.2.2 a b u₀.2 i hVis, ?_⟩
  have hRead := giwReadIncidence hRel a b i u₀ hp₀ hVis
  have hf : AnalyticAt ℂ liftAt u₀ := (analyticAt_fst.comp analyticAt_fst).prod hRead.2
  have hP : ∀ᶠ u : X in 𝓝 u₀, u.1 ∈ P :=
    continuous_fst.continuousAt.preimage_mem_nhds (hRel.open_base.mem_nhds hp₀)
  have hCap : ∀ᶠ u : X in 𝓝 u₀, liftAt u ∈ h4c2dActualGermCapV1 O Ω r W i :=
    hf.continuousAt.preimage_mem_nhds ((hCapOpen i).mem_nhds hInside)
  let good : Set X := {u | u.1 ∈ P ∧ AtlasInChart (O u.1.1.1 u.1.1.2).OY (skyAt u) i ∧
    liftAt u ∈ h4c2dActualGermCapV1 O Ω r W i}
  have hGood : good ∈ 𝓝 u₀ := hP.and (hRead.1.and hCap)
  obtain ⟨N, hNG, hNOpen, hN₀⟩ := _root_.mem_nhds_iff.mp hGood
  have hfN : AnalyticOnNhd ℂ liftAt N := by
    intro u hu
    have hh := giwReadIncidence hRel a b i u (hNG hu).1 (hNG hu).2.1
    exact (analyticAt_fst.comp analyticAt_fst).prod hh.2
  have hOrig (u : ↥N) : liftAt u.val ∈ h4c2dActualGermChartV1 O Ω i := by
    obtain ⟨hu, _⟩ := (hNG u.property).2.2
    exact hu
  let toOld (u : ↥N) : A i := ⟨liftAt u.val, hOrig u⟩
  have hInW (u : ↥N) : h4c2dGermQuotientChartV1 r i (toOld u) ∈ W := by
    obtain ⟨_, hu⟩ := (hNG u.property).2.2
    exact hu
  let toNew (u : ↥N) : C i := ⟨toOld u, hInW u⟩
  let e (u : ↥N) : ↥W := h4c2dGermRestrictedChartV1 r W i (toNew u)
  have hCoordCont : Continuous (fun u : ↥N => liftAt u.val) :=
    continuousOn_iff_continuous_domRestrict.mp hfN.continuousOn
  have hOldCont : Continuous toOld := hCoordCont.subtype_mk hOrig
  have hChartCont : Continuous (h4c2dGermQuotientChartV1 r i) :=
    continuous_quotient_mk'.comp continuous_sigmaMk
  have he : Continuous e := (hChartCont.comp hOldCont).subtype_mk hInW
  exact ⟨N, hNOpen, hN₀, hfN, e, he, fun u =>
    ⟨(hNG u.property).1, (hNG u.property).2.1, toNew u, rfl, rfl, rfl⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
