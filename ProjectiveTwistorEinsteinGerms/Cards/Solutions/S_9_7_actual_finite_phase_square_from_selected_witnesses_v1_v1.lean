module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_phase_square_from_selected_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_rehit_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_material_position
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transitions_of_selected_witnesses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_point_square_on_common_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_joint_overlap_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_local_finite_phase_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology

theorem S_9_7_actual_finite_phase_square_from_selected_witnesses_v1_v1
    (hPhase : T_9_7_actual_finite_rehit_phase_v1)
    (hMetric : T_6_3_launch_joint_finite_metric_from_storage)
    (hMaterial : T_6_3_launch_material_position)
    (hPhysical : T_6_3_physical_transitions_of_selected_witnesses)
    (hPoint : T_9_7_actual_finite_point_square_on_common_overlap_v1)
    (hStored : T_9_7_stored_joint_overlap_contact_atlas_v1)
    (hRes : T_6_jet_trunc_residue)
    (hSquare : T_9_7_actual_local_finite_phase_square_v1) :
    T_9_7_actual_finite_phase_square_from_selected_witnesses_v1 := by
  intro k P a E F W J N p L A S Y C D Z c hPres hW hJ hFR hFull hp hWit hH i j z hCore
  have hBase := hFull.1.2.2 hp
  have hD := (hFull.2.2 N p hp).1
  have hFinite := (hFull.2.2 N p hp).2.1
  have hC : IsFiniteContactStage C := (hFR.1.1.1.2.2.2 p hBase).1 N
  have hStrict := (hFR.1.2 p hBase N).1
  have hRead := hStrict.1.1
  have hRawLaw := hStrict.2.1
  have hVertices := hPhase P a E F N p L A S Y hFR hFull hp hWit (by
    intro l x hx
    obtain ⟨hChart, hPoint, hTime0, _, hTime, hHit, hSlope, hScale, hNor,
      hNor0, hG, hM⟩ := hH l x hx
    exact ⟨hChart, hPoint, hTime0, hTime, hHit, hSlope, hScale, hNor, hNor0, hG, hM⟩)
  obtain ⟨hLift, _, _, hTransport, _, _, hCenter, hReg, hNorm, hFormal, _, _⟩ := hWit
  have hLaunch : IsLaunchFiniteMetricTransport N P (a.label p) D L A :=
    ⟨hTransport.1, hTransport.2.1, hTransport.2.2.1⟩
  have hMetricA := hMetric P hPres Y S hD hLaunch hCenter hReg
    (hNorm.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  have hMat := hMaterial p hBase hW hJ hLaunch (F.formalMetric N p) hFinite hFormal hMetricA
  obtain ⟨hPhys0, _, hPhysA, _, hPhys, _⟩ := hPhysical p hBase hPres hLaunch hW hMat i j z hCore
  let z' := k5Transition i j z
  obtain ⟨δ, R, hδ, hR, hTube⟩ := hC.1
  have inChart (l : K5Chart) (x : P9Pt) (hx : CompactModelSky x) : x ∈ C.chart l :=
    hTube l ⟨by simpa [hx.1.1] using hδ, by simpa [hx.1.2.1] using hδ,
      by simpa [hx.1.2.2] using hδ, hx.2.1.trans_lt hR, hx.2.2.trans_lt hR⟩
  have hz := inChart i z hCore.1
  have hz' := inChart j z' hCore.2.2
  have hOv := hC.2.2.2.1 i j z hz hCore.1.1 hCore.2.1 hz'
  have hRawA : AnalyticAt ℂ (fun u : ℂ × P9Pt => (L.raw u.1).2.2.1 i j u.2) (0, z) := by
    apply AnalyticAt.pi
    intro l
    have h := (hRead.2.2.2.2 i j z hOv l).1
    simpa only [← hLift] using h
  have hRaw0 : (L.raw 0).2.2.1 i j z = z' := by
    simpa only [← hLift] using hRawLaw.2.2 i j z hOv
  have hHi := hH i z hz
  have hHj := hH j z' hz'
  have hBack : ∀ y ∈ C.overlap i j, ∀ᶠ ε in 𝓝 (0 : ℂ),
      L.chartToPhysical ε i y = storedMoser (Y ε) i false (Z i ε y) := by
    intro y hy
    exact ((hVertices i y ((hC.2.1 i j).2 hy)).2.2.2.2.1).mono fun _ h => h.2.self_of_nhds
  have hFlatZ : Z i 0 z = z := (hVertices i z hz).2.1.self_of_nhds
  have hBack0 : storedMoser (Y 0) i false z = generationFlatToPhysical z := by
    have hEq : L.chartToPhysical 0 i z = storedMoser (Y 0) i false (Z i 0 z) :=
      (hBack z hOv).self_of_nhds
    rw [hFlatZ] at hEq
    exact hEq.symm.trans hHi.2.2.2.1
  let Phys := generationPhysicalRay P (a.label p) L A
  have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (Phys ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (Phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧ IsActualCentralStorage D (Y ε) (S ε) :=
    hNorm.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  obtain ⟨hFixed, hPointEq⟩ := hPoint N P (a.label p) C D L A (E.readout N p) Y S i j z
    hTransport hD hReg hNear hCore (hC.2.1 i j).1 hOv (hPhys.mono fun _ h => h.1)
    hPhys0 hPhysA hRawA hRaw0 hHi.2.2.2.2.2.1 hHi.2.2.2.1 hHj.2.2.2.2.2.1
    hHj.2.2.2.1 (hVertices i z hz).1.continuousAt hFlatZ hBack
  have hAnalyticPhys : AnalyticAt ℂ (physicalContactMap (generationPhysicalRay P (a.label p) L A) i j)
      (0, storedMoser (Y 0) i false z) := by rwa [hBack0]
  obtain ⟨hQ, hd, hLaw⟩ := hStored (Set.univ : Set (GenerationParam 0)) 0 (Set.mem_univ _) 0 le_rfl P
    (fun ε => ε * a.label p) D (fun _ => Y) S L.metric A.frame A.geodesic A.parallelTractor
    A.ambientRadius A.chartRadius A.velocityBound A.timeRadius hD hReg
    (hTransport.1.mono fun _ h => And.intro h.1 h.2.2)
    (hNear.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)) i j z hFixed hAnalyticPhys
  have hEmbed : ContinuousAt (fun y : P9Pt => ((0 : ℂ), y)) z :=
    continuousAt_const.prodMk continuousAt_id
  have hNearRaw : ∀ᶠ y in 𝓝 z, y ∈ C.overlap i j := (hC.2.1 i j).1.mem_nhds hOv
  filter_upwards [hNearRaw, hEmbed.tendsto.eventually hQ.eventually_analyticAt,
    hEmbed.tendsto.eventually hd.eventually_analyticAt,
    hEmbed.tendsto.eventually hLaw.eventually_nhds, hPointEq.eventually_nhds]
    with y hy hyQ hyD hyLaw hyPoint
  intro q hq hqz
  have hResidue : (fun l => residue N (C.point i j y l)) = k5Transition i j y := by
    funext l
    have h0 := congrArg (residue N) (hRead.2.2.2.2 i j y hy l).2
    change residue N (C.point i j y l) =
      residue N (jetTrunc N (fun ε => ((E.readout N p).lift.raw ε).2.2.1 i j y l)) at h0
    rw [hRes N] at h0
    exact h0.trans (congrArg (fun v : P9Pt => v l) (hRawLaw.2.2 i j y hy))
  have hTarget : k5Transition i j y ∈ C.chart j := by
    rw [← hResidue]
    exact (hC.2.1 j i).2 (hC.2.2.2.2.2.1 i j y hy).1
  exact hSquare N C (E.readout N p) L Y S i j y hC hRead hRawLaw hLift hy hTarget (by
    intro l x hx
    obtain ⟨hA, hZ₀, hCA, hc0, _, hContact, _⟩ := hVertices l x hx
    exact ⟨hA, hZ₀, hCA, hc0, hContact⟩) hyQ hyD hyLaw hyPoint q hq hqz

end ProjectiveTwistorEinsteinGerms.Cards

end
