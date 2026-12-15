module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_normalized_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_moser_inverse_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_moser_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology

theorem S_9_7_stored_rehit_normalized_contact_v1_v1
    (hInverse : T_9_7_stored_rehit_moser_inverse_window_v1)
    (hMultiplier : T_9_7_stored_rehit_moser_contact_multiplier_v1)
    (hResidue : T_6_jet_trunc_residue) : T_9_7_stored_rehit_normalized_contact_v1 := by
  intro N P Λ D L A Y i z H M Z slope h c hD hz hAn hMoser hH hH0 hSlope hSlope₀ hHil
  let α := fun ε => generationRayForms (generationPhysicalRay P Λ L A ε)
  let J := fun p : ℂ × P9Pt => ((0 : GenerationParam 0), p.1, p.2)
  have hJ (y : P9Pt) : AnalyticAt ℂ J (0, y) :=
    analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
  have hM0Mem : (0 : ℂ) ∈ {ε | IsPrescribedMoser P (α ε) D (Y ε)} :=
    mem_of_mem_nhds hMoser
  obtain ⟨_, _, hPres0⟩ := (show IsPrescribedMoser P (α 0) D (Y 0) from hM0Mem)
  have hHzMem : z ∈ {w | H 0 w = M 0 w} := mem_of_mem_nhds hH0
  have hHz : H 0 z = M 0 z := hHzMem
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 0 := mem_closedBall_self le_rfl
  obtain ⟨_, _, hPar⟩ := hD.2.2.2.2.2.2.2.2
  have hForward : AnalyticAt ℂ (fun p : ℂ × P9Pt => M p.1 p.2) (0, z) := by
    apply AnalyticAt.pi
    intro s
    have hzCore := hD.2.2.2.2.2.1 i s hz
    have hzPar := (hPar (.moser i false s)).2.2.1 hzCore
    have ha := hAn (.moser i false s) (0, 0, z) ⟨mem_univ _, h0, hzPar⟩
    exact ha.comp_of_eq (hJ z) rfl
  have hInverseAnalytic : AnalyticAt ℂ
      (fun p : ℂ × P9Pt => storedMoser (Y p.1) i true p.2) (0, M 0 z) := by
    apply AnalyticAt.pi
    intro s
    have hzCore := (hPres0 i z hz).2.2.2.2.2.1 s
    have hzPar := (hPar (.moser i true s)).2.2.1 hzCore
    have ha := hAn (.moser i true s) (0, 0, M 0 z) ⟨mem_univ _, h0, hzPar⟩
    exact ha.comp_of_eq (hJ (M 0 z)) rfl
  obtain ⟨hZ0, hZA, hLocal⟩ :=
    hInverse P D Y α L.chartToPhysical i z (hD.2.2.2.1 i) hz hHz
      hH hForward hInverseAnalytic hMoser
  have hZflat : Z 0 z = z := hZ0
  have hZId : Z 0 =ᶠ[𝓝 z] id := by
    have hNear : ∀ᶠ w in 𝓝 z, w ∈ D.chart i := (hD.2.2.2.1 i).mem_nhds hz
    filter_upwards [hNear, hH0] with w hw he
    change storedMoser (Y 0) i true (H 0 w) = w
    rw [he]
    exact (hPres0 i w hw).2.2.1
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hμCore := hD.2.2.2.2.2.2.1 i false hz
  have hμPar := (hPar (.moserMultiplier i false)).2.2.1 hμCore
  let μ := fun (p : ℂ × P9Pt) => Y p.1 (.moserMultiplier i false) (Z p.1 p.2)
  have hμA : AnalyticAt ℂ μ (0, z) := by
    have hArg : AnalyticAt ℂ (fun p : ℂ × P9Pt => ((0 : GenerationParam 0), p.1, Z p.1 p.2))
        (0, z) := analyticAt_const.prod (analyticAt_fst.prod hZA)
    have ha := hAn (.moserMultiplier i false) (0, 0, z) ⟨mem_univ _, h0, hμPar⟩
    exact ha.comp_of_eq hArg (congrArg (fun w : P9Pt => ((0 : GenerationParam 0), (0 : ℂ), w)) hZflat)
  have hμ0 : μ (0, z) ≠ 0 := by
    rw [show μ (0, z) = Y 0 (.moserMultiplier i false) z by
      exact congrArg (fun w : P9Pt => Y 0 (.moserMultiplier i false) w) hZflat]
    intro he
    have hUnit := (hPres0 i z hz).2.2.2.2.1
    rw [he, zero_mul] at hUnit
    exact zero_ne_one hUnit
  have hc : AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, z) :=
    analyticAt_const.div (hSlope.fun_mul hμA) (mul_ne_zero hSlope₀ hμ0)
  have hSlopeLine : AnalyticAt ℂ slope 0 := hSlope.comp_of_eq hLine rfl
  have hμLine : AnalyticAt ℂ (fun ε => μ (ε, z)) 0 := hμA.comp_of_eq hLine rfl
  have hForward' : AnalyticAt ℂ (fun p : ℂ × P9Pt => M p.1 p.2) (0, Z 0 z) := by
    rw [hZflat]
    exact hForward
  obtain ⟨_, _, hContact⟩ := hMultiplier N P Λ D L A Y i z hMoser hLocal
    hZA hForward' hSlopeLine hSlope₀ hμLine hHil
  have hc0 : c 0 z = 1 := by
    let v : P9Pt := Pi.single 0 1
    have hv : k5Alpha z v = 1 := by norm_num [v, k5Alpha, Pi.single_apply]
    have hD0 : fderiv ℂ (Z 0) z = ContinuousLinearMap.id ℂ P9Pt := by
      rw [hZId.fderiv_eq]
      exact (hasFDerivAt_id z).fderiv
    have h := congrArg (residue N) (hContact v)
    change residue N (jetTrunc N (fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z v))) =
      residue N (jetTrunc N (fun ε => c ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) at h
    rw [map_mul, hResidue N, hResidue N, hv, map_one, map_one, mul_one, hZflat, hD0] at h
    simpa only [ContinuousLinearMap.id_apply, hv] using h.symm
  exact ⟨hZA, hZId, hc, hc0, hLocal, hContact⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
