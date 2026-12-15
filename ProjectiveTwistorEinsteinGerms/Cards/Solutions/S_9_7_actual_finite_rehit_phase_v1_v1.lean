module

public import Mathlib.Analysis.Analytic.Constructions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_rehit_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_physical_rehit_hilbert_gauge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_normalized_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_liouville_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

theorem S_9_7_actual_finite_rehit_phase_v1_v1
    (hHil : T_9_7_physical_rehit_hilbert_gauge_v1)
    (hNorm : T_9_7_stored_rehit_normalized_contact_v1)
    (hPhase : T_9_7_finite_contact_liouville_lift_v1)
    (hRes : T_6_jet_trunc_residue) : T_9_7_actual_finite_rehit_phase_v1 := by
  intro k P a E F N p L A S Y C D Z c hFR hFin hp hW hReg
  let R := E.readout N p
  have hpb := hFin.1.2.2 hp
  have hBuf := (hFin.2.2 N p hp).1
  have hStage := (hFR.1.1.1.2.2.2 p hpb).1 N
  have hCorr := ((hFR.1.2 p hpb N).1).1
  have hSel := hCorr.2.2.1
  have hSrc := hCorr.1
  have hAn := (hFR.2.1 p hpb N).1
  have hFlat := ((hFR.2.2.2.2 p hpb).2 N).2.2.2
  have hray (i : K5Chart) (z : P9Pt) (hz : z ∈ C.chart i) :
      R.rayDomain i z ∈ 𝓝 (0 : ℂ) ∧ L.physicalHitTime 0 i z = 0 ∧
      R.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) := by
    have h := hSel i z hz
    exact ⟨h.1.mem_nhds h.2.2.1, (hReg i z hz).2.2.1, (hFlat i z hz).2.1,
      (hReg i z hz).2.2.2.1⟩
  have hOpen (i : K5Chart) : IsOpen (C.chart i) := by
    rw [← (hStage.2.2.1 i).1]
    exact (hStage.2.1 i i).1
  have hT := hW.2.2.2.1
  have hYA := hW.2.2.2.2.2.2.2.1
  have hPres := hW.2.2.2.2.2.2.2.2.1.mono fun _ h => h.1
  intro i z hz
  let x := ft2RayBase i z
  obtain ⟨hzD, hX, hτ0, _, hHA, hSA, hVA, hNA, hN0, hMet, hH0⟩ := hReg i z hz
  have hRaw0 : R.lift.rayPoint 0 i z (L.physicalHitTime 0 i z) = x := by
    rw [hτ0]
    exact (hFlat i z hz).1
  have hHit0 : hitBase (P.physicalChart i) (L.chartToPhysical 0 i z) = x := by
    have hV := hT.2.2.2.2.2 i z hz
    funext b
    have hb := congrArg (residue N) (hV.2.2.2.2.2.2.2.2.1 b)
    rw [hRes N, hRes N] at hb
    change L.toNormal 0 (L.rayPoint 0 i z (L.physicalHitTime 0 i z)) b = _ at hb
    rw [show L.rayPoint = R.lift.rayPoint from congrArg RawSourceOpticalLift.rayPoint hW.1,
      hRaw0, hN0] at hb
    exact hb.symm
  have hBase : L.toNormal 0 (R.lift.rayPoint 0 i z (L.physicalHitTime 0 i z)) =
      hitBase (P.physicalChart i) (L.chartToPhysical 0 i z) := by
    rw [hRaw0, hN0, hHit0]
  have hSAline : AnalyticAt ℂ (fun ε => L.affineSlope ε i z) 0 :=
    hSA.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hVAline : AnalyticAt ℂ (fun ε => L.projectedVelocityScale ε i z) 0 :=
    hVA.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hXfit : R.lift.rayPoint 0 i z (L.physicalHitTime 0 i z) ∈ ball (0 : MPt) D.pointRadius := by
    rw [hRaw0]
    exact hX
  have hNhit : AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2)
      (0, R.lift.rayPoint 0 i z (L.physicalHitTime 0 i z)) := by
    rw [hRaw0]
    exact hNA
  have hMhit (b d : Index) :
      AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b d)
        (0, L.toNormal 0 (R.lift.rayPoint 0 i z (L.physicalHitTime 0 i z))) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b d)
        (0, hitBase (P.physicalChart i) (L.chartToPhysical 0 i z)) := by
    rw [hRaw0, hN0, hHit0]
    exact hMet b d
  have hHilbert := hHil N P (a.label p) C D L A R C.chart hStage hT hSrc hAn hW.1 hW.2.1
    (fun l => ⟨hOpen l, subset_rfl⟩) hray i z hz
    hXfit hBase hNhit hMhit hHA hVAline hSAline
  have hSlope0 := (hT.2.2.2.2.2 i z hz).2.1
  obtain ⟨hZ, hZ0, hc, hc0, hNear, hContact⟩ :=
    hNorm N P (a.label p) D L A Y i z hBuf hzD hYA hPres hHA hH0 hSA hSlope0 hHilbert
  have hcFlat : c i 0 z = 1 := hc0
  refine ⟨hZ, hZ0, hc, hcFlat, hNear, hContact, ?_⟩
  intro q hq hqz
  apply hPhase N (Z i) (c i) q hq
  · rw [hqz]
    exact hZ
  · rw [hqz]
    exact hc
  · rw [hqz, hcFlat]
    exact one_ne_zero
  · rw [hqz]
    exact hContact

end ProjectiveTwistorEinsteinGerms.Cards

end
