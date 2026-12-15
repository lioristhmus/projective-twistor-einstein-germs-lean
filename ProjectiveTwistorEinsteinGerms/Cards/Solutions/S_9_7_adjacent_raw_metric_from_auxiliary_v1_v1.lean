module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_raw_metric_from_auxiliary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

theorem S_9_7_adjacent_raw_metric_from_auxiliary_v1_v1
    (hTrunc : T_6_jet_trunc_truncate)
    (hRes : T_6_jet_trunc_residue)
    (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_adjacent_raw_metric_from_auxiliary_v1 := by
  intro N C C' R R' x hRead hRead' hx hx' h0 hDensity hAux a b
  let d := fun ε => R.lift.density ε x
  let d' := fun ε => R'.lift.density ε x
  let g := fun ε => R.lift.rawMetric ε x a b
  let g' := fun ε => R'.lift.rawMetric ε x a b
  have hGraph := (hRead.2.2.1.2.2.2.1 x hx)
  have hGraph' := (hRead'.2.2.1.2.2.2.1 x hx')
  have hd : jetTrunc N d' = jetTrunc N d := by
    calc
      _ = restriction N (jetTrunc (N + 1) d') := (hTrunc N (N + 1) (Nat.le_succ N) d').symm
      _ = restriction N (C'.density x) := congrArg (restriction N) hGraph'.1.symm
      _ = C.density x := hDensity
      _ = _ := hGraph.1
  have hd₀ : d 0 = 1 := by
    have h := congrArg (residue N) hGraph.1
    change residue N (C.density x) = residue N (jetTrunc N d) at h
    rw [hRes N, h0] at h
    exact h.symm
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  have hdA : AnalyticAt ℂ d 0 :=
    (hRead.2.2.2.1 x hx).1.comp (f := fun ε : ℂ => (ε, x)) hLine
  have hdA' : AnalyticAt ℂ d' 0 :=
    (hRead'.2.2.2.1 x hx').1.comp (f := fun ε : ℂ => (ε, x)) hLine
  have hgA : AnalyticAt ℂ g 0 :=
    ((hRead.2.2.2.1 x hx).2 a b).comp (f := fun ε : ℂ => (ε, x)) hLine
  have hgA' : AnalyticAt ℂ g' 0 :=
    ((hRead'.2.2.2.1 x hx').2 a b).comp (f := fun ε : ℂ => (ε, x)) hLine
  let d2 := fun ε => d ε ^ 2
  let d2' := fun ε => d' ε ^ 2
  have hD2A : AnalyticAt ℂ d2 0 := hdA.pow 2
  have hD2A' : AnalyticAt ℂ d2' 0 := hdA'.pow 2
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hD2 : jetTrunc N d2' = jetTrunc N d2 := by
    have hL : jetTrunc N d2' = jetTrunc N d' * jetTrunc N d' := by simpa [d2', pow_two] using hMul N hdA' hdA'
    have hR : jetTrunc N d2 = jetTrunc N d * jetTrunc N d := by simpa [d2, pow_two] using hMul N hdA hdA
    exact hL.trans ((congrArg₂ (· * ·) hd hd).trans hR.symm)
  have hProd : jetTrunc N (fun ε => d2' ε * g' ε) = jetTrunc N (fun ε => d2 ε * g ε) :=
    ((hTrunc N (N + 1) (Nat.le_succ N) _).symm.trans
      ((congrArg (restriction N) (hGraph'.2 a b).symm).trans (hTrunc N (N + 1) (Nat.le_succ N) _))).trans
        ((hAux a b).trans (hGraph.2 a b))
  rw [hMul N hD2A' hgA', hMul N hD2A hgA, hD2] at hProd
  have hNe : d2 0 ≠ 0 := by simp [d2, hd₀]
  let J := jetTrunc N (fun ε => (d2 ε)⁻¹)
  have hInv : J * jetTrunc N d2 = 1 :=
    (hCal.1.2.2.2.2.2.2.2.2.2.2.1 N hD2A hNe).1
  have h := congrArg (J * ·) hProd
  simpa only [← mul_assoc, hInv, one_mul] using h

end ProjectiveTwistorEinsteinGerms.Cards

end
