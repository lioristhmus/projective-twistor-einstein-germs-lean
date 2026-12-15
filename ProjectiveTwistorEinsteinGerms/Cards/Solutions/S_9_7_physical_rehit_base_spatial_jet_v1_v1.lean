module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_physical_rehit_base_spatial_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem jointSpatialSlice (Y : ℂ → P9Pt → MPt) (w v : P9Pt) (a : Index)
    (hY : AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 p.2) (0, w)) :
    let S := fun p : ℂ × P9Pt => Y p.1 p.2 a
    AnalyticAt ℂ (fun ε => fderiv ℂ (Y ε) w v a) 0 ∧
    (fun ε => fderiv ℂ S (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (Y ε) w v a := by
  intro S
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, w)) 0 := analyticAt_id.prod analyticAt_const
  have hS : AnalyticAt ℂ S (0, w) := (pr.analyticAt _).comp hY
  have hD :
      AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ S p (0, v)) (0, w) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hS.fderiv
  have hEq : (fun ε => fderiv ℂ S (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (Y ε) w v a := by
    filter_upwards [hLine.continuousAt.eventually hY.eventually_analyticAt] with ε hε
    have hL : HasFDerivAt (fun z : P9Pt => (ε, z))
        ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt)) w :=
      (hasFDerivAt_const ε w).prodMk (hasFDerivAt_id w)
    have hYS := (hε.differentiableAt.hasFDerivAt.comp w hL).fderiv
    have hYS' := (pr.hasFDerivAt.comp (ε, w) hε.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (pr ∘ fun p : ℂ × P9Pt => Y p.1 p.2) (ε, w) (0, v) =
      fderiv ℂ (Y ε) w v a
    rw [hYS']
    exact (congrArg (fun d : P9Pt →L[ℂ] MPt => d v a) hYS).symm
  exact ⟨(hD.comp_of_eq hLine rfl).congr hEq, hEq⟩

theorem S_9_7_physical_rehit_base_spatial_jet_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_physical_rehit_base_spatial_jet_v1 := by
  intro N P Λ C D L A R hC hTr i w hw X Y Y' hY hY' v a
  let G := fun p : ℂ × P9Pt => Y p.1 p.2 a
  let H := fun p : ℂ × P9Pt => Y' p.1 p.2 a
  let E := fun p : ℂ × P9Pt => G p - H p
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  have hG : AnalyticAt ℂ G (0, w) := (pr.analyticAt _).comp hY
  have hH : AnalyticAt ℂ H (0, w) := (pr.analyticAt _).comp hY'
  have hE : AnalyticAt ℂ E (0, w) := hG.fun_sub hH
  have hw' : w ∈ C.overlap i i := by rwa [(hC.2.2.1 i).1]
  have hNd : ∀ᶠ z in 𝓝 w, z ∈ C.chart i := by
    rw [← (hC.2.2.1 i).1]
    exact (hC.2.1 i i).1.mem_nhds hw'
  have hJet : ∀ᶠ z in 𝓝 w,
      jetTrunc N (fun ε => G (ε, z)) = jetTrunc N (fun ε => H (ε, z)) :=
    hNd.mono fun z hz => by
      obtain ⟨_, _, _, _, _, _, _, _, hBase, _⟩ := hTr.2.2.2.2.2 i z hz
      exact hBase a
  have hT : ContinuousAt (fun z : P9Pt => ((0 : ℂ), z)) w :=
    continuousAt_const.prodMk continuousAt_id
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hEzero : ∀ᶠ z in 𝓝 w, jetTrunc N (fun ε => E (ε, z)) = 0 := by
    filter_upwards [hJet, hT.eventually hG.eventually_analyticAt,
      hT.eventually hH.eventually_analyticAt] with z hz hg hh
    have hL : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
    have hGZ : AnalyticAt ℂ (fun ε => G (ε, z)) 0 := hg.comp_of_eq hL rfl
    have hHZ : AnalyticAt ℂ (fun ε => H (ε, z)) 0 := hh.comp_of_eq hL rfl
    change jetTrunc N (fun ε => G (ε, z) - H (ε, z)) = 0
    rw [hSub N hGZ hHZ, hz, sub_self]
  have hLocal := hCal.2.1.2.2.2.2.2.2.1 (ι := Fin 5) N E w hE hEzero v
  have hIn : w ∈ {z : P9Pt | jetTrunc N (fun ε => fderiv ℂ E (ε, z) (0, v)) = 0} :=
    mem_of_mem_nhds hLocal
  have hZero : jetTrunc N (fun ε => fderiv ℂ E (ε, w) (0, v)) = 0 := hIn
  let K := fun (ε : ℂ) => fderiv ℂ (Y ε) w v a
  let K' := fun (ε : ℂ) => fderiv ℂ (Y' ε) w v a
  obtain ⟨hK, hK'Eq⟩ := jointSpatialSlice Y w v a hY
  obtain ⟨hK', hKEq'⟩ := jointSpatialSlice Y' w v a hY'
  have hAW : ContinuousAt (fun ε : ℂ => (ε, w)) 0 := continuousAt_id.prodMk continuousAt_const
  have hEq :
      (fun ε => fderiv ℂ E (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => K ε - K' ε := by
    filter_upwards [hAW.eventually hG.eventually_analyticAt, hAW.eventually hH.eventually_analyticAt,
      hK'Eq, hKEq'] with ε hg hh heq heq'
    have hED := (hg.differentiableAt.hasFDerivAt.fun_sub hh.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ E (ε, w) = _ at hED
    rw [hED]
    change fderiv ℂ G (ε, w) (0, v) - fderiv ℂ H (ε, w) (0, v) = K ε - K' ε
    exact congrArg₂ (· - ·) heq heq'
  rw [hCal.1.2.1 N hEq, hSub N hK hK'] at hZero
  exact sub_eq_zero.mp hZero

end ProjectiveTwistorEinsteinGerms.Cards

end
