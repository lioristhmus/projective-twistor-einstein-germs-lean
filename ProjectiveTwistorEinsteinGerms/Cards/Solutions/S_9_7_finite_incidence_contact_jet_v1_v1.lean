module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_incidence_contact_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_9_7_finite_incidence_contact_jet_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_incidence_contact_jet_v1 := by
  intro N J w hJ hInc v
  let proj (s : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj s
  obtain ⟨_, hCong, hConst, _, _, hAdd, hMul, _, hSub, _⟩ := hCal.1
  have hSpatial := hCal.2.1.2.2.2.2.2.2.1 (ι := Fin 5)
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, w)) 0 := analyticAt_id.prod analyticAt_const
  have hPoint (s : Fin 5) : AnalyticAt ℂ (fun ε => J (ε, w) s) 0 :=
    ((proj s).analyticAt _).comp_of_eq (hJ.comp_of_eq hLine rfl) rfl
  have hPointJet (s : Fin 5) :
      jetTrunc N (fun ε => J (ε, w) s) = algebraMap ℂ (JetAlgebra N) (w s) :=
    ((mem_of_mem_nhds hInc) : ∀ s : Fin 5, _) s
  let D := fun (s : Fin 5) (ε : ℂ) => fderiv ℂ (fun z => J (ε, z)) w v s
  have hSpatialSlice (s : Fin 5) :
      (fun ε => fderiv ℂ (fun p : ℂ × P9Pt => J p s) (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] D s := by
    filter_upwards [hLine.continuousAt.eventually hJ.eventually_analyticAt] with ε hε
    have hs : HasFDerivAt (fun z : P9Pt => (ε, z))
        ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt)) w :=
      (hasFDerivAt_const ε w).prodMk (hasFDerivAt_id w)
    have hS := hε.differentiableAt.hasFDerivAt.comp w hs
    have hVcomp := ((proj s).hasFDerivAt.comp
      (ε, w) hε.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ ((proj s) ∘ J) (ε, w) (0, v) = D s ε
    rw [hVcomp]
    exact (congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v s) hS.fderiv).symm
  have hDeriv (s : Fin 5) : AnalyticAt ℂ (D s) 0 := by
    let V := fun p : ℂ × P9Pt => J p s
    have hV : AnalyticAt ℂ V (0, w) :=
      ((proj s).analyticAt _).comp hJ
    have hE : AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ V p (0, v)) (0, w) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hV.fderiv
    exact (hE.comp_of_eq hLine rfl).congr (hSpatialSlice s)
  have hDerivJet (s : Fin 5) :
      jetTrunc N (D s) = algebraMap ℂ (JetAlgebra N) (v s) := by
    let E := fun p : ℂ × P9Pt => J p s - p.2 s
    have hProj : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2 s) (0, w) :=
      ((proj s).analyticAt _).comp analyticAt_snd
    have hFun : AnalyticAt ℂ (fun p : ℂ × P9Pt => J p s) (0, w) :=
      ((proj s).analyticAt _).comp hJ
    have hEa : AnalyticAt ℂ E (0, w) := hFun.fun_sub hProj
    have hEzero : ∀ᶠ z in 𝓝 w, jetTrunc N (fun ε => E (ε, z)) = 0 := by
      have hConstLine : ContinuousAt (fun z : P9Pt => ((0 : ℂ), z)) w :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hInc, hConstLine.eventually hFun.eventually_analyticAt] with z hz hza
      have hZLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
      change jetTrunc N (fun ε => J (ε, z) s - z s) = 0
      have hZAnalytic : AnalyticAt ℂ (fun ε => J (ε, z) s) 0 := hza.comp_of_eq hZLine rfl
      rw [hSub N hZAnalytic analyticAt_const, hz s, hConst N, sub_self]
    have hIn : w ∈ {y : P9Pt | jetTrunc N (fun ε => fderiv ℂ E (ε, y) (0, v)) = 0} :=
      mem_of_mem_nhds (hSpatial N E w hEa hEzero v)
    have hEye : jetTrunc N (fun ε => fderiv ℂ E (ε, w) (0, v)) = 0 := hIn
    have hEq : (fun ε => fderiv ℂ E (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => D s ε - v s := by
      filter_upwards [hLine.continuousAt.eventually hFun.eventually_analyticAt,
        hSpatialSlice s] with ε hε hSlice
      have hProjDeriv : HasFDerivAt (fun p : ℂ × P9Pt => p.2 s)
          ((proj s).comp (ContinuousLinearMap.snd ℂ ℂ P9Pt))
          (ε, w) := ((proj s).comp (ContinuousLinearMap.snd ℂ ℂ P9Pt)).hasFDerivAt
      have hED := (hε.differentiableAt.hasFDerivAt.fun_sub hProjDeriv).fderiv
      change fderiv ℂ E (ε, w) = _ at hED
      rw [hED]
      change fderiv ℂ (fun p : ℂ × P9Pt => J p s) (ε, w) (0, v) - v s = D s ε - v s
      rw [hSlice]
    rw [hCong N hEq, hSub N (hDeriv s) analyticAt_const, hConst N] at hEye
    exact sub_eq_zero.mp hEye
  let G := fun ε => D 0 ε + J (ε, w) 2 * D 1 ε
  have hG : AnalyticAt ℂ G 0 := (hDeriv 0).fun_add ((hPoint 2).fun_mul (hDeriv 1))
  change jetTrunc N (fun ε => G ε + J (ε, w) 3 * D 4 ε) = _
  rw [hAdd N hG ((hPoint 3).fun_mul (hDeriv 4)), hMul N (hPoint 3) (hDeriv 4)]
  unfold G
  rw [hAdd N (hDeriv 0) ((hPoint 2).fun_mul (hDeriv 1)), hMul N (hPoint 2) (hDeriv 1),
    hDerivJet 0, hPointJet 2, hDerivJet 1, hPointJet 3, hDerivJet 4]
  simp only [k5Alpha, map_add, map_mul]

end ProjectiveTwistorEinsteinGerms.Cards

end
