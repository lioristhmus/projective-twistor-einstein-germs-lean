module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_form_jet_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_spatial_jet_germ_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem jointSpatialSlice (Y : ℂ → P9Pt → P9Pt) (w v : P9Pt) (a : Fin 5)
    (hY : AnalyticAt ℂ (fun p : ℂ × P9Pt => Y p.1 p.2) (0, w)) :
    let S := fun p : ℂ × P9Pt => Y p.1 p.2 a
    AnalyticAt ℂ (fun ε => fderiv ℂ (Y ε) w v a) 0 ∧
    (fun ε => fderiv ℂ S (ε, w) (0, v)) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (Y ε) w v a := by
  intro S
  let pr : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj a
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
    exact (congrArg (fun d : P9Pt →L[ℂ] P9Pt => d v a) hYS).symm
  exact ⟨(hD.comp_of_eq hLine rfl).congr hEq, hEq⟩

theorem S_9_7_contact_form_jet_congruence_v1_v1
    (hSpatial : T_9_7_spatial_jet_germ_congruence_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_contact_form_jet_congruence_v1 := by
  intro N F G z hF hG hJets
  let pr (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hValue {A : ℂ → P9Pt → P9Pt}
      (hA : AnalyticAt ℂ (fun p : ℂ × P9Pt => A p.1 p.2) (0, z)) (i : Fin 5) :
      AnalyticAt ℂ (fun ε => A ε z i) 0 :=
    (((pr i).analyticAt _).comp hA).comp_of_eq hLine rfl
  have hZ : z ∈ {w | jetTruncVec N (fun ε => F ε w) = jetTruncVec N (fun ε => G ε w)} :=
    mem_of_mem_nhds hJets
  have hValEq (i : Fin 5) :
      jetTrunc N (fun ε => F ε z i) = jetTrunc N (fun ε => G ε z i) :=
    congrArg (fun v : Fin 5 → JetAlgebra N => v i)
      (show jetTruncVec N (fun ε => F ε z) = jetTruncVec N (fun ε => G ε z) from hZ)
  have hCong := hCal.1.2.1
  have hAdd := hCal.1.2.2.2.2.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hForm (v : P9Pt) :
      jetTrunc N (fun ε => k5Alpha (F ε z) (fderiv ℂ (F ε) z v)) =
        jetTrunc N (fun ε => k5Alpha (G ε z) (fderiv ℂ (G ε) z v)) := by
    have hDF (i : Fin 5) := (jointSpatialSlice F z v i hF).1
    have hDG (i : Fin 5) := (jointSpatialSlice G z v i hG).1
    have hDer (i : Fin 5) :
        jetTrunc N (fun ε => fderiv ℂ (F ε) z v i) =
          jetTrunc N (fun ε => fderiv ℂ (G ε) z v i) := by
      have h := hSpatial P9Pt N (fun p => F p.1 p.2 i) (fun p => G p.1 p.2 i) z
        (((pr i).analyticAt _).comp hF) (((pr i).analyticAt _).comp hG)
        (hJets.mono fun _ hw => congrArg (fun x : Fin 5 → JetAlgebra N => x i) hw) v
      exact (hCong N (jointSpatialSlice F z v i hF).2).symm.trans
        (h.trans (hCong N (jointSpatialSlice G z v i hG).2))
    let C (A : ℂ → P9Pt → P9Pt) (i : Fin 5) :=
      jetTrunc N (fun ε => A ε z i)
    let K (A : ℂ → P9Pt → P9Pt) (i : Fin 5) :=
      jetTrunc N (fun ε => fderiv ℂ (A ε) z v i)
    have hEval (A : ℂ → P9Pt → P9Pt)
        (hA : AnalyticAt ℂ (fun p : ℂ × P9Pt => A p.1 p.2) (0, z))
        (hA' : ∀ i : Fin 5, AnalyticAt ℂ (fun ε => fderiv ℂ (A ε) z v i) 0) :
          jetTrunc N (fun ε => k5Alpha (A ε z) (fderiv ℂ (A ε) z v)) =
            K A 0 + C A 2 * K A 1 + C A 3 * K A 4 := by
      unfold k5Alpha
      have h₂ := (hValue hA 2).fun_mul (hA' 1)
      rw [hAdd N ((hA' 0).fun_add h₂) ((hValue hA 3).fun_mul (hA' 4)),
        hAdd N (hA' 0) h₂, hMul N (hValue hA 2) (hA' 1), hMul N (hValue hA 3) (hA' 4)]
    rw [hEval F hF hDF, hEval G hG hDG]
    simp only [C, K, hValEq, hDer]
  refine ⟨hForm, ?_⟩
  intro c d hC hD
  let e : P9Pt := Pi.single 0 1
  have hE : k5Alpha z e = 1 := by norm_num [e, k5Alpha, Pi.single_apply]
  have h := hForm e
  rw [hC e, hD e, hE, map_one, mul_one, mul_one] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards

end
