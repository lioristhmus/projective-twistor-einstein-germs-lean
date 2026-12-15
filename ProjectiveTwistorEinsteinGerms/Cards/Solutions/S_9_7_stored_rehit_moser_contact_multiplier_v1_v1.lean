module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_moser_contact_multiplier_v1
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

theorem S_9_7_stored_rehit_moser_contact_multiplier_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_stored_rehit_moser_contact_multiplier_v1 := by
  intro N P Λ D L A Y i z H M Z slope μ sg h hMoser hGauge hZ hM hSlope hSlope₀ hμ hHil c
  have hsg : sg ≠ 0 := by
    change generationHilbertFrameSign i ≠ 0
    unfold generationHilbertFrameSign
    split_ifs <;> norm_num
  have hDom : ∀ᶠ ε in 𝓝 (0 : ℂ), Z ε z ∈ D.chart i := hGauge.mono fun _ h => h.1
  have hMoser0 : (0 : ℂ) ∈ {ε | IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε)} := mem_of_mem_nhds hMoser
  have hz0 : Z 0 z ∈ D.chart i := by
    have hzMem : (0 : ℂ) ∈ {ε | Z ε z ∈ D.chart i} := mem_of_mem_nhds hDom
    exact hzMem
  obtain ⟨_, _, hPres0⟩ := (show IsPrescribedMoser P
    (generationRayForms (generationPhysicalRay P Λ L A 0)) D (Y 0) from hMoser0)
  have hμ0 : μ 0 ≠ 0 := by
    intro hz
    have hp := (hPres0 i (Z 0 z) hz0).2.2.2.2.1
    change μ 0 * _ = 1 at hp
    rw [hz, zero_mul] at hp
    exact zero_ne_one hp
  let slopeMoser := fun ε : ℂ => slope ε * μ ε
  have hP : AnalyticAt ℂ slopeMoser 0 := hSlope.fun_mul hμ
  have hP0 : slopeMoser 0 ≠ 0 := mul_ne_zero hSlope₀ hμ0
  have hc : AnalyticAt ℂ c 0 := analyticAt_const.div hP hP0
  refine ⟨hc, div_ne_zero hsg hP0, ?_⟩
  intro v
  let α := fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z v)
  let β := fun ε => slope ε * h ε (H ε z) (fderiv ℂ (H ε) z v)
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hZline : AnalyticAt ℂ (fun ε => Z ε z) 0 := hZ.comp_of_eq hLine rfl
  have hArg : AnalyticAt ℂ (fun ε => (ε, Z ε z)) 0 := analyticAt_id.prod hZline
  have hα : AnalyticAt ℂ α 0 := by
    let pr (s : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj s
    have hpoint (s : Fin 5) : AnalyticAt ℂ (fun ε => Z ε z s) 0 :=
      ((pr s).analyticAt _).comp_of_eq hZline rfl
    have hv (s : Fin 5) : AnalyticAt ℂ (fun ε => fderiv ℂ (Z ε) z v s) 0 :=
      (jointSpatialSlice Z z v s hZ).1
    exact ((hv 0).fun_add ((hpoint 2).fun_mul (hv 1))).fun_add ((hpoint 3).fun_mul (hv 4))
  have hIdentity : (fun ε => slopeMoser ε * α ε) =ᶠ[𝓝 (0 : ℂ)] (fun ε => sg * β ε) := by
    filter_upwards [hMoser, hGauge, hLine.continuousAt.eventually hZ.eventually_analyticAt,
      hArg.continuousAt.eventually hM.eventually_analyticAt] with ε hME hGE hZE hp
    have hL : AnalyticAt ℂ (fun w : P9Pt => (ε, w)) z :=
      analyticAt_const.prod analyticAt_id
    have hL' : AnalyticAt ℂ (fun w : P9Pt => (ε, w)) (Z ε z) :=
      analyticAt_const.prod analyticAt_id
    have hZd : DifferentiableAt ℂ (Z ε) z := (hZE.comp_of_eq hL rfl).differentiableAt
    have hMd : DifferentiableAt ℂ (M ε) (Z ε z) := (hp.comp_of_eq hL' rfl).differentiableAt
    have hChain := (hMd.hasFDerivAt.comp z hZd.hasFDerivAt).fderiv
    have hLoc : H ε =ᶠ[𝓝 z] M ε ∘ Z ε := hGE.2
    have hHitMem : z ∈ {w : P9Pt | H ε w = M ε (Z ε w)} := mem_of_mem_nhds hGE.2
    have hHit : H ε z = M ε (Z ε z) := hHitMem
    have hDir : fderiv ℂ (H ε) z v = fderiv ℂ (M ε) (Z ε z) (fderiv ℂ (Z ε) z v) :=
      congrArg (fun Q : P9Pt →L[ℂ] P9Pt => Q v) (hLoc.fderiv_eq.trans hChain)
    obtain ⟨_, _, hPres⟩ := hME
    have hForm := (hPres i (Z ε z) hGE.1).2.2.2.1 (fderiv ℂ (Z ε) z v)
    change sg * h ε (M ε (Z ε z)) (fderiv ℂ (M ε) (Z ε z) (fderiv ℂ (Z ε) z v)) =
      μ ε * k5AlphaCLM (Z ε z) (fderiv ℂ (Z ε) z v) at hForm
    have he : k5AlphaCLM (Z ε z) (fderiv ℂ (Z ε) z v) = α ε := by
      simp [k5AlphaCLM, k5Alpha, α]
    rw [← hHit, ← hDir, he] at hForm
    change slope ε * μ ε * α ε = sg * (slope ε * h ε (H ε z) (fderiv ℂ (H ε) z v))
    rw [mul_assoc, ← hForm]
    ring
  have hβ : AnalyticAt ℂ β 0 := by
    have hA : AnalyticAt ℂ (fun ε => slopeMoser ε * α ε / sg) 0 :=
      (hP.fun_mul hα).div analyticAt_const hsg
    refine hA.congr ?_
    filter_upwards [hIdentity] with ε he
    change slopeMoser ε * α ε = sg * β ε at he
    rw [he, mul_comm sg, mul_div_cancel_right₀ _ hsg]
  have hPoint : α =ᶠ[𝓝 (0 : ℂ)] fun ε => c ε * β ε := by
    filter_upwards [hIdentity, hP.continuousAt.eventually_ne hP0] with ε he hne
    change slopeMoser ε * α ε = sg * β ε at he
    change α ε = (sg / slopeMoser ε) * β ε
    apply (mul_left_cancel₀ hne)
    rw [he]
    field_simp
  have hCong := hCal.1.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  change jetTrunc N α = jetTrunc N c * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)
  rw [hCong N hPoint, hMul N hc hβ, hHil v]

end ProjectiveTwistorEinsteinGerms.Cards

end
