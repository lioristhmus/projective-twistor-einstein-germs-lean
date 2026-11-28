module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_iteratedFDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private def ampCircleWeight (k : ℕ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ (k + 1))⁻¹

private theorem ampCircleWeight_diff {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    DifferentiableAt ℂ (ampCircleWeight k) z :=
  (differentiableAt_const _).mul ((differentiableAt_id.pow (k + 1)).inv (pow_ne_zero _ hz))

private theorem ampSpatialSection_deriv
    (hAffine : T_holo_iteratedFDeriv_comp_affine) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (r : ℝ) (F : ℂ × E → ℂ) (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U))
    (m : ℕ) (x : E) (hx : x ∈ U) (v : Fin m → E) (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
    iteratedFDeriv ℂ m (fun y => F (z, y)) x v =
      iteratedFDeriv ℂ m F (z, x) (fun i => ((0 : ℂ), v i)) := by
  have h := hAffine E (ℂ × E) F (Metric.ball (0 : ℂ) r ×ˢ U)
    (ContinuousLinearMap.inr ℂ ℂ E) (z, 0) x m (Metric.isOpen_ball.prod hU)
    hF.contDiffOn_of_completeSpace (by simpa using mk_mem_prod hz hx) v
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using h

theorem S_6_amp_coeff_spatial_deriv_v1
    (hCauchy : T_6_jet_amp_coeff_circle) (hOsgood : T_holo_osgood)
    (hCircle : T_holo_circle_integral_differentiable)
    (hCircleDeriv : T_holo_circle_integral_iteratedFDeriv)
    (hAffine : T_holo_iteratedFDeriv_comp_affine) : T_6_amp_coeff_spatial_deriv := by
  intro E _ _ _ U r F hU hr hF
  let R := r / 2
  let W : Set (E × ℂ) := U ×ˢ (Metric.ball (0 : ℂ) r \ {0})
  let G (k : ℕ) (p : E × ℂ) : ℂ := ampCircleWeight k p.2 * F (p.2, p.1)
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  have hDisk : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hRr
  have hW : IsOpen W := hU.prod (Metric.isOpen_ball.sdiff isClosed_singleton)
  have hSurface : U ×ˢ Metric.sphere (0 : ℂ) |R| ⊆ W := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm] at hz
    refine ⟨hx, mem_ball_zero_iff.mpr (by simpa only [hz] using hRr), fun h0 => ?_⟩
    simp only [mem_singleton_iff] at h0
    exact hR.ne' (by simpa only [h0, norm_zero] using hz.symm)
  have hG (k : ℕ) : DifferentiableOn ℂ (G k) W := by
    intro p hp
    have hz : p.2 ≠ 0 := fun he => hp.2.2 (mem_singleton_iff.mpr he)
    have hw := (ampCircleWeight_diff hz k).comp p differentiable_snd.differentiableAt
    have hSwap : DifferentiableAt ℂ (fun p : E × ℂ => (p.2, p.1)) p := by fun_prop
    have hFp := (hF (p.2, p.1) ⟨hp.2.1, hp.1⟩).differentiableAt.comp p hSwap
    exact (hw.mul hFp).differentiableWithinAt
  have hSlice (x : E) (hx : x ∈ U) :
      DifferentiableOn ℂ (fun z => F (z, x)) (Metric.closedBall 0 R) := by
    intro z hz
    have hPair : DifferentiableAt ℂ (fun z : ℂ => (z, x)) z := by fun_prop
    exact ((hF (z, x) ⟨hDisk hz, hx⟩).differentiableAt.comp z hPair).differentiableWithinAt
  have hCoeff (k : ℕ) : EqOn (fun x => ampTaylorCoeff (fun z => F (z, x)) k)
      (fun x => circleIntegral (fun z => G k (x, z)) 0 R) U :=
    fun x hx => hCauchy _ R hR (hSlice x hx) k
  refine ⟨fun k => ?_, fun k m x hx v => ?_⟩
  · have hInt := hCircle E U (fun x z => G k (x, z)) 0 R hU
      ((hG k).continuousOn.mono hSurface) (fun z hz => by
        intro x hx
        have hPair : DifferentiableAt ℂ (fun y : E => (y, z)) x := by fun_prop
        exact (((hG k).differentiableAt (hW.mem_nhds (hSurface ⟨hx, hz⟩))).comp x
          hPair).differentiableWithinAt)
    exact hOsgood E U _ hU (hInt.congr (fun x hx => hCoeff k hx))
  · have hNear : (fun y => ampTaylorCoeff (fun z => F (z, y)) k) =ᶠ[𝓝 x]
        (fun y => circleIntegral (fun z => G k (y, z)) 0 R) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hCoeff k hy
    have hAnalyticD : AnalyticOnNhd ℂ
        (fun p : ℂ × E => iteratedFDeriv ℂ m F p (fun i => ((0 : ℂ), v i)))
        (Metric.ball (0 : ℂ) r ×ˢ U) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => ℂ × E) ℂ
        (fun i => ((0 : ℂ), v i))).comp_analyticOnNhd (hF.iteratedFDeriv m)
    have hDSlice : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ m (fun y => F (z, y)) x v)
        (Metric.closedBall 0 R) := by
      refine (hAnalyticD.differentiableOn.comp
        (by fun_prop : Differentiable ℂ (fun z : ℂ => (z, x))).differentiableOn
        (fun z hz => ⟨hDisk hz, hx⟩)).congr ?_
      intro z hz
      exact ampSpatialSection_deriv hAffine U r F hU hF m x hx v z (hDisk hz)
    rw [(hNear.iteratedFDeriv ℂ m).eq_of_nhds,
      hCircleDeriv E U W (G k) 0 R hU hW hSurface (hG k) m x hx v,
      hCauchy _ R hR hDSlice k]
    refine circleIntegral.integral_congr hR.le (fun z hz => ?_)
    have hzr : z ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact mem_ball_zero_iff.mpr (by simpa only [hz] using hRr)
    have hPair : AnalyticAt ℂ (fun y : E => (z, y)) x := analyticAt_const.prod analyticAt_id
    have hCD : ContDiffAt ℂ m (fun y => F (z, y)) x :=
      ((hF (z, x) ⟨hzr, hx⟩).comp (f := fun y => (z, y)) hPair).contDiffAt
    change iteratedFDeriv ℂ m (fun y => ampCircleWeight k z • F (z, y)) x v =
      ampCircleWeight k z • iteratedFDeriv ℂ m (fun y => F (z, y)) x v
    simp only [iteratedFDeriv_const_smul_apply' hCD, smul_apply]

end ProjectiveTwistorEinsteinGerms.Cards
