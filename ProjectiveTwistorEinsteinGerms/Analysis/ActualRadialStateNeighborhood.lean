module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalIsometryRadialODE

/-!
Actual position/velocity lifts stay in a common state neighborhood for every
unit scalar time. Joint continuity at (0,0) supplies the uniform small input;
neither a changed norm nor a caller-supplied uniform bound is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRadialStateNeighborhood

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback Filter
open scoped Topology BigOperators

def stateLift (F : Point → Point) (z : Point × Point) : Point × Point :=
  (F z.1, (jacobian F z.1).mulVec z.2)

theorem analyticAt_stateLift (F : Point → Point) (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (stateLift F) (0 : Point × Point) := by
  refine (hF.comp (f := fun z : Point × Point => z.1) analyticAt_fst).prod ?_
  apply AnalyticAt.pi
  intro p
  change AnalyticAt ℂ (fun z : Point × Point => ∑ b : Index, jacobian F z.1 p b * z.2 b) 0
  apply Finset.analyticAt_fun_sum
  intro b _
  have hJ : AnalyticAt ℂ (fun z : Point × Point => jacobian F z.1 p b) 0 :=
    (ActualCoordinateCalculus.jacobian_analytic_at F 0 hF p b).comp_of_eq
      (analyticAt_fst : AnalyticAt ℂ (fun z : Point × Point => z.1) 0) rfl
  have hv : AnalyticAt ℂ (fun z : Point × Point => z.2 b) 0 :=
    ((ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).analyticAt (0 : Point)).comp_of_eq
      (analyticAt_snd : AnalyticAt ℂ (fun z : Point × Point => z.2) 0) rfl
  exact hJ.fun_mul hv

theorem norm_unit_smul_le (v : Point) (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖t • v‖ ≤ ‖v‖ := by
  rw [norm_smul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg v)

theorem eventually_unit_radial {P : Point → Prop} (hP : ∀ᶠ x in 𝓝 (0 : Point), P x) :
    ∀ᶠ v in 𝓝 (0 : Point), ∀ t : ℂ, ‖t‖ ≤ 1 → P (t • v) := by
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hP
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with v hv
  intro t ht
  apply hsub
  simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
  exact (norm_unit_smul_le v t ht).trans_lt hv

theorem eventually_radial_state_mem (F : Point → Point) (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ v in 𝓝 (0 : Point), ∀ t : ℂ, ‖t‖ ≤ 1 →
      stateLift F (t • v, v) ∈ Metric.ball (0 : Point × Point) r := by
  have ht : Tendsto (stateLift F) (𝓝 (0 : Point × Point)) (𝓝 (0 : Point × Point)) := by
    simpa only [stateLift, Prod.fst_zero, Prod.snd_zero, hF0, Matrix.mulVec_zero,
      Prod.mk_zero_zero] using (analyticAt_stateLift F hF).continuousAt.tendsto
  obtain ⟨delta, hdelta, hsub⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (Metric.ball_mem_nhds (0 : Point × Point) hr))
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hdelta] with v hv
  intro t ht
  apply hsub
  simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
  change max ‖t • v‖ ‖v‖ < delta
  exact max_lt_iff.mpr ⟨(norm_unit_smul_le v t ht).trans_lt hv, hv⟩

theorem eventually_radial_pair_mem (r : ℝ) (hr : 0 < r) :
    ∀ᶠ v in 𝓝 (0 : Point), ∀ t : ℂ, ‖t‖ ≤ 1 →
      (t • v, v) ∈ Metric.ball (0 : Point × Point) r := by
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with v hv
  intro t ht
  simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
  change max ‖t • v‖ ‖v‖ < r
  exact max_lt_iff.mpr ⟨(norm_unit_smul_le v t ht).trans_lt hv, hv⟩

end ProjectiveTwistorEinsteinGerms.ActualRadialStateNeighborhood
