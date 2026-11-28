module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMetricTaylorCurvature
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualMarkedGeodesicChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRadialNormalBridge

open FixedTangent PlaneWaves CoordinateFields ActualSpinTaylor Filter
open ActualCoordinateCalculus ActualMetricCovariantSlotCommutator
open ActualMarkedMetricTaylor (matrixTaylor)
open GenericAnalyticGeodesic GenericGeodesicVelocityJacobian AnalyticRadialLift
open scoped BigOperators Topology

theorem coordinate_partial (i j : Index) (x : Point) :
    coordPartial j (fun y : Point => y i) x = Pi.single (M := fun _ : Index => ℂ) j 1 i := by
  have h := coordPartial_component (fun y : Point => y) x differentiableAt_id j i
  have hD : HasFDerivAt (fun y : Point => y) (ContinuousLinearMap.id ℂ Point) x :=
    hasFDerivAt_id x
  exact h.trans (congrArg (fun L : Point →L[ℂ] Point => L (Pi.single j 1) i) hD.fderiv)

theorem taylor_coordinate (i : Index) :
    taylor (fun x : Point => x i) ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt 0) =
      MvPowerSeries.X i := by
  have hf : AnalyticAt ℂ (fun x : Point => x i) 0 :=
    (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt 0
  apply MvPowerSeries.pderiv.ext
  · intro j
    have hd := taylor_coordPartial (fun x : Point => x i) hf j
    have hc : taylor (coordPartial j (fun x : Point => x i))
        (ActualSpinTaylor.analytic_coordPartial (fun x : Point => x i) hf j) =
        MvPowerSeries.C (Pi.single (M := fun _ : Index => ℂ) j 1 i) :=
      (taylor_germ_eq _ _ (ActualSpinTaylor.analytic_coordPartial _ hf j) analyticAt_const
        (Filter.Eventually.of_forall (coordinate_partial i j))).trans (taylor_constant _)
    have hX : MvPowerSeries.C (Pi.single (M := fun _ : Index => ℂ) j 1 i) =
        MvPowerSeries.pderiv j (MvPowerSeries.X i : Series) := by
      rw [MvPowerSeries.pderiv_X]
      by_cases h : i = j
      · subst j
        simp
      · simp [h]
    exact hd.symm.trans (hc.trans hX)
  · rw [taylor_value (fun x : Point => x i) hf, MvPowerSeries.constantCoeff_X]
    rfl

/-- This is only the transfer step; its actual radial premise must come from the SAME ODE. -/
theorem geodesicNormal_of_actual_radial (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, g x a b = g x b a)
    (hRad : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index, connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0) :
    FormalNormalMetric.GeodesicNormal (matrixTaylor g hg) := by
  intro m
  let Γ := fun a b x => connection g (ordinaryMetricInverse g) x a b m
  have hΓ := fun a b => analyticAt_connection g 0 hg hd a b m
  have hcoord : ∀ a : Index, AnalyticAt ℂ (fun x : Point => x a) 0 :=
    fun a => (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt 0
  let T := fun a b x => Γ a b x * x a * x b
  have hT : ∀ a b, AnalyticAt ℂ (T a b) 0 :=
    fun a b => ((hΓ a b).fun_mul (hcoord a)).fun_mul (hcoord b)
  have hsum : ∀ a, AnalyticAt ℂ (fun x => ∑ b : Index, T a b x) 0 :=
    fun a => Finset.univ.analyticAt_fun_sum (fun b _ => hT a b)
  have hR : AnalyticAt ℂ (fun x => ∑ a : Index, ∑ b : Index, T a b x) 0 :=
    Finset.univ.analyticAt_fun_sum (fun a _ => hsum a)
  have hterm (a b : Index) : taylor (T a b) (hT a b) =
      FormalNormalMetric.christoffel (matrixTaylor g hg) m a b *
        MvPowerSeries.X a * MvPowerSeries.X b := by
    have hp := taylor_mul (Γ a b * (fun x : Point => x a)) (fun x : Point => x b)
      ((hΓ a b).mul (hcoord a)) (hcoord b)
    rw [taylor_mul (Γ a b) (fun x : Point => x a) (hΓ a b) (hcoord a),
      taylor_coordinate a, taylor_coordinate b,
      ActualMetricTaylorCurvature.taylor_connection g hg hd hs a b m] at hp
    exact hp
  have hTaylor : taylor (fun x => ∑ a : Index, ∑ b : Index, T a b x) hR =
      ∑ a : Index, ∑ b : Index,
        FormalNormalMetric.christoffel (matrixTaylor g hg) m a b *
          MvPowerSeries.X a * MvPowerSeries.X b := by
    rw [taylor_finset_sum Finset.univ (fun a x => ∑ b : Index, T a b x) hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [taylor_finset_sum Finset.univ (T a) (hT a)]
    apply Finset.sum_congr rfl
    intro b _
    exact hterm a b
  have hz : taylor (fun x => ∑ a : Index, ∑ b : Index, T a b x) hR = 0 := by
    have he := taylor_germ_eq _ (fun _ : Point => (0 : ℂ)) hR analyticAt_const
      (hRad.mono (fun x hx => hx m))
    exact he.trans ((taylor_constant 0).trans (map_zero _))
  exact hTaylor.symm.trans hz

variable {P : Type*} [NormedAddCommGroup P]

def launchVelocity (E : Point ≃ₗ[ℂ] Point) (h : ℂ) (ξ : Point) : Point :=
  (2 * h⁻¹) • E ξ

def leftInput (q₀ : P) (E : Point ≃ₗ[ℂ] Point) (h : ℂ) (z : Point × ℂ) : Input P :=
  ((q₀, (z.2 / 2) • launchVelocity E h z.1), h)

def rightInput (q₀ : P) (E : Point ≃ₗ[ℂ] Point) (h : ℂ) (z : Point × ℂ) : Input P :=
  ((q₀, launchVelocity E h z.1), (z.2 / 2) * h)

theorem radial_scaling_domain (q₀ : P) (r : ℝ) (h : ℂ)
    (hhr : h ∈ Metric.ball (0 : ℂ) r) (E : Point ≃ₗ[ℂ] Point) :
    ∀ᶠ z in 𝓝 ((0 : Point), (1 : ℂ)),
      leftInput q₀ E h z ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r ∧
      rightInput q₀ E h z ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r ∧ ‖z.2 / 2‖ < 1 := by
  have hn : ‖h‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hhr
  have hhalf : h / 2 ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖h / 2‖ = ‖h‖ / 2 := by rw [norm_div]; norm_num
      _ ≤ ‖h‖ := by linarith [norm_nonneg h]
      _ < r := hn
  have hE : Continuous (E : Point → Point) := by
    simpa only [LinearEquiv.coe_toContinuousLinearEquiv'] using E.toContinuousLinearEquiv.continuous
  have hVel : Continuous (fun z : Point × ℂ => launchVelocity E h z.1) := by
    change Continuous (fun z : Point × ℂ => (2 * h⁻¹ : ℂ) • E z.1)
    exact (continuous_const : Continuous (fun _ : Point × ℂ => (2 * h⁻¹ : ℂ))).smul
      (hE.comp continuous_fst)
  have hL : Continuous (leftInput q₀ E h) :=
    (continuous_const.prodMk ((continuous_snd.div_const 2).smul hVel)).prodMk continuous_const
  have hR : Continuous (rightInput q₀ E h) :=
    (continuous_const.prodMk hVel).prodMk ((continuous_snd.div_const 2).mul continuous_const)
  have hbL : leftInput q₀ E h (0, 1) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r := by
    simpa only [leftInput, launchVelocity, map_zero, smul_zero] using zero_launch_mem_ball q₀ h hhr
  have hbR : rightInput q₀ E h (0, 1) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r := by
    simpa [rightInput, launchVelocity, div_eq_mul_inv, mul_comm] using
      zero_launch_mem_ball q₀ (h / 2) hhalf
  have hN : Continuous (fun z : Point × ℂ => ‖z.2 / 2‖) := (continuous_snd.div_const 2).norm
  have hbN : ‖((1 : ℂ) / 2)‖ < (1 : ℝ) := by norm_num
  filter_upwards [hL.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hbL),
    hR.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hbR),
    hN.continuousAt.tendsto.eventually (gt_mem_nhds hbN)] with z hleft hright hnorm
  exact ⟨hleft, hright, hnorm⟩

/-- A genuine complex t-neighborhood of 1 is obtained using the interior factor t/2. -/
theorem radial_curve_germ (q₀ : P) (r : ℝ) (h : ℂ)
    (hhr : h ∈ Metric.ball (0 : ℂ) r) (E : Point ≃ₗ[ℂ] Point)
    (X : Input P → Point) (χ : Point → Point)
    (hχ : ∀ x, χ x = X ((q₀, h⁻¹ • E x), h))
    (hscale : ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ (q : P) (v : Point) (s : ℂ),
      ((q, t • v), s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      ((q, v), t * s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      X ((q, t • v), s) = X ((q, v), t * s)) :
    ∀ᶠ ξ in 𝓝 (0 : Point), (fun t : ℂ => χ (t • ξ)) =ᶠ[𝓝 (1 : ℂ)]
      (fun t => X ((q₀, launchVelocity E h ξ), (t / 2) * h)) := by
  have hdom := (radial_scaling_domain q₀ r h hhr E).curry_nhds
  filter_upwards [hdom] with ξ hξ
  filter_upwards [hξ] with t ht
  have hv : h⁻¹ • E (t • ξ) = (t / 2) • launchVelocity E h ξ := by
    simp only [launchVelocity, map_smul, smul_smul]
    congr 1
    ring
  rw [hχ, hv]
  exact hscale (t / 2) ht.2.2.le q₀ (launchVelocity E h ξ) h ht.1 ht.2.1

end ProjectiveTwistorEinsteinGerms.ActualRadialNormalBridge
