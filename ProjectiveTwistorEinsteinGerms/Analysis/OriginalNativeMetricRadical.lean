module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeVerticalBasicness

/-!
The radical of the actual native metric is exactly the actual vertical kernel.
The inverse coframe supplies every horizontal test vector, and the SAME eta
inverse proves the converse. The original-input endpoint bundles this with
the derived varying-field Lie identities; no quotient is claimed yet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeMetricRadical

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeCartanStructure OriginalIndexSpinTenCoefficientBasisR1
open OriginalRecordTenCoordinateRoundtripR1 OriginalConstantBasisDataJacobiR1
open ActualBilinearMetricDerivative OriginalNativeVerticalBasicness Matrix
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

theorem theta_inverse_horizontal (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) (w : Point) :
    theta C x (inverseCoframe C x (tenCoordinates w 0)) = w := by
  have hzero : EtaSkew (0 : Matrix Index Index ℂ) := by
    intro i j
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have he := congrArg (fun T : End => T (tenCoordinates w 0)) (coframe_inverse C x h)
  have hs : (theta C x (inverseCoframe C x (tenCoordinates w 0)),
      omega C x (inverseCoframe C x (tenCoordinates w 0))) = (w, 0) := by
    rw [split_apply]
    change tenObject (coframe C x (inverseCoframe C x (tenCoordinates w 0))) = (w, 0)
    rw [show coframe C x (inverseCoframe C x (tenCoordinates w 0)) = tenCoordinates w 0 from he]
    exact tenObject_tenCoordinates w 0 hzero
  exact congrArg Prod.fst hs

/-- Actual transverse nondegeneracy: no extra radical witness is supplied. -/
theorem nativeMetric_radical_iff (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    (∀ v : Column, nativeMetric C x u v = 0) ↔ theta C x u = 0 := by
  constructor
  · intro hu
    funext p
    let w : Point := metric *ᵥ Pi.single p (1 : ℂ)
    have hp := hu (inverseCoframe C x (tenCoordinates w 0))
    rw [nativeMetric, theta_inverse_horizontal C x h w, pair_eq_dot] at hp
    have hw : metric *ᵥ w = Pi.single p (1 : ℂ) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, metric_mul_self, Matrix.one_mulVec]
    rw [hw] at hp
    simpa only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using hp
  · intro hu v
    simp only [nativeMetric, hu, pair, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero]

/-- Original-input infinitesimal basicness together with exact vertical and
radical descriptions, all on one constructed positive domain. -/
theorem exists_original_native_metric_basicness (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      ∀ x ∈ Metric.ball (0 : Column) r,
        (∀ u : Column, theta C x u = 0 ↔
          ∃ B : Matrix Index Index ℂ, EtaSkew B ∧ u = verticalField C B x) ∧
        (∀ u : Column, (∀ v : Column, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
        ∀ B : Matrix Index Index ℂ, EtaSkew B →
          AnalyticAt ℂ (verticalField C B) x ∧ theta C x (verticalField C B x) = 0 ∧
          omegaMatrix C x (verticalField C B x) = B ∧
          (∀ u : Column, lieTheta C (verticalField C B) x u = -matrixAction B (theta C x u)) ∧
          (∀ u v : Column, lieMetric C (verticalField C B) x u v = 0) ∧
          (∀ v : Column, nativeMetric C x (verticalField C B x) v = 0) := by
  obtain ⟨C, hConstructed, hC, r₀, hr₀, hr₀C, hBasic⟩ :=
    exists_original_infinitesimal_basicness R M hR hM X₀ hX₀
  obtain ⟨r₁, hr₁, _, _, hInv⟩ := exists_inverse_radius C
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hrC : r ≤ C.radius := (min_le_left r₀ r₁).trans hr₀C
  refine ⟨C, hConstructed, hC, r, hr, hrC, ?_⟩
  intro x hx
  have hx₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hx
  have hx₁ := Metric.ball_subset_ball (min_le_right r₀ r₁) hx
  have hs := (hInv x hx₁).1
  exact ⟨(fun u => theta_kernel_iff C x u hs), (fun u => nativeMetric_radical_iff C x u hs),
    hBasic x hx₀⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeMetricRadical
