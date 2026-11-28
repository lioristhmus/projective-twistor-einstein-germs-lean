module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeMetricRadical
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The actual native vertical kernel has complex dimension six and is closed
under the ordinary coordinate Lie bracket. Both varying-field evaluations
are differentiated; involutivity and a quotient are not assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalDistribution

open FixedTangent PlaneWaves SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeCartanStructure OriginalIndexSpinTenCoefficientBasisR1
open OriginalConstantBasisDataJacobiR1 OriginalNativeVerticalBasicness OriginalNativeMetricRadical
open Filter
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

theorem theta_surjective (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    Function.Surjective (theta C x) := by
  intro w
  exact ⟨inverseCoframe C x (tenCoordinates w 0), theta_inverse_horizontal C x h w⟩

/-- The kernel of the true solder map, in its original complex tangent model. -/
theorem theta_kernel_finrank (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (h : ‖1 - coframe C x‖ < (1 / 2 : ℝ)) :
    Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 := by
  have hRange : LinearMap.range (theta C x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (theta_surjective C x h)
  have hDim := (theta C x).toLinearMap.finrank_range_add_finrank_ker
  rw [hRange, finrank_top] at hDim
  have hColumn : Module.finrank ℂ Column = 10 := by
    simp only [Module.finrank_pi, Fintype.card_fin]
  have hPoint : Module.finrank ℂ Point = 4 := by
    simp [Point]
  rw [hColumn, hPoint] at hDim
  omega

/-- Differentiate a genuine germ of verticality, including the field derivative. -/
theorem theta_fderiv_of_eventually_vertical (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (Z : Column → Column) (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (hZ : DifferentiableAt ℂ Z x)
    (hVertical : ∀ᶠ y in 𝓝 x, theta C y (Z y) = 0) (v : Column) :
    (fderiv ℂ (theta C) x v) (Z x) + theta C x (fderiv ℂ Z x v) = 0 := by
  have hθ := analyticAt_theta C x hx
  have he : (fun y => theta C y (Z y)) =ᶠ[𝓝 x] (fun _ => (0 : Point)) := hVertical
  have hd := (he.fderiv (𝕜 := ℂ)).self_of_nhds
  rw [fderiv_clm_apply hθ.differentiableAt hZ] at hd
  have hconst : fderiv ℂ (fun _ : Column => (0 : Point)) x = 0 := by simp
  rw [hconst] at hd
  have hp := congrArg (fun L : Column →L[ℂ] Point => L v) hd
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply] at hp
  simpa only [add_comm] using hp

/-- Involutivity is derived for arbitrary differentiable local vertical fields. -/
theorem theta_lieBracket_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (Z W : Column → Column)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius)
    (hZ : DifferentiableAt ℂ Z x) (hW : DifferentiableAt ℂ W x)
    (hVerticalZ : ∀ᶠ y in 𝓝 x, theta C y (Z y) = 0)
    (hVerticalW : ∀ᶠ y in 𝓝 x, theta C y (W y) = 0) :
    theta C x (VectorField.lieBracket ℂ Z W x) = 0 := by
  have hθ := analyticAt_theta C x hx
  have hpZ := theta_fderiv_of_eventually_vertical C Z x hx hZ hVerticalZ (W x)
  have hpW := theta_fderiv_of_eventually_vertical C W x hx hW hVerticalW (Z x)
  have ht := torsion_equation C hC x hx (Z x) (W x)
  rw [exterior_eq (theta C) x (Z x) (W x) hθ,
    hVerticalW.self_of_nhds, hVerticalZ.self_of_nhds] at ht
  simp only [matrixAction_eq_mulVec, Matrix.mulVec_zero, add_zero, sub_zero] at ht
  change theta C x (fderiv ℂ W x (Z x) - fderiv ℂ Z x (W x)) = 0
  rw [map_sub]
  calc
    _ = ((fderiv ℂ (theta C) x (Z x)) (W x) + theta C x (fderiv ℂ W x (Z x))) -
        ((fderiv ℂ (theta C) x (W x)) (Z x) + theta C x (fderiv ℂ Z x (W x))) -
        ((fderiv ℂ (theta C) x (Z x)) (W x) -
          (fderiv ℂ (theta C) x (W x)) (Z x)) := by abel
    _ = 0 := by rw [hpW, hpZ, ht]; simp only [sub_self]

/-- Original-input rank-six involutivity, exact metric radical, and actual
infinitesimal basicness on a single constructed positive domain. -/
theorem exists_original_native_vertical_distribution (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      ∀ x ∈ Metric.ball (0 : Column) r,
        Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        (∀ Z W : Column → Column, DifferentiableAt ℂ Z x → DifferentiableAt ℂ W x →
          (∀ᶠ y in 𝓝 x, theta C y (Z y) = 0) →
          (∀ᶠ y in 𝓝 x, theta C y (W y) = 0) →
          theta C x (VectorField.lieBracket ℂ Z W x) = 0) ∧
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
    exists_original_native_metric_basicness R M hR hM X₀ hX₀
  obtain ⟨r₁, hr₁, _, _, hInv⟩ := exists_inverse_radius C
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hrC : r ≤ C.radius := (min_le_left r₀ r₁).trans hr₀C
  refine ⟨C, hConstructed, hC, r, hr, hrC, ?_⟩
  intro x hx
  have hx₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hx
  have hx₁ := Metric.ball_subset_ball (min_le_right r₀ r₁) hx
  have hxC := Metric.ball_subset_ball hrC hx
  have hs := (hInv x hx₁).1
  obtain ⟨hKer, hRadical, hLie⟩ := hBasic x hx₀
  exact ⟨theta_surjective C x hs, theta_kernel_finrank C x hs,
    (fun Z W hZ hW hVZ hVW => theta_lieBracket_zero C hC Z W x hxC hZ hW hVZ hVW),
    hKer, hRadical, hLie⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalDistribution
