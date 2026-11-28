module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeVerticalDistribution
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLocalFlow

/-!
Actual jointly holomorphic native vertical solutions with variable initial
point and their derived variational equations. No flow, variational solution,
finite metric preservation, or quotient witness is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalSolutions

open FixedTangent PlaneWaves SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeCartanStructure OriginalConstantBasisDataJacobiR1
open OriginalNativeVerticalBasicness OriginalNativeMetricRadical OriginalNativeVerticalDistribution
open AnalyticLocalFlow
open scoped Topology

/-- Original-input solution families and actual initial-point derivatives,
all kept inside the SAME accepted native positive domain. -/
theorem exists_original_native_vertical_solutions (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (∀ x ∈ Metric.ball (0 : Column) r, Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        ∀ u : Column, (∀ v : Column, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
      ∀ B : Matrix Index Index ℂ, EtaSkew B → ∀ x₀ ∈ Metric.ball (0 : Column) r,
        ∃ (Φ : Column × ℂ → Column) (δ : ℝ), 0 < δ ∧
          AnalyticOnNhd ℂ Φ (Metric.ball (x₀, 0) δ) ∧
          (∀ q ∈ Metric.ball x₀ δ, Φ (q, 0) = q ∧
            fderiv ℂ (fun p => Φ (p, 0)) q = ContinuousLinearMap.id ℂ Column ∧
            ∀ u : Column, fderiv ℂ Φ (q, 0) (u, 0) = u) ∧
          ∀ y ∈ Metric.ball (x₀, 0) δ,
            Φ y ∈ Metric.ball (0 : Column) r ∧
            HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2 ∧
            (∀ u : Column, HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (u, 0))
              (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (u, 0))) y.2) ∧
            (∀ u v : Column, lieMetric C (verticalField C B) (Φ y) u v = 0) ∧
            (∀ u : Column, lieTheta C (verticalField C B) (Φ y) u =
              -matrixAction B (theta C (Φ y) u)) := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hGeometry⟩ :=
    exists_original_native_vertical_distribution R M hR hM X₀ hX₀
  refine ⟨C, hConstructed, hC, r, hr, hrC, ?_, ?_⟩
  · intro x hx
    have hg := hGeometry x hx
    exact ⟨hg.1, hg.2.1, hg.2.2.2.2.1⟩
  · intro B hB x₀ hx₀
    have hZ := ((hGeometry x₀ hx₀).2.2.2.2.2 B hB).1
    obtain ⟨Φ, δ, hδ, hΦ, hInit, hSol⟩ := exists_joint_solution_in_open
      (verticalField C B) x₀ hZ (Metric.ball (0 : Column) r) Metric.isOpen_ball hx₀
    have hODE : ∀ y ∈ Metric.ball (x₀, 0) δ,
        HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2 :=
      fun y hy => (hSol y hy).2
    refine ⟨Φ, δ, hδ, hΦ, ?_, ?_⟩
    · intro q hq
      have hd := spatial_initial_derivative Φ x₀ δ hInit q hq
      refine ⟨hInit q hq, hd, ?_⟩
      intro u
      rw [← spatial_fderiv_apply Φ (q, 0)
        (hΦ (q, 0) (zero_section_mem_ball x₀ q δ hq)).differentiableAt u,
        hd, ContinuousLinearMap.id_apply]
    · intro y hy
      have hg := (hGeometry (Φ y) (hSol y hy).1).2.2.2.2.2 B hB
      exact ⟨(hSol y hy).1, hODE y hy,
        (fun u => variational_equation Φ (verticalField C B) x₀ δ hΦ hODE y hy
          hg.1.differentiableAt u), hg.2.2.2.2.1, hg.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeVerticalSolutions
