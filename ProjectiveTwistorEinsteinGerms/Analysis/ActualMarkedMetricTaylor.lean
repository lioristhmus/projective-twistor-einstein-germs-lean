module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Formal.NormalMetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualMarkedMetricTaylor

open FixedTangent PlaneWaves ActualSpinTaylor Filter
open scoped BigOperators Topology Matrix

abbrev MetricField := Point → Matrix Index Index ℂ

def matrixTaylor (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) : Matrix Index Index Series :=
  fun i j => taylor (fun x => M x i j) (hM i j)

theorem matrixTaylor_value (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) :
    (MvPowerSeries.constantCoeff : Series →+* ℂ).mapMatrix (matrixTaylor M hM) = M 0 := by
  funext i j
  exact taylor_value (fun x => M x i j) (hM i j)

theorem matrixTaylor_constant (M : Matrix Index Index ℂ) :
    matrixTaylor (fun _ : Point => M) (fun _ _ => analyticAt_const) =
      (MvPowerSeries.C : ℂ →+* Series).mapMatrix M := by
  funext i j
  exact taylor_constant (M i j)

theorem matrixTaylor_one :
    matrixTaylor (fun _ : Point => (1 : Matrix Index Index ℂ))
      (fun _ _ => analyticAt_const) = 1 := by
  rw [matrixTaylor_constant, map_one]

theorem matrixTaylor_mul (M P : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0)
    (hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0) :
    matrixTaylor (fun x => M x * P x)
        (fun i j => Finset.univ.analyticAt_fun_sum (fun k _ => (hM i k).fun_mul (hP k j))) =
      matrixTaylor M hM * matrixTaylor P hP := by
  funext i j
  change taylor (fun x => ∑ k : Index, M x i k * P x k j) _ =
    ∑ k : Index, taylor (fun x => M x i k) (hM i k) * taylor (fun x => P x k j) (hP k j)
  rw [taylor_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact taylor_mul (fun x => M x i k) (fun x => P x k j) (hM i k) (hP k j)

theorem matrixTaylor_germ_eq (M P : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0)
    (hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0)
    (hMP : M =ᶠ[𝓝 0] P) : matrixTaylor M hM = matrixTaylor P hP := by
  funext i j
  exact taylor_germ_eq (fun x => M x i j) (fun x => P x i j) (hM i j) (hP i j)
    (hMP.mono (fun _ he => congrArg (fun A : Matrix Index Index ℂ => A i j) he))

theorem determinant_eventually_ne_zero (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Point), (M x).det ≠ 0 := by
  have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((M 0).det) :=
    isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using h0)
  have he := (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.tendsto.eventually hn
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using he

theorem matrixTaylor_det_isUnit (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    IsUnit (matrixTaylor M hM).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det, matrixTaylor_value]
  exact isUnit_iff_ne_zero.mpr h0

theorem matrixTaylor_inverse (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    matrixTaylor (fun x => (M x)⁻¹)
        (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component M hM h0 i j) =
      (matrixTaylor M hM)⁻¹ := by
  let I : MetricField := fun x => (M x)⁻¹
  have hI : ∀ i j, AnalyticAt ℂ (fun x => I x i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component M hM h0 i j
  have hprod : ∀ i j, AnalyticAt ℂ (fun x => (I x * M x) i j) 0 :=
    fun i j => Finset.univ.analyticAt_fun_sum (fun k _ => (hI i k).fun_mul (hM k j))
  have hlocal : (fun x => I x * M x) =ᶠ[𝓝 0] (fun _ : Point => (1 : Matrix Index Index ℂ)) := by
    filter_upwards [determinant_eventually_ne_zero M hM h0] with x hx
    exact Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hx)
  have hleft : matrixTaylor I hI * matrixTaylor M hM = 1 :=
    (matrixTaylor_mul I M hI hM).symm.trans
      ((matrixTaylor_germ_eq (fun x => I x * M x) (fun _ => 1) hprod
        (fun _ _ => analyticAt_const) hlocal).trans matrixTaylor_one)
  exact left_inv_eq_right_inv hleft (Matrix.mul_nonsing_inv _ (matrixTaylor_det_isUnit M hM h0))

theorem matrixTaylor_symmetric (M : MetricField)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, M x i j = M x j i) :
    ∀ i j, matrixTaylor M hM i j = matrixTaylor M hM j i := by
  intro i j
  exact taylor_germ_eq (fun x => M x i j) (fun x => M x j i) (hM i j) (hM j i)
    (hs.mono (fun _ hx => hx i j))

/-- The columns are the images of the source coordinate basis, exactly as in the actual witness. -/
def frameMatrix (E : Point ≃ₗ[ℂ] Point) : Matrix Index Index ℂ :=
  LinearMap.toMatrix' E.toLinearMap

theorem frameMatrix_apply (E : Point ≃ₗ[ℂ] Point) (a i : Index) :
    frameMatrix E a i = E (Pi.single i (1 : ℂ)) a := rfl

/-- The SAME actual metric and SAME mark; transpose is bilinear, with no conjugation. -/
def pullback (E : Point ≃ₗ[ℂ] Point) (g : MetricField) : MetricField :=
  fun x => (frameMatrix E).transpose * g (E x) * frameMatrix E

theorem pullback_analytic (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0) :
    ∀ i j, AnalyticAt ℂ (fun x => pullback E g x i j) 0 := by
  intro i j
  change AnalyticAt ℂ (fun x => ∑ b : Index,
    (∑ a : Index, frameMatrix E a i * g (E x) a b) * frameMatrix E b j) 0
  apply Finset.analyticAt_fun_sum
  intro b _
  apply AnalyticAt.fun_mul _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro a _
  exact analyticAt_const.fun_mul
    ((hg a b).comp_of_eq (E.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0) (map_zero E))

theorem pullback_origin (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hGram : (frameMatrix E).transpose * g 0 * frameMatrix E = FixedTangent.metric) :
    pullback E g 0 = FixedTangent.metric := by
  simpa only [pullback, map_zero] using hGram

theorem pullback_symmetric_at (E : Point ≃ₗ[ℂ] Point) (g : MetricField) (x : Point)
    (hs : ∀ a b, g (E x) a b = g (E x) b a) :
    ∀ i j, pullback E g x i j = pullback E g x j i := by
  have hg : (g (E x)).transpose = g (E x) := by
    ext a b
    exact hs b a
  have ht : (pullback E g x).transpose = pullback E g x := by
    simp only [pullback, Matrix.transpose_mul, Matrix.transpose_transpose, hg, Matrix.mul_assoc]
  intro i j
  exact congrArg (fun M : Matrix Index Index ℂ => M j i) ht

theorem pullback_symmetric_germ (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, pullback E g x i j = pullback E g x j i := by
  have ht : Tendsto E (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [LinearEquiv.coe_toContinuousLinearEquiv', map_zero] using
      E.toContinuousLinearEquiv.continuous.tendsto (0 : Point)
  filter_upwards [ht.eventually hs] with x hx
  exact pullback_symmetric_at E g x hx

theorem metricOver_complex : FixedTangent.metricOver ℂ = FixedTangent.metric := by
  ext i j
  simp [FixedTangent.metricOver]

theorem pullback_Taylor_marked (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hGram : (frameMatrix E).transpose * g 0 * frameMatrix E = FixedTangent.metric) :
    FormalNormalMetric.IsMarkedMetric (matrixTaylor (pullback E g) (pullback_analytic E g hg)) := by
  refine ⟨matrixTaylor_symmetric _ _ (pullback_symmetric_germ E g hs), ?_⟩
  rw [matrixTaylor_value, pullback_origin E g hGram, metricOver_complex]

theorem pullback_origin_det_ne_zero (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hGram : (frameMatrix E).transpose * g 0 * frameMatrix E = FixedTangent.metric) :
    (pullback E g 0).det ≠ 0 := by
  rw [pullback_origin E g hGram]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)

theorem pullback_Taylor_inverse (E : Point ≃ₗ[ℂ] Point) (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0)
    (hGram : (frameMatrix E).transpose * g 0 * frameMatrix E = FixedTangent.metric) :
    matrixTaylor (fun x => (pullback E g x)⁻¹)
        (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _ (pullback_analytic E g hg)
          (pullback_origin_det_ne_zero E g hGram) i j) =
      FormalNormalMetric.inverse (matrixTaylor (pullback E g) (pullback_analytic E g hg)) :=
  matrixTaylor_inverse (pullback E g) (pullback_analytic E g hg) (pullback_origin_det_ne_zero E g hGram)

end ProjectiveTwistorEinsteinGerms.ActualMarkedMetricTaylor
