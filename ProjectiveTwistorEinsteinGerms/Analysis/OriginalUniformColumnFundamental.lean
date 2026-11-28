module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraEndpointODE
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformColumnSolutionDomain

/-!
The actual endpoint fundamental operator and the SAME K/L construction on a
common ORIGINAL parameter ball. Analytic initial columns b(q) may vary in
the base record/direction but are independent of the new time. The genuine
negative complex ODE and quantitative deviation from the marked identity
hold without an input-dependent shrink or independent existential choices.
The record path is horizontal jointSum; vertical paths remain a later bridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUniformColumnFundamental

open FixedTangent PlaneWaves FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 OriginalCartanUniformCoefficientBounds
open AnalyticRadialLift AnalyticVolterraPath AnalyticVolterraCommonBall
open OriginalJointRecordSeries OriginalFiniteSeriesInputs OriginalJointCoefficientPathDomain
open OriginalUniformColumnSolutionDomain UniformVolterraEndpointOperator UniformVolterraEndpointODE
open scoped Topology

def fundamental {R t : ℝ} (L : Parameter R → C(Segment, Record t))
    (n : Fin 10) (y : Parameter R) : Column →L[ℂ] Column :=
  endpointOperator (coefficientPath t n (L y)) y.2

theorem fundamental_apply {R t : ℝ} (L : Parameter R → C(Segment, Record t))
    (n : Fin 10) (y : Parameter R) (v : Column) :
    fundamental L n y v = columnPath L n y v oneSegment := rfl

/-- The same original K and L serve all bounded inputs and all previous-stage
initial columns. Their time derivative freezes the base parameter q. -/
theorem exists_original_uniform_fundamental_domain (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ t δ K : ℝ, 0 < t ∧ t < R ∧ 0 < δ ∧ 0 ≤ K ∧
      ∃ L : Parameter R → C(Segment, Record t),
      ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
      ∀ n : Fin 10,
        AnalyticOnNhd ℂ (fundamental L n) (Metric.ball ((X, a), (0 : ℂ)) δ) ∧
        ∀ y ∈ Metric.ball ((X, a), (0 : ℂ)) δ,
          ‖fundamental L n y‖ ≤ 2 ∧
          ‖fundamental L n y - ContinuousLinearMap.id ℂ Column‖ ≤ 2 * ‖y.2‖ * K ∧
          ∀ b : (Record R × EuclideanSpace ℂ Index) → Column,
            AnalyticAt ℂ b y.1 →
            AnalyticAt ℂ (fun w => fundamental L n w (b w.1)) y ∧
            fundamental L n (y.1, 0) (b y.1) = b y.1 ∧
            HasDerivAt (fun z : ℂ => fundamental L n (y.1, z) (b y.1))
              (-(coefficientOperator n (evaluation t (jointSum R t y))
                (fundamental L n y (b y.1)))) y.2 ∧
            ‖fundamental L n y (b y.1)‖ ≤ 2 * ‖b y.1‖ ∧
            ‖fundamental L n y (b y.1) - b y.1‖ ≤ 2 * ‖y.2‖ * K * ‖b y.1‖ := by
  obtain ⟨τ, t, δ, K, hτ, ht, htR, hδ, hK, L, hall⟩ :=
    exists_original_common_column_solution_domain A M R hA hM hR
  refine ⟨t, δ, K, ht, htR, hδ, hK, L, ?_⟩
  intro X a hX ha n
  let q₀ := (X, a)
  let B : Parameter R → Column →L[ℂ] Column :=
    fun y => coefficientOperator n (evaluation t (jointSum R t y))
  let C : Parameter R → C(Segment, Column →L[ℂ] Column) :=
    fun y => coefficientPath t n (L y)
  have hdata (y : Parameter R) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :=
    hall (q₀, 0) hX ha (by simpa only [norm_zero] using hτ.le) y hy
  have hC : AnalyticOnNhd ℂ C (Metric.ball (q₀, (0 : ℂ)) δ) := by
    intro y hy
    exact (coefficientPath_analyticAt t n (L y)).comp (f := L) (hdata y hy).1
  have hn (y : Parameter R) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ) :
      ‖operator (C y) y.2‖ < 1 := by
    have hh := ((hdata y hy).2.2 n).1
    linarith
  have hactual (y : Parameter R) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) δ)
      (s : Segment) : C y s = B (timeScale s y) := by
    change coefficientOperator n (evaluation t (L y s)) =
      coefficientOperator n (evaluation t (jointSum R t (timeScale s y)))
    rw [(hdata y hy).2.1 s]
    rfl
  have hP : AnalyticOnNhd ℂ (fundamental L n) (Metric.ball (q₀, (0 : ℂ)) δ) := by
    intro y hy
    exact analyticAt_endpointOperator C (fun y => y.2) y (hC y hy) analyticAt_snd (hn y hy)
  refine ⟨hP, ?_⟩
  intro y hy
  have hhalf := ((hdata y hy).2.2 n).1
  have hnorm : ‖fundamental L n y‖ ≤ 2 := endpointOperator_norm_le_two (C y) y.2 hhalf
  have hdev : ‖fundamental L n y - ContinuousLinearMap.id ℂ Column‖ ≤ 2 * ‖y.2‖ * K := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hK)
    intro v
    change ‖(columnPath L n y v - ContinuousMap.const Segment v) oneSegment‖ ≤ _
    exact ((columnPath L n y v - ContinuousMap.const Segment v).norm_coe_le_norm oneSegment).trans
      ((((hdata y hy).2.2 n).2.2.2 v).2.2.1)
  refine ⟨hnorm, hdev, ?_⟩
  intro b hb
  have hinit : fundamental L n (y.1, 0) (b y.1) = b y.1 := by
    change endpointOperator (coefficientPath t n (L (y.1, 0))) 0 (b y.1) = _
    rw [endpointOperator_zero]
    rfl
  refine ⟨analyticAt_variable_endpoint C (fun y => y.2) (fun w => b w.1) y
    (hC y hy) analyticAt_snd (hb.comp analyticAt_fst) (hn y hy), hinit,
    variable_initial_hasDerivAt B C q₀ δ hδ hC hactual hn b y hy, ?_, ?_⟩
  · exact ((fundamental L n y).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · change ‖(fundamental L n y - ContinuousLinearMap.id ℂ Column) (b y.1)‖ ≤ _
    exact ((fundamental L n y - ContinuousLinearMap.id ℂ Column).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hdev (norm_nonneg _))

end ProjectiveTwistorEinsteinGerms.OriginalUniformColumnFundamental
