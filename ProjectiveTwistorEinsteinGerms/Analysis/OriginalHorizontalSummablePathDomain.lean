module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformColumnSolutionDomain

/-!
Retain convergence of the ACTUAL horizontal record series on the same common
original parameter ball as its jointly analytic, bounded radial path. A total
tsum value alone is never used as evidence of convergence or radius coherence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalSummablePathDomain

open FixedTangent PlaneWaves FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 OriginalCartanUniformCoefficientBounds
open AnalyticRadialLift AnalyticVolterraPath ActualVolterraUniformBounds
open UniformRadialPathDomain OriginalJointInputAnalytic OriginalJointCoefficientPathDomain
open OriginalJointRecordSeries OriginalScaledJointAnalytic NormalFamilyPowerSeriesSum
open OriginalFiniteSeriesInputs OriginalTensorNormalMajorants UniformVolterraSolutionDomain
open FiniteSeriesNormCalculus OriginalJointTermFiniteSeries
open ActualOriginalFormalFlow
open scoped BigOperators Topology NNReal ENNReal

theorem hasBound_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {B : ℝ}
    (h : HasBound (𝕜 := ℂ) f B) (x : E) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ B := by
  obtain ⟨P, N, hP, hB⟩ := h
  have hn := finite_norm_summable P N hP.finite
  have hs : HasSum (fun n => P n (fun _ => x)) (f x) := by
    simpa only [zero_add] using hP.toHasFPowerSeriesOnBall.hasSum
      (by simp : x ∈ Metric.eball (0 : E) ⊤)
  exact (hs.norm_le_of_bounded hn.hasSum (fun n => by
    simpa only [NNReal.coe_one, one_pow, mul_one] using
      diagonal_norm_le n (P n) x 1 hx)).trans hB

theorem scaled_joint_terms_summable (R A M S t : ℝ) (hR : 0 < R)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hb : Summable (fun u : ℕ × ℕ => scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2))
    (p : Parameter R) (hp : ‖p‖ ≤ 1) :
    Summable (fun u => jointTerm R t u
      (((M : ℂ) • p.1.1, (A : ℂ) • p.1.2), (S : ℂ) • p.2)) := by
  let : CompleteSpace (Record t) := record_complete t
  exact Summable.of_norm_bounded hb (fun u =>
    hasBound_norm_le (scaled_jointTerm_hasBound R A M S t hR hA hM hS ht u) p hp)

theorem exists_common_summable_bounded_path_domain (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ S t ε C : ℝ, 0 < S ∧ 0 < t ∧ t < R ∧ 0 < ε ∧ 0 ≤ C ∧
      ∃ L : Parameter R → C(Segment, Record t),
      ∀ p : Parameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ S / 2 →
      ∀ q ∈ Metric.ball p ε,
        AnalyticAt ℂ L q ∧ ‖L q‖ ≤ C ∧
        (∀ n : Fin 10, AnalyticAt ℂ (fun y => coefficientPath t n (L y)) q) ∧
        ∀ s : Segment, L q s = jointSum R t (q.1, ((s : ℝ) : ℂ) * q.2) ∧
          Summable (fun v => jointTerm R t v (q.1, ((s : ℝ) : ℂ) * q.2)) := by
  obtain ⟨ρ, hρ, hsum⟩ := scalar_absolute_weights (A+1) (M+1) R
    (by linarith) (by linarith) hR
  let reserve : ℝ≥0 := min ρ (⟨R, hR.le⟩ : ℝ≥0)
  let σ : ℝ≥0 := reserve / 4
  have hr : 0 < reserve := lt_min hρ (by exact_mod_cast hR)
  have hσ : 0 < σ := div_pos hr (by norm_num)
  have hcap : σ + σ < ρ := by
    calc
      σ + σ = reserve / 2 := by dsimp only [σ]; ring
      _ < reserve := half_lt_self hr
      _ ≤ ρ := min_le_left _ _
  have hσR : (σ : ℝ) < R := by
    have h := (div_lt_self hr (by norm_num : (1 : ℝ≥0) < 4)).trans_le
      (min_le_right ρ (⟨R, hR.le⟩ : ℝ≥0))
    exact_mod_cast h
  have hσreal : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let : CompleteSpace (Record (σ : ℝ)) := record_complete σ
  obtain ⟨J, hJ, hseries⟩ := scaled_jointSum_hasFPowerSeries R (A+1) (M+1) σ σ hR
    (by linarith) (by linarith) σ.coe_nonneg σ.coe_nonneg (hsum σ σ hcap)
  have hnorm : Summable (fun n => ‖sumSeries J n‖) := by
    have hj : Summable (fun u : (ℕ × ℕ) × ℕ => ‖J u.1 u.2‖ * (1 : ℝ≥0)^u.2) := by
      simpa only [NNReal.coe_one, one_pow, mul_one] using hJ
    simpa only [NNReal.coe_one, one_pow, mul_one] using
      sumSeries_norm_summable J 1 (by norm_num) hj
  let C : ℝ := ∑' n, ‖sumSeries J n‖
  have hC : 0 ≤ C := tsum_nonneg (fun n => norm_nonneg (sumSeries J n))
  let E₀ := Record R × EuclideanSpace ℂ Index
  let L₀ : Parameter R → C(Segment, Record (σ : ℝ)) := fun y => (liftSeries (sumSeries J)).sum y
  have hL₀ : AnalyticOnNhd ℂ L₀ (Metric.eball (0 : Parameter R) 1) := by
    intro y hy
    have h := liftedSum_analyticOnNhd _ (sumSeries J) (0 : E₀) hseries y hy
    simpa only [L₀, show ((0 : E₀), (0 : ℂ)) = (0 : Parameter R) from rfl, sub_zero] using! h
  have hvalues (y : Parameter R) (hy : y ∈ Metric.eball (0 : Parameter R) 1) (s : Segment) :
      L₀ y s = jointSum R σ (parameterScaling R (A+1) (M+1) σ (y.1, ((s : ℝ) : ℂ) * y.2)) := by
    have h := liftedSum_values _ (sumSeries J) (0 : E₀) hseries y hy s
    simpa only [L₀, show ((0 : E₀), (0 : ℂ)) = (0 : Parameter R) from rfl,
      sub_zero, parameterScaling_apply] using! h
  let T := parameterScaling R (A+1)⁻¹ (M+1)⁻¹ (σ : ℝ)⁻¹
  let L : Parameter R → C(Segment, Record (σ : ℝ)) := fun y => L₀ (T y)
  refine ⟨σ, σ, originalRadius R A M σ, C, hσreal, hσreal, hσR,
    originalRadius_pos R A M σ hA hM, hC, L, ?_⟩
  intro p hX ha hz q hq
  have hn : ‖T q‖ < 1 := original_ball_inside R A M σ hA hM hσreal p hX ha hz q hq
  have hunit : T q ∈ Metric.eball (0 : Parameter R) 1 := by
    change T q ∈ Metric.eball (0 : Parameter R) ((1 : ℝ≥0) : ℝ≥0∞)
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right, NNReal.coe_one] using! hn
  have hL : AnalyticAt ℂ L q := (hL₀ (T q) hunit).comp (f := T) (T.analyticAt q)
  refine ⟨hL, liftedSum_norm_le (sumSeries J) hnorm (T q) hn.le, ?_, ?_⟩
  · intro n
    exact (coefficientPath_analyticAt σ n (L q)).comp (f := L) hL
  · intro s
    have hinv : parameterScaling R (A+1) (M+1) σ (T q) = q :=
      parameterScaling_inverse_apply R (A+1) (M+1) σ
        (by linarith) (by linarith) (ne_of_gt hσreal) q
    refine ⟨?_, ?_⟩
    · change L₀ (T q) s = _
      rw [hvalues (T q) hunit s, scaling_segment_commute]
      simp only [hinv]
    · have hs := scaled_joint_terms_summable R (A+1) (M+1) σ σ hR
        (by linarith) (by linarith) σ.coe_nonneg σ.coe_nonneg (hsum σ σ hcap)
        (scale s (T q)) ((scale_norm_le s (T q)).trans hn.le)
      change Summable (fun v => jointTerm R σ v
        (parameterScaling R (A+1) (M+1) σ ((T q).1, ((s : ℝ) : ℂ) * (T q).2))) at hs
      rw [scaling_segment_commute] at hs
      simpa only [hinv] using hs

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalSummablePathDomain
