module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraSolutionDomain

/-!
The original majorant constructs a common bounded record-path lift. At the
SMALLER OUTPUT record radius its actual Cartan coefficients have a common
operator bound. One original parameter ball then carries the genuine jointly
holomorphic inverse-defined column solutions, their initial values, real
segment ODE and quantitative bounds. The physical source R is retained.
The complex-time ODE and fixed ten-stage induction remain separate bridges.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUniformColumnSolutionDomain

open FixedTangent PlaneWaves FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 OriginalCartanUniformCoefficientBounds
open AnalyticRadialLift AnalyticVolterraPath ActualVolterraUniformBounds
open UniformRadialPathDomain OriginalJointInputAnalytic OriginalJointCoefficientPathDomain
open OriginalJointRecordSeries OriginalScaledJointAnalytic NormalFamilyPowerSeriesSum
open OriginalFiniteSeriesInputs OriginalTensorNormalMajorants UniformVolterraSolutionDomain
open scoped BigOperators Topology NNReal ENNReal

/-- The actual original path bound is selected before all bounded inputs. -/
theorem exists_original_common_bounded_path_domain (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ S t ε C : ℝ, 0 < S ∧ 0 < t ∧ t < R ∧ 0 < ε ∧ 0 ≤ C ∧
      ∃ L : Parameter R → C(Segment, Record t),
      ∀ p : Parameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ S / 2 →
      ∀ q ∈ Metric.ball p ε,
        AnalyticAt ℂ L q ∧ ‖L q‖ ≤ C ∧
        (∀ n : Fin 10, AnalyticAt ℂ (fun y => coefficientPath t n (L y)) q) ∧
        ∀ s : Segment, L q s = jointSum R t (q.1, ((s : ℝ) : ℂ) * q.2) := by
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
    change L₀ (T q) s = _
    rw [hvalues (T q) hunit s, scaling_segment_commute]
    simp only [hinv]

def columnPath {R t : ℝ} (L : Parameter R → C(Segment, Record t)) (n : Fin 10)
    (q : Parameter R) (v : Column) : C(Segment, Column) :=
  solution (coefficientPath t n (L q)) q.2 v

/-- One ORIGINAL common neighborhood for the actual inverse-defined columns,
including variable analytic initial data, prescribed initialization and ODE.
No compactness of original Record balls or analytic solution field is assumed. -/
theorem exists_original_common_column_solution_domain (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ τ t η K : ℝ, 0 < τ ∧ 0 < t ∧ t < R ∧ 0 < η ∧ 0 ≤ K ∧
      ∃ L : Parameter R → C(Segment, Record t),
      ∀ p : Parameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ τ →
      ∀ q ∈ Metric.ball p η,
        AnalyticAt ℂ L q ∧
        (∀ s : Segment, L q s = jointSum R t (q.1, ((s : ℝ) : ℂ) * q.2)) ∧
        ∀ n : Fin 10,
          ‖operator (coefficientPath t n (L q)) q.2‖ ≤ (1 / 2 : ℝ) ∧
          ‖Ring.inverse (1 + operator (coefficientPath t n (L q)) q.2)‖ ≤ 2 ∧
          (∀ v : Parameter R → Column, AnalyticAt ℂ v q →
            AnalyticAt ℂ (fun y => columnPath L n y (v y)) q) ∧
          ∀ v : Column,
            columnPath L n q v ⟨0, le_rfl, zero_le_one⟩ = v ∧
            ‖columnPath L n q v‖ ≤ 2 * ‖v‖ ∧
            ‖columnPath L n q v - ContinuousMap.const Segment v‖ ≤
              2 * ‖q.2‖ * K * ‖v‖ ∧
            ∀ s : Segment, HasDerivWithinAt
              (fun u : ℝ => columnPath L n q v (Set.projIcc (0 : ℝ) 1 zero_le_one u))
              ((-q.2) • (coefficientOperator n
                (evaluation t (jointSum R t (q.1, ((s : ℝ) : ℂ) * q.2)))
                (columnPath L n q v s))) (Set.Icc (0 : ℝ) 1) (s : ℝ) := by
  obtain ⟨S, t, ε, C, hS, ht, htR, hε, hC, L, hall⟩ :=
    exists_original_common_bounded_path_domain A M R hA hM hR
  obtain ⟨K, hK, htime, hb⟩ := uniform_original_column_path_bounds t C hC
  let τ : ℝ := min (S / 4) (commonTime K / 4)
  let η : ℝ := min ε (commonTime K / 4)
  have hτ : 0 < τ := lt_min (by linarith) (by linarith)
  have hη : 0 < η := lt_min hε (by linarith)
  refine ⟨τ, t, η, K, hτ, ht, htR, hη, hK, L, ?_⟩
  intro p hX ha hz q hq
  have hpz : ‖p.2‖ ≤ S / 2 := hz.trans (by
    exact (min_le_left _ _).trans (by linarith))
  have hqε : q ∈ Metric.ball p ε := Metric.ball_subset_ball (min_le_left _ _) hq
  obtain ⟨hL, hLC, hcoeff, hvalues⟩ := hall p hX ha hpz q hqε
  have hdist : ‖q - p‖ < η := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hqtime : ‖q.2‖ ≤ commonTime K := by
    have htau : τ ≤ commonTime K / 4 := min_le_right _ _
    have heta : η ≤ commonTime K / 4 := min_le_right _ _
    have hd : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    have hn := norm_add_le (q.2 - p.2) p.2
    simp only [sub_add_cancel] at hn
    linarith
  refine ⟨hL, hvalues, ?_⟩
  intro n
  have hpath (s : Segment) : ‖L q s‖ ≤ C := (ContinuousMap.norm_coe_le_norm (L q) s).trans hLC
  have hbounds := hb n (L q) hpath q.2 hqtime
  have hhalf := (hbounds 0).1
  have hi := (hbounds 0).2.1
  refine ⟨hhalf, hi, ?_, ?_⟩
  · intro v hv
    exact analyticAt_variable_solution (fun y => coefficientPath t n (L y))
      (fun y => y.2) v q (hcoeff n) analyticAt_snd hv (by linarith)
  · intro v
    refine ⟨solution_initial _ _ v (by linarith), (hbounds v).2.2.1,
      (hbounds v).2.2.2, ?_⟩
    intro s
    have hd := VolterraPathDerivative.solution_hasDerivWithinAt
      (coefficientPath t n (L q)) q.2 v (by linarith) s
    simpa only [coefficientPath_apply, hvalues s, columnPath] using hd

end ProjectiveTwistorEinsteinGerms.OriginalUniformColumnSolutionDomain
