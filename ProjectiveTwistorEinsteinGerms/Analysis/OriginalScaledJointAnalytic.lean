module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointTermFiniteSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.NormalFamilyPowerSeriesSum
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalScaledJointAnalytic

open FiniteSeriesNormCalculus NormalFamilyPowerSeriesSum
open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalFormalFlow OriginalFiniteSeriesInputs OriginalJointRecordSeries
open OriginalTensorNormalMajorants OriginalJointTermFiniteSeries
open scoped BigOperators NNReal ENNReal

/-- Select normed parents before forming the topological formal-series type. -/
abbrev NormedSeries (𝕝 U V : Type*) [NontriviallyNormedField 𝕝]
    [NormedAddCommGroup U] [NormedSpace 𝕝 U] [NormedAddCommGroup V] [NormedSpace 𝕝 V] :=
  FormalMultilinearSeries 𝕝 U V

variable {𝕜 I E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Summable budgets of CONSTRUCTED global finite witnesses control ALL family/Taylor indices. -/
theorem true_finite_family_sum (f : I → E → F) (b : I → ℝ)
    (hf : ∀ i, HasBound (𝕜 := 𝕜) (f i) (b i)) (hb : Summable b) :
    ∃ J : I → NormedSeries 𝕜 E F,
      (∀ i, ∃ N, HasFiniteFPowerSeriesOnBall (f i) (J i) (0 : E) N ⊤) ∧
      Summable (fun u : I × ℕ => ‖J u.1 u.2‖) ∧
      HasFPowerSeriesOnBall (fun x => ∑' i, f i x) (sumSeries J) (0 : E) 1 := by
  choose J N hw hnorm using hf
  have hrows : ∀ i, Summable (fun n => ‖J i n‖) :=
    fun i => finite_norm_summable (J i) (N i) (hw i).finite
  have htotals : Summable (fun i => ∑' n, ‖J i n‖) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun n => norm_nonneg (J i n))) hnorm hb
  have hall : Summable (fun u : I × ℕ => ‖J u.1 u.2‖) :=
    (summable_prod_of_nonneg (fun u : I × ℕ => norm_nonneg (J u.1 u.2))).mpr ⟨hrows,htotals⟩
  refine ⟨J,fun i => ⟨N i,hw i⟩,hall,?_⟩
  apply hasFPowerSeriesOnBall_tsum f J 0 (1 : ℝ≥0) (by norm_num)
  · intro i
    exact (hw i).toHasFPowerSeriesOnBall.mono (by norm_num) le_top
  · simpa only [NNReal.coe_one,one_pow,mul_one] using! hall

/-- This is the SAME actual infinite jointSum after explicit linear scaling. -/
theorem scaled_jointSum_hasFPowerSeries (R A M S t : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hb : Summable (fun u : ℕ × ℕ => scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2)) :
    ∃ J : (ℕ × ℕ) → NormedSeries ℂ (Parameter R) (Record t),
      Summable (fun v : (ℕ × ℕ) × ℕ => ‖J v.1 v.2‖) ∧
      HasFPowerSeriesOnBall (fun p : Parameter R =>
        jointSum R t (((M : ℂ) • p.1.1,(A : ℂ) • p.1.2),(S : ℂ) • p.2))
        (sumSeries J) 0 1 := by
  let : CompleteSpace (Record t) := record_complete t
  let fs : (ℕ × ℕ) → Parameter R → Record t := fun u p =>
    jointTerm R t u (((M : ℂ) • p.1.1,(A : ℂ) • p.1.2),(S : ℂ) • p.2)
  let bs : (ℕ × ℕ) → ℝ := fun u => scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2
  have hf : ∀ u, HasBound (𝕜 := ℂ) (fs u) (bs u) :=
    fun u => scaled_jointTerm_hasBound R A M S t hR hA hM hS ht u
  obtain ⟨J,_hw,hall,hseries⟩ := true_finite_family_sum
    (𝕜 := ℂ) (I := ℕ × ℕ) (E := Parameter R) (F := Record t) fs bs hf hb
  refine ⟨J,hall,?_⟩
  change HasFPowerSeriesOnBall (fun p => ∑' u, fs u p) (sumSeries J) 0 1
  exact hseries

theorem scaled_jointSum_analyticAt (R A M S t : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hb : Summable (fun u : ℕ × ℕ => scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2))
    (p : Parameter R) (hp : ‖p‖ < 1) :
    AnalyticAt ℂ (fun q : Parameter R =>
      jointSum R t (((M : ℂ) • q.1.1,(A : ℂ) • q.1.2),(S : ℂ) • q.2)) p := by
  obtain ⟨_J,_hall,hseries⟩ := scaled_jointSum_hasFPowerSeries R A M S t hR hA hM hS ht hb
  apply hseries.analyticAt_of_mem
  change p ∈ Metric.eball (0 : Parameter R) ((1 : ℝ≥0) : ℝ≥0∞)
  simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right,NNReal.coe_one] using! hp

/-- Choose the positive radius from A,M,R BEFORE all scaled joint parameters. -/
theorem scaled_jointSum_common_analytic (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ ∀ S t : ℝ≥0, S+t < radius →
      ∀ p : Parameter R, ‖p‖ < 1 →
        AnalyticAt ℂ (fun q : Parameter R =>
          jointSum R t (((M : ℂ) • q.1.1,(A : ℂ) • q.1.2),((S : ℝ) : ℂ) • q.2)) p := by
  obtain ⟨radius,hradius,hsum⟩ := scalar_absolute_weights A M R hA hM hR
  refine ⟨radius,hradius,?_⟩
  intro S t hst p hp
  exact scaled_jointSum_analyticAt R A M S t hR hA hM S.coe_nonneg t.coe_nonneg (hsum S t hst) p hp

end ProjectiveTwistorEinsteinGerms.OriginalScaledJointAnalytic
