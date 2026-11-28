module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualJointDegreeSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFieldFrechet
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalQPowerSeries

open FixedTangent Spinor NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualAnalyticQSeries ActualRecordNonlinearMajorantSum
open ActualRecordOriginalField ActualQSeriesOriginalIdentification ActualOriginalFieldUniformTail
open ActualOriginalFieldLocalNormal ActualOriginalFiniteFieldAnalytic
open ActualIndependentDegreeField ActualJointDegreeSeries
open scoped BigOperators ENNReal NNReal Topology

def scaledField (s R : ℝ) (c : ℂ) (p : Parameter R) : Record s := QSeries s R p.1 (c • p.2)

/-- The formal diagonal series sums to the EXISTING actual nonlinear Q. -/
theorem scaledField_hasSum_formalSeries (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (p : Parameter R) (hp : theta groupedB s ‖p.1‖ < 1) :
    HasSum (fun n => formalSeries s R hs hR hsR c n (fun _ => p)) (scaledField s R c p) := by
  have hcost := actual_degree_hasSum s R hR hsR p.1 hp
  have hn : Summable (fun n : ℕ => degreeField (d := n+2) s R (c • p.2) (fun _ => p.1)) :=
    Summable.of_norm_bounded (hcost.summable.mul_right ‖c • p.2‖)
      (fun n => degreeField_diagonal_norm_bound s R hs hR hsR p.1 (c • p.2) n)
  have hd : HasSum (fun n : ℕ => degreeField (d := n+2) s R (c • p.2) (fun _ => p.1))
      (scaledField s R c p) := by
    unfold scaledField
    rw [QSeries_eq_tsum_degreeField s R hs hR hsR p.1 (c • p.2) hp]
    exact hn.hasSum
  let f : ℕ → Record s := fun n => formalSeries s R hs hR hsR c n (fun _ => p)
  have htail : HasSum (fun n => f (n+3)) (scaledField s R c p) := by
    simpa only [f,formalSeries_diagonal_add_three] using hd
  have hz : ∑ k ∈ Finset.range 3, f k = 0 := by
    norm_num [f,formalSeries,Finset.sum_range_succ]
  apply (hasSum_nat_add_iff' 3).1
  rw [hz,sub_zero]
  exact htail

theorem scaledField_hasFPowerSeriesOnBall (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (ρ : ℝ≥0) (hρ : 0 < ρ) (ht : theta groupedB s (ρ : ℝ) < 1) :
    HasFPowerSeriesOnBall (scaledField s R c) (formalSeries s R hs hR hsR c)
      (0 : Parameter R) (ρ : ℝ≥0∞) := by
  refine ⟨formalSeries_radius_ge s R hs hR hsR c ρ ht,by exact_mod_cast hρ,?_⟩
  intro p hp
  have hpρ : ‖p‖ < (ρ : ℝ) := by
    simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hp
  have htX : theta groupedB s ‖p.1‖ < 1 :=
    (theta_mono_mass s ‖p.1‖ (ρ : ℝ) ((norm_fst_le p).trans hpρ.le)).trans_lt ht
  simpa only [zero_add] using scaledField_hasSum_formalSeries s R hs hR hsR c p htX

theorem scaledField_analyticOnNhd (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (ρ : ℝ≥0) (hρ : 0 < ρ) (ht : theta groupedB s (ρ : ℝ) < 1) :
    AnalyticOnNhd ℂ (scaledField s R c) (Metric.eball (0 : Parameter R) (ρ : ℝ≥0∞)) :=
  (scaledField_hasFPowerSeriesOnBall s R hs hR hsR c ρ hρ ht).analyticOnNhd

def directionUnscale (R : ℝ) (c : ℂ) : Parameter R →L[ℂ] Parameter R :=
  (ContinuousLinearMap.fst ℂ (Record R) (EuclideanSpace ℂ Index)).prod
    (c⁻¹ • ContinuousLinearMap.snd ℂ (Record R) (EuclideanSpace ℂ Index))

theorem directionUnscale_apply (R : ℝ) (c : ℂ) (p : Parameter R) :
    directionUnscale R c p = (p.1,c⁻¹ • p.2) := rfl

theorem scaledField_unscale (s R : ℝ) (c : ℂ) (hc : c ≠ 0) (p : Parameter R) :
    scaledField s R c (directionUnscale R c p) = QSeries s R p.1 p.2 := by
  change QSeries s R p.1 (c • (c⁻¹ • p.2)) = _
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

/-- EVERY original strict point admits a joint power-series ball after
direction scaling. There is NO additional smallness assumption on its tangent. -/
theorem exists_scaled_point (s R : ℝ) (p : Parameter R) (hp : p ∈ strictDomain s R) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ theta groupedB s (ρ : ℝ) < 1 ∧
      ∃ c : ℂ, c ≠ 0 ∧ directionUnscale R c p ∈ Metric.eball (0 : Parameter R) (ρ : ℝ≥0∞) := by
  have hopen : IsOpen {M : ℝ | theta groupedB s M < 1} :=
    isOpen_lt (show Continuous (fun M : ℝ => theta groupedB s M) by unfold theta; fun_prop)
      continuous_const
  obtain ⟨M,hXM,htM⟩ := exists_gt_mem_open _ hopen ‖p.1‖ hp
  have hM : 0 < M := (norm_nonneg p.1).trans_lt hXM
  let ρ : ℝ≥0 := ⟨M,hM.le⟩
  let K : ℝ := (‖p.2‖+1)/M
  have hK : 0 < K := div_pos (by positivity) hM
  have hMK : M*K = ‖p.2‖+1 := by dsimp [K]; field_simp [hM.ne']
  have hnormK : ‖(K : ℂ)‖ = K := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
  have ha : ‖(K : ℂ)⁻¹ • p.2‖ < M := by
    rw [norm_smul,norm_inv,hnormK,mul_comm,← div_eq_mul_inv]
    apply (div_lt_iff₀ hK).2
    rw [hMK]
    linarith
  refine ⟨ρ,hM,htM,(K : ℂ),by exact_mod_cast hK.ne',?_⟩
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
  change max ‖p.1‖ ‖(K : ℂ)⁻¹ • p.2‖ < M
  exact max_lt_iff.mpr ⟨hXM,ha⟩

/-- FORMAL Banach power-series analyticity on the FULL original theta
domain,with arbitrary original tangent parameter. -/
theorem QSeries_analyticAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Parameter R) (hp : p ∈ strictDomain s R) :
    AnalyticAt ℂ (fun q : Parameter R => QSeries s R q.1 q.2) p := by
  obtain ⟨ρ,hρ,ht,c,hc,hpball⟩ := exists_scaled_point s R p hp
  have h := (scaledField_hasFPowerSeriesOnBall s R hs.le hR hsR c ρ hρ ht).analyticAt_of_mem hpball
  have hcomp := AnalyticAt.compContinuousLinearMap (u := directionUnscale R c) h
  have he : scaledField s R c ∘ directionUnscale R c =
      (fun q : Parameter R => QSeries s R q.1 q.2) :=
    funext (fun q => scaledField_unscale s R c hc q)
  rw [he] at hcomp
  exact hcomp

theorem QSeries_analyticOnNhd (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    AnalyticOnNhd ℂ (fun q : Parameter R => QSeries s R q.1 q.2) (strictDomain s R) :=
  fun p hp => QSeries_analyticAt s R hs hR hsR p hp

theorem originalField_analytic_lift (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Parameter R) (hp : p ∈ strictDomain s R) :
    toFamily s (QSeries s R p.1 p.2) = originalField R p.1 p.2 ∧
      familyNorm s (originalField R p.1 p.2) = ‖QSeries s R p.1 p.2‖ ∧
      AnalyticAt ℂ (fun q : Parameter R => QSeries s R q.1 q.2) p := by
  refine ⟨QSeries_originalField s R hs hR hsR p.1 p.2 hp,?_,QSeries_analyticAt s R hs hR hsR p hp⟩
  rw [norm_eq_original s hs,QSeries_originalField s R hs hR hsR p.1 p.2 hp]

end ProjectiveTwistorEinsteinGerms.ActualOriginalQPowerSeries
end
