module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFieldUniformTail

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFieldLocalNormal

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedRecordTruncation
open ActualRecordNonlinearMajorantSum ActualAnalyticQSeries ActualRecordOriginalField
open ActualQSeriesOriginalIdentification ActualOriginalFieldUniformTail
open scoped BigOperators ENNReal Topology

theorem exists_gt_mem_open (S : Set ℝ) (hS : IsOpen S) (x : ℝ) (hx : x ∈ S) :
    ∃ y, x < y ∧ y ∈ S := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hS x hx
  refine ⟨x+ε/2,by linarith,hball ?_⟩
  change dist (x+ε/2) x < ε
  rw [Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ x+ε/2-x)]
  linarith

/-- The manuscript's strict condition supplies both a larger output radius
and a genuine input-norm neighborhood;neither is an extra assumption. -/
theorem interior_parameters (s R : ℝ) (hsR : s < R) (X : Record R)
    (htX : theta groupedB s ‖X‖ < 1) :
    ∃ t M, s < t ∧ t < R ∧ ‖X‖ < M ∧ theta groupedB t M < 1 := by
  have hMopen : IsOpen {M : ℝ | theta groupedB s M < 1} :=
    isOpen_lt (show Continuous (fun M : ℝ => theta groupedB s M) by unfold theta; fun_prop)
      continuous_const
  obtain ⟨M,hXM,htM⟩ := exists_gt_mem_open _ hMopen ‖X‖ htX
  have htopen : IsOpen {t : ℝ | t < R ∧ theta groupedB t M < 1} :=
    isOpen_Iio.inter
      (isOpen_lt (show Continuous (fun t : ℝ => theta groupedB t M) by unfold theta; fun_prop)
        continuous_const)
  obtain ⟨t,hst,htR,htM'⟩ := exists_gt_mem_open _ htopen s ⟨hsR,htM⟩
  exact ⟨t,M,hst,htR,hXM,htM'⟩

def parameterBall (R M A : ℝ) : Set (Record R × EuclideanSpace ℂ Index) :=
  {p | ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ A}

theorem parameterBall_mem_nhds (R M A : ℝ) (p : Record R × EuclideanSpace ℂ Index)
    (hX : ‖p.1‖ < M) (ha : ‖p.2‖ < A) : parameterBall R M A ∈ 𝓝 p := by
  have ho : IsOpen {q : Record R × EuclideanSpace ℂ Index | ‖q.1‖ < M ∧ ‖q.2‖ < A} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  exact Filter.mem_of_superset (ho.mem_nhds ⟨hX,ha⟩) (fun q hq => ⟨hq.1.le,hq.2.le⟩)

theorem parameterBall_subset_domain (s t R M A : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (htM : theta groupedB t M < 1) :
    parameterBall R M A ⊆ {p | theta groupedB s ‖p.1‖ < 1} := by
  intro p hp
  exact ((theta_mono_radius s t ‖p.1‖ hs hst (norm_nonneg p.1)).trans
    (theta_mono_mass t ‖p.1‖ M hp.1)).trans_lt htM

/-- An original output-degree term,not a replacement coefficient field. -/
def QOutputPiece (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (r : ℕ) : Record s :=
  lp.single 1 r (encoded s (QSeries s R X a) r)

theorem QOutputPiece_original (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (htX : theta groupedB s ‖X‖ < 1) (r : ℕ) :
    QOutputPiece s R X a r =
      lp.single 1 r ((weight s r : ℂ) • fiberEquiv r (originalField R X a r)) := by
  unfold QOutputPiece
  rw [encoded_QSeries s R hs hR hsR X a htX]

theorem QSeries_eq_tsum_output (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) :
    QSeries s R X a = ∑' r, QOutputPiece s R X a r := by
  exact (lp.hasSum_single (p := 1) (by norm_num) (QSeries s R X a)).tsum_eq.symm

theorem QApprox_sum_output (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (N : ℕ) :
    QApprox s R X a N = ∑ r ∈ Finset.range N, QOutputPiece s R X a r := rfl

/-- A common summable norm majorant for the ORIGINAL output-degree series. -/
theorem QOutputPiece_uniform_bound (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (hst : s < t) (htR : t < R) (M A : ℝ) (hM : 0 ≤ M)
    (htM : theta groupedB t M < 1) (X : Record R) (hX : ‖X‖ ≤ M)
    (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (r : ℕ) :
    ‖QOutputPiece s R X a r‖ ≤ (s/t)^r * (nonlinearBudget groupedA groupedB t R M * A) := by
  have htX := (theta_mono_mass t ‖X‖ M hX).trans_lt htM
  have hr := QSeries_radius_restrict s t R hs ht hR hst htR X a htX
  unfold QOutputPiece
  rw [lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),← hr,restrict_coordinate_norm]
  have hq : 0 ≤ (s/t)^r := pow_nonneg (div_nonneg hs.le ht.le) r
  exact (mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) (QSeries t R X a) r) hq).trans
      (mul_le_mul_of_nonneg_left (QSeries_uniform_bound t R ht hR htR M A hM htM X hX a ha) hq)

theorem output_normal_on_ball (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (hst : s < t) (htR : t < R) (M A : ℝ) (hM : 0 ≤ M) (htM : theta groupedB t M < 1) :
    Summable (fun r : ℕ => (s/t)^r * (nonlinearBudget groupedA groupedB t R M * A)) ∧
      ∀ p ∈ parameterBall R M A, ∀ r,
        ‖QOutputPiece s R p.1 p.2 r‖ ≤ (s/t)^r * (nonlinearBudget groupedA groupedB t R M * A) := by
  refine ⟨(hasSum_geometric_of_lt_one (div_nonneg hs.le ht.le)
    ((div_lt_one ht).mpr hst)).summable.mul_right _,?_⟩
  intro p hp r
  exact QOutputPiece_uniform_bound s t R hs ht hR hst htR M A hM htM p.1 hp.1 p.2 hp.2 r

theorem local_uniform_neighborhood (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : theta groupedB s ‖p.1‖ < 1) :
    ∃ S ∈ 𝓝 p, TendstoUniformlyOn
      (fun N (q : Record R × EuclideanSpace ℂ Index) => QApprox s R q.1 q.2 N)
      (fun q => QSeries s R q.1 q.2) Filter.atTop S := by
  obtain ⟨t,M,hst,htR,hXM,htM⟩ := interior_parameters s R hsR p.1 hp
  let A := ‖p.2‖+1
  refine ⟨parameterBall R M A,parameterBall_mem_nhds R M A p hXM (by dsimp [A]; linarith),?_⟩
  exact QApprox_tendstoUniformlyOn s t R hs (hs.trans hst) hR hst htR M A
    ((norm_nonneg p.1).trans hXM.le) htM

/-- Local uniform convergence on the FULL strict domain of the manuscript. -/
theorem QApprox_tendstoLocallyUniformlyOn (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    TendstoLocallyUniformlyOn
      (fun N (p : Record R × EuclideanSpace ℂ Index) => QApprox s R p.1 p.2 N)
      (fun p => QSeries s R p.1 p.2) Filter.atTop {p | theta groupedB s ‖p.1‖ < 1} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro p hp
  obtain ⟨S,hS,hconv⟩ := local_uniform_neighborhood s R hs hR hsR p hp
  exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,hconv⟩

/-- Local NORMAL convergence is witnessed by a nonnegative summable norm
majorant on a genuine neighborhood of every original strict-domain point. -/
theorem original_output_series_locally_normal (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : theta groupedB s ‖p.1‖ < 1) :
    ∃ S ∈ 𝓝 p, ∃ g : ℕ → ℝ, Summable g ∧ (∀ r, 0 ≤ g r) ∧
      ∀ q ∈ S, ∀ r, ‖QOutputPiece s R q.1 q.2 r‖ ≤ g r := by
  obtain ⟨t,M,hst,htR,hXM,htM⟩ := interior_parameters s R hsR p.1 hp
  let A := ‖p.2‖+1
  have hM : 0 ≤ M := (norm_nonneg p.1).trans hXM.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hn := output_normal_on_ball s t R hs (hs.trans hst) hR hst htR M A hM htM
  refine ⟨parameterBall R M A,parameterBall_mem_nhds R M A p hXM (by dsimp [A]; linarith),
    _,hn.1,?_,hn.2⟩
  intro r
  exact mul_nonneg (pow_nonneg (div_nonneg hs.le (hs.trans hst).le) r)
    (mul_nonneg (nonlinearBudget_nonneg t R M (hs.trans hst).le htR hM htM) hA)

end ProjectiveTwistorEinsteinGerms.ActualOriginalFieldLocalNormal
end
