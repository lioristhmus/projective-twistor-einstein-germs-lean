module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualQSeriesOriginalIdentification
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedRecordTruncation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFieldUniformTail

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedRecordTruncation
open ActualRecordNonlinearMajorantSum ActualAnalyticQSeries ActualRecordOriginalField
open ActualQSeriesOriginalIdentification
open scoped BigOperators ENNReal Topology

theorem weight_radius_scaling (s t : ℝ) (ht : 0 < t) (j : ℕ) :
    weight s j = (s / t)^j * weight t j := by
  unfold weight
  rw [div_pow]
  field_simp [ht.ne',Nat.factorial_ne_zero j]

theorem restrict_coordinate_norm (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (Y : Record t) (j : ℕ) :
    ‖encoded s (restrict s t hs ht hst Y) j‖ = (s / t)^j * ‖encoded t Y j‖ := by
  rw [norm_encoded_eq_term s hs,norm_encoded_eq_term t ht,restrict_toFamily,
    weight_radius_scaling s t ht j]
  ring

/-- A smaller analytic radius gives a geometric tail in the ORIGINAL norm. -/
theorem restrict_tail_le (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s < t)
    (Y : Record t) (N : ℕ) :
    ‖restrict s t hs ht hst.le Y - truncate s (restrict s t hs ht hst.le Y) N‖ ≤
      (s / t)^N * ‖Y‖ := by
  let Z := restrict s t hs ht hst.le Y
  have hq : 0 ≤ s / t := div_nonneg hs.le ht.le
  have hq1 : s / t ≤ 1 := ((div_lt_one ht).mpr hst).le
  have hterm (j : ℕ) : ‖encoded s (Z - truncate s Z N) j‖ ≤
      (s / t)^N * ‖encoded t Y j‖ := by
    change ‖encoded s Z j - encoded s (truncate s Z N) j‖ ≤ _
    rw [encoded_truncate]
    by_cases hj : j < N
    · rw [ite_eq_left hj,sub_self,norm_zero]
      exact mul_nonneg (pow_nonneg hq N) (norm_nonneg _)
    · rw [ite_eq_right hj,sub_zero]
      change ‖encoded s (restrict s t hs ht hst.le Y) j‖ ≤ _
      rw [restrict_coordinate_norm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 (by omega)) (norm_nonneg _)
  calc
    ‖Z - truncate s Z N‖ = ∑' j, ‖encoded s (Z - truncate s Z N) j‖ := encoded_norm s _
    _ ≤ ∑' j, (s / t)^N * ‖encoded t Y j‖ :=
      (encoded_summable s _).tsum_le_tsum hterm ((encoded_summable t Y).mul_left _)
    _ = (s / t)^N * (∑' j, ‖encoded t Y j‖) := (encoded_summable t Y).tsum_mul_left _
    _ = (s / t)^N * ‖Y‖ := by rw [← encoded_norm t Y]

theorem toFamily_injective (s : ℝ) (hs : 0 < s) : Function.Injective (toFamily s) := by
  intro X Y h
  apply lp.ext
  funext j
  change encoded s X j = encoded s Y j
  rw [← weightedFamily_toFamily s hs X j,← weightedFamily_toFamily s hs Y j,h]

theorem theta_mono_mass (s x M : ℝ) (hxM : x ≤ M) :
    theta groupedB s x ≤ theta groupedB s M :=
  mul_le_mul_of_nonneg_left hxM (mul_nonneg groupedB_pos.le (sq_nonneg s))

theorem theta_mono_radius (s t M : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hM : 0 ≤ M) :
    theta groupedB s M ≤ theta groupedB t M :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) groupedB_pos.le) hM

theorem degreeCost_mono_mass (s R x M : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hx : 0 ≤ x) (hxM : x ≤ M) (n : ℕ) :
    degreeCost groupedA groupedB s R x n ≤ degreeCost groupedA groupedB s R M n := by
  have hq : 0 ≤ s / R := div_nonneg hs hR.le
  have hq1 : 0 < 1 - s / R := sub_pos.mpr ((div_lt_one hR).mpr hsR)
  have hA := groupedA_pos
  have hB := groupedB_pos
  unfold degreeCost
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxM (n+2)) (by positivity)

/-- Monotonicity follows termwise from the actual degree series;the exact
original rational closed form is retained without an assumed monotonicity. -/
theorem nonlinearBudget_mono_mass (s R x M : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hx : 0 ≤ x) (hxM : x ≤ M) (htM : theta groupedB s M < 1) :
    nonlinearBudget groupedA groupedB s R x ≤ nonlinearBudget groupedA groupedB s R M := by
  have ht0x : 0 ≤ theta groupedB s x :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) hx
  have ht0M : 0 ≤ theta groupedB s M :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) (hx.trans hxM)
  have ht1x := (theta_mono_mass s x M hxM).trans_lt htM
  have hxsum := degreeCost_hasSum groupedA groupedB s R x hR hsR ht0x ht1x
  have hMsum := degreeCost_hasSum groupedA groupedB s R M hR hsR ht0M htM
  calc
    nonlinearBudget groupedA groupedB s R x = ∑' n, degreeCost groupedA groupedB s R x n :=
      hxsum.tsum_eq.symm
    _ ≤ ∑' n, degreeCost groupedA groupedB s R M n :=
      hxsum.summable.tsum_le_tsum (degreeCost_mono_mass s R x M hs hR hsR hx hxM) hMsum.summable
    _ = nonlinearBudget groupedA groupedB s R M := hMsum.tsum_eq

theorem nonlinearBudget_nonneg (s R M : ℝ) (hs : 0 ≤ s) (hsR : s < R)
    (hM : 0 ≤ M) (htM : theta groupedB s M < 1) :
    0 ≤ nonlinearBudget groupedA groupedB s R M := by
  have hA := groupedA_pos
  have ht0 : 0 ≤ theta groupedB s M :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) hM
  have hd : 0 < R-s := sub_pos.mpr hsR
  have hnum : 0 < 2-theta groupedB s M := by linarith
  unfold nonlinearBudget
  positivity

/-- Common original closed-form bound over an entire input/direction ball. -/
theorem QSeries_uniform_bound (t R : ℝ) (ht : 0 < t) (hR : 0 < R) (htR : t < R)
    (M A : ℝ) (hM : 0 ≤ M) (htM : theta groupedB t M < 1)
    (X : Record R) (hX : ‖X‖ ≤ M) (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) :
    ‖QSeries t R X a‖ ≤ nonlinearBudget groupedA groupedB t R M * A := by
  have htX := (theta_mono_mass t ‖X‖ M hX).trans_lt htM
  calc
    ‖QSeries t R X a‖ ≤ nonlinearBudget groupedA groupedB t R ‖X‖ * ‖a‖ :=
      QSeries_norm_bound t R ht.le hR htR X a htX
    _ ≤ nonlinearBudget groupedA groupedB t R M * ‖a‖ :=
      mul_le_mul_of_nonneg_right
        (nonlinearBudget_mono_mass t R ‖X‖ M ht.le hR htR (norm_nonneg X) hX htM) (norm_nonneg a)
    _ ≤ nonlinearBudget groupedA groupedB t R M * A :=
      mul_le_mul_of_nonneg_left ha (nonlinearBudget_nonneg t R M ht.le htR hM htM)

/-- The radius restriction preserves the SAME original QPoint field. -/
theorem QSeries_radius_restrict (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (hst : s < t) (htR : t < R) (X : Record R) (a : EuclideanSpace ℂ Index)
    (htX : theta groupedB t ‖X‖ < 1) :
    restrict s t hs ht hst.le (QSeries t R X a) = QSeries s R X a := by
  have hsX := (theta_mono_radius s t ‖X‖ hs.le hst.le (norm_nonneg X)).trans_lt htX
  apply toFamily_injective s hs
  rw [restrict_toFamily,QSeries_originalField t R ht hR htR X a htX,
    QSeries_originalField s R hs hR (hst.trans htR) X a hsX]

def QApprox (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (N : ℕ) : Record s :=
  truncate s (QSeries s R X a) N

theorem QApprox_original_components (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (htX : theta groupedB s ‖X‖ < 1) (N : ℕ) :
    toFamily s (QApprox s R X a N) = fun r => if r < N then originalField R X a r else 0 := by
  unfold QApprox
  rw [toFamily_truncate,QSeries_originalField s R hs hR hsR X a htX]

/-- The explicit geometric error is uniform in the actual input and direction. -/
theorem QSeries_uniform_tail (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (hst : s < t) (htR : t < R) (M A : ℝ) (hM : 0 ≤ M)
    (htM : theta groupedB t M < 1) (X : Record R) (hX : ‖X‖ ≤ M)
    (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (N : ℕ) :
    ‖QSeries s R X a - QApprox s R X a N‖ ≤
      (s/t)^N * (nonlinearBudget groupedA groupedB t R M * A) := by
  have htX := (theta_mono_mass t ‖X‖ M hX).trans_lt htM
  have hr := QSeries_radius_restrict s t R hs ht hR hst htR X a htX
  unfold QApprox
  rw [← hr]
  exact (restrict_tail_le s t hs ht hst _ N).trans
    (mul_le_mul_of_nonneg_left (QSeries_uniform_bound t R ht hR htR M A hM htM X hX a ha)
      (pow_nonneg (div_nonneg hs.le ht.le) N))

/-- Uniform convergence in the ACTUAL smaller-radius Banach norm on input
and tangent balls,with an interior radius satisfying the original theta condition. -/
theorem QApprox_tendstoUniformlyOn (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (hst : s < t) (htR : t < R) (M A : ℝ) (hM : 0 ≤ M)
    (htM : theta groupedB t M < 1) :
    TendstoUniformlyOn
      (fun N (p : Record R × EuclideanSpace ℂ Index) => QApprox s R p.1 p.2 N)
      (fun p => QSeries s R p.1 p.2) Filter.atTop {p | ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ A} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs.le ht.le)
    ((div_lt_one ht).mpr hst)
  have hlim : Filter.Tendsto
      (fun N : ℕ => (s/t)^N * (nonlinearBudget groupedA groupedB t R M * A))
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const (nonlinearBudget groupedA groupedB t R M * A)
  have he := (tendsto_order.mp hlim).2 ε hε
  filter_upwards [he] with N hN
  intro p hp
  rw [dist_eq_norm]
  exact (QSeries_uniform_tail s t R hs ht hR hst htR M A hM htM p.1 hp.1 p.2 hp.2 N).trans_lt hN

end ProjectiveTwistorEinsteinGerms.ActualOriginalFieldUniformTail
end
