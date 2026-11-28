module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformNativeCartanFamily
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalFreeRecord

/-!
# Uniform original horizontal four-metric, inverse, Einstein equations, and entire free record

For raw `R > 0` and `M ≥ 0`, uses the SAME accepted uniform native ten-coordinate
Cartan family `S = UniformNativeCartanFamily.buildUniformNativeTenSystem R M`
(with internal open-neighborhood margin `M + 1`, leaving original `Record R`
weighted norms and physical decoder radius `R` unchanged), selects ONE positive
four-coordinate radius `ρ ≤ S.invRadius ≤ S.radius` before every bounded initial
record `‖X‖ ≤ M`, and proves on `Metric.ball (0 : Point) ρ`:

1. `OriginalHorizontalMetricDomain.MetricDomain (S.chart X hX) ρ` using the
   literal accepted `actualMetric`, `actualInverse`, `sliceTheta`, `sliceInverse`,
   and fixed `entryBound`, with all quantitative shrink estimates derived from
   `S.K` and the constructed `StepTransportChain`;
2. `HasLeviCivita`, `HasOriginalCurvature`, `HasEinstein`, ALL ordered
   `riemannJet (actualMetric (S.chart X hX)) r x = transportedTensor (S.chart X hX) r x`,
   and `recoveredFamily (S.chart X hX) = toFamily R X`;
3. Joint analytic functions of `(initial Record, four coordinates)` agreeing
   literally with `metricValues` / `inverseValues` (and `sliceRecord`, `sliceTheta`,
   `sliceOmega`, `sliceInverse`, `actualMetric`, `actualInverse`) on bounded inputs,
   analytic with all nondegeneracy/inverse/entry bounds on common neighborhoods
   `Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) ρ` and `Metric.ball (X₀, 0) ρ`
   around every closed bounded initial center `‖X₀‖ ≤ M`;
4. Composition with bounded holomorphic input families `X : E → Record R` on
   `Ω ×ˢ Metric.ball (0 : Point) ρ` and analytic sections on `Ω`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformOriginalEinsteinMetric

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature CoordinateFields MetricFrameOperations
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalCartanTransport OriginalFiniteWords
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open OriginalHorizontalMetricDomain OriginalHorizontalLeviCivita OriginalHorizontalCurvature
open OriginalHorizontalEinstein OriginalHorizontalTensorAnchor
open OriginalHorizontalOrderedCurvature OriginalHorizontalFreeRecord
open OriginalFlowPolynomialEvaluation ActualFullRiemannJets OriginalMetricPairCalculus
open UniformCoframeInverse UniformNativeCartanFamily
open scoped Topology BigOperators

private theorem mem_ball_prod_iff {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x₀ : E) (y₀ : F) (r : ℝ) (p : E × F) :
    p ∈ Metric.ball (x₀, y₀) r ↔ p.1 ∈ Metric.ball x₀ r ∧ p.2 ∈ Metric.ball y₀ r := by
  simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]

/-! ### Quantitative slice Lipschitz radius and fixed metric/inverse entry estimates -/

def sliceLip (K : Fin 10 → ℝ) : ℝ :=
  10 * ‖thetaProjection‖ * uniformTransportLip K

theorem sliceLip_nonneg (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j) :
    0 ≤ sliceLip K :=
  mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (uniformTransportLip_nonneg K hK)

def uniformMetricRadius (r : ℝ) (K : Fin 10 → ℝ) : ℝ :=
  min (uniformInverseRadius r K) (1 / (96 * (sliceLip K + 1)))

theorem uniformMetricRadius_pos {r : ℝ} (hr : 0 < r)
    (K : Fin 10 → ℝ) (hK : ∀ j : Fin 10, 0 ≤ K j) :
    0 < uniformMetricRadius r K := by
  have h96 : 0 < 96 * (sliceLip K + 1) := by
    have := sliceLip_nonneg K hK
    linarith
  exact lt_min (uniformInverseRadius_pos hr K hK) (div_pos zero_lt_one h96)

theorem uniformMetricRadius_le_invRadius (r : ℝ) (K : Fin 10 → ℝ) :
    uniformMetricRadius r K ≤ uniformInverseRadius r K :=
  min_le_left _ _

theorem uniformMetricRadius_le_left (r : ℝ) (K : Fin 10 → ℝ) :
    uniformMetricRadius r K ≤ r :=
  (uniformMetricRadius_le_invRadius r K).trans (uniformInverseRadius_le_left r K)

theorem uniformMetricRadius_le_right (r : ℝ) (K : Fin 10 → ℝ) :
    uniformMetricRadius r K ≤ 1 / (96 * (sliceLip K + 1)) :=
  min_le_right _ _

theorem norm_point_single_le_one (a : Index) :
    ‖(Pi.single a (1 : ℂ) : Point)‖ ≤ (1 : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem metric_entry_cases (a b : Index) :
    FixedTangent.metric a b = 0 ∨ FixedTangent.metric a b = 1 ∨ FixedTangent.metric a b = -1 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    norm_num [FixedTangent.metric, FixedTangent.epsilonLower]

theorem metric_entry_norm_le_one (a b : Index) : ‖FixedTangent.metric a b‖ ≤ 1 := by
  rcases metric_entry_cases a b with h | h | h <;> rw [h] <;> simp

theorem norm_pair_metric_le (v w : Point) :
    ‖pair FixedTangent.metric v w‖ ≤ 16 * ‖v‖ * ‖w‖ := by
  unfold pair
  calc
    ‖∑ a : Index, ∑ b : Index, FixedTangent.metric a b * v a * w b‖
      ≤ ∑ a : Index, ‖∑ b : Index, FixedTangent.metric a b * v a * w b‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Index, ∑ b : Index, ‖FixedTangent.metric a b * v a * w b‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ _a : Index, ∑ _b : Index, (1 : ℝ) * ‖v‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (metric_entry_norm_le_one a b) (norm_le_pi_norm v a)
          (norm_nonneg _) zero_le_one) (norm_le_pi_norm w b) (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg v))
    _ = 16 * ‖v‖ * ‖w‖ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
        ring

def metricOfCoframe (T : Point →L[ℂ] Point) : Matrix Index Index ℂ :=
  (operatorMatrix T).transpose * FixedTangent.metric * operatorMatrix T

def inverseOfCoframe (T : Point →L[ℂ] Point) : Matrix Index Index ℂ :=
  operatorMatrix (Ring.inverse T) * FixedTangent.metricInverse *
    (operatorMatrix (Ring.inverse T)).transpose

theorem metricOfCoframe_entry (T : Point →L[ℂ] Point) (a b : Index) :
    metricOfCoframe T a b =
      pair FixedTangent.metric (T (Pi.single a (1 : ℂ))) (T (Pi.single b (1 : ℂ))) := by
  simp only [metricOfCoframe, Matrix.mul_apply, Matrix.transpose_apply, operatorMatrix_apply,
    pair, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inverseOfCoframe_entry (T : Point →L[ℂ] Point) (a b : Index) :
    inverseOfCoframe T a b =
      pair FixedTangent.metricInverse
        (fun r => operatorMatrix (Ring.inverse T) a r)
        (fun s => operatorMatrix (Ring.inverse T) b s) := by
  simp only [inverseOfCoframe, Matrix.mul_apply, Matrix.transpose_apply, pair, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem metricOfCoframe_symmetric (T : Point →L[ℂ] Point) (a b : Index) :
    metricOfCoframe T a b = metricOfCoframe T b a := by
  rw [metricOfCoframe_entry, metricOfCoframe_entry]
  exact pair_symm FixedTangent.metric FixedTangent.metric_symmetric _ _

theorem operator_matrices_inverse_of_near_one (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    operatorMatrix T * operatorMatrix (Ring.inverse T) = 1 ∧
      operatorMatrix (Ring.inverse T) * operatorMatrix T = 1 := by
  have hu := AnalyticMarkedOperatorInverse.isUnit_of_near_one T h
  constructor
  · rw [← operatorMatrix_mul, Ring.mul_inverse_cancel _ hu, operatorMatrix_one]
  · rw [← operatorMatrix_mul, Ring.inverse_mul_cancel _ hu, operatorMatrix_one]

theorem metricOfCoframe_mul_inverse (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    metricOfCoframe T * inverseOfCoframe T = 1 := by
  let M := operatorMatrix T
  let S := operatorMatrix (Ring.inverse T)
  have hMS : M * S = 1 := (operator_matrices_inverse_of_near_one T h).1
  have hSM : S * M = 1 := (operator_matrices_inverse_of_near_one T h).2
  have hη : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_mul_self]
  change (M.transpose * FixedTangent.metric * M) *
    (S * FixedTangent.metricInverse * S.transpose) = 1
  calc
    _ = M.transpose * FixedTangent.metric * (M * S) * FixedTangent.metricInverse * S.transpose := by
      noncomm_ring
    _ = M.transpose * (FixedTangent.metric * FixedTangent.metricInverse) * S.transpose := by
      rw [hMS]
      noncomm_ring
    _ = M.transpose * S.transpose := by rw [hη]; simp
    _ = 1 := by rw [← Matrix.transpose_mul, hSM, Matrix.transpose_one]

theorem inverse_mul_metricOfCoframe (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    inverseOfCoframe T * metricOfCoframe T = 1 := by
  let M := operatorMatrix T
  let S := operatorMatrix (Ring.inverse T)
  have hMS : M * S = 1 := (operator_matrices_inverse_of_near_one T h).1
  have hSM : S * M = 1 := (operator_matrices_inverse_of_near_one T h).2
  have hη : FixedTangent.metricInverse * FixedTangent.metric = 1 := by
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_mul_self]
  change (S * FixedTangent.metricInverse * S.transpose) *
    (M.transpose * FixedTangent.metric * M) = 1
  calc
    _ = S * FixedTangent.metricInverse * (S.transpose * M.transpose) * FixedTangent.metric * M := by
      noncomm_ring
    _ = S * (FixedTangent.metricInverse * FixedTangent.metric) * M := by
      rw [← Matrix.transpose_mul, hMS, Matrix.transpose_one]
      noncomm_ring
    _ = S * M := by rw [hη]; simp
    _ = 1 := hSM

theorem metricOfCoframe_det_ne_zero (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 2 : ℝ)) : (metricOfCoframe T).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (metricOfCoframe_mul_inverse T h)).ne_zero

theorem inverseOfCoframe_eq_ordinary (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 2 : ℝ)) :
    inverseOfCoframe T = (metricOfCoframe T)⁻¹ :=
  left_inv_eq_right_inv (inverse_mul_metricOfCoframe T h)
    (Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_right_inverse (metricOfCoframe_mul_inverse T h)))

theorem norm_metricOfCoframe_entry_le (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 96 : ℝ)) (a b : Index) :
    ‖metricOfCoframe T a b‖ ≤ entryBound := by
  have h2 : ‖1 - T‖ < (1 / 2 : ℝ) := h.trans (by norm_num)
  have hT : ‖T‖ ≤ 2 := AnalyticMarkedOperatorInverse.norm_le_two T h2
  let u : Point := Pi.single a (1 : ℂ)
  let v : Point := Pi.single b (1 : ℂ)
  have hu : ‖u‖ ≤ 1 := norm_point_single_le_one a
  have hv : ‖v‖ ≤ 1 := norm_point_single_le_one b
  have hTu : ‖T u - u‖ ≤ ‖1 - T‖ := by
    have heq : T u - u = -((1 - T) u) := by
      simp only [sub_apply, one_apply_eq_self]
      abel
    rw [heq, norm_neg]
    exact ((1 - T).le_opNorm u).trans (by
      calc
        ‖1 - T‖ * ‖u‖ ≤ ‖1 - T‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ = ‖1 - T‖ := mul_one _)
  have hTv_sub : ‖T v - v‖ ≤ ‖1 - T‖ := by
    have heq : T v - v = -((1 - T) v) := by
      simp only [sub_apply, one_apply_eq_self]
      abel
    rw [heq, norm_neg]
    exact ((1 - T).le_opNorm v).trans (by
      calc
        ‖1 - T‖ * ‖v‖ ≤ ‖1 - T‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖1 - T‖ := mul_one _)
  have hTv : ‖T v‖ ≤ 2 := (T.le_opNorm v).trans (by
    calc
      ‖T‖ * ‖v‖ ≤ 2 * 1 := mul_le_mul hT hv (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2)
  have hdiff_eq : metricOfCoframe T a b - etaValues a b =
      pair FixedTangent.metric (T u - u) (T v) + pair FixedTangent.metric u (T v - v) := by
    rw [metricOfCoframe_entry]
    change pair FixedTangent.metric (T u) (T v) - FixedTangent.metric a b = _
    rw [← pair_single_single FixedTangent.metric a b]
    change pair FixedTangent.metric (T u) (T v) - pair FixedTangent.metric u v = _
    rw [pair_sub_left, pair_sub_right]
    ring
  have hdiff_le : ‖metricOfCoframe T a b - etaValues a b‖ ≤ 48 * ‖1 - T‖ := by
    rw [hdiff_eq]
    calc
      ‖pair FixedTangent.metric (T u - u) (T v) + pair FixedTangent.metric u (T v - v)‖
        ≤ ‖pair FixedTangent.metric (T u - u) (T v)‖ +
          ‖pair FixedTangent.metric u (T v - v)‖ := norm_add_le _ _
      _ ≤ 16 * ‖T u - u‖ * ‖T v‖ + 16 * ‖u‖ * ‖T v - v‖ :=
          add_le_add (norm_pair_metric_le _ _) (norm_pair_metric_le _ _)
      _ ≤ 16 * ‖1 - T‖ * 2 + 16 * 1 * ‖1 - T‖ := by
          nlinarith [norm_nonneg (T u - u), norm_nonneg (T v), norm_nonneg u,
            norm_nonneg (T v - v), norm_nonneg (1 - T)]
      _ = 48 * ‖1 - T‖ := by ring
  have hnorm_sum : ‖metricOfCoframe T a b‖ ≤
      ‖metricOfCoframe T a b - etaValues a b‖ + ‖etaValues a b‖ := by
    calc
      ‖metricOfCoframe T a b‖
        = ‖(metricOfCoframe T a b - etaValues a b) + etaValues a b‖ := by rw [sub_add_cancel]
      _ ≤ ‖metricOfCoframe T a b - etaValues a b‖ + ‖etaValues a b‖ := norm_add_le _ _
  have heta : ‖etaValues a b‖ ≤ ‖etaValues‖ :=
    (norm_le_pi_norm (etaValues a) b).trans (norm_le_pi_norm etaValues a)
  change ‖metricOfCoframe T a b‖ ≤ ‖etaValues‖ + 1
  linarith

theorem norm_inverseOfCoframe_entry_le (T : Point →L[ℂ] Point)
    (h : ‖1 - T‖ < (1 / 96 : ℝ)) (a b : Index) :
    ‖inverseOfCoframe T a b‖ ≤ entryBound := by
  have h2 : ‖1 - T‖ < (1 / 2 : ℝ) := h.trans (by norm_num)
  let S := Ring.inverse T
  have hu := AnalyticMarkedOperatorInverse.isUnit_of_near_one T h2
  have hTS : T * S = 1 := Ring.mul_inverse_cancel T hu
  have hS_norm : ‖S‖ ≤ 2 := AnalyticMarkedOperatorInverse.norm_inverse_le_two T h2
  have hS_sub_eq : S - 1 = (1 - T) * S := by
    rw [sub_mul, one_mul, hTS]
  have hS_sub_norm : ‖S - 1‖ ≤ ‖1 - T‖ * 2 := by
    rw [hS_sub_eq]
    exact (norm_mul_le (1 - T) S).trans (mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _))
  let row : Index → Point := fun c r => operatorMatrix S c r
  let e : Index → Point := fun c => Pi.single c (1 : ℂ)
  have hrow_sub (c : Index) : ‖row c - e c‖ ≤ 2 * ‖1 - T‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun r => ?_
    have heq : (row c - e c) r = ((S - 1) (Pi.single r (1 : ℂ))) c := by
      rw [Pi.sub_apply, sub_apply, one_apply_eq_self, Pi.sub_apply]
      dsimp only [row, e]
      rw [operatorMatrix_apply]
      simp only [Pi.single_apply]
      by_cases hcr : c = r
      · subst hcr; simp
      · simp [hcr, Ne.symm hcr]
    rw [heq]
    calc
      ‖((S - 1) (Pi.single r (1 : ℂ))) c‖
        ≤ ‖(S - 1) (Pi.single r (1 : ℂ))‖ := norm_le_pi_norm _ c
      _ ≤ ‖S - 1‖ * ‖(Pi.single r (1 : ℂ) : Point)‖ := (S - 1).le_opNorm _
      _ ≤ (‖1 - T‖ * 2) * 1 :=
          mul_le_mul hS_sub_norm (norm_point_single_le_one r) (norm_nonneg _) (by positivity)
      _ = 2 * ‖1 - T‖ := by ring
  have hrow_norm (c : Index) : ‖row c‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun r => ?_
    calc
      ‖row c r‖ = ‖S (Pi.single r (1 : ℂ)) c‖ := rfl
      _ ≤ ‖S (Pi.single r (1 : ℂ))‖ := norm_le_pi_norm _ c
      _ ≤ ‖S‖ * ‖(Pi.single r (1 : ℂ) : Point)‖ := S.le_opNorm _
      _ ≤ 2 * 1 := mul_le_mul hS_norm (norm_point_single_le_one r) (norm_nonneg _) (by norm_num)
      _ = 2 := by ring
  have he_norm (c : Index) : ‖e c‖ ≤ 1 := norm_point_single_le_one c
  have hdiff_eq : inverseOfCoframe T a b - etaValues a b =
      pair FixedTangent.metric (row a - e a) (row b) +
        pair FixedTangent.metric (e a) (row b - e b) := by
    rw [inverseOfCoframe_entry]
    change pair FixedTangent.metricInverse (row a) (row b) - FixedTangent.metric a b = _
    rw [FixedTangent.metricInverse_eq_metric, ← pair_single_single FixedTangent.metric a b]
    change pair FixedTangent.metric (row a) (row b) - pair FixedTangent.metric (e a) (e b) = _
    rw [pair_sub_left, pair_sub_right]
    ring
  have hdiff_le : ‖inverseOfCoframe T a b - etaValues a b‖ ≤ 96 * ‖1 - T‖ := by
    rw [hdiff_eq]
    calc
      ‖pair FixedTangent.metric (row a - e a) (row b) +
          pair FixedTangent.metric (e a) (row b - e b)‖
        ≤ ‖pair FixedTangent.metric (row a - e a) (row b)‖ +
          ‖pair FixedTangent.metric (e a) (row b - e b)‖ := norm_add_le _ _
      _ ≤ 16 * ‖row a - e a‖ * ‖row b‖ + 16 * ‖e a‖ * ‖row b - e b‖ :=
          add_le_add (norm_pair_metric_le _ _) (norm_pair_metric_le _ _)
      _ ≤ 16 * (2 * ‖1 - T‖) * 2 + 16 * 1 * (2 * ‖1 - T‖) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left (hrow_sub a) (by norm_num : (0 : ℝ) ≤ 16))
              (hrow_norm b) (norm_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left (he_norm a) (by norm_num : (0 : ℝ) ≤ 16))
              (hrow_sub b) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16 * 1))
      _ = 96 * ‖1 - T‖ := by ring
  have hnorm_sum : ‖inverseOfCoframe T a b‖ ≤
      ‖inverseOfCoframe T a b - etaValues a b‖ + ‖etaValues a b‖ := by
    calc
      ‖inverseOfCoframe T a b‖
        = ‖(inverseOfCoframe T a b - etaValues a b) + etaValues a b‖ := by rw [sub_add_cancel]
      _ ≤ ‖inverseOfCoframe T a b - etaValues a b‖ + ‖etaValues a b‖ := norm_add_le _ _
  have heta : ‖etaValues a b‖ ≤ ‖etaValues‖ :=
    (norm_le_pi_norm (etaValues a) b).trans (norm_le_pi_norm etaValues a)
  change ‖inverseOfCoframe T a b‖ ≤ ‖etaValues‖ + 1
  linarith

theorem one_sub_sliceTheta_eq {A R N : ℝ} {X₀ : Record R}
    (C : Chart A R N (fun i : Fin 10 => i) X₀) (x : Point) :
    1 - sliceTheta C x = thetaProjection.comp ((1 - coframe C (embedding x)).comp embedding) := by
  ext v a
  change v a - thetaProjection (coframe C (embedding x) (embedding v)) a =
    thetaProjection ((1 - coframe C (embedding x)) (embedding v)) a
  rw [sub_apply, one_apply_eq_self, map_sub,
    Pi.sub_apply, thetaProjection_embedding]

theorem norm_one_sub_sliceTheta_le {A R N : ℝ} {X₀ : Record R}
    (C : Chart A R N (fun i : Fin 10 => i) X₀) (x : Point) :
    ‖1 - sliceTheta C x‖ ≤ ‖thetaProjection‖ * ‖1 - coframe C (embedding x)‖ := by
  rw [one_sub_sliceTheta_eq]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  calc
    ‖thetaProjection ((1 - coframe C (embedding x)) (embedding v))‖
      ≤ ‖thetaProjection‖ * ‖(1 - coframe C (embedding x)) (embedding v)‖ :=
        thetaProjection.le_opNorm _
    _ ≤ ‖thetaProjection‖ * (‖1 - coframe C (embedding x)‖ * ‖embedding v‖) :=
        mul_le_mul_of_nonneg_left
          ((1 - coframe C (embedding x)).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖thetaProjection‖ * (‖1 - coframe C (embedding x)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (embedding_norm_le v) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖thetaProjection‖ * ‖1 - coframe C (embedding x)‖ * ‖v‖ := by ring

theorem norm_one_sub_sliceTheta_le_of_stepTransportChain {A R N : ℝ} {X₀ : Record R}
    (C : Chart A R N (fun i : Fin 10 => i) X₀) (r : ℝ) (K : Fin 10 → ℝ)
    (hchain : StepTransportChain r (fun i : Fin 10 => i) C.columns K)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) r) :
    ‖1 - sliceTheta C x‖ ≤ sliceLip K * ‖x‖ := by
  have hK0 : 0 ≤ uniformTransportLip K :=
    uniformTransportLip_nonneg K (stepTransportChain_exists_transportColumns hchain).1
  have hco : ‖1 - coframe C (embedding x)‖ ≤ 10 * (uniformTransportLip K * ‖x‖) := by
    rw [norm_sub_rev]
    refine (coframe_norm_sub_one_of_stepTransportChain C r K hchain (embedding x)
      (embedding_mem_ball x r hx)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (embedding_norm_le x) hK0) (by norm_num)
  calc
    ‖1 - sliceTheta C x‖
      ≤ ‖thetaProjection‖ * ‖1 - coframe C (embedding x)‖ :=
        norm_one_sub_sliceTheta_le C x
    _ ≤ ‖thetaProjection‖ * (10 * (uniformTransportLip K * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hco (norm_nonneg _)
    _ = sliceLip K * ‖x‖ := by unfold sliceLip; ring

theorem norm_one_sub_sliceTheta_lt_of_stepTransportChain {A R N : ℝ} {X₀ : Record R}
    (C : Chart A R N (fun i : Fin 10 => i) X₀) (r : ℝ) (K : Fin 10 → ℝ)
    (hK : ∀ j : Fin 10, 0 ≤ K j)
    (hchain : StepTransportChain r (fun i : Fin 10 => i) C.columns K)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) (uniformMetricRadius r K)) :
    ‖1 - sliceTheta C x‖ < (1 / 96 : ℝ) := by
  have hxr : x ∈ Metric.ball (0 : Point) r :=
    Metric.ball_subset_ball (uniformMetricRadius_le_left r K) hx
  have hx_lip : ‖1 - sliceTheta C x‖ ≤ sliceLip K * ‖x‖ :=
    norm_one_sub_sliceTheta_le_of_stepTransportChain C r K hchain x hxr
  have hxnorm : ‖x‖ < uniformMetricRadius r K := by
    rw [← dist_zero_right]
    exact Metric.mem_ball.mp hx
  have hxs : ‖x‖ < 1 / (96 * (sliceLip K + 1)) :=
    hxnorm.trans_le (uniformMetricRadius_le_right r K)
  have h96 : 0 < 96 * (sliceLip K + 1) := by
    have := sliceLip_nonneg K hK
    linarith
  have hmul : ‖x‖ * (96 * (sliceLip K + 1)) < 1 := (lt_div_iff₀ h96).mp hxs
  have h1 : sliceLip K * ‖x‖ ≤ (sliceLip K + 1) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)
  have h2 : 96 * (sliceLip K * ‖x‖) ≤ ‖x‖ * (96 * (sliceLip K + 1)) := by
    calc
      96 * (sliceLip K * ‖x‖) ≤ 96 * ((sliceLip K + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = ‖x‖ * (96 * (sliceLip K + 1)) := by ring
  linarith

/-! ### Joint functions on `Record R × Point` agreeing literally with slice objects -/

def jointSliceRecord {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Record (outputRadius S.plan) :=
  S.U (q.1, embedding q.2)

def jointSliceTheta {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Point →L[ℂ] Point :=
  (thetaProjection.comp (jointCoframe S.columns (q.1, embedding q.2))).comp embedding

def jointSliceOmega {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Point →L[ℂ] MatrixValues :=
  (omegaProjection.comp (jointCoframe S.columns (q.1, embedding q.2))).comp embedding

def jointSliceInverse {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Point →L[ℂ] Point :=
  Ring.inverse (jointSliceTheta S q)

def jointMetric {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Matrix Index Index ℂ :=
  metricOfCoframe (jointSliceTheta S q)

def jointInverse {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    Matrix Index Index ℂ :=
  inverseOfCoframe (jointSliceTheta S q)

def jointMetricValues {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    MatrixValues :=
  fun a b => jointMetric S q a b

def jointInverseValues {R M : ℝ} (S : UniformNativeTenSystem R M) (q : Record R × Point) :
    MatrixValues :=
  fun a b => jointInverse S q a b

theorem jointSliceRecord_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointSliceRecord S (X, x) = sliceRecord (S.chart X hX) x := by
  change S.U (X, embedding x) = (S.chart X hX).U (embedding x)
  rw [S.chart_U X hX]

theorem jointSliceTheta_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointSliceTheta S (X, x) = sliceTheta (S.chart X hX) x := by
  unfold jointSliceTheta sliceTheta theta coframe jointCoframe
  rw [S.chart_columns X hX]

theorem jointSliceOmega_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointSliceOmega S (X, x) = sliceOmega (S.chart X hX) x := by
  unfold jointSliceOmega sliceOmega omega coframe jointCoframe
  rw [S.chart_columns X hX]

theorem jointSliceInverse_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointSliceInverse S (X, x) = sliceInverse (S.chart X hX) x := by
  unfold jointSliceInverse sliceInverse
  rw [jointSliceTheta_eq S X hX x]

theorem jointMetric_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointMetric S (X, x) = actualMetric (S.chart X hX) x := by
  unfold jointMetric
  change metricOfCoframe (jointSliceTheta S (X, x)) = metricOfCoframe (sliceTheta (S.chart X hX) x)
  rw [jointSliceTheta_eq S X hX x]

theorem jointInverse_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointInverse S (X, x) = actualInverse (S.chart X hX) x := by
  unfold jointInverse
  change inverseOfCoframe (jointSliceTheta S (X, x)) = inverseOfCoframe (sliceTheta (S.chart X hX) x)
  rw [jointSliceTheta_eq S X hX x]

theorem jointMetricValues_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointMetricValues S (X, x) = metricValues (S.chart X hX) x := by
  funext a b
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) (jointMetric_eq S X hX x)

theorem jointInverseValues_eq {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) (x : Point) :
    jointInverseValues S (X, x) = inverseValues (S.chart X hX) x := by
  funext a b
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) (jointInverse_eq S X hX x)

theorem jointMetric_entry {R M : ℝ} (S : UniformNativeTenSystem R M)
    (q : Record R × Point) (a b : Index) :
    jointMetric S q a b =
      pair FixedTangent.metric
        (jointSliceTheta S q (Pi.single a (1 : ℂ)))
        (jointSliceTheta S q (Pi.single b (1 : ℂ))) :=
  metricOfCoframe_entry (jointSliceTheta S q) a b

theorem jointInverse_entry {R M : ℝ} (S : UniformNativeTenSystem R M)
    (q : Record R × Point) (a b : Index) :
    jointInverse S q a b =
      pair FixedTangent.metricInverse
        (fun r => operatorMatrix (jointSliceInverse S q) a r)
        (fun s => operatorMatrix (jointSliceInverse S q) b s) :=
  inverseOfCoframe_entry (jointSliceTheta S q) a b

theorem jointSliceTheta_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointSliceTheta S (X, 0) = 1 := by
  rw [jointSliceTheta_eq S X hX 0, sliceTheta_mark]

theorem jointSliceOmega_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointSliceOmega S (X, 0) = 0 := by
  rw [jointSliceOmega_eq S X hX 0, sliceOmega_mark]

theorem jointSliceInverse_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointSliceInverse S (X, 0) = 1 := by
  rw [jointSliceInverse_eq S X hX 0, sliceInverse_mark]

theorem jointMetric_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointMetric S (X, 0) = FixedTangent.metric := by
  rw [jointMetric_eq S X hX 0, actualMetric_mark]

theorem jointInverse_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointInverse S (X, 0) = FixedTangent.metricInverse := by
  rw [jointInverse_eq S X hX 0, actualInverse_mark]

theorem jointMetricValues_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointMetricValues S (X, 0) = etaValues := by
  rw [jointMetricValues_eq S X hX 0, metricValues_mark]

theorem jointInverseValues_mark {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X : Record R) (hX : ‖X‖ ≤ M) :
    jointInverseValues S (X, 0) = etaValues := by
  rw [jointInverseValues_eq S X hX 0, inverseValues_mark]

/-! ### Joint holomorphy and uniform bounds on common neighborhoods -/

theorem analyticAt_slicePair {R : ℝ} (q : Record R × Point) :
    AnalyticAt ℂ (fun u : Record R × Point => (u.1, embedding u.2)) q :=
  analyticAt_fst.prod ((embedding.analyticAt q.2).comp analyticAt_snd)

theorem joint_analytic_record {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceRecord S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) := by
  intro q hq
  have hmem : (q.1, embedding q.2) ∈ Metric.ball (X₀, (0 : Column)) S.radius :=
    (mem_ball_prod_iff X₀ (0 : Column) S.radius (q.1, embedding q.2)).mpr
      ⟨hq.1, embedding_mem_ball q.2 S.radius hq.2⟩
  exact AnalyticAt.comp (f := fun u : Record R × Point => (u.1, embedding u.2)) (g := S.U)
    (S.joint_analytic_record X₀ hX₀ _ hmem) (analyticAt_slicePair q)

theorem joint_analytic_sliceTheta {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceTheta S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) := by
  intro q hq
  have hmem : (q.1, embedding q.2) ∈ Metric.ball (X₀, (0 : Column)) S.radius :=
    (mem_ball_prod_iff X₀ (0 : Column) S.radius (q.1, embedding q.2)).mpr
      ⟨hq.1, embedding_mem_ball q.2 S.radius hq.2⟩
  have hcf : AnalyticAt ℂ (fun u : Record R × Point =>
      jointCoframe S.columns (u.1, embedding u.2)) q :=
    AnalyticAt.comp (f := fun u : Record R × Point => (u.1, embedding u.2))
      (g := jointCoframe S.columns)
      (S.joint_analytic_coframe X₀ hX₀ _ hmem) (analyticAt_slicePair q)
  have hθ : AnalyticAt ℂ (fun u : Record R × Point =>
      thetaProjection.comp (jointCoframe S.columns (u.1, embedding u.2))) q :=
    AnalyticAt.comp
      (f := fun u : Record R × Point => jointCoframe S.columns (u.1, embedding u.2))
      (g := fun A : Column →L[ℂ] Column => thetaProjection.comp A)
      ((ContinuousLinearMap.compL ℂ Column Column Point thetaProjection).analyticAt
        (jointCoframe S.columns (q.1, embedding q.2))) hcf
  exact AnalyticAt.comp
    (f := fun u : Record R × Point =>
      thetaProjection.comp (jointCoframe S.columns (u.1, embedding u.2)))
    (g := fun B : Column →L[ℂ] Point => B.comp embedding)
    (((ContinuousLinearMap.compL ℂ Point Column Point).flip embedding).analyticAt
      (thetaProjection.comp (jointCoframe S.columns (q.1, embedding q.2)))) hθ

theorem joint_analytic_sliceOmega {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceOmega S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) := by
  intro q hq
  have hmem : (q.1, embedding q.2) ∈ Metric.ball (X₀, (0 : Column)) S.radius :=
    (mem_ball_prod_iff X₀ (0 : Column) S.radius (q.1, embedding q.2)).mpr
      ⟨hq.1, embedding_mem_ball q.2 S.radius hq.2⟩
  have hcf : AnalyticAt ℂ (fun u : Record R × Point =>
      jointCoframe S.columns (u.1, embedding u.2)) q :=
    AnalyticAt.comp (f := fun u : Record R × Point => (u.1, embedding u.2))
      (g := jointCoframe S.columns)
      (S.joint_analytic_coframe X₀ hX₀ _ hmem) (analyticAt_slicePair q)
  have hω : AnalyticAt ℂ (fun u : Record R × Point =>
      omegaProjection.comp (jointCoframe S.columns (u.1, embedding u.2))) q :=
    AnalyticAt.comp
      (f := fun u : Record R × Point => jointCoframe S.columns (u.1, embedding u.2))
      (g := fun A : Column →L[ℂ] Column => omegaProjection.comp A)
      ((ContinuousLinearMap.compL ℂ Column Column MatrixValues omegaProjection).analyticAt
        (jointCoframe S.columns (q.1, embedding q.2))) hcf
  exact AnalyticAt.comp
    (f := fun u : Record R × Point =>
      omegaProjection.comp (jointCoframe S.columns (u.1, embedding u.2)))
    (g := fun B : Column →L[ℂ] MatrixValues => B.comp embedding)
    (((ContinuousLinearMap.compL ℂ Point Column MatrixValues).flip embedding).analyticAt
      (omegaProjection.comp (jointCoframe S.columns (q.1, embedding q.2)))) hω

theorem joint_analytic_metricValues {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointMetricValues S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) := by
  intro q hq
  have hθ := joint_analytic_sliceTheta S X₀ hX₀ q hq
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  have heq : (fun u : Record R × Point => jointMetricValues S u a b) =
      fun u => pair FixedTangent.metric
        (jointSliceTheta S u (Pi.single a (1 : ℂ)))
        (jointSliceTheta S u (Pi.single b (1 : ℂ))) :=
    funext (fun u => jointMetric_entry S u a b)
  rw [heq]
  exact analyticAt_pair (fun _ _ => analyticAt_const)
    (fun i => analyticAt_operator_entry hθ i a)
    (fun j => analyticAt_operator_entry hθ j b)

theorem joint_analytic_metric_entry {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) (a b : Index) :
    AnalyticOnNhd ℂ (fun q => jointMetric S q a b)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) := by
  intro q hq
  have hm := joint_analytic_metricValues S X₀ hX₀ q hq
  exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hm) a)) b

theorem analyticAt_jointInverseValues {R M : ℝ} (S : UniformNativeTenSystem R M)
    (q : Record R × Point)
    (hθ : AnalyticAt ℂ (jointSliceTheta S) q)
    (h : ‖1 - jointSliceTheta S q‖ < (1 / 2 : ℝ)) :
    AnalyticAt ℂ (jointInverseValues S) q := by
  have hi : AnalyticAt ℂ (jointSliceInverse S) q :=
    AnalyticMarkedOperatorInverse.analyticAt_inverse hθ h
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  have heq : (fun u : Record R × Point => jointInverseValues S u a b) =
      fun u => pair FixedTangent.metricInverse
        (fun r => operatorMatrix (jointSliceInverse S u) a r)
        (fun s => operatorMatrix (jointSliceInverse S u) b s) :=
    funext (fun u => jointInverse_entry S u a b)
  rw [heq]
  exact analyticAt_pair (fun _ _ => analyticAt_const)
    (fun r => analyticAt_operator_entry hi a r)
    (fun s => analyticAt_operator_entry hi b s)

theorem buildUniformNativeTenSystem_jointSliceTheta_lt
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) (q : Record R × Point)
    (hq : q ∈ Metric.ball X₀ (buildUniformNativeTenSystem R M hR hM).radius ×ˢ
      Metric.ball (0 : Point)
        (uniformMetricRadius (buildUniformNativeTenSystem R M hR hM).radius
          (buildUniformNativeTenSystem R M hR hM).K)) :
    ‖1 - jointSliceTheta (buildUniformNativeTenSystem R M hR hM) q‖ < (1 / 96 : ℝ) := by
  let S := buildUniformNativeTenSystem R M hR hM
  have hM1 : 0 ≤ M + 1 := by linarith
  let T := uniformTower R (M + 1) hR hM1 10 (fun i => i)
  have hX_sub : ‖q.1 - X₀‖ < S.radius := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hq.1
  have hsum := norm_add_le (q.1 - X₀) X₀
  rw [sub_add_cancel] at hsum
  have hq1_bound : ‖q.1‖ ≤ M + 1 := by linarith [hsum, hX_sub, S.radius_le_one, hX₀]
  let C_q := T.chart q.1 hq1_bound
  have hθ : jointSliceTheta S q = sliceTheta C_q q.2 := by
    unfold jointSliceTheta sliceTheta theta coframe jointCoframe
    rw [T.chart_columns q.1 hq1_bound]
    rfl
  rw [hθ]
  exact norm_one_sub_sliceTheta_lt_of_stepTransportChain C_q T.radius T.K
    T.K_nonneg (T.transportChain q.1 hq1_bound) q.2 hq.2

theorem buildUniformNativeTenSystem_joint_bounds
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) (q : Record R × Point)
    (hq : q ∈ Metric.ball X₀ (buildUniformNativeTenSystem R M hR hM).radius ×ˢ
      Metric.ball (0 : Point)
        (uniformMetricRadius (buildUniformNativeTenSystem R M hR hM).radius
          (buildUniformNativeTenSystem R M hR hM).K)) :
    let S := buildUniformNativeTenSystem R M hR hM
    ‖1 - jointSliceTheta S q‖ < (1 / 2 : ℝ) ∧
    ‖jointSliceTheta S q‖ ≤ 2 ∧
    ‖jointSliceInverse S q‖ ≤ 2 ∧
    jointMetric S q * jointInverse S q = 1 ∧
    jointInverse S q * jointMetric S q = 1 ∧
    jointInverse S q = (jointMetric S q)⁻¹ ∧
    (jointMetric S q).det ≠ 0 ∧
    (∀ a b, jointMetric S q a b = jointMetric S q b a) ∧
    ∀ a b, ‖jointMetric S q a b‖ ≤ entryBound ∧ ‖jointInverse S q a b‖ ≤ entryBound := by
  dsimp only
  have h96 := buildUniformNativeTenSystem_jointSliceTheta_lt R M hR hM X₀ hX₀ q hq
  have hs : ‖1 - jointSliceTheta (buildUniformNativeTenSystem R M hR hM) q‖ < (1 / 2 : ℝ) :=
    h96.trans (by norm_num)
  exact ⟨hs,
    AnalyticMarkedOperatorInverse.norm_le_two _ hs,
    AnalyticMarkedOperatorInverse.norm_inverse_le_two _ hs,
    metricOfCoframe_mul_inverse _ hs,
    inverse_mul_metricOfCoframe _ hs,
    inverseOfCoframe_eq_ordinary _ hs,
    metricOfCoframe_det_ne_zero _ hs,
    metricOfCoframe_symmetric _,
    fun a b => ⟨norm_metricOfCoframe_entry_le _ h96 a b,
      norm_inverseOfCoframe_entry_le _ h96 a b⟩⟩

theorem buildUniformNativeTenSystem_joint_analytic_sliceInverse
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    let S := buildUniformNativeTenSystem R M hR hM
    AnalyticOnNhd ℂ (jointSliceInverse S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) (uniformMetricRadius S.radius S.K)) := by
  dsimp only
  let S := buildUniformNativeTenSystem R M hR hM
  intro q hq
  have hθ := joint_analytic_sliceTheta S X₀ hX₀ q
    ⟨hq.1, Metric.ball_subset_ball (uniformMetricRadius_le_left S.radius S.K) hq.2⟩
  have hs : ‖1 - jointSliceTheta S q‖ < (1 / 2 : ℝ) :=
    (buildUniformNativeTenSystem_jointSliceTheta_lt R M hR hM X₀ hX₀ q hq).trans (by norm_num)
  exact AnalyticMarkedOperatorInverse.analyticAt_inverse hθ hs

theorem buildUniformNativeTenSystem_joint_analytic_inverseValues
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    let S := buildUniformNativeTenSystem R M hR hM
    AnalyticOnNhd ℂ (jointInverseValues S)
      (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) (uniformMetricRadius S.radius S.K)) := by
  dsimp only
  let S := buildUniformNativeTenSystem R M hR hM
  intro q hq
  have hθ := joint_analytic_sliceTheta S X₀ hX₀ q
    ⟨hq.1, Metric.ball_subset_ball (uniformMetricRadius_le_left S.radius S.K) hq.2⟩
  have hs : ‖1 - jointSliceTheta S q‖ < (1 / 2 : ℝ) :=
    (buildUniformNativeTenSystem_jointSliceTheta_lt R M hR hM X₀ hX₀ q hq).trans (by norm_num)
  exact analyticAt_jointInverseValues S q hθ hs

/-! ### Complete uniform horizontal metric system and bounded-family composition -/

/-- Uniform horizontal four-metric, inverse, Levi-Civita connection, FULL
curvature, Einstein equation with the original cosmological constant, ALL
ordered Riemann jets, ENTIRE free record recovery, joint `Record R × Point`
holomorphy, and bounded holomorphic family composition on one common positive
four-coordinate ball preceding every bounded `X : Record R`. -/
structure UniformOriginalMetricSystem (R M : ℝ) where
  R_pos : 0 < R
  M_nonneg : 0 ≤ M
  tenSystem : UniformNativeTenSystem R M
  rho : ℝ
  rho_pos : 0 < rho
  rho_le_invRadius : rho ≤ tenSystem.invRadius
  rho_le_radius : rho ≤ tenSystem.radius
  rho_eq : rho = uniformMetricRadius tenSystem.radius tenSystem.K
  metricDomain : ∀ (X : Record R) (hX : ‖X‖ ≤ M), MetricDomain (tenSystem.chart X hX) rho
  leviCivita : ∀ (X : Record R) (hX : ‖X‖ ≤ M), HasLeviCivita (tenSystem.chart X hX) rho
  curvature : ∀ (X : Record R) (hX : ‖X‖ ≤ M), HasOriginalCurvature (tenSystem.chart X hX) rho
  einstein : ∀ (X : Record R) (hX : ‖X‖ ≤ M), HasEinstein (tenSystem.chart X hX) rho
  riemannJet_eq : ∀ (X : Record R) (hX : ‖X‖ ≤ M) (r : ℕ),
    ∀ x ∈ Metric.ball (0 : Point) rho,
      riemannJet (actualMetric (tenSystem.chart X hX)) r x =
        transportedTensor (tenSystem.chart X hX) r x
  mark_metric : ∀ (X : Record R) (hX : ‖X‖ ≤ M),
    actualMetric (tenSystem.chart X hX) 0 = FixedTangent.metric
  mark_inverse : ∀ (X : Record R) (hX : ‖X‖ ≤ M),
    actualInverse (tenSystem.chart X hX) 0 = FixedTangent.metricInverse
  mark_riemannJet : ∀ (X : Record R) (hX : ‖X‖ ≤ M) (r : ℕ) (v : Slots r → Index),
    riemannJet (actualMetric (tenSystem.chart X hX)) r 0 v = evaluation R X (polynomialTensor r v)
  actualLambda_eq : ∀ (X : Record R) (hX : ‖X‖ ≤ M),
    actualLambda (tenSystem.chart X hX) = evaluation R X cosmologicalVariable
  sourceProjection_eq : ∀ (X : Record R) (hX : ‖X‖ ≤ M) (r : ℕ),
    sourceProjection r (actualLambda (tenSystem.chart X hX)) (actualRaw (tenSystem.chart X hX)) =
      freeFields (toFamily R X) r
  recoveredFamily_eq : ∀ (X : Record R) (hX : ‖X‖ ≤ M),
    recoveredFamily (tenSystem.chart X hX) = toFamily R X
  joint_analytic_record : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointSliceRecord tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) tenSystem.radius)
  joint_analytic_sliceTheta : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointSliceTheta tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) tenSystem.radius)
  joint_analytic_sliceOmega : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointSliceOmega tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) tenSystem.radius)
  joint_analytic_metricValues : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointMetricValues tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) tenSystem.radius)
  joint_sliceTheta_bounds : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    ∀ q ∈ Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) rho,
      ‖1 - jointSliceTheta tenSystem q‖ < (1 / 2 : ℝ) ∧
      ‖jointSliceTheta tenSystem q‖ ≤ 2 ∧
      ‖jointSliceInverse tenSystem q‖ ≤ 2 ∧
      jointMetric tenSystem q * jointInverse tenSystem q = 1 ∧
      jointInverse tenSystem q * jointMetric tenSystem q = 1 ∧
      jointInverse tenSystem q = (jointMetric tenSystem q)⁻¹ ∧
      (jointMetric tenSystem q).det ≠ 0 ∧
      (∀ a b, jointMetric tenSystem q a b = jointMetric tenSystem q b a) ∧
      ∀ a b, ‖jointMetric tenSystem q a b‖ ≤ entryBound ∧
        ‖jointInverse tenSystem q a b‖ ≤ entryBound
  joint_analytic_sliceInverse : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointSliceInverse tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) rho)
  joint_analytic_inverseValues : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointInverseValues tenSystem)
      (Metric.ball X₀ tenSystem.radius ×ˢ Metric.ball (0 : Point) rho)

def buildUniformOriginalMetricSystem (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    UniformOriginalMetricSystem R M :=
  let S := buildUniformNativeTenSystem R M hR hM
  let ρ := uniformMetricRadius S.radius S.K
  have hρ : 0 < ρ := uniformMetricRadius_pos S.radius_pos S.K S.K_nonneg
  have hρ_inv : ρ ≤ S.invRadius := by
    rw [S.invRadius_eq]
    exact uniformMetricRadius_le_invRadius S.radius S.K
  have hρ_rad : ρ ≤ S.radius := hρ_inv.trans S.invRadius_le_radius
  have hρC (X : Record R) (hX : ‖X‖ ≤ M) : ρ ≤ (S.chart X hX).radius := by
    rw [S.chart_radius X hX]
    exact hρ_rad
  have hD_all (X : Record R) (hX : ‖X‖ ≤ M) : MetricDomain (S.chart X hX) ρ := by
    let C := S.chart X hX
    have hclose (x : Point) (hx : x ∈ Metric.ball (0 : Point) ρ) :
        ‖1 - sliceTheta C x‖ < (1 / 96 : ℝ) :=
      norm_one_sub_sliceTheta_lt_of_stepTransportChain C S.radius S.K S.K_nonneg
        (S.transportChain X hX) x hx
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact analyticAt_metricValues C x (Metric.ball_subset_ball (hρC X hX) hx)
    · intro x hx
      exact analyticAt_inverseValues C x (Metric.ball_subset_ball (hρC X hX) hx)
        ((hclose x hx).trans (by norm_num))
    · intro x hx
      have h96 := hclose x hx
      have hs : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ) := h96.trans (by norm_num)
      refine ⟨hs, AnalyticMarkedOperatorInverse.norm_le_two _ hs,
        AnalyticMarkedOperatorInverse.norm_inverse_le_two _ hs,
        actualMetric_mul_inverse C x hs, actualInverse_mul_metric C x hs,
        actualInverse_eq_ordinary C x hs, actualMetric_det_ne_zero C x hs,
        actualMetric_symmetric C x, ?_⟩
      intro a b
      exact ⟨norm_metricOfCoframe_entry_le (sliceTheta C x) h96 a b,
        norm_inverseOfCoframe_entry_le (sliceTheta C x) h96 a b⟩
  { R_pos := hR
    M_nonneg := hM
    tenSystem := S
    rho := ρ
    rho_pos := hρ
    rho_le_invRadius := hρ_inv
    rho_le_radius := hρ_rad
    rho_eq := rfl
    metricDomain := hD_all
    leviCivita := fun X hX x hx a b m =>
      coordinateConnection_actual (S.chart X hX) (S.chart_hasCoframe X hX) x
        (Metric.ball_subset_ball (hρC X hX) hx) ((hD_all X hX).2.2 x hx).1 a b m
    curvature := fun X hX x hx a b c d =>
      actual_curvature_all_slots (S.chart X hX) (S.chart_hasCoframe X hX) ρ (hρC X hX)
        (hD_all X hX) x hx a b c d
    einstein := fun X hX x hx b c =>
      actual_Ricci_Einstein (S.chart X hX) (S.chart_hasCoframe X hX) ρ (hρC X hX)
        (hD_all X hX) x hx b c
    riemannJet_eq := fun X hX =>
      riemannJet_eq_transported (S.chart X hX) (S.chart_hasCoframe X hX) ρ (hρC X hX)
        (hD_all X hX)
    mark_metric := fun X hX => actualMetric_mark (S.chart X hX)
    mark_inverse := fun X hX => actualInverse_mark (S.chart X hX)
    mark_riemannJet := fun X hX =>
      riemannJet_mark (S.chart X hX) (S.chart_hasCoframe X hX) ρ hρ (hρC X hX) (hD_all X hX)
    actualLambda_eq := fun X hX =>
      actualLambda_eq_original (S.chart X hX) (S.chart_hasCoframe X hX) ρ hρ (hρC X hX)
        (hD_all X hX)
    sourceProjection_eq := fun X hX =>
      actual_sourceProjection (S.chart X hX) (S.chart_hasCoframe X hX) ρ hρ (hρC X hX)
        (hD_all X hX)
    recoveredFamily_eq := fun X hX =>
      recoveredFamily_eq_original (S.chart X hX) (S.chart_hasCoframe X hX) ρ hρ (hρC X hX)
        (hD_all X hX)
    joint_analytic_record := fun X₀ hX₀ => joint_analytic_record S X₀ hX₀
    joint_analytic_sliceTheta := fun X₀ hX₀ => joint_analytic_sliceTheta S X₀ hX₀
    joint_analytic_sliceOmega := fun X₀ hX₀ => joint_analytic_sliceOmega S X₀ hX₀
    joint_analytic_metricValues := fun X₀ hX₀ => joint_analytic_metricValues S X₀ hX₀
    joint_sliceTheta_bounds := fun X₀ hX₀ q hq =>
      buildUniformNativeTenSystem_joint_bounds R M hR hM X₀ hX₀ q hq
    joint_analytic_sliceInverse := fun X₀ hX₀ =>
      buildUniformNativeTenSystem_joint_analytic_sliceInverse R M hR hM X₀ hX₀
    joint_analytic_inverseValues := fun X₀ hX₀ =>
      buildUniformNativeTenSystem_joint_analytic_inverseValues R M hR hM X₀ hX₀ }

theorem buildUniformOriginalMetricSystem_tenSystem (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    (buildUniformOriginalMetricSystem R M hR hM).tenSystem =
      buildUniformNativeTenSystem R M hR hM := rfl

theorem UniformOriginalMetricSystem.joint_analytic_metric_entry
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M)
    (a b : Index) :
    AnalyticOnNhd ℂ (fun q => jointMetric G.tenSystem q a b)
      (Metric.ball X₀ G.tenSystem.radius ×ˢ Metric.ball (0 : Point) G.tenSystem.radius) := by
  intro q hq
  exact (analyticAt_pi_iff.mp
    ((analyticAt_pi_iff.mp (G.joint_analytic_metricValues X₀ hX₀ q hq)) a)) b

theorem UniformOriginalMetricSystem.joint_analytic_inverse_entry
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M)
    (a b : Index) :
    AnalyticOnNhd ℂ (fun q => jointInverse G.tenSystem q a b)
      (Metric.ball X₀ G.tenSystem.radius ×ˢ Metric.ball (0 : Point) G.rho) := by
  intro q hq
  exact (analyticAt_pi_iff.mp
    ((analyticAt_pi_iff.mp (G.joint_analytic_inverseValues X₀ hX₀ q hq)) a)) b

theorem UniformOriginalMetricSystem.joint_analytic_record_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceRecord G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_record X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1,
      Metric.ball_subset_ball G.rho_le_radius hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_sliceTheta_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceTheta G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_sliceTheta X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1,
      Metric.ball_subset_ball G.rho_le_radius hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_sliceOmega_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceOmega G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_sliceOmega X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1,
      Metric.ball_subset_ball G.rho_le_radius hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_metricValues_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointMetricValues G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_metricValues X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1,
      Metric.ball_subset_ball G.rho_le_radius hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_sliceInverse_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointSliceInverse G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_sliceInverse X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1, hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_inverseValues_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointInverseValues G.tenSystem) (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Point) G.rho q).mp hq
  exact G.joint_analytic_inverseValues X₀ hX₀ q
    ⟨Metric.ball_subset_ball G.rho_le_radius hprod.1, hprod.2⟩

theorem UniformOriginalMetricSystem.joint_analytic_metric_entry_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M)
    (a b : Index) :
    AnalyticOnNhd ℂ (fun q => jointMetric G.tenSystem q a b)
      (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  exact (analyticAt_pi_iff.mp
    ((analyticAt_pi_iff.mp (G.joint_analytic_metricValues_ball X₀ hX₀ q hq)) a)) b

theorem UniformOriginalMetricSystem.joint_analytic_inverse_entry_ball
    {R M : ℝ} (G : UniformOriginalMetricSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M)
    (a b : Index) :
    AnalyticOnNhd ℂ (fun q => jointInverse G.tenSystem q a b)
      (Metric.ball (X₀, (0 : Point)) G.rho) := by
  intro q hq
  exact (analyticAt_pi_iff.mp
    ((analyticAt_pi_iff.mp (G.joint_analytic_inverseValues_ball X₀ hX₀ q hq)) a)) b

universe u

/-- Composition with an arbitrary bounded holomorphic initial-input family
`X : E → Record R` (`‖X y‖ ≤ M` for `y ∈ Ω`) on the common four-coordinate
ball `Metric.ball (0 : Point) G.rho`. -/
theorem UniformOriginalMetricSystem.family_composition
    {R M : ℝ} (G : UniformOriginalMetricSystem R M)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (X : E → Record R)
    (hX : AnalyticOnNhd ℂ X Ω) (hXM : ∀ y ∈ Ω, ‖X y‖ ≤ M) :
    AnalyticOnNhd ℂ (fun p : E × Point => jointSliceRecord G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    AnalyticOnNhd ℂ (fun p : E × Point => jointSliceTheta G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    AnalyticOnNhd ℂ (fun p : E × Point => jointSliceOmega G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    AnalyticOnNhd ℂ (fun p : E × Point => jointSliceInverse G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    AnalyticOnNhd ℂ (fun p : E × Point => jointMetricValues G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    AnalyticOnNhd ℂ (fun p : E × Point => jointInverseValues G.tenSystem (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Point) G.rho) ∧
    (∀ a b : Index,
      AnalyticOnNhd ℂ (fun p : E × Point => jointMetric G.tenSystem (X p.1, p.2) a b)
        (Ω ×ˢ Metric.ball (0 : Point) G.rho)) ∧
    (∀ a b : Index,
      AnalyticOnNhd ℂ (fun p : E × Point => jointInverse G.tenSystem (X p.1, p.2) a b)
        (Ω ×ˢ Metric.ball (0 : Point) G.rho)) ∧
    (∀ (y : E) (hy : y ∈ Ω),
      let C := G.tenSystem.chart (X y) (hXM y hy)
      MetricDomain C G.rho ∧ HasLeviCivita C G.rho ∧ HasOriginalCurvature C G.rho ∧
      HasEinstein C G.rho ∧
      (∀ (r : ℕ), ∀ x ∈ Metric.ball (0 : Point) G.rho,
        riemannJet (actualMetric C) r x = transportedTensor C r x) ∧
      recoveredFamily C = toFamily R (X y) ∧
      ∀ (x : Point), x ∈ Metric.ball (0 : Point) G.rho →
        jointSliceRecord G.tenSystem (X y, x) = sliceRecord C x ∧
        jointSliceTheta G.tenSystem (X y, x) = sliceTheta C x ∧
        jointSliceOmega G.tenSystem (X y, x) = sliceOmega C x ∧
        jointSliceInverse G.tenSystem (X y, x) = sliceInverse C x ∧
        jointMetric G.tenSystem (X y, x) = actualMetric C x ∧
        jointInverse G.tenSystem (X y, x) = actualInverse C x ∧
        jointMetricValues G.tenSystem (X y, x) = metricValues C x ∧
        jointInverseValues G.tenSystem (X y, x) = inverseValues C x) := by
  let S := G.tenSystem
  have hMap : ∀ (p : E × Point), p.1 ∈ Ω →
      AnalyticAt ℂ (fun q : E × Point => (X q.1, q.2)) p := fun p hp =>
    ((hX p.1 hp).comp analyticAt_fst).prod analyticAt_snd
  have hBallRad : ∀ (y : E) (_hy : y ∈ Ω) (x : Point), x ∈ Metric.ball (0 : Point) G.rho →
      (X y, x) ∈ Metric.ball (X y) S.radius ×ˢ Metric.ball (0 : Point) S.radius := fun y _ x hx =>
    ⟨Metric.mem_ball_self S.radius_pos, Metric.ball_subset_ball G.rho_le_radius hx⟩
  have hBallRho : ∀ (y : E) (_hy : y ∈ Ω) (x : Point), x ∈ Metric.ball (0 : Point) G.rho →
      (X y, x) ∈ Metric.ball (X y) S.radius ×ˢ Metric.ball (0 : Point) G.rho := fun y _ x hx =>
    ⟨Metric.mem_ball_self S.radius_pos, hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointSliceRecord S)
      (G.joint_analytic_record (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRad p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointSliceTheta S)
      (G.joint_analytic_sliceTheta (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRad p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointSliceOmega S)
      (G.joint_analytic_sliceOmega (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRad p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointSliceInverse S)
      (G.joint_analytic_sliceInverse (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRho p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointMetricValues S)
      (G.joint_analytic_metricValues (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRad p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2)) (g := jointInverseValues S)
      (G.joint_analytic_inverseValues (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBallRho p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro a b p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2))
      (g := fun u : Record R × Point => jointMetric S u a b)
      (G.joint_analytic_metric_entry (X p.1) (hXM p.1 hp.1) a b (X p.1, p.2)
        (hBallRad p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro a b p hp
    exact AnalyticAt.comp (f := fun q : E × Point => (X q.1, q.2))
      (g := fun u : Record R × Point => jointInverse S u a b)
      (G.joint_analytic_inverse_entry (X p.1) (hXM p.1 hp.1) a b (X p.1, p.2)
        (hBallRho p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro y hy
    refine ⟨G.metricDomain (X y) (hXM y hy), G.leviCivita (X y) (hXM y hy),
      G.curvature (X y) (hXM y hy), G.einstein (X y) (hXM y hy),
      G.riemannJet_eq (X y) (hXM y hy), G.recoveredFamily_eq (X y) (hXM y hy),
      fun x _hx => ⟨jointSliceRecord_eq S (X y) (hXM y hy) x,
        jointSliceTheta_eq S (X y) (hXM y hy) x,
        jointSliceOmega_eq S (X y) (hXM y hy) x,
        jointSliceInverse_eq S (X y) (hXM y hy) x,
        jointMetric_eq S (X y) (hXM y hy) x,
        jointInverse_eq S (X y) (hXM y hy) x,
        jointMetricValues_eq S (X y) (hXM y hy) x,
        jointInverseValues_eq S (X y) (hXM y hy) x⟩⟩

theorem UniformOriginalMetricSystem.section_composition
    {R M : ℝ} (G : UniformOriginalMetricSystem R M)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (X : E → Record R) (x : E → Point)
    (hX : AnalyticOnNhd ℂ X Ω) (hx : AnalyticOnNhd ℂ x Ω)
    (hXM : ∀ y ∈ Ω, ‖X y‖ ≤ M) :
    ((∀ y ∈ Ω, x y ∈ Metric.ball (0 : Point) G.tenSystem.radius) →
      AnalyticOnNhd ℂ (fun y => jointSliceRecord G.tenSystem (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => jointSliceTheta G.tenSystem (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => jointSliceOmega G.tenSystem (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => jointMetricValues G.tenSystem (X y, x y)) Ω ∧
      (∀ a b : Index, AnalyticOnNhd ℂ (fun y => jointMetric G.tenSystem (X y, x y) a b) Ω)) ∧
    ((∀ y ∈ Ω, x y ∈ Metric.ball (0 : Point) G.rho) →
      AnalyticOnNhd ℂ (fun y => jointSliceInverse G.tenSystem (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => jointInverseValues G.tenSystem (X y, x y)) Ω ∧
      (∀ a b : Index, AnalyticOnNhd ℂ (fun y => jointInverse G.tenSystem (X y, x y) a b) Ω)) := by
  let S := G.tenSystem
  have hPair : ∀ y ∈ Ω, AnalyticAt ℂ (fun w => (X w, x w)) y := fun y hy =>
    (hX y hy).prod (hx y hy)
  refine ⟨fun hxr => ⟨?_, ?_, ?_, ?_, ?_⟩, fun hxi => ⟨?_, ?_, ?_⟩⟩
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointSliceRecord S)
      (G.joint_analytic_record (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩)
      (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointSliceTheta S)
      (G.joint_analytic_sliceTheta (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩)
      (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointSliceOmega S)
      (G.joint_analytic_sliceOmega (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩)
      (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointMetricValues S)
      (G.joint_analytic_metricValues (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩)
      (hPair y hy)
  · intro a b y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w))
      (g := fun u : Record R × Point => jointMetric S u a b)
      (G.joint_analytic_metric_entry (X y) (hXM y hy) a b (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩)
      (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointSliceInverse S)
      (G.joint_analytic_sliceInverse (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxi y hy⟩)
      (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointInverseValues S)
      (G.joint_analytic_inverseValues (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxi y hy⟩)
      (hPair y hy)
  · intro a b y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w))
      (g := fun u : Record R × Point => jointInverse S u a b)
      (G.joint_analytic_inverse_entry (X y) (hXM y hy) a b (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxi y hy⟩)
      (hPair y hy)

/-- Source-only endpoint for Proposition 4.1 horizontal four-metric geometry on
the SAME accepted uniform native ten-family `S = buildUniformNativeTenSystem R M`:
chooses ONE positive four-coordinate radius `ρ` before every `X : Record R` with
`‖X‖ ≤ M`, establishes `MetricDomain`, `HasLeviCivita`, `HasOriginalCurvature`,
`HasEinstein`, ALL ordered `riemannJet = transportedTensor`, and
`recoveredFamily = toFamily R X` on `Metric.ball (0 : Point) ρ`, supplies joint
analytic functions on common neighborhoods of every closed bounded center, and
proves composition with bounded holomorphic input families on `Ω ×ˢ Metric.ball 0 ρ`. -/
theorem uniform_original_einstein_metric (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    let S := buildUniformNativeTenSystem R M hR hM
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ S.invRadius ∧ ρ ≤ S.radius ∧
      (∀ (X : Record R) (hX : ‖X‖ ≤ M),
        let C := S.chart X hX
        Constructed C ∧ HasCoframe C ∧ ρ ≤ C.radius ∧
        actualMetric C 0 = FixedTangent.metric ∧
        actualInverse C 0 = FixedTangent.metricInverse ∧
        MetricDomain C ρ ∧
        HasLeviCivita C ρ ∧
        HasOriginalCurvature C ρ ∧
        HasEinstein C ρ ∧
        (∀ (r : ℕ), ∀ x ∈ Metric.ball (0 : Point) ρ,
          riemannJet (actualMetric C) r x = transportedTensor C r x) ∧
        (∀ (r : ℕ) (v : Slots r → Index),
          riemannJet (actualMetric C) r 0 v = evaluation R X (polynomialTensor r v)) ∧
        actualLambda C = evaluation R X cosmologicalVariable ∧
        (∀ r : ℕ, sourceProjection r (actualLambda C) (actualRaw C) =
          freeFields (toFamily R X) r) ∧
        recoveredFamily C = toFamily R X ∧
        (∀ x ∈ Metric.ball (0 : Point) ρ,
          jointSliceRecord S (X, x) = sliceRecord C x ∧
          jointSliceTheta S (X, x) = sliceTheta C x ∧
          jointSliceOmega S (X, x) = sliceOmega C x ∧
          jointSliceInverse S (X, x) = sliceInverse C x ∧
          jointMetric S (X, x) = actualMetric C x ∧
          jointInverse S (X, x) = actualInverse C x ∧
          jointMetricValues S (X, x) = metricValues C x ∧
          jointInverseValues S (X, x) = inverseValues C x)) ∧
      (∀ (X₀ : Record R), ‖X₀‖ ≤ M →
        AnalyticOnNhd ℂ (jointSliceRecord S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) ∧
        AnalyticOnNhd ℂ (jointSliceTheta S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) ∧
        AnalyticOnNhd ℂ (jointSliceOmega S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) ∧
        AnalyticOnNhd ℂ (jointMetricValues S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius) ∧
        AnalyticOnNhd ℂ (jointSliceInverse S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (jointInverseValues S)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (jointSliceRecord S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        AnalyticOnNhd ℂ (jointSliceTheta S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        AnalyticOnNhd ℂ (jointSliceOmega S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        AnalyticOnNhd ℂ (jointSliceInverse S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        AnalyticOnNhd ℂ (jointMetricValues S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        AnalyticOnNhd ℂ (jointInverseValues S) (Metric.ball (X₀, (0 : Point)) ρ) ∧
        (∀ a b : Index, AnalyticOnNhd ℂ (fun q => jointMetric S q a b)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) S.radius)) ∧
        (∀ a b : Index, AnalyticOnNhd ℂ (fun q => jointInverse S q a b)
          (Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) ρ)) ∧
        ∀ q ∈ Metric.ball X₀ S.radius ×ˢ Metric.ball (0 : Point) ρ,
          ‖1 - jointSliceTheta S q‖ < (1 / 2 : ℝ) ∧
          ‖jointSliceTheta S q‖ ≤ 2 ∧
          ‖jointSliceInverse S q‖ ≤ 2 ∧
          jointMetric S q * jointInverse S q = 1 ∧
          jointInverse S q * jointMetric S q = 1 ∧
          jointInverse S q = (jointMetric S q)⁻¹ ∧
          (jointMetric S q).det ≠ 0 ∧
          (∀ a b, jointMetric S q a b = jointMetric S q b a) ∧
          ∀ a b, ‖jointMetric S q a b‖ ≤ entryBound ∧
            ‖jointInverse S q a b‖ ≤ entryBound) ∧
      (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
        (Ω : Set E) (X : E → Record R),
        AnalyticOnNhd ℂ X Ω → (∀ y ∈ Ω, ‖X y‖ ≤ M) →
        AnalyticOnNhd ℂ (fun p : E × Point => jointSliceRecord S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (fun p : E × Point => jointSliceTheta S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (fun p : E × Point => jointSliceOmega S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (fun p : E × Point => jointSliceInverse S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (fun p : E × Point => jointMetricValues S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        AnalyticOnNhd ℂ (fun p : E × Point => jointInverseValues S (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Point) ρ) ∧
        (∀ a b : Index, AnalyticOnNhd ℂ (fun p : E × Point => jointMetric S (X p.1, p.2) a b)
          (Ω ×ˢ Metric.ball (0 : Point) ρ)) ∧
        (∀ a b : Index, AnalyticOnNhd ℂ (fun p : E × Point => jointInverse S (X p.1, p.2) a b)
          (Ω ×ˢ Metric.ball (0 : Point) ρ))) := by
  let G := buildUniformOriginalMetricSystem R M hR hM
  refine ⟨G.rho, G.rho_pos, G.rho_le_invRadius, G.rho_le_radius, ?_, ?_, ?_⟩
  · intro X hX
    have hρC : G.rho ≤ (G.tenSystem.chart X hX).radius := by
      rw [G.tenSystem.chart_radius X hX]
      exact G.rho_le_radius
    refine ⟨G.tenSystem.chart_constructed X hX, G.tenSystem.chart_hasCoframe X hX, hρC,
      G.mark_metric X hX, G.mark_inverse X hX, G.metricDomain X hX,
      G.leviCivita X hX, G.curvature X hX, G.einstein X hX, G.riemannJet_eq X hX,
      G.mark_riemannJet X hX, G.actualLambda_eq X hX, G.sourceProjection_eq X hX,
      G.recoveredFamily_eq X hX, fun x _hx => ⟨jointSliceRecord_eq G.tenSystem X hX x,
        jointSliceTheta_eq G.tenSystem X hX x,
        jointSliceOmega_eq G.tenSystem X hX x,
        jointSliceInverse_eq G.tenSystem X hX x,
        jointMetric_eq G.tenSystem X hX x,
        jointInverse_eq G.tenSystem X hX x,
        jointMetricValues_eq G.tenSystem X hX x,
        jointInverseValues_eq G.tenSystem X hX x⟩⟩
  · intro X₀ hX₀
    exact ⟨G.joint_analytic_record X₀ hX₀, G.joint_analytic_sliceTheta X₀ hX₀,
      G.joint_analytic_sliceOmega X₀ hX₀, G.joint_analytic_metricValues X₀ hX₀,
      G.joint_analytic_sliceInverse X₀ hX₀, G.joint_analytic_inverseValues X₀ hX₀,
      G.joint_analytic_record_ball X₀ hX₀, G.joint_analytic_sliceTheta_ball X₀ hX₀,
      G.joint_analytic_sliceOmega_ball X₀ hX₀, G.joint_analytic_sliceInverse_ball X₀ hX₀,
      G.joint_analytic_metricValues_ball X₀ hX₀, G.joint_analytic_inverseValues_ball X₀ hX₀,
      G.joint_analytic_metric_entry X₀ hX₀, G.joint_analytic_inverse_entry X₀ hX₀,
      G.joint_sliceTheta_bounds X₀ hX₀⟩
  · intro E _ _ Ω X hX hXM
    have hcomp := G.family_composition Ω X hX hXM
    exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
      hcomp.2.2.2.2.2.1, hcomp.2.2.2.2.2.2.1, hcomp.2.2.2.2.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.UniformOriginalEinsteinMetric
