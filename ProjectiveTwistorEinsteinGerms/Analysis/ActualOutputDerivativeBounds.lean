module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualQSeriesLipschitz
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFiniteFieldAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOutputDerivativeBounds

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualAnalyticQSeries ActualRecordNonlinearMajorantSum
open ActualRecordDerivativeMajorantSum ActualCoefficientDifferenceSums ActualQSeriesLipschitz
open ActualOriginalFieldUniformTail ActualOriginalFieldLocalNormal ActualOriginalFiniteFieldAnalytic
open scoped BigOperators ENNReal Topology

theorem restrict_sub (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (X Y : Record t) :
    restrict s t hs ht hst (X-Y) = restrict s t hs ht hst X-restrict s t hs ht hst Y := by
  apply toFamily_injective s hs
  funext r
  rw [restrict_toFamily,toFamily_sub_apply,toFamily_sub_apply,restrict_toFamily,restrict_toFamily]

theorem QOutputPiece_difference_norm (s R : ℝ) (X Y : Record R)
    (a b : EuclideanSpace ℂ Index) (r : ℕ) :
    ‖QOutputPiece s R X a r-QOutputPiece s R Y b r‖ =
      ‖encoded s (QSeries s R X a-QSeries s R Y b) r‖ := by
  unfold QOutputPiece
  rw [← lp.single_sub,lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞))]
  rfl

/-- Exact gain for the SAME original output coordinate,not a new field. -/
theorem QOutputPiece_difference_radius_norm (s t R : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hst : s < t) (htR : t < R) (X Y : Record R)
    (a b : EuclideanSpace ℂ Index)
    (htX : theta groupedB t ‖X‖ < 1) (htY : theta groupedB t ‖Y‖ < 1) (r : ℕ) :
    ‖QOutputPiece s R X a r-QOutputPiece s R Y b r‖ =
      (s/t)^r * ‖encoded t (QSeries t R X a-QSeries t R Y b) r‖ := by
  have hdiff : QSeries s R X a-QSeries s R Y b =
      restrict s t hs ht hst.le (QSeries t R X a-QSeries t R Y b) := by
    rw [restrict_sub,QSeries_radius_restrict s t R hs ht hR hst htR X a htX,
      QSeries_radius_restrict s t R hs ht hR hst htR Y b htY]
  rw [QOutputPiece_difference_norm,hdiff,restrict_coordinate_norm]

theorem QOutputPiece_joint_radius_Lipschitz (s t R : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hst : s < t) (htR : t < R) (X Y : Record R) (M A : ℝ)
    (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (a b : EuclideanSpace ℂ Index)
    (ha : ‖a‖ ≤ A) (htM : theta groupedB t M < 1) (r : ℕ) :
    ‖QOutputPiece s R X a r-QOutputPiece s R Y b r‖ ≤
      (s/t)^r * (derivativeBudget groupedA groupedB t R M*A*‖X-Y‖+
        nonlinearBudget groupedA groupedB t R M*‖a-b‖) := by
  rw [QOutputPiece_difference_radius_norm s t R hs ht hR hst htR X Y a b
    ((theta_mono_mass t ‖X‖ M hX).trans_lt htM)
    ((theta_mono_mass t ‖Y‖ M hY).trans_lt htM)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hs.le ht.le) r)
  exact (lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) _ r).trans
    (QSeries_joint_Lipschitz t R ht.le hR htR X Y M A hX hY a b ha htM)

/-- Joint parameter norms use the standard MAX product norm;the physical
record and tangent norms in each component remain unchanged. -/
def jointLipschitzCost (t R M A : ℝ) : ℝ :=
  derivativeBudget groupedA groupedB t R M*A+nonlinearBudget groupedA groupedB t R M

theorem jointLipschitzCost_nonneg (t R M A : ℝ) (ht : 0 ≤ t) (htR : t < R)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (htM : theta groupedB t M < 1) :
    0 ≤ jointLipschitzCost t R M A :=
  add_nonneg (mul_nonneg (original_derivativeBudget_nonneg t R M ht htR hM htM) hA)
    (nonlinearBudget_nonneg t R M ht htR hM htM)

def outputDerivativeCost (s t R M A : ℝ) (r : ℕ) : ℝ := (s/t)^r*jointLipschitzCost t R M A

theorem outputDerivativeCost_nonneg (s t R M A : ℝ) (hs : 0 ≤ s) (ht : 0 < t)
    (htR : t < R) (hM : 0 ≤ M) (hA : 0 ≤ A) (htM : theta groupedB t M < 1) (r : ℕ) :
    0 ≤ outputDerivativeCost s t R M A r :=
  mul_nonneg (pow_nonneg (div_nonneg hs ht.le) r)
    (jointLipschitzCost_nonneg t R M A ht.le htR hM hA htM)

theorem outputDerivativeCost_summable (s t R M A : ℝ) (hs : 0 ≤ s) (ht : 0 < t)
    (hst : s < t) : Summable (outputDerivativeCost s t R M A) :=
  (hasSum_geometric_of_lt_one (div_nonneg hs ht.le) ((div_lt_one ht).mpr hst)).summable.mul_right _

theorem QOutputPiece_joint_parameter_bound (s t R : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hst : s < t) (htR : t < R) (M A : ℝ)
    (htM : theta groupedB t M < 1) (p q : Record R × EuclideanSpace ℂ Index)
    (hp : p ∈ parameterBall R M A) (hq : q ∈ parameterBall R M A) (r : ℕ) :
    ‖QOutputPiece s R p.1 p.2 r-QOutputPiece s R q.1 q.2 r‖ ≤
      outputDerivativeCost s t R M A r*‖p-q‖ := by
  have hM : 0 ≤ M := (norm_nonneg p.1).trans hp.1
  have hA : 0 ≤ A := (norm_nonneg p.2).trans hp.2
  have hD := original_derivativeBudget_nonneg t R M ht.le htR hM htM
  have hN := nonlinearBudget_nonneg t R M ht.le htR hM htM
  have hx : ‖p.1-q.1‖ ≤ ‖p-q‖ := norm_fst_le (p-q)
  have ha : ‖p.2-q.2‖ ≤ ‖p-q‖ := norm_snd_le (p-q)
  calc
    _ ≤ (s/t)^r*(derivativeBudget groupedA groupedB t R M*A*‖p.1-q.1‖+
        nonlinearBudget groupedA groupedB t R M*‖p.2-q.2‖) :=
      QOutputPiece_joint_radius_Lipschitz s t R hs ht hR hst htR p.1 q.1 M A hp.1 hq.1 p.2 q.2 hp.2 htM r
    _ ≤ (s/t)^r*(derivativeBudget groupedA groupedB t R M*A*‖p-q‖+
        nonlinearBudget groupedA groupedB t R M*‖p-q‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hx (mul_nonneg hD hA))
          (mul_le_mul_of_nonneg_left ha hN)) (pow_nonneg (div_nonneg hs.le ht.le) r)
    _ = _ := by unfold outputDerivativeCost jointLipschitzCost; ring

theorem QOutputPiece_hasFDerivAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) (r : ℕ) :
    HasFDerivAt (fun q : Record R × EuclideanSpace ℂ Index => QOutputPiece s R q.1 q.2 r)
      (fderiv ℂ (fun q : Record R × EuclideanSpace ℂ Index => QOutputPiece s R q.1 q.2 r) p) p :=
  (QOutputPiece_analyticAt s R hs hR hsR p hp r).differentiableAt.hasFDerivAt

/-- An ACTUAL Frechet derivative bound,obtained from the actual finite
analytic piece and its local Lipschitz estimate. -/
theorem QOutputPiece_fderiv_bound (s t R : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hst : s < t) (htR : t < R) (M A : ℝ)
    (htM : theta groupedB t M < 1) (p : Record R × EuclideanSpace ℂ Index)
    (hX : ‖p.1‖ < M) (ha : ‖p.2‖ < A) (r : ℕ) :
    ‖fderiv ℂ (fun q : Record R × EuclideanSpace ℂ Index => QOutputPiece s R q.1 q.2 r) p‖ ≤
      outputDerivativeCost s t R M A r := by
  have hp : p ∈ parameterBall R M A := ⟨hX.le,ha.le⟩
  have hd := parameterBall_subset_domain s t R M A hs.le hst.le htM hp
  apply (QOutputPiece_hasFDerivAt s R hs hR (hst.trans htR) p hd r).le_of_lip'
    (outputDerivativeCost_nonneg s t R M A hs.le ht htR
      ((norm_nonneg p.1).trans hX.le) ((norm_nonneg p.2).trans ha.le) htM r)
  filter_upwards [parameterBall_mem_nhds R M A p hX ha] with q hq
  exact QOutputPiece_joint_parameter_bound s t R hs ht hR hst htR M A htM q p hq hp r

/-- Every point of the FULL original strict theta domain has a genuine
joint ball and a common summable bound on actual output derivatives. -/
theorem local_output_derivative_majorant (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    ∃ ε > 0, ∃ g : ℕ → ℝ, Summable g ∧ (∀ r, 0 ≤ g r) ∧
      ∀ q ∈ Metric.ball p ε, q ∈ strictDomain s R ∧ ∀ r,
        HasFDerivAt (fun z : Record R × EuclideanSpace ℂ Index => QOutputPiece s R z.1 z.2 r)
          (fderiv ℂ (fun z : Record R × EuclideanSpace ℂ Index => QOutputPiece s R z.1 z.2 r) q) q ∧
        ‖fderiv ℂ (fun z : Record R × EuclideanSpace ℂ Index => QOutputPiece s R z.1 z.2 r) q‖ ≤ g r := by
  obtain ⟨t,M,hst,htR,hXM,htM⟩ := interior_parameters s R hsR p.1 hp
  let A := ‖p.2‖+1
  let S : Set (Record R × EuclideanSpace ℂ Index) := {q | ‖q.1‖ < M ∧ ‖q.2‖ < A}
  have hS : IsOpen S := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hpS : p ∈ S := ⟨hXM,by dsimp [A]; linarith⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hS p hpS
  have ht : 0 < t := hs.trans hst
  refine ⟨ε,hε,outputDerivativeCost s t R M A,outputDerivativeCost_summable s t R M A hs.le ht hst,
    outputDerivativeCost_nonneg s t R M A hs.le ht htR ((norm_nonneg p.1).trans hXM.le)
      (by dsimp [A]; positivity) htM,?_⟩
  intro q hq
  have hqS := hball hq
  have hqd := parameterBall_subset_domain s t R M A hs.le hst.le htM ⟨hqS.1.le,hqS.2.le⟩
  refine ⟨hqd,fun r => ⟨QOutputPiece_hasFDerivAt s R hs hR hsR q hqd r,?_⟩⟩
  exact QOutputPiece_fderiv_bound s t R hs ht hR hst htR M A htM q hqS.1 hqS.2 r

end ProjectiveTwistorEinsteinGerms.ActualOutputDerivativeBounds
end
