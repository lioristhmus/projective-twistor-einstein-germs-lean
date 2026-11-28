module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualVolterraUniformBounds
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanNativePrimitives
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathDerivative

/-!
Original-record UNIFORM bounds for the actual ten-dimensional Cartan column
operator. Finite polynomial induction uses the genuine continuous variable
observations; no compactness of the infinite-dimensional Record ball is used.
The existing native horizontalStep inherits the bound before ALL initial X.
Actual Volterra coefficient paths and their inverse-defined solutions inherit
one common time. Joint analytic Cartan/coframe domains remain a further gate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanUniformCoefficientBounds

open FixedTangent PlaneWaves FiniteCurvature OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation
open OriginalFiniteStepDomains OriginalCartanNativePrimitives
open AnalyticRadialLift AnalyticVolterraPath ActualVolterraUniformBounds
open scoped BigOperators

/-- Each fixed original cylinder polynomial is bounded on the ORIGINAL ball. -/
theorem polynomial_uniform_bound (R M : ℝ) (hM : 0 ≤ M) (p : RecordPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Record R, ‖X‖ ≤ M → ‖evaluation R X p‖ ≤ K := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial =>
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Record R, ‖X‖ ≤ M → ‖evaluation R X p‖ ≤ K) p ?_ ?_ ?_
  · intro c
    refine ⟨‖c‖, norm_nonneg c, ?_⟩
    intro X _
    have he : evaluation R X (MvPolynomial.C c) = c := (evaluation R X).commutes c
    rw [he]
  · intro p q hp hq
    obtain ⟨K, hK, hp⟩ := hp
    obtain ⟨L, hL, hq⟩ := hq
    refine ⟨K + L, add_nonneg hK hL, ?_⟩
    intro X hX
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hp X hX) (hq X hX))
  · intro p x hp
    obtain ⟨K, hK, hp⟩ := hp
    let L : ℝ := ‖variableObservation R x‖ * M
    have hL : 0 ≤ L := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM
    refine ⟨K * L, mul_nonneg hK hL, ?_⟩
    intro X hX
    have hx : ‖variableObservation R x X‖ ≤ L :=
      ((variableObservation R x).le_opNorm X).trans
        (mul_le_mul_of_nonneg_left hX (ContinuousLinearMap.opNorm_nonneg _))
    rw [map_mul, evaluation_X, norm_mul]
    exact mul_le_mul (hp X hX) hx (norm_nonneg _) hK

/-- One finite coefficient/operator budget is chosen BEFORE every bounded X. -/
theorem coefficientOperator_uniform_bound (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Fin 10) (X : Record R), ‖X‖ ≤ M →
      ‖coefficientOperator n (evaluation R X)‖ ≤ K := by
  choose c hc hb using (fun i : Fin 10 × Fin 10 × Fin 10 =>
    polynomial_uniform_bound R M hM (actualCoefficient i.1 i.2.1 i.2.2))
  let B : ℝ := ∑ i : Fin 10 × Fin 10 × Fin 10, c i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hc i)
  have he (n l k : Fin 10) (X : Record R) (hX : ‖X‖ ≤ M) :
      ‖evaluation R X (actualCoefficient n l k)‖ ≤ B :=
    (hb (n, l, k) X hX).trans (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ _))
  have hK : 0 ≤ (10 : ℝ) * B := mul_nonneg (by norm_num) hB
  refine ⟨10 * B, hK, ?_⟩
  intro n X hX
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg v))).mpr
  intro k
  rw [coefficientOperator_apply]
  calc
    _ ≤ ∑ l : Fin 10, ‖evaluation R X (actualCoefficient n l k) * v l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin 10, B * ‖v‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul (he n l k X hX) (norm_le_pi_norm v l) (norm_nonneg _) hB
    _ = (10 * B) * ‖v‖ := by simp; ring

theorem coefficientOperator_analyticAt (R : ℝ) (n : Fin 10) (X : Record R) :
    AnalyticAt ℂ (fun Y : Record R => coefficientOperator n (evaluation R Y)) X := by
  have he (k l : Fin 10) := evaluation_analyticAt R (fun Y : Record R => Y) X
    analyticAt_id (actualCoefficient n l k)
  simpa only [coefficientOperator] using! Finset.analyticAt_fun_sum Finset.univ
    (fun k _ => Finset.analyticAt_fun_sum Finset.univ
      (fun l _ => (he k l).smul analyticAt_const))

def coefficientPath (R : ℝ) (n : Fin 10) (Y : C(Segment, Record R)) :
    C(Segment, Column →L[ℂ] Column) := by
  have hc : Continuous (fun X : Record R => coefficientOperator n (evaluation R X)) :=
    continuous_iff_continuousAt.mpr (fun X => (coefficientOperator_analyticAt R n X).continuousAt)
  exact ⟨fun s => coefficientOperator n (evaluation R (Y s)), hc.comp Y.continuous⟩

theorem coefficientPath_apply (R : ℝ) (n : Fin 10) (Y : C(Segment, Record R)) (s : Segment) :
    coefficientPath R n Y s = coefficientOperator n (evaluation R (Y s)) := rfl

/-- A common true inverse/solution bound for every bounded original record path. -/
theorem uniform_original_column_path_bounds (R M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ 0 < commonTime K ∧
      ∀ (n : Fin 10) (Y : C(Segment, Record R)), (∀ s, ‖Y s‖ ≤ M) →
      ∀ (z : ℂ), ‖z‖ ≤ commonTime K → ∀ v : Column,
        ‖operator (coefficientPath R n Y) z‖ ≤ (1 / 2 : ℝ) ∧
        ‖Ring.inverse (1 + operator (coefficientPath R n Y) z)‖ ≤ 2 ∧
        ‖solution (coefficientPath R n Y) z v‖ ≤ 2 * ‖v‖ ∧
        ‖solution (coefficientPath R n Y) z v - ContinuousMap.const Segment v‖ ≤
          2 * ‖z‖ * K * ‖v‖ := by
  obtain ⟨K, hK, hbound⟩ := coefficientOperator_uniform_bound R M hM
  refine ⟨K, hK, commonTime_pos K hK, ?_⟩
  intro n Y hY z hz v
  have hA : ‖coefficientPath R n Y‖ ≤ K :=
    (ContinuousMap.norm_le _ hK).mpr (fun s => hbound n (Y s) (hY s))
  exact uniform_path_bounds K hK (coefficientPath R n Y) hA z hz v

/-- Attachment to the SAME native horizontal flow: K precedes every initial X,
direction, time and column generator. The actual record norm bound is proved. -/
theorem uniform_native_horizontal_coefficients {B A M R : ℝ} (d : StepDomain B A M R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Index), ‖basisDirection a‖ ≤ A →
      ∀ X : Record R, ‖X‖ ≤ M → ∀ z : ℂ, ‖z‖ < d.time → ∀ n : Fin 10,
        ‖coefficientOperator n (evaluation d.radius (horizontalStep d a X z))‖ ≤ K := by
  obtain ⟨K, hK, hbound⟩ := coefficientOperator_uniform_bound d.radius d.bound d.bound_nonneg
  refine ⟨K, hK, ?_⟩
  intro a ha X hX z hz n
  apply hbound n (horizontalStep d a X z)
  exact d.flow_bound X (basisDirection a) hX ha z hz.le

theorem segment_time_norm_le (s : Segment) (z : ℂ) : ‖((s : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (norm_nonneg z) s.property.2

/-- The continuous path is literally the EXISTING initialized native flow. -/
def nativeRecordPath {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : Record R) (z : ℂ) (hX : ‖X‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A)
    (hz : ‖z‖ < d.time) : C(Segment, Record d.radius) := by
  have hf (w : ℂ) (hw : ‖w‖ < d.time) :
      AnalyticAt ℂ (fun t : ℂ => horizontalStep d a X t) w := by
    have hj := horizontalStep_joint_analyticAt d a (fun _ : ℂ => X)
      ((0 : ℂ), w) analyticAt_const hX ha hw
    simpa only [Function.comp_apply] using! hj.comp
      (f := fun t : ℂ => ((0 : ℂ), t)) (analyticAt_const.prod analyticAt_id)
  have ht : Continuous (fun s : Segment => ((s : ℝ) : ℂ) * z) :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  refine ⟨fun s => horizontalStep d a X (((s : ℝ) : ℂ) * z),
    continuous_iff_continuousAt.mpr ?_⟩
  intro s
  simpa only [Function.comp_def] using!
    (hf _ ((segment_time_norm_le s z).trans_lt hz)).continuousAt.comp
      (f := fun u : Segment => ((u : ℝ) : ℂ) * z) (ht.continuousAt (x := s))

theorem nativeRecordPath_apply {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : Record R) (z : ℂ) (hX : ‖X‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A)
    (hz : ‖z‖ < d.time) (s : Segment) :
    nativeRecordPath d a X z hX ha hz s = horizontalStep d a X (((s : ℝ) : ℂ) * z) := rfl

theorem nativeRecordPath_norm_le {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : Record R) (z : ℂ) (hX : ‖X‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A)
    (hz : ‖z‖ < d.time) (s : Segment) :
    ‖nativeRecordPath d a X z hX ha hz s‖ ≤ d.bound :=
  d.flow_bound X (basisDirection a) hX ha _ ((segment_time_norm_le s z).trans hz.le)

/-- A positive time and coefficient budget precede ALL original X/a/n/v.
The inverse-defined column has the true initialized negative Cartan ODE on
the original segment. This does not assert a common joint holomorphic domain. -/
def NativeColumnBounds {B A M R : ℝ} (d : StepDomain B A M R) : Prop :=
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ d.time ∧
      ∀ (a : Index) (ha : ‖basisDirection a‖ ≤ A) (X : Record R) (hX : ‖X‖ ≤ M)
        (z : ℂ) (_hz : ‖z‖ < δ),
      ∃ ht : ‖z‖ < d.time,
      let Y := nativeRecordPath d a X z hX ha ht
      ∀ (n : Fin 10) (v : Column),
        ‖Ring.inverse (1 + operator (coefficientPath d.radius n Y) z)‖ ≤ 2 ∧
        ‖solution (coefficientPath d.radius n Y) z v‖ ≤ 2 * ‖v‖ ∧
        (∀ s : Segment, ‖solution (coefficientPath d.radius n Y) z v s - v‖ ≤
          2 * ‖z‖ * K * ‖v‖) ∧
        solution (coefficientPath d.radius n Y) z v ⟨0, le_rfl, zero_le_one⟩ = v ∧
        ∀ s : Segment, HasDerivWithinAt
          (fun u : ℝ => solution (coefficientPath d.radius n Y) z v
            (Set.projIcc (0 : ℝ) 1 zero_le_one u))
          ((-z) • (coefficientOperator n
            (evaluation d.radius (horizontalStep d a X (((s : ℝ) : ℂ) * z)))
            (solution (coefficientPath d.radius n Y) z v s)))
          (Set.Icc (0 : ℝ) 1) (s : ℝ)

theorem uniform_native_column_paths {B A M R : ℝ} (d : StepDomain B A M R) :
    NativeColumnBounds d := by
  unfold NativeColumnBounds
  obtain ⟨K, hK, hbound⟩ := coefficientOperator_uniform_bound d.radius d.bound d.bound_nonneg
  let δ : ℝ := min (d.time / 2) (commonTime K)
  have hδ : 0 < δ := lt_min (half_pos d.time_pos) (commonTime_pos K hK)
  have hδt : δ ≤ d.time := (min_le_left _ _).trans (by linarith [d.time_pos])
  have hδK : δ ≤ commonTime K := min_le_right _ _
  refine ⟨K, δ, hK, hδ, hδt, ?_⟩
  intro a ha X hX z hz
  have ht : ‖z‖ < d.time := hz.trans_le hδt
  refine ⟨ht, ?_⟩
  let Y := nativeRecordPath d a X z hX ha ht
  dsimp only
  intro n v
  have hA : ‖coefficientPath d.radius n Y‖ ≤ K :=
    (ContinuousMap.norm_le _ hK).mpr (fun s =>
      hbound n (Y s) (nativeRecordPath_norm_le d a X z hX ha ht s))
  obtain ⟨hhalf, hinverse, hsolution, hsub⟩ :=
    uniform_path_bounds K hK (coefficientPath d.radius n Y) hA z (hz.le.trans hδK) v
  have hsmall : ‖operator (coefficientPath d.radius n Y) z‖ < 1 := by linarith
  refine ⟨hinverse, hsolution, ?_, solution_initial _ z v hsmall, ?_⟩
  · intro s
    exact ((solution (coefficientPath d.radius n Y) z v -
      ContinuousMap.const Segment v).norm_coe_le_norm s).trans hsub
  · intro s
    exact VolterraPathDerivative.solution_hasDerivWithinAt
      (coefficientPath d.radius n Y) z v hsmall s

/-- From only original positive R and finite direction/record budgets, select
the actual numerical native domain and all column bounds before ALL X/a/n/v. -/
theorem exists_original_uniform_native_column_paths (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ d : StepDomain 2 A M R, NativeColumnBounds d := by
  obtain ⟨d⟩ := nonempty_stepDomain 2 A M R (by norm_num) hA hM hR
  exact ⟨d, uniform_native_column_paths d⟩

end ProjectiveTwistorEinsteinGerms.OriginalCartanUniformCoefficientBounds
