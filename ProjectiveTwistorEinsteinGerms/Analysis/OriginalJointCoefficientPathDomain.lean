module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformRadialPathDomain
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanUniformCoefficientBounds

/-!
The actual Cartan polynomial coefficient path is jointly holomorphic on a
specified common ORIGINAL parameter neighborhood. The original uniform
jointSum series is lifted on its whole unit ball; continuous observations and
finite polynomial operations are genuine maps of the same path spaces.
No compactness of Record balls or extra analytic-lift witness is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJointCoefficientPathDomain

open FixedTangent PlaneWaves FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalActualCoefficientJacobiR1 OriginalCartanUniformCoefficientBounds
open AnalyticRadialLift UniformRadialPathDomain OriginalJointInputAnalytic
open OriginalJointRecordSeries OriginalScaledJointAnalytic NormalFamilyPowerSeriesSum OriginalFiniteSeriesInputs
open OriginalTensorNormalMajorants
open scoped BigOperators Topology NNReal ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def postcomposeLinear (T : E →L[ℂ] F) : C(Segment, E) →ₗ[ℂ] C(Segment, F) where
  toFun Y := ⟨fun s => T (Y s), T.continuous.comp Y.continuous⟩
  map_add' Y Z := by ext s; exact T.map_add (Y s) (Z s)
  map_smul' c Y := by ext s; exact T.map_smul c (Y s)

def postcomposePath (T : E →L[ℂ] F) : C(Segment, E) →L[ℂ] C(Segment, F) :=
  (postcomposeLinear T).mkContinuous ‖T‖ (by
    intro Y
    apply (ContinuousMap.norm_le _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg T)
      (norm_nonneg Y))).mpr
    intro s
    exact (T.le_opNorm (Y s)).trans (mul_le_mul_of_nonneg_left
      (Y.norm_coe_le_norm s) (ContinuousLinearMap.opNorm_nonneg T)))

theorem postcomposePath_apply (T : E →L[ℂ] F) (Y : C(Segment, E)) (s : Segment) :
    postcomposePath T Y s = T (Y s) := rfl

def polynomialPath (R : ℝ) (p : RecordPolynomial) (Y : C(Segment, Record R)) : C(Segment, ℂ) := by
  have hc : Continuous (fun X : Record R => evaluation R X p) :=
    continuous_iff_continuousAt.mpr (fun X =>
      (evaluation_analyticAt R (fun Z : Record R => Z) X analyticAt_id p).continuousAt)
  exact ⟨fun s => evaluation R (Y s) p, hc.comp Y.continuous⟩

theorem polynomialPath_apply (R : ℝ) (p : RecordPolynomial)
    (Y : C(Segment, Record R)) (s : Segment) : polynomialPath R p Y s = evaluation R (Y s) p := rfl

theorem polynomialPath_analyticAt (R : ℝ) (p : RecordPolynomial) (Y : C(Segment, Record R)) :
    AnalyticAt ℂ (polynomialPath R p) Y := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => AnalyticAt ℂ (polynomialPath R p) Y) p ?_ ?_ ?_
  · intro c
    have he : polynomialPath R (MvPolynomial.C c) =
        (fun _ : C(Segment, Record R) => ContinuousMap.const Segment c) := by
      funext Z
      ext s
      exact (evaluation R (Z s)).commutes c
    rw [he]
    exact analyticAt_const
  · intro p q hp hq
    have he : polynomialPath R (p + q) = (fun Z => polynomialPath R p Z + polynomialPath R q Z) := by
      funext Z
      ext s
      exact map_add (evaluation R (Z s)) p q
    rw [he]
    exact hp.fun_add hq
  · intro p x hp
    have he : polynomialPath R (p * MvPolynomial.X x) =
        (fun Z => polynomialPath R p Z * postcomposePath (variableObservation R x) Z) := by
      funext Z
      ext s
      change evaluation R (Z s) (p * MvPolynomial.X x) =
        evaluation R (Z s) p * variableObservation R x (Z s)
      rw [map_mul, evaluation_X]
    rw [he]
    exact hp.fun_mul ((postcomposePath (variableObservation R x)).analyticAt Y)

/-- The SAME actual finite Cartan operator, as a holomorphic map of record paths. -/
theorem coefficientPath_analyticAt (R : ℝ) (n : Fin 10) (Y : C(Segment, Record R)) :
    AnalyticAt ℂ (fun Z => coefficientPath R n Z) Y := by
  let T (k l : Fin 10) : OriginalCoefficientOperatorNorms.NormedOperator Column Column :=
    (ContinuousLinearMap.proj l : Column →L[ℂ] ℂ).smulRight (Pi.single k 1)
  let P (k l : Fin 10) : OriginalCoefficientOperatorNorms.NormedOperator
      C(Segment, ℂ) C(Segment, OriginalCoefficientOperatorNorms.NormedOperator Column Column) :=
    postcomposePath ((ContinuousLinearMap.id ℂ ℂ).smulRight (T k l))
  have ha (k l : Fin 10) : AnalyticAt ℂ
      (fun Z => P k l (polynomialPath R (actualCoefficient n l k) Z)) Y := by
    simpa only [Function.comp_def] using!
      ((P k l).analyticAt (polynomialPath R (actualCoefficient n l k) Y)).comp
        (f := polynomialPath R (actualCoefficient n l k))
        (polynomialPath_analyticAt R (actualCoefficient n l k) Y)
  have hs := Finset.analyticAt_fun_sum Finset.univ
    (fun k _ => Finset.analyticAt_fun_sum Finset.univ (fun l _ => ha k l))
  have he : (fun Z => coefficientPath R n Z) =
      (fun Z => ∑ k : Fin 10, ∑ l : Fin 10, P k l (polynomialPath R (actualCoefficient n l k) Z)) := by
    funext Z
    apply ContinuousMap.ext
    intro s
    change coefficientOperator n (evaluation R (Z s)) =
      (ContinuousMap.evalCLM ℂ s)
        (∑ k : Fin 10, ∑ l : Fin 10, P k l (polynomialPath R (actualCoefficient n l k) Z))
    simp_rw [map_sum]
    rfl
  rw [he]
  exact hs

theorem scaling_segment_commute (R A M S : ℝ) (y : Parameter R) (s : Segment) :
    parameterScaling R A M S (y.1, ((s : ℝ) : ℂ) * y.2) =
      ((parameterScaling R A M S y).1, ((s : ℝ) : ℂ) * (parameterScaling R A M S y).2) := by
  apply Prod.ext
  · rfl
  · change (S : ℂ) * (((s : ℝ) : ℂ) * y.2) = ((s : ℝ) : ℂ) * ((S : ℂ) * y.2)
    ring

/-- Actual record/coefficient paths on ONE ORIGINAL parameter radius preceding
ALL norm-bounded X/a and the closed smaller time disk. The native map is the
same jointSum with source R; the smaller output record radius is retained. -/
theorem exists_original_common_coefficient_path_domain (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ S t ε : ℝ, 0 < S ∧ 0 < t ∧ t < R ∧ 0 < ε ∧
      ∃ L : Parameter R → C(Segment, Record t),
      ∀ p : Parameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ ≤ S / 2 →
      ∀ q ∈ Metric.ball p ε,
        AnalyticAt ℂ L q ∧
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
    have h := (div_lt_self hr (by norm_num : (1 : ℝ≥0) < 4)).trans_le (min_le_right ρ (⟨R, hR.le⟩ : ℝ≥0))
    exact_mod_cast h
  have hσreal : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let : CompleteSpace (Record (σ : ℝ)) := record_complete σ
  obtain ⟨J, _hJ, hseries⟩ := scaled_jointSum_hasFPowerSeries R (A+1) (M+1) σ σ hR
    (by linarith) (by linarith) σ.coe_nonneg σ.coe_nonneg (hsum σ σ hcap)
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
  refine ⟨σ, σ, originalRadius R A M σ, hσreal, hσreal, hσR,
    originalRadius_pos R A M σ hA hM, L, ?_⟩
  intro p hX ha hz q hq
  have hn : ‖T q‖ < 1 := original_ball_inside R A M σ hA hM hσreal p hX ha hz q hq
  have hunit : T q ∈ Metric.eball (0 : Parameter R) 1 := by
    change T q ∈ Metric.eball (0 : Parameter R) ((1 : ℝ≥0) : ℝ≥0∞)
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right, NNReal.coe_one] using! hn
  have hL : AnalyticAt ℂ L q := (hL₀ (T q) hunit).comp (f := T) (T.analyticAt q)
  refine ⟨hL, ?_, ?_⟩
  · intro n
    exact (coefficientPath_analyticAt σ n (L q)).comp (f := L) hL
  · intro s
    have hinv : parameterScaling R (A+1) (M+1) σ (T q) = q :=
      parameterScaling_inverse_apply R (A+1) (M+1) σ
        (by linarith) (by linarith) (ne_of_gt hσreal) q
    change L₀ (T q) s = _
    rw [hvalues (T q) hunit s, scaling_segment_commute]
    simp only [hinv]

end ProjectiveTwistorEinsteinGerms.OriginalJointCoefficientPathDomain
