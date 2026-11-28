module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointAnalyticFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPolynomialCurveGenerator

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedSpencerLinear
open OriginalRecordPointHorizontal NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalLeadingFamily
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalRecordPolynomialSums OriginalRadiusLossBanachFlow
open scoped Topology

theorem observation_restriction (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t)
    (x : RecordVariable) :
    (variableObservation u x).comp (restriction u t hu ht hut) = variableObservation t x := by
  apply ContinuousLinearMap.ext
  intro X
  rw [ContinuousLinearMap.comp_apply,variableObservation_toFamily,restriction_toFamily,
    variableObservation_toFamily]

/-- ALL native observations of the original field,including the cosmological scalar. -/
theorem original_field_observation (t : ℝ) (X : Record t) (a : EuclideanSpace ℂ Index)
    (x : RecordVariable) :
    recordAssignment (freeFields (originalFullField t X a)) (scalarField (originalFullField t X a)) x =
      recordEvaluation (freeFields (toFamily t X)) (scalarField (toFamily t X))
        (HPoint (tangentPoint a) (MvPolynomial.X x)) := by
  rcases x with v | ⟨r,c,q⟩
  · cases v
    change scalarField (originalFullField t X a) =
      recordEvaluation (freeFields (toFamily t X)) (scalarField (toFamily t X))
        (HPoint (tangentPoint a) cosmologicalVariable)
    rw [HPoint_cosmological_zero,map_zero]
    change (originalFullField t X a 0).2 scalarZero = 0
    rw [originalFullField_scalar_zero]
    rfl
  · fin_cases c
    · exact originalFullField_positive_generator t X a r q
    · exact originalFullField_negative_generator t X a r (q.2,q.1)

theorem horizontal_observation (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u < t)
    (X : Record t) (a : EuclideanSpace ℂ Index) (hTheta : theta groupedB u ‖X‖ < 1)
    (x : RecordVariable) :
    variableObservation u x (horizontalRecord u t hu ht hut X a) =
      recordEvaluation (freeFields (toFamily t X)) (scalarField (toFamily t X))
        (HPoint (tangentPoint a) (MvPolynomial.X x)) := by
  rw [variableObservation_toFamily,horizontalRecord_toFamily u t hu ht hut X a hTheta]
  exact original_field_observation t X a x

def curveEvaluation (t : ℝ) (Y : ℂ → Record t) (P : RecordPolynomial) (z : ℂ) : ℂ :=
  recordEvaluation (freeFields (toFamily t (Y z))) (scalarField (toFamily t (Y z))) P

theorem curveEvaluation_C (t : ℝ) (Y : ℂ → Record t) (c : ℂ) :
    curveEvaluation t Y (MvPolynomial.C c) = fun _ => c := by
  funext z
  simp [curveEvaluation,recordEvaluation]

theorem curveEvaluation_add (t : ℝ) (Y : ℂ → Record t) (P Q : RecordPolynomial) :
    curveEvaluation t Y (P+Q) = curveEvaluation t Y P + curveEvaluation t Y Q := by
  funext z
  simp only [curveEvaluation,map_add,Pi.add_apply]

theorem curveEvaluation_mul (t : ℝ) (Y : ℂ → Record t) (P Q : RecordPolynomial) :
    curveEvaluation t Y (P*Q) = curveEvaluation t Y P * curveEvaluation t Y Q := by
  funext z
  simp only [curveEvaluation,map_mul,Pi.mul_apply]

theorem curveEvaluation_X (t : ℝ) (Y : ℂ → Record t) (x : RecordVariable) :
    curveEvaluation t Y (MvPolynomial.X x) = fun z => variableObservation t x (Y z) := by
  funext z
  simp only [curveEvaluation,variableObservation_toFamily,recordEvaluation,MvPolynomial.aeval_X]

theorem curveEvaluation_analyticAt (t : ℝ) (Y : ℂ → Record t) (z : ℂ)
    (hY : AnalyticAt ℂ Y z) (P : RecordPolynomial) : AnalyticAt ℂ (curveEvaluation t Y P) z := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => AnalyticAt ℂ (curveEvaluation t Y p) z) P ?_ ?_ ?_
  · intro c
    rw [curveEvaluation_C]
    exact analyticAt_const
  · intro p q hp hq
    rw [curveEvaluation_add]
    exact hp.add hq
  · intro p x hp
    have hx : AnalyticAt ℂ (curveEvaluation t Y (MvPolynomial.X x)) z := by
      rw [curveEvaluation_X]
      exact ((variableObservation t x).analyticAt (Y z)).comp hY
    rw [curveEvaluation_mul]
    exact hp.mul hx

/-- The candidate curve only needs the ORIGINAL radius-loss equation,not a fixed-radius ODE. -/
theorem curve_variable_hasDerivAt (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u < t)
    (Y : ℂ → Record t) (a : EuclideanSpace ℂ Index) (z : ℂ)
    (hTheta : theta groupedB u ‖Y z‖ < 1)
    (hY : HasDerivAt (fun w => restriction u t hu ht hut.le (Y w))
      (horizontalRecord u t hu ht hut (Y z) a) z) (x : RecordVariable) :
    HasDerivAt (curveEvaluation t Y (MvPolynomial.X x))
      (curveEvaluation t Y (HPoint (tangentPoint a) (MvPolynomial.X x)) z) z := by
  have h := (variableObservation u x).hasFDerivAt.comp_hasDerivAt z hY
  have he : (fun w => variableObservation t x (Y w)) =ᶠ[𝓝 z]
      (fun w => variableObservation u x (restriction u t hu ht hut.le (Y w))) := by
    apply Filter.Eventually.of_forall
    intro w
    exact (congrArg (fun L => L (Y w)) (observation_restriction u t hu ht hut.le x)).symm
  rw [curveEvaluation_X]
  exact (h.congr_of_eventuallyEq he).congr_deriv (horizontal_observation u t hu ht hut (Y z) a hTheta x)

theorem curve_polynomial_hasDerivAt (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u < t)
    (Y : ℂ → Record t) (a : EuclideanSpace ℂ Index) (z : ℂ)
    (hTheta : theta groupedB u ‖Y z‖ < 1)
    (hY : HasDerivAt (fun w => restriction u t hu ht hut.le (Y w))
      (horizontalRecord u t hu ht hut (Y z) a) z) (P : RecordPolynomial) :
    HasDerivAt (curveEvaluation t Y P) (curveEvaluation t Y (HPoint (tangentPoint a) P) z) z := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => HasDerivAt (curveEvaluation t Y p)
      (curveEvaluation t Y (HPoint (tangentPoint a) p) z) z) P ?_ ?_ ?_
  · intro c
    have hc : HPoint (tangentPoint a) (MvPolynomial.C c) = 0 := (HPoint (tangentPoint a)).map_algebraMap c
    rw [hc,curveEvaluation_C]
    simpa [curveEvaluation,recordEvaluation] using! (hasDerivAt_const z c)
  · intro p q hp hq
    rw [curveEvaluation_add]
    simpa only [curveEvaluation,map_add] using! hp.add hq
  · intro p x hp
    have hx := curve_variable_hasDerivAt u t hu ht hut Y a z hTheta hY x
    have he : curveEvaluation t Y (HPoint (tangentPoint a) p) z*curveEvaluation t Y (MvPolynomial.X x) z+
        curveEvaluation t Y p z*curveEvaluation t Y (HPoint (tangentPoint a) (MvPolynomial.X x)) z =
        curveEvaluation t Y (HPoint (tangentPoint a) (p*MvPolynomial.X x)) z := by
      simp only [curveEvaluation,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
      ring
    rw [curveEvaluation_mul]
    exact (hp.mul hx).congr_deriv he

/-- ALL native observations separate the actual weighted Record,both spins and Lambda. -/
theorem record_eq_of_observations (t : ℝ) (ht : 0 < t) (X Y : Record t)
    (h : ∀ x, variableObservation t x X = variableObservation t x Y) : X = Y := by
  apply toFamily_injective t ht
  funext r
  apply Prod.ext
  · apply Prod.ext
    · apply mixedComponent_ext
      intro i j
      have hh := h (.inr ⟨r,0,(i,j)⟩)
      rw [variableObservation_toFamily,variableObservation_toFamily] at hh
      exact hh
    · apply mixedComponent_ext
      intro i j
      have hh := h (.inr ⟨r,1,(j,i)⟩)
      rw [variableObservation_toFamily,variableObservation_toFamily] at hh
      exact hh
  · cases r with
    | zero =>
      funext i
      have hi : i = scalarZero := by
        exact @Subsingleton.elim (Fin 1) (inferInstance : Subsingleton (Fin 1)) i scalarZero
      subst i
      have hh := h (.inl ())
      rw [variableObservation_toFamily,variableObservation_toFamily] at hh
      exact hh
    | succ r =>
      funext i
      exact Fin.elim0 (show Fin 0 from i)

end ProjectiveTwistorEinsteinGerms.OriginalPolynomialCurveGenerator
