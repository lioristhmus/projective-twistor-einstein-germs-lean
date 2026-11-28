module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalPolynomialCurveGenerator
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinExponentialFlowLaws

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFlowPolynomialEvaluation

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalRecordPolynomialSums OriginalPolynomialCurveGenerator
open OriginalRecordVertical SpinConnectionAlgebra FullSpinGroup FullSpinBoundedParameters
open FiniteSpinRecordAction FullSpinRecordCompatibility SpinRankTransportIdentification
open OriginalSpinInfinitesimalTangentAction OriginalSpinGeneratorHilbert
open OriginalSpinGeneratorReadout OriginalSpinExponential OriginalSpinExponentialBound
open OriginalSpinRecordDerivative OriginalSpinExponentialFlow
open Filter
open scoped Topology BigOperators

/-- The original polynomial evaluation on an actual weighted Record. -/
def evaluation (t : ℝ) (X : Record t) : RecordPolynomial →ₐ[ℂ] ℂ :=
  recordEvaluation (freeFields (toFamily t X)) (scalarField (toFamily t X))

theorem evaluation_X (t : ℝ) (X : Record t) (x : RecordVariable) :
    evaluation t X (MvPolynomial.X x) = variableObservation t x X := by
  simp only [evaluation, recordEvaluation, MvPolynomial.aeval_X,
    variableObservation_toFamily]

/-- Joint polynomial evaluation is analytic for ANY complex normed parameter
space. Each polynomial uses finitely many genuine continuous observations. -/
theorem evaluation_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) (Y : E → Record t) (y : E) (hY : AnalyticAt ℂ Y y)
    (p : RecordPolynomial) : AnalyticAt ℂ (fun w => evaluation t (Y w) p) y := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => AnalyticAt ℂ (fun w => evaluation t (Y w) p) y)
    p ?_ ?_ ?_
  · intro c
    simpa [evaluation, recordEvaluation] using!
      (analyticAt_const : AnalyticAt ℂ (fun _ : E => c) y)
  · intro p q hp hq
    simpa only [map_add, Pi.add_apply] using! hp.add hq
  · intro p x hp
    have hx : AnalyticAt ℂ (fun w => evaluation t (Y w) (MvPolynomial.X x)) y := by
      simpa only [evaluation_X, Function.comp_def] using!
        ((variableObservation t x).analyticAt (Y y)).comp hY
    simpa only [map_mul, Pi.mul_apply] using! hp.mul hx

/-- Radius restriction preserves the SAME original polynomial evaluation. -/
theorem evaluation_restrict (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t)
    (X : Record t) (p : RecordPolynomial) :
    evaluation u (restrict u t hu ht hut X) p = evaluation t X p := by
  simp only [evaluation, restrict_toFamily]

/-- Leibniz induction extends actual variable derivatives to ALL original
cylinder polynomials, without a finite invariant polynomial-space assumption. -/
theorem polynomial_hasDerivAt_of_variables (e : ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (z : ℂ)
    (hX : ∀ x : RecordVariable, HasDerivAt (fun w => e w (MvPolynomial.X x))
      (e z (D (MvPolynomial.X x))) z) (p : RecordPolynomial) :
    HasDerivAt (fun w => e w p) (e z (D p)) z := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => HasDerivAt (fun w => e w p) (e z (D p)) z)
    p ?_ ?_ ?_
  · intro c
    have hc : D (MvPolynomial.C c) = 0 := D.map_algebraMap c
    rw [hc, map_zero]
    have he (w : ℂ) : e w (MvPolynomial.C c) = c := (e w).commutes c
    simpa only [he] using! (hasDerivAt_const z c)
  · intro p q hp hq
    simpa only [map_add, Pi.add_apply] using! hp.add hq
  · intro p x hp
    have hv : e z (D p) * e z (MvPolynomial.X x) +
        e z p * e z (D (MvPolynomial.X x)) = e z (D (p * MvPolynomial.X x)) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring
    simpa only [map_mul, Pi.mul_apply] using! (hp.mul (hX x)).congr_deriv hv

/-- The velocity readout includes the cosmological scalar: its zero derivative
is taken from the SAME actual ODE, not inferred from the spin-only readout. -/
theorem spin_flow_variable_hasDerivAt (R : ℝ) (P : Domains R)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) (hode : ODE R P D E hD hE X z) (x : RecordVariable) :
    HasDerivAt (fun w => evaluation P.radius (flow R P D E hD hE X w) (MvPolynomial.X x))
      (evaluation P.radius (flow R P D E hD hE X z)
        (VRecord (tangentAction D E) (MvPolynomial.X x))) z := by
  have hd := (variableObservation P.lower x).hasFDerivAt.comp_hasDerivAt z hode.1
  have heq : (fun w => evaluation P.radius (flow R P D E hD hE X w) (MvPolynomial.X x))
      =ᶠ[𝓝 z] (fun w => variableObservation P.lower x (lowerFlow R P D E hD hE X w)) := by
    apply Filter.Eventually.of_forall
    intro w
    simp only [evaluation_X, lowerFlow, variableObservation_toFamily, restrict_toFamily]
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  have hread := hode.2.2.2.2
  rcases x with u | ⟨r, c, q⟩
  · cases u
    rw [variableObservation_toFamily]
    change scalarField (toFamily P.lower (velocity R P D E hD hE X z)) =
      evaluation P.radius (flow R P D E hD hE X z)
        (VRecord (tangentAction D E) cosmologicalVariable)
    rw [hode.2.1]
    exact (hread 0).2.2.symm
  · fin_cases c
    · rw [variableObservation_toFamily]
      change mixedComponent ℂ (r+4) r q.1 q.2
        (toFamily P.lower (velocity R P D E hD hE X z) r).1.1 = _
      exact ((hread r).1 q.1 q.2).symm
    · rw [variableObservation_toFamily]
      change mixedComponent ℂ r (r+4) q.2 q.1
        (toFamily P.lower (velocity R P D E hD hE X z) r).1.2 = _
      exact ((hread r).2.1 q.2 q.1).symm

theorem spin_flow_polynomial_hasDerivAt (R : ℝ) (P : Domains R)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) (hode : ODE R P D E hD hE X z) (p : RecordPolynomial) :
    HasDerivAt (fun w => evaluation P.radius (flow R P D E hD hE X w) p)
      (evaluation P.radius (flow R P D E hD hE X z) (VRecord (tangentAction D E) p)) z :=
  polynomial_hasDerivAt_of_variables _ _ z
    (spin_flow_variable_hasDerivAt R P D E hD hE X z hode) p

theorem spin_flow_polynomial_joint_analyticAt (R : ℝ) (P : Domains R)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) (hz : EntriesBound (spinExp D E hD hE z) 2)
    (p : RecordPolynomial) :
    AnalyticAt ℂ (fun y : ℂ × Record R => evaluation P.radius
      (flow R P D E hD hE y.2 y.1) p) (z, X) :=
  evaluation_analyticAt _ _ _ (OriginalSpinExponentialFlowLaws.joint_analytic
    R P D E hD hE X z hz) p

theorem spin_flow_polynomial_initial (R : ℝ) (P : Domains R)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (p : RecordPolynomial) :
    evaluation P.radius (flow R P D E hD hE X 0) p = evaluation R X p := by
  have hz : EntriesBound (spinExp D E hD hE 0) 2 := by
    rw [spinExp_zero]
    exact identity_entries_bound
  unfold evaluation
  rw [flow_toFamily R P D E hD hE X 0 hz, spinExp_zero, inv_one, familyAction_one]

/-- The actual positive original frame flow, at ALL polynomials and inputs.
Radii precede every eta-skew generator; time is common after its entry budget.
Joint analyticity and initial evaluation are conclusions of the same flow. -/
theorem uniform_original_frame_polynomial_flow (R : ℝ) (hR : 0 < R) :
    ∃ P : Domains R, ∀ (M : ℝ), 0 ≤ M → ∀ B : Point →ₗ[ℂ] Point,
      (∀ i j : Index,
        (∑ k : Index, B (Pi.single i (1 : ℂ)) k * metric k j) +
          (∑ k : Index, B (Pi.single j (1 : ℂ)) k * metric i k) = 0) →
      let D := alpha (LinearMap.toMatrix' B)
      let E := beta (LinearMap.toMatrix' B)
      (∀ i j, ‖D i j‖ ≤ M) → (∀ i j, ‖E i j‖ ≤ M) →
      ∃ hD : TraceFree D, ∃ hE : TraceFree E, tangentAction D E = B ∧
        ∀ (X : Record R) (z : ℂ), ‖z‖ < timeRadius M →
          (∀ p : RecordPolynomial,
            HasDerivAt (fun w => evaluation P.radius (flow R P D E hD hE X w) p)
              (evaluation P.radius (flow R P D E hD hE X z) (VRecord B p)) z) ∧
          (∀ p : RecordPolynomial,
            AnalyticAt ℂ (fun y : ℂ × Record R => evaluation P.radius
              (flow R P D E hD hE y.2 y.1) p) (z, X)) ∧
          (∀ p : RecordPolynomial,
            evaluation P.radius (flow R P D E hD hE X 0) p = evaluation R X p) := by
  obtain ⟨P, hP⟩ := uniform_original_frame_exponential_ODE R hR
  refine ⟨P, ?_⟩
  intro M hM B hB
  dsimp only
  intro hd he
  obtain ⟨hD, hE, hDE, hODE⟩ := hP M hM B hB hd he
  refine ⟨hD, hE, hDE, ?_⟩
  intro X z hz
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simpa only [hDE] using spin_flow_polynomial_hasDerivAt R P _ _ hD hE X z
      (hODE X z hz).1 p
  · intro p
    exact spin_flow_polynomial_joint_analyticAt R P _ _ hD hE X z
      (entries_bound M hM _ _ hD hE hd he z hz.le) p
  · exact spin_flow_polynomial_initial R P _ _ hD hE X

end ProjectiveTwistorEinsteinGerms.OriginalFlowPolynomialEvaluation
