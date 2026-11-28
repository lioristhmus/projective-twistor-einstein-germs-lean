module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFlowPolynomialEvaluation
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanJointAnchor
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTheorem33

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanNativePrimitives

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open SpinConnectionAlgebra FullSpinGroup FullSpinBoundedParameters
open FullSpinRecordCompatibility FullSpinRecordJointAnalytic FiniteSpinRecordAction
open SpinRankTransportIdentification OriginalRecordTenCoordinateRoundtripR1
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalLeadingFamily
open ActualOriginalHorizontalField ActualRecordNonlinearMajorantSum
open OriginalJointRecordSeries OriginalRadiusLossBanachFlow
open OriginalFiniteStepDomains OriginalFiniteWords OriginalNormalFiniteDomains
open OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalIndexSpinTenCoefficientBasisR1 OriginalConstantTenBasisClassificationR1
open OriginalActualDataJacobiR1 OriginalSpinInfinitesimalTangentAction
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinExponentialFlow
open OriginalSpinRecordDerivative OriginalFlowPolynomialEvaluation OriginalCartanTransport
open DirectionalDerivatives OriginalCartanJointAnchor Filter
open scoped Topology BigOperators

def horizontalIndex (a : Index) : Fin 10 := tenSlotEquiv (.inl a)

def verticalIndex (s : Fin 3 ⊕ Fin 3) : Fin 10 := tenSlotEquiv (.inr s)

def basisDirection (a : Index) : EuclideanSpace ℂ Index :=
  WithLp.toLp 2 (Pi.single a (1 : ℂ))

theorem basisDirection_point (a : Index) :
    tangentPoint (basisDirection a) = Pi.single a (1 : ℂ) := rfl

def verticalFrame (s : Fin 3 ⊕ Fin 3) : Point →ₗ[ℂ] Point :=
  Matrix.toLin' (etaBasisR (R := ℂ) s)

theorem horizontal_direction (a : Index) :
    direction (horizontalIndex a) = HPoint (tangentPoint (basisDirection a)) := by
  unfold direction horizontalIndex
  rw [tenBasis_horizontal, actualrho_horizontal_basis, basisDirection_point]
  simp [HPoint, Pi.single_apply]

theorem vertical_direction (s : Fin 3 ⊕ Fin 3) :
    direction (verticalIndex s) = VRecord (verticalFrame s) := by
  unfold direction verticalIndex
  rw [tenBasis_vertical]
  simpa only [verticalFrame, LinearMap.toMatrix'_toLin'] using
    actualrho_vertical (Matrix.toLin' (etaBasisR (R := ℂ) s))

theorem verticalFrame_skew (s : Fin 3 ⊕ Fin 3) :
    ∀ i j : Index,
      (∑ k : Index, verticalFrame s (Pi.single i (1 : ℂ)) k * metric k j) +
        (∑ k : Index, verticalFrame s (Pi.single j (1 : ℂ)) k * metric i k) = 0 :=
  tenBasis_vertical_hSkew s

/-- The SAME horizontal primitive used by the native finite-word evaluator. -/
def horizontalStep {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : Record R) (z : ℂ) : Record d.radius :=
  jointSum R d.radius ((X, basisDirection a), z)

theorem horizontalStep_native {B A M R : ℝ} (d : StepDomain B A M R)
    (a : Index) (X : Record R) (z : ℂ)
    (hi : Allowed B A d.time (.horizontal (basisDirection a) z)) :
    evalStep d (.horizontal (basisDirection a) z) hi X = horizontalStep d a X z := rfl

theorem horizontalStep_initial {B A M R : ℝ} (d : StepDomain B A M R)
    (a : Index) (X : Record R) (hX : ‖X‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A)
    (p : RecordPolynomial) :
    evaluation d.radius (horizontalStep d a X 0) p = evaluation R X p := by
  unfold evaluation horizontalStep
  rw [d.flow_initial X (basisDirection a) hX ha]

theorem horizontalStep_hasDerivAt {B A M R : ℝ} (d : StepDomain B A M R)
    (u : ℝ) (hu : 0 < u) (hur : u < d.radius)
    (hcap : theta groupedB u d.bound < 1) (a : Index)
    (X : Record R) (hX : ‖X‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A)
    (z : ℂ) (hz : ‖z‖ < d.time) (p : RecordPolynomial) :
    HasDerivAt (fun w => evaluation d.radius (horizontalStep d a X w) p)
      (evaluation d.radius (horizontalStep d a X z) (direction (horizontalIndex a) p)) z := by
  obtain ⟨ht, hd⟩ := step_equation_on_common_domain d u hu hur hcap X (basisDirection a) hX ha z hz
  simpa only [horizontalStep, horizontal_direction, evaluation,
    OriginalPolynomialCurveGenerator.curveEvaluation] using!
    OriginalPolynomialCurveGenerator.curve_polynomial_hasDerivAt u d.radius hu d.radius_pos hur
      (fun w => horizontalStep d a X w) (basisDirection a) z ht hd p

theorem horizontalStep_joint_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B A M R : ℝ} (d : StepDomain B A M R) (a : Index)
    (X : E → Record R) (y : E × ℂ) (hX : AnalyticAt ℂ X y.1)
    (hbound : ‖X y.1‖ ≤ M) (ha : ‖basisDirection a‖ ≤ A) (hz : ‖y.2‖ < d.time) :
    AnalyticAt ℂ (fun w : E × ℂ => horizontalStep d a (X w.1) w.2) y := by
  exact AnalyticAt.comp (f := fun w : E × ℂ => ((X w.1, basisDirection a), w.2))
    (g := jointSum R d.radius)
    (d.flow_analytic (X y.1) (basisDirection a) hbound ha y.2 hz)
    (((hX.comp analyticAt_fst).prod analyticAt_const).prod analyticAt_snd)

/-- The actual changed-frame exponential on the native StepDomain radius.
Outside the certified domain this retains the existing normal-series map. -/
def verticalStep {A M R : ℝ} (d : StepDomain 2 A M R)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ) :
    Record d.radius := recordCurve R d.radius (spinExp D E hD hE) X z

theorem verticalStep_native {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius*d.K^2 < R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    evalStep d (.spin (spinExp D E hD hE z)⁻¹)
      (entriesBound_inverse _ 2 hz) X = verticalStep d D E hD hE X z := by
  change transport (spinExp D E hD hE z)⁻¹ R d.radius d.K
    (d.admissible _ (entriesBound_inverse _ 2 hz)) X =
    spinRecordMap R d.radius (spinExp D E hD hE z)⁻¹ X
  exact (spinRecordMap_eq_transport _ R d.radius d.K
    (d.admissible _ (entriesBound_inverse _ 2 hz)) hstrict X).symm

/-- Equality is of the full physical family/evaluation, even when the certified
Record radii differ. No carrier identification or decoder bound is assumed. -/
theorem verticalStep_evaluation_eq_flow {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius*d.K^2 < R) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) (p : RecordPolynomial) :
    evaluation d.radius (verticalStep d D E hD hE X z) p =
      evaluation P.radius (flow R P D E hD hE X z) p := by
  unfold evaluation verticalStep recordCurve
  rw [spinRecordMap_eq_transport _ R d.radius d.K
    (d.admissible _ (entriesBound_inverse _ 2 hz)) hstrict X, transport_toFamily,
    flow_toFamily R P D E hD hE X z hz]

theorem verticalStep_initial {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius*d.K^2 < R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (p : RecordPolynomial) :
    evaluation d.radius (verticalStep d D E hD hE X 0) p = evaluation R X p := by
  have hz : EntriesBound (spinExp D E hD hE 0) 2 := by
    rw [spinExp_zero]
    exact identity_entries_bound
  unfold evaluation verticalStep recordCurve
  rw [spinRecordMap_eq_transport _ R d.radius d.K
    (d.admissible _ (entriesBound_inverse _ 2 hz)) hstrict X,
    transport_toFamily, spinExp_zero, inv_one, familyAction_one]

theorem verticalStep_hasDerivAt {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius*d.K^2 < R) (P : Domains R) (L : ℝ) (hL : 0 ≤ L)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ L) (he : ∀ i j, ‖E i j‖ ≤ L)
    (X : Record R) (z : ℂ) (hz : ‖z‖ < timeRadius L) (p : RecordPolynomial) :
    HasDerivAt (fun w => evaluation d.radius (verticalStep d D E hD hE X w) p)
      (evaluation d.radius (verticalStep d D E hD hE X z) (VRecord (tangentAction D E) p)) z := by
  have hzB := entries_bound L hL D E hD hE hd he z hz.le
  have hnear : ∀ᶠ w in 𝓝 z, ‖w‖ < timeRadius L :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
  have heq : (fun w => evaluation d.radius (verticalStep d D E hD hE X w) p)
      =ᶠ[𝓝 z] (fun w => evaluation P.radius (flow R P D E hD hE X w) p) := by
    filter_upwards [hnear] with w hw
    exact verticalStep_evaluation_eq_flow d hstrict P D E hD hE X w
      (entries_bound L hL D E hD hE hd he w hw.le) p
  have hflow := spin_flow_polynomial_hasDerivAt R P D E hD hE X z
    (at_time R P L hL D E hD hE hd he X z hz) p
  exact (hflow.congr_of_eventuallyEq heq).congr_deriv
    (verticalStep_evaluation_eq_flow d hstrict P D E hD hE X z hzB _).symm

theorem verticalStep_joint_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A M R : ℝ} (d : StepDomain 2 A M R) (hstrict : d.radius*d.K^2 < R)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
    (X : E → Record R) (y : E × ℂ) (hX : AnalyticAt ℂ X y.1)
    (hz : EntriesBound (spinExp D F hD hF y.2) 2) :
    AnalyticAt ℂ (fun w : E × ℂ => verticalStep d D F hD hF (X w.1) w.2) y := by
  have h := changed_frame_family_joint_analytic (spinExp D F hD hF) y.2
    (spinExp_entry_analytic D F hD hF y.2) R d.radius d.K
    (d.admissible _ (entriesBound_inverse _ 2 hz)) hstrict (X y.1)
  exact AnalyticAt.comp (f := fun w : E × ℂ => (w.2, X w.1))
    (g := fun w : ℂ × Record R => spinRecordMap R d.radius (spinExp D F hD hF w.1)⁻¹ w.2)
    h (analyticAt_snd.prod (hX.comp analyticAt_fst))

/-- All six original vertical basis directions have an actual native primitive
equation. The generator factorization is derived, not an extra witness premise. -/
theorem uniform_vertical_tenBasis_equation (R : ℝ) (hR : 0 < R) :
    ∀ (L : ℝ), 0 ≤ L → ∀ s : Fin 3 ⊕ Fin 3,
      let D := alpha (LinearMap.toMatrix' (verticalFrame s))
      let E := beta (LinearMap.toMatrix' (verticalFrame s))
      (∀ i j, ‖D i j‖ ≤ L) → (∀ i j, ‖E i j‖ ≤ L) →
      ∃ hD : TraceFree D, ∃ hE : TraceFree E, tangentAction D E = verticalFrame s ∧
        ∀ (A M : ℝ) (d : StepDomain 2 A M R), d.radius*d.K^2 < R →
          ∀ (X : Record R) (z : ℂ), ‖z‖ < timeRadius L → ∀ p : RecordPolynomial,
            HasDerivAt (fun w => evaluation d.radius (verticalStep d D E hD hE X w) p)
              (evaluation d.radius (verticalStep d D E hD hE X z)
                (direction (verticalIndex s) p)) z := by
  obtain ⟨P, hP⟩ := uniform_original_frame_exponential_ODE R hR
  intro L hL s
  dsimp only
  intro hd he
  obtain ⟨hD, hE, hDE, _⟩ := hP L hL (verticalFrame s) (verticalFrame_skew s) hd he
  refine ⟨hD, hE, hDE, ?_⟩
  intro A M d hstrict X z hz p
  simpa only [vertical_direction, hDE] using
    verticalStep_hasDerivAt d hstrict P L hL _ _ hD hE hd he X z hz p

/-- The parameter directional derivative on the actual zero-time slice is
the preceding-stage derivative, by Frechet chain rule and local equality. -/
theorem parameter_derivative_initial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E × ℂ → ℂ) (G : E → ℂ) (q v : E) (hF : AnalyticAt ℂ F (q, 0))
    (h0 : (fun u : E => F (u, 0)) =ᶠ[𝓝 q] G) :
    directional (v, (0 : ℂ)) F (q, 0) = directional v G q := by
  have hi : HasFDerivAt (fun u : E => (u, (0 : ℂ)))
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] ℂ)) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const (0 : ℂ) q)
  have hc := hF.differentiableAt.hasFDerivAt.comp q hi
  change fderiv ℂ F (q, 0) (v, 0) = fderiv ℂ G q v
  calc
    _ = fderiv ℂ (fun u : E => F (u, 0)) q v := by
      change _ = fderiv ℂ (F ∘ fun u : E => (u, (0 : ℂ))) q v
      rw [hc.fderiv]
      rfl
    _ = _ := congrArg (fun L : E →L[ℂ] ℂ => L v) (h0.fderiv_eq (𝕜 := ℂ))

end ProjectiveTwistorEinsteinGerms.OriginalCartanNativePrimitives
