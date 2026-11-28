module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinRecordDerivative
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalSourceProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinGeneratorReadout

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature TensorCurvature
open SpinConnectionAlgebra FullSpinGroup FullTensorHermitianNorm FiniteSpinCovariantAction
open FiniteSpinAllJetProjection FiniteSpinOriginalSourceProjection FiniteSpinArbitraryCurvatureReadout
open OriginalRecordPolynomialIdentities OriginalRecordVertical
open ActualSpinVerticalFrameReadout ActualSpinVerticalRecordReadout
open OriginalSpinInfinitesimalTangentAction OriginalSpinInfinitesimalGroupCurve
open OriginalSpinGeneratorHilbert OriginalSpinTensorDerivative HighestSpinPolynomialAction JetSpinProjection
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace OriginalSpinRecordDerivative
open scoped BigOperators

theorem standard_markedEquiv (g : Spin) :
    markedEquiv FullSpinSolder.tensorEquiv g = vectorAction g := by
  apply LinearEquiv.ext
  intro v
  change FullSpinSolder.tensorEquiv (FullSpinSolder.tensorEquiv.symm (vectorAction g v)) = _
  exact FullSpinSolder.tensorEquiv.apply_symm_apply _

/-- The scalar-subtracted projection derivative is used on arbitrary jets,
with the standard frame;no geometric realization is required. -/
theorem framedJet_standard (g : Spin) (r : ℕ) (J : Jet r) :
    framedJet FullSpinSolder.tensorEquiv g r (slotsOfJet J) = jetPullback g r J := by
  funext v a b c d
  rw [jetPullback_apply]
  change FrameContraction.transform
      (fun i => markedEquiv FullSpinSolder.tensorEquiv g (Pi.single i 1))
      (slotsOfJet J) (joint v a b c d) =
    tensor J (fun s => vectorAction g (Pi.single (joint v a b c d s) 1))
  rw [standard_markedEquiv,multilinear_vector_basis]
  simp only [FrameContraction.transform,vectorAction_basis_entry,tensor_basis,slotsOfJet]

theorem candidate_source_inputs (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (plusInput (candidateJet U Λ r - scalarJet r Λ),
      minusInput (candidateJet U Λ r - scalarJet r Λ)) = U r := by
  have h := (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ r).2 r le_rfl
  simpa only [sourceProjection,atOrderJet_candidateRaw] using h

/-- Every original polynomial variable,at ALL independent complex U/Lambda.
This uses literal candidate evaluation,not an actual-metric-only identity. -/
theorem original_V_projection_derivative (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (r : ℕ) (q : ProjectionRow r) :
    HasDerivAt (fun z : ℂ => coefficientMap r
      (jetPullback (spinCurve D E z) r (candidateJet U Λ r) - scalarJet r Λ)
        (.inr (.inr (.inr (.inr q)))))
      (recordEvaluation U Λ (VRecord (tangentAction D E) (originalRecordVariable r q))) 0 := by
  let T := slotsOfJet (candidateJet U Λ r)
  have h := scalar_subtracted_projection_hasDerivAt FullSpinSolder.tensorEquiv 1 D E hD hE r T Λ q
  have hi : (fun i => markedEquiv FullSpinSolder.tensorEquiv 1 (Pi.single i 1)) =
      (fun i => Pi.single i (1 : ℂ)) := by
    funext i
    rw [standard_markedEquiv,map_one]
    rfl
  have hT : FrameContraction.transform
      (fun i => markedEquiv FullSpinSolder.tensorEquiv 1 (Pi.single i 1)) T = T := by
    funext w
    rw [hi,FrameContraction.transform_identity]
  rw [hT] at h
  have hvalue : recordEvaluation U Λ
      (VRecord (tangentAction D E) (originalRecordVariable r q)) =
      coefficientMap r (fun v a b c d => positiveAction (tangentAction D E) T
        (Sum.elim v ![a,b,c,d])) (.inr (.inr (.inr (.inr q)))) := by
    rw [VRecord_originalRecordVariable,evaluate_coefficientMapPolynomial,
      evaluate_positiveJetAction,evaluate_polynomialCandidate]
  simpa only [one_mul,T,framedJet_standard] using! h.congr_deriv hvalue.symm

theorem changed_frame_component_derivative (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (n m : ℕ) (U : MixedInput ℂ n m) (a : Fin (n+1)) (b : Fin (m+1)) :
    HasDerivAt (fun z => mixedComponent ℂ n m a b (changedFrame (spinCurve D E z) n m U))
      (mixedComponent ℂ n m a b (mixedAction D E n m U)) 0 := by
  simpa only [fullTensor_apply,onesCount_canonicalSlots] using
    specified_spinCurve_original_generator D E hD hE n m U (canonicalSlots a) (canonicalSlots b)

theorem pullback_scalar_subtraction (g : Spin) (r : ℕ) (J : Jet r) (Λ : ℂ) :
    jetPullback g r J - scalarJet r Λ = jetPullback g r (J-scalarJet r Λ) := by
  rw [(jetPullback g r).map_sub,jetPullback_scalarJet]

/-- Positive native component,with every input and the original scalar
subtraction. Raw scalar chiral readout zero is never assumed. -/
theorem original_V_plus (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (r : ℕ)
    (a : Fin ((r+4)+1)) (b : Fin (r+1)) :
    recordEvaluation U Λ (VRecord (tangentAction D E) (originalRecordVariable r (0,(a,b)))) =
      mixedComponent ℂ (r+4) r a b (plusInputAction D E r (U r).1) := by
  have h := original_V_projection_derivative U Λ D E hD hE r (0,(a,b))
  have hsource := congrArg Prod.fst (candidate_source_inputs U Λ r)
  change plusInput (candidateJet U Λ r - scalarJet r Λ) = (U r).1 at hsource
  have heq (z : ℂ) : coefficientMap r
      (jetPullback (spinCurve D E z) r (candidateJet U Λ r)-scalarJet r Λ)
      (.inr (.inr (.inr (.inr (0,(a,b)))))) =
      mixedComponent ℂ (r+4) r a b (changedFrame (spinCurve D E z) (r+4) r (U r).1) := by
    rw [coefficientMap_projection_plus,pullback_scalar_subtraction,plusInput_pullback,hsource]
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (heq z).symm))
  rw [plusInputAction_averaged]
  exact h'.unique (changed_frame_component_derivative D E hD hE (r+4) r (U r).1 a b)

/-- Negative native component retains the original projection-row index swap
and the SAME original order of the two Spin factors. -/
theorem original_V_minus (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (r : ℕ)
    (a : Fin (r+1)) (b : Fin ((r+4)+1)) :
    recordEvaluation U Λ (VRecord (tangentAction D E) (originalRecordVariable r (1,(b,a)))) =
      mixedComponent ℂ r (r+4) a b (minusInputAction D E r (U r).2) := by
  have h := original_V_projection_derivative U Λ D E hD hE r (1,(b,a))
  have hsource := congrArg Prod.snd (candidate_source_inputs U Λ r)
  change minusInput (candidateJet U Λ r - scalarJet r Λ) = (U r).2 at hsource
  have heq (z : ℂ) : coefficientMap r
      (jetPullback (spinCurve D E z) r (candidateJet U Λ r)-scalarJet r Λ)
      (.inr (.inr (.inr (.inr (1,(b,a)))))) =
      mixedComponent ℂ r (r+4) a b (changedFrame (spinCurve D E z) r (r+4) (U r).2) := by
    rw [coefficientMap_projection_minus,pullback_scalar_subtraction,minusInput_pullback,hsource]
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (heq z).symm))
  rw [minusInputAction_averaged]
  exact h'.unique (changed_frame_component_derivative D E hD hE r (r+4) (U r).2 a b)

theorem original_V_Lambda (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix) :
    recordEvaluation U Λ (VRecord (tangentAction D E) cosmologicalVariable) = 0 := by
  rw [VRecord_cosmologicalVariable,map_zero]

/-- ALL independent original inputs and ALL ranks. These are exactly the
components of the SAME groupedGenerator used by the true Record derivative. -/
theorem original_V_grouped_readout (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (r : ℕ) :
    (∀ (a : Fin ((r+4)+1)) (b : Fin (r+1)),
      recordEvaluation U Λ (VRecord (tangentAction D E) (originalRecordVariable r (0,(a,b)))) =
        mixedComponent ℂ (r+4) r a b (groupedGenerator D E r (originalGrouped U Λ r)).1.1) ∧
    (∀ (a : Fin (r+1)) (b : Fin ((r+4)+1)),
      recordEvaluation U Λ (VRecord (tangentAction D E) (originalRecordVariable r (1,(b,a)))) =
        mixedComponent ℂ r (r+4) a b (groupedGenerator D E r (originalGrouped U Λ r)).1.2) ∧
    recordEvaluation U Λ (VRecord (tangentAction D E) cosmologicalVariable) = 0 :=
  ⟨original_V_plus U Λ D E hD hE r,original_V_minus U Λ D E hD hE r,original_V_Lambda U Λ D E⟩

def VariableReadoutFor (B : Point →ₗ[ℂ] Point) (U : FreeLists ℂ) (Λ : ℂ)
    (Y : ActualGroupedAnalyticRecordSpace.Family) : Prop :=
  ∀ r,
    (∀ (a : Fin ((r+4)+1)) (b : Fin (r+1)),
      recordEvaluation U Λ (VRecord B (originalRecordVariable r (0,(a,b)))) =
        mixedComponent ℂ (r+4) r a b (Y r).1.1) ∧
    (∀ (a : Fin (r+1)) (b : Fin ((r+4)+1)),
      recordEvaluation U Λ (VRecord B (originalRecordVariable r (1,(b,a)))) =
        mixedComponent ℂ r (r+4) a b (Y r).1.2) ∧
    recordEvaluation U Λ (VRecord B cosmologicalVariable) = 0

def VariableReadout (U : FreeLists ℂ) (Λ : ℂ) (D E : SpinMatrix)
    (Y : ActualGroupedAnalyticRecordSpace.Family) : Prop :=
  VariableReadoutFor (tangentAction D E) U Λ Y

/-- ONE original analytic-record endpoint. For every original summable free
input,the SAME genuine Record derivative has the ORIGINAL VRecord values on
every free generator and Lambda,with all Law convergence/norm/domain claims.
Only membership in the original analytic-record space is an input premise. -/
theorem uniform_original_VRecord_derivative (R : ℝ) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ ht : 0 < t, ∃ htR : t < R, 1 ≤ K ∧ t*K^2 < R ∧
      ∀ (D E : SpinMatrix), TraceFree D → TraceFree E →
        ∀ (U : FreeLists ℂ) (Λ : ℂ) (hinput : SummableFamily R (originalGrouped U Λ)),
          let X := ofFamily R hR.le (originalGrouped U Λ) hinput
          Law R t hR ht htR (spinCurve D E) D E X ∧
            VariableReadout U Λ D E
              (toFamily t (recordDerivative R t (spinCurve D E) X)) := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_specified_spin_record_derivative R hR
  refine ⟨t,K,ht,htR,hK,hstrict,?_⟩
  intro D E hD hE U Λ hinput
  let X := ofFamily R hR.le (originalGrouped U Λ) hinput
  have hX : toFamily R X = originalGrouped U Λ := toFamily_ofFamily R hR _ hinput
  have hLaw := hall D E hD hE X
  change Law R t hR ht htR (spinCurve D E) D E X ∧
    VariableReadout U Λ D E (toFamily t (recordDerivative R t (spinCurve D E) X))
  refine ⟨hLaw,?_⟩
  intro r
  rw [hLaw.2.2.2.2.1,hX]
  exact original_V_grouped_readout U Λ D E hD hE r

/-- Every original eta-skew frame generator has its specified two tracefree
factors;this is a proved algebraic bridge,not an extra factorization witness. -/
theorem recover_original_frame_generator (B : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0) :
    let N := LinearMap.toMatrix' B
    TraceFree (alpha N) ∧ TraceFree (beta N) ∧ tangentAction (alpha N) (beta N) = B := by
  let N := LinearMap.toMatrix' B
  have hN : EtaSkew N := by
    intro i j
    change (∑ e : Index, metric e j * B (Pi.single i (1 : ℂ)) e) +
      (∑ e : Index, metric i e * B (Pi.single j (1 : ℂ)) e) = 0
    simpa only [mul_comm] using hB i j
  refine ⟨trace_alpha N hN,trace_beta N hN,?_⟩
  change Matrix.toLin' (tensorSum (alpha N) (beta N)) = B
  rw [← decomposition N hN]
  exact Matrix.toLin'_toMatrix' B

/-- Full original eta-skew B,not just an assumed spin-factor input. The
factors are fixed by the original partial traces BEFORE all analytic inputs. -/
theorem uniform_original_frame_VRecord_derivative (R : ℝ) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ ht : 0 < t, ∃ htR : t < R, 1 ≤ K ∧ t*K^2 < R ∧
      ∀ B : Point →ₗ[ℂ] Point,
        (∀ i j : Index,
          (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
            (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0) →
        let D := alpha (LinearMap.toMatrix' B)
        let E := beta (LinearMap.toMatrix' B)
        TraceFree D ∧ TraceFree E ∧ tangentAction D E = B ∧
          ∀ (U : FreeLists ℂ) (Λ : ℂ) (hinput : SummableFamily R (originalGrouped U Λ)),
            let X := ofFamily R hR.le (originalGrouped U Λ) hinput
            Law R t hR ht htR (spinCurve D E) D E X ∧
              VariableReadoutFor B U Λ (toFamily t (recordDerivative R t (spinCurve D E) X)) := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_original_VRecord_derivative R hR
  refine ⟨t,K,ht,htR,hK,hstrict,?_⟩
  intro B hB
  obtain ⟨hD,hE,hDE⟩ := recover_original_frame_generator B hB
  refine ⟨hD,hE,hDE,?_⟩
  intro U Λ hinput
  obtain ⟨hLaw,hread⟩ := hall _ _ hD hE U Λ hinput
  refine ⟨hLaw,?_⟩
  change VariableReadoutFor _ U Λ _ at hread
  rw [hDE] at hread
  exact hread

end ProjectiveTwistorEinsteinGerms.OriginalSpinGeneratorReadout
