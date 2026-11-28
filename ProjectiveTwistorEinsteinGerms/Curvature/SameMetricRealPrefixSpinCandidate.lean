module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualMarkedFrameSpinNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SameMetricRealPrefixSpinCandidate

open FixedTangent PlaneWaves CoordinateFields Spinor FullSpinGroup TensorCurvature FiniteCurvature
open ActualFullRiemannJets ActualMetricCovariantSlotCommutator
open ActualGaussianFiniteCKAdapter ActualGaussianSelectedNativeJetVariation
open ActualGaussianSelectedMovingFrameVariation ActualGaussianSelectedOriginSpinMark
open ActualSelectedGaussianRealSlice CoordinateMetricNegation CoordinateMetricDilationFirstBridge
open ActualGaussianPrimitivePointFrame ActualGaussianRealFiniteSupport
open ActualPointMarkedNativeCommutator ActualPointMarkedScalarProjection
open ActualPointMarkedContraction ActualMarkedFrameSpinNaturality
open FiniteSpinOriginalSourceProjection
open scoped BigOperators Topology
open Filter

universe u v

private theorem retain_marked_geometry
    {A B C D O : Prop} {I : Sort u} {J : I → Sort v}
    {P Q R S T G H Last : (i : I) → J i → Prop}
    (h : A ∧ B ∧ C ∧ D ∧ O ∧ ∃ i : I, ∃ j : J i,
      P i j ∧ Q i j ∧ R i j ∧ S i j ∧ T i j ∧ G i j ∧ H i j ∧ Last i j) :
    ∃ i : I, ∃ j : J i, R i j ∧ H i j ∧ Last i j := by
  obtain ⟨_hA,_hB,_hC,_hD,_hO,i,j,_hP,_hQ,hR,_hS,_hT,_hG,hH,hLast⟩ := h
  exact ⟨i,j,hR,hH,hLast⟩

private theorem inverse_eq (μ : MetricField) :
    ordinaryMetricInverse μ = CoordinateMetricNegation.ordinaryInverse μ := by
  funext x
  rfl

/-- Rank-preserving actual native mixed action on BOTH original free lists. -/
def freeAction (g : Spin) (U : FreeLists ℂ) : FreeLists ℂ := fun r =>
  (FiniteSpinCovariantAction.active g (r+4) r (U r).1,
    FiniteSpinCovariantAction.active g r (r+4) (U r).2)

/-- Thin PROVED interface to the existing SAME model,not a new realization premise. -/
theorem exists_actual_metric_witness (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Λ : ℝ) :
    ∃ (μ : MetricField) (E : Point ≃ₗ[ℂ] Point),
      (∀ i j, AnalyticAt ℂ (fun y => μ y i j) (0 : Point)) ∧
      (∀ᶠ y : Point in 𝓝 0, ∀ i j, μ y i j = μ y j i) ∧
      (∀ᶠ y : Point in 𝓝 0, ∀ i j,
        WaveMetricGeometry.ricci μ (ordinaryMetricInverse μ) y i j = (Λ : ℂ) * μ y i j) ∧
      ((frameMatrix E).transpose * μ 0 * frameMatrix E = metric) ∧
      ∀ r, r ≤ N → sourceProjection r (Λ : ℂ) (rawOfFamily (actualFamily μ 0 E)) = U r := by
  obtain ⟨_rB,_hrB,_VC,_r,_hr,_hrrB,VG,_hContract,_rho,_hRho,_hRhor,hChoose⟩ :=
    ActualModelNativeFiniteWitness.exists_same_model_native_finite_witness N
  obtain ⟨s,_hs,u,hSupport⟩ := hChoose U hU Λ
  obtain ⟨hD,hSym,hMarks,hComplexBall,_hFinite,hFinal⟩ := retain_marked_geometry hSupport
  let p := realParameter N u
  let μ : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  let E : Point ≃ₗ[ℂ] Point := modelFrame N VG p hD hSym
  obtain ⟨epsilonC,hEpsilonC,hGeometry⟩ := hComplexBall
  have hg : ∀ i j, AnalyticAt ℂ (fun y => μ y i j) (0 : Point) :=
    (hGeometry 0 (Metric.mem_ball_self hEpsilonC)).1
  have hLocal : ∀ᶠ y : Point in 𝓝 0, y ∈ Metric.ball (0 : Point) epsilonC :=
    Metric.ball_mem_nhds (0 : Point) hEpsilonC
  have hSymGerm : ∀ᶠ y : Point in 𝓝 0, ∀ i j, μ y i j = μ y j i := by
    filter_upwards [hLocal] with y hy
    exact (hGeometry y hy).2.2.1
  have hEin : ∀ᶠ y : Point in 𝓝 0, ∀ i j,
      WaveMetricGeometry.ricci μ (ordinaryMetricInverse μ) y i j = (Λ : ℂ) * μ y i j := by
    filter_upwards [hLocal] with y hy
    simpa only [inverse_eq] using (hGeometry y hy).2.2.2
  have hGram : (frameMatrix E).transpose * μ 0 * frameMatrix E = metric :=
    (point_frame_of_primitive_marks N VG p hD hSym μ hMarks).1
  refine ⟨μ,E,hg,hSymGerm,hEin,hGram,?_⟩
  intro r hr
  let k : Fin (N+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  change sourceProjection r (Λ : ℂ) (framedFamily E (riemannJet μ) 0) = U r
  exact (hFinal k).2.2.2.2

/-- The existing finite uniqueness theorem with its actual original source readout. -/
theorem native_prefix_from_source (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ)
    (Φ : TensorCurvature.Family) (hΦ : NativeFiniteCompletion N Λ Φ)
    (hP : ∀ r, r ≤ N → sourceProjection r Λ (rawOfFamily Φ) = U r) :
    ∀ r, r ≤ N → Φ r = candidateFamily U Λ r := by
  apply native_prefix_eq_candidate U Λ N Φ hΦ
  intro r hr
  simpa only [sourceProjection,atOrder_rawFamily] using hP r hr

/-- Fixed arbitrary COMPLEX Spin;the SAME finite real witness and SAME metric are reframed.
Only the input prefix and numerical Lambda are real here;polynomial continuation is separate. -/
theorem candidate_real_prefix (g : Spin) (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Λ : ℝ) (r : ℕ) (hr : r ≤ N) :
    candidateFamily (freeAction g U) (Λ : ℂ) r =
      FiniteSpinNativeTensorAction.active g r (candidateFamily U (Λ : ℂ) r) := by
  obtain ⟨μ,E,hg,hSym,hEin,hGram,hSource⟩ := exists_actual_metric_witness N U hU Λ
  have h0 : NativeFiniteCompletion N (Λ : ℂ) (actualFamily μ 0 E) :=
    actual_marked_nativeFiniteCompletion μ 0 E (Λ : ℂ) hg hSym hEin hGram N
  have h1 : NativeFiniteCompletion N (Λ : ℂ)
      (actualFamily μ 0 ((vectorAction g⁻¹).trans E)) :=
    actual_marked_nativeFiniteCompletion μ 0 ((vectorAction g⁻¹).trans E) (Λ : ℂ)
      hg hSym hEin (reframe_gram g E (μ 0) hGram) N
  have hSource1 : ∀ k, k ≤ N → sourceProjection k (Λ : ℂ)
      (rawOfFamily (actualFamily μ 0 ((vectorAction g⁻¹).trans E))) = freeAction g U k := by
    intro k hk
    rw [sourceProjection_reframe,hSource k hk]
    rfl
  have e0 := native_prefix_from_source U (Λ : ℂ) N (actualFamily μ 0 E) h0 hSource
  have e1 := native_prefix_from_source (freeAction g U) (Λ : ℂ) N
    (actualFamily μ 0 ((vectorAction g⁻¹).trans E)) h1 hSource1
  calc
    _ = actualFamily μ 0 ((vectorAction g⁻¹).trans E) r := (e1 r hr).symm
    _ = FiniteSpinNativeTensorAction.active g r (actualFamily μ 0 E r) :=
      congrFun (actualFamily_reframe g μ 0 E) r
    _ = _ := congrArg (FiniteSpinNativeTensorAction.active g r) (e0 r hr)

end ProjectiveTwistorEinsteinGerms.SameMetricRealPrefixSpinCandidate
