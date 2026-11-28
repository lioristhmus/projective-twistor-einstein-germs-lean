module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFullJetCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.FiniteCurvaturePrefix
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalPolynomialMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFiniteNormalTaylor

open FixedTangent PlaneWaves CoordinateFields Filter
open Spinor HighestCurvature FiniteCurvature TensorCurvature OrderedCurvature
open Module OrderZeroCurvature HighestSpinor ActualConstraintJets MetricSolderLorentzReality
open ActualFullRiemannJets ActualMetricCovariantSlotCommutator
open ActualPointMarkedScalarProjection ActualGaussianPrimitivePointFrame
open ActualFullJetCoordinateNaturality
open ActualGaussianFiniteCKAdapter ActualGaussianSelectedOriginSpinMark
open ActualGaussianSelectedNativeJetVariation
open ActualGaussianSelectedMovingFrameVariation ActualTTGaussianFrameEquiv
open ActualSelectedGaussianRealSlice ActualGaussianRealFiniteSupport
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricFrameOperations IndefiniteMetricFrame
open LorentzWavePair ComplexConjugate
open FormalOriginalCompletedCurvature
open ActualNonlinearMetricPullback (pullback)
open scoped BigOperators Topology

/-- An output contract constructed below from the SAME actual g/E.
The formal metric is literally the Taylor series of its actual normal pullback. -/
def NormalTaylor (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0)
    (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ) : Prop :=
  ∃ (χ ψ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = 0),
    AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
    HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
    (fun x => ψ (χ x)) =ᶠ[𝓝 0] (fun x => x) ∧
    (fun x => χ (ψ x)) =ᶠ[𝓝 0] (fun x => x) ∧
    (∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index, (∑ a : Index, ∑ b : Index,
      connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b m * x a * x b) = 0) ∧
    let G := ActualMarkedMetricTaylor.matrixTaylor (pullback χ g)
      (ActualNonlinearMetricPullback.pullback_analytic χ hχ g 0 hχ0 hg)
    FormalNormalMetric.IsMarkedMetric G ∧ FormalNormalMetric.GeodesicNormal G ∧
    (∀ r (v : CoordinateCovariantJets.Slots r → Index),
      MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet G r v) =
        FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g r 0) v) ∧
    ∀ r ≤ N, ∀ v : CoordinateCovariantJets.Slots r → Index,
      MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet G r v) = completedC U Λ r v

theorem framed_completed_prefix (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (hNative : NativeFiniteCompletion N Λ (familyOfRaw (framedFamily E (riemannJet g) 0)))
    (hSource : ∀ r ≤ N, sourceProjection r Λ (framedFamily E (riemannJet g) 0) = U r) :
    ∀ r ≤ N, ∀ v : CoordinateCovariantJets.Slots r → Index,
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g r 0) v =
        completedC U Λ r v := by
  let F := framedFamily E (riemannJet g) 0
  have hRaw : FiniteCompletion N Λ F := by
    have h := (nativeFinite_iff_raw (familyOfRaw F) N Λ).mp hNative
    simpa only [rawOfFamily_familyOfRaw] using h
  have hPrefix := source_prefix_eq_candidate U Λ N F hRaw hSource
  have hFr (r : ℕ) : atOrderJet r F = fun D a b c d =>
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (riemannJet g r 0) (Sum.elim D ![a, b, c, d]) := by
    funext D a b c d
    simp only [F, atOrderJet, framedFamily, rawOfFamily_ofFn, components_tensor]
  intro r hr v
  have hv : Sum.elim (fun i => v (.inl i))
      ![v (.inr 0), v (.inr 1), v (.inr 2), v (.inr 3)] = v := by
    funext s
    rcases s with i | j
    · rfl
    · fin_cases j <;> rfl
  have h := congrArg (fun J : HighestCurvature.Jet r =>
    J (fun i => v (.inl i)) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) (hPrefix r hr)
  rw [hFr] at h
  exact (congrArg (FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
    (riemannJet g r 0)) hv.symm).trans (h.trans (completedC_complex U Λ r v).symm)

/-- The actual normal chart, its Taylor metric and finite completed-C prefix
are CONCLUSIONS; none is an extra geometric or formal existence premise. -/
theorem normalTaylor_of_original_prefix (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, g x a b = g x b a)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric)
    (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (hNative : NativeFiniteCompletion N Λ (familyOfRaw (framedFamily E (riemannJet g) 0)))
    (hSource : ∀ r ≤ N, sourceProjection r Λ (framedFamily E (riemannJet g) 0) = U r) :
    NormalTaylor g E hg N U Λ := by
  obtain ⟨χ, ψ, hχ, hχ0, hψ, hψ0, hD, hleft, hright, hRad, hMarked, hGeo⟩ :=
    ActualGeodesicNormality.exists_marked_analytic_normal_chart g 0 hg hd hs E hGram
  have hHdet := ActualNonlinearMetricPullback.pullback_origin_det_ne_zero χ g 0 E hχ0 hD hGram
  have hAll := Taylor_FULL_jet_marked_origin χ g 0 hχ hχ0 hg hs hHdet E hD
  refine ⟨χ, ψ, hχ, hχ0, hψ, hψ0, hD, hleft, hright, hRad, hMarked, hGeo, hAll, ?_⟩
  intro r hr v
  exact (hAll r v).trans (framed_completed_prefix g E N U Λ hNative hSource r hr v)

universe u v

private theorem retain_normal_tail
    {A B C D O : Prop} {I : Sort u} {J : I → Sort v}
    {P Q R S T G H Last : (i : I) → J i → Prop}
    (h : A ∧ B ∧ C ∧ D ∧ O ∧ ∃ i : I, ∃ j : J i,
      P i j ∧ Q i j ∧ R i j ∧ S i j ∧ T i j ∧ G i j ∧ H i j ∧ Last i j) :
    ∃ i : I, ∃ j : J i,
      P i j ∧ Q i j ∧ R i j ∧ S i j ∧ T i j ∧ G i j ∧ H i j ∧ Last i j := by
  obtain ⟨_hA, _hB, _hC, _hD, _hO, i, j, hP, hQ, hR, hS, hT, hG, hH, hLast⟩ := h
  exact ⟨i, j, hP, hQ, hR, hS, hT, hG, hH, hLast⟩

/-- Direct attachment to the original unprojected finite witness. The SAME
model parameters, g, E, spin marks and central data remain explicit outputs. -/
theorem exists_original_model_normal_witness (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Lambda : ℝ) :
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
    let p := realParameter N u
    ∃ hD : Admissible (originGram N VG p),
    ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
    let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
    let E := modelFrame N VG p hD hSym
    (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric ∧
    (sigmaMatrix (originGram N VG p) = originGram N VG p ∧
      (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
      (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace,
          (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
        ∀ t w : FullSpinSolder.TensorSpace,
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 w) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv w)) ∧
      (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
        (markedFrame N VG p hD hSym 1).2 ∧
      markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1) ∧
    (∃ epsilonC : ℝ, 0 < epsilonC ∧ ∀ x ∈ Metric.ball (0 : Point) epsilonC,
      (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
      (∀ a b, g x a b = g x b a) ∧
      ∀ a b, WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b) ∧
    NativeFiniteCompletion N (Lambda : ℂ) (familyOfRaw (framedFamily E (riemannJet g) 0)) ∧
    (∀ r ≤ N, sourceProjection r (Lambda : ℂ) (framedFamily E (riemannJet g) 0) = U r) ∧
    ∃ hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0, NormalTaylor g E hg N U (Lambda : ℂ) := by
  obtain ⟨_rB, _hrB, _VC, _r, _hr, _hrrB, VG, _hContract,
      _rho, _hRho, _hRhor, hChoose⟩ :=
    ActualModelNativeFiniteWitness.exists_same_model_native_finite_witness N
  obtain ⟨s, hs, u, hSupport⟩ := hChoose U hU Lambda
  obtain ⟨hD, hSym, hRealGram, hIntertwine, hMarks, hCenterEq, hCenterNe,
      _hRealGeometry, hComplexGeometry, hOriginalTail⟩ := retain_normal_tail hSupport
  obtain ⟨hNative, hFinal⟩ := hOriginalTail
  let p := realParameter N u
  let g : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  let E := modelFrame N VG p hD hSym
  have hComplexKeep := hComplexGeometry
  obtain ⟨epsilon, hepsilon, hGeometry⟩ := hComplexGeometry
  have h0 := hGeometry 0 (Metric.mem_ball_self hepsilon)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) 0 := h0.1
  have hd : (g 0).det ≠ 0 := h0.2.1
  have hSymmetry : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, g x a b = g x b a := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hepsilon] with x hx
    exact (hGeometry x hx).2.2.1
  have hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric :=
    (point_frame_of_primitive_marks N VG p hD hSym g hMarks).1
  have hSource : ∀ r ≤ N, sourceProjection r (Lambda : ℂ) (framedFamily E (riemannJet g) 0) = U r := by
    intro r hr
    exact (hFinal (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (N + 1))).2.2.2.2
  have hNormal := normalTaylor_of_original_prefix g E hg hd hSymmetry hGram N U
    (Lambda : ℂ) hNative hSource
  exact ⟨VG, s, hs, u, hD, hSym, hGram,
    ⟨hRealGram, hIntertwine, hMarks, hCenterEq, hCenterNe⟩,
    hComplexKeep, hNative, hSource, hg, hNormal⟩

/-- A finite marked Geo realization, proved from the ORIGINAL real-model
witness rather than assumed. Agreement is only through the supplied N. -/
theorem exists_finite_normal_realization (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Lambda : ℝ) :
    ∃ G : FormalNormalMetric.Metric ℂ,
      FormalNormalMetric.IsMarkedMetric G ∧ FormalNormalMetric.GeodesicNormal G ∧
      ∀ r ≤ N, ∀ v : CoordinateCovariantJets.Slots r → Index,
        MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet G r v) =
          completedC U (Lambda : ℂ) r v := by
  obtain ⟨VG, s, _hs, u, hD, hSym, _hGram, _hMarks, _hComplex,
      _hNative, _hSource, hg, hNormal⟩ := exists_original_model_normal_witness N U hU Lambda
  obtain ⟨χ, ψ, hχ, hχ0, _hψ, _hψ0, _hD, _hleft, _hright,
      _hRad, hMarked, hGeo, _hAll, hC⟩ := hNormal
  exact ⟨_, hMarked, hGeo, hC⟩

theorem candidate_origin_jet_on_real_prefix (r : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix (r + 2) U) (Lambda : ℝ)
    (v : CoordinateCovariantJets.Slots r → Index) :
    MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
      (FormalPrescribedMetric.candidateMetric U (Lambda : ℂ)) r v) = completedC U (Lambda : ℂ) r v := by
  obtain ⟨G, hMarked, hGeo, hC⟩ := exists_finite_normal_realization (r + 2) U hU Lambda
  exact FormalFiniteCurvaturePrefix.candidate_curvatureJet_origin_eq_finite_realization
    G hMarked hGeo U (Lambda : ℂ) r hC v

theorem origin_residual_vanishes_on_real_prefix (r : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix (r + 2) U) (Lambda : ℝ)
    (v : CoordinateCovariantJets.Slots r → Index) :
    originalEvaluation U (Lambda : ℂ)
      (FormalOriginalPolynomialMetric.originJetResidualPolynomial r v) = 0 := by
  rw [FormalOriginalPolynomialMetric.evaluate_originJetResidualPolynomial,
    candidate_origin_jet_on_real_prefix r U hU Lambda v, sub_self]

end ProjectiveTwistorEinsteinGerms.OriginalFiniteNormalTaylor
