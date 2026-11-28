module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalNormalRealization
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalGermUniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra

/-!
# Pointwise analytic marked-normal Einstein realization and formal candidate identification

This module closes the pointwise analytic-formal connection for Proposition 4.1
and Proposition A.4 on the entire original weighted `Record R` carrier:

* From only `0 < R`, `0 ≤ M`, and `X₀ : Record R` with `‖X₀‖ ≤ M`, construct the
  Cartan chart `C` and marked geodesic-normal chart `N` using
  `OriginalHorizontalNormalRealization.exists_original_normal_record`, retaining
  positive pointwise slice, forward, and inverse balls, `normalMetric N 0 = metric`,
  first derivative zero at the origin, analytic Einstein equation, and the entire
  decoded original record.
* Derive actual-object native-completion and `sourceProjection` bridges identifying
  `normalTensorFamily N`, `normalRaw N`,
  `actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point)`,
  `framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0`,
  and `candidateFamily U Λ`.
* Show exact equality of `ActualMarkedMetricTaylor.matrixTaylor (normalMetric N) N.metric_analytic`
  with `FormalPrescribedMetric.candidateMetric U Λ` at all orders (with
  `U = freeFields (toFamily R X₀)` and `Λ = scalarField (toFamily R X₀)`), together
  with actual inverse, Levi-Civita, raised and lowered curvature, Ricci, and all
  ordered curvature-jet Taylor series and exact finite-prefix evaluations via
  `finiteOriginalPolynomial` / `prefixEvaluationOver` at `polynomialPrefixBound`.
* Connect this constructed realization to actual analytic marked-normal germ
  uniqueness (`OriginalNormalGermUniqueness` / `ActualTaylorGerm`), local analytic
  marked isometry germs, and formal-only base change over arbitrary commutative
  complex coefficient algebras via `FormalOriginalCoefficientAlgebra`.

Scope boundary: uniform bounded-family radii and the general analytic-to-factorial
converse remain separate gates; no uniform-family or quotient candidate is imported.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalAnalyticFormalRealization

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalFlowPolynomialEvaluation OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain OriginalHorizontalFrameEinstein
open OriginalHorizontalTensorAnchor OriginalHorizontalFreeRecord
open OriginalHorizontalNormalCoordinates OriginalHorizontalNormalRealization
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualPointMarkedScalarProjection ActualPointMarkedNativeCommutator
open ActualMarkedMetricTaylor (matrixTaylor)
open FormalNormalMetric FormalOrderedCovariantJets FormalOriginalCompletedCurvature
open FormalPrescribedMetric FormalOriginalPolynomialMetric FormalOriginalPolynomialPrefix
open FormalMetricNaturality FormalOriginalCoefficientAlgebra
open scoped Topology BigOperators Matrix

section Bridges

theorem evaluation_cosmological_eq_scalarField (R : ℝ) (X₀ : Record R) :
    evaluation R X₀ FiniteCurvature.cosmologicalVariable =
      scalarField (toFamily R X₀) :=
  evaluation_Lambda R X₀

theorem completedC_eq_evaluation_polynomialTensor (R : ℝ) (X₀ : Record R)
    (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    completedC (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) r v =
      evaluation R X₀ (polynomialTensor r v) :=
  rfl

theorem normalTensorFamily_eq_actualFamily {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    normalTensorFamily N =
      actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point) := by
  funext r
  apply TensorCurvature.components_injective r
  unfold normalTensorFamily actualFamily
  rw [TensorCurvature.components_tensor, TensorCurvature.components_tensor]
  funext v a b c d
  have h4 : FormalFourSlotTransform.four a b c d = ![a, b, c, d] := by
    funext k
    fin_cases k <;> rfl
  change riemannJet (normalMetric N) r 0
      (Sum.elim v (FormalFourSlotTransform.four a b c d)) =
    FrameContraction.transform (fun i => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ)))
      (riemannJet (normalMetric N) r 0) (Sum.elim v ![a, b, c, d])
  rw [h4]
  change riemannJet (normalMetric N) r 0 (Sum.elim v ![a, b, c, d]) =
    FrameContraction.transform (fun i => Pi.single i (1 : ℂ))
      (riemannJet (normalMetric N) r 0) (Sum.elim v ![a, b, c, d])
  exact (FrameContraction.transform_identity
    (riemannJet (normalMetric N) r 0) (Sum.elim v ![a, b, c, d])).symm

theorem normalRaw_eq_framedFamily {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    normalRaw N =
      framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0 :=
  congrArg TensorCurvature.rawOfFamily (normalTensorFamily_eq_actualFamily N)

theorem normalTensorFamily_eq_candidate_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    normalTensorFamily N =
      FiniteCurvature.candidateFamily
        (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) := by
  funext r
  apply TensorCurvature.components_injective r
  unfold normalTensorFamily FiniteCurvature.candidateFamily
  rw [TensorCurvature.components_tensor, TensorCurvature.components_tensor]
  funext v a b c d
  rw [hRecord r (Sum.elim v (FormalFourSlotTransform.four a b c d))]
  exact congrArg (fun J : HighestCurvature.Jet r => J v a b c d)
    (FiniteCurvature.evaluate_polynomialCandidate
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) r)

theorem normalRaw_eq_candidateRaw_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    normalRaw N =
      FiniteCurvature.candidateRaw
        (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) :=
  congrArg TensorCurvature.rawOfFamily (normalTensorFamily_eq_candidate_of_record N hRecord)

theorem normal_native_all_orders_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    (∀ n : ℕ, TensorCurvature.NativeAtOrder n (scalarField (toFamily R X₀))
      (normalTensorFamily N)) ∧
    ∀ n : ℕ, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀)) (normalRaw N) =
      freeFields (toFamily R X₀) n := by
  rw [normalTensorFamily_eq_candidate_of_record N hRecord,
    normalRaw_eq_candidateRaw_of_record N hRecord]
  exact ActualOriginalCompletionExistenceUniqueness.candidate_all_orders
    (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))

theorem normal_framed_sourceProjection_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (n : ℕ) :
    FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
        (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0) =
      freeFields (toFamily R X₀) n := by
  rw [← normalRaw_eq_framedFamily N]
  exact (normal_native_all_orders_of_record N hRecord).2 n

theorem normal_nativeFiniteCompletion_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (K : ℕ) :
    TensorCurvature.NativeFiniteCompletion K (scalarField (toFamily R X₀))
      (normalTensorFamily N) := by
  intro n _hn
  exact (normal_native_all_orders_of_record N hRecord).1 n

theorem normal_actualFamily_nativeFiniteCompletion_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (K : ℕ) :
    TensorCurvature.NativeFiniteCompletion K (scalarField (toFamily R X₀))
      (actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point)) := by
  rw [← normalTensorFamily_eq_actualFamily N]
  exact normal_nativeFiniteCompletion_of_record N hRecord K

theorem normal_raw_finiteCompletion_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (K : ℕ) :
    OrderedCurvature.FiniteCompletion K (scalarField (toFamily R X₀)) (normalRaw N) :=
  (TensorCurvature.nativeFinite_iff_raw (normalTensorFamily N) K
    (scalarField (toFamily R X₀))).mp (normal_nativeFiniteCompletion_of_record N hRecord K)

theorem normal_framed_finiteCompletion_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (K : ℕ) :
    OrderedCurvature.FiniteCompletion K (scalarField (toFamily R X₀))
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0) := by
  rw [← normalRaw_eq_framedFamily N]
  exact normal_raw_finiteCompletion_of_record N hRecord K

theorem normalLambda_eq_scalarField_of_domain {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r) :
    normalLambda N = scalarField (toFamily R X₀) := by
  have hz : (0 : Point) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hEin0 := (hDom 0 hz).2.2.2.2.2.2.1 (0, 0) (1, 1)
  have hMark0 : normalMetric N 0 = FixedTangent.metric := N.metric_mark
  have hMetric0011 : FixedTangent.metric (0, 0) (1, 1) = (1 : ℂ) := by
    norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
  unfold normalLambda
  rw [hEin0, hMark0, hMetric0011, mul_one, evaluation_Lambda R X₀]

theorem normal_einstein_germ_of_domain {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      WaveMetricGeometry.ricci (normalMetric N)
          (ordinaryMetricInverse (normalMetric N)) x b c =
        scalarField (toFamily R X₀) * normalMetric N x b c := by
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hr] with x hx
  intro b c
  have hEx := (hDom x hx).2.2.2.2.2.2.1 b c
  exact hEx.trans (congrArg (fun z : ℂ => z * normalMetric N x b c) (evaluation_Lambda R X₀))

theorem normal_actualFamily_nativeFiniteCompletion_of_domain {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r) (K : ℕ) :
    TensorCurvature.NativeFiniteCompletion K (scalarField (toFamily R X₀))
      (actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point)) := by
  have hGram :
      (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
        normalMetric N 0 *
        ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) =
      FixedTangent.metric := by
    have hId : ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 :=
      LinearMap.toMatrix'_id
    rw [hId, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact N.metric_mark
  exact ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
    (normalMetric N) 0 (LinearEquiv.refl ℂ Point) (scalarField (toFamily R X₀))
    N.metric_analytic (Eventually.of_forall (normal_metric_symmetric N))
    (normal_einstein_germ_of_domain N hr hDom) hGram K

end Bridges

section TaylorIdentification

theorem normalTaylor_hasCompletedCurvature_of_record {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    HasCompletedCurvature
      (matrixTaylor (normalMetric N) N.metric_analytic)
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) := by
  intro n v
  have ht := ActualMetricTaylorCurvature.taylor_riemannJet (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N)) n v
  have hc := (congrArg MvPowerSeries.constantCoeff ht).symm.trans
    ((ActualSpinTaylor.taylor_value _ (analyticAt_riemannJet (normalMetric N) 0
      N.metric_analytic (normal_metric_det_ne_zero N) n v)).trans (hRecord n v))
  exact hc.trans (completedC_eq_evaluation_polynomialTensor R X₀ n v).symm

theorem normal_matrixTaylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    matrixTaylor (normalMetric N) N.metric_analytic =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) :=
  (candidate_eq_realization (matrixTaylor (normalMetric N) N.metric_analytic)
    N.marked_taylor N.geodesic_taylor
    (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
    (normalTaylor_hasCompletedCurvature_of_record N hRecord)).symm

theorem normal_matrixTaylor_einstein {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (b c : Index) :
    FormalParallelRicci.ricci (matrixTaylor (normalMetric N) N.metric_analytic) b c =
      MvPowerSeries.C (scalarField (toFamily R X₀)) *
        matrixTaylor (normalMetric N) N.metric_analytic b c := by
  rw [normal_matrixTaylor_eq_candidate N hRecord]
  exact OriginalFormalEinstein.candidate_Einstein
    (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) b c

theorem normal_matrixTaylor_isGaussNormal {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    GaussNormal (matrixTaylor (normalMetric N) N.metric_analytic) := by
  rw [normal_matrixTaylor_eq_candidate N hRecord]
  exact FormalOriginalJacobiGauss.candidate_isGaussNormal
    (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))

theorem normal_matrixTaylor_isPrescribedMarkedNormalEinstein {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    IsPrescribedMarkedNormalEinstein
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
      (matrixTaylor (normalMetric N) N.metric_analytic) := by
  rw [normal_matrixTaylor_eq_candidate N hRecord]
  exact candidate_isPrescribedMarkedNormalEinstein
    (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))

theorem normal_matrixTaylor_eq_prescribedPacket {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    matrixTaylor (normalMetric N) N.metric_analytic =
      (prescribedNormalMetricPacket
        (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))).metric :=
  (normal_matrixTaylor_eq_candidate N hRecord).trans
    (prescribedNormalMetricPacket_metric
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))).symm

theorem normal_inverse_matrixTaylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) =
      inverse (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) :=
  (ActualMarkedMetricTaylor.matrixTaylor_inverse (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N)).trans
    (congrArg inverse (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_inverse_entry_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (i j : Index) :
    ActualSpinTaylor.taylor (fun x => ordinaryMetricInverse (normalMetric N) x i j)
        (AnalyticMatrixInverse.analyticAt_inverse_component (normalMetric N) N.metric_analytic
          (normal_metric_det_ne_zero N) i j) =
      inverse (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) i j :=
  (ActualMetricTaylorCurvature.taylor_inverse_entry (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) i j).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ => inverse M i j)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_flattened_analytic {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) (i j : Index) :
    AnalyticAt ℂ (fun y : ActualFiniteTaylor.Point 4 =>
      normalMetric N (ActualSpinTaylor.coordinates.symm y) i j) 0 :=
  ActualSpinTaylor.analytic_flatten _ (N.metric_analytic i j)

theorem normal_flattened_det_ne_zero {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    ((fun y : ActualFiniteTaylor.Point 4 =>
      normalMetric N (ActualSpinTaylor.coordinates.symm y)) 0).det ≠ 0 := by
  change (normalMetric N (ActualSpinTaylor.coordinates.symm 0)).det ≠ 0
  rw [map_zero]
  exact normal_metric_det_ne_zero N

theorem normal_flattened_inverse_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    ActualTaylorMatrixInverse.matrixTaylor
        (fun y : ActualFiniteTaylor.Point 4 =>
          (normalMetric N (ActualSpinTaylor.coordinates.symm y))⁻¹)
        (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _
          (normal_flattened_analytic N) (normal_flattened_det_ne_zero N) i j) =
      (ActualTaylorMatrixInverse.matrixTaylor
        (fun y : ActualFiniteTaylor.Point 4 =>
          normalMetric N (ActualSpinTaylor.coordinates.symm y))
        (normal_flattened_analytic N))⁻¹ ∧
    (MvPowerSeries.renameEquiv ℂ ActualSpinTaylor.indexEquiv.symm).toRingHom.mapMatrix
        (ActualTaylorMatrixInverse.matrixTaylor
          (fun y : ActualFiniteTaylor.Point 4 =>
            (normalMetric N (ActualSpinTaylor.coordinates.symm y))⁻¹)
          (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _
            (normal_flattened_analytic N) (normal_flattened_det_ne_zero N) i j)) =
      inverse (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) := by
  refine ⟨ActualTaylorMatrixInverse.matrixTaylor_inverse _
    (normal_flattened_analytic N) (normal_flattened_det_ne_zero N), ?_⟩
  have hMap :
      (MvPowerSeries.renameEquiv ℂ ActualSpinTaylor.indexEquiv.symm).toRingHom.mapMatrix
          (ActualTaylorMatrixInverse.matrixTaylor
            (fun y : ActualFiniteTaylor.Point 4 =>
              (normalMetric N (ActualSpinTaylor.coordinates.symm y))⁻¹)
            (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _
              (normal_flattened_analytic N) (normal_flattened_det_ne_zero N) i j)) =
        matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) := by
    funext i j
    rfl
  exact hMap.trans (normal_inverse_matrixTaylor_eq_candidate N hRecord)

theorem normal_christoffelLower_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (b c n : Index) :
    ActualSpinTaylor.taylor
        (fun x => CoordinateCurvature.lowerConnection (metricFirst (normalMetric N) x) b c n)
        (ActualMetricTaylorCurvature.analytic_lower (normalMetric N) N.metric_analytic b c n) =
      christoffelLower
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) n b c :=
  (ActualMetricTaylorCurvature.taylor_lower (normalMetric N) N.metric_analytic
    (Eventually.of_forall (normal_metric_symmetric N)) b c n).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ => christoffelLower M n b c)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_connection_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (b c m : Index) :
    ActualSpinTaylor.taylor
        (fun x => connection (normalMetric N) (ordinaryMetricInverse (normalMetric N)) x b c m)
        (analyticAt_connection (normalMetric N) 0 N.metric_analytic
          (normal_metric_det_ne_zero N) b c m) =
      christoffel
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) m b c :=
  (ActualMetricTaylorCurvature.taylor_connection (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N)) b c m).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ => christoffel M m b c)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_raisedCurvature_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (a b c m : Index) :
    ActualSpinTaylor.taylor
        (fun x => raisedCurvature (normalMetric N) (ordinaryMetricInverse (normalMetric N)) x a b c m)
        (ActualMetricTaylorCurvature.analytic_raised (normalMetric N) N.metric_analytic
          (normal_metric_det_ne_zero N) a b c m) =
      FormalMetricCurvature.curvature
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) a b c m :=
  (ActualMetricTaylorCurvature.taylor_raised (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N))
    a b c m).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ => FormalMetricCurvature.curvature M a b c m)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_curvature_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (a b c d : Index) :
    ActualSpinTaylor.taylor
        (fun x => curvature (normalMetric N) (ordinaryMetricInverse (normalMetric N)) x a b c d)
        (analyticAt_curvature (normalMetric N) 0 N.metric_analytic
          (normal_metric_det_ne_zero N) a b c d) =
      ∑ m : Index,
        candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) d m *
          FormalMetricCurvature.curvature
            (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)))
            a b c m :=
  (ActualMetricTaylorCurvature.taylor_curvature (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N))
    a b c d).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ =>
      ∑ m : Index, M d m * FormalMetricCurvature.curvature M a b c m)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_riemannJet_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) :
    ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
        (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
          (normal_metric_det_ne_zero N) n v) =
      curvatureJet
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) n v :=
  (ActualMetricTaylorCurvature.taylor_riemannJet (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N)) n v).trans
    (congrArg (fun M : FormalNormalMetric.Metric ℂ => curvatureJet M n v)
      (normal_matrixTaylor_eq_candidate N hRecord))

theorem normal_fullCurvature_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (v : CoordinateCovariantJets.Slots 0 → Index) :
    ActualSpinTaylor.taylor (fun x => riemannField (normalMetric N) x v)
        (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
          (normal_metric_det_ne_zero N) 0 v) =
      fullCurvature
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) v :=
  normal_riemannJet_taylor_eq_candidate N hRecord 0 v

theorem normal_ricci_analyticAt_of_domain {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r) (b c : Index) :
    AnalyticAt ℂ (fun x =>
      WaveMetricGeometry.ricci (normalMetric N) (fun y => (normalMetric N y)⁻¹) x b c) 0 := by
  have hEin := normal_einstein_germ_of_domain N hr hDom
  have hProd : AnalyticAt ℂ (fun x =>
      scalarField (toFamily R X₀) * normalMetric N x b c) 0 :=
    analyticAt_const.fun_mul (N.metric_analytic b c)
  exact hProd.congr (hEin.mono (fun _ hx => (hx b c).symm))

theorem normal_ricci_taylor_eq_candidate {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (b c : Index) :
    ActualSpinTaylor.taylor
        (fun x => WaveMetricGeometry.ricci (normalMetric N)
          (fun y => (normalMetric N y)⁻¹) x b c)
        (normal_ricci_analyticAt_of_domain N hr hDom b c) =
      FormalParallelRicci.ricci
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) b c := by
  let Λ : ℂ := scalarField (toFamily R X₀)
  have hEin := normal_einstein_germ_of_domain N hr hDom
  have hProd : AnalyticAt ℂ ((fun _ : Point => Λ) * fun x => normalMetric N x b c) 0 :=
    analyticAt_const.mul (N.metric_analytic b c)
  calc
    ActualSpinTaylor.taylor
        (fun x => WaveMetricGeometry.ricci (normalMetric N)
          (fun y => (normalMetric N y)⁻¹) x b c)
        (normal_ricci_analyticAt_of_domain N hr hDom b c)
      = ActualSpinTaylor.taylor
          ((fun _ : Point => Λ) * fun x => normalMetric N x b c) hProd :=
        ActualSpinTaylor.taylor_germ_eq _ _
          (normal_ricci_analyticAt_of_domain N hr hDom b c) hProd
          (hEin.mono (fun _ hx => hx b c))
    _ = ActualSpinTaylor.taylor (fun _ : Point => Λ) analyticAt_const *
          ActualSpinTaylor.taylor (fun x => normalMetric N x b c) (N.metric_analytic b c) :=
        ActualSpinTaylor.taylor_mul (fun _ : Point => Λ) (fun x => normalMetric N x b c)
          analyticAt_const (N.metric_analytic b c)
    _ = MvPowerSeries.C Λ *
          candidateMetric (freeFields (toFamily R X₀)) Λ b c := by
        rw [ActualSpinTaylor.taylor_constant]
        exact congrArg (fun z => MvPowerSeries.C Λ * z)
          (congrArg (fun M : FormalNormalMetric.Metric ℂ => M b c)
            (normal_matrixTaylor_eq_candidate N hRecord))
    _ = FormalParallelRicci.ricci
          (candidateMetric (freeFields (toFamily R X₀)) Λ) b c :=
        (OriginalFormalEinstein.candidate_Einstein (freeFields (toFamily R X₀)) Λ b c).symm

end TaylorIdentification

section FinitePrefixAndFormalBaseChange

theorem normal_metric_coeff_prefix {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (d : Index →₀ ℕ) (i j : Index) :
    MvPowerSeries.coeff d (matrixTaylor (normalMetric N) N.metric_analytic i j) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) := by
  rw [normal_matrixTaylor_eq_candidate N hRecord, finite_metric_coefficient_evaluates]

theorem normal_inverse_coeff_prefix {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (d : Index →₀ ℕ) (i j : Index) :
    MvPowerSeries.coeff d
        (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) i j) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) := by
  rw [normal_inverse_matrixTaylor_eq_candidate N hRecord, finite_inverse_coefficient_evaluates]

theorem normal_curvatureJet_coeff_prefix {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d
        (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
          (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
            (normal_metric_det_ne_zero N) n v)) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v))) := by
  rw [normal_riemannJet_taylor_eq_candidate N hRecord n v,
    finite_curvatureJet_coefficient_evaluates]

/-- Formal-only coefficient-algebra base change of the actual normal Taylor
metric, its inverse, every ordered curvature jet, and all finite-prefix
coefficients to any commutative complex coefficient algebra `S` along `φ : ℂ →ₐ[ℂ] S`.
No analytic metric over `S` is invented. -/
theorem normal_formal_base_change_from_complex {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    {S : Type*} [CommRing S] [Algebra ℂ S] (φ : ℂ →ₐ[ℂ] S) :
    let U := freeFields (toFamily R X₀)
    let Λ := scalarField (toFamily R X₀)
    mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic) =
      candidateMetric (mapFreeLists φ U) (φ Λ) ∧
    mapMetric φ (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N)) =
      inverse (candidateMetric (mapFreeLists φ U) (φ Λ)) ∧
    (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index),
      mapSeries φ (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
          (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
            (normal_metric_det_ne_zero N) n v)) =
        curvatureJet (candidateMetric (mapFreeLists φ U) (φ Λ)) n v) ∧
    IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ)
      (mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic)) ∧
    (∀ h : FormalNormalMetric.Metric S,
      IsMarkedMetric h → GeodesicNormal h →
        HasCompletedCurvature h (mapFreeLists φ U) (φ Λ) →
        mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic) = h) ∧
    (∀ (d : Index →₀ ℕ) (i j : Index),
      φ (MvPowerSeries.coeff d (matrixTaylor (normalMetric N) N.metric_analytic i j)) =
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
          (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
          (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j)))) ∧
    (∀ (d : Index →₀ ℕ) (i j : Index),
      φ (MvPowerSeries.coeff d
          (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) i j)) =
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
          (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
          (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j)))) ∧
    (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) (d : Index →₀ ℕ),
      φ (MvPowerSeries.coeff d
          (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
            (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
              (normal_metric_det_ne_zero N) n v))) =
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
          (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
          (finiteOriginalPolynomial
            (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))) := by
  let U := freeFields (toFamily R X₀)
  let Λ := scalarField (toFamily R X₀)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normal_matrixTaylor_eq_candidate N hRecord, mapMetric_candidateMetric]
  · rw [normal_inverse_matrixTaylor_eq_candidate N hRecord, mapMetric_candidateInverse]
  · intro n v
    rw [normal_riemannJet_taylor_eq_candidate N hRecord n v, mapSeries_candidateCurvatureJet]
  · rw [normal_matrixTaylor_eq_candidate N hRecord]
    exact mapMetric_preserves_prescribedMarkedNormalEinstein φ U Λ (candidateMetric U Λ)
      (candidate_isPrescribedMarkedNormalEinstein U Λ)
  · intro h hhM hhG hhC
    have hhE := (prescribedMarkedNormal_einstein_and_eq_candidate
      (mapFreeLists φ U) (φ Λ) h hhM hhG hhC).1
    exact mapMetric_eq_target_solution φ U Λ
      (matrixTaylor (normalMetric N) N.metric_analytic)
      (normal_matrixTaylor_isPrescribedMarkedNormalEinstein N hRecord)
      h ⟨hhM, hhG, hhC, hhE⟩
  · intro d i j
    rw [normal_matrixTaylor_eq_candidate N hRecord, finite_metric_coefficient_map]
  · intro d i j
    rw [normal_inverse_matrixTaylor_eq_candidate N hRecord, finite_inverse_coefficient_map]
  · intro n v d
    rw [normal_riemannJet_taylor_eq_candidate N hRecord n v, finite_curvatureJet_coefficient_map]

/-- Formal-only specialization from any commutative complex parameter algebra `S`
(e.g. a nilpotent amplitude jet ring) back to the actual analytic Taylor metric
over `ℂ` along a specialization map `σ : S →ₐ[ℂ] ℂ`. -/
theorem normal_formal_specialization_to_complex {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (σ : S →ₐ[ℂ] ℂ) (US : Spinor.FreeLists S) (ΛS : S)
    (hU : mapFreeLists σ US = freeFields (toFamily R X₀))
    (hΛ : σ ΛS = scalarField (toFamily R X₀))
    (gS : FormalNormalMetric.Metric S)
    (hgM : IsMarkedMetric gS) (hgG : GeodesicNormal gS)
    (hgC : HasCompletedCurvature gS US ΛS) :
    mapMetric σ gS = matrixTaylor (normalMetric N) N.metric_analytic := by
  have hgEq := (prescribedMarkedNormal_einstein_and_eq_candidate US ΛS gS hgM hgG hgC).2
  rw [hgEq, mapMetric_candidateMetric, hU, hΛ, ← normal_matrixTaylor_eq_candidate N hRecord]

/-- Re-exports the accepted formal base-change naturality theorem of
`FormalOriginalCoefficientAlgebra` for arbitrary complex coefficient algebras. -/
theorem formal_general_base_change_naturality
    {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra ℂ A] [Algebra ℂ S] [Algebra ℂ T]
    (φ : A →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] T) (UA : Spinor.FreeLists A) (ΛA : A) :
    (φ.toRingHom.mapMatrix (metricOver A) = metricOver S ∧
      φ.toRingHom.mapMatrix (metricInverseOver A) = metricInverseOver S ∧
      (∀ x : FiniteCurvature.RecordVariable,
        φ (originalAssignment UA ΛA x) = originalAssignment (mapFreeLists φ UA) (φ ΛA) x) ∧
      (∀ p : FiniteCurvature.RecordPolynomial,
        φ (originalEvaluation UA ΛA p) = originalEvaluation (mapFreeLists φ UA) (φ ΛA) p) ∧
      (∀ (r : ℕ) (v : FormalOrderedTensorSlots.Slots r → Index),
        φ (completedC UA ΛA r v) = completedC (mapFreeLists φ UA) (φ ΛA) r v) ∧
      FormalJacobiReadoutNaturality.mapTimeMatrix φ (completedOperator UA ΛA) =
        completedOperator (mapFreeLists φ UA) (φ ΛA)) ∧
    (mapMetric φ (candidateMetric UA ΛA) = candidateMetric (mapFreeLists φ UA) (φ ΛA) ∧
      mapMetric φ (inverse (candidateMetric UA ΛA)) =
        inverse (candidateMetric (mapFreeLists φ UA) (φ ΛA)) ∧
      (∀ i j k : Index,
        mapSeries φ (christoffelLower (candidateMetric UA ΛA) i j k) =
          christoffelLower (candidateMetric (mapFreeLists φ UA) (φ ΛA)) i j k) ∧
      (∀ i j k : Index,
        mapSeries φ (christoffel (candidateMetric UA ΛA) i j k) =
          christoffel (candidateMetric (mapFreeLists φ UA) (φ ΛA)) i j k) ∧
      (∀ a b c e : Index,
        mapSeries φ (FormalMetricCurvature.curvature (candidateMetric UA ΛA) a b c e) =
          FormalMetricCurvature.curvature (candidateMetric (mapFreeLists φ UA) (φ ΛA)) a b c e) ∧
      (∀ v : FormalOrderedTensorSlots.Slots 0 → Index,
        mapSeries φ (fullCurvature (candidateMetric UA ΛA) v) =
          fullCurvature (candidateMetric (mapFreeLists φ UA) (φ ΛA)) v) ∧
      (∀ (r : ℕ) (v : FormalOrderedTensorSlots.Slots r → Index),
        mapSeries φ (curvatureJet (candidateMetric UA ΛA) r v) =
          curvatureJet (candidateMetric (mapFreeLists φ UA) (φ ΛA)) r v) ∧
      (∀ b c : Index,
        mapSeries φ (FormalParallelRicci.ricci (candidateMetric UA ΛA) b c) =
          FormalParallelRicci.ricci (candidateMetric (mapFreeLists φ UA) (φ ΛA)) b c) ∧
      (∀ i : Index,
        mapSeries φ (quadraticContract (christoffel (candidateMetric UA ΛA) i)) =
          quadraticContract (christoffel (candidateMetric (mapFreeLists φ UA) (φ ΛA)) i))) ∧
    (IsPrescribedMarkedNormalEinstein (mapFreeLists φ UA) (φ ΛA)
        (mapMetric φ (candidateMetric UA ΛA)) ∧
      GaussNormal (mapMetric φ (candidateMetric UA ΛA)) ∧
      (∀ g : FormalNormalMetric.Metric A,
        IsMarkedMetric g → GeodesicNormal g → HasCompletedCurvature g UA ΛA →
        (∀ b c : Index,
          FormalParallelRicci.ricci g b c = MvPowerSeries.C ΛA * g b c) ∧
        g = candidateMetric UA ΛA ∧
        IsPrescribedMarkedNormalEinstein (mapFreeLists φ UA) (φ ΛA) (mapMetric φ g) ∧
        ∀ h : FormalNormalMetric.Metric S,
          IsMarkedMetric h → GeodesicNormal h →
          HasCompletedCurvature h (mapFreeLists φ UA) (φ ΛA) → mapMetric φ g = h)) ∧
    (mapFreeLists (AlgHom.id ℂ A) UA = UA ∧
      mapMetric (AlgHom.id ℂ A) (candidateMetric UA ΛA) = candidateMetric UA ΛA ∧
      mapFreeLists (ψ.comp φ) UA = mapFreeLists ψ (mapFreeLists φ UA) ∧
      mapMetric ψ (mapMetric φ (candidateMetric UA ΛA)) =
        candidateMetric (mapFreeLists (ψ.comp φ) UA) ((ψ.comp φ) ΛA)) ∧
    ((∀ (d : Index →₀ ℕ) (i j : Index),
        φ (MvPowerSeries.coeff d (candidateMetric UA ΛA i j)) =
          prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) ∧
        prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) =
          MvPowerSeries.coeff d (mapMetric φ (candidateMetric UA ΛA) i j)) ∧
      (∀ (d : Index →₀ ℕ) (i j : Index),
        φ (MvPowerSeries.coeff d (inverse (candidateMetric UA ΛA) i j)) =
          prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) ∧
        prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
          MvPowerSeries.coeff d (mapMetric φ (inverse (candidateMetric UA ΛA)) i j)) ∧
      (∀ (r : ℕ) (v : FormalOrderedTensorSlots.Slots r → Index) (d : Index →₀ ℕ),
        φ (MvPowerSeries.coeff d (curvatureJet (candidateMetric UA ΛA) r v)) =
          prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
            (finiteOriginalPolynomial
              (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) ∧
        prefixEvaluationOver (mapFreeLists φ UA) (φ ΛA)
            (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
            (finiteOriginalPolynomial
              (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
          MvPowerSeries.coeff d (mapSeries φ (curvatureJet (candidateMetric UA ΛA) r v)))) :=
  proposition_4_1_and_A_4_formal_coefficient_algebra_naturality φ ψ UA ΛA

end FinitePrefixAndFormalBaseChange

section AnalyticGermUniquenessAndIsometry

theorem normal_germ_eq_of_prescribed_free_lists {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (h : MetricField)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0h : h 0 = FixedTangent.metric)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c =
        scalarField (toFamily R X₀) * h x b c)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hUh : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) =
      freeFields (toFamily R X₀) n) :
    normalMetric N =ᶠ[𝓝 0] h ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Metric.ball (0 : Point) δ, normalMetric N x = h x) ∧
    matrixTaylor h hh =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) ∧
    matrixTaylor h hh = matrixTaylor (normalMetric N) N.metric_analytic := by
  let U := freeFields (toFamily R X₀)
  let Λ := scalarField (toFamily R X₀)
  have hGerm : normalMetric N =ᶠ[𝓝 0] h :=
    OriginalNormalGermUniqueness.germ_eq_of_prescribed_free_lists (normalMetric N) h U Λ
      N.metric_analytic hh (Eventually.of_forall (normal_metric_symmetric N)) hsh
      N.metric_mark h0h (normal_einstein_germ_of_domain N hr hDom) hEh N.radial hRh
      (normal_framed_sourceProjection_of_record N hRecord) hUh
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hGerm
  let δ := min δ₀ r
  have hδ : 0 < δ := lt_min hδ₀ hr
  have hδr : δ ≤ r := min_le_right δ₀ r
  have hδball : ∀ x ∈ Metric.ball (0 : Point) δ, normalMetric N x = h x := fun x hx =>
    hball (Metric.ball_subset_ball (min_le_left δ₀ r) hx)
  have hTaylorEq : matrixTaylor h hh = matrixTaylor (normalMetric N) N.metric_analytic :=
    ActualMarkedMetricTaylor.matrixTaylor_germ_eq h (normalMetric N) hh N.metric_analytic
      hGerm.symm
  exact ⟨hGerm, ⟨δ, hδ, hδr, hδball⟩,
    hTaylorEq.trans (normal_matrixTaylor_eq_candidate N hRecord), hTaylorEq⟩

theorem normal_germ_eq_of_same_complete_records {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C)
    {ρ r : ℝ} (hr : 0 < r) (hDom : NormalDomain N ρ r)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v))
    (h : MetricField)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0h : h 0 = FixedTangent.metric)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c =
        scalarField (toFamily R X₀) * h x b c)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hSame : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
        (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) =
      FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀)) (normalRaw N)) :
    normalMetric N =ᶠ[𝓝 0] h ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Metric.ball (0 : Point) δ, normalMetric N x = h x) ∧
    matrixTaylor h hh =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) ∧
    matrixTaylor h hh = matrixTaylor (normalMetric N) N.metric_analytic := by
  have hUh : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) =
      freeFields (toFamily R X₀) n := fun n =>
    (hSame n).trans ((normal_native_all_orders_of_record N hRecord).2 n)
  exact normal_germ_eq_of_prescribed_free_lists N hr hDom hRecord h hh hsh h0h hEh hRh hUh

theorem normal_inverse_hasFDerivAt {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    HasFDerivAt N.ψ
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
  have hIdL :
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by
    apply ContinuousLinearMap.ext
    intro v
    change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
    rw [LinearEquiv.coe_toContinuousLinearEquiv']
    rfl
  have hχψ : HasFDerivAt N.χ (ContinuousLinearMap.id ℂ Point) (N.ψ 0) := by
    rw [N.inverse_mark, ← hIdL]
    exact N.derivative
  have hComp : HasFDerivAt (fun x => N.χ (N.ψ x))
      ((ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ N.ψ 0)) 0 :=
    hχψ.comp 0 N.inverse_analytic.differentiableAt.hasFDerivAt
  have hIdComp : (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ N.ψ 0) = fderiv ℂ N.ψ 0 :=
    ContinuousLinearMap.ext (fun _ => rfl)
  have hEq : fderiv ℂ N.ψ 0 =
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [hIdL]
    calc
      fderiv ℂ N.ψ 0 = (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ N.ψ 0) := hIdComp.symm
      _ = fderiv ℂ (fun x => N.χ (N.ψ x)) 0 := hComp.fderiv.symm
      _ = fderiv ℂ (fun x : Point => x) 0 := N.right_inverse.fderiv_eq
      _ = ContinuousLinearMap.id ℂ Point := (hasFDerivAt_id (0 : Point)).fderiv
  rw [← hEq]
  exact N.inverse_analytic.differentiableAt.hasFDerivAt

theorem pullback_comp (χ₁ χ₂ : Point → Point) (g : MetricField) (x : Point)
    (h₁ : DifferentiableAt ℂ χ₁ x) (h₂ : DifferentiableAt ℂ χ₂ (χ₁ x)) :
    ActualNonlinearMetricPullback.pullback (fun y => χ₂ (χ₁ y)) g x =
      ActualNonlinearMetricPullback.pullback χ₁
        (ActualNonlinearMetricPullback.pullback χ₂ g) x := by
  have hfd : fderiv ℂ (fun y => χ₂ (χ₁ y)) x = (fderiv ℂ χ₂ (χ₁ x)).comp (fderiv ℂ χ₁ x) :=
    (h₂.hasFDerivAt.comp x h₁.hasFDerivAt).fderiv
  have hjac : ActualNonlinearMetricPullback.jacobian (fun y => χ₂ (χ₁ y)) x =
      ActualNonlinearMetricPullback.jacobian χ₂ (χ₁ x) *
        ActualNonlinearMetricPullback.jacobian χ₁ x := by
    change LinearMap.toMatrix' (fderiv ℂ (fun y => χ₂ (χ₁ y)) x).toLinearMap =
      LinearMap.toMatrix' (fderiv ℂ χ₂ (χ₁ x)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ χ₁ x).toLinearMap
    rw [hfd]
    exact LinearMap.toMatrix'_comp (fderiv ℂ χ₂ (χ₁ x)).toLinearMap (fderiv ℂ χ₁ x).toLinearMap
  change (ActualNonlinearMetricPullback.jacobian (fun y => χ₂ (χ₁ y)) x).transpose *
      g (χ₂ (χ₁ x)) *
      ActualNonlinearMetricPullback.jacobian (fun y => χ₂ (χ₁ y)) x =
    (ActualNonlinearMetricPullback.jacobian χ₁ x).transpose *
      ((ActualNonlinearMetricPullback.jacobian χ₂ (χ₁ x)).transpose *
        g (χ₂ (χ₁ x)) *
        ActualNonlinearMetricPullback.jacobian χ₂ (χ₁ x)) *
      ActualNonlinearMetricPullback.jacobian χ₁ x
  rw [hjac, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem pullback_eventually_eq_of_id (θ : Point → Point) (g : MetricField)
    (hθ : θ =ᶠ[𝓝 (0 : Point)] (fun y => y)) :
    ActualNonlinearMetricPullback.pullback θ g =ᶠ[𝓝 (0 : Point)] g := by
  filter_upwards [hθ, hθ.eventually_nhds] with x hval0 hx
  have hval : θ x = x := hval0
  have hxeq : θ =ᶠ[𝓝 x] (fun y => y) := hx
  have hfd : fderiv ℂ θ x = ContinuousLinearMap.id ℂ Point :=
    hxeq.fderiv_eq.trans (hasFDerivAt_id x).fderiv
  have hjac : ActualNonlinearMetricPullback.jacobian θ x = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ θ x).toLinearMap = 1
    rw [hfd]
    exact LinearMap.toMatrix'_id
  change (ActualNonlinearMetricPullback.jacobian θ x).transpose * g (θ x) *
      ActualNonlinearMetricPullback.jacobian θ x = g x
  rw [hjac, hval, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem pullback_comp_germ (χ₁ χ₂ : Point → Point) (g : MetricField)
    (hχ₁ : AnalyticAt ℂ χ₁ 0) (hχ₁0 : χ₁ 0 = 0) (hχ₂ : AnalyticAt ℂ χ₂ 0) :
    ActualNonlinearMetricPullback.pullback (fun y => χ₂ (χ₁ y)) g =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback χ₁
        (ActualNonlinearMetricPullback.pullback χ₂ g) := by
  have hT : Tendsto χ₁ (𝓝 (0 : Point)) (𝓝 0) := by
    have hT0 : Tendsto χ₁ (𝓝 (0 : Point)) (𝓝 (χ₁ 0)) := hχ₁.continuousAt.tendsto
    rw [hχ₁0] at hT0
    exact hT0
  filter_upwards [hχ₁.eventually_analyticAt, hT.eventually hχ₂.eventually_analyticAt]
    with x h₁x h₂x
  exact pullback_comp χ₁ χ₂ g x h₁x.differentiableAt h₂x.differentiableAt

theorem pullback_congr_germ (χ : Point → Point) (g₁ g₂ : MetricField)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = 0) (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    ActualNonlinearMetricPullback.pullback χ g₁ =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback χ g₂ := by
  have hT : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by
    have hT0 : Tendsto χ (𝓝 (0 : Point)) (𝓝 (χ 0)) := hχ.continuousAt.tendsto
    rw [hχ0] at hT0
    exact hT0
  filter_upwards [hT.eventually hg] with x hx
  change (ActualNonlinearMetricPullback.jacobian χ x).transpose * g₁ (χ x) *
      ActualNonlinearMetricPullback.jacobian χ x =
    (ActualNonlinearMetricPullback.jacobian χ x).transpose * g₂ (χ x) *
      ActualNonlinearMetricPullback.jacobian χ x
  rw [hx]

theorem normal_chart_inverse_isometry_germ {A R M : ℝ} {X₀ : Record R}
    {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    ActualNonlinearMetricPullback.pullback N.ψ (normalMetric N) =ᶠ[𝓝 (0 : Point)]
      actualMetric C := by
  have h1 : ActualNonlinearMetricPullback.pullback N.ψ
      (ActualNonlinearMetricPullback.pullback N.χ (actualMetric C)) =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback (fun y => N.χ (N.ψ y)) (actualMetric C) :=
    (pullback_comp_germ N.ψ N.χ (actualMetric C)
      N.inverse_analytic N.inverse_mark N.analytic).symm
  have h2 : ActualNonlinearMetricPullback.pullback (fun y => N.χ (N.ψ y)) (actualMetric C) =ᶠ[𝓝 (0 : Point)]
      actualMetric C :=
    pullback_eventually_eq_of_id (fun y => N.χ (N.ψ y)) (actualMetric C) N.right_inverse
  exact h1.trans h2

private theorem comp_eventually_id_of_inverses (χ₁ ψ₁ χ₂ ψ₂ : Point → Point)
    (hψ₁ : AnalyticAt ℂ ψ₁ 0) (hψ₁0 : ψ₁ 0 = 0)
    (hL₂ : (fun x => ψ₂ (χ₂ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x))
    (hR₁ : (fun x => χ₁ (ψ₁ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    (fun x => χ₁ (ψ₂ (χ₂ (ψ₁ x)))) =ᶠ[𝓝 (0 : Point)] (fun x => x) := by
  have hTψ₁ : Tendsto ψ₁ (𝓝 (0 : Point)) (𝓝 0) := by
    have hT0 : Tendsto ψ₁ (𝓝 (0 : Point)) (𝓝 (ψ₁ 0)) := hψ₁.continuousAt.tendsto
    rw [hψ₁0] at hT0
    exact hT0
  filter_upwards [hTψ₁.eventually hL₂, hR₁] with x h2 h1
  rw [h2, h1]

/-- Any two pointwise Cartan-normal realizations whose original decoded records
agree have identical normal-coordinate metric germs, identical formal Taylor
series (`candidateMetric U Λ`), and an explicit local analytic marked isometry
germ intertwining their constructed Cartan metrics `actualMetric C₁` and
`actualMetric C₂`. -/
theorem proposition_4_1_realization_isometry_uniqueness
    (R₁ M₁ : ℝ) (hR₁ : 0 < R₁) (hM₁ : 0 ≤ M₁) (X₁ : Record R₁) (hX₁ : ‖X₁‖ ≤ M₁)
    (R₂ M₂ : ℝ) (hR₂ : 0 < R₂) (hM₂ : 0 ≤ M₂) (X₂ : Record R₂) (hX₂ : ‖X₂‖ ≤ M₂)
    (hSame : toFamily R₁ X₁ = toFamily R₂ X₂) :
    ∃ (C₁ : Chart horizontalBudget R₁ M₁ (fun i : Fin 10 => i) X₁)
      (N₁ : NormalChart C₁)
      (C₂ : Chart horizontalBudget R₂ M₂ (fun i : Fin 10 => i) X₂)
      (N₂ : NormalChart C₂),
      Constructed C₁ ∧ HasCoframe C₁ ∧ Constructed C₂ ∧ HasCoframe C₂ ∧
      normalMetric N₁ =ᶠ[𝓝 0] normalMetric N₂ ∧
      matrixTaylor (normalMetric N₁) N₁.metric_analytic =
        matrixTaylor (normalMetric N₂) N₂.metric_analytic ∧
      let φ : Point → Point := fun y => N₂.χ (N₁.ψ y)
      let τ : Point → Point := fun y => N₁.χ (N₂.ψ y)
      AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ τ 0 ∧ φ 0 = 0 ∧ τ 0 = 0 ∧
      HasFDerivAt φ (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
      HasFDerivAt τ (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
      (fun x => τ (φ x)) =ᶠ[𝓝 0] (fun x => x) ∧
      (fun x => φ (τ x)) =ᶠ[𝓝 0] (fun x => x) ∧
      ActualNonlinearMetricPullback.pullback φ (actualMetric C₂) =ᶠ[𝓝 0] actualMetric C₁ ∧
      ActualNonlinearMetricPullback.pullback τ (actualMetric C₁) =ᶠ[𝓝 0] actualMetric C₂ := by
  obtain ⟨C₁, hC₁, hco₁, N₁, ρ₁, _hρ₁, _hρ₁C, _hD₁, r₁, _s₁, hr₁, _hs₁, hDom₁, _hInv₁,
    _hRec₁, hRecord₁⟩ := exists_original_normal_record R₁ M₁ hR₁ hM₁ X₁ hX₁
  obtain ⟨C₂, hC₂, hco₂, N₂, ρ₂, _hρ₂, _hρ₂C, _hD₂, r₂, _s₂, hr₂, _hs₂, hDom₂, _hInv₂,
    _hRec₂, hRecord₂⟩ := exists_original_normal_record R₂ M₂ hR₂ hM₂ X₂ hX₂
  have hU : freeFields (toFamily R₁ X₁) = freeFields (toFamily R₂ X₂) := by rw [hSame]
  have hΛ : scalarField (toFamily R₁ X₁) = scalarField (toFamily R₂ X₂) := by rw [hSame]
  have hEh₂ : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci (normalMetric N₂) (ordinaryMetricInverse (normalMetric N₂)) x b c =
        scalarField (toFamily R₁ X₁) * normalMetric N₂ x b c := by
    rw [hΛ]
    exact normal_einstein_germ_of_domain N₂ hr₂ hDom₂
  have hUh₂ : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R₁ X₁))
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N₂)) 0) =
      freeFields (toFamily R₁ X₁) n := by
    intro n
    rw [hΛ, hU]
    exact normal_framed_sourceProjection_of_record N₂ hRecord₂ n
  obtain ⟨hGerm, _, _, hTaylor⟩ := normal_germ_eq_of_prescribed_free_lists N₁ hr₁ hDom₁ hRecord₁
    (normalMetric N₂) N₂.metric_analytic (Eventually.of_forall (normal_metric_symmetric N₂))
    N₂.metric_mark hEh₂ N₂.radial hUh₂
  let φ : Point → Point := fun y => N₂.χ (N₁.ψ y)
  let τ : Point → Point := fun y => N₁.χ (N₂.ψ y)
  have hφ_an : AnalyticAt ℂ φ 0 := N₂.analytic.comp_of_eq N₁.inverse_analytic N₁.inverse_mark
  have hτ_an : AnalyticAt ℂ τ 0 := N₁.analytic.comp_of_eq N₂.inverse_analytic N₂.inverse_mark
  have hφ0 : φ 0 = 0 := by change N₂.χ (N₁.ψ 0) = 0; rw [N₁.inverse_mark, N₂.mark]
  have hτ0 : τ 0 = 0 := by change N₁.χ (N₂.ψ 0) = 0; rw [N₂.inverse_mark, N₁.mark]
  let idE := (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap
  have hIdL : idE = ContinuousLinearMap.id ℂ Point := by
    apply ContinuousLinearMap.ext
    intro v
    change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
    rw [LinearEquiv.coe_toContinuousLinearEquiv']
    rfl
  have hIdComp : idE.comp idE = idE := by
    rw [hIdL]
    exact ContinuousLinearMap.ext (fun _ => rfl)
  have hDφ : HasFDerivAt φ idE 0 := by
    have hχ₂ : HasFDerivAt N₂.χ idE (N₁.ψ 0) := by
      rw [N₁.inverse_mark]
      exact N₂.derivative
    rw [← hIdComp]
    exact hχ₂.comp 0 (normal_inverse_hasFDerivAt N₁)
  have hDτ : HasFDerivAt τ idE 0 := by
    have hχ₁ : HasFDerivAt N₁.χ idE (N₂.ψ 0) := by
      rw [N₂.inverse_mark]
      exact N₁.derivative
    rw [← hIdComp]
    exact hχ₁.comp 0 (normal_inverse_hasFDerivAt N₂)
  have hτφ : (fun x => τ (φ x)) =ᶠ[𝓝 0] (fun x => x) :=
    comp_eventually_id_of_inverses N₁.χ N₁.ψ N₂.χ N₂.ψ
      N₁.inverse_analytic N₁.inverse_mark N₂.left_inverse N₁.right_inverse
  have hφτ : (fun x => φ (τ x)) =ᶠ[𝓝 0] (fun x => x) :=
    comp_eventually_id_of_inverses N₂.χ N₂.ψ N₁.χ N₁.ψ
      N₂.inverse_analytic N₂.inverse_mark N₁.left_inverse N₂.right_inverse
  have hPullφ : ActualNonlinearMetricPullback.pullback φ (actualMetric C₂) =ᶠ[𝓝 0]
      actualMetric C₁ := by
    have h1 := pullback_comp_germ N₁.ψ N₂.χ (actualMetric C₂)
      N₁.inverse_analytic N₁.inverse_mark N₂.analytic
    have h2 := pullback_congr_germ N₁.ψ (normalMetric N₂) (normalMetric N₁)
      N₁.inverse_analytic N₁.inverse_mark hGerm.symm
    have h3 := normal_chart_inverse_isometry_germ N₁
    exact h1.trans (h2.trans h3)
  have hPullτ : ActualNonlinearMetricPullback.pullback τ (actualMetric C₁) =ᶠ[𝓝 0]
      actualMetric C₂ := by
    have h1 := pullback_comp_germ N₂.ψ N₁.χ (actualMetric C₁)
      N₂.inverse_analytic N₂.inverse_mark N₁.analytic
    have h2 := pullback_congr_germ N₂.ψ (normalMetric N₁) (normalMetric N₂)
      N₂.inverse_analytic N₂.inverse_mark hGerm
    have h3 := normal_chart_inverse_isometry_germ N₂
    exact h1.trans (h2.trans h3)
  exact ⟨C₁, N₁, C₂, N₂, hC₁, hco₁, hC₂, hco₂, hGerm, hTaylor.symm,
    hφ_an, hτ_an, hφ0, hτ0, hDφ, hDτ, hτφ, hφτ, hPullφ, hPullτ⟩

end AnalyticGermUniquenessAndIsometry

section PacketAndEndpoints

/-- Output packet bundling the constructed pointwise analytic marked-normal
Einstein realization with all of its proved formal candidate, inverse/LC/curvature/
ordered-jet Taylor, finite-prefix polynomial, native-completion, and inverse
isometry properties. Constructed from original source data alone; never assumed
as an input hypothesis. -/
structure AnalyticFormalNormalRealizationPacket (R M : ℝ) (X₀ : Record R) where
  chart : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀
  constructed : Constructed chart
  hasCoframe : HasCoframe chart
  normalChart : NormalChart chart
  sliceRadius : ℝ
  sliceRadius_pos : 0 < sliceRadius
  sliceRadius_le : sliceRadius ≤ chart.radius
  metricDomain : MetricDomain chart sliceRadius
  forwardRadius : ℝ
  inverseRadius : ℝ
  forwardRadius_pos : 0 < forwardRadius
  inverseRadius_pos : 0 < inverseRadius
  normalDomain : NormalDomain normalChart sliceRadius forwardRadius
  inverseDomain : InverseDomain normalChart sliceRadius forwardRadius inverseRadius
  normalRecoveredFamily_eq : normalRecoveredFamily normalChart = toFamily R X₀
  riemannJet_record : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
    riemannJet (normalMetric normalChart) n 0 v = evaluation R X₀ (polynomialTensor n v)
  evaluation_cosmological_eq :
    evaluation R X₀ FiniteCurvature.cosmologicalVariable = scalarField (toFamily R X₀)
  normalLambda_eq : normalLambda normalChart = scalarField (toFamily R X₀)
  normalTensorFamily_eq_actualFamily :
    normalTensorFamily normalChart =
      actualFamily (normalMetric normalChart) 0 (LinearEquiv.refl ℂ Point)
  normalTensorFamily_eq_candidate :
    normalTensorFamily normalChart =
      FiniteCurvature.candidateFamily (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
  normalRaw_eq_framedFamily :
    normalRaw normalChart =
      framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric normalChart)) 0
  normalRaw_eq_candidateRaw :
    normalRaw normalChart =
      FiniteCurvature.candidateRaw (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
  nativeAtOrder : ∀ n : ℕ, TensorCurvature.NativeAtOrder n (scalarField (toFamily R X₀))
    (normalTensorFamily normalChart)
  nativeFiniteCompletion : ∀ K : ℕ, TensorCurvature.NativeFiniteCompletion K
    (scalarField (toFamily R X₀)) (normalTensorFamily normalChart)
  actualFamily_nativeFiniteCompletion : ∀ K : ℕ, TensorCurvature.NativeFiniteCompletion K
    (scalarField (toFamily R X₀))
    (actualFamily (normalMetric normalChart) 0 (LinearEquiv.refl ℂ Point))
  normalRaw_sourceProjection : ∀ n : ℕ, FiniteCurvature.sourceProjection n
    (scalarField (toFamily R X₀)) (normalRaw normalChart) = freeFields (toFamily R X₀) n
  framed_sourceProjection : ∀ n : ℕ, FiniteCurvature.sourceProjection n
    (scalarField (toFamily R X₀))
    (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric normalChart)) 0) =
    freeFields (toFamily R X₀) n
  hasCompletedCurvature :
    HasCompletedCurvature (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic)
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
  matrixTaylor_eq_candidate :
    matrixTaylor (normalMetric normalChart) normalChart.metric_analytic =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
  isMarkedTaylor :
    IsMarkedMetric (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic)
  isGeodesicNormalTaylor :
    GeodesicNormal (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic)
  isGaussNormalTaylor :
    GaussNormal (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic)
  einsteinTaylor : ∀ b c : Index,
    FormalParallelRicci.ricci
        (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic) b c =
      MvPowerSeries.C (scalarField (toFamily R X₀)) *
        matrixTaylor (normalMetric normalChart) normalChart.metric_analytic b c
  isPrescribedMarkedNormalEinstein :
    IsPrescribedMarkedNormalEinstein
      (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
      (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic)
  matrixTaylor_eq_prescribedPacket :
    matrixTaylor (normalMetric normalChart) normalChart.metric_analytic =
      (prescribedNormalMetricPacket
        (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))).metric
  inverse_matrixTaylor_eq_candidate :
    matrixTaylor (fun x => (normalMetric normalChart x)⁻¹)
        (normal_inverse_analytic normalChart) =
      inverse (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)))
  christoffelLower_taylor : ∀ b c n : Index,
    ActualSpinTaylor.taylor
        (fun x => CoordinateCurvature.lowerConnection
          (metricFirst (normalMetric normalChart) x) b c n)
        (ActualMetricTaylorCurvature.analytic_lower
          (normalMetric normalChart) normalChart.metric_analytic b c n) =
      christoffelLower
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) n b c
  connection_taylor : ∀ b c m : Index,
    ActualSpinTaylor.taylor
        (fun x => connection (normalMetric normalChart)
          (ordinaryMetricInverse (normalMetric normalChart)) x b c m)
        (analyticAt_connection (normalMetric normalChart) 0 normalChart.metric_analytic
          (normal_metric_det_ne_zero normalChart) b c m) =
      christoffel
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) m b c
  raisedCurvature_taylor : ∀ a b c m : Index,
    ActualSpinTaylor.taylor
        (fun x => raisedCurvature (normalMetric normalChart)
          (ordinaryMetricInverse (normalMetric normalChart)) x a b c m)
        (ActualMetricTaylorCurvature.analytic_raised (normalMetric normalChart)
          normalChart.metric_analytic (normal_metric_det_ne_zero normalChart) a b c m) =
      FormalMetricCurvature.curvature
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) a b c m
  curvature_taylor : ∀ a b c d : Index,
    ActualSpinTaylor.taylor
        (fun x => curvature (normalMetric normalChart)
          (ordinaryMetricInverse (normalMetric normalChart)) x a b c d)
        (analyticAt_curvature (normalMetric normalChart) 0 normalChart.metric_analytic
          (normal_metric_det_ne_zero normalChart) a b c d) =
      ∑ m : Index,
        candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) d m *
          FormalMetricCurvature.curvature
            (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)))
            a b c m
  fullCurvature_taylor : ∀ v : CoordinateCovariantJets.Slots 0 → Index,
    ActualSpinTaylor.taylor (fun x => riemannField (normalMetric normalChart) x v)
        (analyticAt_riemannJet (normalMetric normalChart) 0 normalChart.metric_analytic
          (normal_metric_det_ne_zero normalChart) 0 v) =
      fullCurvature
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) v
  riemannJet_taylor : ∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index),
    ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric normalChart) n x v)
        (analyticAt_riemannJet (normalMetric normalChart) 0 normalChart.metric_analytic
          (normal_metric_det_ne_zero normalChart) n v) =
      curvatureJet
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) n v
  ricci_analytic : ∀ b c : Index,
    AnalyticAt ℂ (fun x => WaveMetricGeometry.ricci
      (normalMetric normalChart) (fun y => (normalMetric normalChart y)⁻¹) x b c) 0
  ricci_taylor : ∀ b c : Index,
    ActualSpinTaylor.taylor
        (fun x => WaveMetricGeometry.ricci (normalMetric normalChart)
          (fun y => (normalMetric normalChart y)⁻¹) x b c)
        (ricci_analytic b c) =
      FormalParallelRicci.ricci
        (candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))) b c
  metric_coeff_prefix : ∀ (d : Index →₀ ℕ) (i j : Index),
    MvPowerSeries.coeff d
        (matrixTaylor (normalMetric normalChart) normalChart.metric_analytic i j) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j)))
  inverse_coeff_prefix : ∀ (d : Index →₀ ℕ) (i j : Index),
    MvPowerSeries.coeff d
        (matrixTaylor (fun x => (normalMetric normalChart x)⁻¹)
          (normal_inverse_analytic normalChart) i j) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
  curvatureJet_coeff_prefix : ∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index)
      (d : Index →₀ ℕ),
    MvPowerSeries.coeff d
        (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric normalChart) n x v)
          (analyticAt_riemannJet (normalMetric normalChart) 0 normalChart.metric_analytic
            (normal_metric_det_ne_zero normalChart) n v)) =
      prefixEvaluationOver (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀))
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
  inverse_hasFDerivAt : HasFDerivAt normalChart.ψ
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0
  inverse_isometry_germ :
    ActualNonlinearMetricPullback.pullback normalChart.ψ (normalMetric normalChart) =ᶠ[𝓝 0]
      actualMetric chart

def mkPacket {R M : ℝ} {X₀ : Record R}
    (C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀)
    (hC : Constructed C) (hco : HasCoframe C) (N : NormalChart C)
    (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius) (hD : MetricDomain C ρ)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hDom : NormalDomain N ρ r) (hInv : InverseDomain N ρ r s)
    (hRec : normalRecoveredFamily N = toFamily R X₀)
    (hRecord : ∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
      riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) :
    AnalyticFormalNormalRealizationPacket R M X₀ where
  chart := C
  constructed := hC
  hasCoframe := hco
  normalChart := N
  sliceRadius := ρ
  sliceRadius_pos := hρ
  sliceRadius_le := hρC
  metricDomain := hD
  forwardRadius := r
  inverseRadius := s
  forwardRadius_pos := hr
  inverseRadius_pos := hs
  normalDomain := hDom
  inverseDomain := hInv
  normalRecoveredFamily_eq := hRec
  riemannJet_record := hRecord
  evaluation_cosmological_eq := evaluation_Lambda R X₀
  normalLambda_eq := normalLambda_eq_scalarField_of_domain N hr hDom
  normalTensorFamily_eq_actualFamily := normalTensorFamily_eq_actualFamily N
  normalTensorFamily_eq_candidate := normalTensorFamily_eq_candidate_of_record N hRecord
  normalRaw_eq_framedFamily := normalRaw_eq_framedFamily N
  normalRaw_eq_candidateRaw := normalRaw_eq_candidateRaw_of_record N hRecord
  nativeAtOrder := fun n => (normal_native_all_orders_of_record N hRecord).1 n
  nativeFiniteCompletion := normal_nativeFiniteCompletion_of_record N hRecord
  actualFamily_nativeFiniteCompletion := normal_actualFamily_nativeFiniteCompletion_of_record N hRecord
  normalRaw_sourceProjection := fun n => (normal_native_all_orders_of_record N hRecord).2 n
  framed_sourceProjection := normal_framed_sourceProjection_of_record N hRecord
  hasCompletedCurvature := normalTaylor_hasCompletedCurvature_of_record N hRecord
  matrixTaylor_eq_candidate := normal_matrixTaylor_eq_candidate N hRecord
  isMarkedTaylor := N.marked_taylor
  isGeodesicNormalTaylor := N.geodesic_taylor
  isGaussNormalTaylor := normal_matrixTaylor_isGaussNormal N hRecord
  einsteinTaylor := normal_matrixTaylor_einstein N hRecord
  isPrescribedMarkedNormalEinstein := normal_matrixTaylor_isPrescribedMarkedNormalEinstein N hRecord
  matrixTaylor_eq_prescribedPacket := normal_matrixTaylor_eq_prescribedPacket N hRecord
  inverse_matrixTaylor_eq_candidate := normal_inverse_matrixTaylor_eq_candidate N hRecord
  christoffelLower_taylor := normal_christoffelLower_taylor_eq_candidate N hRecord
  connection_taylor := normal_connection_taylor_eq_candidate N hRecord
  raisedCurvature_taylor := normal_raisedCurvature_taylor_eq_candidate N hRecord
  curvature_taylor := normal_curvature_taylor_eq_candidate N hRecord
  fullCurvature_taylor := normal_fullCurvature_taylor_eq_candidate N hRecord
  riemannJet_taylor := normal_riemannJet_taylor_eq_candidate N hRecord
  ricci_analytic := normal_ricci_analyticAt_of_domain N hr hDom
  ricci_taylor := normal_ricci_taylor_eq_candidate N hr hDom hRecord
  metric_coeff_prefix := normal_metric_coeff_prefix N hRecord
  inverse_coeff_prefix := normal_inverse_coeff_prefix N hRecord
  curvatureJet_coeff_prefix := normal_curvatureJet_coeff_prefix N hRecord
  inverse_hasFDerivAt := normal_inverse_hasFDerivAt N
  inverse_isometry_germ := normal_chart_inverse_isometry_germ N

theorem AnalyticFormalNormalRealizationPacket.germ_eq_of_prescribed {R M : ℝ} {X₀ : Record R}
    (P : AnalyticFormalNormalRealizationPacket R M X₀)
    (h : MetricField)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0h : h 0 = FixedTangent.metric)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c =
        scalarField (toFamily R X₀) * h x b c)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hUh : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) =
      freeFields (toFamily R X₀) n) :
    normalMetric P.normalChart =ᶠ[𝓝 0] h ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ P.forwardRadius ∧
      ∀ x ∈ Metric.ball (0 : Point) δ, normalMetric P.normalChart x = h x) ∧
    matrixTaylor h hh =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) ∧
    matrixTaylor h hh =
      matrixTaylor (normalMetric P.normalChart) P.normalChart.metric_analytic :=
  normal_germ_eq_of_prescribed_free_lists P.normalChart P.forwardRadius_pos P.normalDomain
    P.riemannJet_record h hh hsh h0h hEh hRh hUh

theorem AnalyticFormalNormalRealizationPacket.germ_eq_of_same_records {R M : ℝ} {X₀ : Record R}
    (P : AnalyticFormalNormalRealizationPacket R M X₀)
    (h : MetricField)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0h : h 0 = FixedTangent.metric)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c =
        scalarField (toFamily R X₀) * h x b c)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hSame : ∀ n, FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
        (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) =
      FiniteCurvature.sourceProjection n (scalarField (toFamily R X₀))
        (normalRaw P.normalChart)) :
    normalMetric P.normalChart =ᶠ[𝓝 0] h ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ P.forwardRadius ∧
      ∀ x ∈ Metric.ball (0 : Point) δ, normalMetric P.normalChart x = h x) ∧
    matrixTaylor h hh =
      candidateMetric (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) ∧
    matrixTaylor h hh =
      matrixTaylor (normalMetric P.normalChart) P.normalChart.metric_analytic :=
  normal_germ_eq_of_same_complete_records P.normalChart P.forwardRadius_pos P.normalDomain
    P.riemannJet_record h hh hsh h0h hEh hRh hSame

/-- Source-only existence of the constructed analytic-formal realization packet
for the entire bounded original weighted `Record R`. -/
theorem exists_original_analytic_formal_packet (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    Nonempty (AnalyticFormalNormalRealizationPacket R M X₀) := by
  obtain ⟨C, hC, hco, N, ρ, hρ, hρC, hD, r, s, hr, hs, hDom, hInv, hRec, hRecord⟩ :=
    exists_original_normal_record R M hR hM X₀ hX₀
  exact ⟨mkPacket C hC hco N ρ hρ hρC hD r s hr hs hDom hInv hRec hRecord⟩

/-- Source-only existential endpoint for Proposition 4.1 and Proposition A.4:
from only `0 < R`, `0 ≤ M`, and `X₀ : Record R` with `‖X₀‖ ≤ M`, constructs the
pointwise analytic marked-normal Einstein realization with positive slice,
forward, and inverse domains, identifies its Taylor series at all orders with
`candidateMetric U Λ` (along with inverse, Levi-Civita, curvature, Ricci, all
ordered curvature jets, and finite-prefix evaluations), derives actual-object
native completions, and links directly to actual analytic germ uniqueness. -/
theorem original_analytic_formal_realization (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    let U := freeFields (toFamily R X₀)
    let Λ := scalarField (toFamily R X₀)
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ N : NormalChart C, ∃ ρ : ℝ,
        0 < ρ ∧ ρ ≤ C.radius ∧ MetricDomain C ρ ∧
        ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ NormalDomain N ρ r ∧ InverseDomain N ρ r s ∧
          normalMetric N 0 = FixedTangent.metric ∧
          (∀ b c : Index, fderiv ℂ (fun y => normalMetric N y b c) 0 = 0) ∧
          evaluation R X₀ FiniteCurvature.cosmologicalVariable = Λ ∧
          normalLambda N = Λ ∧
          normalRecoveredFamily N = toFamily R X₀ ∧
          (∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
            riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) ∧
          matrixTaylor (normalMetric N) N.metric_analytic = candidateMetric U Λ ∧
          IsPrescribedMarkedNormalEinstein U Λ
            (matrixTaylor (normalMetric N) N.metric_analytic) ∧
          GaussNormal (matrixTaylor (normalMetric N) N.metric_analytic) ∧
          matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) =
            inverse (candidateMetric U Λ) ∧
          (∀ b c n : Index,
            ActualSpinTaylor.taylor
                (fun x => CoordinateCurvature.lowerConnection
                  (metricFirst (normalMetric N) x) b c n)
                (ActualMetricTaylorCurvature.analytic_lower
                  (normalMetric N) N.metric_analytic b c n) =
              christoffelLower (candidateMetric U Λ) n b c) ∧
          (∀ b c m : Index,
            ActualSpinTaylor.taylor
                (fun x => connection (normalMetric N)
                  (ordinaryMetricInverse (normalMetric N)) x b c m)
                (analyticAt_connection (normalMetric N) 0 N.metric_analytic
                  (normal_metric_det_ne_zero N) b c m) =
              christoffel (candidateMetric U Λ) m b c) ∧
          (∀ a b c m : Index,
            ActualSpinTaylor.taylor
                (fun x => raisedCurvature (normalMetric N)
                  (ordinaryMetricInverse (normalMetric N)) x a b c m)
                (ActualMetricTaylorCurvature.analytic_raised (normalMetric N) N.metric_analytic
                  (normal_metric_det_ne_zero N) a b c m) =
              FormalMetricCurvature.curvature (candidateMetric U Λ) a b c m) ∧
          (∀ a b c d : Index,
            ActualSpinTaylor.taylor
                (fun x => curvature (normalMetric N)
                  (ordinaryMetricInverse (normalMetric N)) x a b c d)
                (analyticAt_curvature (normalMetric N) 0 N.metric_analytic
                  (normal_metric_det_ne_zero N) a b c d) =
              ∑ m : Index, candidateMetric U Λ d m *
                FormalMetricCurvature.curvature (candidateMetric U Λ) a b c m) ∧
          (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index),
            ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
                (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
                  (normal_metric_det_ne_zero N) n v) =
              curvatureJet (candidateMetric U Λ) n v) ∧
          (∀ (d : Index →₀ ℕ) (i j : Index),
            MvPowerSeries.coeff d (matrixTaylor (normalMetric N) N.metric_analytic i j) =
              prefixEvaluationOver U Λ
                (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
                (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j)))) ∧
          (∀ (d : Index →₀ ℕ) (i j : Index),
            MvPowerSeries.coeff d
                (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) i j) =
              prefixEvaluationOver U Λ
                (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
                (finiteOriginalPolynomial
                  (MvPowerSeries.coeff d (inverse polynomialMetric i j)))) ∧
          (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) (d : Index →₀ ℕ),
            MvPowerSeries.coeff d
                (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
                  (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
                    (normal_metric_det_ne_zero N) n v)) =
              prefixEvaluationOver U Λ
                (polynomialPrefixBound
                  (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
                (finiteOriginalPolynomial
                  (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))) ∧
          (∀ K : ℕ, TensorCurvature.NativeFiniteCompletion K Λ
            (actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point))) ∧
          (∀ n : ℕ, FiniteCurvature.sourceProjection n Λ
            (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0) = U n) ∧
          (∀ h : MetricField,
            (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0) →
            (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i) →
            h 0 = FixedTangent.metric →
            (∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
              WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c = Λ * h x b c) →
            (∀ᶠ x in 𝓝 (0 : Point), ∀ m,
              (∑ a : Index, ∑ b : Index,
                connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0) →
            (∀ n, FiniteCurvature.sourceProjection n Λ
              (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) = U n) →
            normalMetric N =ᶠ[𝓝 0] h ∧
            matrixTaylor h hh = candidateMetric U Λ ∧
            matrixTaylor h hh = matrixTaylor (normalMetric N) N.metric_analytic) ∧
          HasFDerivAt N.ψ
            (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
          ActualNonlinearMetricPullback.pullback N.ψ (normalMetric N) =ᶠ[𝓝 0]
            actualMetric C := by
  obtain ⟨P⟩ := exists_original_analytic_formal_packet R M hR hM X₀ hX₀
  refine ⟨P.chart, P.constructed, P.hasCoframe, P.normalChart, P.sliceRadius,
    P.sliceRadius_pos, P.sliceRadius_le, P.metricDomain, P.forwardRadius, P.inverseRadius,
    P.forwardRadius_pos, P.inverseRadius_pos, P.normalDomain, P.inverseDomain,
    P.normalChart.metric_mark, P.normalChart.first_metric_derivative,
    P.evaluation_cosmological_eq, P.normalLambda_eq, P.normalRecoveredFamily_eq,
    P.riemannJet_record, P.matrixTaylor_eq_candidate, P.isPrescribedMarkedNormalEinstein,
    P.isGaussNormalTaylor, P.inverse_matrixTaylor_eq_candidate,
    P.christoffelLower_taylor, P.connection_taylor, P.raisedCurvature_taylor,
    P.curvature_taylor, P.riemannJet_taylor,
    P.metric_coeff_prefix, P.inverse_coeff_prefix, P.curvatureJet_coeff_prefix,
    P.actualFamily_nativeFiniteCompletion, P.framed_sourceProjection, ?_,
    P.inverse_hasFDerivAt, P.inverse_isometry_germ⟩
  intro h hh hsh h0h hEh hRh hUh
  obtain ⟨hGerm, _, hCand, hTay⟩ := P.germ_eq_of_prescribed h hh hsh h0h hEh hRh hUh
  exact ⟨hGerm, hCand, hTay⟩

/-- Combined source-only analytic realization and formal-only coefficient-algebra
base change for Proposition 4.1 and Proposition A.4. -/
theorem proposition_4_1_and_A_4_analytic_formal_connection
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M)
    {S : Type*} [CommRing S] [Algebra ℂ S] (φ : ℂ →ₐ[ℂ] S) :
    let U := freeFields (toFamily R X₀)
    let Λ := scalarField (toFamily R X₀)
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ N : NormalChart C, ∃ ρ r s : ℝ,
        0 < ρ ∧ ρ ≤ C.radius ∧ MetricDomain C ρ ∧
        0 < r ∧ 0 < s ∧ NormalDomain N ρ r ∧ InverseDomain N ρ r s ∧
        normalRecoveredFamily N = toFamily R X₀ ∧
        matrixTaylor (normalMetric N) N.metric_analytic = candidateMetric U Λ ∧
        mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic) =
          candidateMetric (mapFreeLists φ U) (φ Λ) ∧
        mapMetric φ (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N)) =
          inverse (candidateMetric (mapFreeLists φ U) (φ Λ)) ∧
        (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index),
          mapSeries φ (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
              (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
                (normal_metric_det_ne_zero N) n v)) =
            curvatureJet (candidateMetric (mapFreeLists φ U) (φ Λ)) n v) ∧
        IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ)
          (mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic)) ∧
        (∀ h : FormalNormalMetric.Metric S,
          IsMarkedMetric h → GeodesicNormal h →
            HasCompletedCurvature h (mapFreeLists φ U) (φ Λ) →
            mapMetric φ (matrixTaylor (normalMetric N) N.metric_analytic) = h) := by
  obtain ⟨P⟩ := exists_original_analytic_formal_packet R M hR hM X₀ hX₀
  obtain ⟨hMapM, hMapI, hMapJ, hPres, hUniq, _⟩ :=
    normal_formal_base_change_from_complex P.normalChart P.riemannJet_record φ
  exact ⟨P.chart, P.constructed, P.hasCoframe, P.normalChart,
    P.sliceRadius, P.forwardRadius, P.inverseRadius,
    P.sliceRadius_pos, P.sliceRadius_le, P.metricDomain,
    P.forwardRadius_pos, P.inverseRadius_pos, P.normalDomain, P.inverseDomain,
    P.normalRecoveredFamily_eq, P.matrixTaylor_eq_candidate,
    hMapM, hMapI, hMapJ, hPres, hUniq⟩

end PacketAndEndpoints

end ProjectiveTwistorEinsteinGerms.OriginalAnalyticFormalRealization
