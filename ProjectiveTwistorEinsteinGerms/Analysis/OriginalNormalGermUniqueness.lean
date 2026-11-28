module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorGerm
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteNormalTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNormalGermUniqueness

open FixedTangent PlaneWaves CoordinateFields Filter
open Spinor HighestCurvature FiniteCurvature TensorCurvature
open ActualFullRiemannJets ActualMetricCovariantSlotCommutator
open ActualPointMarkedScalarProjection FormalOriginalCompletedCurvature
open ActualMarkedMetricTaylor (matrixTaylor)
open scoped BigOperators Topology Matrix

/-- Every ordered FULL origin tensor follows from the original actual Einstein
germ and its whole free record, using only a finite prefix at each rank. -/
theorem framed_completed_origin (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (U : FreeLists ℂ) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hEin : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g 0 *
      ActualPointMarkedContraction.frameMatrix E = metric)
    (hSource : ∀ r, sourceProjection r Λ (framedFamily E (riemannJet g) 0) = U r)
    (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g r 0) v =
      completedC U Λ r v := by
  have hN := ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
    g 0 E Λ hg hs hEin hGram r
  have hNF : NativeFiniteCompletion r Λ (familyOfRaw (framedFamily E (riemannJet g) 0)) := by
    have hFamily : familyOfRaw (framedFamily E (riemannJet g) 0) =
        ActualPointMarkedNativeCommutator.actualFamily g 0 E := by
      unfold framedFamily
      rw [familyOfRaw_rawOfFamily]
      rfl
    rw [hFamily]
    exact hN
  exact OriginalFiniteNormalTaylor.framed_completed_prefix g E r U Λ hNF
    (fun n _ => hSource n) r le_rfl v

private theorem identity_frame :
    ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = 1 := by
  change LinearMap.toMatrix' (LinearMap.id : Point →ₗ[ℂ] Point) = _
  exact LinearMap.toMatrix'_id

/-- The Taylor metric of an actual marked normal Einstein metric has the
original complete prescribed curvature. Mark/normality are derived from actual
central and radial identities, not assumed for a replacement formal metric. -/
theorem marked_normal_Taylor (g : MetricField) (U : FreeLists ℂ) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (h0 : g 0 = metric)
    (hEin : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c)
    (hRad : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0)
    (hSource : ∀ r, sourceProjection r Λ
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) = U r) :
    FormalNormalMetric.IsMarkedMetric (matrixTaylor g hg) ∧
      FormalNormalMetric.GeodesicNormal (matrixTaylor g hg) ∧
      HasCompletedCurvature (matrixTaylor g hg) U Λ := by
  have hGram : (ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualPointMarkedContraction.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [identity_frame, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, h0]
  have hd : (g 0).det ≠ 0 :=
    (ActualPointMarkedContraction.ordinary_inverse_of_point_gram g 0
      (LinearEquiv.refl ℂ Point) hGram).2.1
  have hm : FormalNormalMetric.IsMarkedMetric (matrixTaylor g hg) := by
    refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g hg hs, ?_⟩
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0]
    rfl
  refine ⟨hm, ActualRadialNormalBridge.geodesicNormal_of_actual_radial g hg hd hs hRad, ?_⟩
  intro r v
  calc
    _ = MvPowerSeries.constantCoeff
        (ActualSpinTaylor.taylor (fun x => riemannJet g r x v)
          (ActualFullRiemannJets.analyticAt_riemannJet g 0 hg hd r v)) :=
      congrArg MvPowerSeries.constantCoeff
        (ActualMetricTaylorCurvature.taylor_riemannJet g hg hd hs r v).symm
    _ = riemannJet g r 0 v := ActualSpinTaylor.taylor_value _ _
    _ = _ := by
      simpa only [LinearEquiv.refl_apply, FrameContraction.transform_identity] using
        (framed_completed_origin g (LinearEquiv.refl ℂ Point) U Λ hg hs hEin hGram hSource r v)

/-- Two actual analytic marked normal Einstein metrics with the prescribed
whole free lists and the same numerical constant agree as metric-field germs. -/
theorem germ_eq_of_prescribed_free_lists (g h : MetricField) (U : FreeLists ℂ) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsg : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0g : g 0 = metric) (h0h : h 0 = metric)
    (hEg : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c = Λ * h x b c)
    (hRg : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hUg : ∀ r, sourceProjection r Λ
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) = U r)
    (hUh : ∀ r, sourceProjection r Λ
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) = U r) :
    g =ᶠ[𝓝 0] h := by
  obtain ⟨hmg, hgg, hCg⟩ := marked_normal_Taylor g U Λ hg hsg h0g hEg hRg hUg
  obtain ⟨hmh, hgh, hCh⟩ := marked_normal_Taylor h U Λ hh hsh h0h hEh hRh hUh
  have he := metric_unique_of_completed_curvature (matrixTaylor g hg) (matrixTaylor h hh)
    hmg hmh hgg hgh U Λ hCg hCh
  exact ActualTaylorGerm.matrix_eventuallyEq g h hg hh he

/-- The source whole free projections may be equal directly; a separate chosen
record, completed-C equality or formal realization is not a hypothesis. -/
theorem germ_eq_of_same_complete_records (g h : MetricField) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hsg : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (h0g : g 0 = metric) (h0h : h 0 = metric)
    (hEg : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c)
    (hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c = Λ * h x b c)
    (hRg : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0)
    (hRecord : ∀ r, sourceProjection r Λ
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) =
      sourceProjection r Λ (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0)) :
    g =ᶠ[𝓝 0] h := by
  let U : FreeLists ℂ := fun r => sourceProjection r Λ
    (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0)
  exact germ_eq_of_prescribed_free_lists g h U Λ hg hh hsg hsh h0g h0h hEg hEh hRg hRh
    (fun _ => rfl) (fun r => (hRecord r).symm)

end ProjectiveTwistorEinsteinGerms.OriginalNormalGermUniqueness
