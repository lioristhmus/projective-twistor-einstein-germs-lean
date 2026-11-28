module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalOrderedCurvature

/-!
# The ENTIRE original free Record from the actual metric's marked FULL jets

The two chiral source projections are computed from ALL actual covariant
Riemann jets. Lambda is read from the actual Ricci tensor at the original eta
mark. Their reconstructed grouped family equals the SAME physical decoder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalFreeRecord

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature CoordinateFields
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalHorizontalCartanMetric
open OriginalHorizontalCartanSlice OriginalHorizontalMetricDomain OriginalHorizontalLeviCivita
open OriginalHorizontalCurvature OriginalHorizontalEinstein OriginalHorizontalFrameEinstein
open OriginalHorizontalTensorAnchor OriginalHorizontalOrderedCurvature ActualFullRiemannJets
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation

variable {A R M : ℝ} {X₀ : Record R}

def actualLambda (C : Chart A R M (fun i : Fin 10 => i) X₀) : ℂ :=
  WaveMetricGeometry.ricci (actualMetric C) (fun y => (actualMetric C y)⁻¹) 0 (0,0) (1,1)

def actualTensorFamily (C : Chart A R M (fun i : Fin 10 => i) X₀) : TensorCurvature.Family :=
  fun r => TensorCurvature.tensor (fun v a b c d => riemannJet (actualMetric C) r 0
    (Sum.elim v (FormalFourSlotTransform.four a b c d)))

def actualRaw (C : Chart A R M (fun i : Fin 10 => i) X₀) : OrderedCurvature.RawFamily :=
  TensorCurvature.rawOfFamily (actualTensorFamily C)

def recoveredFamily (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    ActualGroupedAnalyticRecordSpace.Family :=
  NormalizedQGroupedInput.originalGrouped
    (fun r => sourceProjection r (actualLambda C) (actualRaw C)) (actualLambda C)

theorem actualLambda_eq_original (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) : actualLambda C = evaluation R X₀ cosmologicalVariable := by
  have hz : (0 : Point) ∈ Metric.ball 0 ρ := by simpa only [Metric.mem_ball,dist_self] using hρ
  unfold actualLambda
  rw [actual_Ricci_Einstein C hC ρ hρC hD 0 hz (0,0) (1,1), actualMetric_mark]
  norm_num [metric, epsilonLower]

theorem actualLambda_eq_scalarField (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) : actualLambda C = scalarField (toFamily R X₀) :=
  (actualLambda_eq_original C hC ρ hρ hρC hD).trans (evaluation_Lambda R X₀)

theorem actualTensorFamily_eq_candidate (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) :
    actualTensorFamily C = candidateFamily (freeFields (toFamily R X₀)) (scalarField (toFamily R X₀)) := by
  funext r
  apply TensorCurvature.components_injective r
  funext v a b c d
  have hc := congrArg (fun J : HighestCurvature.Jet r => J v a b c d)
    ((OriginalPaperLieDerivations.completion_law (freeFields (toFamily R X₀))
      (scalarField (toFamily R X₀))).2.2 r)
  calc
    _ = riemannJet (actualMetric C) r 0
        (Sum.elim v (FormalFourSlotTransform.four a b c d)) := by
      rw [actualTensorFamily, TensorCurvature.components_tensor]
    _ = evaluation R X₀ (polynomialCandidate r v a b c d) :=
      riemannJet_mark C hC ρ hρ hρC hD r _
    _ = _ := hc.symm

/-- Every original signed source projection, with the scalar read from Ricci. -/
theorem actual_sourceProjection (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (r : ℕ) :
    sourceProjection r (actualLambda C) (actualRaw C) = freeFields (toFamily R X₀) r := by
  unfold actualRaw
  rw [actualLambda_eq_scalarField C hC ρ hρ hρC hD, actualTensorFamily_eq_candidate C hC ρ hρ hρC hD]
  exact (OriginalPaperLieDerivations.completion_law (freeFields (toFamily R X₀))
    (scalarField (toFamily R X₀))).2.1.2 r

/-- Equality of the ENTIRE decoded original Record, not a finite prefix. -/
theorem recoveredFamily_eq_original (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) : recoveredFamily C = toFamily R X₀ := by
  have hfree : (fun r => sourceProjection r (actualLambda C) (actualRaw C)) =
      freeFields (toFamily R X₀) := funext (actual_sourceProjection C hC ρ hρ hρC hD)
  unfold recoveredFamily
  rw [hfree, actualLambda_eq_scalarField C hC ρ hρ hρC hD]
  exact funext (originalGrouped_family (toFamily R X₀))

/-- Source-only actual Einstein realization of the ENTIRE prescribed record.
Normal coordinates, uniqueness, family uniformity and final gates remain. -/
theorem exists_original_metric_entire_record (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ actualMetric C 0 = metric ∧
      actualInverse C 0 = metricInverse ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ C.radius ∧ MetricDomain C ρ ∧
        HasLeviCivita C ρ ∧ HasOriginalCurvature C ρ ∧ HasEinstein C ρ ∧
        (∀ r, ∀ x ∈ Metric.ball (0 : Point) ρ,
          riemannJet (actualMetric C) r x = transportedTensor C r x) ∧
        recoveredFamily C = toFamily R X₀ := by
  obtain ⟨C,hC,hco,hg,hi,ρ,hρ,hρC,hD,hLC,hRfull,hEin⟩ :=
    exists_original_metric_Einstein R M hR hM X₀ hX₀
  exact ⟨C,hC,hco,hg,hi,ρ,hρ,hρC,hD,hLC,hRfull,hEin,
    riemannJet_eq_transported C hco ρ hρC hD,recoveredFamily_eq_original C hco ρ hρ hρC hD⟩

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalFreeRecord
