module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalNormalCoordinates
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality

/-!
# Source-only actual normal Einstein realization of the SAME entire record

Positive forward and inverse balls are derived from the SAME constructed
geodesic chart. Their radii are pointwise; bounded-family uniform radii,
radial spin and marked uniqueness remain separate gates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalNormalRealization

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalHorizontalCartanMetric
open OriginalHorizontalMetricDomain OriginalHorizontalLeviCivita OriginalHorizontalCurvature
open OriginalHorizontalEinstein OriginalHorizontalOrderedCurvature OriginalHorizontalTensorAnchor
open OriginalHorizontalFreeRecord OriginalHorizontalNormalCoordinates
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open ActualFullRiemannJets
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

def normalLambda {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) : ℂ :=
  WaveMetricGeometry.ricci (normalMetric N) (fun y => (normalMetric N y)⁻¹) 0 (0,0) (1,1)

def normalTensorFamily {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    TensorCurvature.Family := fun r => TensorCurvature.tensor (fun v a b c d =>
  riemannJet (normalMetric N) r 0 (Sum.elim v (FormalFourSlotTransform.four a b c d)))

def normalRaw {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    OrderedCurvature.RawFamily := TensorCurvature.rawOfFamily (normalTensorFamily N)

def normalRecoveredFamily {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) :
    ActualGroupedAnalyticRecordSpace.Family := NormalizedQGroupedInput.originalGrouped
  (fun r => sourceProjection r (normalLambda N) (normalRaw N)) (normalLambda N)

theorem normal_curvature_origin {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (a b c d : Index) :
    curvature (normalMetric N) (fun y => (normalMetric N y)⁻¹) 0 a b c d =
      curvature (actualMetric C) (fun y => (actualMetric C y)⁻¹) 0 a b c d :=
  normal_riemannJet_origin N 0 (Sum.elim Fin.elim0 (FormalFourSlotTransform.four a b c d))

theorem normalLambda_eq_actual {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) : normalLambda N = actualLambda C := by
  have hm : normalMetric N 0 = actualMetric C 0 := N.metric_mark.trans (actualMetric_mark C).symm
  unfold normalLambda actualLambda WaveMetricGeometry.ricci
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg₂ (fun z w : ℂ => z * w)
    (congrArg (fun B : Matrix Index Index ℂ => B⁻¹ a d) hm)
    (normal_curvature_origin N a (0,0) (1,1) d)

theorem normalTensorFamily_eq_actual {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) : normalTensorFamily N = actualTensorFamily C := by
  funext r
  apply congrArg TensorCurvature.tensor
  funext v a b c d
  exact normal_riemannJet_origin N r (Sum.elim v (FormalFourSlotTransform.four a b c d))

theorem normalRaw_eq_actual {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) : normalRaw N = actualRaw C :=
  congrArg TensorCurvature.rawOfFamily (normalTensorFamily_eq_actual N)

theorem normalRecoveredFamily_eq_actual {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) : normalRecoveredFamily N = recoveredFamily C := by
  unfold normalRecoveredFamily recoveredFamily
  rw [normalLambda_eq_actual, normalRaw_eq_actual]

theorem normalRecoveredFamily_eq_original (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (N : NormalChart C) : normalRecoveredFamily N = toFamily R X₀ :=
  (normalRecoveredFamily_eq_actual N).trans (recoveredFamily_eq_original C hC ρ hρ hρC hD)

theorem normal_einstein_germ (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (N : NormalChart C) :
    ∀ᶠ x in nhds (0 : Point), ∀ b c : Index,
      WaveMetricGeometry.ricci (normalMetric N) (fun y => (normalMetric N y)⁻¹) x b c =
        evaluation R X₀ cosmologicalVariable * normalMetric N x b c := by
  have hT : Tendsto N.χ (nhds 0) (nhds 0) := by simpa only [N.mark] using N.analytic.continuousAt.tendsto
  have hI := hT.eventually (Metric.ball_mem_nhds (0 : Point) hρ)
  have hd := ActualMarkedMetricTaylor.determinant_eventually_ne_zero (normalMetric N)
    N.metric_analytic (normal_metric_det_ne_zero N)
  filter_upwards [N.analytic.eventually_analyticAt, hI, hd] with x hχx hIx hdx
  intro b c
  exact ActualRicciCoordinateNaturality.einstein_pullback N.χ (actualMetric C) x hχx
    (fun i j => analyticAt_actualMetric_entry C (N.χ x) (Metric.ball_subset_ball hρC hIx) i j)
    (Eventually.of_forall (fun y i j => actualMetric_symmetric C y i j)) hdx
    (evaluation R X₀ cosmologicalVariable)
    (fun i j => actual_Ricci_Einstein C hC ρ hρC hD (N.χ x) hIx i j) b c

def NormalDomain {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (ρ r : ℝ) : Prop := ∀ x ∈ Metric.ball (0 : Point) r,
  AnalyticAt ℂ N.χ x ∧
  (∀ b c, AnalyticAt ℂ (fun y => normalMetric N y b c) x) ∧
  (normalMetric N x).det ≠ 0 ∧
  (∀ b c, AnalyticAt ℂ (fun y => (normalMetric N y)⁻¹ b c) x) ∧
  N.χ x ∈ Metric.ball (0 : Point) ρ ∧ N.ψ (N.χ x) = x ∧
  (∀ b c, WaveMetricGeometry.ricci (normalMetric N) (fun y => (normalMetric N y)⁻¹) x b c =
    evaluation R X₀ cosmologicalVariable * normalMetric N x b c) ∧
  ∀ m : Index, (∑ a : Index, ∑ b : Index,
    connection (normalMetric N) (fun y => (normalMetric N y)⁻¹) x a b m * x a * x b) = 0

def InverseDomain {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (ρ r s : ℝ) : Prop := ∀ x ∈ Metric.ball (0 : Point) s,
  AnalyticAt ℂ N.ψ x ∧ N.ψ x ∈ Metric.ball (0 : Point) r ∧
    N.χ (N.ψ x) = x ∧ x ∈ Metric.ball (0 : Point) ρ

theorem exists_normal_domains (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (N : NormalChart C) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ NormalDomain N ρ r ∧ InverseDomain N ρ r s := by
  have hT : Tendsto N.χ (nhds 0) (nhds 0) := by simpa only [N.mark] using N.analytic.continuousAt.tendsto
  have hI := hT.eventually (Metric.ball_mem_nhds (0 : Point) hρ)
  have hA := eventually_all.mpr (fun b => eventually_all.mpr
    (fun c => (N.metric_analytic b c).eventually_analyticAt))
  have hInv := eventually_all.mpr (fun b => eventually_all.mpr
    (fun c => (normal_inverse_analytic N b c).eventually_analyticAt))
  have hd := ActualMarkedMetricTaylor.determinant_eventually_ne_zero (normalMetric N)
    N.metric_analytic (normal_metric_det_ne_zero N)
  have hE := normal_einstein_germ C hC ρ hρ hρC hD N
  have hnear : ∀ᶠ x in nhds (0 : Point),
      AnalyticAt ℂ N.χ x ∧ (∀ b c, AnalyticAt ℂ (fun y => normalMetric N y b c) x) ∧
      (normalMetric N x).det ≠ 0 ∧ (∀ b c, AnalyticAt ℂ (fun y => (normalMetric N y)⁻¹ b c) x) ∧
      N.χ x ∈ Metric.ball (0 : Point) ρ ∧ N.ψ (N.χ x) = x ∧
      (∀ b c, WaveMetricGeometry.ricci (normalMetric N) (fun y => (normalMetric N y)⁻¹) x b c =
        evaluation R X₀ cosmologicalVariable * normalMetric N x b c) ∧
      ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (normalMetric N) (fun y => (normalMetric N y)⁻¹) x a b m * x a * x b) = 0 := by
    filter_upwards [N.analytic.eventually_analyticAt,hA,hd,hInv,hI,N.left_inverse,hE,N.radial]
      with x hχx hAx hdx hInvx hIx hleftx hEx hRx
    exact ⟨hχx,hAx,hdx,hInvx,hIx,hleftx,hEx,hRx⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hψT : Tendsto N.ψ (nhds 0) (nhds 0) := by
    simpa only [N.inverse_mark] using N.inverse_analytic.continuousAt.tendsto
  have hψI := hψT.eventually (Metric.ball_mem_nhds (0 : Point) hr)
  have hback : ∀ᶠ x in nhds (0 : Point), AnalyticAt ℂ N.ψ x ∧
      N.ψ x ∈ Metric.ball (0 : Point) r ∧ N.χ (N.ψ x) = x ∧ x ∈ Metric.ball (0 : Point) ρ := by
    filter_upwards [N.inverse_analytic.eventually_analyticAt,hψI,N.right_inverse,
      Metric.ball_mem_nhds (0 : Point) hρ] with x hψx hψIx hrightx hxρ
    exact ⟨hψx,hψIx,hrightx,hxρ⟩
  obtain ⟨s,hs,hbackball⟩ := Metric.mem_nhds_iff.mp hback
  exact ⟨r,s,hr,hs,hball,hbackball⟩

/-- Pointwise positive domains and the SAME entire record, derived from source.
No uniform bounded-family radius, spin frame or uniqueness is claimed here. -/
theorem exists_original_normal_record (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ N : NormalChart C, ∃ ρ : ℝ,
        0 < ρ ∧ ρ ≤ C.radius ∧ MetricDomain C ρ ∧
        ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ NormalDomain N ρ r ∧ InverseDomain N ρ r s ∧
          normalRecoveredFamily N = toFamily R X₀ ∧
          ∀ n : ℕ, ∀ v : Slots n → Index,
            riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v) := by
  obtain ⟨C,hC,hco,_hg,_hi,ρ,hρ,hρC,hD,_hLC,_hRfull,_hEin,_hAll,_hRecord⟩ :=
    exists_original_metric_entire_record R M hR hM X₀ hX₀
  obtain ⟨N⟩ := exists_normalChart C
  obtain ⟨r,s,hr,hs,hforward,hback⟩ := exists_normal_domains C hco ρ hρ hρC hD N
  exact ⟨C,hC,hco,N,ρ,hρ,hρC,hD,r,s,hr,hs,hforward,hback,
    normalRecoveredFamily_eq_original C hco ρ hρ hρC hD N,
    normal_riemannJet_record C hco ρ hρ hρC hD N⟩

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalNormalRealization
