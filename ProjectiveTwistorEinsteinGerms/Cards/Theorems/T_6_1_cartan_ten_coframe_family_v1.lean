module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanStructure

/-!
# Block A: Direct 10D Cartan Coframe Family, Structure Equations, 6D Vertical Kernel, and 4D Slice Metric

Provides the uniform 10-dimensional Cartan realization (`UniformNativeTenSystem` +
`UniformOriginalMetricSystem`) composed with any bounded holomorphic record family `Z : Q → Record R`,
including:
- step-by-step `StandardExtensionLaw`,
- joint analyticity of `U`, columns, coframe `α`, inverse `α⁻¹`,
- family-uniform bounds `‖α - 1‖ ≤ 1/2`, `‖α‖ ≤ 3/2`, `‖α⁻¹‖ ≤ 2`,
- literal Cartan structure equations `HasStructure` and all-polynomial anchor,
- 6-dimensional vertical kernel `ker θ = span {frameColumn (verticalIndex s)}`,
- derived 4D horizontal slice Einstein metric `actualMetric C` with `MetricDomain`, `HasLeviCivita`,
  `HasOriginalCurvature`, `HasEinstein`, and exact full free-record recovery.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields FiniteCurvature Set Filter Topology
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalCartanTransport OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalCartanStandardExtension OriginalCartanNativePrimitives
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalLeviCivita OriginalHorizontalCurvature OriginalHorizontalEinstein
open OriginalHorizontalFreeRecord
open UniformNativeCartanFamily UniformOriginalEinsteinMetric DirectionalDerivatives SpinConnectionAlgebra
open scoped BigOperators

/-- Block A milestone helper: direct 10D Cartan coframe, structure equations, 6D vertical kernel,
and 4D horizontal slice Einstein metric for any bounded holomorphic record family. -/
def T_6_1_cartan_ten_coframe_family_v1 : Prop :=
  ∀ (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M),
    let G := buildUniformOriginalMetricSystem R M hR hM
    let S := G.tenSystem
    let ρSlice := G.rho
    0 < ρSlice ∧ ρSlice ≤ S.invRadius ∧ S.invRadius ≤ S.radius ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q]
      (Ω : Set Q) (Z : Q → Record R),
      AnalyticOnNhd ℂ Z Ω → (∀ q ∈ Ω, ‖Z q‖ ≤ M) →
      let αJoint : Q × Column → End := fun v => jointCoframe S.columns (Z v.1, v.2)
      let αInvJoint : Q × Column → End := fun v => jointInverseCoframe S.columns (Z v.1, v.2)
      AnalyticOnNhd ℂ (fun v : Q × Column => S.U (Z v.1, v.2))
        (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
      AnalyticOnNhd ℂ (fun v : Q × Column => S.columns (Z v.1, v.2))
        (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
      AnalyticOnNhd ℂ αJoint (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
      AnalyticOnNhd ℂ αInvJoint (Ω ×ˢ Metric.ball (0 : Column) S.invRadius) ∧
      (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) S.invRadius,
        ‖αJoint (q, x)‖ ≤ (3 / 2 : ℝ) ∧ ‖αInvJoint (q, x)‖ ≤ 2) ∧
      ∀ (q : Q) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ M),
        let C := S.chart (Z q) hZq
        Constructed C ∧ HasCoframe C ∧ C.radius = S.radius ∧ coframe C 0 = 1 ∧
        (∀ (m : ℕ) (hm : m < 10),
          StandardExtensionLaw ⟨m, hm⟩
            (fun x => evaluation (outputRadius (S.stagePlan (m + 1) hm))
              (S.stageU (m + 1) hm (Z q, x)))
            (fun x => S.stageColumns m (Nat.le_of_lt hm) (Z q, x))
            (fun x => S.stageColumns (m + 1) hm (Z q, x))
            S.radius) ∧
        (∀ x ∈ Metric.ball (0 : Column) S.radius,
          ‖C.U x‖ ≤ outputBound S.plan ∧ coframe C x = αJoint (q, x)) ∧
        (∀ x ∈ Metric.ball (0 : Column) S.invRadius,
          ‖coframe C x - 1‖ ≤ (1 / 2 : ℝ) ∧
          coframe C x * inverseCoframe C x = 1 ∧
          inverseCoframe C x * coframe C x = 1 ∧
          ‖inverseCoframe C x‖ ≤ 2 ∧
          inverseCoframe C x = αInvJoint (q, x)) ∧
        HasStructure C S.radius ∧
        (∀ x v, EtaSkew (omega C x v)) ∧
        (∀ x ∈ Metric.ball (0 : Column) S.radius, ∀ (v : Column) (p : RecordPolynomial),
          directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
            evaluation (outputRadius C.plan) (C.U x)
              (OriginalActualDataJacobiR1.actualrho (theta C x v, omega C x v) p)) ∧
        (∀ x ∈ Metric.ball (0 : Column) S.invRadius,
          (∀ s : Fin 3 ⊕ Fin 3, theta C x (frameColumn C x (verticalIndex s)) = 0) ∧
          LinearIndependent ℂ (fun s : Fin 3 ⊕ Fin 3 => frameColumn C x (verticalIndex s)) ∧
          Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
            frameColumn C x (verticalIndex s))) = LinearMap.ker (theta C x).toLinearMap ∧
          Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6) ∧
        MetricDomain C ρSlice ∧
        HasLeviCivita C ρSlice ∧
        HasOriginalCurvature C ρSlice ∧
        HasEinstein C ρSlice ∧
        recoveredFamily C = toFamily R (Z q)

end ProjectiveTwistorEinsteinGerms.Cards
