module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeQuotientMetric

/-!
# Block A2-3: Family-Uniform 10D → 4D Vertical-Flow Quotient Submersion

Composes the six uniform vertical generator flows (`ΦVert`) into a family-uniform local
diffeomorphism `eQuot` and inverse `eQuotInv` on `Column = Fin 10 → ℂ`, defines the family-uniform
quotient submersion `qQuot (q, y) = thetaProjection (eQuotInv (q, y))`, and proves:
- joint holomorphy and uniform `L^∞` bounds of `eQuot`, `eQuotInv`, `qQuot`,
- exact horizontal section `qQuot (q, embedding z) = z`,
- vertical-flow trivialization `qQuot (q, eQuot (q, x)) = thetaProjection x`,
- surjectivity of `D_y qQuot`, exact kernel `ker (D_y qQuot) = ker (theta C y)`,
- annihilation of every vertical field `verticalField C B y`,
- exact metric descent `nativeMetric C y = qQuot^* (actualMetric C)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open UniformNativeCartanFamily

/-- Family-uniform 10D → 4D vertical-flow quotient submersion for any `UniformNativeTenSystem R M`
and uniform nondegenerate slice radius `ρSlice`. -/
def T_6_1_uniform_quotient_submersion_v1 : Prop :=
  ∀ (R M : ℝ) (S : UniformNativeTenSystem R M) (ρSlice : ℝ),
    0 < ρSlice → ρSlice ≤ S.invRadius →
    (∀ (X : Record R) (hX : ‖X‖ ≤ M), ∀ z ∈ Metric.ball (0 : Point) ρSlice,
      ‖1 - sliceTheta (S.chart X hX) z‖ < (1 / 2 : ℝ)) →
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (Ω : Set Q) (Z : Q → Record R),
      IsOpen Ω → AnalyticOnNhd ℂ Z Ω → (∀ q ∈ Ω, ‖Z q‖ ≤ M) →
      ∃ (rVertFlow rChart rSubm rSliceSubm : ℝ)
        (ΦVert : VerticalIndex → Q × (Column × ℂ) → Column)
        (eQuot eQuotInv : Q × Column → Column)
        (qQuot : Q × Column → Point),
        0 < rVertFlow ∧ rVertFlow ≤ S.invRadius ∧
        0 < rChart ∧ rChart ≤ rVertFlow ∧
        0 < rSubm ∧ rSubm ≤ S.invRadius ∧
        0 < rSliceSubm ∧ rSliceSubm ≤ ρSlice ∧ rSliceSubm ≤ rChart ∧ rSliceSubm ≤ rSubm ∧
        (∀ s : VerticalIndex,
          AnalyticOnNhd ℂ (ΦVert s) (Ω ×ˢ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow)) ∧
        AnalyticOnNhd ℂ eQuot (Ω ×ˢ Metric.ball (0 : Column) rChart) ∧
        AnalyticOnNhd ℂ eQuotInv (Ω ×ˢ Metric.ball (0 : Column) rSubm) ∧
        AnalyticOnNhd ℂ qQuot (Ω ×ˢ Metric.ball (0 : Column) rSubm) ∧
        (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) rChart, ‖eQuot (q, x)‖ ≤ 13 * rChart) ∧
        (∀ q ∈ Ω, ∀ y ∈ Metric.ball (0 : Column) rSubm,
          ‖eQuotInv (q, y)‖ ≤ rChart ∧ ‖qQuot (q, y)‖ ≤ ρSlice) ∧
        ∀ (q : Q) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ M),
          let C := S.chart (Z q) hZq
          (∀ s : VerticalIndex,
            (∀ x ∈ Metric.ball (0 : Column) rVertFlow, ΦVert s (q, (x, 0)) = x) ∧
            ∀ p ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow,
              ΦVert s (q, p) ∈ Metric.ball (0 : Column) S.invRadius ∧
              HasDerivAt (fun t : ℂ => ΦVert s (q, (p.1, t)))
                (verticalField C (generator s) (ΦVert s (q, p))) p.2 ∧
              ∀ u v : Column,
                nativeMetric C (ΦVert s (q, p))
                  (spatialDerivative (fun w => ΦVert s (q, w)) p u)
                  (spatialDerivative (fun w => ΦVert s (q, w)) p v) =
                  nativeMetric C p.1 u v) ∧
          (∀ x : Column,
            eQuot (q, x) = composite (fun s p => ΦVert s (q, p)) verticalOrder x) ∧
          (∀ y : Column, qQuot (q, y) = thetaProjection (eQuotInv (q, y))) ∧
          eQuot (q, 0) = 0 ∧
          HasFDerivAt (fun z => eQuot (q, z)) (ContinuousLinearMap.id ℂ Column) 0 ∧
          eQuotInv (q, 0) = 0 ∧
          HasFDerivAt (fun z => eQuotInv (q, z)) (ContinuousLinearMap.id ℂ Column) 0 ∧
          qQuot (q, 0) = 0 ∧
          (∀ x ∈ Metric.ball (0 : Column) rChart,
            Admissible (fun s p => ΦVert s (q, p)) rVertFlow verticalOrder x) ∧
          (∀ y ∈ Metric.ball (0 : Column) rSubm,
            eQuotInv (q, y) ∈ Metric.ball (0 : Column) rChart ∧
            eQuot (q, eQuotInv (q, y)) = y) ∧
          (∀ x ∈ Metric.ball (0 : Column) rSliceSubm,
            eQuot (q, x) ∈ Metric.ball (0 : Column) rSubm ∧
            eQuotInv (q, eQuot (q, x)) = x ∧
            qQuot (q, eQuot (q, x)) = thetaProjection x) ∧
          (∀ z ∈ Metric.ball (0 : Point) rSliceSubm,
            embedding z ∈ Metric.ball (0 : Column) rSubm ∧
            qQuot (q, embedding z) = z) ∧
          (∀ y ∈ Metric.ball (0 : Column) rSubm,
            qQuot (q, y) ∈ Metric.ball (0 : Point) ρSlice ∧
            Function.Surjective (fderiv ℂ (fun z => qQuot (q, z)) y) ∧
            (∀ u : Column, fderiv ℂ (fun z => qQuot (q, z)) y u = 0 ↔ theta C y u = 0) ∧
            (∀ B : Matrix Index Index ℂ, EtaSkew B →
              fderiv ℂ (fun z => qQuot (q, z)) y (verticalField C B y) = 0) ∧
            ∀ u v : Column,
              nativeMetric C y u v =
                MetricFrameOperations.pair (actualMetric C (qQuot (q, y)))
                  (fderiv ℂ (fun z => qQuot (q, z)) y u)
                  (fderiv ℂ (fun z => qQuot (q, z)) y v))

end ProjectiveTwistorEinsteinGerms.Cards
