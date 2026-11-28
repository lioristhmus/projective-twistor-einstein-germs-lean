module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeQuotientMetric

/-!
# Block A2-2: Family-Uniform Six Vertical Flows and Finite Native-Metric Preservation

Constructs jointly holomorphic complex-time flows `ΦVert s` for the six native vertical generators
`verticalField C (generator s)` on a single uniform ball `Metric.ball (0, 0) rVertFlow` for any
bounded holomorphic record family `Z : Q → Record R`, and proves finite preservation of
`nativeMetric C` along every flow.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators UniformNativeCartanFamily

/-- For any `UniformNativeTenSystem R M` there is a uniform radius `rVertFlow > 0`
(`rVertFlow ≤ S.invRadius / 2`) such that for every bounded analytic record family `Z : Q → Record R`
on an open set `Ω` in a complete complex normed space `Q`, the six vertical generator vector fields
integrate to jointly analytic complex-time flows `ΦVert s` preserving `nativeMetric C`. -/
def T_6_1_uniform_vertical_flows_v1 : Prop :=
  ∀ (R M : ℝ) (S : UniformNativeTenSystem R M),
    ∃ rVertFlow : ℝ, 0 < rVertFlow ∧ rVertFlow ≤ S.invRadius / 2 ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (Ω : Set Q) (Z : Q → Record R),
        IsOpen Ω → AnalyticOnNhd ℂ Z Ω → (∀ q ∈ Ω, ‖Z q‖ ≤ M) →
        ∃ ΦVert : VerticalIndex → Q × (Column × ℂ) → Column,
          (∀ s : VerticalIndex,
            AnalyticOnNhd ℂ (ΦVert s) (Ω ×ˢ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow)) ∧
          ∀ (q : Q) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ M),
            let C := S.chart (Z q) hZq
            ∀ s : VerticalIndex,
              (∀ x ∈ Metric.ball (0 : Column) rVertFlow, ΦVert s (q, (x, 0)) = x) ∧
              ∀ p ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow,
                ΦVert s (q, p) ∈ Metric.ball (0 : Column) S.invRadius ∧
                ‖ΦVert s (q, p) - p.1‖ ≤ 2 * ‖p.2‖ ∧
                HasDerivAt (fun t : ℂ => ΦVert s (q, (p.1, t)))
                  (verticalField C (generator s) (ΦVert s (q, p))) p.2 ∧
                ∀ u v : Column,
                  nativeMetric C (ΦVert s (q, p))
                    (spatialDerivative (fun w => ΦVert s (q, w)) p u)
                    (spatialDerivative (fun w => ΦVert s (q, w)) p v) =
                    nativeMetric C p.1 u v

end ProjectiveTwistorEinsteinGerms.Cards
