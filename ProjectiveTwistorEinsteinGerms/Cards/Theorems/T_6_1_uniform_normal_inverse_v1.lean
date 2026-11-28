module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric

/-!
# Block B: Uniform Normal Coordinates `χ`, Two-Sided Inverse `ψ = χ⁻¹`, `∂_x g_ε(0) = 0`,
and Bridge to the 10D Cartan Horizontal Slice Metric

Connects `UniformOriginalEinsteinMetric.buildUniformOriginalMetricSystem r₀ M` directly to
marked geodesic normal coordinates `χ`, their two-sided holomorphic inverse `ψ = χ⁻¹`, radial
orthonormal frame `F` (and `F⁻¹`), geodesic flow `γ`, `IsMarkedNormalEinsteinOn`, vanishing first
metric derivative `fderiv ℂ (fun y => G (q, y) b c) 0 = 0`, `IsHitFlowData`, uniform `L^∞` bounds
on `χ, ψ, G, G⁻¹, F, F⁻¹, γ`, and full free-record recovery.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalHorizontalCartanMetric UniformNativeCartanFamily UniformOriginalEinsteinMetric

/-- Block B milestone helper: uniform marked normal coordinates `χ`, inverse `ψ = χ⁻¹`,
radial orthonormal frame `F`, geodesic flow `γ`, `∂_x g(0) = 0`, uniform `L^∞` bounds,
and literal pullback bridge `G = χ^*(actualMetric C)` on common domains. -/
def T_6_1_uniform_normal_inverse_v1 : Prop :=
  ∀ (r₀ M : ℝ) (hr₀ : 0 < r₀) (hM : 0 ≤ M),
    let Gsys := buildUniformOriginalMetricSystem r₀ M hr₀ hM
    let S := Gsys.tenSystem
    let ρSlice := Gsys.rho
    ∃ ρ₀ B R T rNorm rInv : ℝ,
      0 < ρ₀ ∧ 0 ≤ B ∧ 0 < R ∧ R < ρ₀ ∧ 3 * R ≤ T ∧
      0 < rNorm ∧ rNorm ≤ R ∧ 0 < rInv ∧ rInv ≤ ρSlice ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (Ω : Set Q) (Z : Q → Record r₀),
        IsOpen Ω → AnalyticOnNhd ℂ Z Ω → (∀ q ∈ Ω, ‖Z q‖ ≤ M) →
        ∃ (χ ψ : Q × Point → Point)
          (G F : Q × Point → Matrix Index Index ℂ)
          (γ : Q × (Point × Point × ℂ) → Point),
          AnalyticOnNhd ℂ χ (Ω ×ˢ Metric.ball (0 : Point) ρ₀) ∧
          AnalyticOnNhd ℂ ψ (Ω ×ˢ Metric.ball (0 : Point) rInv) ∧
          (∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ₀)) ∧
          (∀ a b, AnalyticOnNhd ℂ (fun p => (G p)⁻¹ a b) (Ω ×ˢ Metric.ball (0 : Point) ρ₀)) ∧
          (∀ a b, AnalyticOnNhd ℂ (fun p => F p a b) (Ω ×ˢ Metric.ball (0 : Point) R)) ∧
          (∀ a b, AnalyticOnNhd ℂ (fun p => (F p)⁻¹ a b) (Ω ×ˢ Metric.ball (0 : Point) R)) ∧
          AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R 5 T) ∧
          (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Point) ρ₀, ‖χ (q, x)‖ ≤ ρSlice) ∧
          (∀ q ∈ Ω, ∀ y ∈ Metric.ball (0 : Point) rInv, ‖ψ (q, y)‖ ≤ R) ∧
          (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Point) ρ₀, ∀ a b,
            ‖G (q, x) a b‖ ≤ B ∧ ‖(G (q, x))⁻¹ a b‖ ≤ B) ∧
          (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Point) R, ∀ a b,
            ‖F (q, x) a b‖ ≤ 2 ∧ ‖(F (q, x))⁻¹ a b‖ ≤ 2) ∧
          (∀ q ∈ Ω, ∀ u ∈ flowDom R 5 T, ‖γ (q, u)‖ ≤ ρ₀) ∧
          ∀ (q : Q) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ M),
            let C := S.chart (Z q) hZq
            χ (q, 0) = 0 ∧
            HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
            ψ (q, 0) = 0 ∧
            HasFDerivAt (fun z => ψ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
            (∀ y ∈ Metric.ball (0 : Point) rInv,
              ψ (q, y) ∈ Metric.ball (0 : Point) R ∧ χ (q, ψ (q, y)) = y) ∧
            (∀ x ∈ Metric.ball (0 : Point) rNorm,
              χ (q, x) ∈ Metric.ball (0 : Point) rInv ∧ ψ (q, χ (q, x)) = x) ∧
            (∀ x ∈ Metric.ball (0 : Point) ρ₀,
              χ (q, x) ∈ Metric.ball (0 : Point) ρSlice ∧
              G (q, x) = ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (actualMetric C) x) ∧
            IsMarkedNormalEinsteinOn (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) ρ₀ ∧
            (∀ b c : Index, fderiv ℂ (fun y => G (q, y) b c) 0 = 0) ∧
            IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
              (fun x k t => γ (q, x, k, t)) ρ₀ R 5 T ∧
            ∀ r : ℕ,
              germPlusRecord (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) r =
                (freeFields (toFamily r₀ (Z q)) r).1 ∧
              germMinusRecord (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) r =
                (freeFields (toFamily r₀ (Z q)) r).2

end ProjectiveTwistorEinsteinGerms.Cards
