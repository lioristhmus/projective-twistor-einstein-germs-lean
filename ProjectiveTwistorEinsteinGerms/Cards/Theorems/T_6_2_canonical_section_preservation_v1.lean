module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

/-!
# Statement card: canonical section `I_ε`, position `X`, Gram determinant `-1`, and density branch
preservation (`T_6_2_canonical_section_preservation_v1`, Section 6.2, Track 6.2-N3)

Derives `HasCanonicalSectionPreservation a W B` for any Cartan witness `W` and launch analytic
normalization `B` whose tractor bundle slots `(H, I, Y)` match the canonical physical tractor
chart data (`tractorChartForm`, `tractorI`, `tractorY`) and whose squared density stays within
`3 / 4` of `1` on `Metric.ball 0 B.D.pointRadius`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1251, L1269, L1274–1275).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

/-- Canonical section preservation `HasCanonicalSectionPreservation a W B` from
`IsCartanGenerationWitness`, `IsLaunchAnalyticNormalization`, squared-density proximity to `1`,
and canonical tractor chart slots `(H, I, Y)`. -/
def T_6_2_canonical_section_preservation_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
        ‖B.Y p ε (.density false) x ^ 2 - 1‖ < (3 / 4 : ℝ)) →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      match B.ray p ε with
      | (_, _, _, _, _, _, _, H, I, Y, _) =>
        ∀ i, ∀ z ∈ B.D.chart i,
          H i z = tractorChartForm i (storedMoser (B.Y p ε) i false z) ∧
          I i z = tractorI (ε * a.label p) i (storedMoser (B.Y p ε) i false z) ∧
          Y i z = tractorY i (storedMoser (B.Y p ε) i false z)) →
    HasCanonicalSectionPreservation a W B

end ProjectiveTwistorEinsteinGerms.Cards

end
