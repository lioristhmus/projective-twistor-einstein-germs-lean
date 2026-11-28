module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Strict S-6 Canonical Standard Tractor Bundle and V2 Affine Overlap (Section 5, v2)

Standard lemma statement card bundling `strict_stepTractorAffine_v2`: given a canonical readout
`R_base` solving the modulo-`ε^(N+2)` Einstein equation, rebundles it with the true contact
pullback multiplier `strictContactMultiplier next` and the true canonical standard tractor bundle
`(H, I, Y, T, G_strict)`, establishing `IsSourceStageReadout`, `IsAnalyticSourceReadout`,
`IsStrictSourceContactMultiplierV2`, `IsStrictSourceSelectedTractorV2` (with ray-ball inclusion),
and `IsStrictSourceAffineOverlapV2` (with a single `j`-independent `IsSourceRayTractorTransportV2`
per chart point `(i, z)`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology

def T_5_4_strict_step_tractor_affine_v2 : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt r_dir ρ₀ →
    (∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i)) →
    FT14LightStageDensityHyp next r_pt d →
    FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c')) →
    ∃ B_next : FT14LightRawBundle,
      B_next.c = strictContactMultiplier next ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsStrictSourceContactMultiplierV2 nextC R_next ∧
      IsStrictSourceSelectedTractorV2 Λ nextC R_next ∧
      IsStrictSourceAffineOverlapV2 Λ nextC R_next

end ProjectiveTwistorEinsteinGerms.Cards

end
