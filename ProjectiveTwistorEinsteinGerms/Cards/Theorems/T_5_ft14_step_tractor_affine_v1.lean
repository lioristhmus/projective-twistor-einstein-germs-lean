module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Algebraic Tractor Bundle, Rebundling, and `ft14_stepTractorAffine` (Section 5, v1)

Bundles `ft14_lightRebundle_readout`, `ft14_stepTractorAffine_of_schouten_zero`, and
`ft14_stepTractorAffine`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter
open scoped Topology

def T_5_ft14_step_tractor_affine_v1 : Prop :=
  (∀ {M : ℕ} (C : GenerationStage M) (R₀ : SourceStageReadout) (B : FT14LightRawBundle)
    (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt),
    IsSourceStageReadout C R₀ → IsAnalyticSourceReadout C R₀ →
    (∀ ε i j z, (match R₀.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
      φ ε i j z) →
    FT14LightBundleAnalytic C B →
    let R := ft14LightRebundle B φ R₀
    IsSourceStageReadout C R ∧ IsAnalyticSourceReadout C R) ∧
  (∀ {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R_base : SourceStageReadout)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp next r_pt d →
    FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R_base.lift.rawMetric ε) x b c') = 0) →
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧ c 0 i j z ≠ 0) →
    ∃ B_next : FT14LightRawBundle,
      B_next.c = c ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsSourceSelectedTractor Λ nextC R_next ∧
      IsSourceAffineOverlap nextC R_next) ∧
  (∀ {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R_base : SourceStageReadout)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp next r_pt d →
    FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c')) →
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧ c 0 i j z ≠ 0) →
    ∃ B_next : FT14LightRawBundle,
      B_next.c = c ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsSourceSelectedTractor Λ nextC R_next ∧
      IsSourceAffineOverlap nextC R_next)

end ProjectiveTwistorEinsteinGerms.Cards

end
