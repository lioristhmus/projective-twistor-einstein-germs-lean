module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Optical Cauchy Evolution and Trace-Free Schouten Vanishing (Section 5, v1)

Bundles `ft14_fundamental_evolution_of_schouten_zero` and `ft14_schouten_zero_of_einstein_ball`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter
open scoped Topology

def T_5_ft14_step_optical_ode_v1 : Prop :=
  (∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0) →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∀ t ∈ ball (0 : ℂ) ρ₀,
      AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) ∧
      sourceRayDensity R.lift 0 i z t ≠ 0 ∧
      jetTrunc (N + 1) (fun ε => (R.lift.fundamental ε i t z).det) = 1 ∧
      (∀ q : Fin 2, jetTrunc (N + 1) (fun ε => ((R.lift.fundamental ε i t z).mulVec
          (finiteSourceState R.lift ε i z)) q) =
        jetTrunc (N + 1) (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) t q)) ∧
      jetTrunc (N + 1) (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =
        jetTrunc (N + 1) (fun ε => (sourceRayDensity R.lift ε i z t)⁻¹ ^ 2)) ∧
  (∀ {N : ℕ} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R.lift.rawMetric ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R.lift.rawMetric ε x b c)) →
    ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
