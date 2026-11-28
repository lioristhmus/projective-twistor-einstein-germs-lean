module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Source-Ray Null Geodesic Equation and Per-Ray Canonical Tractor Parallel Transport (Section 5, v1)

Standard lemma statement card bundling the per-ray parallel transport results:
1. `strict_ray_null_and_geodesic`: auxiliary-metric nullity and geodesic equation mod `ε^(N+2)`;
2. `strict_exists_ray_tractor_transport`: existence of per-ray canonical tractor parallel transport
   `U` (`IsSourceRayTractorTransport`) together with its jointly analytic two-sided inverse `Uinv`
   solving the adjoint ODE;
3. `strict_transport_jet_unique`: uniqueness modulo `ε^(N+2)` for analytic parallel sections;
4. `strict_transport_preserves_form`: `Uᵀ H(x(t)) U ≡ H(x(0))` mod `ε^(N+2)`;
5. `strict_transport_preserves_trI`: `U · trI (ε * Λ) ≡ trI (ε * Λ)` mod `ε^(N+2)`;
6. `strict_transport_trTheta_phys`: `U · trTheta(k_phys 0) ≡ trTheta(k_phys t)` mod `ε^(N+2)`;
7. `strict_transport_position_eq_trX`: `U · (trX + α(t) • trTheta(k_phys 0)) ≡ trX` mod `ε^(N+2)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology

def T_5_4_strict_ray_tractor_transport_v1 : Prop :=
  -- (1) strict_ray_null_and_geodesic
  (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i → ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ →
    let x := fun ε s => R.lift.rayPoint ε i z s
    let A := R.lift.auxMetric
    jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
    ∀ m : Index, jetTrunc (N + 1) (fun ε =>
      deriv (fun s => deriv (x ε) s m) t +
        christoffelAction (A ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0) ∧
  -- (2) strict_exists_ray_tractor_transport
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
      IsSourceRayTractorTransport Λ R i z U ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
        Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
        ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
          ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
            (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2)) ∧
  -- (3) strict_transport_jet_unique
  (∀ {N : ℕ} {ρ₀ : ℝ}, 0 < ρ₀ →
    ∀ (Λ : ℂ) (R : SourceStageReadout) (i : K5Chart) (z : P9Pt)
      (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t)) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
          (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2) →
    ∀ (w : ℂ → ℂ → Fin 6 → ℂ),
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => w p.1 p.2 q) (0, t)) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6,
      jetTrunc (N + 1) (fun ε => deriv (fun s => w ε s q) t +
        trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z t)
          (deriv (R.lift.rayPoint ε i z) t) (w ε t) q) = 0) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      Matrix.of (fun l' k' => trConn (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k' 1) l') l k) (0, t)) →
    ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ∀ (q : Fin 6),
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (w ε 0)) q) =
      jetTrunc (N + 1) (fun ε => w ε t q)) ∧
  -- (4) strict_transport_preserves_form
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∀ {U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ},
    IsSourceRayTractorTransport Λ R i z U →
    ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ∀ (a b : Fin 6),
    jetTrunc (N + 1) (fun ε => ((U ε t).transpose *
        trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z t)) * U ε t) a b) =
      jetTrunc (N + 1) (fun ε => trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z 0)) a b)) ∧
  -- (5) strict_transport_preserves_trI
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∀ {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ},
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t)) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
          (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2) →
    ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ∀ (q : Fin 6),
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (trI (ε * Λ))) q) =
      jetTrunc (N + 1) (fun ε => trI (ε * Λ) q)) ∧
  -- (6) strict_transport_trTheta_phys
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∀ {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ},
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t)) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
          (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2) →
    ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ∀ (q : Fin 6),
    let k_phys : ℂ → ℂ → MPt := fun ε s =>
      R.lift.density ε (R.lift.rayPoint ε i z s) ^ 2 • deriv (R.lift.rayPoint ε i z) s
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (trTheta (k_phys ε 0))) q) =
      jetTrunc (N + 1) (fun ε => trTheta (k_phys ε t) q)) ∧
  -- (7) strict_transport_position_eq_trX
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout),
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0) →
    ∀ {i : K5Chart} {z : P9Pt}, z ∈ C.chart i →
    ∀ {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ},
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t)) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) →
    (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
          (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2) →
    ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ₀ → ∀ (q : Fin 6),
    let k_phys : ℂ → ℂ → MPt := fun ε s =>
      R.lift.density ε (R.lift.rayPoint ε i z s) ^ 2 • deriv (R.lift.rayPoint ε i z) s
    jetTrunc (N + 1) (fun ε =>
        ((U ε t).mulVec (trX + sourceReadoutAffineOffset R ε i z t • trTheta (k_phys ε 0))) q) =
      jetTrunc (N + 1) (fun _ => trX q))

end ProjectiveTwistorEinsteinGerms.Cards

end
