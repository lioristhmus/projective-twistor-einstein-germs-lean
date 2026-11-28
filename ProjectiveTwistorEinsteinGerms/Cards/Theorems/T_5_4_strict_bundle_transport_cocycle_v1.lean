module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Jointly Analytic Canonical Tractor Transition Bundle and Triple-Overlap Cocycle (Section 5, v1)

Standard lemma statement card bundling:
1. `rtbc_jetTrunc_const_on_open_preconnected`: constancy modulo `ε^(M+1)` along an open
   preconnected complex domain from vanishing derivative modulo `ε^(M+1)`;
2. `strict_exists_analytic_bundle_transport`: construction of a jointly analytic 6×6 canonical
   standard tractor transition bundle `G` on every overlap of a canonical readout `R`, agreeing
   modulo `ε^(N+2)` with the per-ray parallel transport `U_z(hitTime)` and satisfying both the
   diagonal identity `G_{ii} ≡ 1` and the triple-overlap cocycle `G_{jl}(φ_{ij}) G_{ij} ≡ G_{il}`
   modulo `ε^(N+2)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology

def T_5_4_strict_bundle_transport_cocycle_v1 : Prop :=
  -- (1) rtbc_jetTrunc_const_on_open_preconnected
  (∀ (M : ℕ) {D : Set ℂ},
    IsOpen D → IsPreconnected D → ∀ {F : ℂ × ℂ → ℂ} {z₀ : ℂ}, z₀ ∈ D →
    (∀ z ∈ D, AnalyticAt ℂ F (0, z)) →
    jetTrunc M (fun ε => F (ε, z₀)) = 0 →
    (∀ z ∈ D, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) z) = 0) →
    ∀ z ∈ D, jetTrunc M (fun ε => F (ε, z)) = 0) ∧
  -- (2) strict_exists_analytic_bundle_transport
  (∀ {N : ℕ} {P : GenerationPresentation} (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    (∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i)) →
    FT14LightStageDensityHyp C r_pt d →
    FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R →
    ∃ G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, ∀ z ∈ C.overlap i j, ∀ a b : Fin 6,
        AnalyticAt ℂ (fun v : ℂ × P9Pt => G v.1 i j v.2 a b) (0, z)) ∧
      (∀ i j, ∀ z ∈ C.overlap i j,
        ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
          IsSourceRayTractorTransport Λ R i z U ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
          (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
            Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
            ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
              ((Uinv p.1 p.2 * Matrix.of (fun l k => trConn (p.1 * Λ) (R.lift.rawMetric p.1)
                (R.lift.rayPoint p.1 i z p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) (Pi.single k 1) l)) a b) p.2) ∧
          ∀ a b : Fin 6,
            jetTrunc (N + 1) (fun ε => G ε i j z a b) =
              jetTrunc (N + 1) (fun ε => U ε (R.lift.hitTime ε i j z) a b)) ∧
      (∀ i, ∀ z ∈ C.chart i, ∀ a b : Fin 6,
        jetTrunc (N + 1) (fun ε => G ε i i z a b) =
          jetTrunc (N + 1) (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b)) ∧
      (∀ i j l, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l → k5Transition i j z ∈ C.overlap j l →
        ∀ a b : Fin 6,
          jetTrunc (N + 1) (fun ε => (G ε j l (ft4PolyTransition C.point ε i j z) * G ε i j z) a b) =
            jetTrunc (N + 1) (fun ε => G ε i l z a b)))

end ProjectiveTwistorEinsteinGerms.Cards

end
