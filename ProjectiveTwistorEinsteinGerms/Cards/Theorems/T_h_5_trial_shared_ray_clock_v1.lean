module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_shared_ray_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

/-- For the same executed uncorrected optical trial, the ray and clock jets
have joint holomorphic representatives. On an actual three-chart overlap
the two reparametrized rays and their time derivatives agree to the retained
order, and the composed clock is the actual direct-edge clock. -/
def T_h_5_trial_shared_ray_clock_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k},
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let R := E.trialReadout N p
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ R.rayDomain = (fun _ _ => ball (0 : ℂ) ρ₀) ∧
    ((∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀,
        h5TrialRayPolynomial N R i 0 z t = ft2RayPoint i z t) ∧
      (∀ i j : K5Chart, ∀ z ∈ C.overlap i j,
        h5TrialHitPolynomial N R i j 0 z = ft2HitTime i j z) ∧
      (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => h5TrialRayPolynomial N R i p.1.1 p.1.2 p.2 a) ((ε₀, z₀), t₀)) ∧
      (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        (fun p : (ℂ × P9Pt) × ℂ => deriv (h5TrialRayPolynomial N R i p.1.1 p.1.2) p.2 a) =ᶠ[𝓝 ((ε₀, z₀), t₀)]
          fun p => deriv (fun s => h5TrialRayPolynomial N R i p.1.1 p.1.2 s a) p.2) ∧
      (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => deriv (h5TrialRayPolynomial N R i p.1.1 p.1.2) p.2 a) ((ε₀, z₀), t₀)) ∧
      (∀ i j : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.overlap i j,
        AnalyticAt ℂ (fun p : ℂ × P9Pt => h5TrialHitPolynomial N R i j p.1 p.2) (ε₀, z₀))) ∧
    (∀ i j l : K5Chart, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l →
      k5Transition i j z ∈ C.overlap j l →
      let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
      let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
      let τ_ij : ℂ → ℂ := fun ε => h5TrialHitPolynomial N R i j ε z
      let τ_jl : ℂ → ℂ := fun ε => h5TrialHitPolynomial N R j l ε (w ε)
      let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
      let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
      let D : Set ℂ := {θ : ℂ | u 0 θ ∈ ball (0 : ℂ) ρ₀ ∧ s 0 θ ∈ ball (0 : ℂ) ρ₀}
      let γ₁ : ℂ → ℂ → MPt := fun ε θ => h5TrialRayPolynomial N R i ε z (u ε θ)
      let γ₂ : ℂ → ℂ → MPt := fun ε θ => h5TrialRayPolynomial N R j ε (w ε) (s ε θ)
      IsOpen D ∧ Convex ℝ D ∧ (0 : ℂ) ∈ D ∧ (1 : ℂ) ∈ D ∧
      (∀ θ ∈ D, ∀ m : Index, jetTrunc (N + 1) (fun ε => γ₁ ε θ m) = jetTrunc (N + 1) (fun ε => γ₂ ε θ m)) ∧
      (∀ θ ∈ D, ∀ m : Index,
        jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₁ ε θ' m) θ) =
          jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₂ ε θ' m) θ))) ∧
    (∀ i j l : K5Chart, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l →
      k5Transition i j z ∈ C.overlap j l →
      let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
      let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
      let τ_ij : ℂ → ℂ := fun ε => h5TrialHitPolynomial N R i j ε z
      let τ_il : ℂ → ℂ := fun ε => h5TrialHitPolynomial N R i l ε z
      let τ_jl : ℂ → ℂ := fun ε => h5TrialHitPolynomial N R j l ε (w ε)
      let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
      jetTrunc (N + 1) (fun ε => u ε 1) = jetTrunc (N + 1) τ_il)

end ProjectiveTwistorEinsteinGerms.Cards

end
