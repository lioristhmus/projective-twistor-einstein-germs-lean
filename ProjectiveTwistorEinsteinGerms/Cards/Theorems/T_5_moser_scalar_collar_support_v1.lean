module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set
open scoped Topology

/-- Uniform direction overlap collar, reference point domain collar, trial
graph domain collar, and normalized transcript collar (Section 5,
`FiniteScalarCollarSupport`). -/
def T_5_moser_scalar_collar_support_v1 : Prop :=
  (∀ (Ω : P1P1Chart → P1P1Chart → Set (MPt × (ℂ × ℂ))),
    (∀ σ τ u, boundedDirectionOverlap 1 σ τ u →
      ∀ᶠ y in 𝓝 ((0 : MPt), u), y ∈ Ω σ τ) →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      ∀ σ τ, ball (0 : MPt) δ ×ˢ p1p1Overlap R σ τ ⊆ Ω σ τ) ∧
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ σ τ, ∀ x ∈ ball (0 : MPt) δ, ∀ u ∈ p1p1Overlap R σ τ,
      let z := flatScalarReferencePoint σ x u
      z ∈ C.overlap σ.swap τ.swap ∧ k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap) ∧
  (∀ {n : ℕ} (C : GenerationStage (n + 1)), IsFiniteContactStage C →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ r : ℝ, 1 < r → r ≤ R →
      ∀ x ∈ ball (0 : MPt) δ, ∀ f : FiniteScalarFamily n,
      (∀ i q, q ∈ finiteScalarDirectionDomain r → residue n (f i q) = sourceFlatScalar i x q) →
      ∀ σ τ p, p ∈ p1p1Overlap r σ τ →
        let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p)
        z = flatScalarReferencePoint σ x p ∧ z ∈ C.overlap σ.swap τ.swap ∧
          k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k},
    HasSec5ExecutionTranscript P a E → ∀ (b : GenerationParam k), b ∈ a.base → ∀ (n : ℕ),
    let B := E.stage n b
    let C := E.stage (n + 1) b
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ →
      ∀ x ∈ ball (0 : MPt) δ, ∀ f : FiniteScalarFamily n,
      IsNormalizedFiniteScalarFamilyOn B f x R →
      ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
        let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p)
        z = flatScalarReferencePoint σ x p ∧ z ∈ C.overlap σ.swap τ.swap ∧
          k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap)

end ProjectiveTwistorEinsteinGerms.Cards
