module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2

/-!
# Statement Card: Real-Time Moser Flow Supply for a Single Witness (Track 6.2-U)

Single-witness, arbitrary-radius (`1 < Tb < Tin`) counterpart of `T_6_2_an9_moser_supply_v2`,
accepting any `W : CartanGenerationWitness k` satisfying `IsProp61AnalyticWitness P a Tb Tin W`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1240–1247, L1252–1260).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Real-time Moser flow supply on a neighborhood of `a.retained ×ˢ closedBall 0 Tb` inside
`a.base ×ˢ ball 0 Tin`, for any single Proposition 6.1 analytic witness `W`. -/
def T_6_2_moser_single_witness_v1 : Prop :=
  ∀ (Tb Tin : ℝ) (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
        ∃ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
          (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
          (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
          IsOpen Ω ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
          Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧ 0 < nR ∧ 1 < dR ∧
          (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) ∧
          (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR)) ∧
          (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
            M i (p, z) = generationFlatToPhysical z ∧
            fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) ∧
          ∀ p ∈ Ω, AN9MoserFlowAt P W p (k5Tube nR dR) M μ

end ProjectiveTwistorEinsteinGerms.Cards

end
