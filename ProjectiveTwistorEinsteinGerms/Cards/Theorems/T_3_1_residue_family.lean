module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 3.1, last sentence (common smaller representatives and coboundaries for
bounded holomorphic families), both chiralities. (1) For a bounded holomorphic family of
representatives on one standard neighborhood over an open `T ⊆ ℂ^k`, one smaller standard
neighborhood `(δ', ρ')` serves every parameter: the free lists form a holomorphic family
with one factorial bound, the tails are jointly holomorphic and uniformly bounded, and the
encoder series converges to `F t - (ζ^m a_S t(w/ζ, 1/ζ) - a_N t(w, ζ))` for every `t`.
(2) Conversely a holomorphic family of lists with one factorial bound gives a bounded
holomorphic family of encoders on one standard neighborhood. -/
def T_3_1_residue_family : Prop :=
  ((∀ (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ),
      IsCechBoundedFamily k T δ ρ F →
      ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
        ∃ (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r)
          (aN aS : (Fin k → ℂ) → CechPt → ℂ),
          IsResidueHoloPlusFamily k T U ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aN q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aS q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          (∃ M : ℝ, ∀ t ∈ T, ∀ p ∈ cechChartDomain δ' ρ', ‖aN t p‖ ≤ M ∧ ‖aS t p‖ ≤ M) ∧
          ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ' ρ',
            HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (U t)) n p)
              (F t p - cechDiff 2 (aN t) (aS t) p)) ∧
    (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r),
      IsResidueHoloPlusFamily k T U →
      ∃ δ ρ : ℝ, IsCechBoundedFamily k T δ ρ (fun t => residueEncoderPlus (U t)) ∧
        ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (U t)) n p)
            (residueEncoderPlus (U t) p))) ∧
  ((∀ (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ),
      IsCechBoundedFamily k T δ ρ F →
      ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
        ∃ (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r)
          (aN aS : (Fin k → ℂ) → CechPt → ℂ),
          IsResidueHoloMinusFamily k T U ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aN q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aS q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          (∃ M : ℝ, ∀ t ∈ T, ∀ p ∈ cechChartDomain δ' ρ', ‖aN t p‖ ≤ M ∧ ‖aS t p‖ ≤ M) ∧
          ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ' ρ',
            HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (U t)) n p)
              (F t p - cechDiff (-6) (aN t) (aS t) p)) ∧
    (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r),
      IsResidueHoloMinusFamily k T U →
      ∃ δ ρ : ℝ, IsCechBoundedFamily k T δ ρ (fun t => residueEncoderMinus (U t)) ∧
        ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (U t)) n p)
            (residueEncoderMinus (U t) p)))

end ProjectiveTwistorEinsteinGerms.Cards
