module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 3.1, analytic Cech normal form for bounded holomorphic families, weights
`m = 2` and `m = -6`: (1) for a bounded holomorphic family of representatives on one
common standard neighborhood, one common smaller standard neighborhood `(δ', ρ')`
serves every parameter: the surviving arrays form a holomorphic family with one
exponential bound, and the removed tails are jointly holomorphic and bounded on it;
(2) every holomorphic family of supported arrays with one exponential bound gives a
bounded holomorphic family of normal representatives on one standard neighborhood. -/
def T_3_1_cech_normal_form_family : Prop :=
  ∀ m : ℤ, (m = 2 ∨ m = -6) →
    (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ),
      IsCechBoundedFamily k T δ ρ F →
      ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
        ∃ (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ) (aN aS : (Fin k → ℂ) → CechPt → ℂ),
          IsCechHoloArrayFamily m k T c ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aN q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aS q.1 q.2)
            (T ×ˢ cechChartDomain δ' ρ') ∧
          (∃ M : ℝ, ∀ t ∈ T, ∀ p ∈ cechChartDomain δ' ρ', ‖aN t p‖ ≤ M ∧ ‖aS t p‖ ≤ M) ∧
          ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ' ρ',
            HasSum (fun n : ℕ => cechNormalTerm m (c t) n p)
              (F t p - cechDiff m (aN t) (aS t) p)) ∧
    (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ),
      IsCechHoloArrayFamily m k T c →
      ∃ δ ρ : ℝ, IsCechBoundedFamily k T δ ρ (fun t => cechNormalSeries m (c t)) ∧
        ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm m (c t) n p) (cechNormalSeries m (c t) p))

end ProjectiveTwistorEinsteinGerms.Cards
