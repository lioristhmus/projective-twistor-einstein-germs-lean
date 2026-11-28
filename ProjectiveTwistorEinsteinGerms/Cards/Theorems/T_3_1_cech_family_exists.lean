module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Existence half of the analytic Cech normal form for bounded holomorphic families, any
weight `m`. Let `T ⊆ ℂ^k` be open and `F` a family of representatives that is jointly
holomorphic in `(t, p)` on `T × (overlap of (δ, ρ))` and bounded there by one constant.
Then one smaller standard neighborhood `(δ', ρ')` serves every `t ∈ T`: there are a
holomorphic family `c` of supported arrays with one exponential bound, and functions
`a_N, a_S` jointly holomorphic and bounded on `T × (chart piece of (δ', ρ'))`, such that
for every `t ∈ T` and every point `p` of the overlap of `(δ', ρ')` the normal series of
`c t` converges to `F t p - (ζ^m a_S t (w/ζ, 1/ζ) - a_N t (w, ζ))`. -/
def T_3_1_cech_family_exists : Prop :=
  ∀ (m : ℤ) (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ),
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
            (F t p - cechDiff m (aN t) (aS t) p)

end ProjectiveTwistorEinsteinGerms.Cards
