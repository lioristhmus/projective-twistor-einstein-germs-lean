module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic parameter families for the explicit potential of Lemma C.1 (`ε = ±1`): there is
`c > 0` such that if `(p, x) ↦ S p x` is jointly holomorphic on `U × D_R^4` (`U ⊆ ℂ^k` open),
every `S p` (`p ∈ U`) is an admissible source on `D_R^4`, and `‖S p x‖ ≤ M` uniformly, then
`(p, x) ↦ (c1Potential ε (S p)) x` is jointly holomorphic on `U × D_{cR}^4`. -/
def T_c_1_potential_family : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (U : Set (Fin k → ℂ)) (R M : ℝ) (S : (Fin k → ℂ) → C1Field),
          IsOpen U → 0 < R →
          DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => S q.1 q.2) (U ×ˢ c1Polydisc R) →
          (∀ p ∈ U, IsC1Source ε R (S p)) →
          (∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖S p x‖ ≤ M) →
            DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1Potential ε (S q.1) q.2)
              (U ×ˢ c1Polydisc (c * R))

end ProjectiveTwistorEinsteinGerms.Cards
