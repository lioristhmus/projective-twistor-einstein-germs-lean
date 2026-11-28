module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Calculus of the `y^1`-primitive `I_1` of the proof of Lemma C.1 on a polydisc: if `k` is
holomorphic on `D_ρ^4`, then `I_1 k` is holomorphic on `D_ρ^4`, `∂_1 I_1 k = k` there, and
`∂_a I_1 k = I_1 ∂_a k` there for every coordinate `a ≠ 1`. -/
def T_c_1_I1_calculus : Prop :=
  ∀ (ρ : ℝ) (k : C1Pt → ℂ), DifferentiableOn ℂ k (c1Polydisc ρ) →
    DifferentiableOn ℂ (c1I1 k) (c1Polydisc ρ) ∧
    (∀ x ∈ c1Polydisc ρ, c1D 1 (c1I1 k) x = k x) ∧
    (∀ a : Fin 4, a ≠ 1 → ∀ x ∈ c1Polydisc ρ, c1D a (c1I1 k) x = c1I1 (c1D a k) x)

end ProjectiveTwistorEinsteinGerms.Cards
