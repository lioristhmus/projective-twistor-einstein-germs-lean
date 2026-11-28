module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The terms of the Poisson series of the proof of Lemma C.1 (manuscript 2993–2995): if
`g` is holomorphic on `D_ρ^4`, then every `I_1^n (Δ')^j g` is holomorphic on `D_ρ^4`, and
on `D_ρ^4` the spatial Laplacian of `I_1^{2j+2} (Δ')^j g` is
`I_1^{2j} (Δ')^j g + I_1^{2j+2} (Δ')^{j+1} g` (`Δ' = ∂_2² + ∂_3²`). -/
def T_c_1_poisson_terms : Prop :=
  ∀ (ρ : ℝ) (g : C1Pt → ℂ), DifferentiableOn ℂ g (c1Polydisc ρ) →
    (∀ n j : ℕ, DifferentiableOn ℂ (c1I1^[n] (c1LapTan^[j] g)) (c1Polydisc ρ)) ∧
    ∀ j : ℕ, ∀ x ∈ c1Polydisc ρ,
      c1LapSpace (c1I1^[2 * j + 2] (c1LapTan^[j] g)) x =
        (c1I1^[2 * j] (c1LapTan^[j] g)) x + (c1I1^[2 * j + 2] (c1LapTan^[j + 1] g)) x

end ProjectiveTwistorEinsteinGerms.Cards
