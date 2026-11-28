module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

/-!
# Proposition 5.9 Block I-D Card D1: Contact Poisson Bracket Normal-Ideal Filtration (eq. (37))

Pure statement card (zero `T_*` / `C_*` imports).
Formalizes equation (37) of `source/paper-v1.0/manuscript.md` (§5.9, L1164–1165):
for the normal ideal `𝓘_Q = k5Ideal U` of the reference compact sky `Q` (`w⁰ = w¹ = s = 0`),
`{𝓘_Q^a, 𝓘_Q^b} ⊂ 𝓘_Q^{a + b - 1}` for all `a, b ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Equation (37) of Proposition 5.9 (manuscript L1164–1165): the contact Poisson bracket
`p9Bracket` maps `k5Ideal U a × k5Ideal U b` into `k5Ideal U (a + b - 1)` for `a, b ≥ 1`. -/
def T_5_9_poisson_ideal_filtration_v1 : Prop :=
  ∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b →
      p9Bracket f g ∈ k5Ideal U (a + b - 1)

end ProjectiveTwistorEinsteinGerms.Cards

end
