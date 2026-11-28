module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniqueness of the normal representative (every weight `m`): if the normal series
of two supported exponentially bounded arrays define the same class in the direct
limit, the arrays are equal. -/
def T_3_1_cech_normal_unique : Prop :=
  ∀ m : ℤ, ∀ c c' : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c → CechNormalArray m c' →
    ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
      CechCohomologous m δ₁ ρ₁ (cechNormalSeries m c) δ₂ ρ₂ (cechNormalSeries m c') →
        c = c'

end ProjectiveTwistorEinsteinGerms.Cards
