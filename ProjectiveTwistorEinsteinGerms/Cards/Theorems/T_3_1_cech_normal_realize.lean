module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Realization (every weight `m`): the normal series of every supported
exponentially bounded array converges on the overlap of some standard
neighborhood and is holomorphic there, hence is a representative. -/
def T_3_1_cech_normal_realize : Prop :=
  ∀ m : ℤ, ∀ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c →
    ∃ δ ρ : ℝ, IsCechRep δ ρ (cechNormalSeries m c) ∧
      ∀ p ∈ cechOverlapDomain δ ρ,
        HasSum (fun n : ℕ => cechNormalTerm m c n p) (cechNormalSeries m c p)

end ProjectiveTwistorEinsteinGerms.Cards
