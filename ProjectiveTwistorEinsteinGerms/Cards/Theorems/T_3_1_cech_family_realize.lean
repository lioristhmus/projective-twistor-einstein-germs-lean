module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Realization for families (every weight `m`): a holomorphic family of supported
arrays with one common exponential bound gives, on the overlap of one standard
neighborhood, a bounded holomorphic family of normal series (jointly holomorphic in
the parameter and the point), and the degree-grouped series converges at every
parameter and every point of the overlap. -/
def T_3_1_cech_family_realize : Prop :=
  ∀ m : ℤ, ∀ (k : ℕ) (T : Set (Fin k → ℂ)) (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ),
    IsCechHoloArrayFamily m k T c →
    ∃ δ ρ : ℝ, IsCechBoundedFamily k T δ ρ (fun t => cechNormalSeries m (c t)) ∧
      ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
        HasSum (fun n : ℕ => cechNormalTerm m (c t) n p) (cechNormalSeries m (c t) p)

end ProjectiveTwistorEinsteinGerms.Cards
