module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Unit inverses (manuscript 1245): if `f` is analytic at `0` and `f 0 ≠ 0`, then
`j_ε^N (1/f)` is the inverse of `j_ε^N f` in `A_N`. -/
def T_6_jet_trunc_inv : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → f 0 ≠ 0 →
    jetTrunc N (fun ε => (f ε)⁻¹) * jetTrunc N f = 1

end ProjectiveTwistorEinsteinGerms.Cards
