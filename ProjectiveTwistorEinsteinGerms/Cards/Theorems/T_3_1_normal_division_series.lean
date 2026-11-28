module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_3_1_normal_division_array

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (§3, Čech normal series): for `m ≥ -1` and a point `p` where both
divided series converge, `cechNormalSeries m c p` is
`p.1 0 · series (m-1) (div false) p + p.1 1 · series (m-1) (div true) p`. -/
def T_3_1_normal_division_series : Prop :=
  ∀ {m : ℤ}, -1 ≤ m → ∀ (c : ℕ → ℕ → ℕ → ℂ) (p : CechPt),
    (∀ b : Bool, Summable (fun n => cechNormalTerm (m-1) (normalDivisionArray b c) n p)) →
    cechNormalSeries m c p =
      p.1 0 * cechNormalSeries (m-1) (normalDivisionArray false c) p +
      p.1 1 * cechNormalSeries (m-1) (normalDivisionArray true c) p

end ProjectiveTwistorEinsteinGerms.Cards
