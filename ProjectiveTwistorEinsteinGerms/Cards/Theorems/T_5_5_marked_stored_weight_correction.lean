module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries

/-- Internal auxiliary card (Theorem 5.5): if a stored trace-free symbol `A` has, at every
direction, the same evaluation as the highest Schouten weight of a trial metric satisfying
the hypotheses of `T_5_5_marked_weight_closed`, then its class `a` is `d`-closed and
`Δ = -L a + ι(prescribed - current)` removes the obstruction, sets the record to the
prescribed value, and is the unique class doing both. -/
def T_5_5_marked_stored_weight_correction : Prop :=
  ∀ {N : ℕ} (g : MarkedTrial.Metric N), IsUnit g.det → MarkedTrial.HasFlatResidue g →
    ∀ (L : MvPowerSeries Index (JetAlgebra N)),
    (∀ a b, MarkedTrial.red N (MarkedTrial.trialRicci g a b) = L * MarkedTrial.red N (g a b)) →
    MarkedTrial.SchoutenBianchi g →
    ∀ (d : ℕ) (A : d5SymTF ((d+2)-2)),
    (∀ i j v, MvPolynomial.eval v (A.val i j) =
      MvPolynomial.eval v (MarkedTrial.trialWeight d g i j)) →
    ∀ (current prescribed : D5W (d+2)),
      (let a : D5Q (d+2) := Submodule.Quotient.mk A
       let Δ := -d5L (d+2) a + d5Iota (d+2) (prescribed-current)
       d5SymbolD (d+2) a = 0 ∧ a + d5Obstruction (d+2) Δ = 0 ∧
         current + d5Record (d+2) Δ = prescribed ∧
         ∀ c, a + d5Obstruction (d+2) c = 0 → current + d5Record (d+2) c = prescribed → c = Δ)

end ProjectiveTwistorEinsteinGerms.Cards
