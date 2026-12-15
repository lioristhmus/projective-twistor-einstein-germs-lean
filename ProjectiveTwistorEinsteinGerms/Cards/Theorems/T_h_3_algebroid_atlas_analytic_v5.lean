module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric

/-- H.3, relative operator coordinates on a chain of three moving charts.
The two straightening operations and the old overlap need only have the
local H.2 estimates on compatible subcharts. The composite preserves all
orders and admits one factorial estimate on each compact product. -/
def T_h_3_algebroid_atlas_analytic_v5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Set E)
    (U V : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym)
    (R φ L : E → F1ZSym → F1ZSym), IsOpen V → f1IsConic V →
    (∀ μ ∈ B, ∀ q ∈ V,
      ∃ (A : Set E) (X Y W : Set F1PhasePt),
        IsOpen A ∧ μ ∈ A ∧ A ⊆ B ∧ q ∈ W ∧ W ⊆ V ∧
        (∀ Q, h2FamilyIsAnalytic m A U Q →
          h2FamilyIsAnalytic m A X (fun p => R p (Q p))) ∧
        (∀ Q, h2FamilyIsAnalytic m A X Q →
          h2FamilyIsAnalytic m A Y (fun p => φ p (Q p))) ∧
        (∀ Q, h2FamilyIsAnalytic m A Y Q →
          h2FamilyIsAnalytic m A W (fun p => L p (Q p)))) →
    h2FamilyIsAnalytic m B U P →
    h2FamilyIsAnalytic m B V (fun p => L p (φ p (R p (P p))))

end ProjectiveTwistorEinsteinGerms.Cards
end
