module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphy and integer homogeneity of the separate components of a
drop-indexed symbol. -/
def h5DropFormal (m : ℤ) (U : Set F1PhasePt) (P : F1DropSym) : Prop :=
  ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧
    f1IsHomog (m-(r : ℤ)) U (f1Piece P r)

/-- Equality of the first k+1 drops, on a common phase domain. -/
def h5DropAgree (U : Set F1PhasePt) (k : ℕ) (P Q : F1DropSym) : Prop :=
  ∀ r ≤ k, Set.EqOn (f1Piece P r) (f1Piece Q r) U

end ProjectiveTwistorEinsteinGerms.Cards
end
