module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_covariant_right_symbols_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Index a symbol of upper order n using upper order n+r by inserting
r zero components before its former leading component. -/
def h5DropShift (r : ℕ) (P : F1DropSym) : F1DropSym :=
  fun k y p => if r ≤ k then P (k-r) y p else 0

end ProjectiveTwistorEinsteinGerms.Cards
end
