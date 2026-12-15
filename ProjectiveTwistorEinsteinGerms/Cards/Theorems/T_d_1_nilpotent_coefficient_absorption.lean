module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A submodule that is contained in a second submodule modulo its own multiples by a
nilpotent ideal is contained in the second submodule. No finite generation is necessary. -/
def T_d_1_nilpotent_coefficient_absorption : Prop :=
  ∀ {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (m : Ideal A) (_ : IsNilpotent m) (I J : Submodule A M), I ≤ J ⊔ m • I → I ≤ J

end ProjectiveTwistorEinsteinGerms.Cards
