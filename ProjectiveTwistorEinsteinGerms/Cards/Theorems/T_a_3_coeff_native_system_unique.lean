module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_3_coeff_native_system_unique : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (Λ : R) (U : FreeLists R) (F G : CoeffRaw R),
    NativeSystemOver Λ U F → NativeSystemOver Λ U G → F = G

end ProjectiveTwistorEinsteinGerms.Cards
