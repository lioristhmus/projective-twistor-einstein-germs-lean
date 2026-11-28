module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_3_coeff_candidate_native_system : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R),
    NativeSystemOver Λ U (completedRawOver U Λ)

end ProjectiveTwistorEinsteinGerms.Cards
