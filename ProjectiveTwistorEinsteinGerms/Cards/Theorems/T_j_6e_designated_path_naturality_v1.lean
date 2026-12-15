module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_path_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Realize the designated strings and their normalized terminal
comparisons using the same model and the same objectwise comparison
as in the simultaneous statement of J.6. -/
def T_j_6e_designated_path_naturality_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → J6eDesignatedPathNaturalityAt Can β

end ProjectiveTwistorEinsteinGerms.Cards
end
