module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- J.6, simultaneous naturality in Theorem 9.12. One germ-invariant
canonical assignment and one comparison at each rooted operator object
work for all moving squares, composable pairs, conditioned finite diagrams
and the source and counit comparisons. -/
def T_j_6e_shared_beta_naturality_v1 : Prop :=
  ∃ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β

end ProjectiveTwistorEinsteinGerms.Cards
