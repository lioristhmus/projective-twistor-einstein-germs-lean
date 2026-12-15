module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1

/-!
# Theorem 8.2 Core Classical Chiral Limits (`T_8_2_chiral_limits_core_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) packaging Clauses (1)–(4) of
Theorem 8.2 (`HasThm82ChiralLimitsCore`): exact bidirectional SD/ASD/constant-curvature
characterizations, Čech class characterizations, constant-curvature and `Λ = 0` flat limit,
and full algebraic Weyl (Petrov) type realization on both pure axes and mixed at all `Λ : ℂ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Core classical chiral-limit characterizations, constant-curvature and flat limits, and
arbitrary Petrov-type realization across all `Λ : ℂ` (Clauses (1)–(4) of Theorem 8.2). -/
def T_8_2_chiral_limits_core_v1 : Prop :=
  HasThm82ChiralLimitsCore

end ProjectiveTwistorEinsteinGerms.Cards

end
