module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_chart_defs_v2

/-!
# Statement card: reordered chart selection with direction bound (Section 6.2, AN30)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1247, L1249–1266.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Reordered selection: joint four sky charts and biholomorphic four-evaluation first, followed
by capped domain parameters for every choice of `ρc, ρg, δcap, δ₁cap` with `R₁ ≤ 1 + δ₁cap`. -/
def T_6_2_an30_selection_v2 : Prop :=
  AN30SelectionProp

end ProjectiveTwistorEinsteinGerms.Cards
