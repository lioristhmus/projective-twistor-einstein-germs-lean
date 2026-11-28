module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Witness-disc physical tangent-sky graph supplier (Section 6.2, block AN49, supplier #2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1238–1256 (Prop. 5.3).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Supplier #2 of `FNCAnalyticSupply`: uniform zero-potential physical Jacobi graph and
tangent-sky graph on `Metric.ball 0 (4 * δ₁)` along the canonical rays of a Cartan witness. -/
def T_6_2_an49_witness_disc : Prop := AN49WitnessDiscStatement

end ProjectiveTwistorEinsteinGerms.Cards
