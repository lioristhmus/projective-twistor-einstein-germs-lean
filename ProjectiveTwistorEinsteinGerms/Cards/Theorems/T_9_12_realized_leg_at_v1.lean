module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- J.6, lines 5288–5318. For an already selected fixed-mark comparison
of independent objects, realize both orientations at every sky point.
The original roots can be read directly or in any given admissible
quantized chart. The comparison maps are those of the supplied leg. -/
def T_9_12_realized_leg_at_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0}
    (L : J6eFixedMarkLegData Lam O1 O2),
  IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
  IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L →
  Thm912RealizedLegAtV1 Lam O1 O2 h g oldS oldT L

end ProjectiveTwistorEinsteinGerms.Cards
end
