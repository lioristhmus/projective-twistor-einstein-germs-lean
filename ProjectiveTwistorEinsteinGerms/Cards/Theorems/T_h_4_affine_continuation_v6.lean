module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

/-- H.4, lines 4738–4756. For a fixed pair of charts, agreement of the
analytic chart map with the supplied comparison as a germ at one point
persists as a germ along any preconnected set visible to the comparison.
Visibility may use different source representatives at different points.
This concerns the original atlas graph, prior to the module comparison. -/
def T_h_4_affine_continuation_v6 : Prop :=
  ∀ {ι κ : Type} (C : CalibratedAffineTuple ι) (T : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (Φ : P9Pt → P9Pt)
    (V K : Set P9Pt),
    IsCalibratedAffineComparison C T h →
    IsHoloAtlas 5 C.U C.O C.phi →
    IsHoloAtlas 5 T.U T.O T.phi →
    IsOpen V → V ⊆ C.U i → AnalyticOnNhd ℂ Φ V → MapsTo Φ V (T.U j) →
    K ⊆ V → IsPreconnected K →
    (∀ y ∈ K, AtlasIn C.O C.phi h.Vsrc (i,y)) →
    (∃ y₀ ∈ K, ∀ᶠ x in 𝓝 y₀,
      AtlasMapsTo C.O C.phi T.O T.phi h.Vsrc h.f (i,x) (j,Φ x)) →
    ∀ y ∈ K, ∀ᶠ x in 𝓝 y,
      AtlasMapsTo C.O C.phi T.O T.phi h.Vsrc h.f (i,x) (j,Φ x)

end ProjectiveTwistorEinsteinGerms.Cards
end
