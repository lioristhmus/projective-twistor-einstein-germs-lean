module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Multiply the principal factors of the very same two native
transition maps by testing their composite on the generator.
No new normalization of the rooted charts is used. -/
def T_h_4_original_symbol_product_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E),
    let move := fun (i j : β) (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j)
    (∀ a, H3VertexRealizesV5 O (H.lab a) (H.N a)) →
    (∀ e, H.edge O R G e) → (∀ e, H.liveEdge O e) → H.liveTriangles O →
    ∀ (p : D × MPt) (i j k : β) (q : H3ModQ) (e f g : E),
      H.left e = i → H.right e = k → H.left f = i → H.right f = j →
      H.left g = j → H.right g = k →
      p ∈ (H.tile e).W → p ∈ (H.tile f).W → p ∈ (H.tile g).W →
      q ∈ (H.tile e).X → q ∈ (H.tile f).X → move i j p q ∈ (H.tile g).X →
      H.symbol O i j p q * H.symbol O j k p (move i j p q) = H.symbol O i k p q

end ProjectiveTwistorEinsteinGerms.Cards
end
