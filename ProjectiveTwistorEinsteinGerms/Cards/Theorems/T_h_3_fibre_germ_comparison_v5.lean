module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- The comparison with a given locally standard module can be
tested on arbitrarily small neighbourhoods of both angles.
Its factor is computed from that same original module and is constant
on a neighbourhood in angle space. -/
def T_h_3_fibre_germ_comparison_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i j : ι)
    (a b : H3JointVertexV5 (D × MPt)) (A B : H3FibreWindowV5)
    (q : H3ModQ) (Q : OpModSec → OpModSec) (J : H3ModQ → ℂ),
    let Y := O p.1
    IsHoloAtlas 5 Y.UY Y.OY Y.phiY →
    IsSkyChartCompatible Y.OY Y.phiY (Y.Q p.2) →
    H3AngularDomainsAtV4 Y p.2 →
    (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
      AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) →
    OpIsLocallyStandardModuleAtV2 Y p.2 →
    f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
      (f1ContactSymplect (Y.phiY i j) (Y.cY i j)) →
    H3FibreWindowFitsV5 O p i a A → H3FibreWindowFitsV5 O p j b B →
    q ∈ A.V → h3FibreMoveV5 Y i j q ∈ B.V →
    H3FibreEdgeV5 O p i j a b q Q J →
    H3FibreGermRatioV5 Y p.2 i j A B q Q J

end ProjectiveTwistorEinsteinGerms.Cards
end
