module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Three germ comparisons already suffice for the cocycle identity.
The statement does not require that the angular refinements for the
three edges be identical, or map their boundaries onto one another. -/
def T_h_3_germ_ratio_cocycle_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt) (i j k : ι)
    (a b c : H3JointVertexV5 (D × MPt)) (A B C : H3FibreWindowV5)
    (q : H3ModQ) (Q R U : OpModSec → OpModSec) (J K M : H3ModQ → ℂ),
    let Y := O p.1
    let x := p.2
    let u := h3FibreMoveV5 Y i j q
    let v := h3FibreMoveV5 Y i k q
    f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
      (opClassicalSymbolMap Y.phiY Y.cY) →
    OpIsLocallyStandardModuleAtV2 Y x →
    (∀ (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d i →
      AtlasInChart Y.OY d j → AtlasInChart Y.OY d k →
      f1ContactToPhase (atlasCoord Y.phiY d i) t ∈ Y.O3Op i j k) →
    H3FibreWindowFitsV5 O p i a A → H3FibreWindowFitsV5 O p j b B →
    H3FibreWindowFitsV5 O p k c C →
    h3FibreMoveV5 Y j k u = v →
    H3FibreGermRatioV5 Y x i j A B q Q J →
    H3FibreGermRatioV5 Y x j k B C u R K →
    H3FibreGermRatioV5 Y x i k A C q U M →
    opModPrincipal 0 (Q (R opModGen0)) (q 0,q 1) 1 = M q →
    h3FibreRatioV5 Y x i j A B J q * h3FibreRatioV5 Y x j k B C K u =
      h3FibreRatioV5 Y x i k A C M q

end ProjectiveTwistorEinsteinGerms.Cards
end
