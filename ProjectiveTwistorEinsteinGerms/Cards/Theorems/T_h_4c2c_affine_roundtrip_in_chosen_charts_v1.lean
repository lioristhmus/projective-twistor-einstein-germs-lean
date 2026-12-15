module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The return chart of the composed physical affine germ is the original
chart, with the actual two units and shifts canceling on that same route. -/
def T_h_4c2c_affine_roundtrip_in_chosen_charts_v1 : Prop :=
  ∀ {ι κ : Type} {Lam : ℂ} (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
    IsCalibratedAffineObject Lam C → IsCalibratedAffineObject Lam D →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    ∃ W : ι → Set P9Pt,
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} ∧
      ∀ i j x, AtlasIn C.O C.phi W (i,x) → x ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,x)) j →
        let y := atlasCoord D.phi (h.f (i,x)) j
        y ∈ g.Vsrc j →
        AtlasSame C.O C.phi (g.f (j,y)) (i,x) ∧
        g.unit j i y * h.unit i j x = 1 ∧
        (g.unit j i y)⁻¹ * h.shift i j x + g.shift j i y = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
