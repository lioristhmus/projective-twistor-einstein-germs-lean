module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

/-- The two physical comparisons for the top-path germ have the same whole
base, with the eta map retained. Refinement comparisons have identity base,
but the eta leg generally does not. -/
def T_j_6e_h4e_top_horizontal_base_v1 : Prop :=
  ∀ {ιO ιE ιB ιL κQ κL : Type}
    (CO : CalibratedAffineTuple ιO) (CB : CalibratedAffineTuple ιB)
    (CL : CalibratedAffineTuple ιL) (CQ : CalibratedAffineTuple κQ)
    (f : CalibratedAffineHom ιO ιB) (fE : CalibratedAffineHom ιE ιL)
    (α : CalibratedAffineHom ιB κQ) (leg : CalibratedAffineHom ιL κL)
    (fromE : CalibratedAffineHom ιE ιO) (toL : CalibratedAffineHom κQ κL),
    fE.base = f.base → leg.base = α.base → fromE.base = id → toL.base = id →
    let mid := h4CompAffHom CL fE leg
    let outer := h4CompAffHom CQ
      (h4CompAffHom CO fromE (h4CompAffHom CB f α)) toL
    mid.base = α.base ∘ f.base ∧ outer.base = α.base ∘ f.base ∧
      mid.base 0 = α.base (f.base 0) ∧ outer.base 0 = α.base (f.base 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
