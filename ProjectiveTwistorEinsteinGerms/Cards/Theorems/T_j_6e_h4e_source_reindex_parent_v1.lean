module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- At an unchanged retained point, retype the actual comparison parent with
the same local straightening maps, inverse, angular domains, and labels.
Reindexing the moving source affects none of these fixed-slice data. -/
def T_j_6e_h4e_source_reindex_parent_v1 : Prop :=
  ∀ {ι κ : Type} {O : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    (F : MPt → MPt) (_hF0 : F 0 = 0) (c : OpPhysicalComparison ι κ),
    let Op := h4ReindexPointV1 O F
    let hp : CalibratedAffineHom ι κ := { c.affHom with base := fun x => c.affHom.base (F x) }
    ∀ A : H4FinitePhysicalParentV1 O P c.affHom c.kOp,
      ∃ B : H4FinitePhysicalParentV1 Op P hp c.kOp,
        B.i = A.i ∧ B.j = A.j ∧ B.center = A.center ∧ B.radius = A.radius ∧
        B.source = A.source ∧ B.angle = A.angle ∧ B.angleInv = A.angleInv ∧
        B.forward = A.forward ∧ B.reverse = A.reverse

end ProjectiveTwistorEinsteinGerms.Cards

end
