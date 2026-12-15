module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3. At every angle, any realized vertex is also a standardization
of the given physical module. The operator maps and both phase maps are
the ones already used by that vertex, and the degree-zero coordinate
reads representatives of the original module on arbitrary smaller cones. -/
def T_h_3_realized_module_coordinate_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι) (a : H3JointVertexV5 (D × MPt)),
    H3VertexRealizesV5 O i a → ∀ p ∈ a.W,
    let Y := O p.1
    (∀ j, Y.UOp j ⊆ f1ConicSector) → OpIsLocallyStandardModuleAtV2 Y p.2 →
    ∀ q ∈ a.V, ∃ (V : Set H3ModQ) (r : ℝ) (F G : OpModSec → OpModSec),
      IsOpen V ∧ IsPreconnected V ∧ q ∈ V ∧ V ⊆ a.V ∧ 0 < r ∧ r ≤ a.z ∧ r ≤ a.θ ∧
      H1ChosenStraighteningV1 Y p.2 i (q 0,q 1) V r r (a.f p) (a.up p) F G ∧
      ∃ (T : H1ChosenStraighteningPhaseInverseV1 V r r (a.f p))
        (t : H1ChosenStraighteningOperatorInverseV1 T (a.up p)),
        T.inv = a.r p ∧ t.inv = a.down p ∧ T.U ⊆ a.old ∧
        OpModDomLiftsInto Y p.2 i T.U (h1SymbolCone V) ∧
        ∀ pt ∈ h1SymbolCone V, ∃ e : H1RootGermV1 Y p.2 i pt ≃ ℂ,
          ∀ v : H1RootGermRepV1 Y p.2 i pt,
            e (Quot.mk _ v) = opModPrincipal 0 (F v.rep.val) pt.1 pt.2

end ProjectiveTwistorEinsteinGerms.Cards
end
