module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The chosen actual straightening gives a coordinate on every
degree-zero germ at the retained angular point, even when a representative
exists only on a smaller pair of open cones. -/
def T_h_1_chosen_straightening_germ_model_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    (q₀ : ℂ × ℂ) (V : Set H3ModQ) (rZ rΘ : ℝ)
    (phase : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym) (iso inv : OpModSec → OpModSec),
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase straight iso inv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 V rZ rΘ phase)
      (_op : H1ChosenStraighteningOperatorInverseV1 S straight),
    OpModDomLiftsInto O x i S.U (h1SymbolCone V) →
    ∀ (pt : (ℂ × ℂ) × ℂ), pt ∈ h1SymbolCone V →
      ∃ e : H1RootGermV1 O x i pt ≃ ℂ,
        ∀ v : H1RootGermRepV1 O x i pt,
          e (Quot.mk _ v) = opModPrincipal 0 (iso v.rep.val) pt.1 pt.2

end ProjectiveTwistorEinsteinGerms.Cards

end
