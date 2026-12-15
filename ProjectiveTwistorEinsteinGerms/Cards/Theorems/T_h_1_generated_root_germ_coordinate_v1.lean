module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A holomorphic degree-zero retraction of the actual phase chart to its sky
angles extends every local leading coefficient to an ambient symbol on a compatible
subdomain. If the actual action has the chart's degree-zero multiplication law,
the same leading coefficient is an exact coordinate of the intrinsic point germ. -/
def T_h_1_generated_root_germ_coordinate_v1 : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (angle : F1PhasePt → ℂ × ℂ),
    IsOpen (O.UOp i) → f1IsConic (O.UOp i) →
    AnalyticOnNhd ℂ angle (O.UOp i) →
    (∀ w ∈ O.UOp i, ∀ c : ℂ, c ≠ 0 → angle (w.1, c • w.2) = angle w) →
    (∀ p ∈ O.modDom x i, angle (h1SymbolSkyLift O x i p) = p.1) →
    OpIsLocallyStandardModuleAtV2 O x → h4HasOrder0SymbolLawAt O x →
    (∀ U W, OpModDomLiftsInto O x i U W →
      ∀ v : H1SymbolSection W,
        ∃ U' ⊆ U, OpModDomLiftsInto O x i U' W ∧
          ∃ P, f1ZIsAnalytic 0 U' P ∧
            ∀ p ∈ W, f1Principal 0 P (h1SymbolSkyLift O x i p) =
              opModPrincipal 0 v.val p.1 p.2) ∧
    ∀ p ∈ O.modDom x i,
      ∃ E : H1RootGermV1 O x i p ≃ ℂ,
        ∀ v : H1RootGermRepV1 O x i p,
          E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards

end
