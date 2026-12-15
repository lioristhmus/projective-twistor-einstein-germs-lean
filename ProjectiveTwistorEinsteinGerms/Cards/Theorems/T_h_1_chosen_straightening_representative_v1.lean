module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- On a common smaller cone, a single nonzero scalar relates the degree-zero
coefficients in two chosen standardizations of the same physical module. The
representative is analytic on the retained source cone. -/
def T_h_1_chosen_straightening_representative_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (i : ι) (q0 : ℂ × ℂ) (Vs Vt : Set H3ModQ) (rs rθs rt rθt : ℝ)
    (phiS phiT : F1PhasePt → F1PhasePt) (stS stT : F1ZSym → F1ZSym)
    (isoS isoSInv isoT isoTInv : OpModSec → OpModSec),
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x i q0 Vs rs rθs phiS stS isoS isoSInv →
    H1ChosenStraighteningV1 O x i q0 Vt rt rθt phiT stT isoT isoTInv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
      (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT),
    S.U ⊆ O.UOp i →
    H1ChosenStraighteningOperatorInverseV1 S stS → H1ChosenStraighteningOperatorInverseV1 T stT →
    let q : H3ModQ := ![q0.1, q0.2]
    ∃ r > 0, Metric.ball q r ⊆ Vs ∩ Vt ∧
      let W := h1SymbolCone (Metric.ball q r)
      ∃ c : ℂ, c ≠ 0 ∧
        ∀ v, opModIsAnalytic 0 (h1SymbolCone Vs) v → ∀ p ∈ W,
          opModPrincipal 0 (isoT v) p.1 p.2 =
            c * opModPrincipal 0 (isoS v) p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards

end
