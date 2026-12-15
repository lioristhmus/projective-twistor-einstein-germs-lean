module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Between two actual standardizations of the same local simple module, the
standard generator changes by a nonzero leading factor constant on a smaller
cone. The point, sky, and two standardizations remain fixed. -/
def T_h_1_chosen_straightening_constant_v1 : Prop :=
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
    let e := isoSInv opModGen0
    let g := isoT e
    ∃ r > 0, r ≤ rs ∧ r ≤ rθs ∧ r ≤ rt ∧ r ≤ rθt ∧
      let V := Metric.ball q r
      let W := h1SymbolCone V
      let U := S.U ∩ T.U
      V ⊆ Vs ∩ Vt ∧
      h3Tube V r r ⊆ (h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U) ∧
      h3Tube V r r ⊆ (h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U) ∧
      Set.MapsTo phiS (h3Tube V r r) U ∧ Set.MapsTo phiT (h3Tube V r r) U ∧
      OpModDomLiftsInto O x i U W ∧
      opModIsAnalytic 0 W e ∧ opModIsAnalytic 0 W g ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ p ∈ W, opModPrincipal 0 g p.1 p.2 = c

end ProjectiveTwistorEinsteinGerms.Cards

end
