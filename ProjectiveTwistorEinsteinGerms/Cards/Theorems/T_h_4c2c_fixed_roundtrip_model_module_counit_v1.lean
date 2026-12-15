module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- A framed roundtrip with inner operator action has the corresponding
unit as its action on all analytic module sections of the same standardized
window. The frame test uses the original slit at the actual root. -/
def T_h_4c2c_fixed_roundtrip_model_module_counit_v1 : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    {X : Set MPt} {V₀ : Set H3ModQ} {old : MPt → OpModSec → OpModSec}
    (C : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V₀ old) (hx : x ∈ X)
    {V V' : Set H3ModQ} {rZ rTh sZ sTh : ℝ} {phase : F1PhasePt → F1PhasePt}
    {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec} {q0 : ℂ × ℂ},
    IsOpen V₀ →
    (∀ W, IsOpen W → W ⊆ V₀ →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v → opModIsAnalytic 0 (h1SymbolCone W) (old x v)) ∧
      (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (old x (opModSmul a v)) (opModSmul a (old x v)))) →
    H1ChosenStraighteningV1 O x i q0 V rZ rTh phase st iso inv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 V rZ rTh phase)
      (_R : H1ChosenStraighteningOperatorInverseV1 S st),
    OpModDomLiftsInto O x i S.U (h1SymbolCone V) →
    OpIsLocallyStandardModuleAtV2 O x →
    IsOpen V' → IsPreconnected V' → V'.Nonempty → V' ⊆ V →
    0 < sZ → sZ ≤ rZ → 0 < sTh → sTh ≤ rTh →
    let D := h3Tube V' sZ sTh
    let W := h1SymbolCone V'
    IsOpen D → f1IsConic D →
    ∀ (U : Set F1PhasePt) (L : OpModDomLiftsInto O x i U W),
      U ⊆ S.U → Set.MapsTo phase D U → Set.MapsTo S.inv U D →
      ∀ (K : OpModSec → OpModSec) (ψ : F1ZSym → F1ZSym) (P : F1ZSym),
        h4IsOpModSemiOn U W W (O.modAct x i) (O.modAct x i) ψ K →
        (∀ m Q, f1ZIsAnalytic m U Q → f1ZIsAnalytic m U (ψ Q)) →
        f1ZIsAnalytic 0 U P → f1FirstUnitClass U P → f1ZIsAnalytic 0 U (f1ZAdjoint 0 P) →
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne →
        f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne →
        (∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn U (ψ Q)
          (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 P))) →
        ∀ (flat : F1ConeCoverIdx → F1QuadricPt → ℂ) (I : F1ConeCoverIdx) (z : F1QuadricPt),
          let p := h1RootOpMarkV1 I z
          ∀ (hp : p ∈ W) (ha : p ∈ h1SymbolCone V₀),
          h1ProjectiveFlatReadV1 flat I z ≠ 0 →
          (∀ v : H1SymbolSection W, ∃ hw : opModIsAnalytic 0 W (K v.val),
            let Read := h1GermSlitReadV1 C x hx flat I z ha
            Read (Quot.mk _ ⟨U,W,L,hp,⟨K v.val,hw⟩⟩) = Read (Quot.mk _ ⟨U,W,L,hp,v⟩)) →
          ∀ d v, opModIsAnalytic d W v → opModEqOn W (K v) (O.modAct x i P v)

end ProjectiveTwistorEinsteinGerms.Cards

end
