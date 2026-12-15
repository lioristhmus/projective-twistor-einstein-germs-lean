module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The coordinate derivatives of the source standard model annihilate the
same generator through both actual straightening maps. -/
def T_h_1_chosen_straightening_generator_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (i : ι) (q0 : ℂ × ℂ) (Vs Vt : Set H3ModQ) (rs rθs rt rθt : ℝ)
    (phiS phiT : F1PhasePt → F1PhasePt) (stS stT : F1ZSym → F1ZSym)
    (isoS isoSInv isoT isoTInv : OpModSec → OpModSec),
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x i q0 Vs rs rθs phiS stS isoS isoSInv →
    H1ChosenStraighteningV1 O x i q0 Vt rt rθt phiT stT isoT isoTInv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
      (s : H1ChosenStraighteningOperatorInverseV1 S stS)
      (V : Set H3ModQ) (U : Set F1PhasePt) (rs' rθs' rt' rθt' : ℝ),
    IsOpen V → V ⊆ Vs → V ⊆ Vt → IsOpen U → f1IsConic U → U ⊆ S.U →
    0 < rs' → rs' ≤ rs → 0 < rθs' → rθs' ≤ rθs →
    0 < rt' → rt' ≤ rt → 0 < rθt' → rθt' ≤ rθt →
    Set.MapsTo phiS (h3Tube V rs' rθs') U → Set.MapsTo phiT (h3Tube V rt' rθt') U →
    let W := h1SymbolCone V
    OpModDomLiftsInto O x i U W →
    let e := isoSInv opModGen0
    let g := isoT e
    opModIsAnalytic 0 W e ∧ opModIsAnalytic 0 W g ∧
    (∀ k : Fin 2,
      let R := s.inv (g1OpDq k)
      let B := stT R
      f1ZIsAnalytic 1 U R ∧ f1ZIsAnalytic 1 (h3Tube V rt' rθt') B ∧
      opModEqOn W (O.modAct x i R e) (fun _ _ _ => 0) ∧
      opModEqOn W (opStdModAct 1 0 B g) (fun _ _ _ => 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
