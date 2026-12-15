module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The actual overlap map of one object, conjugated by two specified local
standardizations, is semilinear for the resulting actual standard operator
map. Its inverse is transported from the same module overlap. The physical
target window contains the relevant sky rays and may shrink transversely. -/
def T_h_1_actual_overlap_standard_tau_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (i j : ι) (q_s q_t : ℂ × ℂ) (V_s V_t : Set H3ModQ) (rs rθs rt rθt : ℝ)
    (φs φt : F1PhasePt → F1PhasePt) (sts stt : F1ZSym → F1ZSym)
    (isoS isoSInv isoT isoTInv : OpModSec → OpModSec),
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x j q_s V_s rs rθs φs sts isoS isoSInv →
    H1ChosenStraighteningV1 O x i q_t V_t rt rθt φt stt isoT isoTInv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 V_s rs rθs φs)
      (T : H1ChosenStraighteningPhaseInverseV1 V_t rt rθt φt),
    ∀ (s : H1ChosenStraighteningOperatorInverseV1 S sts)
      (_t : H1ChosenStraighteningOperatorInverseV1 T stt),
    ∀ U_t : Set F1PhasePt, U_t ⊆ T.U →
    let Ws := h1SymbolCone V_s
    let Wt := h1SymbolCone V_t
    let Φij := f1ContactSymplect (O.phiY i j) (O.cY i j)
    OpModDomLiftsInto O x j S.U Ws → OpModDomLiftsInto O x i U_t Wt →
    OpModOvPair O x i j Ws Wt → OpModOvPair O x j i Wt Ws →
    U_t ⊆ O.OOp i j → Set.MapsTo Φij U_t S.U →
    f1IsLocalOpMap S.U U_t (O.phiOp i j) (fun f p => f (Φij p)) →
    let ψ := fun P => stt (O.phiOp i j (s.inv P))
    let P := fun v => isoT (O.tauMod x i j (isoSInv v))
    h4IsOpModSemiOn (h3Tube V_s rs rθs) Ws Wt h4GermStdModAct h4GermStdModAct ψ P ∧
    ∃ τInv : OpModSec → OpModSec,
      let PInv := fun v => isoS (τInv (isoTInv v))
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (PInv (P v)) v) ∧
      (∀ d w, opModIsAnalytic d Wt w →
        opModIsAnalytic d Ws (PInv w) ∧ opModEqOn Wt (P (PInv w)) w) ∧
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
        opModEqOn Wt v w → opModEqOn Ws (PInv v) (PInv w)) ∧
      (∀ d (a : ℂ) w, opModIsAnalytic d Wt w →
        opModEqOn Ws (PInv (opModSmul a w)) (opModSmul a (PInv w)))

end ProjectiveTwistorEinsteinGerms.Cards

end
