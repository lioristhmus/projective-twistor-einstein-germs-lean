module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Compare the original module overlap, in the two chosen local
standardizations, to a reference intertwiner for the same standard
operator map. Its full action has one nonzero scalar ratio, and this same
ratio relates the retained root readings on the physical cone overlap. -/
def T_h_1_actual_overlap_tau_root_ratio_v1 : Prop :=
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
    ∀ (hLiftS : OpModDomLiftsInto O x j S.U Ws)
      (hLiftT : OpModDomLiftsInto O x i U_t Wt),
    OpModOvPair O x i j Ws Wt → OpModOvPair O x j i Wt Ws →
    U_t ⊆ O.OOp i j → Set.MapsTo Φij U_t S.U →
    f1IsLocalOpMap S.U U_t (O.phiOp i j) (fun f p => f (Φij p)) →
    let ψ := fun P => stt (O.phiOp i j (s.inv P))
    let P := fun v => isoT (O.tauMod x i j (isoSInv v))
    ∀ (Q : OpModSec → OpModSec) (J : H3ModQ → ℂ),
      h4IsOpModSemiOn (h3Tube V_s rs rθs) Ws Wt h4GermStdModAct h4GermStdModAct ψ Q →
      (∀ q ∈ V_t, J q ≠ 0) →
      (∀ p ∈ Wt, opModPrincipal 0 (Q opModGen0) p.1 p.2 = J ![p.1.1, p.1.2]) →
      ∃ c : ℂ, c ≠ 0 ∧
        (∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (P v) (opModSmul c (Q v))) ∧
        (∀ p ∈ Wt, opModPrincipal 0 (P opModGen0) p.1 p.2 = c * J ![p.1.1, p.1.2]) ∧
        ∀ (K : H1GradedRootCalibrationV1 O) (hx : x ∈ K.base)
          (I_t I_s : F1ConeCoverIdx) (z : F1QuadricPt),
          I_t.1 = O.modPatch i → I_s.1 = O.modPatch j →
          z ∈ f1SkyConeSlitDom I_t ∩ f1SkyConeSlitDom I_s →
          let p_t := h1RootOpMarkV1 I_t z
          let p_s := h1RootOpMarkV1 I_s z
          ∀ (ht : p_t ∈ Wt) (hs : p_s ∈ Ws),
          let e_t := isoTInv opModGen0
          let e_s := isoSInv opModGen0
          ∃ (het : opModIsAnalytic 0 Wt e_t) (hes : opModIsAnalytic 0 Ws e_s),
            let dt := (K.chart x hx i U_t Wt p_t hLiftT ht).rootRead (Quot.mk _ ⟨e_t, het⟩)
            let ds := (K.chart x hx j S.U Ws p_s hLiftS hs).rootRead (Quot.mk _ ⟨e_s, hes⟩)
            let r := O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 p_t.1
            let Jt := J ![p_t.1.1, p_t.1.2]
            dt * (c * Jt) = (r * O.coneLocSys x I_t I_s z) * ds ∧
            (Function.Surjective (h1RootGermReadV1 K hx i p_t) →
              Function.Surjective (h1RootGermReadV1 K hx j p_s) → dt ≠ 0 ∧ ds ≠ 0) ∧
            ∀ M : H1GradedRootMarkedPointV1 O K x,
              p_s.1 = p1p1Coord (O.modPatch i) (O.modPatch j) p_t.1 →
              Jt ^ 2 = h1RootRelJacV1 (O.modPatch i) (O.modPatch j) p_t.1 →
              r ^ 2 = O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 p_t.1 →
              (dt / M.flat I_t z) ^ 2 * K.squareCoord x i p_t.1 =
                ((ds / M.flat I_s z) ^ 2 * K.squareCoord x j p_s.1) / c ^ 2

end ProjectiveTwistorEinsteinGerms.Cards

end
