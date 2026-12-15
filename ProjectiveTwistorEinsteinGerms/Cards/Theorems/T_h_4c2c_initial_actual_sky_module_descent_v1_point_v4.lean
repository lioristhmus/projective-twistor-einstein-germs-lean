module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set FixedTangent PlaneWaves CoordinateFields

/-- Conjugate the original module descent by the actual central comparisons,
on compatible pieces of the old and central charts. The old graded root is
read after the same inverse comparisons, including its flat cone factor. -/
def T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ} {x : MPt},
    IsH3PointAlgebroidV4 Lam O → OpIsLocallyStandardModuleAtV2 O x →
    ∀ (i j : ι) (Ji Jj Ii Ij : H2ContactPt → H2ContactPt) (di dj : H2ContactPt → ℂ)
      (Ui Uj Xi Xj : Set F1PhasePt)
      (Qi : H4CentralChartQuantizationV1 Ji Ii di Ui Xi)
      (Qj : H4CentralChartQuantizationV1 Jj Ij dj Uj Xj)
      (Ci Cj Di Dj : Set F1PhasePt)
      (Ai Aj Si Sj : Set H3ModQ) (Fi FiInv Fj FjInv : OpModSec → OpModSec),
    let ai := h4CentralContactLiftV1 Ji di
    let ajInv := h4CentralContactLiftV1 Ij (fun y => (dj (Ij y))⁻¹)
    let g := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let ψ₀ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let Wci := h1SymbolCone Ai
    let Wcj := h1SymbolCone Aj
    let Wi := h1SymbolCone Si
    let Wj := h1SymbolCone Sj
    IsOpen Ci → f1IsConic Ci → Ci ⊆ Ui → IsOpen Cj → f1IsConic Cj → Cj ⊆ Uj →
    Di ⊆ Xi → Dj ⊆ Xj → Di ⊆ O.OOp i j →
    MapsTo ai Ci Di → MapsTo g Di Dj → MapsTo ajInv Dj Cj →
    IsOpen Ai → IsOpen Aj →
    (∀ p ∈ Wci, h1ChosenStraighteningAxisV1 ![p.1.1,p.1.2] p.2 ∈ Ci) →
    (∀ p ∈ Wcj, h1ChosenStraighteningAxisV1 ![p.1.1,p.1.2] p.2 ∈ Cj) →
    OpModOvPair O x i j Wj Wi → OpModOvPair O x j i Wi Wj →
    ∀ (hLi : OpModDomLiftsInto O x i Di Wi) (hLj : OpModDomLiftsInto O x j Dj Wj),
    h4IsOpModSemiOn Di Wi Wci (O.modAct x i) h4GermStdModAct Qi.k Fi →
    h4IsOpModSemiOn Ci Wci Wi h4GermStdModAct (O.modAct x i) Qi.kInv FiInv →
    h4IsOpModSemiOn Dj Wj Wcj (O.modAct x j) h4GermStdModAct Qj.k Fj →
    h4IsOpModSemiOn Cj Wcj Wj h4GermStdModAct (O.modAct x j) Qj.kInv FjInv →
    (∀ d v, opModIsAnalytic d Wi v → opModEqOn Wi (FiInv (Fi v)) v) →
    (∀ d w, opModIsAnalytic d Wci w → opModEqOn Wci (Fi (FiInv w)) w) →
    (∀ d v, opModIsAnalytic d Wj v → opModEqOn Wj (FjInv (Fj v)) v) →
    (∀ d w, opModIsAnalytic d Wcj w → opModEqOn Wcj (Fj (FjInv w)) w) →
    let M := Fi ∘ O.tauMod x i j ∘ FjInv
    h4IsOpModSemiOn Cj Wcj Wci h4GermStdModAct h4GermStdModAct ψ₀ M ∧
    (∃ τInv : OpModSec → OpModSec,
      let MInv := Fj ∘ τInv ∘ FiInv
      (∀ d w, opModIsAnalytic d Wci w → opModIsAnalytic d Wcj (MInv w)) ∧
      (∀ d w, opModIsAnalytic d Wcj w → opModEqOn Wcj (MInv (M w)) w) ∧
      (∀ d w, opModIsAnalytic d Wci w → opModEqOn Wci (M (MInv w)) w)) ∧
    ∀ (R : H1GradedRootCalibrationV1 O) (hx : x ∈ R.base)
      (I J : F1ConeCoverIdx) (z : F1QuadricPt),
      I.1 = O.modPatch i → J.1 = O.modPatch j →
      z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J →
      ∀ (hi : h1RootOpMarkV1 I z ∈ Wi) (hj : h1RootOpMarkV1 J z ∈ Wj),
      ∀ w, opModIsAnalytic 0 Wcj w →
      ∃ (hu : opModIsAnalytic 0 Wi (FiInv (M w))) (hv : opModIsAnalytic 0 Wj (FjInv w)),
        (R.chart x hx i Di Wi _ hLi hi).rootRead (Quot.mk _ ⟨FiInv (M w),hu⟩) =
          (O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (h1RootOpMarkV1 I z).1 *
            O.coneLocSys x I J z) *
          (R.chart x hx j Dj Wj _ hLj hj).rootRead (Quot.mk _ ⟨FjInv w,hv⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
