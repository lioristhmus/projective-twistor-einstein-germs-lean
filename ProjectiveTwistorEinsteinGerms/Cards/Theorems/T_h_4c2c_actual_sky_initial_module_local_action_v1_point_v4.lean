module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set FixedTangent PlaneWaves CoordinateFields

/-- Keep the actual initial module comparison and the same inverse on every
open angular restriction of its marked window. The two end trivializations and
the inverse of the original overlap are chosen once. -/
def T_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ} {x : MPt},
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    ∀ (β : P1P1Chart) (u₀ : H3ModQ) (i j : ι)
      (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u₀ i)
      (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u₀ j)
      (Ui Uj Xi Xj : Set F1PhasePt)
      (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d Ui Xi)
      (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d Uj Xj),
    (∀ D ∈ ({Ui,Uj,Xi,Xj} : Set (Set F1PhasePt)), IsOpen D ∧ f1IsConic D) →
    h1ChosenStraighteningAxisV1 0 1 ∈ Ui ∩ Uj →
    (β.1 ≠ (O.modPatch i).1 → u₀ 0 ≠ 0) → (β.2 ≠ (O.modPatch i).2 → u₀ 1 ≠ 0) →
    (β.1 ≠ (O.modPatch j).1 → u₀ 0 ≠ 0) → (β.2 ≠ (O.modPatch j).2 → u₀ 1 ≠ 0) →
    let g := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let gInv := f1ContactSymplect (O.phiY j i) (O.cY j i)
    let χ (l : ι) (q : H3ModQ) :=
      let w := p1p1Coord β (O.modPatch l) ((q+u₀) 0,(q+u₀) 1)
      (![w.1,w.2] : H3ModQ)
    let z₀ (l : ι) := p1p1Coord β (O.modPatch l) (u₀ 0,u₀ 1)
    ∀ (Vi Vj : Set H3ModQ) (zi θi zj θj : ℝ)
      (si sj : F1PhasePt → F1PhasePt) (sti stj : F1ZSym → F1ZSym)
      (isoi isoiInv isoj isojInv : OpModSec → OpModSec),
    H1ChosenStraighteningV1 O x i (z₀ i) Vi zi θi si sti isoi isoiInv →
    H1ChosenStraighteningV1 O x j (z₀ j) Vj zj θj sj stj isoj isojInv →
    ∃ (A Si Sj : Set H3ModQ) (Ci Cj Di Dj : Set F1PhasePt)
      (τi τiInv τj τjInv τoldInv : OpModSec → OpModSec),
      let ai := h4CentralContactLiftV1 G.J G.d
      let aj := h4CentralContactLiftV1 K.J K.d
      let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
      let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
      let Fi := τi ∘ isoi
      let Fj := τj ∘ isoj
      let FiInv := isoiInv ∘ τiInv
      let FjInv := isojInv ∘ τjInv
      let M := Fi ∘ O.tauMod x i j ∘ FjInv
      let MInv := Fj ∘ τoldInv ∘ FiInv
      let φ₀ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
      let W := h1SymbolCone A
      let Wi := h1SymbolCone Si
      let Wj := h1SymbolCone Sj
      IsOpen A ∧ 0 ∈ A ∧ IsOpen Si ∧ IsOpen Sj ∧ Si = χ i '' A ∧ Sj = χ j '' A ∧
      (∀ D ∈ ({Ci,Cj,Di,Dj} : Set (Set F1PhasePt)), IsOpen D ∧ f1IsConic D) ∧
      Ci ⊆ Ui ∧ Cj ⊆ Uj ∧ Di ⊆ Xi ∩ O.OOp i j ∧ Dj ⊆ Xj ∩ O.OOp j i ∧
      MapsTo ai Ci Di ∧ MapsTo aiInv Di Ci ∧ MapsTo aj Cj Dj ∧ MapsTo ajInv Dj Cj ∧
      MapsTo g Di Dj ∧ MapsTo gInv Dj Di ∧
      (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ Ci ∩ Cj) ∧
      (∀ t : ℂ, t ≠ 0 →
        ((χ i 0 0,χ i 0 1),t) ∈ Wi ∧ ((χ j 0 0,χ j 0 1),t) ∈ Wj) ∧
      OpModOvPair O x i j Wj Wi ∧ OpModOvPair O x j i Wi Wj ∧
      ∃ (hLi : OpModDomLiftsInto O x i Di Wi) (hLj : OpModDomLiftsInto O x j Dj Wj),
        h4IsOpModSemiOn Di Wi W (O.modAct x i) h4GermStdModAct Qi.k Fi ∧
        h4IsOpModSemiOn Ci W Wi h4GermStdModAct (O.modAct x i) Qi.kInv FiInv ∧
        h4IsOpModSemiOn Dj Wj W (O.modAct x j) h4GermStdModAct Qj.k Fj ∧
        h4IsOpModSemiOn Cj W Wj h4GermStdModAct (O.modAct x j) Qj.kInv FjInv ∧
        h4IsOpModSemiOn Cj W W h4GermStdModAct h4GermStdModAct φ₀ M ∧
        (∀ d w, opModIsAnalytic d W w → opModIsAnalytic d W (MInv w)) ∧
        (∀ d w, opModIsAnalytic d W w → opModEqOn W (MInv (M w)) w) ∧
        (∀ d w, opModIsAnalytic d W w → opModEqOn W (M (MInv w)) w) ∧
        (∀ (A' : Set H3ModQ), IsOpen A' → A' ⊆ A →
          let Wa := h1SymbolCone A'
          (∀ d v, opModIsAnalytic d Wa v →
            opModIsAnalytic d Wa (M v) ∧ opModIsAnalytic d Wa (MInv v) ∧
            opModEqOn Wa (MInv (M v)) v ∧ opModEqOn Wa (M (MInv v)) v) ∧
          (∀ d v w, opModIsAnalytic d Wa v → opModIsAnalytic d Wa w → opModEqOn Wa v w →
            opModEqOn Wa (M v) (M w) ∧ opModEqOn Wa (MInv v) (MInv w))) ∧
        (∀ (R : H1GradedRootCalibrationV1 O) (hx : x ∈ R.base)
          (I J : F1ConeCoverIdx) (z : F1QuadricPt),
          I.1 = O.modPatch i → J.1 = O.modPatch j →
          z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J →
          ∀ (hi : h1RootOpMarkV1 I z ∈ Wi) (hj : h1RootOpMarkV1 J z ∈ Wj),
          ∀ w, opModIsAnalytic 0 W w →
            ∃ (hu : opModIsAnalytic 0 Wi (FiInv (M w))) (hv : opModIsAnalytic 0 Wj (FjInv w)),
              (R.chart x hx i Di Wi _ hLi hi).rootRead (Quot.mk _ ⟨FiInv (M w),hu⟩) =
                (O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (h1RootOpMarkV1 I z).1 *
                  O.coneLocSys x I J z) *
                (R.chart x hx j Dj Wj _ hLj hj).rootRead (Quot.mk _ ⟨FjInv w,hv⟩)) ∧
        ∀ N : Set F1PhasePt, IsOpen N → f1IsConic N → h1ChosenStraighteningAxisV1 0 1 ∈ N →
          ∃ A' : Set H3ModQ, IsOpen A' ∧ 0 ∈ A' ∧ A' ⊆ A ∧
            ∀ B : Set H3ModQ, IsOpen B → B ⊆ A' →
              h4IsOpModSemiOn N (h1SymbolCone B) (h1SymbolCone B)
                h4GermStdModAct h4GermStdModAct φ₀ M


end ProjectiveTwistorEinsteinGerms.Cards

end
