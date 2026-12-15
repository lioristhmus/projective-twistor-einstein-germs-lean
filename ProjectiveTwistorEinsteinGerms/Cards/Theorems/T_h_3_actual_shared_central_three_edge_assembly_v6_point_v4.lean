module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- One actual central construction at every marked triple of the independent
atlas. The three intertwiners use the same chart comparisons and the
same retained angular labels, with true inverses, and carry the original operator associator. -/
def T_h_3_actual_shared_central_three_edge_assembly_v6_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ x ∈ W₀, OpIsLocallyStandardModuleAtV2 O x → h3PointSkyDataV4 O x ∧ ∀ (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
        (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) (I a)) →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
          (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
          (U X : Fin 3 → Set F1PhasePt)
          (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
          (V : Fin 3 → Set H3ModQ) (rZ rΘ : Fin 3 → ℝ)
          (s : Fin 3 → F1PhasePt → F1PhasePt) (st : Fin 3 → F1ZSym → F1ZSym)
          (iso isoInv : Fin 3 → OpModSec → OpModSec)
          (A : Set H3ModQ) (B D C : Fin 3 → Set F1PhasePt)
          (F FInv : Fin 3 → OpModSec → OpModSec),
          let χ := fun (a : Fin 3) (q : H3ModQ) =>
            let w := p1p1Coord β (O.modPatch (I a)) ((q+u) 0,(q+u) 1)
            (![w.1,w.2] : H3ModQ)
          let W := fun a => h1SymbolCone (χ a '' A)
          let Z := h1SymbolCone A
          let C₀ := (Q 0).k (O.COp (I 0) (I 1) (I 2))
          let M := fun a b => F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
          (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧
            IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ h4ReferenceSkyPhaseV1 0 1 ∈ U a ∧
            H1ChosenStraighteningV1 O x (I a) (p1p1Coord β (O.modPatch (I a)) (u 0,u 1))
              (V a) (rZ a) (rΘ a) (s a) (st a) (iso a) (isoInv a)) ∧
          IsOpen A ∧ (0 : H3ModQ) ∈ A ∧
          (∀ a, IsOpen (C a) ∧ f1IsConic (C a) ∧ C a ⊆ U a ∧ D a ⊆ X a ∧
            (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C a) ∧
            OpModDomLiftsInto O x (I a) (D a) (W a) ∧
            h4IsOpModSemiOn (D a) (W a) Z (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
            h4IsOpModSemiOn (C a) Z (W a) h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
            (∀ d v, opModIsAnalytic d (W a) v → opModEqOn (W a) (FInv a (F a v)) v) ∧
            (∀ d v, opModIsAnalytic d Z v → opModEqOn Z (F a (FInv a v)) v)) ∧
          (∀ a b, a ≠ b → OpModOvPair O x (I a) (I b) (W b) (W a)) ∧
          D 0 ⊆ O.O3Op (I 0) (I 1) (I 2) ∧
          W 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) ∧
          (∀ a b, a < b →
            MapsTo (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))) (D a) (D b)) ∧
          (∀ a b, D a ⊆ O.OOp (I a) (I b)) ∧
          f1ZIsAnalytic 0 (C 0) C₀ ∧ f1FirstUnitClass (C 0) C₀ ∧
          (∀ d v, opModIsAnalytic d Z v →
            opModEqOn Z (M 0 1 (M 1 2 v)) (h4GermStdModAct C₀ (M 0 2 v))) ∧
          (∀ a, IsOpen (B a) ∧ f1IsConic (B a) ∧ B a ⊆ X a ∧
            h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1) ∈ B a) ∧
          (∀ a D', IsOpen D' → f1IsConic D' → D' ⊆ B a →
            ∃ C', IsOpen C' ∧ f1IsConic C' ∧ C' ⊆ U a ∧
              MapsTo (h4CentralContactLiftV1 (G a).J (G a).d) C' D' ∧
              MapsTo (h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)) D' C' ∧
              (h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1) ∈ D' →
                h1ChosenStraighteningAxisV1 0 1 ∈ C') ∧
              ∀ A', IsOpen A' → A' ⊆ A →
                (∀ q ∈ A', ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C') →
                let W' := h1SymbolCone (χ a '' A')
                let Z' := h1SymbolCone A'
                OpModDomLiftsInto O x (I a) D' W' ∧
                h4IsOpModSemiOn D' W' Z' (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
                h4IsOpModSemiOn C' Z' W' h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                (∀ d v, opModIsAnalytic d W' v → opModEqOn W' (FInv a (F a v)) v) ∧
                ∀ d v, opModIsAnalytic d Z' v → opModEqOn Z' (F a (FInv a v)) v) ∧
          (∀ a, IsOpen (D a) ∧ f1IsConic (D a) ∧ D a ⊆ B a ∧
            MapsTo (h4CentralContactLiftV1 (G a).J (G a).d) (C a) (D a) ∧
            MapsTo (h4CentralContactLiftV1 (G a).JInv
              (fun y => ((G a).d ((G a).JInv y))⁻¹)) (D a) (C a)) ∧
          (∀ a b : Fin 3, a < b →
            ∃ MI : OpModSec → OpModSec,
              ∀ A', IsOpen A' → A' ⊆ A →
                let Z' := h1SymbolCone A'
                let φ := (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
                h4IsOpModSemiOn (C b) Z' Z' h4GermStdModAct h4GermStdModAct φ (M a b) ∧
                (∀ d v, opModIsAnalytic d Z' v →
                  opModIsAnalytic d Z' (MI v) ∧
                    opModEqOn Z' (MI (M a b v)) v ∧ opModEqOn Z' (M a b (MI v)) v) ∧
                (∀ d v w, opModIsAnalytic d Z' v → opModIsAnalytic d Z' w → opModEqOn Z' v w →
                  opModEqOn Z' (M a b v) (M a b w) ∧ opModEqOn Z' (MI v) (MI w)) ∧
                ∀ d (c : ℂ) v, opModIsAnalytic d Z' v →
                  opModEqOn Z' (MI (opModSmul c v)) (opModSmul c (MI v))) ∧
          (∀ a b : Fin 3, a < b → ∀ N : Set F1PhasePt, IsOpen N → f1IsConic N →
            h1ChosenStraighteningAxisV1 0 1 ∈ N →
            ∃ (A_N : Set H3ModQ), IsOpen A_N ∧ (0 : H3ModQ) ∈ A_N ∧ A_N ⊆ A ∧
              ∃ MI : OpModSec → OpModSec,
                ∀ A', IsOpen A' → A' ⊆ A_N →
                  let Z' := h1SymbolCone A'
                  let φ := (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
                  h4IsOpModSemiOn N Z' Z' h4GermStdModAct h4GermStdModAct φ (M a b) ∧
                  (∀ d v, opModIsAnalytic d Z' v →
                    opModIsAnalytic d Z' (MI v) ∧
                      opModEqOn Z' (MI (M a b v)) v ∧ opModEqOn Z' (M a b (MI v)) v) ∧
                  (∀ d v w, opModIsAnalytic d Z' v → opModIsAnalytic d Z' w → opModEqOn Z' v w →
                    opModEqOn Z' (M a b v) (M a b w) ∧ opModEqOn Z' (MI v) (MI w)) ∧
                  ∀ d (c : ℂ) v, opModIsAnalytic d Z' v →
                    opModEqOn Z' (MI (opModSmul c v)) (opModSmul c (MI v))) ∧
          let p := fun a => (p1p1Coord β (O.modPatch (I a)) (u 0,u 1),(1 : ℂ))
          ∃ (Ug : Fin 3 → Set F1PhasePt) (Wg : Fin 3 → Set ((ℂ × ℂ) × ℂ)),
            (∀ a, Ug a ⊆ D a ∧ Wg a ⊆ W a ∧ OpModDomLiftsInto O x (I a) (Ug a) (Wg a) ∧ p a ∈ Wg a) ∧
            ∃ E : ∀ a b : Fin 3, a < b → H1RootGermV1 O x (I b) (p b) → H1RootGermV1 O x (I a) (p a),
              (∀ a b (hab : a < b),
                ∀ (hLb : OpModDomLiftsInto O x (I b) (Ug b) (Wg b)) (hp_b : p b ∈ Wg b)
                  (hLa : OpModDomLiftsInto O x (I a) (Ug a) (Wg a)) (hp_a : p a ∈ Wg a)
                  (v : H1SymbolSection (Wg b)) (h : opModIsAnalytic 0 (Wg a) (O.tauMod x (I a) (I b) v.val)),
                E a b hab (Quot.mk _ ⟨Ug b,Wg b,hLb,hp_b,v⟩) =
                  Quot.mk _ ⟨Ug a,Wg a,hLa,hp_a,⟨O.tauMod x (I a) (I b) v.val,h⟩⟩) ∧
              ∀ v, E 0 1 (by decide) (E 1 2 (by decide) v) = E 0 2 (by decide) v

end ProjectiveTwistorEinsteinGerms.Cards
