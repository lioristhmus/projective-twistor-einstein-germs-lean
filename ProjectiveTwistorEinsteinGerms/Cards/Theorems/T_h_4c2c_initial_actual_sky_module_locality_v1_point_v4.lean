module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

/-- At the central sky, recover the angular change, nonzero radial multiplier and
initial module comparison for the given labelled graph, quantization and old straightening. -/
def T_h_4c2c_initial_actual_sky_module_locality_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∀ (x₀ : MPt), h3PointSkyDataV4 O x₀ →
    ∀ (β : P1P1Chart) (u₀ : H3ModQ) (i : ι)
      (G : H4CentralLabelledSkyGraphV1 O x₀ β.1 β.2 u₀ i)
      (U X : Set F1PhasePt) (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X),
    IsOpen U → f1IsConic U → IsOpen X → f1IsConic X →
    h1ChosenStraighteningAxisV1 0 1 ∈ U →
    (β.1 ≠ (O.modPatch i).1 → u₀ 0 ≠ 0) →
    (β.2 ≠ (O.modPatch i).2 → u₀ 1 ≠ 0) →
    let σ := O.modPatch i
    let q₀ := p1p1Coord β σ (u₀ 0,u₀ 1)
    let χ := fun q : H3ModQ =>
      let w := p1p1Coord β σ ((q+u₀) 0,(q+u₀) 1)
      (![w.1,w.2] : H3ModQ)
    let χInv := fun w : H3ModQ =>
      let q := p1p1Coord σ β (w 0,w 1)
      (![q.1,q.2] : H3ModQ) - u₀
    let j := h4CentralContactLiftV1 G.J G.d
    let J := fun q : H3ModQ => h4P1RootTrans β σ ((q+u₀) 0,(q+u₀) 1)
    ∀ (V : Set H3ModQ) (rZ rTh : ℝ) (s : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
    H1ChosenStraighteningV1 O x₀ i q₀ V rZ rTh s straight iso isoInv →
    ∃ (V_old : Set H3ModQ) (rZ_old rTh_old : ℝ)
      (P_s : H1ChosenStraighteningPhaseInverseV1 V_old rZ_old rTh_old s)
      (K_s : H1ChosenStraighteningOperatorInverseV1 P_s straight)
      (V_s V_t : Set H3ModQ) (rZ_s rTh_s rZ_t rTh_t : ℝ)
      (τ τInv : OpModSec → OpModSec),
      let jInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
      let Φ := P_s.inv ∘ j
      let ΦInv := jInv ∘ s
      let ψ := Q.k ∘ K_s.inv
      let ψInv := straight ∘ Q.kInv
      let ell := fun w => (s (h1ChosenStraighteningAxisV1 w 1)).2 0
      let omega := fun q => (G.d (0,q,0) * ell (χ q))⁻¹
      let F := τ ∘ iso
      let FInv := isoInv ∘ τInv
      let T_s := h3Tube V_s rZ_s rTh_s
      let T_t := h3Tube V_t rZ_t rTh_t
      IsOpen V_s ∧ IsOpen V_t ∧ V_s ⊆ V ∧ (χ 0) ∈ V_s ∧ 0 ∈ V_t ∧
      0 < rZ_s ∧ rZ_s ≤ rZ ∧ 0 < rTh_s ∧ rTh_s ≤ rTh ∧ 0 < rZ_t ∧ 0 < rTh_t ∧
      T_s ⊆ h3Tube V_old rZ_old rTh_old ∧ T_t ⊆ U ∧ P_s.U ⊆ O.UOp i ∧
      MapsTo s T_s P_s.U ∧ MapsTo j T_t (X ∩ P_s.U) ∧ MapsTo Φ T_t T_s ∧
      AnalyticOnNhd ℂ Φ T_t ∧ AnalyticOnNhd ℂ ΦInv T_s ∧
      (∀ p ∈ T_t, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2)) ∧
      (∀ p ∈ T_s, ∀ c : ℂ, c ≠ 0 → ΦInv (p.1,c • p.2) = ((ΦInv p).1,c • (ΦInv p).2)) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        let a := h1ChosenStraighteningAxisV1 q t
        let b := h1ChosenStraighteningAxisV1 (χ q) (omega q * t)
        s b = j a ∧ Φ a = b ∧ ΦInv b = a ∧
        χInv (χ q) = q ∧ J q ≠ 0 ∧
        J q ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
            fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0])) ∧
      f1IsSheafLocalOpMap T_s T_t ψ Φ ∧ f1IsSheafLocalOpMap T_t T_s ψInv ΦInv ∧
      (∀ Us Ut, IsOpen Us → f1IsConic Us → Us ⊆ T_s →
        IsOpen Ut → f1IsConic Ut → Ut ⊆ T_t → MapsTo Φ Ut Us → MapsTo ΦInv Us Ut →
        (∀ m P, f1ZIsAnalytic m Us P → f1ZEqOn Us (ψInv (ψ P)) P) ∧
        (∀ m P, f1ZIsAnalytic m Ut P → f1ZEqOn Ut (ψ (ψInv P)) P)) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        opModPrincipal 0 (τ opModGen0) (q 0,q 1) t = J q) ∧
      (∃ S A : Set H3ModQ, IsOpen S ∧ IsOpen A ∧ χ 0 ∈ S ∧ 0 ∈ A ∧
        S ⊆ V_s ∧ A ⊆ V_t ∧ MapsTo χ A S ∧ MapsTo χInv S A) ∧
      ∀ (S A : Set H3ModQ) (zS θS zA θA : ℝ),
        IsOpen S → S ⊆ V_s → IsOpen A → A ⊆ V_t →
        0 < zS → zS ≤ rZ_s → 0 < θS → θS ≤ rTh_s →
        0 < zA → zA ≤ rZ_t → 0 < θA → θA ≤ rTh_t →
        let W_s : Set ((ℂ × ℂ) × ℂ) :=
          {p | (![p.1.1,p.1.2] : H3ModQ) ∈ S ∧ p.2 ≠ 0}
        let W_t : Set ((ℂ × ℂ) × ℂ) :=
          {p | (![p.1.1,p.1.2] : H3ModQ) ∈ A ∧ p.2 ≠ 0}
        (MapsTo χ A S → MapsTo Φ (h3Tube A zA θA) (h3Tube S zS θS) →
          h4IsOpModSemiOn (h3Tube S zS θS) W_s W_t
            h4GermStdModAct h4GermStdModAct ψ τ) ∧
        (MapsTo χInv S A → MapsTo ΦInv (h3Tube S zS θS) (h3Tube A zA θA) →
          h4IsOpModSemiOn (h3Tube A zA θA) W_t W_s
            h4GermStdModAct h4GermStdModAct ψInv τInv) ∧
        (∀ D : Set F1PhasePt, IsOpen D → f1IsConic D → D ⊆ P_s.U →
          MapsTo s (h3Tube S zS θS) D →
          MapsTo χ A S → MapsTo Φ (h3Tube A zA θA) (h3Tube S zS θS) →
          h4IsOpModSemiOn D W_s W_t (O.modAct x₀ i) h4GermStdModAct Q.k F) ∧
        (MapsTo χ A S → MapsTo χInv S A → ∀ d v, opModIsAnalytic d W_s v →
          opModEqOn W_s (FInv (F v)) v) ∧
        (MapsTo χInv S A → MapsTo ΦInv (h3Tube S zS θS) (h3Tube A zA θA) →
          (∀ d v w, opModIsAnalytic d W_t v → opModIsAnalytic d W_t w →
            opModEqOn W_t v w → opModEqOn W_s (FInv v) (FInv w)) ∧
          (∀ d v w, opModIsAnalytic d W_t v → opModIsAnalytic d W_t w →
            opModEqOn W_s (FInv (opModAdd v w)) (opModAdd (FInv v) (FInv w))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_t v →
            opModEqOn W_s (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
          (∀ d w, opModIsAnalytic d W_t w → opModIsAnalytic d W_s (FInv w))) ∧
        (MapsTo χ A S → MapsTo χInv S A → ∀ d w, opModIsAnalytic d W_t w →
          opModEqOn W_t (F (FInv w)) w) ∧
        (MapsTo χ A S → MapsTo Φ (h3Tube A zA θA) (h3Tube S zS θS) →
          ∀ v, opModIsAnalytic 0 W_s v → ∀ q ∈ A, ∀ t : ℂ, t ≠ 0 →
          opModPrincipal 0 (F v) (q 0,q 1) t =
            J q * opModPrincipal 0 (iso v) (χ q 0,χ q 1) (omega q * t)) ∧
        (MapsTo χ A S → MapsTo Φ (h3Tube A zA θA) (h3Tube S zS θS) →
          ∀ (X_r : Set MPt) (V_r : Set H3ModQ)
            (C : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) (fun _ => x₀)
              i X_r V_r (fun _ => iso)) (hx : x₀ ∈ X_r),
          ∀ q ∈ A, ∀ t : ℂ, t ≠ 0 →
          let p := (((χ q) 0,(χ q) 1),omega q * t)
          ∀ (hp : p ∈ h1SymbolCone V_r)
            (v : H1RootGermRepV1 O x₀ i p), v.W ⊆ h1SymbolCone V_r →
            opModIsAnalytic 0 W_s v.rep.val →
            C.frame.line (x₀,χ q) ((J q)⁻¹ * opModPrincipal 0 (F v.rep.val) (q 0,q 1) t) =
              h1GermAngularReadV1 C x₀ hx p hp (Quot.mk _ v))

end ProjectiveTwistorEinsteinGerms.Cards

end
