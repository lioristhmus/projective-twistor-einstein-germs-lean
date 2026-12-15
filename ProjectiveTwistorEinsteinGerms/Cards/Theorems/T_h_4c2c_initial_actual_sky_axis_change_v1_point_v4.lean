module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

/-- At the central sky, recover the angular change, nonzero radial multiplier and
coordinate half-form root from the given labelled graph and the same old straightening. -/
def T_h_4c2c_initial_actual_sky_axis_change_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∀ (x₀ : MPt), h3PointSkyDataV4 O x₀ →
    ∀ (β : P1P1Chart) (u₀ : H3ModQ) (i : ι)
      (G : H4CentralLabelledSkyGraphV1 O x₀ β.1 β.2 u₀ i)
      (U X : Set F1PhasePt) (_Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X),
    IsOpen U → f1IsConic U → h1ChosenStraighteningAxisV1 0 1 ∈ U →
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
    ∃ (V' : Set H3ModQ) (rZ' rTh' : ℝ)
      (P_s : H1ChosenStraighteningPhaseInverseV1 V' rZ' rTh' s)
      (_K_s : H1ChosenStraighteningOperatorInverseV1 P_s straight)
      (r : ℝ),
      IsOpen V' ∧ IsPreconnected V' ∧ V' ⊆ V ∧ rZ' ≤ rZ ∧ rTh' ≤ rTh ∧
      0 < rZ' ∧ 0 < rTh' ∧ 0 < r ∧ (![q₀.1,q₀.2] : H3ModQ) ∈ V' ∧ P_s.U ⊆ O.UOp i ∧
      (∀ q ∈ V', ∀ t : ℂ, t ≠ 0 → ((q 0,q 1),t) ∈ O.modDom x₀ i) ∧
      let V_c := ball (0 : H3ModQ) r
      let ell := fun w => (s (h1ChosenStraighteningAxisV1 w 1)).2 0
      let omega := fun q => (G.d (0,q,0) * ell (χ q))⁻¹
      MapsTo χ V_c V' ∧ AnalyticOnNhd ℂ χ V_c ∧ AnalyticOnNhd ℂ χInv (χ '' V_c) ∧
      AnalyticOnNhd ℂ ell V' ∧ (∀ w ∈ V', ell w ≠ 0) ∧
      AnalyticOnNhd ℂ omega V_c ∧ AnalyticOnNhd ℂ J V_c ∧
      (∀ q ∈ V_c, (0,q,0) ∈ G.CNew ∧ χInv (χ q) = q ∧ omega q ≠ 0 ∧ J q ≠ 0 ∧
        J q ^ 2 =
         (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
          fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0])) ∧
      ∀ q ∈ V_c, ∀ t : ℂ, t ≠ 0 →
        let a := h1ChosenStraighteningAxisV1 q t
        let b := h1ChosenStraighteningAxisV1 (χ q) (omega q * t)
        a ∈ U ∧ b ∈ h3Tube V' rZ' rTh' ∧
        j a ∈ X ∩ P_s.U ∧ s b = j a ∧ P_s.inv (j a) = b ∧
        h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹) (s b) = a

end ProjectiveTwistorEinsteinGerms.Cards
