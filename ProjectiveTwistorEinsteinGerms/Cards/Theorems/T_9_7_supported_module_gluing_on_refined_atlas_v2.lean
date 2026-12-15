module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Glue the order-zero supported modules on a specified straightened
Darboux atlas. The semilinear maps and their triple law use the supplied
operator comparisons and associators on that same atlas. On a prescribed
open sky domain keep the pointwise symbol law, canonical and flat factors,
and identity standardizations over all relatively compact angular windows. -/
def T_9_7_supported_module_gluing_on_refined_atlas_v2 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (C1 : CalibratedAffineTuple (Fin n))
    (modPatch : Fin n → P1P1Chart) (W : Set MPt)
    (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ)
    (V : Fin n → Set H3ModQ) (rZ rTh : Fin n → ℝ)
    (φ_st φInv_st : Fin n → MPt → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n → MPt → F1ZSym → F1ZSym)
    (phiOp : Fin n → Fin n → F1ZSym → F1ZSym) (COp : Fin n → Fin n → Fin n → F1ZSym),
    IsCalibratedAffineObject Lam C1 → h4IsDarbouxCalibratedAffine C1 →
    W ∈ 𝓝 (0 : MPt) → IsOpen W →
    (∀ b c, IsAtlasHolOn C1.O C1.phi (W ×ˢ Set.univ) (fun y => C1.Q y.1 b c y.2)) →
    (∀ x ∈ W, IsSkyAt C1.O C1.phi C1.alpha C1.c C1.Q x) →
    (∀ x ∈ W, ∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ a : Fin n,
      let τ := modPatch a
      (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
      AtlasInChart C1.O (C1.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) a) →
    (∀ x ∈ W, ∀ (a : Fin n) (ab1 ab2 : Bool) (q : ℂ × ℂ),
      AtlasInChart C1.O (C1.Q x ab1 ab2 q) a →
      (ab1 ≠ (modPatch a).1 → q.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → q.2 ≠ 0)) →
    (∀ (a : Fin n) (x : MPt) (q : ℂ × ℂ), x ∈ W →
      AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 q) a →
      AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) (x, q) ∧ skyFrame x a q ≠ 0) →
    (∀ x : MPt, ∀ a b : Fin n, ∀ q : ℂ × ℂ, x ∈ W →
      let σ := modPatch a
      let τ := modPatch b
      (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
      AtlasInChart C1.O (C1.Q x σ.1 σ.2 q) a → AtlasInChart C1.O (C1.Q x σ.1 σ.2 q) b →
      C1.c a b (atlasCoord C1.phi (C1.Q x σ.1 σ.2 q) a) * skyFrame x a q =
        h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) →
    (∃ Wb ∈ 𝓝 (0 : MPt), ∃ rLo rHi : ℝ, 0 < rLo ∧ rLo ≤ rHi ∧
      ∀ a b (ab1 ab2 : Bool), ∀ x ∈ Wb, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart C1.O (C1.Q x ab1 ab2 p) a → AtlasInChart C1.O (C1.Q x ab1 ab2 p) b →
        let r := h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (ab1,ab2) (modPatch a) p)
        rLo ≤ ‖r‖ ∧ ‖r‖ ≤ rHi) →
    let UOp := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.U a}
    let OOp := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b}
    let O3Op := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.O a b ∧
      C1.phi a b (f1PhaseToContact q) ∈ C1.O b c ∧ f1PhaseToContact q ∈ C1.O a c}
    let A := fun a b => f1ContactSymplect (C1.phi a b) (C1.c a b)
    let O4Op := fun a b c d => {q ∈ O3Op a b c | q ∈ O3Op a c d ∧ q ∈ O3Op a b d ∧ A a b q ∈ O3Op b c d}

    f1IsStructuredQuantization UOp OOp O3Op O4Op phiOp COp (opClassicalSymbolMap C1.phi C1.c) →
    (∀ a b, f1IsSheafLocalOpMap (UOp b) (OOp a b) (phiOp a b) (A a b)) →
    (∀ a P, phiOp a a P = P) →
    (∀ a b c, f1ZIsAnalytic 0 (O3Op a b c) (COp a b c) ∧ f1FirstUnitClass (O3Op a b c) (COp a b c) ∧
      f1ZEqOn (O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 (COp a b c)) (COp a b c)) f1ZOne ∧
      f1ZEqOn (O3Op a b c) (f1ZProd 0 0 (COp a b c) (f1ZAdjoint 0 (COp a b c))) f1ZOne) →
    (∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ UOp c →
      IsOpen Y → f1IsConic Y → Y ⊆ O3Op a b c → MapsTo (A a c) Y X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (phiOp a b (phiOp b c P))
        (f1ZProd m 0 (f1ZProd 0 m (COp a b c) (phiOp a c P)) (f1ZAdjoint 0 (COp a b c)))) →
    (∀ a b X Y, IsOpen X → f1IsConic X → X ⊆ UOp b →
      IsOpen Y → f1IsConic Y → Y ⊆ OOp b a → Y ⊆ X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (phiOp b a (phiOp a b P)) P) →
    (∀ x ∈ W, ∀ a : Fin n,
      IsOpen (V a) ∧ IsPreconnected (V a) ∧
      0 < rZ a ∧ 0 < rTh a ∧
      (∀ q, AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V a) ∧
      AnalyticOnNhd ℂ (φ_st a x) (h3Tube (V a) (rZ a) (rTh a)) ∧
      AnalyticOnNhd ℂ (φInv_st a x) (UOp a) ∧
      Set.MapsTo (φInv_st a x) (UOp a) (h3Tube (V a) (rZ a) (rTh a)) ∧
      (∀ q ∈ h3Tube (V a) (rZ a) (rTh a),
        φ_st a x q ∈ f1ConicSector ∧ φInv_st a x (φ_st a x q) = q) ∧
      (∀ w ∈ UOp a, φ_st a x (φInv_st a x w) = w) ∧
      (∀ q ∈ h3Tube (V a) (rZ a) (rTh a), ∀ c : ℂ, c ≠ 0 →
        φ_st a x (q.1, c • q.2) = ((φ_st a x q).1, c • (φ_st a x q).2)) ∧
      (∀ w ∈ UOp a, ∀ c : ℂ, c ≠ 0 →
        φInv_st a x (w.1, c • w.2) = ((φInv_st a x w).1, c • (φInv_st a x w).2)) ∧
      (∀ q ∈ h3Tube (V a) (rZ a) (rTh a), ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ_st a x q).2 m * (fderiv ℂ (φ_st a x) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ h3Tube (V a) (rZ a) (rTh a) ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 q2) a →
        ∃ t' : ℂ, t' ≠ 0 ∧ φ_st a x q = f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 q2) a) t') ∧
      f1IsSheafLocalOpMap (UOp a) (h3Tube (V a) (rZ a) (rTh a))
        (straight a x) (φ_st a x) ∧
      f1IsSheafLocalOpMap (h3Tube (V a) (rZ a) (rTh a)) (UOp a)
        (straightInv a x) (φInv_st a x) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ UOp a →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V a) (rZ a) (rTh a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ_st a x) V_t V_s → Set.MapsTo (φInv_st a x) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv a x (straight a x P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V a) (rZ a) (rTh a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ UOp a →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (φInv_st a x) V_r V_t → Set.MapsTo (φ_st a x) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a x (straightInv a x P)) P)) →
    ∃ O : IndependentOperatorTuple (Fin n),
      opToCalibratedAffine O = C1 ∧ O.phiOp = phiOp ∧ O.COp = COp ∧
      O.UOp = UOp ∧ O.OOp = OOp ∧ O.O3Op = O3Op ∧ O.O4Op = O4Op ∧
      O.modPatch = modPatch ∧ O.skyFrame = skyFrame ∧
      (∀ x a P v, O.modAct x a P v = h4GermStdModAct (straight a x P) v) ∧
      (∀ a b x ab1 ab2 q, O.rootTrans a b x ab1 ab2 q =
        h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (ab1,ab2) (modPatch a) q)) ∧
      (∀ a b, O.u1Torsor a b = f1UnitOfNeg1 (fun q =>
        C1.c a b (f1PhaseToContact q) * (q.2 0)⁻¹ * C1.a a b (f1PhaseToContact q))) ∧
      IsIndependentOperatorObjectV2 Lam O ∧ h4HasOrder0SymbolLaw O ∧
      O.coneLocSys = (fun _ => f1TrivialConeLocalSystem) ∧ O.coneFrame = (fun _ => 1) ∧
      O.baseCanonFactor = (fun _ _ _ => 1) ∧
      O.rootSquareId = (fun a b x l m q => (O.rootTrans a b x l m q) ^ 2) ∧
      O.totalCanonCocycle = O.rootSquareId ∧
      O.modDom = (fun x i => {p | p.2 ≠ 0 ∧
        AtlasInChart C1.O (C1.Q x (modPatch i).1 (modPatch i).2 p.1) i}) ∧
      ∀ x ∈ W, OpIsLocallyStandardModuleAtV2 O x ∧ h4HasOrder0SymbolLawAt O x ∧
        ∀ i (q : ℂ × ℂ) (D : Set H3ModQ),
          IsOpen D → IsPreconnected D → (![q.1, q.2] : H3ModQ) ∈ D →
          IsCompact (closure D) →
          (∀ z ∈ closure D, ((z 0,z 1),(1 : ℂ)) ∈ O.modDom x i) →
          ∃ r θ, H1ChosenStraighteningV1 O x i q D r θ (φ_st i x) (straight i x) id id

end ProjectiveTwistorEinsteinGerms.Cards

end
