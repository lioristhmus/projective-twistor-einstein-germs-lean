module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Refine the same globally framed Darboux atlas to a finite family of
moving sky supports admitting actual standard-module straightening charts. -/
def T_9_7_straightened_moving_cover_v1 : Prop :=
  ∀ (Lam : ℂ) (n0 : ℕ) (C_d : CalibratedAffineTuple (Fin n0)) (modPatch0 : Fin n0 → P1P1Chart)
    (W_sky0 : Set MPt),
    IsCalibratedAffineObject Lam C_d → h4IsDarbouxCalibratedAffine C_d →
    W_sky0 ∈ 𝓝 (0 : MPt) → IsOpen W_sky0 →
    (∀ x ∈ W_sky0, ∀ (b c : Bool) (q : ℂ × ℂ), ∃ a, modPatch0 a = (b, c) ∧ AtlasInChart C_d.O (C_d.Q x b c q) a) →
    ∃ (n1 : ℕ) (C1 : CalibratedAffineTuple (Fin n1)) (ref : Fin n1 → Fin n0) (W_good : Set MPt)
      (V : Fin n1 → Set H3ModQ) (rZ rTh : Fin n1 → ℝ)
      (φ_st φInv_st : Fin n1 → MPt → F1PhasePt → F1PhasePt)
      (straight straightInv : Fin n1 → MPt → F1ZSym → F1ZSym)
      (h_to : CalibratedAffineHom (Fin n0) (Fin n1))
      (h_from : CalibratedAffineHom (Fin n1) (Fin n0)),
      IsCalibratedAffineObject Lam C1 ∧ h4IsDarbouxCalibratedAffine C1 ∧
      h4IsCalibratedAffineFiniteRefinement C_d C1 ref ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C_d C1 h_to ∧ IsCalibratedAffineComparison C1 C_d h_from ∧
      CalibratedAffineComparisonGermEq C_d C_d (h4CompAffHom C1 h_to h_from) (idCalibratedAffineHom C_d) ∧
      CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C_d h_from h_to) (idCalibratedAffineHom C1) ∧
      W_good ∈ 𝓝 (0 : MPt) ∧ IsOpen W_good ∧ W_good ⊆ W_sky0 ∧
      (∀ x ∈ W_good, ∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ a : Fin n1,
        let τ := modPatch0 (ref a)
        (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
        AtlasInChart C1.O (C1.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) a) ∧
      (∀ x ∈ W_good, ∀ (b c : Bool) (q : ℂ × ℂ) (a : Fin n1),
        AtlasInChart C1.O (C1.Q x b c q) a →
        AtlasInChart C_d.O (C_d.Q x b c q) (ref a) ∧
        atlasCoord C1.phi (C1.Q x b c q) a = atlasCoord C_d.phi (C_d.Q x b c q) (ref a)) ∧
      (∀ x ∈ W_good, ∀ (a : Fin n1) (b c : Bool) (q : ℂ × ℂ),
        AtlasInChart C1.O (C1.Q x b c q) a →
        (b ≠ (modPatch0 (ref a)).1 → q.1 ≠ 0) ∧ (c ≠ (modPatch0 (ref a)).2 → q.2 ≠ 0)) ∧
      let modPatch := fun a => modPatch0 (ref a)
      let UOp := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C1.U a}
      (∃ Wb ∈ 𝓝 (0 : MPt), ∃ rLo rHi : ℝ, 0 < rLo ∧ rLo ≤ rHi ∧
        ∀ a b (ab1 ab2 : Bool), ∀ x ∈ Wb, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
          AtlasInChart C1.O (C1.Q x ab1 ab2 p) a → AtlasInChart C1.O (C1.Q x ab1 ab2 p) b →
          let r := h4P1RootTrans (modPatch0 (ref a)) (modPatch0 (ref b))
            (p1p1Coord (ab1, ab2) (modPatch0 (ref a)) p)
          rLo ≤ ‖r‖ ∧ ‖r‖ ≤ rHi) ∧
      ∀ x ∈ W_good, ∀ a : Fin n1,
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
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a x (straightInv a x P)) P)
end ProjectiveTwistorEinsteinGerms.Cards

end
