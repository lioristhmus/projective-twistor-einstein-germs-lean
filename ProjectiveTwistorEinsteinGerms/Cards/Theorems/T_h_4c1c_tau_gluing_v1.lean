module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C1c: Standard Germ Module Laws and Glued Transition Sheaf Automorphisms (`T_h_4c1c_tau_gluing_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out:
1. Full module-action laws for `h4GermStdModAct` on any open conic tube `(h3Tube V rZ rTh, W)`.
2. Global gluing of the framed module transitions `tau : Fin n1 → Fin n1 → OpModSec → OpModSec`
   for a straightened Darboux operator chart family at a sky point `x : MPt`, satisfying sheaf
   well-definedness, invertibility, `phiOp`-semilinearity, diagonal identity, `COp`-twisted
   triple cocycle `τ_{ab} τ_{bc} = C_{abc} · τ_{ac}`, and exact `rootTrans` principal normalization.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C1c: (1) full module-action laws for `h4GermStdModAct`; (2) glued framed
module transitions `tau_{ab}` with `COp`-twisted triple cocycle on a straightened Darboux chart
family. -/
def T_h_4c1c_tau_gluing_v1 : Prop :=
  -- (1) Standard module-action laws for h4GermStdModAct on (h3Tube V rZ rTh, W).
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (W : Set ((ℂ × ℂ) × ℂ)),
      IsOpen V → 0 < rZ → 0 < rTh →
      IsOpen W →
      (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
      (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
      let U := h3Tube V rZ rTh
      (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
        opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
        opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
      (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
      (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
          (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
      (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
          (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
      (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
        opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
          (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v)))) ∧
  -- (2) Glued framed module transitions tau_{ab} obeying τ_{ab} τ_{bc} = C_{abc} · τ_{ac}.
  (∀ (Lam : ℂ) (n1 : ℕ) (O : IndependentOperatorTuple (Fin n1)) (x : MPt) (W_x : Set MPt)
      (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
      (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
      (straight straightInv : Fin n1 → F1ZSym → F1ZSym),
      IsCalibratedAffineObject Lam (opToCalibratedAffine O) →
      h4IsDarbouxCalibratedAffine (opToCalibratedAffine O) →
      IsOpen W_x → x ∈ W_x →
      (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W_x ×ˢ Set.univ) (fun y => O.Q y.1 ab1 ab2 y.2)) →
      IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x →
      (∀ a, O.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.UY a}) →
      (∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b}) →
      (∀ a b c, O.O3Op a b c =
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b ∧
          O.phiY a b (f1PhaseToContact q) ∈ O.OY b c ∧ f1PhaseToContact q ∈ O.OY a c}) →
      (∀ a q t, (q, t) ∈ O.modDom x a ↔ t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a) →
      (∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
        (f1ContactSymplect (O.phiY a b) (O.cY a b))) →
      (∀ a P, O.phiOp a a P = P) →
      (∀ a b V_s V_t V_r,
        IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp b →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ O.OOp a b →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ O.OOp b a →
        Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) V_t V_s →
        Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (O.phiOp b a (O.phiOp a b P)) P) →
      (∀ a b c,
        f1ZIsAnalytic 0 (O.O3Op a b c) (O.COp a b c) ∧
        f1FirstUnitClass (O.O3Op a b c) (O.COp a b c) ∧
        f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp a b c)) (O.COp a b c)) f1ZOne ∧
        f1ZEqOn (O.O3Op a b c) (f1ZProd 0 0 (O.COp a b c) (f1ZAdjoint 0 (O.COp a b c))) f1ZOne) →
      (∀ a b c V_c V_a,
        IsOpen V_c → f1IsConic V_c → V_c ⊆ O.UOp c →
        IsOpen V_a → f1IsConic V_a → V_a ⊆ O.O3Op a b c →
        Set.MapsTo (f1ContactSymplect (O.phiY a c) (O.cY a c)) V_a V_c →
        ∀ m P, f1ZIsAnalytic m V_c P →
          f1ZEqOn V_a (O.phiOp a b (O.phiOp b c P))
            (f1ZProd m 0 (f1ZProd 0 m (O.COp a b c) (O.phiOp a c P)) (f1ZAdjoint 0 (O.COp a b c)))) →
      (∀ a P v, O.modAct x a P v = h4GermStdModAct (straight a P) v) →
      (∀ a b q, O.rootTrans a b x (O.modPatch a).1 (O.modPatch a).2 q =
        h4P1RootTrans (O.modPatch a) (O.modPatch b) q) →
      (∀ a : Fin n1,
        IsOpen (V_st a) ∧ 0 < rZ_st a ∧ 0 < rTh_st a ∧
        (∀ q, AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V_st a) ∧
        AnalyticOnNhd ℂ (φ_st a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
        AnalyticOnNhd ℂ (φInv_st a) (O.UOp a) ∧
        Set.MapsTo (φInv_st a) (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
        (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), φ_st a q ∈ f1ConicSector ∧ φInv_st a (φ_st a q) = q) ∧
        (∀ w ∈ O.UOp a, φ_st a (φInv_st a w) = w) ∧
        (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ c : ℂ, c ≠ 0 →
          φ_st a (q.1, c • q.2) = ((φ_st a q).1, c • (φ_st a q).2)) ∧
        (∀ w ∈ O.UOp a, ∀ c : ℂ, c ≠ 0 →
          φInv_st a (w.1, c • w.2) = ((φInv_st a w).1, c • (φInv_st a w).2)) ∧
        (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ v : F1PhasePt,
          ∑ m : Fin 3, (φ_st a q).2 m * (fderiv ℂ (φ_st a) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
        (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a →
          ∃ t' : ℂ, t' ≠ 0 ∧ φ_st a q = f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a) t') ∧
        f1IsSheafLocalOpMap (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (straight a) (φ_st a) ∧
        f1IsSheafLocalOpMap (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (O.UOp a) (straightInv a) (φInv_st a) ∧
        (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp a →
          IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
          Set.MapsTo (φ_st a) V_t V_s → Set.MapsTo (φInv_st a) V_r V_t →
          ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv a (straight a P)) P) ∧
        (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ O.UOp a →
          IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
          Set.MapsTo (φInv_st a) V_r V_t → Set.MapsTo (φ_st a) V_i V_r →
          ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a (straightInv a P)) P)) →
      ∃ tau : Fin n1 → Fin n1 → OpModSec → OpModSec,
        (∀ a b W_src W_tgt, OpModOvPair O x a b W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau a b m1) (tau a b m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_tgt (tau a b (opModAdd m1 m2)) (opModAdd (tau a b m1) (tau a b m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
            opModEqOn W_tgt (tau a b (opModSmul c v)) (opModSmul c (tau a b v))) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau a b v))) ∧
        (∀ a b, ∃ inv : OpModSec → OpModSec,
          ∀ W_src W_tgt, OpModOvPair O x a b W_src W_tgt → OpModOvPair O x b a W_tgt W_src →
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
              opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (tau a b v)) v) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (tau a b (inv v)) v)) ∧
        (∀ a b U_src U_tgt W_src W_tgt,
          OpModOvPair O x a b W_src W_tgt →
          OpModDomLiftsInto O x b U_src W_src →
          OpModDomLiftsInto O x a U_tgt W_tgt →
          U_tgt ⊆ O.OOp a b →
          Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) U_tgt U_src →
          ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
            opModEqOn W_tgt (tau a b (O.modAct x b P v)) (O.modAct x a (O.phiOp a b P) (tau a b v))) ∧
        (∀ a W d v, OpModOvPair O x a a W W → opModIsAnalytic d W v → opModEqOn W (tau a a v) v) ∧
        (∀ a b c W_k W_3,
          IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_k) →
          W_k ⊆ opModDomOv O x c b ∩ opModDomOv O x c a →
          IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_3) →
          W_3 ⊆ opModDom3 O x a b c →
          (∀ pt ∈ W_3, (p1p1Coord (O.modPatch a) (O.modPatch c) pt.1, pt.2) ∈ W_k) →
          ∀ d v, opModIsAnalytic d W_k v →
            opModEqOn W_3 (tau a b (tau b c v)) (O.modAct x a (O.COp a b c) (tau a c v))) ∧
        (∀ a b (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x a b →
          opModPrincipal 0 (tau a b opModGen0) q t = O.rootTrans a b x (O.modPatch a).1 (O.modPatch a).2 q))

end ProjectiveTwistorEinsteinGerms.Cards

end
