module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S3 Helper S3.3b1b:
1. Sheaf-glued fiberwise module straightening `(iso, isoInv)` on an entire fixed open preconnected
   angular domain `V_mod ⊆ V_c`, matching a new geometric+operator straightening
   `(phi_st, phiInv_st, straight, straightInv)` against a base chosen straightening
   `(phi_c, st_c, iso_c, isoInv_c)` with exact principal-symbol ratio `1` at order `0`.
2. Refinement transfer of `H1ChosenStraighteningV1` from `O` to any finite operator refinement
   `R` (`IsOpFiniteRefinementV2 O R ref`) whenever `phi_st` lands in `R.UOp a` and `V_mod` stays
   in `R.modDom 0 a`. -/
def T_h_4c2d_lorentz_family_sky_straight_mod_v1 : Prop :=
  -- (1) Full fixed-domain sheaf-glued `(iso, isoInv)` with exact order-0 principal-symbol match.
  (∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι),
    (∀ j, O.UOp j ⊆ f1ConicSector) →
    OpIsLocallyStandardModuleAtV2 O x →
    ∀ (q_c : ℂ × ℂ) (V_c : Set H3ModQ) (rZ_c rTh_c : ℝ)
      (phi_c : F1PhasePt → F1PhasePt) (st_c : F1ZSym → F1ZSym)
      (iso_c isoInv_c : OpModSec → OpModSec),
      H1ChosenStraighteningV1 O x i q_c V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c →
      ∀ (q0 : ℂ × ℂ) (V_mod : Set H3ModQ) (rZ rTh : ℝ) (U_st : Set F1PhasePt)
        (phi_st phiInv_st : F1PhasePt → F1PhasePt)
        (straight straightInv : F1ZSym → F1ZSym),
        IsOpen V_mod → IsPreconnected V_mod → (![q0.1, q0.2] : H3ModQ) ∈ V_mod →
        V_mod ⊆ V_c → 0 < rZ → 0 < rTh →
        IsOpen U_st → f1IsConic U_st → U_st ⊆ O.UOp i →
        AnalyticOnNhd ℂ phi_st (h3Tube V_mod rZ rTh) →
        AnalyticOnNhd ℂ phiInv_st U_st →
        Set.MapsTo phi_st (h3Tube V_mod rZ rTh) U_st →
        Set.MapsTo phiInv_st U_st (h3Tube V_mod rZ rTh) →
        (∀ q ∈ h3Tube V_mod rZ rTh, phiInv_st (phi_st q) = q) →
        (∀ z ∈ U_st, phi_st (phiInv_st z) = z) →
        (∀ q ∈ h3Tube V_mod rZ rTh, ∀ c : ℂ, c ≠ 0 →
          phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2)) →
        (∀ z ∈ U_st, ∀ c : ℂ, c ≠ 0 →
          phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2)) →
        (∀ q ∈ h3Tube V_mod rZ rTh, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a =
            ∑ a : Fin 3, q.2 a * v.1 a) →
        (∀ q ∈ h3Tube V_mod rZ rTh ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧
            phi_st q = f1ContactToPhase
              (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') →
        f1IsSheafLocalOpMap (O.UOp i) (h3Tube V_mod rZ rTh) straight phi_st →
        f1IsSheafLocalOpMap (h3Tube V_mod rZ rTh) U_st straightInv phiInv_st →
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st →
          ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P) →
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod rZ rTh →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) →
        ∃ (iso isoInv : OpModSec → OpModSec),
          H1ChosenStraighteningV1 O x i q0 V_mod rZ rTh phi_st straight iso isoInv ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
            ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (iso v) pt.1 pt.2 = opModPrincipal 0 (iso_c v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
            ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (iso_c (isoInv w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) ∧
  -- (2) Refinement transfer of `H1ChosenStraighteningV1` from `O` to `R`.
  (∀ {ι κ : Type} [Fintype κ] (Lam : ℂ)
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι),
    IsIndependentOperatorObjectV2 Lam O →
    IsIndependentOperatorObjectV2 Lam R →
    IsOpFiniteRefinementV2 O R ref →
    ∀ (a : κ) (q0 : ℂ × ℂ) (V : Set H3ModQ) (rZ rTh : ℝ)
      (phi_st : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym)
      (iso isoInv : OpModSec → OpModSec),
      H1ChosenStraighteningV1 O 0 (ref a) q0 V rZ rTh phi_st straight iso isoInv →
      Set.MapsTo phi_st (h3Tube V rZ rTh) (R.UOp a) →
      (∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ R.modDom 0 a) →
      H1ChosenStraighteningV1 R 0 a q0 V rZ rTh phi_st straight iso isoInv)

end ProjectiveTwistorEinsteinGerms.Cards

end
