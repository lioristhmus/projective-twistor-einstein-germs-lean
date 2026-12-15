module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S3 Helper S3.3b1b1: local `Λ_0`-preserving transition cell `(Wq, rZq, rThq, Uq, phiInv_c,
stInv_c, τ, τInv)` around any point `q ∈ V_mod ⊆ V_c`, intertwining a new geometric+operator
straightening `(phi_st, phiInv_st, straight, straightInv)` with a base chosen straightening
`(phi_c, st_c, iso_c, isoInv_c)` with principal symbol `1` on `opModGen0`, plus full local
analyticity and `ℂ`-linearity on every open subset `V ⊆ Wq`. -/
def T_h_4c2d_lorentz_family_sky_straight_cell_v1 : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι),
    (∀ j, O.UOp j ⊆ f1ConicSector) →
    OpIsLocallyStandardModuleAtV2 O x →
    ∀ (q_c : ℂ × ℂ) (V_c : Set H3ModQ) (rZ_c rTh_c : ℝ)
      (phi_c : F1PhasePt → F1PhasePt) (st_c : F1ZSym → F1ZSym)
      (iso_c isoInv_c : OpModSec → OpModSec),
      H1ChosenStraighteningV1 O x i q_c V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c →
      ∀ (V_mod : Set H3ModQ) (rZ rTh : ℝ) (U_st : Set F1PhasePt)
        (phi_st phiInv_st : F1PhasePt → F1PhasePt)
        (straight straightInv : F1ZSym → F1ZSym),
        IsOpen V_mod → V_mod ⊆ V_c → 0 < rZ → 0 < rTh →
        IsOpen U_st → f1IsConic U_st → U_st ⊆ O.UOp i →
        AnalyticOnNhd ℂ phi_st (h3Tube V_mod rZ rTh) →
        AnalyticOnNhd ℂ phiInv_st U_st →
        Set.MapsTo phi_st (h3Tube V_mod rZ rTh) U_st →
        (∀ q ∈ h3Tube V_mod rZ rTh, phiInv_st (phi_st q) = q) →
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
        ∀ q ∈ V_mod,
          ∃ (Wq : Set H3ModQ) (rZq rThq : ℝ) (Uq : Set F1PhasePt)
            (phiInv_c : F1PhasePt → F1PhasePt) (stInv_c : F1ZSym → F1ZSym)
            (τ τInv : OpModSec → OpModSec),
            IsOpen Wq ∧ q ∈ Wq ∧ Wq ⊆ V_mod ∧
            0 < rZq ∧ rZq ≤ rZ ∧ rZq ≤ rZ_c ∧
            0 < rThq ∧ rThq ≤ rTh ∧ rThq ≤ rTh_c ∧
            IsOpen Uq ∧ f1IsConic Uq ∧ Uq ⊆ O.UOp i ∧
            AnalyticOnNhd ℂ phi_c (h3Tube Wq rZq rThq) ∧
            AnalyticOnNhd ℂ phiInv_c Uq ∧
            (∀ pt ∈ h3Tube Wq rZq rThq, ∀ c : ℂ, c ≠ 0 →
              phi_c (pt.1, c • pt.2) = ((phi_c pt).1, c • (phi_c pt).2)) ∧
            (∀ z ∈ Uq, ∀ c : ℂ, c ≠ 0 →
              phiInv_c (z.1, c • z.2) = ((phiInv_c z).1, c • (phiInv_c z).2)) ∧
            Set.MapsTo phi_c (h3Tube Wq rZq rThq) Uq ∧
            Set.MapsTo phi_c (h3Tube Wq rZq rThq) U_st ∧
            Set.MapsTo phi_st (h3Tube Wq rZq rThq) Uq ∧
            (∀ pt ∈ h3Tube Wq rZq rThq, phiInv_c (phi_c pt) = pt) ∧
            (∀ z ∈ Uq, phi_c (phiInv_c z) = z) ∧
            f1IsSheafLocalOpMap (h3Tube Wq rZq rThq) Uq stInv_c phiInv_c ∧
            (∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ Uq →
              ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (stInv_c (st_c P)) P) ∧
            (∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Wq rZq rThq →
              ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st_c (stInv_c Q)) Q) ∧
            (∀ pt ∈ h1SymbolCone Wq, opModPrincipal 0 (τ opModGen0) pt.1 pt.2 = 1) ∧
            (∀ w ∈ Wq, ∃ lam : ℂ, lam ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
              phiInv_c (phi_st (![0, w 0, w 1], ![t, 0, 0])) = (![0, w 0, w 1], ![lam * t, 0, 0]) ∧
              phiInv_st (phi_c (![0, w 0, w 1], ![t, 0, 0])) = (![0, w 0, w 1], ![lam⁻¹ * t, 0, 0])) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
              IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
              0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
              0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
              V2 ⊆ V1 →
              Set.MapsTo (fun pt => phiInv_c (phi_st pt)) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
              h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
                h4GermStdModAct h4GermStdModAct (fun P => straight (stInv_c P)) τ) ∧
            (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
              IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
              0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
              0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
              V1 ⊆ V2 →
              Set.MapsTo (fun pt => phiInv_st (phi_c pt)) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
              h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
                h4GermStdModAct h4GermStdModAct (fun Q => st_c (straightInv Q)) τInv) ∧
            (∀ V1 : Set H3ModQ, IsOpen V1 → V1 ⊆ Wq →
              (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
                opModEqOn (h1SymbolCone V1) m1 m2 →
                opModEqOn (h1SymbolCone V1) (τ m1) (τ m2) ∧ opModEqOn (h1SymbolCone V1) (τInv m1) (τInv m2)) ∧
              (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
                opModEqOn (h1SymbolCone V1) (τ (opModAdd m1 m2)) (opModAdd (τ m1) (τ m2)) ∧
                opModEqOn (h1SymbolCone V1) (τInv (opModAdd m1 m2)) (opModAdd (τInv m1) (τInv m2))) ∧
              (∀ d (c : ℂ) v, opModIsAnalytic d (h1SymbolCone V1) v →
                opModEqOn (h1SymbolCone V1) (τ (opModSmul c v)) (opModSmul c (τ v)) ∧
                opModEqOn (h1SymbolCone V1) (τInv (opModSmul c v)) (opModSmul c (τInv v))) ∧
              (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
                opModIsAnalytic d (h1SymbolCone V1) (τ v) ∧ opModIsAnalytic d (h1SymbolCone V1) (τInv v)) ∧
              (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
                opModEqOn (h1SymbolCone V1) (τInv (τ v)) v ∧ opModEqOn (h1SymbolCone V1) (τ (τInv v)) v)) ∧
            f1IsSheafLocalOpMap (h3Tube Wq rZq rThq) (h3Tube Wq rZq rThq)
              (fun P => straight (stInv_c P)) (fun pt => phiInv_c (phi_st pt)) ∧
            (∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Wq rZq rThq →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Wq rZq rThq →
              Set.MapsTo (fun pt => phiInv_c (phi_st pt)) V2 V1 →
              Set.MapsTo (fun pt => phiInv_st (phi_c pt)) V1 V2 →
              (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (st_c (straightInv (straight (stInv_c P)))) P) ∧
              (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (stInv_c (st_c (straightInv Q)))) Q))

end ProjectiveTwistorEinsteinGerms.Cards

end
