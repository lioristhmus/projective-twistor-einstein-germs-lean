module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a2b1: Fiberwise Sky-Incidence Identification &
`ψ_std`-Semilinearity of `B` (`T_h_4c2d_lorentz_family_local_b_semi_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given a fiberwise pair `(R, R_bar, J_rev, JOp, jMod)` equipped with target straightening
`(phi_st, straight, iso, isoInv)` on `V_t'` and invertible barred source straightening
`(phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar, iso_bar, isoInv_bar)` on
`conjAng ⁻¹' V_s'`, together with the base sky map `(χ, lam)` of `Φ_std`:
1. Proves sky incidence `AtlasMapsTo` at `(χ q, q)` and the exact contact-unit ratio
   `(Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0]))).2 0 = J_rev.unit i j y_s * (phi_st ...).2 0`
   for every `q ∈ V_t'`;
2. Proves that `B v := iso (jMod (opModSecConj (isoInv_bar (opModSecConj v))))` satisfies
   `h4IsOpModSemiOn (h3Tube V1' rZ1' rTh1') (h1SymbolCone V1') (h1SymbolCone V2')
     h4GermStdModAct h4GermStdModAct ψ_std B` on every compatible subchart `(V1', V2', ...)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a2b1: fiberwise sky-incidence + contact-unit ratio and sheaf-local
`ψ_std`-semilinearity of `B`. -/
def T_h_4c2d_lorentz_family_local_b_semi_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ {n : ℕ} (i j : Fin n) (Lam LamBar : ℂ)
    (R R_bar : IndependentOperatorTuple (Fin n))
    (J_rev : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : F1ZSym → F1ZSym) (jMod : OpModSec → OpModSec)
    (V_t' V_s' : Set H3ModQ) (q₀_tgt q₀_src_raw : H3ModQ)
    (rZ_t' rTh_t' rZ_s' rTh_s' : ℝ) (U_s U_J_tgt : Set F1PhasePt)
    (phi_st : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym)
    (iso isoInv : OpModSec → OpModSec)
    (phi_st_bar phiInv_st_bar : F1PhasePt → F1PhasePt)
    (straight_bar straightInv_bar : F1ZSym → F1ZSym)
    (iso_bar isoInv_bar : OpModSec → OpModSec)
    (χ : H3ModQ → H3ModQ) (lam : H3ModQ → ℂ),
    let Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
    let Φ_J : F1PhasePt → F1PhasePt := opCompPhaseMap Rbar J_rev i j
    let swapConjPhase : F1PhasePt → F1PhasePt :=
      fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
                ![star (q.2 0), star (q.2 2), star (q.2 1)])
    let Φ_std : F1PhasePt → F1PhasePt :=
      fun pt => swapConjPhase (phiInv_st_bar (g5ConjPhasePt (Φ_J (phi_st pt))))
    let ψ_std : F1ZSym → F1ZSym :=
      fun S => straight (JOp (f1ZConj (straightInv_bar (h4LinearBaseOp swapM (f1ZConj S)))))
    let B : OpModSec → OpModSec :=
      fun v => iso (jMod (opModSecConj (isoInv_bar (opModSecConj v))))
    IsOpen V_t' → IsOpen V_s' →
    0 < rZ_t' → 0 < rTh_t' → 0 < rZ_s' → 0 < rTh_s' →
    IsOpen U_s → f1IsConic U_s → IsOpen U_J_tgt → f1IsConic U_J_tgt →
    ContinuousOn Φ_J U_J_tgt →
    IsIndependentOperatorObjectV2 Lam R →
    IsIndependentOperatorObjectV2 Lam Rbar →
    IsIndependentOperatorObjectV2 LamBar R_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev →
    J_rev.base 0 = 0 →
    U_J_tgt ⊆ opCompDtgt Rbar R J_rev i j →
    f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i j) JOp Φ_J →
    U_s ⊆ R_bar.UOp i →
    Set.MapsTo phi_st (h3Tube V_t' rZ_t' rTh_t') U_J_tgt →
    Set.MapsTo (fun pt => Φ_J (phi_st pt)) (h3Tube V_t' rZ_t' rTh_t') (f1ConjPhaseSet U_s) →
    h1SymbolCone V_t' ⊆ opCompModDtgtV2 Rbar R J_rev i j →
    h1SymbolCone V_s' ⊆ opCompModDsrcV2 Rbar R J_rev i j →
    (∀ q ∈ V_t', χ q ∈ V_s' ∧ lam q ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 →
        Φ_std (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])) →
    H1ChosenStraighteningV1 R 0 j (q₀_tgt 0, q₀_tgt 1) V_t' rZ_t' rTh_t'
      phi_st straight iso isoInv →
    H1ChosenStraighteningV1 R_bar 0 i (q₀_src_raw 0, q₀_src_raw 1) (conjAng ⁻¹' V_s') rZ_s' rTh_s'
      phi_st_bar straight_bar iso_bar isoInv_bar →
    ContinuousOn phiInv_st_bar U_s →
    Set.MapsTo phi_st_bar (h3Tube (conjAng ⁻¹' V_s') rZ_s' rTh_s') U_s →
    (∀ pt ∈ h3Tube (conjAng ⁻¹' V_s') rZ_s' rTh_s', phiInv_st_bar (phi_st_bar pt) = pt) →
    (∀ z ∈ U_s, phi_st_bar (phiInv_st_bar z) = z) →
    (∀ z ∈ U_s, ∀ c : ℂ, c ≠ 0 →
      phiInv_st_bar (z.1, c • z.2) = ((phiInv_st_bar z).1, c • (phiInv_st_bar z).2)) →
    f1IsSheafLocalOpMap (h3Tube (conjAng ⁻¹' V_s') rZ_s' rTh_s')
      (U_s ∩ phiInv_st_bar ⁻¹' h3Tube (conjAng ⁻¹' V_s') rZ_s' rTh_s')
      straightInv_bar phiInv_st_bar →
    (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (conjAng ⁻¹' V_s') rZ_s' rTh_s' →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar (straightInv_bar Q)) Q) →
    (∀ W_src W_tgt, OpCompModPair Rbar R J_rev i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod m1) (jMod m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (jMod (opModAdd m1 m2)) (opModAdd (jMod m1) (jMod m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (jMod (opModSmul c v)) (opModSmul c (jMod v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod v))) →
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair Rbar R J_rev i j W_src W_tgt →
      OpModDomLiftsInto Rbar 0 i U_src W_src →
      OpModDomLiftsInto R 0 j U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt Rbar R J_rev i j →
      Set.MapsTo Φ_J U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (jMod (Rbar.modAct 0 i P v))
          (R.modAct 0 j (JOp P) (jMod v))) →
    (∀ q ∈ V_t',
      let σ := Rbar.modPatch i
      let τ := R.modPatch j
      let y_s := atlasCoord Rbar.phiY (Rbar.Q 0 σ.1 σ.2 (χ q 0, χ q 1)) i
      AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f
        (Rbar.Q 0 σ.1 σ.2 (χ q 0, χ q 1)) (R.Q 0 τ.1 τ.2 (q 0, q 1)) ∧
      (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0]))).2 0 =
        J_rev.unit i j y_s * (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0) ∧
    (∀ (V1' V2' : Set H3ModQ) (rZ1' rTh1' rZ2' rTh2' : ℝ),
      IsOpen V1' → V1' ⊆ V_s' → IsOpen V2' → V2' ⊆ V_t' →
      0 < rZ1' → rZ1' ≤ rZ_s' → 0 < rTh1' → rTh1' ≤ rTh_s' →
      0 < rZ2' → rZ2' ≤ rZ_t' → 0 < rTh2' → rTh2' ≤ rTh_t' →
      Set.MapsTo χ V2' V1' →
      Set.MapsTo Φ_std (h3Tube V2' rZ2' rTh2') (h3Tube V1' rZ1' rTh1') →
      h4IsOpModSemiOn (h3Tube V1' rZ1' rTh1') (h1SymbolCone V1') (h1SymbolCone V2')
        h4GermStdModAct h4GermStdModAct ψ_std B)

end ProjectiveTwistorEinsteinGerms.Cards

end
