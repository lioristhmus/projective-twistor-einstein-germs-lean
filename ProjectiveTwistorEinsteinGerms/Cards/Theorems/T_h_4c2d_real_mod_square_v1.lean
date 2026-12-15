module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1

/-!
# Appendix H.4 Block C2d Helper 2C-a2: Real Cone Local-System Iso, Normalized Unitary Square
Associator `ZOp`, and All-Degree Module Real Square (`T_h_4c2d_real_mod_square_v1`)

Pure statement card (imports ONLY `D_h_4_rooted_real_structure_v1`; zero `T_*`/`C_*`/`S_*`
imports; zero `h4HasOrder0SymbolLaw`; zero raw `opModGen0`; zero division by `Λ`):
1. Whole-parameter cone local-system isomorphism matching cone frames along `conjCalibratedAffineHom J_aff`.
2. Normalized unitary square associator `ZOp : ι → F1ZSym` on `opRealDsqV2` implementing
   `J_{c(i)} ∘ conj ∘ J_i ∘ conj = Ad(Z_i)` and coherence `J_i(Z̄_i) = Z_{c(i)}`.
3. All-degree module real square `FMod (c i) i (conj (FMod i (c i) (conj v))) = O.modAct 0 i (ZOp i) v`
   on every open conic `W_sq ⊆ opRealDmodSqV2`, proved strictly from rooted slit-mark comparison
   and antilinearly conjugate root atlases `(Cbar, C0)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2d Helper 2C-a2: cone local-system isomorphism, normalized unitary
square associator `ZOp`, and all-degree module real square on `opRealDmodSqV2`. -/
def T_h_4c2d_real_mod_square_v1 : Prop :=
  -- (1) Whole-parameter cone local-system isomorphism matching cone frames along `J_rev`.
  (∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι},
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      let Obar := conjOpTuple O
      let J_rev := conjCalibratedAffineHom J_aff
      ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        ∀ᶠ x in 𝓝 (0 : MPt),
          Obar.coneFrame x ≠ 0 ∧ O.coneFrame (J_rev.base x) ≠ 0 ∧
          f1IsConeLocalSystemIso (O.coneLocSys (J_rev.base x)) (Obar.coneLocSys x) (hF x) ∧
          hF x ((false, false), false) f1CalibratedConePt * Obar.coneFrame x =
            O.coneFrame (J_rev.base x)) ∧
  -- (2) Normalized unitary square associator `ZOp` with operator real square and coherence.
  (∀ {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
      {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym},
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O) →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      (∀ i, chartSwap (chartSwap i) = i) →
      h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id
        (conjCalibratedAffineHom J_aff) 1 k →
      let JOp : ι → F1ZSym → F1ZSym := fun i => k i (chartSwap i)
      ∃ ZOp : ι → F1ZSym, ∀ i,
        let Dsq := opRealDsqV2 O J_aff chartSwap i
        f1ZIsAnalytic 0 Dsq (ZOp i) ∧ f1FirstUnitClass Dsq (ZOp i) ∧
        f1ZEqOn Dsq (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i)) f1ZOne ∧
        f1ZEqOn Dsq (f1ZProd 0 0 (ZOp i) (f1ZAdjoint 0 (ZOp i))) f1ZOne ∧
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P)))) (g5Ad (ZOp i) m P)) ∧
        f1ZEqOn (opRealDsqV2 O J_aff chartSwap (chartSwap i))
          (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i))) ∧
  -- (3) All-degree module real square on every open conic `W_sq ⊆ opRealDmodSqV2`.
  (∀ {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
      {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
      {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
      {TOp_full : ι → ι → ι → ι → F1ZSym} {ZOp : ι → F1ZSym}
      {FMod : ι → ι → OpModSec → OpModSec}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
        (fun _ => (conjCalibratedAffineHom J_aff).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O) →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      (∀ i, chartSwap (chartSwap i) = i) →
      h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id
        (conjCalibratedAffineHom J_aff) 1 k →
      h4HasLocalSkyModuleDataV1 O 0 →
      h4RootSliceStandardAtV1 C0 →
      (∀ h0 : (conjCalibratedAffineHom J_aff).base 0 = 0,
        Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
          (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)) C0 h0.symm = C) →
      (∀ I z, Cbar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) →
      (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
        (hp : p ∈ h1SymbolCone (Cbar.V a))
        (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
        v.W ⊆ h1SymbolCone (Cbar.V a) →
        h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
          star ((C0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
            opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))) →
      (∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧
        Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C0.V a}) →
      IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O 1 (fun _ => 1) id id
        ⟨conjCalibratedAffineHom J_aff, 1, k, TOp_full, FMod⟩ Cbar C →
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) →
      (∀ i,
        let Dsq := opRealDsqV2 O J_aff chartSwap i
        g5IsNormalizedUnitary Dsq (ZOp i) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P)))) (g5Ad (ZOp i) m P)) →
      ∀ (i : ι) (W_sq : Set ((ℂ × ℂ) × ℂ)),
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opRealDmodSqV2 O J_aff chartSwap i →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq
            (FMod (chartSwap i) i (opModSecConj (FMod i (chartSwap i) (opModSecConj v))))
            (O.modAct 0 i (ZOp i) v))

end ProjectiveTwistorEinsteinGerms.Cards

end
