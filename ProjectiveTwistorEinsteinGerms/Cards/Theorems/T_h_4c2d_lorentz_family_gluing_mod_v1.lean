module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2: B3-Anchored Cross-Chart & Diagonal Module Gluing
(`T_h_4c2d_lorentz_family_gluing_mod_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
establishing B3-anchored fiberwise module gluing for any two paired real-structure charts
anchored to the same original projective root atlas `A_orig` at `(p, 0)` and `(pbar, 0)`:
1. **Cross-chart module gluing** (matching `IsRootedOpRealFamilyOverlapGluingV1` verbatim):
   `jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v) = O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v))`
   on every compatible `(W_src, W_tgt)` with `opModIsAnalytic d W_src v`.
2. **Diagonal module gluing** (for Part 3 `(P_diag, P_diag_bar)` and real-slice
   `RootedOpRealNormalizedIsoV1`): when `ref₁_bar i₁ = ref₂_bar i₂` and
   `ref₁ (chartSwap₁ i₁) = ref₂ (chartSwap₂ i₂)`, `jMod₁ i₁ v = O_p.modAct 0 b₁ P (jMod₂ i₂ v)`
   (and hence `R₁.modAct 0 (chartSwap₁ i₁) P (jMod₂ i₂ v)`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2: B3-anchored cross-chart and diagonal module gluing for two paired real-structure
charts at parameter `p` anchored to the same original projective root atlas `A_orig`. -/
def T_h_4c2d_lorentz_family_gluing_mod_v1 : Prop :=
  ∀ {k : ℕ} {ι α : Type} [Fintype α]
    (Lam : ℂ)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p : H1PassiveParameterV1 k)
    (ret : (H1PassiveParameterV1 k × MPt) → ι → H3ModQ → Prop)
    (A_orig : H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun s : H1PassiveParameterV1 k × MPt => O s.1.1 s.1.2) (fun s => s.2) ret)
    (J_aff_orig_bar : CalibratedAffineHom ι ι)
    (n₁ n₂ : ℕ)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ : Fin n₁ → Fin n₁) (chartSwap₂ : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : IndependentOperatorTuple (Fin n₂))
    (h_from₁ h_from₁_bar : CalibratedAffineHom (Fin n₁) ι)
    (h_from₂ h_from₂_bar : CalibratedAffineHom (Fin n₂) ι)
    (J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂ J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂))
    (JOp₁ : Fin n₁ → F1ZSym → F1ZSym) (JOp₂ : Fin n₂ → F1ZSym → F1ZSym)
    (jMod₁ : Fin n₁ → OpModSec → OpModSec) (jMod₂ : Fin n₂ → OpModSec → OpModSec)
    (comp₁ : OpPhysicalComparison (Fin n₁) (Fin n₁))
    (comp₂ : OpPhysicalComparison (Fin n₂) (Fin n₂))
    (K_ep1 : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar1 : H4OriginalRootAtEndpointV1 (α := α) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    (K_ep2 : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar2 : H4OriginalRootAtEndpointV1 (α := α) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    {γ₁ γBar₁ γ₂ γBar₂ : Type} [Fintype γ₁] [Fintype γBar₁] [Fintype γ₂] [Fintype γBar₂]
    (C₁ : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => R₁)
      (fun _ : MPt => (conjCalibratedAffineHom J_aff₁_bar).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c))
    (Cbar₁ : H1SlitProjectiveCalibrationAtlasV1 (α := γBar₁) (fun _ : MPt => conjOpTuple R₁_bar)
      (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R₁_bar).modDom 0 c))
    (C₂ : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => R₂)
      (fun _ : MPt => (conjCalibratedAffineHom J_aff₂_bar).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c))
    (Cbar₂ : H1SlitProjectiveCalibrationAtlasV1 (α := γBar₂) (fun _ : MPt => conjOpTuple R₂_bar)
      (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R₂_bar).modDom 0 c))
    (old₁ : γ₁ → α) (oldBar₁ : γBar₁ → α)
    (old₂ : γ₂ → α) (oldBar₂ : γBar₂ → α)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (W_gl : Set F1PhasePt) (P : F1ZSym),
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let O_p : IndependentOperatorTuple ι := O p.1 p.2
    let O_pbar : IndependentOperatorTuple ι := O pbar.1 pbar.2
    let Obar_p : IndependentOperatorTuple ι := conjOpTuple O_pbar
    let Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
    let Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
    let J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
    let J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
    let j₁ : Fin n₁ := chartSwap₁ i₁
    let j₂ : Fin n₂ := chartSwap₂ i₂
    let a₁ : ι := ref₁_bar i₁
    let a₂ : ι := ref₂_bar i₂
    let b₁ : ι := ref₁ j₁
    let b₂ : ι := ref₂ j₂
    IsIndependentOperatorObjectV2 Lam O_p →
    IsIndependentOperatorObjectV2 (star Lam) O_pbar →
    IsIndependentOperatorObjectV2 Lam R₁ →
    IsIndependentOperatorObjectV2 (star Lam) R₁_bar →
    IsIndependentOperatorObjectV2 Lam R₂ →
    IsIndependentOperatorObjectV2 (star Lam) R₂_bar →
    IsOpFiniteRefinementV2 O_p R₁ ref₁ →
    IsOpFiniteRefinementV2 O_pbar R₁_bar ref₁_bar →
    IsOpFiniteRefinementV2 O_p R₂ ref₂ →
    IsOpFiniteRefinementV2 O_pbar R₂_bar ref₂_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine O_p) h_from₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar) (opToCalibratedAffine O_pbar) h_from₁_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine R₂) (opToCalibratedAffine O_p) h_from₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar) (opToCalibratedAffine O_pbar) h_from₂_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine O_pbar)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_p)) J_aff_orig_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine R₁)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁_bar)) J_aff₁ →
    IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar →
    IsCalibratedAffineComparison (opToCalibratedAffine R₂)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₂_bar)) J_aff₂ →
    IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar)
      (conjCalibratedAffineTuple (opToCalibratedAffine R₂)) J_aff₂_bar →
    -- B3 anchoring for Chart 1 & Chart 2
    h4EndpointKeepsRootAtlasV1 A_orig (p, (0 : MPt)) K_ep1 →
    h4EndpointKeepsRootAtlasV1 A_orig (pbar, (0 : MPt)) K_epBar1 →
    h4RootSliceStandardAtV1 C₁ → h4RootSliceStandardAtV1 Cbar₁ →
    (∀ c : γ₁, A_orig.index (old₁ c) = ref₁ (C₁.index c) ∧ (p, (0 : MPt)) ∈ A_orig.X (old₁ c)) →
    h4SameOriginalRootSliceV1 K_ep1.atlas C₁ old₁ →
    (∀ (c : γ₁) (s : MPt) (q : H3ModQ),
      (C₁.line c).frame.line (s, q) = (K_ep1.atlas.line (old₁ c)).frame.line (0, q)) →
    (∀ c : γBar₁, A_orig.index (oldBar₁ c) = ref₁_bar (Cbar₁.index c) ∧
      (pbar, (0 : MPt)) ∈ A_orig.X (oldBar₁ c) ∧ (0 : MPt) ∈ Cbar₁.X c ∧
      Cbar₁.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar1.atlas.V (oldBar₁ c)}) →
    (∀ (c : γBar₁) (s : MPt) (hs : s ∈ Cbar₁.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar₁.V c))
      (v : H1RootGermRepV1 Rbar₁ 0 (Cbar₁.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar₁.V c) →
      h1GermAngularReadV1 (Cbar₁.line c) s hs pt hp (Quot.mk _ v) =
        star ((K_epBar1.atlas.line (oldBar₁ c)).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (K_epBar1.atlas.standard (oldBar₁ c) 0 (opModSecConj v.rep.val))
            (conjAngular pt.1) (star pt.2))) →
    comp₁.affHom = J_rev₁ → comp₁.spin = 1 →
    (∀ i : Fin n₁, comp₁.kOp i (chartSwap₁ i) = JOp₁ i ∧ comp₁.FMod i (chartSwap₁ i) = jMod₁ i) →
    (∀ h_eq : comp₁.affHom.base 0 = J_rev₁.base 0,
      let C_comp1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => R₁)
          (fun _ : MPt => comp₁.affHom.base 0)
          (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c) :=
        Eq.rec (motive := fun (x0 : MPt) _ =>
          H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => R₁) (fun _ : MPt => x0)
            (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c)) C₁ h_eq.symm
      IsRootedOpPhysicalComparisonV1 Rbar₁ R₁ 1
        (fun _ : Point => (1 : Matrix Index Index ℂ)) id id comp₁ Cbar₁ C_comp1) →
    h4EndpointKeepsRootAtlasV1 A_orig (p, (0 : MPt)) K_ep2 →
    h4EndpointKeepsRootAtlasV1 A_orig (pbar, (0 : MPt)) K_epBar2 →
    h4RootSliceStandardAtV1 C₂ → h4RootSliceStandardAtV1 Cbar₂ →
    (∀ c : γ₂, A_orig.index (old₂ c) = ref₂ (C₂.index c) ∧ (p, (0 : MPt)) ∈ A_orig.X (old₂ c)) →
    h4SameOriginalRootSliceV1 K_ep2.atlas C₂ old₂ →
    (∀ (c : γ₂) (s : MPt) (q : H3ModQ),
      (C₂.line c).frame.line (s, q) = (K_ep2.atlas.line (old₂ c)).frame.line (0, q)) →
    (∀ c : γBar₂, A_orig.index (oldBar₂ c) = ref₂_bar (Cbar₂.index c) ∧
      (pbar, (0 : MPt)) ∈ A_orig.X (oldBar₂ c) ∧ (0 : MPt) ∈ Cbar₂.X c ∧
      Cbar₂.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar2.atlas.V (oldBar₂ c)}) →
    (∀ (c : γBar₂) (s : MPt) (hs : s ∈ Cbar₂.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar₂.V c))
      (v : H1RootGermRepV1 Rbar₂ 0 (Cbar₂.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar₂.V c) →
      h1GermAngularReadV1 (Cbar₂.line c) s hs pt hp (Quot.mk _ v) =
        star ((K_epBar2.atlas.line (oldBar₂ c)).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (K_epBar2.atlas.standard (oldBar₂ c) 0 (opModSecConj v.rep.val))
            (conjAngular pt.1) (star pt.2))) →
    comp₂.affHom = J_rev₂ → comp₂.spin = 1 →
    (∀ i : Fin n₂, comp₂.kOp i (chartSwap₂ i) = JOp₂ i ∧ comp₂.FMod i (chartSwap₂ i) = jMod₂ i) →
    (∀ h_eq : comp₂.affHom.base 0 = J_rev₂.base 0,
      let C_comp2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => R₂)
          (fun _ : MPt => comp₂.affHom.base 0)
          (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c) :=
        Eq.rec (motive := fun (x0 : MPt) _ =>
          H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => R₂) (fun _ : MPt => x0)
            (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c)) C₂ h_eq.symm
      IsRootedOpPhysicalComparisonV1 Rbar₂ R₂ 1
        (fun _ : Point => (1 : Matrix Index Index ℂ)) id id comp₂ Cbar₂ C_comp2) →
    -- Pairwise gluing unit `P` on `W_gl`
    IsOpen W_gl → f1IsConic W_gl → W_gl ⊆ f1ConicSector →
    g5IsNormalizedUnitary W_gl P →
    W_gl ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ →
    W_gl ⊆ O_p.OOp b₁ b₂ →
    Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W_gl
      (opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂) →
    Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) W_gl (Obar_p.OOp a₁ a₂) →
    (∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
      Set.MapsTo (fun q : F1PhasePt =>
        opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
          (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ A)) (g5Ad P m (O_p.phiOp b₁ b₂ (JOp₂ i₂ A)))) →
    -- Conclusion (1): Cross-chart module gluing (exact `IsRootedOpRealFamilyOverlapGluingV1` clause).
    ((∀ W_src W_tgt,
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∩ opModDomOv Obar_p 0 a₂ a₁ →
        IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
        W_tgt ⊆ opCompModDtgtV2 Rbar₁ R₁ J_rev₁ i₁ j₁ ∩ opModDomOv O_p 0 b₁ b₂ →
        (∀ pt' ∈ W_tgt,
          f1ContactToPhase (atlasCoord O_p.phiY
            (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt'.1) b₁) pt'.2 ∈ W_gl ∧
          (p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₂) pt'.1, pt'.2) ∈
            opCompModDtgtV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∧
          ∀ q1 : ℂ × ℂ,
            AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
              (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1)
              (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 pt'.1) →
            (p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt
            (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v))
            (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)))) ∧
     -- Conclusion (2): Diagonal module gluing when `a₁ = a₂` and `b₁ = b₂`.
     (a₁ = a₂ → b₁ = b₂ →
      ∀ W_src W_tgt,
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 Rbar₁ R₁ J_rev₁ i₁ j₁ ∩ opCompModDsrcV2 Rbar₂ R₂ J_rev₂ i₂ j₂ →
        IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
        W_tgt ⊆ opCompModDtgtV2 Rbar₁ R₁ J_rev₁ i₁ j₁ ∩ opCompModDtgtV2 Rbar₂ R₂ J_rev₂ i₂ j₂ →
        (∀ pt' ∈ W_tgt,
          f1ContactToPhase (atlasCoord O_p.phiY
            (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt'.1) b₁) pt'.2 ∈ W_gl ∧
          ∀ q1 : ℂ × ℂ,
            AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
              (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1)
              (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 pt'.1) →
            (q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod₁ i₁ v) (O_p.modAct 0 b₁ P (jMod₂ i₂ v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
