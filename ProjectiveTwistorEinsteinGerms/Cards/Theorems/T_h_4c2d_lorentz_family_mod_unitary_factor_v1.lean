module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2a3: 8-Chart Unitary Factorization & Linearity of Cross-Chart Module Maps
(`T_h_4c2d_lorentz_family_mod_unitary_factor_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
factoring Step 3 of S3.4a1m2a:
Given the 8 nested open conic phase neighborhoods `(U_a1', U_a2, U_a1, U_a2', U_b2', U_b2, U_b1,
U_b1')`, normalized unitaries `(U₁, U₂)`, and master angular neighborhood `V_t0` produced by
S3.4a1m2a2 (`T_h_4c2d_lorentz_family_mod_master_nbhd_v1`), for ANY open matched pair
`(V1, V2)` inside `(P₁.angle '' V_t0, V_t0)`:
- Constructs `OpCompModBiPair` on `(i₁', j₁')`, `(i₁, j₁)`, `(i₂, j₂)`, sky lifts on `W1, W2`,
  and the 4 `OpModOvPair` overlaps `(a₂, a₁')`, `(a₁, a₂)`, `(b₁', b₁)`, `(b₁, b₂)`;
- Factors the raw cross-chart module maps `(L_raw, R_raw)` via `O_p`/`Obar_p` triple associators,
  `comp₁`/`comp₂` module overlap descent, and unitary cancellation into:
  `L_raw u = O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)` and
  `R_raw u = O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u)))`;
- Derives analyticity, congruence, additivity, and `ℂ`-scalar linearity of `L_raw` and `R_raw`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2a3: 8-chart `OpCompModBiPair` / `OpModOvPair` geometry, unitary factorization of
`(L_raw, R_raw)`, and their analyticity/congruence/linearity on any matched pair `(V1, V2)`. -/
def T_h_4c2d_lorentz_family_mod_unitary_factor_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    (O_p O_pbar : IndependentOperatorTuple ι)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ : Fin n₁ → Fin n₁) (chartSwap₂ : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : IndependentOperatorTuple (Fin n₂))
    (J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂))
    (JOp₁ : Fin n₁ → F1ZSym → F1ZSym) (JOp₂ : Fin n₂ → F1ZSym → F1ZSym)
    (jMod₁ : Fin n₁ → OpModSec → OpModSec) (jMod₂ : Fin n₂ → OpModSec → OpModSec)
    (comp₁ : OpPhysicalComparison (Fin n₁) (Fin n₁))
    (comp₂ : OpPhysicalComparison (Fin n₂) (Fin n₂))
    (P₁ : H4FinitePhysicalParentV1 (conjOpTuple R₁_bar) R₁ (conjCalibratedAffineHom J_aff₁_bar) comp₁.kOp)
    (P₂ : H4FinitePhysicalParentV1 (conjOpTuple R₂_bar) R₂ (conjCalibratedAffineHom J_aff₂_bar) comp₂.kOp)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (W_gl : Set F1PhasePt) (P : F1ZSym)
    (U_a1' U_a2 U_a1 U_a2' U_b2' U_b2 U_b1 U_b1' : Set F1PhasePt)
    (V_t0 V1 V2 : Set H3ModQ),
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
    let i₁' : Fin n₁ := P₁.i
    let j₁' : Fin n₁ := P₁.j
    let i₂' : Fin n₂ := P₂.i
    let j₂' : Fin n₂ := P₂.j
    let a₁' : ι := ref₁_bar i₁'
    let b₁' : ι := ref₁ j₁'
    let a₂' : ι := ref₂_bar i₂'
    let b₂' : ι := ref₂ j₂'
    let U₁ : F1ZSym := f1ZProd 0 0
      (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')))
      (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i₁' i₁ j₁' j₁)) (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')))
    let U₂ : F1ZSym := f1ZProd 0 0
      (f1ZProd 0 0 (O_p.phiOp b₁' b₁ P) (f1ZProd 0 0 (O_p.COp b₁' b₁ b₂) (f1ZAdjoint 0 (O_p.COp b₁' b₂' b₂))))
      (O_p.phiOp b₁' b₂' (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))
    let ψ_b1 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₁) (w 0, w 1); ![z.1, z.2]
    let ψ_b2 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₂) (w 0, w 1); ![z.1, z.2]
    let ψ_b2' : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₂') (w 0, w 1); ![z.1, z.2]
    let ψ_a1 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₁) (w 0, w 1); ![z.1, z.2]
    let ψ_a2 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₂) (w 0, w 1); ![z.1, z.2]
    let ψ_a2' : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₂') (w 0, w 1); ![z.1, z.2]
    let L_raw : OpModSec → OpModSec := fun u =>
      O_p.tauMod 0 b₁' b₁ (jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ (Obar_p.tauMod 0 a₂ a₁' u)))
    let R_raw : OpModSec → OpModSec := fun u =>
      O_p.tauMod 0 b₁' b₁ (O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ (Obar_p.tauMod 0 a₂ a₁' u))))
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
    J_rev₁.base 0 = 0 →
    (∀ i : Fin n₁, comp₁.kOp i (chartSwap₁ i) = JOp₁ i ∧ comp₁.FMod i (chartSwap₁ i) = jMod₁ i) →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar₁) (opToCalibratedAffine R₁) J_rev₁ →
    (∀ ab1 ab2 z i, AtlasInChart Rbar₁.OY (Rbar₁.Q 0 ab1 ab2 z) i →
      atlasCoord Rbar₁.phiY (Rbar₁.Q 0 ab1 ab2 z) i ∈ J_rev₁.Vsrc i) →
    (∀ ab1' ab2' z' j, AtlasInChart R₁.OY (R₁.Q 0 ab1' ab2' z') j →
      atlasCoord R₁.phiY (R₁.Q 0 ab1' ab2' z') j ∈ J_rev₁.Vtgt j) →
    (∀ i j,
      (∀ Ws Wt, OpCompModPair Rbar₁ R₁ J_rev₁ i j Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Ws m1 m2 → opModEqOn Wt (comp₁.FMod i j m1) (comp₁.FMod i j m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (comp₁.FMod i j (opModAdd m1 m2)) (opModAdd (comp₁.FMod i j m1) (comp₁.FMod i j m2))) ∧
        (∀ d (c : ℂ) u, opModIsAnalytic d Ws u →
          opModEqOn Wt (comp₁.FMod i j (opModSmul c u)) (opModSmul c (comp₁.FMod i j u))) ∧
        (∀ d u, opModIsAnalytic d Ws u → opModIsAnalytic d Wt (comp₁.FMod i j u))) ∧
      (∀ Us Ut Ws Wt, OpCompModPair Rbar₁ R₁ J_rev₁ i j Ws Wt →
        OpModDomLiftsInto Rbar₁ 0 i Us Ws → OpModDomLiftsInto R₁ 0 j Ut Wt →
        Ut ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i j → Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i j) Ut Us →
        ∀ m d A u, f1ZIsAnalytic m Us A → opModIsAnalytic d Ws u →
          opModEqOn Wt (comp₁.FMod i j (Rbar₁.modAct 0 i A u))
            (R₁.modAct 0 j (comp₁.kOp i j A) (comp₁.FMod i j u)))) →
    (∀ i1 i2 j1 j2 Ws Wov,
      IsOpen Ws ∧ (∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Ws) →
      Ws ⊆ opCompModDsrcV2 Rbar₁ R₁ J_rev₁ i2 j2 ∩ opModDomOv Rbar₁ 0 i2 i1 →
      IsOpen Wov ∧ (∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wov) →
      Wov ⊆ opCompModDovV2 Rbar₁ R₁ J_rev₁ i1 i2 j1 j2 →
      (∀ pt' ∈ Wov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch i1).1 (Rbar₁.modPatch i1).2 q1)
          (R₁.Q 0 (R₁.modPatch j1).1 (R₁.modPatch j1).2 pt'.1) →
        (p1p1Coord (Rbar₁.modPatch i1) (Rbar₁.modPatch i2) q1, pt'.2) ∈ Ws) →
      ∀ d u, opModIsAnalytic d Ws u →
        opModEqOn Wov (comp₁.FMod i1 j1 (Rbar₁.tauMod 0 i1 i2 u))
          (R₁.modAct 0 j1 (comp₁.TOp i1 i2 j1 j2) (R₁.tauMod 0 j1 j2 (comp₁.FMod i2 j2 u)))) →
    J_rev₂.base 0 = 0 →
    (∀ i : Fin n₂, comp₂.kOp i (chartSwap₂ i) = JOp₂ i ∧ comp₂.FMod i (chartSwap₂ i) = jMod₂ i) →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar₂) (opToCalibratedAffine R₂) J_rev₂ →
    (∀ ab1 ab2 z i, AtlasInChart Rbar₂.OY (Rbar₂.Q 0 ab1 ab2 z) i →
      atlasCoord Rbar₂.phiY (Rbar₂.Q 0 ab1 ab2 z) i ∈ J_rev₂.Vsrc i) →
    (∀ ab1' ab2' z' j, AtlasInChart R₂.OY (R₂.Q 0 ab1' ab2' z') j →
      atlasCoord R₂.phiY (R₂.Q 0 ab1' ab2' z') j ∈ J_rev₂.Vtgt j) →
    (∀ i j,
      (∀ Ws Wt, OpCompModPair Rbar₂ R₂ J_rev₂ i j Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Ws m1 m2 → opModEqOn Wt (comp₂.FMod i j m1) (comp₂.FMod i j m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (comp₂.FMod i j (opModAdd m1 m2)) (opModAdd (comp₂.FMod i j m1) (comp₂.FMod i j m2))) ∧
        (∀ d (c : ℂ) u, opModIsAnalytic d Ws u →
          opModEqOn Wt (comp₂.FMod i j (opModSmul c u)) (opModSmul c (comp₂.FMod i j u))) ∧
        (∀ d u, opModIsAnalytic d Ws u → opModIsAnalytic d Wt (comp₂.FMod i j u))) ∧
      (∀ Us Ut Ws Wt, OpCompModPair Rbar₂ R₂ J_rev₂ i j Ws Wt →
        OpModDomLiftsInto Rbar₂ 0 i Us Ws → OpModDomLiftsInto R₂ 0 j Ut Wt →
        Ut ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i j → Set.MapsTo (opCompPhaseMap Rbar₂ J_rev₂ i j) Ut Us →
        ∀ m d A u, f1ZIsAnalytic m Us A → opModIsAnalytic d Ws u →
          opModEqOn Wt (comp₂.FMod i j (Rbar₂.modAct 0 i A u))
            (R₂.modAct 0 j (comp₂.kOp i j A) (comp₂.FMod i j u)))) →
    (∀ i1 i2 j1 j2 Ws Wov,
      IsOpen Ws ∧ (∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Ws) →
      Ws ⊆ opCompModDsrcV2 Rbar₂ R₂ J_rev₂ i2 j2 ∩ opModDomOv Rbar₂ 0 i2 i1 →
      IsOpen Wov ∧ (∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wov) →
      Wov ⊆ opCompModDovV2 Rbar₂ R₂ J_rev₂ i1 i2 j1 j2 →
      (∀ pt' ∈ Wov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
          (Rbar₂.Q 0 (Rbar₂.modPatch i1).1 (Rbar₂.modPatch i1).2 q1)
          (R₂.Q 0 (R₂.modPatch j1).1 (R₂.modPatch j1).2 pt'.1) →
        (p1p1Coord (Rbar₂.modPatch i1) (Rbar₂.modPatch i2) q1, pt'.2) ∈ Ws) →
      ∀ d u, opModIsAnalytic d Ws u →
        opModEqOn Wov (comp₂.FMod i1 j1 (Rbar₂.tauMod 0 i1 i2 u))
          (R₂.modAct 0 j1 (comp₂.TOp i1 i2 j1 j2) (R₂.tauMod 0 j1 j2 (comp₂.FMod i2 j2 u)))) →
    g5IsNormalizedUnitary W_gl P →
    -- Phase neighborhood invariants from S3.4a1m2a2
    (U_a1' ⊆ Rbar₁.O3Op i₁' i₁ i₁' ∧ U_a1' ⊆ Rbar₁.UOp i₁' ∧ U_a2 ⊆ Rbar₂.UOp i₂ ∧ U_a1 ⊆ Rbar₁.UOp i₁ ∧
      IsOpen U_a2' ∧ f1IsConic U_a2' ∧ U_a2' ⊆ Obar_p.O3Op a₂' a₂ a₁' ∧ U_a2' ⊆ Rbar₂.UOp i₂') →
    (U_b2 ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ ∧ U_b2 ⊆ R₂.UOp j₂ ∧
      U_b2' ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂' j₂' ∧ U_b2' ⊆ opCompDov Rbar₂ R₂ J_rev₂ i₂' i₂ j₂' j₂ ∧
      U_b2' ⊆ R₂.UOp j₂' ∧ Set.MapsTo (opCompPhaseMap Rbar₂ J_rev₂ i₂' j₂') U_b2' U_a2') →
    (IsOpen U_b1 ∧ f1IsConic U_b1 ∧ U_b1 ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ ∧ U_b1 ⊆ W_gl ∧
      U_b1 ⊆ R₁.UOp j₁ ∧ Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) U_b1 U_a1) →
    (U_b1' ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁' j₁' ∧ U_b1' ⊆ opCompDov Rbar₁ R₁ J_rev₁ i₁' i₁ j₁' j₁ ∧
      U_b1' ⊆ O_p.OOp b₁' b₁ ∧ U_b1' ⊆ O_p.OOp b₁' b₂' ∧ U_b1' ⊆ R₁.UOp j₁' ∧
      Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁' j₁') U_b1' U_a1' ∧
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)) U_b1' U_b1 ∧
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁' b₂') (O_p.cY b₁' b₂')) U_b1' U_b2') →
    -- Normalized unitaries from S3.4a1m2a2
    (g5IsNormalizedUnitary U_b1' U₁ ∧ g5IsNormalizedUnitary U_b1' U₂ ∧
      g5IsNormalizedUnitary U_a1 (Obar_p.COp a₁ a₂ a₁') ∧
      g5IsNormalizedUnitary U_b1 (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁')) ∧
      g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₁'))) ∧
      g5IsNormalizedUnitary U_b1' (comp₁.TOp i₁' i₁ j₁' j₁) ∧
      g5IsNormalizedUnitary U_b1' (comp₁.kOp i₁' j₁' (Rbar₁.COp i₁' i₁ i₁')) ∧
      g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₁ P) ∧
      g5IsNormalizedUnitary U_b1' (O_p.COp b₁' b₁ b₂) ∧
      g5IsNormalizedUnitary U_b1' (O_p.COp b₁' b₂' b₂) ∧
      g5IsNormalizedUnitary U_b2' (comp₂.TOp i₂' i₂ j₂' j₂) ∧
      g5IsNormalizedUnitary U_b2' (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')) ∧
      g5IsNormalizedUnitary U_b1' (O_p.phiOp b₁' b₂'
        (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁'))))) →
    -- Master angular lifts & pointwise invariants on `V_t0` from S3.4a1m2a2
    OpModDomLiftsInto O_p 0 b₁' U_b1' (h1SymbolCone V_t0) →
    OpModDomLiftsInto O_p 0 b₁ U_b1 (h1SymbolCone (ψ_b1 '' V_t0)) →
    OpModDomLiftsInto O_p 0 b₂ U_b2 (h1SymbolCone (ψ_b2 '' V_t0)) →
    OpModDomLiftsInto O_p 0 b₂' U_b2' (h1SymbolCone (ψ_b2' '' V_t0)) →
    OpModDomLiftsInto Obar_p 0 a₁' U_a1' (h1SymbolCone (P₁.angle '' V_t0)) →
    OpModDomLiftsInto Obar_p 0 a₁ U_a1 (h1SymbolCone (ψ_a1 '' (P₁.angle '' V_t0))) →
    OpModDomLiftsInto Obar_p 0 a₂ U_a2 (h1SymbolCone (ψ_a2 '' (P₁.angle '' V_t0))) →
    OpModDomLiftsInto Obar_p 0 a₂' U_a2' (h1SymbolCone (ψ_a2' '' (P₁.angle '' V_t0))) →
    (∀ w ∈ V_t0,
      w ∈ P₁.target ∧
      (∀ t : ℂ, t ≠ 0 →
        ((w 0, w 1), t) ∈ R₁.modDom 0 j₁' ∧ ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ R₁.modDom 0 j₁ ∧
        ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ R₂.modDom 0 j₂ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ R₂.modDom 0 j₂' ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ Rbar₁.modDom 0 i₁' ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ Rbar₁.modDom 0 i₁ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂ ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂') ∧
      (∀ t : ℂ, t ≠ 0 →
        ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₁ ∧ ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ opModDomOv O_p 0 b₁ b₁' ∧
        ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₂ ∧ ((w 0, w 1), t) ∈ opModDomOv O_p 0 b₁' b₂' ∧
        ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ opModDomOv O_p 0 b₁ b₂ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv O_p 0 b₂' b₂ ∧
        ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₁ ∧ ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₁' ∧
        ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv O_p 0 b₂' b₁' ∧ ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ opModDomOv O_p 0 b₂ b₂') ∧
      (∀ t : ℂ, t ≠ 0 →
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₁ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₂ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Obar_p 0 a₁' a₂' ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₁ a₂ ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₁ a₁' ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₁' ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₁ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂ a₂' ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂' a₂ ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Obar_p 0 a₂' a₁' ∧
        ((w 0, w 1), t) ∈ opModDomOv R₁ 0 j₁' j₁ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ opModDomOv R₂ 0 j₂' j₂ ∧
        ((P₁.angle w 0, P₁.angle w 1), t) ∈ opModDomOv Rbar₁ 0 i₁' i₁ ∧
        ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ opModDomOv Rbar₁ 0 i₁ i₁' ∧
        ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ opModDomOv Rbar₂ 0 i₂' i₂ ∧
        ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ opModDomOv Rbar₂ 0 i₂ i₂') ∧
      (AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch i₁').1 (Rbar₁.modPatch i₁').2 (P₁.angle w 0, P₁.angle w 1))
          (R₁.Q 0 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 (w 0, w 1)) ∧
        AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 (ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1))
          (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 (ψ_b1 w 0, ψ_b1 w 1)) ∧
        AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
          (Rbar₂.Q 0 (Rbar₂.modPatch i₂).1 (Rbar₂.modPatch i₂).2 (ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1))
          (R₂.Q 0 (R₂.modPatch j₂).1 (R₂.modPatch j₂).2 (ψ_b2 w 0, ψ_b2 w 1)) ∧
        AtlasMapsTo Rbar₂.OY Rbar₂.phiY R₂.OY R₂.phiY J_rev₂.Vsrc J_rev₂.f
          (Rbar₂.Q 0 (Rbar₂.modPatch i₂').1 (Rbar₂.modPatch i₂').2 (ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1))
          (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1)))) →
    IsOpen V1 → V1 ⊆ P₁.angle '' V_t0 → IsOpen V2 → V2 ⊆ V_t0 →
    Set.MapsTo P₁.angle V2 V1 → Set.MapsTo P₁.angleInv V1 V2 →
    let W1 := h1SymbolCone V1
    let W2 := h1SymbolCone V2
    let Wa1 := h1SymbolCone (ψ_a1 '' V1)
    let Wa2 := h1SymbolCone (ψ_a2 '' V1)
    let Wb1 := h1SymbolCone (ψ_b1 '' V2)
    let Wb2 := h1SymbolCone (ψ_b2 '' V2)
    OpCompModBiPair Rbar₁ R₁ J_rev₁ i₁' j₁' W1 W2 ∧
    OpCompModBiPair Rbar₁ R₁ J_rev₁ i₁ j₁ Wa1 Wb1 ∧
    OpCompModBiPair Rbar₂ R₂ J_rev₂ i₂ j₂ Wa2 Wb2 ∧
    OpModDomLiftsInto O_p 0 b₁' U_b1' W2 ∧
    OpModDomLiftsInto Obar_p 0 a₁' U_a1' W1 ∧
    (OpModOvPair Obar_p 0 a₂ a₁' W1 Wa2 ∧ OpModOvPair Obar_p 0 a₁ a₂ Wa2 Wa1 ∧
      OpModOvPair O_p 0 b₁' b₁ Wb1 W2 ∧ OpModOvPair O_p 0 b₁ b₂ Wb2 Wb1) ∧
    (∀ d u, opModIsAnalytic d W1 u →
      opModIsAnalytic d W2 (L_raw u) ∧ opModIsAnalytic d W2 (R_raw u) ∧
      opModEqOn W2 (L_raw u) (O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)) ∧
      opModEqOn W2 (R_raw u)
        (O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))))) ∧
    (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 → opModEqOn W1 m1 m2 →
      opModEqOn W2 (L_raw m1) (L_raw m2) ∧ opModEqOn W2 (R_raw m1) (R_raw m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
      opModEqOn W2 (L_raw (opModAdd m1 m2)) (opModAdd (L_raw m1) (L_raw m2)) ∧
      opModEqOn W2 (R_raw (opModAdd m1 m2)) (opModAdd (R_raw m1) (R_raw m2))) ∧
    (∀ d (c : ℂ) u, opModIsAnalytic d W1 u →
      opModEqOn W2 (L_raw (opModSmul c u)) (opModSmul c (L_raw u)) ∧
      opModEqOn W2 (R_raw (opModSmul c u)) (opModSmul c (R_raw u)))

end ProjectiveTwistorEinsteinGerms.Cards

end
