module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2a2: Master 8-Chart Phase & Angular Neighborhoods and Normalized Unitaries
(`T_h_4c2d_lorentz_family_mod_master_nbhd_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
factoring Steps 1–2 of S3.4a1m2a:
1. Constructs the 8 nested open conic phase-space neighborhoods `(U_a1', U_a2, U_a1, U_a2', U_b2',
   U_b2, U_b1, U_b1')` by reverse preimage pullback, verifying `g5IsNormalizedUnitary` for `U₁`,
   `U₂`, `Q_un` and all their factors on `U_b1'` / `U_b2'` / `U_b1` / `U_a1`, plus the 4-fold
   sheaf-local operator morphism `(psi_op, Φ)` from `U_a1'` to `U_b1'`.
2. Constructs ONE master open angular neighborhood `V_t0 ∋ ![q_t1.1, q_t1.2]` (`V_t0 ⊆ P₁.target`)
   carrying all 8 conic sky lifts (`OpModDomLiftsInto`), refinement/original module domains
   (`W_tgt`, `W_src`), pairwise overlaps (`opModDomOv`), pointwise `AtlasMapsTo` across all 4 chart
   pairs, and the sky-lift intertwining identity for `Φ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2a2: Master 8-chart open conic phase neighborhoods, normalized unitaries `(U₁, U₂, Q_un)`,
sheaf-local `(psi_op, Φ)`, and master open angular neighborhood `V_t0 ∋ ![q_t1.1, q_t1.2]`. -/
def T_h_4c2d_lorentz_family_mod_master_nbhd_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    (O_p O_pbar : IndependentOperatorTuple ι)
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (chartSwap₁ : Fin n₁ → Fin n₁) (chartSwap₂ : Fin n₂ → Fin n₂)
    (R₁ R₁_bar : IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : IndependentOperatorTuple (Fin n₂))
    (J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂))
    (JOp₁ : Fin n₁ → F1ZSym → F1ZSym) (JOp₂ : Fin n₂ → F1ZSym → F1ZSym)
    (comp₁ : OpPhysicalComparison (Fin n₁) (Fin n₁))
    (comp₂ : OpPhysicalComparison (Fin n₂) (Fin n₂))
    (P₁ : H4FinitePhysicalParentV1 (conjOpTuple R₁_bar) R₁ (conjCalibratedAffineHom J_aff₁_bar) comp₁.kOp)
    (P₂ : H4FinitePhysicalParentV1 (conjOpTuple R₂_bar) R₂ (conjCalibratedAffineHom J_aff₂_bar) comp₂.kOp)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (W_gl : Set F1PhasePt) (P : F1ZSym)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) (pt₀ : (ℂ × ℂ) × ℂ)
    (q_t1 q_t2 : ℂ × ℂ),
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
    let Q_un : F1ZSym := O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.COp a₂ a₁' a₂)))
    let psi_op : F1ZSym → F1ZSym := fun A =>
      O_p.phiOp b₁' b₁ (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₁' A)))
    let Φ : F1PhasePt → F1PhasePt := fun q =>
      f1ContactSymplect (Obar_p.phiY a₂ a₁') (Obar_p.cY a₂ a₁')
        (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
          (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
            (f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁) q)))
    let ψ_b1 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₁) (w 0, w 1); ![z.1, z.2]
    let ψ_b2 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₂) (w 0, w 1); ![z.1, z.2]
    let ψ_b2' : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (O_p.modPatch b₁') (O_p.modPatch b₂') (w 0, w 1); ![z.1, z.2]
    let ψ_a1 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₁) (w 0, w 1); ![z.1, z.2]
    let ψ_a2 : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₂) (w 0, w 1); ![z.1, z.2]
    let ψ_a2' : H3ModQ → H3ModQ := fun w => let z := p1p1Coord (Obar_p.modPatch a₁') (Obar_p.modPatch a₂') (w 0, w 1); ![z.1, z.2]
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
    (∀ i : Fin n₁, comp₁.kOp i (chartSwap₁ i) = JOp₁ i) →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar₁) (opToCalibratedAffine R₁) J_rev₁ →
    (∀ ab1 ab2 z i, AtlasInChart Rbar₁.OY (Rbar₁.Q 0 ab1 ab2 z) i →
      atlasCoord Rbar₁.phiY (Rbar₁.Q 0 ab1 ab2 z) i ∈ J_rev₁.Vsrc i) →
    (∀ ab1' ab2' z' j, AtlasInChart R₁.OY (R₁.Q 0 ab1' ab2' z') j →
      atlasCoord R₁.phiY (R₁.Q 0 ab1' ab2' z') j ∈ J_rev₁.Vtgt j ∧
      ∀ t' : ℂ, t' ≠ 0 → f1ContactToPhase (atlasCoord R₁.phiY (R₁.Q 0 ab1' ab2' z') j) t' ∈ R₁.UOp j) →
    (∀ i j, f1IsSheafLocalOpMap (Rbar₁.UOp i) (opCompDtgt Rbar₁ R₁ J_rev₁ i j)
      (comp₁.kOp i j) (opCompPhaseMap Rbar₁ J_rev₁ i j)) →
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov Rbar₁ R₁ J_rev₁ i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (comp₁.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (comp₁.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (comp₁.TOp i1 i2 j1 j2)) (comp₁.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (comp₁.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp₁.TOp i1 i2 j1 j2))) f1ZOne) →
    J_rev₂.base 0 = 0 →
    (∀ i : Fin n₂, comp₂.kOp i (chartSwap₂ i) = JOp₂ i) →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar₂) (opToCalibratedAffine R₂) J_rev₂ →
    (∀ ab1 ab2 z i, AtlasInChart Rbar₂.OY (Rbar₂.Q 0 ab1 ab2 z) i →
      atlasCoord Rbar₂.phiY (Rbar₂.Q 0 ab1 ab2 z) i ∈ J_rev₂.Vsrc i) →
    (∀ ab1' ab2' z' j, AtlasInChart R₂.OY (R₂.Q 0 ab1' ab2' z') j →
      atlasCoord R₂.phiY (R₂.Q 0 ab1' ab2' z') j ∈ J_rev₂.Vtgt j ∧
      ∀ t' : ℂ, t' ≠ 0 → f1ContactToPhase (atlasCoord R₂.phiY (R₂.Q 0 ab1' ab2' z') j) t' ∈ R₂.UOp j) →
    (∀ i j, f1IsSheafLocalOpMap (Rbar₂.UOp i) (opCompDtgt Rbar₂ R₂ J_rev₂ i j)
      (comp₂.kOp i j) (opCompPhaseMap Rbar₂ J_rev₂ i j)) →
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov Rbar₂ R₂ J_rev₂ i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (comp₂.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (comp₂.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i1 i2 j1 j2)) (comp₂.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (comp₂.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp₂.TOp i1 i2 j1 j2))) f1ZOne) →
    IsOpen W_gl → f1IsConic W_gl → g5IsNormalizedUnitary W_gl P → W_gl ⊆ O_p.OOp b₁ b₂ →
    (∀ (a b : Fin n₁) (c e : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) b → AtlasInChart R₂.OY (R₂.Q 0 ab1 ab2 z) e →
      let y₁' := atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) b
      let y₂' := atlasCoord R₂.phiY (R₂.Q 0 ab1 ab2 z) e
      AtlasInChart Rbar₁.OY (J_rev₁.fInv (b, y₁')) a → AtlasInChart Rbar₂.OY (J_rev₂.fInv (e, y₂')) c →
      let y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (b, y₁')) a
      let y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (e, y₂')) c
      AtlasSame Obar_p.OY Obar_p.phiY (ref₁_bar a, y₁) (ref₂_bar c, y₂) ∧
      ∀ t : ℂ, t ≠ 0 →
        f1ContactSymplect (Obar_p.phiY (ref₁_bar a) (ref₂_bar c)) (Obar_p.cY (ref₁_bar a) (ref₂_bar c))
          (opCompPhaseMap Rbar₁ J_rev₁ a b (f1ContactToPhase y₁' t)) =
        opCompPhaseMap Rbar₂ J_rev₂ c e
          (f1ContactSymplect (O_p.phiY (ref₁ b) (ref₂ e)) (O_p.cY (ref₁ b) (ref₂ e))
            (f1ContactToPhase y₁' t))) →
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∩ opModDomOv Obar_p 0 a₂ a₁ →
    IsOpen W_tgt ∧ (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
    W_tgt ⊆ opCompModDtgtV2 Rbar₁ R₁ J_rev₁ i₁ j₁ ∩ opModDomOv O_p 0 b₁ b₂ →
    (∀ pt' ∈ W_tgt,
      f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt'.1) b₁) pt'.2 ∈ W_gl ∧
      (p1p1Coord (O_p.modPatch b₁) (O_p.modPatch b₂) pt'.1, pt'.2) ∈ opCompModDtgtV2 Rbar₂ R₂ J_rev₂ i₂ j₂ ∧
      ∀ q1 : ℂ × ℂ,
        AtlasMapsTo Rbar₁.OY Rbar₁.phiY R₁.OY R₁.phiY J_rev₁.Vsrc J_rev₁.f
          (Rbar₁.Q 0 (Rbar₁.modPatch i₁).1 (Rbar₁.modPatch i₁).2 q1)
          (R₁.Q 0 (R₁.modPatch j₁).1 (R₁.modPatch j₁).2 pt'.1) →
        (p1p1Coord (Obar_p.modPatch a₁) (Obar_p.modPatch a₂) q1, pt'.2) ∈ W_src) →
    pt₀ ∈ W_tgt →
    P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1 →
    (![q_t1.1, q_t1.2] : H3ModQ) ∈ P₁.target →
    P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2 →
    (![q_t2.1, q_t2.2] : H3ModQ) ∈ P₂.target →
    ∃ (U_a1' U_a2 U_a1 U_a2' U_b2' U_b2 U_b1 U_b1' : Set F1PhasePt) (V_t0 : Set H3ModQ),
      -- (1) Nested open conic phase neighborhoods
      (IsOpen U_a1' ∧ f1IsConic U_a1' ∧ U_a1' ⊆ Rbar₁.O3Op i₁' i₁ i₁' ∧ U_a1' ⊆ Rbar₁.UOp i₁' ∧ U_a1' ⊆ Obar_p.UOp a₁') ∧
      (IsOpen U_a2 ∧ f1IsConic U_a2 ∧ U_a2 ⊆ Obar_p.O3Op a₂ a₁' a₂ ∧ U_a2 ⊆ Rbar₂.UOp i₂ ∧ U_a2 ⊆ Obar_p.OOp a₂ a₁' ∧
        Set.MapsTo (f1ContactSymplect (Obar_p.phiY a₂ a₁') (Obar_p.cY a₂ a₁')) U_a2 U_a1') ∧
      (IsOpen U_a1 ∧ f1IsConic U_a1 ∧ U_a1 ⊆ Obar_p.O3Op a₁ a₂ a₁' ∧ U_a1 ⊆ Rbar₁.UOp i₁ ∧ U_a1 ⊆ Obar_p.OOp a₁ a₂ ∧
        Set.MapsTo (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) U_a1 U_a2) ∧
      (IsOpen U_a2' ∧ f1IsConic U_a2' ∧ U_a2' ⊆ Obar_p.O3Op a₂' a₂ a₁' ∧ U_a2' ⊆ Rbar₂.UOp i₂' ∧ U_a2' ⊆ Rbar₂.OOp i₂' i₂) ∧
      (IsOpen U_b2 ∧ f1IsConic U_b2 ∧ U_b2 ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ ∧ U_b2 ⊆ R₂.UOp j₂ ∧ U_b2 ⊆ O_p.UOp b₂ ∧
        (∀ q ∈ U_b2, atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂, f1PhaseToContact q)) i₂ ∈ J_rev₂.Vsrc i₂) ∧
        Set.MapsTo (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) U_b2 U_a2) ∧
      (IsOpen U_b2' ∧ f1IsConic U_b2' ∧ U_b2' ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂' j₂' ∧
        U_b2' ⊆ opCompDov Rbar₂ R₂ J_rev₂ i₂' i₂ j₂' j₂ ∧ U_b2' ⊆ R₂.UOp j₂' ∧ U_b2' ⊆ O_p.UOp b₂' ∧
        Set.MapsTo (opCompPhaseMap Rbar₂ J_rev₂ i₂' j₂') U_b2' U_a2') ∧
      (IsOpen U_b1 ∧ f1IsConic U_b1 ∧ U_b1 ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ ∧ U_b1 ⊆ W_gl ∧ U_b1 ⊆ O_p.OOp b₁ b₂ ∧
        U_b1 ⊆ R₁.UOp j₁ ∧ U_b1 ⊆ O_p.UOp b₁ ∧
        (∀ q ∈ U_b1, atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, f1PhaseToContact q)) i₁ ∈ J_rev₁.Vsrc i₁) ∧
        Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) U_b1 U_a1 ∧
        Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) U_b1 U_b2) ∧
      (IsOpen U_b1' ∧ f1IsConic U_b1' ∧ U_b1' ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁' j₁' ∧
        U_b1' ⊆ opCompDov Rbar₁ R₁ J_rev₁ i₁' i₁ j₁' j₁ ∧
        U_b1' ⊆ O_p.O3Op b₁' b₁ b₂ ∧ U_b1' ⊆ O_p.O3Op b₁' b₂' b₂ ∧
        U_b1' ⊆ O_p.OOp b₁' b₁ ∧ U_b1' ⊆ O_p.OOp b₁' b₂' ∧ U_b1' ⊆ R₁.UOp j₁' ∧ U_b1' ⊆ O_p.UOp b₁' ∧
        Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁' j₁') U_b1' U_a1' ∧
        Set.MapsTo (f1ContactSymplect (O_p.phiY b₁' b₁) (O_p.cY b₁' b₁)) U_b1' U_b1 ∧
        Set.MapsTo (f1ContactSymplect (O_p.phiY b₁' b₂') (O_p.cY b₁' b₂')) U_b1' U_b2') ∧
      -- (2) Normalized unitaries & sheaf-local `(psi_op, Φ)`
      (g5IsNormalizedUnitary U_b1' U₁ ∧ g5IsNormalizedUnitary U_b1' U₂ ∧ g5IsNormalizedUnitary U_b1' Q_un ∧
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
          (f1ZProd 0 0 (f1ZAdjoint 0 (comp₂.TOp i₂' i₂ j₂' j₂)) (comp₂.kOp i₂' j₂' (Obar_p.COp a₂' a₂ a₁')))) ∧
        f1IsSheafLocalOpMap U_a1' U_b1' psi_op Φ ∧ ContinuousOn Φ U_b1' ∧
        (∀ q ∈ U_b1', ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) ∧
        Set.MapsTo Φ U_b1' U_a1') ∧
      -- (3) Master open angular neighborhood `V_t0 ∋ ![q_t1.1, q_t1.2]`
      IsOpen V_t0 ∧ (![q_t1.1, q_t1.2] : H3ModQ) ∈ V_t0 ∧ IsOpen (P₁.angle '' V_t0) ∧
      ψ_b1 ![q_t1.1, q_t1.2] = ![pt₀.1.1, pt₀.1.2] ∧
      OpModDomLiftsInto O_p 0 b₁' U_b1' (h1SymbolCone V_t0) ∧
      OpModDomLiftsInto O_p 0 b₁ U_b1 (h1SymbolCone (ψ_b1 '' V_t0)) ∧
      OpModDomLiftsInto O_p 0 b₂ U_b2 (h1SymbolCone (ψ_b2 '' V_t0)) ∧
      OpModDomLiftsInto O_p 0 b₂' U_b2' (h1SymbolCone (ψ_b2' '' V_t0)) ∧
      OpModDomLiftsInto Obar_p 0 a₁' U_a1' (h1SymbolCone (P₁.angle '' V_t0)) ∧
      OpModDomLiftsInto Obar_p 0 a₁ U_a1 (h1SymbolCone (ψ_a1 '' (P₁.angle '' V_t0))) ∧
      OpModDomLiftsInto Obar_p 0 a₂ U_a2 (h1SymbolCone (ψ_a2 '' (P₁.angle '' V_t0))) ∧
      OpModDomLiftsInto Obar_p 0 a₂' U_a2' (h1SymbolCone (ψ_a2' '' (P₁.angle '' V_t0))) ∧
      (∀ w ∈ V_t0,
        (w ∈ P₁.target ∧ ψ_b2' w ∈ P₂.target) ∧
        (∀ t : ℂ, t ≠ 0 →
          ((w 0, w 1), t) ∈ R₁.modDom 0 j₁' ∧ ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ R₁.modDom 0 j₁ ∧
          ((ψ_b2 w 0, ψ_b2 w 1), t) ∈ R₂.modDom 0 j₂ ∧ ((ψ_b2' w 0, ψ_b2' w 1), t) ∈ R₂.modDom 0 j₂' ∧
          ((P₁.angle w 0, P₁.angle w 1), t) ∈ Rbar₁.modDom 0 i₁' ∧
          ((ψ_a1 (P₁.angle w) 0, ψ_a1 (P₁.angle w) 1), t) ∈ Rbar₁.modDom 0 i₁ ∧
          ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂ ∧
          ((ψ_a2' (P₁.angle w) 0, ψ_a2' (P₁.angle w) 1), t) ∈ Rbar₂.modDom 0 i₂' ∧
          ((ψ_b1 w 0, ψ_b1 w 1), t) ∈ W_tgt ∧ ((ψ_a2 (P₁.angle w) 0, ψ_a2 (P₁.angle w) 1), t) ∈ W_src) ∧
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
            (R₂.Q 0 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 (ψ_b2' w 0, ψ_b2' w 1))) ∧
        (∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, t' ≠ 0 ∧
          Φ (h1SymbolSkyLift O_p 0 b₁' ((w 0, w 1), t)) =
            h1SymbolSkyLift Obar_p 0 a₁' ((P₁.angle w 0, P₁.angle w 1), t')))

end ProjectiveTwistorEinsteinGerms.Cards

end
