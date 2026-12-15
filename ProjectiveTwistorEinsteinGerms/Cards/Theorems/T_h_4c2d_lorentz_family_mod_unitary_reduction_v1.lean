module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2a: Unitary Factorization & `End(ℳ_0) = ℂ` Reduction for Cross-Chart Module Gluing
(`T_h_4c2d_lorentz_family_mod_unitary_reduction_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
factoring the purely operator/module algebraic core of S3.4a1m2 (with zero root-atlas binders):
given two paired refinements `(R₁, R₁_bar)` and `(R₂, R₂_bar)` of `(O_p, O_pbar)`, their
physical comparisons `(comp₁, comp₂)`, two local physical parent charts `(P₁, P₂)` covering a
target sky point `pt₀ = (q₀, t₀) ∈ W_tgt`, and a pairwise gluing unit `P` on `W_gl`:
- Factors the conjugated cross-chart module maps `(L_raw, R_raw)` via `O_p`/`Obar_p` triple
  associators and `comp₁`/`comp₂` module overlap descent into normalized unitary prefixes `U₁, U₂`
  (`f1FirstUnitClass`) on an open conic `U_t'` over a shrunk ball `V_t' ∋ q_t1`,
- Applies S3.4a1m1 (`End(ℳ_0) = ℂ`) to obtain a local constant `c : ℂ` with
  `U₂ · τ_{b₁'b₂'} · FMod₂(i₂', j₂') · τ̄_{a₂'a₁'} u = c • (U₁ · FMod₁(i₁', j₁') u)`,
- Proves that `c = 1` descends via the `O_p`/`Obar_p` associator and `O_p.tauMod 0 b₁' b₁`
  invertibility back to pointwise cross-chart gluing
  `jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v) k pt₀.1 pt₀.2 = O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)) k pt₀.1 pt₀.2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2a: Unitary factorization, `End(ℳ_0) = ℂ` scalar reduction, and `c = 1` descent for
cross-chart module gluing at a target point `pt₀ ∈ W_tgt`. -/
def T_h_4c2d_lorentz_family_mod_unitary_reduction_v1 : Prop :=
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
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) (pt₀ : (ℂ × ℂ) × ℂ)
    (q_t1 q_t2 : ℂ × ℂ) (d : ℤ) (v : OpModSec),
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
    -- Core physical comparison data for `comp₁` and `comp₂` (clauses 0–5 of `IsRootedOpPhysicalComparisonV1`)
    comp₁.affHom = J_rev₁ → J_rev₁.base 0 = 0 →
    (∀ i : Fin n₁, comp₁.kOp i (chartSwap₁ i) = JOp₁ i ∧ comp₁.FMod i (chartSwap₁ i) = jMod₁ i) →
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
    (∀ i j,
      (∀ Ws Wt, OpCompModPair Rbar₁ R₁ J_rev₁ i j Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Ws m1 m2 → opModEqOn Wt (comp₁.FMod i j m1) (comp₁.FMod i j m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (comp₁.FMod i j (opModAdd m1 m2)) (opModAdd (comp₁.FMod i j m1) (comp₁.FMod i j m2))) ∧
        (∀ d (c : ℂ) u, opModIsAnalytic d Ws u →
          opModEqOn Wt (comp₁.FMod i j (opModSmul c u)) (opModSmul c (comp₁.FMod i j u))) ∧
        (∀ d u, opModIsAnalytic d Ws u → opModIsAnalytic d Wt (comp₁.FMod i j u))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ Ws Wt, OpCompModBiPair Rbar₁ R₁ J_rev₁ i j Ws Wt →
          (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 →
            opModEqOn Wt m1 m2 → opModEqOn Ws (inv m1) (inv m2)) ∧
          (∀ d (c : ℂ) u, opModIsAnalytic d Wt u →
            opModEqOn Ws (inv (opModSmul c u)) (opModSmul c (inv u))) ∧
          (∀ d u, opModIsAnalytic d Wt u → opModIsAnalytic d Ws (inv u)) ∧
          (∀ d u, opModIsAnalytic d Ws u → opModEqOn Ws (inv (comp₁.FMod i j u)) u) ∧
          (∀ d u, opModIsAnalytic d Wt u → opModEqOn Wt (comp₁.FMod i j (inv u)) u)) ∧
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
    comp₂.affHom = J_rev₂ → J_rev₂.base 0 = 0 →
    (∀ i : Fin n₂, comp₂.kOp i (chartSwap₂ i) = JOp₂ i ∧ comp₂.FMod i (chartSwap₂ i) = jMod₂ i) →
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
    -- Gluing unit `P` on `W_gl`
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
    -- Cross-chart sky agreement for `(J_rev₁, J_rev₂)` on `O_p.Q 0` (from `s3-4a1a2` Clause 1d)
    (∀ (a b : Fin n₁) (c e : Fin n₂) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) b →
      AtlasInChart R₂.OY (R₂.Q 0 ab1 ab2 z) e →
      let y₁' := atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) b
      let y₂' := atlasCoord R₂.phiY (R₂.Q 0 ab1 ab2 z) e
      AtlasInChart Rbar₁.OY (J_rev₁.fInv (b, y₁')) a →
      AtlasInChart Rbar₂.OY (J_rev₂.fInv (e, y₂')) c →
      let y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (b, y₁')) a
      let y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (e, y₂')) c
      AtlasSame Obar_p.OY Obar_p.phiY (ref₁_bar a, y₁) (ref₂_bar c, y₂) ∧
      ∀ t : ℂ, t ≠ 0 →
        f1ContactSymplect (Obar_p.phiY (ref₁_bar a) (ref₂_bar c)) (Obar_p.cY (ref₁_bar a) (ref₂_bar c))
          (opCompPhaseMap Rbar₁ J_rev₁ a b (f1ContactToPhase y₁' t)) =
        opCompPhaseMap Rbar₂ J_rev₂ c e
          (f1ContactSymplect (O_p.phiY (ref₁ b) (ref₂ e)) (O_p.cY (ref₁ b) (ref₂ e))
            (f1ContactToPhase y₁' t))) →
    -- Module domains `(W_src, W_tgt)`, target point `pt₀ ∈ W_tgt`, and covering coordinates `(q_t1, q_t2)`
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
    pt₀ ∈ W_tgt →
    P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1 (R₁.modPatch j₁').1 (R₁.modPatch j₁').2 q_t1 →
    (![q_t1.1, q_t1.2] : H3ModQ) ∈ P₁.target →
    P1P1Same (O_p.modPatch b₁).1 (O_p.modPatch b₁).2 pt₀.1 (R₂.modPatch j₂').1 (R₂.modPatch j₂').2 q_t2 →
    (![q_t2.1, q_t2.2] : H3ModQ) ∈ P₂.target →
    opModIsAnalytic d W_src v →
    ∃ (V_t' : Set H3ModQ) (U_s' U_t' : Set F1PhasePt) (U₁ U₂ : F1ZSym) (c : ℂ),
      IsOpen V_t' ∧ (![q_t1.1, q_t1.2] : H3ModQ) ∈ V_t' ∧ V_t' ⊆ P₁.target ∧
      IsOpen (P₁.angle '' V_t') ∧ P₁.angle '' V_t' ⊆ P₁.source ∧
      Set.MapsTo P₁.angle V_t' (P₁.angle '' V_t') ∧
      Set.MapsTo P₁.angleInv (P₁.angle '' V_t') V_t' ∧
      OpModDomLiftsInto Obar_p 0 a₁' U_s' (h1SymbolCone (P₁.angle '' V_t')) ∧
      OpModDomLiftsInto O_p 0 b₁' U_t' (h1SymbolCone V_t') ∧
      f1ZIsAnalytic 0 U_t' U₁ ∧ f1FirstUnitClass U_t' U₁ ∧
      f1ZIsAnalytic 0 U_t' U₂ ∧ f1FirstUnitClass U_t' U₂ ∧
      (∀ u : OpModSec, opModIsAnalytic 0 (h1SymbolCone (P₁.angle '' V_t')) u →
        opModEqOn (h1SymbolCone V_t')
          (O_p.modAct 0 b₁' U₂ (O_p.tauMod 0 b₁' b₂' (comp₂.FMod i₂' j₂' (Obar_p.tauMod 0 a₂' a₁' u))))
          (opModSmul c (O_p.modAct 0 b₁' U₁ (comp₁.FMod i₁' j₁' u)))) ∧
      (c = 1 → ∀ k : ℤ,
        jMod₁ i₁ (Obar_p.tauMod 0 a₁ a₂ v) k pt₀.1 pt₀.2 =
          O_p.modAct 0 b₁ P (O_p.tauMod 0 b₁ b₂ (jMod₂ i₂ v)) k pt₀.1 pt₀.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
