module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4b1a: B5 Triple-Overlap Associator Cocycle, Common Gevrey-1 Bounds, and Compactness `opParent` Radius
(`T_h_4c2d_lorentz_family_triple_and_gevrey_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) providing three
foundational lemmas for `s3-4b`:

1. **Clause (1) — Exact B5 triple-overlap associator cocycle on `W3`**: for any three paired
   real-structure charts at a common fiber `(O_p, O_pbar)` with pairwise normalized unitary
   intertwiners `(W₁₂, P₁₂)`, `(W₂₃, P₂₃)`, `(W₁₃, P₁₃)`, proves
   `(P₁₂ * O_p.phiOp b₁ b₂ P₂₃) * O_p.COp b₁ b₂ b₃ = JOp₁ i₁ (Obar_p.COp a₁ a₂ a₃) * P₁₃`
   on the B5-guarded triple overlap `W3` (`q ∈ W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃`,
   `Φ_{b1,b2} q ∈ W₂₃`, `Φ_J1 q ∈ Obar_p.O3Op a₁ a₂ a₃`).
2. **Clause (2) — Common uniform Gevrey-1 bounds across `Fin M`**: derives a single `(M_bd, A_bd)`
   satisfying `f1DropHasUniformGevrey (K_p m) (K_sq m j) (fun p => f1ToDrop 0 (ZOp m p j)) M_bd A_bd`
   simultaneously for all `m : Fin M` and `j : Fin n` (`IsPairedLorentzRealFamilyLiftV1` Clause e).
3. **Clause (3) — Uniform compactness `F.base.opParent` radius `ε_ov > 0`**: on any compact
   `K_c ⊆ Ω₀ ⊆ F.param` where `Ω₀` satisfies relative contact-overlap Hausdorffness, produces a
   uniform `ε_ov > 0` such that any two contact points `(y₁, y₂)` related by `(O p).phiY a₁ a₂`
   within `ε_ov` of `F.base.labelledCore` witnesses at `p₁, p₂ ∈ K_c` (with `dist p p₁, dist p p₂ < ε_ov`)
   automatically lie in a common `F.base.opParent b`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4b1a: fiberwise B5 triple-overlap associator cocycle on `W3`, common uniform Gevrey-1 bounds
across `Fin M`, and uniform compactness radius `ε_ov > 0` for `F.base.opParent` coverage. -/
def T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1 : Prop :=
  -- (1) Exact B5 triple-overlap associator cocycle on `W3`
  (∀ {Lam : ℂ} {ι : Type} {n₁ n₂ n₃ : ℕ}
      {O_p O_pbar : IndependentOperatorTuple ι}
      {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι} {ref₃ ref₃_bar : Fin n₃ → ι}
      {chartSwap₁ : Fin n₁ → Fin n₁} {chartSwap₂ : Fin n₂ → Fin n₂} {chartSwap₃ : Fin n₃ → Fin n₃}
      {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
      {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
      {R₃ R₃_bar : IndependentOperatorTuple (Fin n₃)}
      {J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁)}
      {J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂)}
      {J_aff₃_bar : CalibratedAffineHom (Fin n₃) (Fin n₃)}
      {JOp₁ : Fin n₁ → F1ZSym → F1ZSym}
      {JOp₂ : Fin n₂ → F1ZSym → F1ZSym}
      {JOp₃ : Fin n₃ → F1ZSym → F1ZSym}
      {i₁ : Fin n₁} {i₂ : Fin n₂} {i₃ : Fin n₃}
      {W₁₂ W₂₃ W₁₃ : Set F1PhasePt} {P₁₂ P₂₃ P₁₃ : F1ZSym},
      let Obar_p : IndependentOperatorTuple ι := conjOpTuple O_pbar
      let Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
      let Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
      let Rbar₃ : IndependentOperatorTuple (Fin n₃) := conjOpTuple R₃_bar
      let J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
      let J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
      let J_rev₃ : CalibratedAffineHom (Fin n₃) (Fin n₃) := conjCalibratedAffineHom J_aff₃_bar
      let j₁ : Fin n₁ := chartSwap₁ i₁
      let j₂ : Fin n₂ := chartSwap₂ i₂
      let j₃ : Fin n₃ := chartSwap₃ i₃
      let a₁ : ι := ref₁_bar i₁
      let a₂ : ι := ref₂_bar i₂
      let a₃ : ι := ref₃_bar i₃
      let b₁ : ι := ref₁ j₁
      let b₂ : ι := ref₂ j₂
      let b₃ : ι := ref₃ j₃
      IsIndependentOperatorObjectV2 Lam O_p →
      IsIndependentOperatorObjectV2 (star Lam) O_pbar →
      IsIndependentOperatorObjectV2 (star Lam) R₁_bar →
      IsIndependentOperatorObjectV2 (star Lam) R₂_bar →
      IsIndependentOperatorObjectV2 (star Lam) R₃_bar →
      IsOpFiniteRefinementV2 O_p R₁ ref₁ →
      IsOpFiniteRefinementV2 O_pbar R₁_bar ref₁_bar →
      IsOpFiniteRefinementV2 O_p R₂ ref₂ →
      IsOpFiniteRefinementV2 O_pbar R₂_bar ref₂_bar →
      IsOpFiniteRefinementV2 O_p R₃ ref₃ →
      IsOpFiniteRefinementV2 O_pbar R₃_bar ref₃_bar →
      f1IsSheafLocalOpMap (Rbar₁.UOp i₁) (opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁) (JOp₁ i₁)
        (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) →
      f1IsSheafLocalOpMap (Rbar₂.UOp i₂) (opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂) (JOp₂ i₂)
        (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) →
      f1IsSheafLocalOpMap (Rbar₃.UOp i₃) (opCompDtgt Rbar₃ R₃ J_rev₃ i₃ j₃) (JOp₃ i₃)
        (opCompPhaseMap Rbar₃ J_rev₃ i₃ j₃) →
      -- Pair (1, 2)
      IsOpen W₁₂ → f1IsConic W₁₂ → W₁₂ ⊆ f1ConicSector →
      g5IsNormalizedUnitary W₁₂ P₁₂ →
      W₁₂ ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ →
      W₁₂ ⊆ O_p.OOp b₁ b₂ →
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) W₁₂
        (opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂) →
      Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) W₁₂ (Obar_p.OOp a₁ a₂) →
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₂.UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W₁₂ →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
            (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ A))
            (g5Ad P₁₂ m (O_p.phiOp b₁ b₂ (JOp₂ i₂ A)))) →
      -- Pair (2, 3)
      IsOpen W₂₃ → f1IsConic W₂₃ → W₂₃ ⊆ f1ConicSector →
      g5IsNormalizedUnitary W₂₃ P₂₃ →
      W₂₃ ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ →
      W₂₃ ⊆ O_p.OOp b₂ b₃ →
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₂ b₃) (O_p.cY b₂ b₃)) W₂₃
        (opCompDtgt Rbar₃ R₃ J_rev₃ i₃ j₃) →
      Set.MapsTo (opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂) W₂₃ (Obar_p.OOp a₂ a₃) →
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₃.UOp i₃ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W₂₃ →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap Rbar₃ J_rev₃ i₃ j₃
            (f1ContactSymplect (O_p.phiY b₂ b₃) (O_p.cY b₂ b₃) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₂ i₂ (Obar_p.phiOp a₂ a₃ A))
            (g5Ad P₂₃ m (O_p.phiOp b₂ b₃ (JOp₃ i₃ A)))) →
      -- Pair (1, 3)
      IsOpen W₁₃ → f1IsConic W₁₃ → W₁₃ ⊆ f1ConicSector →
      g5IsNormalizedUnitary W₁₃ P₁₃ →
      W₁₃ ⊆ opCompDtgt Rbar₁ R₁ J_rev₁ i₁ j₁ →
      W₁₃ ⊆ O_p.OOp b₁ b₃ →
      Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₃) (O_p.cY b₁ b₃)) W₁₃
        (opCompDtgt Rbar₃ R₃ J_rev₃ i₃ j₃) →
      Set.MapsTo (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁) W₁₃ (Obar_p.OOp a₁ a₃) →
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₃.UOp i₃ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W₁₃ →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap Rbar₃ J_rev₃ i₃ j₃
            (f1ContactSymplect (O_p.phiY b₁ b₃) (O_p.cY b₁ b₃) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₃ A))
            (g5Ad P₁₃ m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A)))) →
      let W3 : Set F1PhasePt :=
        {q : F1PhasePt |
          q ∈ W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧
          f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q ∈ W₂₃ ∧
          opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ q ∈ Obar_p.O3Op a₁ a₂ a₃}
      f1ZEqOn W3
        (f1ZProd 0 0
          (f1ZProd 0 0 P₁₂ (O_p.phiOp b₁ b₂ P₂₃))
          (O_p.COp b₁ b₂ b₃))
        (f1ZProd 0 0 (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₃)) P₁₃)) ∧
  -- (2) Common uniform Gevrey-1 bounds across all finite charts `m : Fin M` and indices `j : Fin n`
  (∀ {k M n : ℕ}
      (Ω : Fin M → Set (H1PassiveParameterV1 k))
      (U_sq : Fin M → Fin n → Set F1PhasePt)
      (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym),
      (∀ m j, f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => ZOp m p j)) →
      ∀ (K_p : Fin M → Set (H1PassiveParameterV1 k))
        (K_sq : Fin M → Fin n → Set F1PhasePt),
        (∀ m, IsCompact (K_p m) ∧ K_p m ⊆ Ω m) →
        (∀ m j, IsCompact (K_sq m j) ∧ K_sq m j ⊆ U_sq m j) →
        ∃ M_bd A_bd : ℝ, ∀ m j,
          f1DropHasUniformGevrey (K_p m) (K_sq m j)
            (fun p : H1PassiveParameterV1 k => f1ToDrop 0 (ZOp m p j)) M_bd A_bd) ∧
  -- (3) Uniform compactness radius `ε_ov > 0` for pairwise `F.base.opParent` coverage
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (K_c Ω₀ : Set (H1PassiveParameterV1 k)),
      IsOpen Ω₀ → Ω₀ ⊆ F.param → IsCompact K_c → K_c ⊆ Ω₀ →
      (∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω₀ →
        ∀ (y₁ : P9Pt), y₁ ∈ (O p.1 p.2).UY i →
        ∀ (y₂ : P9Pt), y₂ ∈ (O p.1 p.2).UY j →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω₀ ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
      ∃ ε_ov : ℝ, 0 < ε_ov ∧
        ∀ (a₁ a₂ : ι) (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
          p ∈ Ω₀ → p₁ ∈ K_c → p₂ ∈ K_c →
          ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ →
          ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ →
          dist p p₁ < ε_ov → dist p p₂ < ε_ov →
          y₁ ∈ (O p.1 p.2).OY a₁ a₂ → (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ →
          dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
            ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) < ε_ov →
          dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
            ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) < ε_ov →
          ∃ b : β, (F.base.opParent b).i = a₁ ∧ (F.base.opParent b).j = a₂ ∧
            p ∈ (F.base.opParent b).param ∧
            f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i ∧
            f1ContactToPhase y₂ 1 ∈ (F.base.opParent b).U_j)

end ProjectiveTwistorEinsteinGerms.Cards

end
