module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.4a1a2: Paired Refinement `J_rev` Agreement & Cross-Chart Phase-Map/Unit Cocycle
(`T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing:

1. **Paired `J_rev` agreement with `J_rev_orig` (1c)**: any paired refinement comparison
   `J_rev = conjCalibratedAffineHom J_aff_bar` agrees with `J_rev_orig = conjCalibratedAffineHom J_aff_orig_bar`
   (`AtlasMapsTo` and exact `unit` transition law) on an open neighborhood `W_tgt` covering `R.Q 0` in every chart.
2. **Cross-chart phase-map & unit cocycle (1d)**: for any two paired refinements `(R₁, R₁_bar)` and
   `(R₂, R₂_bar)` of `(O, O_bar_src)`, `Obar.phiY / Obar.cY`, `O.phiY / O.cY`, `J_rev₁`, and `J_rev₂`
   satisfy the exact phase-map and contact-multiplier cocycle on open neighborhoods `(W₁, W₂)` covering
   `R₁.Q 0` and `R₂.Q 0` in every chart.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.4a1a2: paired refinement `J_rev` agreement with `J_rev_orig` and cross-chart
phase-map & contact-multiplier cocycle near the central sky. -/
def T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1 : Prop :=
  -- (1c) Paired refinement `J_rev` agrees with `J_rev_orig` near the central sky `R.Q 0`
  (∀ {Lam : ℂ} {ι : Type} {n : ℕ}
      {O O_bar_src : IndependentOperatorTuple ι}
      {R R_bar : IndependentOperatorTuple (Fin n)}
      {ref refBar : Fin n → ι}
      {h_from h_from_bar : CalibratedAffineHom (Fin n) ι}
      {J_aff_orig_bar : CalibratedAffineHom ι ι}
      {J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n)},
      let Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
      let Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
      let J_rev_orig : CalibratedAffineHom ι ι := conjCalibratedAffineHom J_aff_orig_bar
      let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 (star Lam) O_bar_src →
      IsIndependentOperatorObjectV2 Lam R →
      IsIndependentOperatorObjectV2 (star Lam) R_bar →
      IsOpFiniteRefinementV2 O R ref →
      IsOpFiniteRefinementV2 O_bar_src R_bar refBar →
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from →
      IsCalibratedAffineComparison (opToCalibratedAffine R_bar) (opToCalibratedAffine O_bar_src) h_from_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine O_bar_src)
        (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff →
      IsCalibratedAffineComparison (opToCalibratedAffine R_bar)
        (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_bar →
      ∃ W_tgt : Fin n → Set P9Pt,
        (∀ j : Fin n, IsOpen (W_tgt j) ∧ W_tgt j ⊆ R.UY j) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
          AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j →
          atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j ∈ W_tgt j) ∧
        (∀ (i j : Fin n) (y' : P9Pt),
          y' ∈ W_tgt j → y' ∈ J_rev.Vtgt j →
          AtlasInChart Rbar.OY (J_rev.fInv (j, y')) i →
          let y : P9Pt := atlasCoord Rbar.phiY (J_rev.fInv (j, y')) i
          AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev_orig.Vsrc J_rev_orig.f
            (refBar i, y) (ref j, y') ∧
          (y ∈ J_rev.Vsrc i →
            ∀ (k : ι) (u : P9Pt), u ∈ J_rev_orig.Vsrc k →
              AtlasSame Obar.OY Obar.phiY (k, u) (refBar i, y) →
              AtlasInChart O.OY (J_rev_orig.f (k, u)) (ref j) ∧
              atlasCoord O.phiY (J_rev_orig.f (k, u)) (ref j) = y' ∧
              J_rev.unit i j y * Obar.cY k (refBar i) u = J_rev_orig.unit k (ref j) u))) ∧
  -- (1d) Cross-chart phase-map & unit cocycle near the central sky from (1c)
  (∀ {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
      {O O_bar_src : IndependentOperatorTuple ι}
      {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
      {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
      {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
      {h_from₁ h_from₁_bar : CalibratedAffineHom (Fin n₁) ι}
      {h_from₂ h_from₂_bar : CalibratedAffineHom (Fin n₂) ι}
      {J_aff_orig_bar : CalibratedAffineHom ι ι}
      {J_aff₁ J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁)}
      {J_aff₂ J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂)},
      let Obar : IndependentOperatorTuple ι := conjOpTuple O_bar_src
      let Rbar₁ : IndependentOperatorTuple (Fin n₁) := conjOpTuple R₁_bar
      let Rbar₂ : IndependentOperatorTuple (Fin n₂) := conjOpTuple R₂_bar
      let J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁) := conjCalibratedAffineHom J_aff₁_bar
      let J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂) := conjCalibratedAffineHom J_aff₂_bar
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 (star Lam) O_bar_src →
      IsIndependentOperatorObjectV2 Lam R₁ →
      IsIndependentOperatorObjectV2 (star Lam) R₁_bar →
      IsIndependentOperatorObjectV2 Lam R₂ →
      IsIndependentOperatorObjectV2 (star Lam) R₂_bar →
      IsOpFiniteRefinementV2 O R₁ ref₁ →
      IsOpFiniteRefinementV2 O_bar_src R₁_bar ref₁_bar →
      IsOpFiniteRefinementV2 O R₂ ref₂ →
      IsOpFiniteRefinementV2 O_bar_src R₂_bar ref₂_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine O) h_from₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar) (opToCalibratedAffine O_bar_src) h_from₁_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine R₂) (opToCalibratedAffine O) h_from₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar) (opToCalibratedAffine O_bar_src) h_from₂_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine O_bar_src)
        (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff_orig_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine R₁) (opToCalibratedAffine Rbar₁) J_aff₁ →
      IsCalibratedAffineComparison (opToCalibratedAffine R₁_bar)
        (conjCalibratedAffineTuple (opToCalibratedAffine R₁)) J_aff₁_bar →
      IsCalibratedAffineComparison (opToCalibratedAffine R₂) (opToCalibratedAffine Rbar₂) J_aff₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine R₂_bar)
        (conjCalibratedAffineTuple (opToCalibratedAffine R₂)) J_aff₂_bar →
      ∃ (W₁ : Fin n₁ → Set P9Pt) (W₂ : Fin n₂ → Set P9Pt),
        (∀ j₁, IsOpen (W₁ j₁) ∧ W₁ j₁ ⊆ R₁.UY j₁) ∧
        (∀ j₂, IsOpen (W₂ j₂) ∧ W₂ j₂ ⊆ R₂.UY j₂) ∧
        (∀ ab1 ab2 z j₁, AtlasInChart R₁.OY (R₁.Q 0 ab1 ab2 z) j₁ →
          atlasCoord R₁.phiY (R₁.Q 0 ab1 ab2 z) j₁ ∈ W₁ j₁) ∧
        (∀ ab1 ab2 z j₂, AtlasInChart R₂.OY (R₂.Q 0 ab1 ab2 z) j₂ →
          atlasCoord R₂.phiY (R₂.Q 0 ab1 ab2 z) j₂ ∈ W₂ j₂) ∧
        (∀ (i₁ j₁ : Fin n₁) (i₂ j₂ : Fin n₂) (y₁' : P9Pt),
          let a₁ := ref₁_bar i₁; let a₂ := ref₂_bar i₂
          let b₁ := ref₁ j₁; let b₂ := ref₂ j₂
          y₁' ∈ W₁ j₁ → y₁' ∈ O.OY b₁ b₂ →
          let y₂' := O.phiY b₁ b₂ y₁'
          y₂' ∈ W₂ j₂ →
          y₁' ∈ J_rev₁.Vtgt j₁ → y₂' ∈ J_rev₂.Vtgt j₂ →
          AtlasInChart Rbar₁.OY (J_rev₁.fInv (j₁, y₁')) i₁ →
          AtlasInChart Rbar₂.OY (J_rev₂.fInv (j₂, y₂')) i₂ →
          let y₁ := atlasCoord Rbar₁.phiY (J_rev₁.fInv (j₁, y₁')) i₁
          let y₂ := atlasCoord Rbar₂.phiY (J_rev₂.fInv (j₂, y₂')) i₂
          AtlasSame Obar.OY Obar.phiY (a₁, y₁) (a₂, y₂) ∧
          y₁ ∈ Obar.OY a₁ a₂ ∧ Obar.phiY a₁ a₂ y₁ = y₂ ∧
          (y₁ ∈ J_rev₁.Vsrc i₁ → y₂ ∈ J_rev₂.Vsrc i₂ →
            J_rev₂.unit i₂ j₂ y₂ * Obar.cY a₁ a₂ y₁ = O.cY b₁ b₂ y₁' * J_rev₁.unit i₁ j₁ y₁ ∧
            ∀ t : ℂ, t ≠ 0 →
              f1ContactSymplect (Obar.phiY a₁ a₂) (Obar.cY a₁ a₂)
                (opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁ (f1ContactToPhase y₁' t)) =
              opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
                (f1ContactSymplect (O.phiY b₁ b₂) (O.cY b₁ b₂) (f1ContactToPhase y₁' t)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
