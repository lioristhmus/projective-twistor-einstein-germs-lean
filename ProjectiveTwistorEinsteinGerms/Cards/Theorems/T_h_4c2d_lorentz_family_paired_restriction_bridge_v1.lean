module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.2b2: Fiberwise Exact Operator Restriction & Paired `J_aff / opCompDtgt / opPairedRealDsqV1 / opCompDov` Bridge
(`T_h_4c2d_lorentz_family_paired_restriction_bridge_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`;
zero legacy V2/order-0 predicates) providing two pure fiberwise bridges for S3.2b:

- **Part (A):** Single-fiber exact operator restriction (`H4C2cChosenRefinement`) together with
  exact overlap / operator equations (`R.OY`, `R.OOp`, `R.cY`, `R.phiOp`, `R.COp`) and fixed-mark
  `CalibratedAffineComparisonGermEq` for BOTH `h_to ∘ h_from = id` and `h_from ∘ h_to = id`.
- **Part (B):** Paired fiberwise bridge for `(O, Obar_src)` and `(Q, Q_bar)` equipped with
  chartwise paired Darboux contact diffeomorphisms `(Φ, c)` and `(Φ_bar, c_bar)` representing
  `(J_orig, J_orig_bar)` via `AtlasMapsTo`: establishes `IsIndependentOperatorObjectV2 Lam Rbar`,
  `IsCalibratedAffineComparison` for `J_aff` and `J_rev`, exact locus equalities
  `opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i)` and
  `opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j = R.UOp j`, exact phase-map formulas
  matching `f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i))` and its inverse, and the
  `opCompDov` inclusion from parent overlap membership.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2b2: pure fiberwise exact operator restriction with round-trip germ rigidity (A)
and paired restricted `J_aff` / `opCompDtgt` / `opCompPhaseMap` / `opPairedRealDsqV1` / `opCompDov`
bridge (B). -/
def T_h_4c2d_lorentz_family_paired_restriction_bridge_v1 : Prop :=
  -- (A) Single-fiber exact operator restriction + round-trip `CalibratedAffineComparisonGermEq`
  (∀ (Lam : ℂ) (ι : Type) (n : ℕ) (O : IndependentOperatorTuple ι)
      (ref : Fin n → ι) (U : Fin n → Set P9Pt),
      IsIndependentOperatorObjectV2 Lam O → (∀ a, IsOpen (U a)) →
      (∀ a, U a ⊆ O.UY (ref a)) → h4c2c_chartsCoverSky O 0 ref U →
      ∃ Q : H4C2cChosenRefinement Lam O ref U,
        let R := Q.object
        (∀ a b, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
        (∀ a b, R.OOp a b = {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ R.OY a b}) ∧
        (∀ a b, R.cY a b = O.cY (ref a) (ref b) ∧ R.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
        (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧
        (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
          (h4CompAffHom (opToCalibratedAffine R) Q.toHom Q.fromHom)
          (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
          (h4CompAffHom (opToCalibratedAffine O) Q.fromHom Q.toHom)
          (idCalibratedAffineHom (opToCalibratedAffine R))) ∧
  -- (B) Paired fiberwise `J_aff / J_rev / opCompDtgt / opCompPhaseMap / opPairedRealDsqV1 / opCompDov`
  (∀ (Lam : ℂ) (ι : Type) (n : ℕ)
      (O Obar_src : IndependentOperatorTuple ι)
      (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
      (U U_bar : Fin n → Set P9Pt)
      (Q : H4C2cChosenRefinement Lam O ref U)
      (Q_bar : H4C2cChosenRefinement (star Lam) Obar_src refBar U_bar)
      (J_orig J_orig_bar : CalibratedAffineHom ι ι)
      (Φ Φ_bar : Fin n → P9Pt → P9Pt) (c c_bar : Fin n → P9Pt → ℂ),
      let R := Q.object
      let R_bar := Q_bar.object
      let Rbar := conjOpTuple R_bar
      let Rbar_bar := conjOpTuple R
      let J_aff : CalibratedAffineHom (Fin n) (Fin n) :=
        h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src))
          (h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig)
          (conjCalibratedAffineHom Q_bar.toHom)
      let J_aff_bar : CalibratedAffineHom (Fin n) (Fin n) :=
        h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
          (h4CompAffHom (opToCalibratedAffine Obar_src) Q_bar.fromHom J_orig_bar)
          (conjCalibratedAffineHom Q.toHom)
      let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
      let J_rev_bar : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 (star Lam) Obar_src →
      (∀ a, IsOpen (U a) ∧ U a ⊆ O.UY (ref a) ∧
        ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ U a → q ∈ O.UOp (ref a)) →
      (∀ b, IsOpen (U_bar b) ∧ U_bar b ⊆ Obar_src.UY (refBar b) ∧
        ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ U_bar b → q ∈ Obar_src.UOp (refBar b)) →
      (∀ a b, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) →
      (∀ a b, R.OOp a b = {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ R.OY a b}) →
      (∀ a b, R_bar.OY a b = {y ∈ Obar_src.OY (refBar a) (refBar b) |
        y ∈ U_bar a ∧ Obar_src.phiY (refBar a) (refBar b) y ∈ U_bar b}) →
      (∀ a b, R_bar.OOp a b = {q ∈ Obar_src.OOp (refBar a) (refBar b) | f1PhaseToContact q ∈ R_bar.OY a b}) →
      (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
      IsCalibratedAffineComparison (opToCalibratedAffine O)
        (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src)) J_orig →
      IsCalibratedAffineComparison (opToCalibratedAffine Obar_src)
        (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_orig_bar →
      (fun x : MPt => (conjCalibratedAffineHom J_orig_bar).base (J_orig.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (fun x : MPt => J_orig.base ((conjCalibratedAffineHom J_orig_bar).base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (∀ j : Fin n, DifferentiableOn ℂ (Φ j) (U j) ∧
        ∀ y ∈ U j,
          conjVec (Φ j y) ∈ U_bar (chartSwapBar j) ∧
          AtlasMapsTo O.OY O.phiY (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
            J_orig.Vsrc J_orig.f (ref j, y) (refBar (chartSwapBar j), Φ j y) ∧
          AtlasMapsTo O.OY O.phiY (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
            (conjCalibratedAffineHom J_orig_bar).Vtgt (conjCalibratedAffineHom J_orig_bar).fInv
            (ref j, y) (refBar (chartSwapBar j), Φ j y) ∧
          c j y ≠ 0 ∧
          (∀ v : P9Pt, p81ContactForm (Φ j y) (fderiv ℂ (Φ j) y v) = c j y * p81ContactForm y v) ∧
          conjVec (Φ_bar (chartSwapBar j) (conjVec (Φ j y))) = y ∧
          star (c_bar (chartSwapBar j) (conjVec (Φ j y))) * c j y = 1) →
      (∀ i : Fin n, DifferentiableOn ℂ (Φ_bar i) (U_bar i) ∧
        ∀ u ∈ U_bar i,
          conjVec (Φ_bar i u) ∈ U (chartSwap i) ∧
          AtlasMapsTo Obar_src.OY Obar_src.phiY (conjOpTuple O).OY (conjOpTuple O).phiY
            J_orig_bar.Vsrc J_orig_bar.f (refBar i, u) (ref (chartSwap i), Φ_bar i u) ∧
          AtlasMapsTo Obar_src.OY Obar_src.phiY (conjOpTuple O).OY (conjOpTuple O).phiY
            (conjCalibratedAffineHom J_orig).Vtgt (conjCalibratedAffineHom J_orig).fInv
            (refBar i, u) (ref (chartSwap i), Φ_bar i u) ∧
          c_bar i u ≠ 0 ∧
          (∀ w : P9Pt, p81ContactForm (Φ_bar i u) (fderiv ℂ (Φ_bar i) u w) = c_bar i u * p81ContactForm u w) ∧
          conjVec (Φ (chartSwap i) (conjVec (Φ_bar i u))) = u ∧
          star (c (chartSwap i) (conjVec (Φ_bar i u))) * c_bar i u = 1) →
      IsIndependentOperatorObjectV2 Lam Rbar ∧
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev ∧
      J_rev.base 0 = 0 ∧
      (fun x : MPt => J_rev.base (J_aff.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun x : MPt => J_aff.base (J_rev.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff J_aff ∧
      (∀ i : Fin n, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i)) ∧
      (∀ i : Fin n, ∀ q ∈ R.UOp (chartSwap i),
        opCompPhaseMap Rbar J_rev i (chartSwap i) q =
          f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q) ∧
      (∀ i : Fin n, ∀ w ∈ Rbar.UOp i,
        let r := opCompPhaseMap Rbar_bar J_rev_bar (chartSwap i) i (conjVec w.1, conjVec w.2)
        (conjVec r.1, conjVec r.2) =
          f1ContactSymplect (fun z => conjVec (Φ_bar i (conjVec z)))
            (fun z => (c (chartSwap i) (conjVec (Φ_bar i (conjVec z))))⁻¹) w) ∧
      (∀ j : Fin n, opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j = R.UOp j) ∧
      (∀ i₁ i₂ : Fin n, ∀ q ∈ R.UOp (chartSwap i₁),
        q ∈ O.OOp (ref (chartSwap i₁)) (ref (chartSwap i₂)) →
        f1PhaseToContact q ∈ O.OY (ref (chartSwap i₁)) (ref (chartSwap i₂)) →
        O.phiY (ref (chartSwap i₁)) (ref (chartSwap i₂)) (f1PhaseToContact q) ∈ U (chartSwap i₂) →
        opCompPhaseMap Rbar J_rev i₁ (chartSwap i₁) q ∈
          f1ConjPhaseSet (Obar_src.OOp (refBar i₁) (refBar i₂)) →
        q ∈ opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
