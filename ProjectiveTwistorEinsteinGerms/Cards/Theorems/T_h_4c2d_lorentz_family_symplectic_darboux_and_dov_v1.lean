module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3 Helper S3.2c1: Symplectic-Jacobian Local-Darboux Extraction and `Dov` / `D3` Phase-Map Cocycle Geometry
(`T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1`)

Pure statement card (imports ONLY already-registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing:

1. Analyticity of the underlying phase map of any sheaf-local operator map on open conic domains;
2. Fiberwise phase-map analyticity (`opCompPhaseMap`, `ΦInv`), open conic geometry of `opCompDov`
   and `opCompD3`, exact overlap phase-map cocycle `Φ_L = Φ_R` on `opCompDov`, and local analytic
   Darboux contact diffeomorphism extractions on `opCompDov` and `opCompD3` ready for `T_h_4c2a`
   Clauses (5) and (6).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2c1: analyticity of sheaf-local phase maps plus symplectic-Jacobian local-Darboux
extraction and `opCompDov` / `opCompD3` phase-map cocycle geometry. -/
def T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1 : Prop :=
  -- (1) Any sheaf-local operator map on open conic domains has an analytic phase map.
  (∀ {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt},
      IsOpen D_src → f1IsConic D_src → IsOpen D_tgt → f1IsConic D_tgt →
      Set.MapsTo Φ D_tgt D_src → f1IsSheafLocalOpMap D_src D_tgt φ Φ →
      AnalyticOnNhd ℂ Φ D_tgt) ∧
  -- (2) Symplectic-Jacobian local-Darboux extraction + `opCompDov` / `opCompD3` geometry & cocycle.
  (∀ {n : ℕ} {Lam : ℂ} {R Rbar : IndependentOperatorTuple (Fin n)}
      {J_rev : CalibratedAffineHom (Fin n) (Fin n)}
      {chartSwap : Fin n → Fin n} {JOp JOpInv : Fin n → F1ZSym → F1ZSym}
      {ΦInv : Fin n → F1PhasePt → F1PhasePt},
      IsIndependentOperatorObjectV2 Lam R →
      IsIndependentOperatorObjectV2 Lam Rbar →
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev →
      (∀ i, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i)) →
      (∀ i,
        f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i))
          (JOp i) (opCompPhaseMap Rbar J_rev i (chartSwap i)) ∧
        f1IsSheafLocalOpMap (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i)
          (JOpInv i) (ΦInv i) ∧
        Set.MapsTo (opCompPhaseMap Rbar J_rev i (chartSwap i))
          (opCompDtgt Rbar R J_rev i (chartSwap i)) (Rbar.UOp i) ∧
        Set.MapsTo (ΦInv i) (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i)) ∧
        (∀ q ∈ opCompDtgt Rbar R J_rev i (chartSwap i),
          ΦInv i (opCompPhaseMap Rbar J_rev i (chartSwap i) q) = q) ∧
        (∀ w ∈ Rbar.UOp i,
          opCompPhaseMap Rbar J_rev i (chartSwap i) (ΦInv i w) = w) ∧
        (∀ w ∈ Rbar.UOp i, ∀ c : ℂ, c ≠ 0 →
          ΦInv i (w.1, c • w.2) = ((ΦInv i w).1, c • (ΦInv i w).2))) →
      -- (2a) Analyticity of `opCompPhaseMap` and `ΦInv`
      (∀ i, AnalyticOnNhd ℂ (opCompPhaseMap Rbar J_rev i (chartSwap i)) (R.UOp (chartSwap i)) ∧
        AnalyticOnNhd ℂ (ΦInv i) (Rbar.UOp i)) ∧
      -- (2b) `Dov` open conic, `Φ_L = Φ_R` cocycle on `Dov`, and local Darboux for `Φ_R`
      (∀ i₁ i₂ : Fin n,
        let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
        let Dov := opCompDov Rbar R J_rev i₁ i₂ j₁ j₂
        let Φ_R : F1PhasePt → F1PhasePt :=
          fun q => opCompPhaseMap Rbar J_rev i₂ j₂ (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q)
        let Φ_L : F1PhasePt → F1PhasePt :=
          fun q => f1ContactSymplect (Rbar.phiY i₁ i₂) (Rbar.cY i₁ i₂) (opCompPhaseMap Rbar J_rev i₁ j₁ q)
        IsOpen Dov ∧ f1IsConic Dov ∧ Dov ⊆ f1ConicSector ∧
        (∀ q ∈ Dov, Φ_L q = Φ_R q) ∧
        (∀ q0 ∈ Dov,
          let y0' := f1PhaseToContact q0
          ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
            0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
            AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
            c_c y0' ≠ 0 ∧
            (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
              p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
            (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
            h2ConicTube (p9ToH2Pt y0') r0 ⊆ Dov ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ Rbar.UOp i₂ ∧
            ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ_R q = f1ContactSymplect Φ_c c_c q)) ∧
      -- (2c) `D3` open conic, `D3` maps into `Dov`, and local Darboux for `Φ_3`
      (∀ i₁ i₂ i₃ : Fin n,
        let j₁ := chartSwap i₁; let j₂ := chartSwap i₂; let j₃ := chartSwap i₃
        let D3 := opCompD3 Rbar R J_rev i₁ i₂ i₃ j₁ j₂ j₃
        let Φ_3 : F1PhasePt → F1PhasePt :=
          fun q => opCompPhaseMap Rbar J_rev i₃ j₃ (f1ContactSymplect (R.phiY j₁ j₃) (R.cY j₁ j₃) q)
        IsOpen D3 ∧ f1IsConic D3 ∧ D3 ⊆ f1ConicSector ∧
        D3 ⊆ opCompDov Rbar R J_rev i₁ i₂ j₁ j₂ ∧ D3 ⊆ opCompDov Rbar R J_rev i₁ i₃ j₁ j₃ ∧
        Set.MapsTo (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂)) D3 (opCompDov Rbar R J_rev i₂ i₃ j₂ j₃) ∧
        (∀ q0 ∈ D3,
          let y0' := f1PhaseToContact q0
          ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
            0 < r0 ∧ AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
            AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧ AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
            c_c y0' ≠ 0 ∧
            (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
              p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
            (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧ (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
            h2ConicTube (p9ToH2Pt y0') r0 ⊆ D3 ∧ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ Rbar.UOp i₃ ∧
            ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ_3 q = f1ContactSymplect Φ_c c_c q)))

end ProjectiveTwistorEinsteinGerms.Cards

end
