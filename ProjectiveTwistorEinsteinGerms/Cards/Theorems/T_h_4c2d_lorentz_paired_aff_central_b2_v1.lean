module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.1b2b1b: Local Paired Holomorphic Calibrated-Affine Comparison Family
(`T_h_4c2d_lorentz_paired_aff_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`) assembling from the
S3.1a normal-metric family `(Ω_cov, r_G, ρ_N, B_N, G, gN, φ_exp, ψ_exp)`, relative sky coordinates
`P_open`, and relative Hausdorffness on `Ω_cov` the derived jointly holomorphic paired
calibrated-affine comparison family `(Ω_m, ρ_base, J_aff_orig, J_aff_orig_bar)` around every
`p₀ ∈ Ω_cov`, with the same conclusion as Part (2c) of `T_h_4c2d_lorentz_family_normal_metric_and_aff_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2b1b: around every `p₀ ∈ Ω_cov`, constructs a paired open neighborhood
`(Ω_m, h4ConjParamV1 ⁻¹' Ω_m)` (self-conjugate with `J_aff_orig_bar = J_aff_orig` on the real
slice and disjoint off it) carrying jointly holomorphic paired calibrated-affine comparisons
`(J_aff_orig, J_aff_orig_bar)` satisfying `IsPairedCalibratedAffineRealFamilyV1` with base germ
`conjBaseMap (φ_exp p̄) ∘ ψ_exp p`. -/
def T_h_4c2d_lorentz_paired_aff_central_b2_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} [Fintype ι]
    (B Ω_cov : Set (H1PassiveParameterV1 k)) (P_open : Set (H1PassivePointV1 k))
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (r_G ρ_N B_N : ℝ)
    (G gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    IsOpen B → IsOpen Ω_cov → Ω_cov ⊆ B →
    (∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) →
    H1RelativeContactSkyCoordinatesV1 B P_open Cf (h1CanonicalHomogeneousSkyV1 O) →
    Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open →
    (∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2)) →
    (∀ p ∈ Ω_cov, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
    0 < r_G → 0 < ρ_N → 0 < B_N →
    (∀ j l : Index,
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => G q j l)
        (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G,
      (G q).det ≠ 0 ∧ ∀ j l : Index, G q j l = G q l j) →
    (∀ j l : Index,
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => gN q j l)
        (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N,
      (∀ j l : Index, gN q j l = gN q l j) ∧ (gN q).det ≠ 0 ∧
      ∀ j l : Index, ‖gN q j l‖ ≤ B_N ∧ ‖(gN q)⁻¹ j l‖ ≤ B_N) →
    AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) →
    AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G) →
    (∀ p ∈ Ω_cov,
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      CalibratedAffineRecovers (Cf p) (fun x : Point => G (p, x)) ∧
      gN (p, 0) = FixedTangent.metric ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x : Point => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      ψ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun y : Point => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x : Point => φ_exp (p, x))
        (fun x : Point => gN (p, x)) (fun x : Point => G (p, x)) ∧
      IsFixedMarkIsometryVia (fun y : Point => ψ_exp (p, y))
        (fun x : Point => G (p, x)) (fun x : Point => gN (p, x)) ∧
      (fun x : Point => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun y : Point => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
      ∀ x ∈ Metric.ball (0 : Point) ρ_N,
        gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x))) →
    ∀ p₀ ∈ Ω_cov,
      -- Graph closure only on original central-sky endpoints at p₀ and its partner.
      (∀ p : H1PassiveParameterV1 k, p = p₀ ∨ p = h4ConjParamV1 p₀ →
        ∀ (i j : ι) (y₁ y₂ : P9Pt),
        (∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p).O (Cf p).phi (i, y₁) ((Cf p).Q 0 a b z)) →
        (∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p).O (Cf p).phi (j, y₂) ((Cf p).Q 0 a b z)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_cov ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
      ∃ (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
        (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι),
        let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
        IsOpen Ω_m ∧ p₀ ∈ Ω_m ∧ Ω_m ⊆ Ω_cov ∧
        (h4ConjParamV1 p₀ = p₀ → Ωbar_m = Ω_m ∧ J_aff_orig_bar = J_aff_orig) ∧
        (h4ConjParamV1 p₀ ≠ p₀ → Disjoint Ω_m Ωbar_m) ∧
        IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar ∧
        IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig ∧
        (∀ p ∈ Ω_m,
          (J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        (∀ p ∈ Ωbar_m,
          (J_aff_orig_bar p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))))

end ProjectiveTwistorEinsteinGerms.Cards

end
