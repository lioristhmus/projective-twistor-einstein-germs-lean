module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.5a: Direct Proposition J.7 Curved Rank-4 Antilinear Duality Family
(`T_h_4c2d_lorentz_family_j7_duality_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`)
formalizing Leaf S3.5a of Audit Item S3:

1. Flat-frame / central-spin naturality `J6LorentzDualityNaturality` on any `OpPhysicalComparison`;
2. From a symmetric normal-coordinate Einstein metric family `gN` with geodesic exponential charts
   `(φ_exp, ψ_exp)` over a `h4ConjParamV1`-symmetric open set `Ω_in` containing a symmetric compact
   set `K_sub`, constructs a symmetric open neighborhood `Ω_j7` (`K_sub ⊆ Ω_j7 ⊆ Ω_in`,
   `IsCompact (closure Ω_j7)`, `closure Ω_j7 ⊆ Ω_in`), uniform radii `(ρ_N, r_N, K_N, Tm_N)`,
   jointly holomorphic radial frame `F_N`, geodesic flow `γ_N`, and globally glued curved Einstein
   local-twistor transport `P_LT` realizing `IsCurvedLorentzDualityFamilyV1` (paired Hermitian
   conservation, global `J6CurvedLorentzPairedCocycle`, infinity-form duality including `Λ = 0`,
   curved raywise flag exchange, curved transported point-plane duality, and real-slice
   `IsMarkedRealLorentzEinsteinGerm` + `IsComplexificationOf`);
3. Monotonicity of `IsCurvedLorentzDualityFamilyV1` under shrinking to any `h4ConjParamV1`-symmetric
   open subset `Ω₂ ⊆ Ω₁`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.5a: flat-frame/central-spin `J6LorentzDualityNaturality`, direct J.7 curved
rank-4 antilinear duality family construction `IsCurvedLorentzDualityFamilyV1`, and monotonicity
under shrinking `Ω_cov`. -/
def T_h_4c2d_lorentz_family_j7_duality_v1 : Prop :=
  -- (1) Flat-frame / central-spin naturality (M3)
  (∀ (Λ : ℂ) {ι κ : Type} (comp : OpPhysicalComparison ι κ),
      J6LorentzDualityNaturality Λ comp) ∧
  -- (2) Direct J.7 curved rank-4 antilinear duality family builder on symmetric normal Einstein gN
  (∀ {k : ℕ} (L : GenerationParam k → ℂ → ℂ)
      (K_sub Ω_in : Set (H1PassiveParameterV1 k))
      (r_G ρ_in B_N : ℝ)
      (G gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
      IsCompact K_sub →
      (∀ p ∈ K_sub, h4ConjParamV1 p ∈ K_sub) →
      IsOpen Ω_in → K_sub ⊆ Ω_in →
      (∀ p ∈ Ω_in, h4ConjParamV1 p ∈ Ω_in) →
      0 < r_G → 0 < ρ_in → 0 < B_N →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_in →
      (∀ p ∈ Ω_in, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => gN q a b)
          (Ω_in ×ˢ Metric.ball (0 : Point) ρ_in)) →
      (∀ q ∈ Ω_in ×ˢ Metric.ball (0 : Point) ρ_in,
        (∀ a b : Index, gN q a b = gN q b a) ∧ (gN q).det ≠ 0 ∧
        ∀ a b : Index, ‖gN q a b‖ ≤ B_N ∧ ‖(gN q)⁻¹ a b‖ ≤ B_N) →
      AnalyticOnNhd ℂ φ_exp (Ω_in ×ˢ Metric.ball (0 : Point) ρ_in) →
      AnalyticOnNhd ℂ ψ_exp (Ω_in ×ˢ Metric.ball (0 : Point) ρ_in) →
      (∀ p ∈ Ω_in,
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let Λ_p : ℂ := L p.1 p.2
        gN (p, 0) = FixedTangent.metric ∧
        IsMarkedNormalEinsteinOn Λ_p (fun x : Point => gN (p, x)) ρ_in ∧
        IsMarkedEinsteinGerm Λ_p (fun x : Point => gN (p, x)) ∧
        IsFixedMarkIsometryVia (fun x : Point => φ_exp (p, x))
          (fun x : Point => gN (p, x)) (fun x : Point => G (p, x)) ∧
        IsFixedMarkIsometryVia (fun y : Point => ψ_exp (p, y))
          (fun x : Point => G (p, x)) (fun x : Point => gN (p, x)) ∧
        (fun x : Point => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
        (fun y : Point => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
        ∀ x ∈ Metric.ball (0 : Point) ρ_in,
          gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x))) →
      ∃ (Ω_j7 : Set (H1PassiveParameterV1 k)) (ρ_N r_N K_N Tm_N : ℝ)
        (F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        IsOpen Ω_j7 ∧ K_sub ⊆ Ω_j7 ∧ Ω_j7 ⊆ Ω_in ∧
        IsCompact (closure Ω_j7) ∧ closure Ω_j7 ⊆ Ω_in ∧
        (∀ p ∈ Ω_j7, h4ConjParamV1 p ∈ Ω_j7) ∧
        ρ_N ≤ ρ_in ∧
        IsCurvedLorentzDualityFamilyV1 L Ω_j7 r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT) ∧
  -- (3) Monotonicity of IsCurvedLorentzDualityFamilyV1 under symmetric open shrinking
  (∀ {k : ℕ} (L : GenerationParam k → ℂ → ℂ)
      (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsOpen Ω₂ → Ω₂ ⊆ Ω₁ → (∀ p ∈ Ω₂, h4ConjParamV1 p ∈ Ω₂) →
      IsCurvedLorentzDualityFamilyV1 L Ω₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT →
      IsCurvedLorentzDualityFamilyV1 L Ω₂ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT)

end ProjectiveTwistorEinsteinGerms.Cards

end
