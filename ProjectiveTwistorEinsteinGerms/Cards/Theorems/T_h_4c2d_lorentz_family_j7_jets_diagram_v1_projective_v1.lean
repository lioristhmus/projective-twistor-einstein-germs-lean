module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.5: Direct J.7 Curved Rank-4 Antilinear Duality, Finite Jets, and Complex & Real-Slice Conditioned Diagram Compatibility
(`T_h_4c2d_lorentz_family_j7_jets_diagram_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`)
formalizing Helper S3.5 of Audit Item S3 (`T_h_4c2d_lorentz_real_family_v1`), with zero dependence
on S3.3 or S3.4 (quantifying universally over any paired chart family satisfying
`IsRootedOpRealFamilyChartV1`):

1. **Flat-frame / central-spin naturality (`J6LorentzDualityNaturality`)** on any
   `OpPhysicalComparison` (**M3**);
2. **Direct Proposition J.7 curved rank-4 antilinear duality family
   (`IsCurvedLorentzDualityFamilyV1`)**: builder from a symmetric normal Einstein metric family
   `(gN, φ_exp, ψ_exp)` (as supplied by S3.1 `T_h_4c2d_lorentz_family_normal_metric_and_aff_v1`)
   plus monotonicity under shrinking to any `h4ConjParamV1`-symmetric open subset `Ω₂ ⊆ Ω₁` (**M2**);
3. **Complex finite-jet & conditioned-finite-diagram compatibility
   (`IsLorentzRealFamilyJetsAndDiagramCompatV1`)** on ANY paired chart family satisfying
   `IsRootedOpRealFamilyChartV1` + `IsCurvedLorentzDualityFamilyV1`;
4. **Real-slice real-analyticity, real Lorentzian Einstein family `gR`, & real-compatible
   conditioned finite diagram compatibility (`IsRealSliceDiagramAndRealAnalyticCompatV1`)** on ANY
   paired chart family satisfying `IsRootedOpRealFamilyChartV1` + `IsCurvedLorentzDualityFamilyV1`
   + `IsRealSliceLorentzCompatibleOpFamilyV1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.5: flat-frame/central-spin `J6LorentzDualityNaturality`, direct J.7 curved
rank-4 antilinear duality family builder & monotonicity (`IsCurvedLorentzDualityFamilyV1`),
complex finite-jet & conditioned-diagram compatibility (`IsLorentzRealFamilyJetsAndDiagramCompatV1`),
and real-slice real-analyticity / real Lorentzian Einstein family / real-compatible diagram
compatibility (`IsRealSliceDiagramAndRealAnalyticCompatV1Projective`). -/
def T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1 : Prop :=
  -- (1) Flat-frame / central-spin naturality (M3)
  (∀ (Λ : ℂ) {ι κ : Type} (comp : OpPhysicalComparison ι κ),
      J6LorentzDualityNaturality Λ comp) ∧
  -- (2a) Direct J.7 curved rank-4 antilinear duality family builder on symmetric normal Einstein gN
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
  -- (2b) Monotonicity of IsCurvedLorentzDualityFamilyV1 under symmetric open shrinking
  (∀ {k : ℕ} (L : GenerationParam k → ℂ → ℂ)
      (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsOpen Ω₂ → Ω₂ ⊆ Ω₁ → (∀ p ∈ Ω₂, h4ConjParamV1 p ∈ Ω₂) →
      IsCurvedLorentzDualityFamilyV1 L Ω₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT →
      IsCurvedLorentzDualityFamilyV1 L Ω₂ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT) ∧
  -- (3) Complex finite-jet & conditioned-finite-diagram compatibility on any paired chart family
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (M : ℕ) (paramSwap : Fin M → Fin M)
      (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
      (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
      (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
      (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
      (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
      (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
      (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ m : Fin M,
        let m' : Fin M := paramSwap m
        IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
          (chartSwap m) (chartSwap m') (R m) (R m') (h_to m) (h_to m') (h_from m)
          (J_aff_orig m) (J_aff_orig m') (J_aff m) (J_aff m')
          (U_tgt m) (U_tgt m') (U_sq m) (U_sq m') (U_ov m)
          (JOp m) (JOp m') (TOp m) (ZOp m) (ZOp m') (jMod m) (jMod m') (comp m)
          (V_mod m) (V_mod m') (V_mid m) (V_mid m') (V_sq m) (q0 m) (rZ m) (rTh m)
          (phi_st m) (straight m) (iso m) (isoInv m) (isoInv m') (τ_J m) (τ_J m')) →
      (∀ m : Fin M, ∀ p ∈ Ω m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
      IsCurvedLorentzDualityFamilyV1 L (⋃ m : Fin M, Ω m) r_G ρ_N r_N K_N Tm_N
        G gN F_N φ_exp ψ_exp γ_N P_LT →
      IsLorentzRealFamilyJetsAndDiagramCompatV1 D L M paramSwap Ω n chartSwap U_sq V_mod V_sq
        JOp ZOp straight τ_J ρ_N r_N K_N Tm_N gN F_N γ_N P_LT) ∧
  -- (4) Real-slice real-analyticity, real Lorentzian Einstein gR, & real-compatible diagram D
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (realBase realRetained : Set (Fin k → ℝ))
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (M : ℕ) (paramSwap : Fin M → Fin M)
      (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
      (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
      (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
      (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
      (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
      (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
      (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad) ⊆ ⋃ m : Fin M, Ω m →
      (∀ m : Fin M,
        let m' : Fin M := paramSwap m
        IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
          (chartSwap m) (chartSwap m') (R m) (R m') (h_to m) (h_to m') (h_from m)
          (J_aff_orig m) (J_aff_orig m') (J_aff m) (J_aff m')
          (U_tgt m) (U_tgt m') (U_sq m) (U_sq m') (U_ov m)
          (JOp m) (JOp m') (TOp m) (ZOp m) (ZOp m') (jMod m) (jMod m') (comp m)
          (V_mod m) (V_mod m') (V_mid m) (V_mid m') (V_sq m) (q0 m) (rZ m) (rTh m)
          (phi_st m) (straight m) (iso m) (isoInv m) (isoInv m') (τ_J m) (τ_J m')) →
      (∀ m : Fin M, ∀ p ∈ Ω m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
      IsCurvedLorentzDualityFamilyV1 L (⋃ m : Fin M, Ω m) r_G ρ_N r_N K_N Tm_N
        G gN F_N φ_exp ψ_exp γ_N P_LT →
      IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
        chartSwap U_tgt U_sq U_ov V_mod V_sq JOp TOp ZOp straight τ_J
        ρ_N r_N K_N Tm_N gN F_N γ_N P_LT)

end ProjectiveTwistorEinsteinGerms.Cards

end
