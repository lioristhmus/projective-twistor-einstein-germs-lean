module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.1a: Real-Slice → Paired-Complex Upgrade, Normalized Cone Flat, Symmetric Normal Einstein Metric Family, and Calibrated-Affine Germ Uniqueness
(`T_h_4c2d_lorentz_family_normal_metric_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`;
zero legacy V2/order-0 predicates) formalizing the first half of S3 Helper S3.1:

1. **Real-slice → paired-complex automatic upgrade (Identity Theorem):**
   From `IsRealSliceLorentzCompatibleOpFamilyV1 F realBase realRetained`, constructs a
   `h4ConjParamV1`-symmetric open neighborhood `Ω₀ ⊆ F.param` of
   `K_R := h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)` satisfying
   `IsPairedLorentzCompatibleOpFamilyV1 F K_R Ω₀`.
2. **Whole-parameter normalized cone flat `f₁`, relative sky coordinates `P_open`, decoded metric
   `G`, symmetric normal Einstein family `gN`, and globally glued `(φ_exp, ψ_exp)`:**
   From `IsPairedLorentzCompatibleOpFamilyV1 F K_sym Ω₀`, constructs `P_open` with
   `H1RelativeContactSkyCoordinatesV1`, normalized cone flat `f₁` on
   `S₁ := h4ConeFrameParentV1 F.base.pointParent e₁`, `h4ConjParamV1`-symmetric compactly-covered
   open `Ω_cov`, germ-unique holomorphic Einstein metric `G`, jointly holomorphic normal Einstein
   metric `gN` obeying exact paired Schwarz symmetry
   `gN (h4ConjParamV1 p, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x))`,
   and globally glued mutual-inverse geodesic exponential diffeomorphisms `(φ_exp, ψ_exp)`.
3. **Universal calibrated-affine comparison germ uniqueness (all complex `Λ : ℂ`):**
   Any two calibrated-affine comparisons between the same `IsCalibratedAffineObject Λ` objects
   agree as germs (`CalibratedAffineComparisonGermEq`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1a: real-slice to paired-complex Identity-Theorem upgrade, whole-parameter
normalized cone flat `f₁`, decoded metric `G`, symmetric normal Einstein metric family `gN` with
geodesic exponential diffeomorphisms `(φ_exp, ψ_exp)`, and universal calibrated-affine comparison
germ uniqueness. -/
def T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1 : Prop :=
  -- (1) Real-slice -> paired-complex automatic upgrade (Identity Theorem)
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (realBase realRetained : Set (Fin k → ℝ)),
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R : Set (H1PassiveParameterV1 k) :=
        h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∃ Ω₀ : Set (H1PassiveParameterV1 k),
        IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀) ∧
  -- (2) Whole-parameter cone flat f₁, relative sky parent P_open, decoded G, symmetric normal gN & (φ_exp, ψ_exp)
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (K_sym Ω₀ : Set (H1PassiveParameterV1 k)),
      IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀ →
      let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
        fun w => (O w.1.1 w.1.2).coneLocSys w.2
      let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
      let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
      ∃ (P_open : Set (H1PassivePointV1 k))
        (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (Ω_cov : Set (H1PassiveParameterV1 k)) (r_G ρ_N B_N : ℝ)
        (G gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
        IsOpen P_open ∧ F.base.pointCore ⊆ P_open ∧ P_open ⊆ F.skyParent ∧
        H1RelativeContactSkyCoordinatesV1 F.param P_open
          (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O) ∧
        Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open ∧
        IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧ h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
        (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
          ∀ I z, z ∈ f1SkyConeSlitDom I →
            (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
              F.base.rootAtlas.flat w I z = f₁ w I z) ∧
        IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω₀ ∧ IsCompact (closure Ω_cov) ∧
        (∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) ∧
        0 < r_G ∧ 0 < ρ_N ∧ 0 < B_N ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_cov ∧
        (∀ j l : Index,
          AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => G q j l)
            (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) ∧
        (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G,
          (G q).det ≠ 0 ∧ ∀ j l : Index, G q j l = G q l j) ∧
        (∀ p ∈ Ω_cov,
          G (p, 0) = FixedTangent.metric ∧
          CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x : Point => G (p, x)) ∧
          IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p, x)) ∧
          ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g' →
            (fun x : Point => G (p, x)) =ᶠ[𝓝 (0 : Point)] g') ∧
        (∀ j l : Index,
          AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => gN q j l)
            (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) ∧
        (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N,
          (∀ j l : Index, gN q j l = gN q l j) ∧ (gN q).det ≠ 0 ∧
          ∀ j l : Index, ‖gN q j l‖ ≤ B_N ∧ ‖(gN q)⁻¹ j l‖ ≤ B_N) ∧
        AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
        AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
        (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G) ∧
        (∀ p ∈ Ω_cov,
          let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
          let Λ_p : ℂ := L p.1 p.2
          gN (p, 0) = FixedTangent.metric ∧
          IsMarkedNormalEinsteinOn Λ_p (fun x : Point => gN (p, x)) ρ_N ∧
          IsMarkedEinsteinGerm Λ_p (fun x : Point => gN (p, x)) ∧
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
            gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x)))) ∧
  -- (3) Universal calibrated-affine comparison germ uniqueness (all complex Λ : ℂ, for Part 3a)
  (∀ (Λ : ℂ) {ι κ : Type} (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (h₁ h₂ : CalibratedAffineHom ι κ),
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineComparison C₁ C₂ h₁ → IsCalibratedAffineComparison C₁ C₂ h₂ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂)

end ProjectiveTwistorEinsteinGerms.Cards

end
