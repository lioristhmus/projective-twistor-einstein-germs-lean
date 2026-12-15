module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ordinary_physical_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Theorem 2.4 Pillar 4C Packaging Definitions (`D_2_4_pillar4c_reality_defs_v1`)

Pure definition card packaging the Pillar 4C (Proposition 8.4 real Lorentz spin arrows, ray and
contact-affine antiholomorphic reality, and coupled ordinary reality `Γ ∘ 𝔠 ∘ d_rec`, manuscript
L244–245 & §8.4) propositions for unified single-`P` assembly in `T_2_4_main_correspondence_v1`:
- `HasProp84RealSpinArrows` (`T_8_4_real_spin_arrows_v1`)
- `HasProp84RayAffineReality` (`T_8_4_ray_affine_reality_v1`)
- `HasProp84OrdinaryCoupledReality P` (`T_8_4_ordinary_coupled_reality_v1` at `P`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Proposition 8.4 real Lorentz spin subgroup, canonical `σ`-real normal charts, and real Hom bijections. -/
def HasProp84RealSpinArrows : Prop :=
  -- (1) Real Lorentz spin subgroup, spinConj, central kernel, and SO⁺(1, 3) representation
  ((∀ A : FullSpinGroup.Spin,
      (IsRealLorentzSpin A ↔ A.2.val = conjMat A.1.val) ∧
      (IsRealLorentzSpin A ↔ spinConj A = A) ∧
      (IsRealLorentzSpin A ↔ ∃ u : FullSpinGroup.Factor, A = FullSpinLorentz.lorentz u)) ∧
    IsRealLorentzSpin 1 ∧
    IsRealLorentzSpin FullSpinGroup.central ∧
    FullSpinGroup.central ≠ 1 ∧
    (∀ A B : FullSpinGroup.Spin,
      IsRealLorentzSpin A → IsRealLorentzSpin B → IsRealLorentzSpin (A * B)) ∧
    (∀ A : FullSpinGroup.Spin, IsRealLorentzSpin A → IsRealLorentzSpin A⁻¹) ∧
    (∀ A : FullSpinGroup.Spin, spinConj (spinConj A) = A) ∧
    (∀ A B : FullSpinGroup.Spin, spinConj (A * B) = spinConj A * spinConj B) ∧
    (∀ A : FullSpinGroup.Spin, spinConj A⁻¹ = (spinConj A)⁻¹) ∧
    spinConj 1 = 1 ∧
    spinConj FullSpinGroup.central = FullSpinGroup.central ∧
    (∀ A : FullSpinGroup.Spin, IsRealLorentzSpin A →
      (physFrameInvMatrix * FullSpinGroup.vectorMatrix A * physFrameMatrix =
        fun i j => (realLorentzMatrix A i j : ℂ)) ∧
      IsSOPlus13 (realLorentzMatrix A) ∧
      1 ≤ realLorentzMatrix A 0 0 ∧
      (realLorentzMatrix A = 1 ↔ A = 1 ∨ A = FullSpinGroup.central)) ∧
    realLorentzMatrix 1 = 1 ∧
    realLorentzMatrix FullSpinGroup.central = 1 ∧
    (∀ A B : FullSpinGroup.Spin, IsRealLorentzSpin A → IsRealLorentzSpin B →
      realLorentzMatrix (A * B) = realLorentzMatrix A * realLorentzMatrix B ∧
      realLorentzMatrix A⁻¹ = (realLorentzMatrix A)⁻¹)) ∧
  -- (2) Conjugation equivariance of IsSourceArrow and preservation of IsLorentzRealRecordPair
  ((∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin),
      IsSourceArrow Λ U a A V →
      IsSourceArrow (star Λ) (recordConjFreeLists U)
        (LorentzWavePair.sigma a) (spinConj A) (recordConjFreeLists V)) ∧
    (∀ (Λ : ℝ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin),
      IsLorentzRealRecordPair (Λ : ℂ) (fun r => (U r).1) (fun r => (U r).2) →
      LorentzWavePair.sigma a = a →
      IsRealLorentzSpin A →
      IsSourceArrow (Λ : ℂ) U a A V →
      IsLorentzRealRecordPair (Λ : ℂ) (fun r => (V r).1) (fun r => (V r).2)) ∧
    (∀ (a : Point) (A : FullSpinGroup.Spin),
      LorentzWavePair.sigma a = a → IsRealLorentzSpin A →
      LorentzWavePair.sigma (inverseInstruction a A).1 = (inverseInstruction a A).1 ∧
      IsRealLorentzSpin (inverseInstruction a A).2)) ∧
  -- (3) Real closure of radial frames, double shifts, and source-dependent composition
  (∀ (Λ : ℝ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn (Λ : ℂ) h ρ →
    IsLorentzRealGerm h →
    IsRadialFrameOn h ρ E →
      (∀ x ∈ Metric.ball (0 : Point) ρ,
        h (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (h x) ∧
        E (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (E x)) ∧
      realFrameOfComplex (E (realToPoint 0)) = 1 ∧
      (∀ u ∈ realBall ρ,
        (realFrameOfComplex (E (realToPoint u)))ᵀ * restrictToRealMetric h u *
          realFrameOfComplex (E (realToPoint u)) = minkowskiMatrix) ∧
      (∀ a c h_end K,
        IsDoubleShift h ρ E a c h_end K →
        IsDoubleShift h ρ E (LorentzWavePair.sigma a) (LorentzWavePair.sigma c)
          (LorentzWavePair.sigma h_end) (spinConj K)) ∧
      (∀ a c h_end K,
        LorentzWavePair.sigma a = a → LorentzWavePair.sigma c = c →
        IsDoubleShift h ρ E a c h_end K →
        LorentzWavePair.sigma h_end = h_end ∧ IsRealLorentzSpin K) ∧
      (∀ a A b B c C,
        LorentzWavePair.sigma a = a → IsRealLorentzSpin A →
        LorentzWavePair.sigma b = b → IsRealLorentzSpin B →
        IsArrowComposite h ρ E a A b B c C →
        LorentzWavePair.sigma c = c ∧ IsRealLorentzSpin C)) ∧
  -- (4) Canonical real normal chart and real physical spin-isometry Hom bijection (general germs)
  ((∀ (Λ : ℝ) (hR : RealMetricField) (h : MetricField),
      IsMarkedRealLorentzEinsteinGerm Λ hR →
      IsComplexificationOf h hR →
      ∃ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
        IsMarkedNormalEinsteinOn (Λ : ℂ) hN ρh ∧
        IsLorentzRealGerm hN ∧
        IsRadialFrameOn hN ρh Eh ∧
        AnalyticAt ℂ φh 0 ∧ φh 0 = 0 ∧ HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 ∧
        AnalyticAt ℂ ψh 0 ∧ ψh 0 = 0 ∧ HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 ∧
        (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id ∧
        (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id ∧
        (∀ x ∈ Metric.ball (0 : Point) ρh,
          AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
          ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
          ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h ∧
          φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) ∧
          Eh (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (Eh x)) ∧
        (∀ u ∈ realBall ρh,
          ∀ᶠ v in 𝓝 (realifyMap φh u), ∀ i j,
            toPhysMetric h (ofRealVec v) i j = (hR v i j : ℂ)) ∧
        IsMarkedRealLorentzEinsteinGerm Λ (restrictToRealMetric hN) ∧
        IsRealFixedMarkIsometryVia (realifyMap φh) (restrictToRealMetric hN) hR ∧
        IsRealFixedMarkIsometryVia (realifyMap ψh) hR (restrictToRealMetric hN)) ∧
    (∀ (Λ : ℝ) (gR hR : RealMetricField) (g h : MetricField),
      IsMarkedRealLorentzEinsteinGerm Λ gR →
      IsMarkedRealLorentzEinsteinGerm Λ hR →
      IsComplexificationOf g gR →
      IsComplexificationOf h hR →
      ∀ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
        IsMarkedNormalEinsteinOn (Λ : ℂ) hN ρh →
        IsLorentzRealGerm hN →
        IsRadialFrameOn hN ρh Eh →
        AnalyticAt ℂ φh 0 → φh 0 = 0 → HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 →
        AnalyticAt ℂ ψh 0 → ψh 0 = 0 → HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 →
        (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id →
        (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id →
        (∀ x ∈ Metric.ball (0 : Point) ρh,
          AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
          ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
          ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h ∧
          φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) ∧
          Eh (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (Eh x)) →
        (∀ u ∈ realBall ρh,
          ∀ᶠ v in 𝓝 (realifyMap φh u), ∀ i j,
            toPhysMetric h (ofRealVec v) i j = (hR v i j : ℂ)) →
        let U_hR : Set RealPoint :=
          {u : RealPoint | realifyMap ψh u ∈ realBall ρh ∧ realifyMap φh (realifyMap ψh u) = u}
        let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
          fun u => realJacobian (realifyMap φh) (realifyMap ψh u) *
            realFrameOfComplex (Eh (realToPoint (realifyMap ψh u)))
        (∀ p : Point × FullSpinGroup.Spin,
          p.1 ∈ Metric.ball (0 : Point) ρh →
          LorentzWavePair.sigma p.1 = p.1 →
          IsRealLorentzSpin p.2 →
          IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g) →
          ∃ FR : RealPoint → RealPoint,
            IsRealPhysicalSpinIsometry gR hR U_hR EhR FR p.2 ∧
            FR 0 = realifyMap φh (pointToReal p.1) ∧
            ∀ FR' : RealPoint → RealPoint,
              IsRealPhysicalSpinIsometry gR hR U_hR EhR FR' p.2 →
              FR' 0 = realifyMap φh (pointToReal p.1) →
              RealPhysicalSpinArrowGermEq (FR', p.2) (FR, p.2)) ∧
        (∀ (FR : RealPoint → RealPoint) (A : FullSpinGroup.Spin),
          IsRealPhysicalSpinIsometry gR hR U_hR EhR FR A →
          ∃! p : Point × FullSpinGroup.Spin,
            p.1 ∈ Metric.ball (0 : Point) ρh ∧
            LorentzWavePair.sigma p.1 = p.1 ∧
            IsRealLorentzSpin p.2 ∧
            IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g) ∧
            FR 0 = realifyMap φh (pointToReal p.1) ∧ p.2 = A) ∧
        (∃ e :
          {p : Point × FullSpinGroup.Spin //
            p.1 ∈ Metric.ball (0 : Point) ρh ∧
            LorentzWavePair.sigma p.1 = p.1 ∧
            IsRealLorentzSpin p.2 ∧
            IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2 (germRecordPair (Λ : ℂ) g)} ≃
          Quot (fun q₁ q₂ : {q : (RealPoint → RealPoint) × FullSpinGroup.Spin //
              IsRealPhysicalSpinIsometry gR hR U_hR EhR q.1 q.2} =>
            RealPhysicalSpinArrowGermEq q₁.1 q₂.1),
          ∀ q, (e.symm (Quot.mk _ q)).1 =
            (realToPoint (realifyMap ψh (q.1.1 0)), q.1.2))) ∧
    (∀ (Λ : ℝ) (hR : RealMetricField) (h : MetricField),
      IsMarkedRealLorentzEinsteinGerm Λ hR →
      IsComplexificationOf h hR →
      ∀ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
        IsMarkedNormalEinsteinOn (Λ : ℂ) hN ρh →
        IsLorentzRealGerm hN →
        IsRadialFrameOn hN ρh Eh →
        AnalyticAt ℂ φh 0 → φh 0 = 0 → HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 →
        AnalyticAt ℂ ψh 0 → ψh 0 = 0 → HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 →
        (∀ x ∈ Metric.ball (0 : Point) ρh,
          φh (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φh x) ∧
          Eh (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (Eh x)) →
        let U_hR : Set RealPoint :=
          {u : RealPoint | realifyMap ψh u ∈ realBall ρh ∧ realifyMap φh (realifyMap ψh u) = u}
        let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
          fun u => realJacobian (realifyMap φh) (realifyMap ψh u) *
            realFrameOfComplex (Eh (realToPoint (realifyMap ψh u)))
        IsRealPhysicalSpinIsometry hR hR U_hR EhR id 1 ∧
        IsRealPhysicalSpinIsometry hR hR U_hR EhR id FullSpinGroup.central ∧
        IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) 0 FullSpinGroup.central
          (germRecordPair (Λ : ℂ) h) ∧
        ¬ RealPhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1))) ∧
  -- (5) Real small-ball composition and unconditional real metric inverse in normal charts
  (∀ (Λ : ℝ) (h g₁ : MetricField) (ρh ρ₁ : ℝ)
      (Eh E₁ : Point → Matrix Index Index ℂ)
      (Ξ₁ : Point → Point) (A : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn (Λ : ℂ) h ρh →
    IsLorentzRealGerm h →
    IsRadialFrameOn h ρh Eh →
    IsMarkedNormalEinsteinOn (Λ : ℂ) g₁ ρ₁ →
    IsLorentzRealGerm g₁ →
    IsRadialFrameOn g₁ ρ₁ E₁ →
    IsRealLorentzSpin A →
    LorentzWavePair.sigma (Ξ₁ 0) = Ξ₁ 0 →
    IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A →
      ∃ δ > 0, δ ≤ ρ₁ ∧
        (∀ (g₂ : MetricField) (ρ₂ : ℝ) (Ξ₂ : Point → Point) (B : FullSpinGroup.Spin),
          IsMarkedNormalEinsteinOn (Λ : ℂ) g₂ ρ₂ →
          IsLorentzRealGerm g₂ →
          IsRealLorentzSpin B →
          LorentzWavePair.sigma (Ξ₂ 0) = Ξ₂ 0 →
          IsPhysicalSpinIsometry g₂ g₁ ρ₁ E₁ Ξ₂ B →
          Ξ₂ 0 ∈ Metric.ball (0 : Point) δ →
          ∃! p : Point × FullSpinGroup.Spin,
            IsArrowComposite h ρh Eh (Ξ₁ 0) A (Ξ₂ 0) B p.1 p.2 ∧
            LorentzWavePair.sigma p.1 = p.1 ∧
            IsRealLorentzSpin p.2 ∧
            p.1 = Ξ₁ (Ξ₂ 0) ∧
            IsRealPhysicalSpinIsometry (restrictToRealMetric g₂) (restrictToRealMetric h)
              (realBall ρh) (fun u => realFrameOfComplex (Eh (realToPoint u)))
              (fun u => realifyMap Ξ₁ (realifyMap Ξ₂ u)) p.2 ∧
            IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) h) p.1 p.2
              (germRecordPair (Λ : ℂ) g₂))) ∧
  (∀ (Λ : ℝ) (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
      (A : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn (Λ : ℂ) h ρh →
    IsLorentzRealGerm h →
    IsRadialFrameOn h ρh Eh →
    IsRealLorentzSpin A →
    ∃ δ > 0, δ ≤ ρh ∧
      ∀ (g : MetricField) (ρg : ℝ) (Eg : Point → Matrix Index Index ℂ) (Ξ : Point → Point),
        IsMarkedNormalEinsteinOn (Λ : ℂ) g ρg →
        IsLorentzRealGerm g →
        IsRadialFrameOn g ρg Eg →
        IsPhysicalSpinIsometry g h ρh Eh Ξ A →
        LorentzWavePair.sigma (Ξ 0) = Ξ 0 →
        Ξ 0 ∈ Metric.ball (0 : Point) δ →
        (inverseInstruction (Ξ 0) A).1 ∈ Metric.ball (0 : Point) ρg →
        ∃ (Ξ₀R ΨR : RealPoint → RealPoint),
          RealPhysicalSpinArrowGermEq (realifyMap Ξ, A) (Ξ₀R, A) ∧
          IsRealPhysicalSpinIsometry (restrictToRealMetric g) (restrictToRealMetric h)
            (realBall ρh) (fun u => realFrameOfComplex (Eh (realToPoint u))) Ξ₀R A ∧
          IsRealPhysicalSpinIsometry (restrictToRealMetric h) (restrictToRealMetric g)
            (realBall ρg) (fun u => realFrameOfComplex (Eg (realToPoint u))) ΨR A⁻¹ ∧
          ΨR 0 = pointToReal (inverseInstruction (Ξ 0) A).1 ∧
          (fun u => Ξ₀R (ΨR u)) =ᶠ[𝓝 (0 : RealPoint)] id ∧
          (fun u => ΨR (Ξ₀R u)) =ᶠ[𝓝 (0 : RealPoint)] id)

/-- Proposition 8.4 induced antiholomorphic reality on ray objects and Prop 8.1 contact-affine comparisons. -/
def HasProp84RayAffineReality : Prop :=
  -- (1) Strict involutivity and P81SourceComparison conjugation functoriality
  ((∀ (ι : Type) (S : RayTuple ι), conjRayTuple (conjRayTuple S) = S) ∧
    (∀ (ι κ : Type) (h : RayHom ι κ), conjRayHom (conjRayHom h) = h) ∧
    (∀ A : P81SourceComparison, conjP81Comparison (conjP81Comparison A) = A) ∧
    (∀ (A : P81SourceComparison) (p : P81AffineChart),
      (conjP81Comparison A).affine p = conjAffinePt (A.affine (conjAffinePt p))) ∧
    (∀ (A B : P81SourceComparison),
      (conjP81Comparison A).comp (conjP81Comparison B) = conjP81Comparison (A.comp B)) ∧
    (∀ (A : P81SourceComparison),
      (conjP81Comparison A).inverse = conjP81Comparison A.inverse) ∧
    (∀ (U : Set P81RayChart) (hU : IsOpen U)
        (hU' : IsOpen (conjVec ⁻¹' U)),
      conjP81Comparison (P81SourceComparison.identity U hU) =
        P81SourceComparison.identity (conjVec ⁻¹' U) hU') ∧
    (∀ (A : P81SourceComparison) (α β : P81ContactForm),
      A.IsContactAffine α β →
      (conjP81Comparison A).IsContactAffine
        (fun y => conjCLM (α (conjVec y))) (fun y => conjCLM (β (conjVec y)))) ∧
    (∀ (before after : OpenPartialHomeomorph P81RayChart P81RayChart)
        (F G : P81RayChart → P81RayChart) (D E S : Set P81RayChart),
      P81OverlapSquare before after F G D E S →
      P81OverlapSquare (conjP81Ray before) (conjP81Ray after)
        (fun y => conjVec (F (conjVec y))) (fun y => conjVec (G (conjVec y)))
        (conjVec ⁻¹' D) (conjVec ⁻¹' E) (conjVec ⁻¹' S))) ∧
  -- (2) Functorial preservation of ray objects, recovery, comparisons, calibrations, and Prop 8.1 charts
  ((∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι),
      IsRayObjectT Λ S → IsRayObjectT (star Λ) (conjRayTuple S)) ∧
    (∀ (ι : Type) (S : RayTuple ι) (g : MetricField),
      RayRecoversT S g → RayRecoversT (conjRayTuple S) (conjMetric g)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
      IsRayComparisonT S₁ S₂ h →
      IsRayComparisonT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h₁ h₂ : RayHom ι κ),
      RayComparisonGermEqT S₁ S₂ h₁ h₂ →
      RayComparisonGermEqT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h₁) (conjRayHom h₂)) ∧
    (∀ (ι : Type) (S : RayTuple ι)
        (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal →
      IsContactDualTranslation (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)) ∧
    (∀ (ι : Type) (S : RayTuple ι)
        (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (i i' : ι) (Φ : P81SourceComparison),
      IsCalibratedChartTransition S V Tcal i i' Φ →
      IsCalibratedChartTransition (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)
        i i' (conjP81Comparison Φ)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
        (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (h : RayHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison),
      IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
      IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
        (conjAtlasSets V₁) (conjVecField Tcal₁) (conjAtlasSets V₂) (conjVecField Tcal₂)
        (conjRayHom h) i j (conjP81Comparison A)) ∧
    (∀ (A : P81SourceComparison) (y₀ : P81RayChart) (r : P81RayChart → ℂ) (r₀ : ℂ),
      AnalyticAt ℂ r y₀ → r y₀ = r₀ →
      (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = A.unit z) →
      let rc : P81RayChart → ℂ := fun z => star (r (conjVec z))
      AnalyticAt ℂ rc (conjVec y₀) ∧ rc (conjVec y₀) = star r₀ ∧
      (∀ᶠ z in 𝓝 (conjVec y₀), rc z ≠ 0 ∧ rc z ^ 2 = (conjP81Comparison A).unit z))) ∧
  -- (3) Grand Lorentzian Reality Equivalence for arbitrary ray objects S ∈ 𝔖_Λ (Λ : ℝ)
  (∀ (Λ : ℝ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT (Λ : ℂ) S →
    ∀ (g : MetricField), RayRecoversT S g →
      ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
        FixedMarkIsometric g (conjMetric g)) ∧
      (FixedMarkIsometric g (conjMetric g) ↔
        IsLorentzRealRecordPair (Λ : ℂ)
          (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
      (IsLorentzRealRecordPair (Λ : ℂ)
          (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
        RayComparableT S (conjRayTuple S)) ∧
      (RayComparableT S (conjRayTuple S) ↔
        ∃ h : RayHom ι ι, IsRayRealityInvolution S h) ∧
      (IsLorentzRealGerm g →
        ∃ h : RayHom ι ι, IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id) ∧
      (IsLorentzRealGerm g →
        ∀ h : RayHom ι ι, IsRayComparisonT S (conjRayTuple S) h →
          IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id)) ∧
  -- (4) Contact-Affine Reality Involution and Commutation with Proposition 8.1 Comparisons
  ((∀ (Λ : ℝ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT (Λ : ℂ) S →
      ∀ (J : RayHom ι ι), IsRayRealityInvolution S J →
      ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S V Tcal →
        match S with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i j : ι) (C C_rev : P81SourceComparison),
            AtlasInChart O (Q 0 a b z₀) i →
            let y₀ := atlasCoord φ (Q 0 a b z₀) i
            y₀ ∈ C.ray.source → C.ray y₀ ∈ C_rev.ray.source →
            IsProp81ChartComparison S (conjRayTuple S)
              V Tcal (conjAtlasSets V) (conjVecField Tcal) J i j C →
            IsProp81ChartComparison (conjRayTuple S) S
              (conjAtlasSets V) (conjVecField Tcal) V Tcal (conjRayHom J) j i C_rev →
            (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
              U ⊆ (C.comp C_rev).ray.source ∧
              Set.EqOn (C.comp C_rev).ray (P81SourceComparison.identity U hU).ray U ∧
              Set.EqOn (C.comp C_rev).unit (P81SourceComparison.identity U hU).unit U ∧
              Set.EqOn (C.comp C_rev).shift (P81SourceComparison.identity U hU).shift U ∧
              Set.EqOn (C.comp C_rev).affine
                (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
            (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
              W ⊆ C_rev.ray.source ∧ W ⊆ C.inverse.ray.source ∧
              Set.EqOn C_rev.ray C.inverse.ray W ∧
              Set.EqOn C_rev.unit C.inverse.unit W ∧
              Set.EqOn C_rev.shift C.inverse.shift W ∧
              Set.EqOn C_rev.affine C.inverse.affine (W ×ˢ Set.univ))) ∧
          (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (C : P81SourceComparison),
            AtlasInChart O (Q 0 a b z₀) i →
            let y₀ := atlasCoord φ (Q 0 a b z₀) i
            y₀ ∈ C.ray.source → C.ray y₀ ∈ (conjP81Comparison C).ray.source →
            IsProp81ChartComparison S (conjRayTuple S)
              V Tcal (conjAtlasSets V) (conjVecField Tcal) J i i C →
            (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
              U ⊆ (C.comp (conjP81Comparison C)).ray.source ∧
              Set.EqOn (C.comp (conjP81Comparison C)).ray
                (P81SourceComparison.identity U hU).ray U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).unit
                (P81SourceComparison.identity U hU).unit U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).shift
                (P81SourceComparison.identity U hU).shift U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).affine
                (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
            (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
              W ⊆ (conjP81Comparison C).ray.source ∧ W ⊆ C.inverse.ray.source ∧
              Set.EqOn (conjP81Comparison C).ray C.inverse.ray W ∧
              Set.EqOn (conjP81Comparison C).unit C.inverse.unit W ∧
              Set.EqOn (conjP81Comparison C).shift C.inverse.shift W ∧
              Set.EqOn (conjP81Comparison C).affine C.inverse.affine (W ×ˢ Set.univ)))) ∧
    (∀ (Λ : ℝ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ),
        IsRayObjectT (Λ : ℂ) S₁ → IsRayObjectT (Λ : ℂ) S₂ →
        ∀ (J₁ : RayHom ι ι) (J₂ : RayHom κ κ) (h : RayHom ι κ),
          IsRayRealityInvolution S₁ J₁ → IsRayRealityInvolution S₂ J₂ →
          IsRayComparisonT S₁ S₂ h →
          (fun x => J₂.1 (h.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => (conjRayHom h).1 (J₁.1 x)) ∧
          ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
            (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
            IsContactDualTranslation S₁ V₁ Tcal₁ →
            IsContactDualTranslation S₂ V₂ Tcal₂ →
            match S₁ with
            | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
              ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ i₁' : ι) (i₂ i₂' : κ)
                (C_h C_J₁ C_J₂ C_h_conj : P81SourceComparison),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                y₀ ∈ C_h.ray.source → C_h.ray y₀ ∈ C_J₂.ray.source →
                y₀ ∈ C_J₁.ray.source → C_J₁.ray y₀ ∈ C_h_conj.ray.source →
                IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₁ i₂ C_h →
                IsProp81ChartComparison S₁ (conjRayTuple S₁)
                  V₁ Tcal₁ (conjAtlasSets V₁) (conjVecField Tcal₁) J₁ i₁ i₁' C_J₁ →
                IsProp81ChartComparison S₂ (conjRayTuple S₂)
                  V₂ Tcal₂ (conjAtlasSets V₂) (conjVecField Tcal₂) J₂ i₂ i₂' C_J₂ →
                IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
                  (conjAtlasSets V₁) (conjVecField Tcal₁)
                  (conjAtlasSets V₂) (conjVecField Tcal₂)
                  (conjRayHom h) i₁' i₂' C_h_conj →
                ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                  U ⊆ (C_h.comp C_J₂).ray.source ∧
                  U ⊆ (C_J₁.comp C_h_conj).ray.source ∧
                  Set.EqOn (C_h.comp C_J₂).ray (C_J₁.comp C_h_conj).ray U ∧
                  Set.EqOn (C_h.comp C_J₂).unit (C_J₁.comp C_h_conj).unit U ∧
                  Set.EqOn (C_h.comp C_J₂).shift (C_J₁.comp C_h_conj).shift U ∧
                  Set.EqOn (C_h.comp C_J₂).affine (C_J₁.comp C_h_conj).affine (U ×ˢ Set.univ)))

/-- Proposition 8.4 coupled ordinary reality `Γ ∘ 𝔠 ∘ d_rec`, grand equivalence at `P`, and real spin arrows. -/
def HasProp84OrdinaryCoupledReality (P : GenerationPresentation) : Prop :=
  -- (1) Basic properties of conjInputRep and ordinaryCoupledReality = Γ ∘ 𝔠 ∘ d_rec (arbitrary Λ : ℂ)
  (((∀ a : OriginalInputRep, IsOriginalInput a →
        IsOriginalInput (conjInputRep a) ∧
        IsInputConj a (conjInputRep a) ∧
        OriginalInputEquiv (conjInputRep (conjInputRep a)) a ∧
        OriginalInputEquiv a (conjInputRep (conjInputRep a))) ∧
      (∀ a₁ a₂ : OriginalInputRep, IsOriginalInput a₁ → IsOriginalInput a₂ →
        OriginalInputEquiv a₁ a₂ →
        OriginalInputEquiv (conjInputRep a₁) (conjInputRep a₂)) ∧
      (∀ a : OriginalInputRep, IsOriginalInput a →
        (IsLorentzRealInput a ↔ OriginalInputEquiv (conjInputRep a) a))) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ordinaryCoupledReality Λ W =
        ordinaryRegister (star Λ) (ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W))) ∧
      IsOrdinaryTuple (star Λ) (ordinaryCoupledReality Λ W) ∧
      ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W) =
        recordConjFreeLists (ordinaryRecordPair Λ W) ∧
      IsOriginalInput (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      IsInputConj (ordinaryTupleDecodeInput Λ W)
        (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      OriginalInputEquiv (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W))
        (conjInputRep (ordinaryTupleDecodeInput Λ W)) ∧
      OrdinaryTupleComparable (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) W ∧
      OrdinaryTupleComparable W (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W))) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₁) (ordinaryCoupledReality Λ W₂)) ∧
      (OrdinaryTupleComparable W₁ W₂ →
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₂) (ordinaryCoupledReality Λ W₁))) ∧
    (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (gS : MetricField), RayRecoversT S gS →
        IsRayObjectT (star Λ) (conjRayTuple S) ∧
        RayRecoversT (conjRayTuple S) (conjMetric gS) ∧
        ∀ (δ₁ ρ₁ δ₂ ρ₂ : ℝ),
          IsOriginalInput (germInput Λ gS δ₁ ρ₁) →
          IsOriginalInput (germInput (star Λ) (conjMetric gS) δ₂ ρ₂) →
          OrdinaryTupleComparable
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂))
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁))) ∧
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁)))
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂)))) ∧
  -- (2) Grand Lorentzian reality classification equivalence on independent ordinary objects (real Λ : ℝ)
  ((∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
      (IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W) ↔
        IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W)) ∧
      (IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W) ↔
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W)) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        ∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ g : MetricField, IsComplexificationOf g gR ∧
            germPlusRecord (Λ : ℂ) g =
              ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
            germMinusRecord (Λ : ℂ) g =
              ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)) ∧
    (
      ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
        HasSinglePUnifiedGeneration P (singleGenerationInput (Λ : ℂ) (ordinaryTupleDecodeInput (Λ : ℂ) W)) ∧
        ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput (Λ : ℂ) (ordinaryTupleDecodeInput (Λ : ℂ) W))
            Wc B 0 →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            ∃ h : RayHom K5Chart K5Chart, IsRayRealityInvolution (B.ray 0 1) h) ∧
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            RayComparableT (B.ray 0 1) (conjRayTuple (B.ray 0 1)))) ∧
    (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR →
      ∃ (W : OrdinaryTuple Bool) (g : MetricField),
        IsOrdinaryTuple (Λ : ℂ) W ∧
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ∧
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W) ∧
        IsComplexificationOf g gR ∧
        germRecordPair (Λ : ℂ) g = ordinaryRecordPair (Λ : ℂ) W) ∧
    (∀ (Λ : ℝ) (ι₁ ι₂ : Type) (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField)
        (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
      IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
      IsComplexificationOf g₁ gR₁ →
      IsComplexificationOf g₂ gR₂ →
      IsOrdinaryTuple (Λ : ℂ) W₁ →
      IsOrdinaryTuple (Λ : ℂ) W₂ →
      germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
      germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
      (RealFixedMarkIsometric gR₁ gR₂ ↔ OrdinaryTupleComparable W₁ W₂))) ∧
  -- (3) Compatibility with Theorem 8.3 point/frame operations and real Lorentz spin arrows
  (((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
            IsOrdinaryPhysicalArrow (star Λ)
              (ordinaryCoupledReality Λ W₁) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
      (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ →
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂))
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂))
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂)))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryRealPhysicalArrow Λ W₁ a A W₂ →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₂) W₂ ↔
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₁) W₁) ∧
          IsOrdinaryRealPhysicalArrow Λ W₂
            (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
      (∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι),
        IsOrdinaryTuple (Λ : ℂ) W →
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W →
        ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h ρh →
          IsLorentzRealGerm h →
          IsRadialFrameOn h ρh Eh →
          germRecordPair (Λ : ℂ) h = ordinaryRecordPair (Λ : ℂ) W →
          ∀ a ∈ Metric.ball (0 : Point) ρh, LorentzWavePair.sigma a = a →
          ∀ A : FullSpinGroup.Spin, IsRealLorentzSpin A →
            let W_rep := ordinaryPushforward (Λ : ℂ) a A W
            IsOrdinaryTuple (Λ : ℂ) W_rep ∧
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W_rep) W_rep ∧
            OrdinaryTupleComparable W_rep (ordinaryCoupledReality (Λ : ℂ) W_rep) ∧
            IsOrdinaryRealPhysicalArrow Λ W_rep a A W ∧
            IsOrdinaryRealPhysicalArrow Λ W
              (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep ∧
            OrdinaryTupleComparable
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep)
              W ∧
            OrdinaryTupleComparable W
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField),
          IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
          IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
          IsComplexificationOf g₁ gR₁ →
          IsComplexificationOf g₂ gR₂ →
          germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
          germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            IsMarkedNormalEinsteinOn (Λ : ℂ) hN₂ ρ₂ →
            IsLorentzRealGerm hN₂ →
            IsRadialFrameOn hN₂ ρ₂ E₂ →
            AnalyticAt ℂ φ₂ 0 → φ₂ 0 = 0 → HasFDerivAt φ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            AnalyticAt ℂ ψ₂ 0 → ψ₂ 0 = 0 → HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (fun x => φ₂ (ψ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (∀ x ∈ Metric.ball (0 : Point) ρ₂,
              AnalyticAt ℂ φ₂ x ∧ AnalyticAt ℂ ψ₂ (φ₂ x) ∧ ψ₂ (φ₂ x) = x ∧
              ActualNonlinearMetricPullback.pullback φ₂ g₂ =ᶠ[𝓝 x] hN₂ ∧
              ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (φ₂ x)] g₂ ∧
              φ₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φ₂ x) ∧
              E₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (E₂ x)) →
            (∀ u ∈ realBall ρ₂,
              ∀ᶠ v in 𝓝 (realifyMap φ₂ u), ∀ i j,
                toPhysMetric g₂ (ofRealVec v) i j = (gR₂ v i j : ℂ)) →
            let U_hR : Set RealPoint :=
              {u : RealPoint | realifyMap ψ₂ u ∈ realBall ρ₂ ∧ realifyMap φ₂ (realifyMap ψ₂ u) = u}
            let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
              fun u => realJacobian (realifyMap φ₂) (realifyMap ψ₂ u) *
                realFrameOfComplex (E₂ (realToPoint (realifyMap ψ₂ u)))
            let RealOrd := {p : Point × FullSpinGroup.Spin //
              p.1 ∈ Metric.ball (0 : Point) ρ₂ ∧ IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₂}
            let RealMet := {q : (RealPoint → RealPoint) × FullSpinGroup.Spin //
              IsRealPhysicalSpinIsometry gR₁ gR₂ U_hR EhR q.1 q.2}
            let QRealMet := Quot (fun q₁ q₂ : RealMet => RealPhysicalSpinArrowGermEq q₁.1 q₂.1)
            ∃ eRealOrdMet : RealOrd ≃ QRealMet,
              ∀ q : RealMet,
                (eRealOrdMet.symm (Quot.mk _ q)).1 =
                  (realToPoint (realifyMap ψ₂ (q.1.1 0)), q.1.2)) ∧
      (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
        ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
          IsOrdinaryRealPhysicalArrow Λ W 0 1 W ∧
          IsOrdinaryRealPhysicalArrow Λ W 0 FullSpinGroup.central W) ∧
      (∀ (Λ : ℝ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
        IsOrdinaryTuple (Λ : ℂ) W₂ → IsOrdinaryTuple (Λ : ℂ) W₃ →
        ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
          (E₃ E₂ : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₃ ρ₃ →
          IsLorentzRealGerm h₃ →
          IsRadialFrameOn h₃ ρ₃ E₃ →
          germRecordPair (Λ : ℂ) h₃ = ordinaryRecordPair (Λ : ℂ) W₃ →
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₂ ρ₂ →
          IsLorentzRealGerm h₂ →
          IsRadialFrameOn h₂ ρ₂ E₂ →
          germRecordPair (Λ : ℂ) h₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (a : Point) (A : FullSpinGroup.Spin),
            a ∈ Metric.ball (0 : Point) ρ₃ →
            IsOrdinaryRealPhysicalArrow Λ W₂ a A W₃ →
            (IsArrowComposite h₃ ρ₃ E₃ a A
                (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
              LorentzWavePair.sigma (inverseInstruction a A).1 = (inverseInstruction a A).1 ∧
              IsRealLorentzSpin (inverseInstruction a A).2) ∧
            (∃ δ > 0, δ ≤ ρ₂ ∧
              (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple (Λ : ℂ) W₁ →
                ∀ (b : Point) (B : FullSpinGroup.Spin),
                  b ∈ Metric.ball (0 : Point) δ →
                  IsOrdinaryRealPhysicalArrow Λ W₁ b B W₂ →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
              (∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ B : FullSpinGroup.Spin, IsRealLorentzSpin B →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    LorentzWavePair.sigma p.1 = p.1 ∧
                    IsRealLorentzSpin p.2 ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃))
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃) ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃)
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃)))) ∧
            (∀ B C : FullSpinGroup.Spin, IsRealLorentzSpin B → IsRealLorentzSpin C →
              ∃ δ > 0, δ ≤ ρ₂ ∧
                ∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ c ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma c = c →
                  ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                    IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                    IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                    IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                    IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                    LorentzWavePair.sigma ab = ab ∧ IsRealLorentzSpin AB ∧
                    LorentzWavePair.sigma bc = bc ∧ IsRealLorentzSpin BC ∧
                    LorentzWavePair.sigma dL = dL ∧ IsRealLorentzSpin LL ∧
                    dL = dR ∧ LL = LR))))

end ProjectiveTwistorEinsteinGerms.Cards

end
