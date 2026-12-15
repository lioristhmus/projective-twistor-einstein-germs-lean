module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1

/-!
# Section 8.4 Block LR4: Full Real Lorentz Spin Arrows (`T_8_4_real_spin_arrows_v1`)

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) formalizing the full real spin-arrow
part of Proposition 8.4 (manuscript §8.4, L1687–1695):

1. **Real Lorentz spin subgroup and `SO⁺(1, 3)` representation:**
   - Equivalent characterizations `IsRealLorentzSpin A ↔ A.2.val = conjMat A.1.val ↔
     spinConj A = A ↔ ∃ u, A = FullSpinLorentz.lorentz u`.
   - Subgroup closure, involutive homomorphism laws of `spinConj`, central kernel
     `central = (-1, -1) ≠ 1` with `IsRealLorentzSpin central`.
   - `realLorentzMatrix A` is exact in `PhysicalFrame`, lies in `SO⁺(1, 3)` (with `L 0 0 ≥ 1`),
     is multiplicative on `IsRealLorentzSpin`, and has kernel `{1, central}`.
2. **Conjugation equivariance of `IsSourceArrow` and preservation of `IsLorentzRealRecordPair`:**
   - `IsSourceArrow Λ U a A V → IsSourceArrow (star Λ) (recordConjFreeLists U) (sigma a) (spinConj A) (recordConjFreeLists V)`.
   - For real `Λ : ℝ`, real displacement `sigma a = a`, and `IsRealLorentzSpin A`,
     `IsSourceArrow (Λ : ℂ) U a A V` preserves `IsLorentzRealRecordPair`, and `inverseInstruction`
     preserves reality.
3. **Real closure of radial frames, double shifts, source-dependent composition, and inverses:**
   - On any Lorentz-real marked normal Einstein ball `(h, ρ, E)` with real `Λ : ℝ`, both `h` and
     `E` are `σ`-real on all of `ball 0 ρ`, `EhR u := realFrameOfComplex (E (realToPoint u))` is a
     real `restrictToRealMetric h`-orthonormal frame on `realBall ρ` with `EhR 0 = 1`.
   - `IsDoubleShift` is equivariant under `(sigma, spinConj)`, so `h_U(a, A b)` is real (`sigma = id`)
     and `K_U(a, A b)` satisfies `IsRealLorentzSpin`; hence `IsArrowComposite` is closed under real
     arrows.
4. **Canonical real normal chart and real physical spin-isometry Hom bijection `Equiv`:**
   - Every arbitrary `IsMarkedRealLorentzEinsteinGerm Λ hR` (with complexification `h`) admits a
     `σ`-real geodesic-normal chart `(hN, ρh, Eh, φh, ψh)` whose real restriction `(hNR, φhR, ψhR)`
     identifies `hR` with `hNR` on `realBall ρh` and on which `h` complexifies `hR` everywhere
     along the real chart image.
   - For ANY two arbitrary `IsMarkedRealLorentzEinsteinGerm Λ gR, hR` (with complexifications `g, h`
     and any such real normal chart), real short source arrows `(a, A)` are in explicit `∃!` and
     canonical `Equiv` bijection with real physical spin-isometry germ classes
     `Quot (RealPhysicalSpinArrowGermEq)` retaining `A ∈ SL_2 × SL_2` (`(id, central) ≠ (id, 1)`).
   - Real composition of normal real physical spin-isometries matches `IsArrowComposite`, and
     unconditional small-ball real metric inverse matches `inverseInstruction`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_4_real_spin_arrows_v1 : Prop :=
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

end ProjectiveTwistorEinsteinGerms.Cards
