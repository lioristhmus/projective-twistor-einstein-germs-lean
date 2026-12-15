module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1

/-!
# Theorem G.5d: Coupled Lorentz Antilinear Lift, Compatible Root Calibration,
and Real Module Square (`T_g_5d_coupled_lorentz_op_lift_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition; Stage-1 lightweight)
formalizing the fourth slice of Theorem G.5 (the v1.1 manuscript,
L4508–4535, `eq:gg-op-real-square`, `eq:gg-op-real-module-square`), wired directly to
`D_g_5_physical_op_lifts_v1`, `D_h_1_operator_domain_v2`, and `D_8_4_real_spin_arrows_v1`:

1. **Conjugate microdifferential algebra functor `f1ZConj`**:
   Strict involution, antilinearity, analyticity/first-unit preservation, normal product & formal
   adjoint preservation, and strict distinction from the complex-linear formal adjoint `f1ZAdjoint`.
2. **Coupled Lorentz antilinear operator lift & Real square (`eq:gg-op-real-square`, L4508–4518)**:
   - Unique holomorphic normalized unitary `Z_U ∈ 1 + F_{-1}` via Lemma F.8 Clause (7) obeying
     BOTH `J_{𝔠U} ∘ \overline{J_U} = Ad(Z_U)` AND `J_U(\overline{Z_U}) = Z_{𝔠U}`.
   - Underlying complex `Λ ↦ star Λ` conjugation and full 5-way Lorentzian reality equivalence
     retaining `IsLorentzRealRecordPair` (`T_5_7` Clause 3), PLUS Proposition 8.4 real Lorentz
     physical arrows (`IsRealLorentzSpin`, `IsSourceArrow` conjugation equivariance, real normal
     chart & real physical spin-isometry `Equiv` bijection retaining `(0, central) ≠ (0, 1)`,
     `T_8_4_real_spin_arrows_v1`).
3. **Compatible Lorentz root calibration & contrast against single-factor antipodal involution
   (L4519–4532)**:
   - Ruling-exchange Jacobian `det(g5RulingSwapMatrix) = -1`, compatible Lorentz phase
     `g5IsCompatibleLorentzPhase η ↔ η = I ∨ η = -I` (`η² = -1`, `η * star η = 1`), involutive
     square `+1` on `𝒬̂` preserving the nonempty real null-direction locus `g5RealConeLocus`.
   - Strict distinction from the single-factor antipodal involution (`g5SingleFactorAntipodal`
     has NO fixed points on `ℂ^\times × ℂ` and preserves the second ruling; `g5SingleFactorSpinorAntipodal`
     squares to `-id` instead of `+id`).
4. **Framed Real module square `j_{𝔠U} ∘ \overline{j_U} = Z_U · (-)` (`eq:gg-op-real-module-square`,
   L4522–4528) & `IsOpRealStructureV2` strict scaling rejection**:
   - Acyclic buffered inner-tube framed antilinear module square `g5SatisfiesRealModSquare W_U W_U0`
     (`U_U → U_cU → U_U0`, zero 2-cycles!).
   - Scaling `jMod` by ANY scalar `s ≠ 1` (in particular `0`, `2`, `-1`) strictly violates
     `IsOpRealStructureV2`.
5. **Concrete nontrivial linked Real-structure witness**:
   Explicit ruling-swapped `J_U, J_cU, EJ_U, EJ_cU, Z_U, Z_cU, j_U, j_cU` on `f1ConicSector` /
   `g1ConeDom Set.univ` obeying `g5SatisfiesRealSquare`, `g5SatisfiesRealModSquare`, AND genuine
   antilinear semilinearity linking `(j_U ∘ g5ModFormConj)` to `(J_U ∘ f1ZConj)`, with `Z_U ≠ 1`,
   `Ad(Z_U)(y_0)_{-2} = -1 ≠ 0`, nontrivial ruling swap `EJ_U`, `J_U ∘ conj ≠ f1ZAdjoint`, and
   `j_U ≠ id`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Theorem G.5d: conjugate algebra functor `f1ZConj` (distinct from formal adjoint `^*`),
coupled Lorentz antilinear operator lift `J_U` with unique normalized unitary `Z_U ∈ 1 + F_{-1}`
obeying `J_{𝔠U} ∘ J̄_U = Ad(Z_U)` and `J_U(Z̄_U) = Z_{𝔠U}`, compatible Lorentz root phase &
real null-direction locus (distinct from single-factor antipodal involution), framed Real module
square `j_{𝔠U} ∘ j̄_U = Z_U · (-)` with strict scaling rejection on `IsOpRealStructureV2`, and
concrete nontrivial Real-structure witness (`Z_U ≠ 1`, `J_U ≠ ^*`). -/
def T_g_5d_coupled_lorentz_op_lift_v1 : Prop :=
  -- (1) Conjugate microdifferential algebra functor f1ZConj & strict distinction from formal adjoint ^*.
  ((∀ P : F1ZSym, f1ZConj (f1ZConj P) = P) ∧
   (∀ q : F1PhasePt, g5ConjPhasePt (g5ConjPhasePt q) = q) ∧
   (∀ m : G1ModForm, g5ModFormConj (g5ModFormConj m) = m) ∧
   (∀ P Q : F1ZSym, f1ZConj (f1ZAdd P Q) = f1ZAdd (f1ZConj P) (f1ZConj Q)) ∧
   (∀ (c : ℂ) (P : F1ZSym), f1ZConj (f1ZSmul c P) = f1ZSmul (star c) (f1ZConj P)) ∧
   f1ZConj f1ZOne = f1ZOne ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (U : Set F1PhasePt) (P : F1ZSym),
      f1FirstUnitClass U P → f1FirstUnitClass (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
        (f1ZProd m n (f1ZConj P) (f1ZConj Q))) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P))) ∧
   (∀ (U : Set F1PhasePt) (T : F1ZSym),
      g5IsNormalizedUnitary U T → g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj T)) ∧
   -- Strict distinction from complex-linear formal adjoint ^*:
   (f1ZConj (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = -Complex.I ∧
    f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = Complex.I ∧
    f1ZConj (f1ZSmul Complex.I f1ZOne) ≠ f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne))) ∧
  -- (2) Coupled Lorentz antilinear operator lift J_U, unique normalized unitary Z_U obeying BOTH
  --     J_{cU} ∘ J̄_U = Ad(Z_U) and J_U(Z̄_U) = Z_{cU} (eq:gg-op-real-square, L4508–4518),
  --     and underlying calibrated-affine / ray reality equivalence.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (D_sq D_sqSwap : Set F1PhasePt)
      (J_U J_cU : E → F1ZSym → F1ZSym)
      (EJ_U : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      IsOpen Ω_μ →
      IsOpen D_sq → f1IsConic D_sq → D_sq ⊆ f1ConicSector →
      IsOpen D_sqSwap → f1IsConic D_sqSwap → D_sqSwap ⊆ f1ConicSector →
      let ψ_sq : E → F1ZSym → F1ZSym := fun μ P => J_cU μ (f1ZConj (J_U μ (f1ZConj P)))
      let ψ_sqSwap : E → F1ZSym → F1ZSym := fun μ P => J_U μ (f1ZConj (J_cU μ (f1ZConj P)))
      (∀ μ ∈ Ω_μ,
        f1IsLocalOpMap (f1ConjPhaseSet D_sq) D_sqSwap (J_U μ) (EJ_U μ) ∧
        (∀ V : Set F1PhasePt, V ⊆ D_sq → IsOpen V → f1IsConic V →
          f1IsLocalOpMap V V (ψ_sq μ) id) ∧
        (∀ V : Set F1PhasePt, V ⊆ D_sqSwap → IsOpen V → f1IsConic V →
          f1IsLocalOpMap V V (ψ_sqSwap μ) id)) →
      (∀ a : Fin 3,
        f4FamilyIsAnalytic 0 Ω_μ D_sq (fun μ => f4CoordDiff ψ_sq μ a) ∧
        f4FamilyIsAnalytic 0 Ω_μ D_sqSwap (fun μ => f4CoordDiff ψ_sqSwap μ a)) →
      (∀ μ ∈ Ω_μ, ∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 D_sq P_a ∧
        f1ZEqOn D_sqSwap (J_U μ (f1ZConj P_a)) (f1ZCoordY a)) →
      let Z_U : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ_sq μ)
      let Z_cU : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ_sqSwap μ)
      f4FamilyIsAnalytic 0 Ω_μ D_sq Z_U ∧
      f4FamilyIsAnalytic 0 Ω_μ D_sqSwap Z_cU ∧
      (∀ μ ∈ Ω_μ,
        g5SatisfiesRealSquare D_sq D_sq D_sqSwap (J_U μ) (J_cU μ) (Z_U μ) (Z_cU μ) ∧
        (∀ W : F1ZSym, g5IsNormalizedUnitary D_sq W →
          (∀ m P, f1ZIsAnalytic m D_sq P → f1ZEqOn D_sq (ψ_sq μ P) (g5Ad W m P)) →
          f1ZEqOn D_sq W (Z_U μ)) ∧
        (∀ W' : F1ZSym, g5IsNormalizedUnitary D_sqSwap W' →
          (∀ m P, f1ZIsAnalytic m D_sqSwap P → f1ZEqOn D_sqSwap (ψ_sqSwap μ P) (g5Ad W' m P)) →
          f1ZEqOn D_sqSwap W' (Z_cU μ)))) ∧
   -- (2b) Complex Λ ↦ star Λ conjugation, full 5-way Lorentzian reality equivalence retaining
   --      IsLorentzRealRecordPair (T_5_7 Clause 3), and Prop 8.4 real Lorentz physical arrows
   --      on real Λ (T_8_4_real_spin_arrows_v1, manuscript L4508, L4530).
   ((∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
      IsCalibratedAffineObject (star Λ) (conjCalibratedAffineTuple (opToCalibratedAffine O)) ∧
      conjCalibratedAffineTuple (conjCalibratedAffineTuple (opToCalibratedAffine O)) =
        opToCalibratedAffine O ∧
      (∀ (g : MetricField), CalibratedAffineRecovers (opToCalibratedAffine O) g →
        CalibratedAffineRecovers (conjCalibratedAffineTuple (opToCalibratedAffine O)) (conjMetric g))) ∧
    (∀ (Λ : ℝ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      ∀ (g : MetricField), CalibratedAffineRecovers (opToCalibratedAffine O) g →
        ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
            ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
          FixedMarkIsometric g (conjMetric g)) ∧
        (FixedMarkIsometric g (conjMetric g) ↔
          IsLorentzRealRecordPair (Λ : ℂ)
            (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
        (IsLorentzRealRecordPair (Λ : ℂ)
            (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
          CalibratedAffineComparable (opToCalibratedAffine O)
            (conjCalibratedAffineTuple (opToCalibratedAffine O))) ∧
        (CalibratedAffineComparable (opToCalibratedAffine O)
            (conjCalibratedAffineTuple (opToCalibratedAffine O)) ↔
          ∃ J : CalibratedAffineHom ι ι,
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J) ∧
        (IsLorentzRealGerm g →
          ∃ J : CalibratedAffineHom ι ι,
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J ∧
            J.base =ᶠ[𝓝 (0 : MPt)] id) ∧
        (IsLorentzRealGerm g →
          ∀ J : CalibratedAffineHom ι ι,
            IsCalibratedAffineComparison (opToCalibratedAffine O)
              (conjCalibratedAffineTuple (opToCalibratedAffine O)) J →
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J ∧
            J.base =ᶠ[𝓝 (0 : MPt)] id)) ∧
    -- Prop 8.4 real Lorentz spin subgroup, IsSourceArrow conjugation equivariance, and real spin-isometry Hom bijection:
    (((∀ A : FullSpinGroup.Spin,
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
          ¬ RealPhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1)))))) ∧
  -- (3) Compatible Lorentz root calibration, real null-direction locus, and strict contrast
  --     against the single-factor antipodal involution (L4519–4532).
  ((g5RulingSwapMatrix.det = -1) ∧
   (∀ eta : ℂ, g5IsCompatibleLorentzPhase eta ↔ eta = Complex.I ∨ eta = -Complex.I) ∧
   g5IsCompatibleLorentzPhase Complex.I ∧
   (∀ x : F1QuadricPt, conjQuadricPt (conjQuadricPt x) = x) ∧
   (∀ z : ℂ × ℂ, conjAngular (conjAngular z) = z) ∧
   f1CalibratedConePt ∈ g5RealConeLocus ∧
   conjAngular (0, 0) = (0, 0) ∧
   -- Single-factor antipodal involution has NO fixed points on ℂ^\times × ℂ, fixes the second ruling,
   -- and its homogeneous spinor lift squares to -id ≠ +id:
   (∀ z : ℂ × ℂ, z.1 ≠ 0 → g5SingleFactorAntipodal z ≠ z ∧ (g5SingleFactorAntipodal z).2 = z.2) ∧
   (∀ u : Fin 2 → ℂ, g5SingleFactorSpinorAntipodal (g5SingleFactorSpinorAntipodal u) = -u) ∧
   (∃ u : Fin 2 → ℂ, g5SingleFactorSpinorAntipodal (g5SingleFactorSpinorAntipodal u) ≠ u)) ∧
  -- (4) Acyclic buffered framed Real module square j_{cU} ∘ j̄_U = Z_U · (-)
  --     (eq:gg-op-real-module-square, L4522–4528, chain U_U → U_cU → U_U0 with zero 2-cycles)
  --     and strict scaling rejection on IsOpRealStructureV2.
  ((∀ (V_U0 V_U V_cU : Set G1Q)
      (rZ_U0 rTheta_U0 rZ_U rTheta_U rZ_cU rTheta_cU : ℝ)
      (J_cU J_U : F1ZSym → F1ZSym)
      (EJ_cU EJ_U : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U : F1ZSym) (j_cU j_U : G1ModForm → G1ModForm)
      (pt₀ : G1ModPt) (q_cU : G1Q) (s_cU s_U : ℂ),
      IsOpen V_U0 → IsPreconnected V_U0 → V_U0.Nonempty →
      IsOpen V_U → V_U0 ⊆ V_U → IsOpen V_cU →
      0 < rZ_U0 → 0 < rTheta_U0 → rZ_U0 ≤ rZ_U → rTheta_U0 ≤ rTheta_U →
      0 < rZ_cU → 0 < rTheta_cU →
      pt₀ ∈ g1ConeDom V_U0 → q_cU ∈ V_cU →
      let U_U0 := g1Tube V_U0 rZ_U0 rTheta_U0
      let U_U := g1Tube V_U rZ_U rTheta_U
      let U_cU := g1Tube V_cU rZ_cU rTheta_cU
      let W_U0 := g1ConeDom V_U0
      let W_U := g1ConeDom V_U
      let W_cU := g1ConeDom V_cU
      f1IsLocalOpMap (f1ConjPhaseSet U_cU) U_U0 J_cU EJ_cU →
      f1IsLocalOpMap (f1ConjPhaseSet U_U) U_cU J_U EJ_U →
      g5IsNormalizedUnitary U_U0 Z_U →
      (∀ m P, f1ZIsAnalytic m U_U P →
        f1ZEqOn U_U0 (J_cU (f1ZConj (J_U (f1ZConj P)))) (g5Ad Z_U m P)) →
      -- j_cU is semilinear over J_cU ∘ f1ZConj (as an antilinear map W_cU → W_U0)
      ((∀ f g, g1ModEqOn W_cU f g → g1ModEqOn W_U0 (j_cU (g5ModFormConj f)) (j_cU (g5ModFormConj g))) ∧
       (∀ d f, g1ModIsAnalytic d W_cU f → g1ModIsAnalytic d W_U0 (j_cU (g5ModFormConj f))) ∧
       (∀ d f g, g1ModIsAnalytic d W_cU f → g1ModIsAnalytic d W_cU g →
         g1ModEqOn W_U0 (j_cU (g5ModFormConj (g1ModAdd f g)))
           (g1ModAdd (j_cU (g5ModFormConj f)) (j_cU (g5ModFormConj g)))) ∧
       (∀ d c f, g1ModIsAnalytic d W_cU f →
         g1ModEqOn W_U0 (j_cU (g5ModFormConj (g1ModSmul c f)))
           (g1ModSmul (star c) (j_cU (g5ModFormConj f)))) ∧
       (∀ m d P f, f1ZIsAnalytic m U_cU P → g1ModIsAnalytic d W_cU f →
         g1ModEqOn W_U0 (j_cU (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) →
      -- j_U is semilinear over J_U ∘ f1ZConj (as an antilinear map W_U → W_cU)
      ((∀ f g, g1ModEqOn W_U f g → g1ModEqOn W_cU (j_U (g5ModFormConj f)) (j_U (g5ModFormConj g))) ∧
       (∀ d f, g1ModIsAnalytic d W_U f → g1ModIsAnalytic d W_cU (j_U (g5ModFormConj f))) ∧
       (∀ d f g, g1ModIsAnalytic d W_U f → g1ModIsAnalytic d W_U g →
         g1ModEqOn W_cU (j_U (g5ModFormConj (g1ModAdd f g)))
           (g1ModAdd (j_U (g5ModFormConj f)) (j_U (g5ModFormConj g)))) ∧
       (∀ d c f, g1ModIsAnalytic d W_U f →
         g1ModEqOn W_cU (j_U (g5ModFormConj (g1ModSmul c f)))
           (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
       (∀ m d P f, f1ZIsAnalytic m U_U P → g1ModIsAnalytic d W_U f →
         g1ModEqOn W_cU (j_U (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) →
      -- Compatible Lorentz half-form phase pullback on leading symbol:
      (∀ g : F1PhasePt → ℂ, f1IsHomog 0 (f1ConjPhaseSet U_cU) g →
        EJ_cU g (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) =
          g (![0, star (q_cU 0), star (q_cU 1)], ![1, 0, 0])) →
      s_cU * star s_U = 1 →
      g3LeadingCoeff (fun f => j_cU (g5ModFormConj f)) pt₀ = s_cU →
      g3LeadingCoeff (fun f => j_U (g5ModFormConj f)) (q_cU, 1) = s_U →
      g5SatisfiesRealModSquare W_U W_U0 j_U j_cU Z_U) ∧
   -- Strict scaling rejection on D_h_1_operator_domain_v2's IsOpRealStructureV2 (s ≠ 1, incl. 0, 2, -1):
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι)
      (J_aff : CalibratedAffineHom ι ι) (chartSwap : ι → ι)
      (JOp : ι → F1ZSym → F1ZSym) (TOp : ι → ι → F1ZSym)
      (ZOp : ι → F1ZSym) (jMod : ι → OpModSec → OpModSec),
      IsIndependentOperatorObjectV2 Λ O →
      IsOpRealStructureV2 O J_aff chartSwap JOp TOp ZOp jMod →
      ∀ s : ℂ, s ≠ 1 →
        ¬ IsOpRealStructureV2 O J_aff chartSwap JOp TOp ZOp
          (fun i v => opModSmul s (jMod i v)))) ∧
  -- (5) Concrete nontrivial linked Real-structure witness obeying g5SatisfiesRealSquare,
  --     g5SatisfiesRealModSquare, AND genuine ruling-swapped antilinear semilinearity linking
  --     (j_U ∘ g5ModFormConj) to (J_U ∘ f1ZConj), with Z_U ≠ 1, Ad(Z_U)(y_0)_{-2} = -1 ≠ 0,
  --     nontrivial ruling swap EJ_U, J_U ∘ conj ≠ ^*, and j_U ≠ id.
  (∃ (J_U J_cU : F1ZSym → F1ZSym)
      (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym)
      (j_U j_cU : G1ModForm → G1ModForm),
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
      f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare (g1ConeDom Set.univ) (g1ConeDom Set.univ) j_U j_cU Z_U ∧
      -- Genuine antilinear semilinearity linking (j_U ∘ g5ModFormConj) to (J_U ∘ f1ZConj)
      -- (and identically for j_cU, J_cU) on (g1Tube Set.univ 1 1, g1ConeDom Set.univ):
      ((∀ f g, g1ModEqOn (g1ConeDom Set.univ) f g →
          g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj f)) (j_U (g5ModFormConj g))) ∧
       (∀ d f, g1ModIsAnalytic d (g1ConeDom Set.univ) f →
          g1ModIsAnalytic d (g1ConeDom Set.univ) (j_U (g5ModFormConj f))) ∧
       (∀ d f g, g1ModIsAnalytic d (g1ConeDom Set.univ) f → g1ModIsAnalytic d (g1ConeDom Set.univ) g →
          g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1ModAdd f g)))
            (g1ModAdd (j_U (g5ModFormConj f)) (j_U (g5ModFormConj g)))) ∧
       (∀ d c f, g1ModIsAnalytic d (g1ConeDom Set.univ) f →
          g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1ModSmul c f)))
            (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
       (∀ m d P f, f1ZIsAnalytic m (g1Tube Set.univ 1 1) P →
          g1ModIsAnalytic d (g1ConeDom Set.univ) f →
          g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1Act m P f)))
            (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f)))) ∧
       (∀ m d P f, f1ZIsAnalytic m (g1Tube Set.univ 1 1) P →
          g1ModIsAnalytic d (g1ConeDom Set.univ) f →
          g1ModEqOn (g1ConeDom Set.univ) (j_cU (g5ModFormConj (g1Act m P f)))
            (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      EJ_U (fun q => q.1 1) (![0, 1, 2], ![1, 0, 0]) = 2 ∧
      ∃ q ∈ f1ConicSector,
        Z_U (-1) q.1 q.2 ≠ 0 ∧
        g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
          f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
