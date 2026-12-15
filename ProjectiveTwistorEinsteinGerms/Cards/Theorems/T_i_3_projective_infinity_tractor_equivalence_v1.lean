module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_i_2_projective_infinity_structure_v1

/-!
# Proposition I.3 (Part B): Projective Infinity / Parallel Normal Tractor Equivalence, Null-Direction Parallelism, Flat Scale Test, Finite-Jet Vandermonde Gluing, and Structured Operator Naturality (`T_i_3_projective_infinity_tractor_equivalence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the geometric equivalence,
raywise null constancy, flat normalization test, finite-jet projective fiber gluing, and structured
operator naturality of Proposition I.3 (the v1.1 manuscript,
L4833–4852, L4970–4982) for ALL `Λ : ℂ` (including `Λ = 0`, never dividing by `Λ`):

1. **Forward equivalence (`I2IsAdmittedProjectiveInfinity` / `IsCalibratedAffineObject` → calibrated
   nonvanishing parallel normal tractor of norm `-Λ/3`):**
   - Operator admission implies Definition I.2 projective infinity admission and compact point object;
   - Unique derived numerical scalar `Λ`;
   - Produces the germ-unique marked Einstein germ `g_E` and, for every analytic conformal factor
     `ω` with `ω 0 = C.e0`, the calibrated parallel normal tractor `I = normalProlongationI g_aux ω`
     on `g_aux = ω² g_E` satisfying `(∇²ω + P ω)_0 = 0`, `H(I, I) = -Λ/3`, `I 0 0 = C.e0`,
     and `g_E = (I · 0)⁻² g_aux`, together with D.8 raywise optical square roots.
2. **Converse equivalence (`I3IsCalibratedParallelNormalTractor` → almost-Einstein equation, Einstein
   `g_E = σ⁻² g_aux`, D.8 projective extension, and admitted `C` preserving `(e0, beta0)`):**
   - Proves `I = normalProlongationI g_aux σ`, `(∇²σ + P σ)_0 = 0`, `λ_σ = Λ`, `IsMarkedEinsteinGerm Λ g_E`,
     and constructs a finite calibrated affine object `C` with `IsCalibratedAffineObject Λ C`,
     `CalibratedAffineRecovers C g_E`, `C.e0 = e0`, `C.beta0 = beta0`, `IsCalibratedAffineProjectiveExt C`;
   - Bidirectional round-trip inverse comparisons (`C₁ → I → C₂` and `I₁ → C → I₂`);
   - Optical density root sign distinction (`e0 = +1` vs `e0 = -1` on flat `Λ = 0` carrier).
3. **Null-direction constancy implies full parallelism (L4970):**
   - Null vectors of any symmetric nondegenerate complex bilinear form on `Point` span `Point`;
   - `(∀ v, g(v, v) = 0 → normalTractorD g I x v = 0) ↔ (∀ v, normalTractorD g I x v = 0)`.
4. **Flat normalization test `σ_C(x) = 1 + C η(x, x)` (L4972–4979):**
   - `σ_C(0) = 1`, `dσ_C(0) = 0`, `∇σ_C = 2 C x`, `Hess σ_C = 2 C η`, `Δσ_C = 8 C`, `ρ = -2 C`,
     `normalTraceFreeHessianSchouten = 0`, `normalTractorD = 0`, `|dσ_C|_η² + 2 σ_C ρ = -4 C`,
     `Λ_C = 12 C`, non-determination from central value/gradient, and `JetAlgebra 1` first-order test.
5. **Finite-jet Vandermonde projective fiber gluing:**
   - Over any commutative ring `R`, two `GL_2(R)` matrices agreeing projectively at three sections
     with unit differences differ by a unit scalar `M = a • N` (hence agree on all of `ℙ¹(R)`);
   - Specialization to `JetAlgebra k` via pairwise distinct residues, plus `JetAlgebra 1`
     residue-only non-sufficiency witness.
6. **Naturality under structured physical operator comparisons (`IsRootedOpPhysicalComparisonV1`
   and `OpNormalizedCompIsoV2`, L4981):**
   - Rooted physical operator comparisons induce calibrated affine physical arrows, metric physical
     spin-isometries, and rank-four full-spin preservation of `I_cov` / `I_contra`;
   - Normalized inner comparison units `OpNormalizedCompIsoV2` act trivially on `𝒰₁` (modulo `F_{-2}`
     and on `f1UnitLog`) and on classical infinity germ data while retaining the full spin lift.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Proposition I.3 (Part B): geometric equivalence between admitted projective infinity structures
and calibrated nonvanishing parallel normal tractors of norm `-Λ/3`, raywise null constancy
implying full parallelism, flat normalization test `σ_C = 1 + C η(x, x)`, finite-jet Vandermonde
projective fiber gluing, and naturality under rooted physical operator comparisons and normalized
inner units. -/
def T_i_3_projective_infinity_tractor_equivalence_v1 : Prop :=
  -- (1) Forward direction: Definition I.2 / 5.6 → calibrated parallel normal tractor & D.8 optical root
  ((∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
        I2IsAdmittedProjectiveInfinity Λ (i2OfOperator O) ∧ I2IsCompactPointObject O) ∧
   (∀ (Λ₁ Λ₂ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ₁ C → IsCalibratedAffineObject Λ₂ C → Λ₁ = Λ₂) ∧
   (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
        ∃ gE : MetricField,
          CalibratedAffineRecovers C gE ∧
          (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] gE) ∧
          IsMarkedEinsteinGerm Λ gE ∧
          ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = C.e0 →
            let gAux := normalRescaledMetric gE ω
            let I := normalProlongationI gAux ω
            I3IsCalibratedParallelNormalTractor Λ gAux I C.e0 C.beta0 ∧
            (∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index, normalTraceFreeHessianSchouten gAux ω x a b = 0) ∧
            (∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ) ∧
            normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
            (∀ᶠ x in 𝓝 (0 : Point),
              normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ)) ∧
   (∀ (Λ : ℂ) (ι : Type) (D : I2ProjectiveInfinityData ι),
      I2IsAdmittedProjectiveInfinity Λ D →
        ∃ (gE : MetricField) (gAux : MetricField) (I : Point → Fin 6 → ℂ),
          CalibratedAffineRecovers (i2ToCalibratedAffine D) gE ∧
          IsMarkedEinsteinGerm Λ gE ∧
          I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 ∧
          normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE) ∧
   (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
        ∃ W ∈ 𝓝 (0 : MPt),
          ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
            (e f : Fin 2 → (Fin 5 → ℂ)) (Dom : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f Dom Sgr →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            let kappa : ℂ → ℂ := opticalPotential Sgr
            ∀ u0 ∈ Dom, gamma u0 ∈ W → AnalyticAt ℂ kappa u0 →
              ∀ sigma0 : ℂ, sigma0 ≠ 0 → sigma0 ^ 2 * deriv tauRay u0 = 1 →
                ∃ sigma : ℂ → ℂ, AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
                  (∀ᶠ u in 𝓝 u0,
                    sigma u ≠ 0 ∧ deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
                    iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
                    iteratedDeriv 2 (fun s => sigma s * tauRay s) u +
                      kappa u * (sigma u * tauRay u) = 0 ∧
                    sigma u * deriv (fun s => sigma s * tauRay s) u -
                      deriv sigma u * (sigma u * tauRay u) = 1) ∧
                  ∀ s : ℂ → ℂ, ContinuousAt s u0 → s u0 = sigma0 →
                    (∀ᶠ u in 𝓝 u0, s u ^ 2 * deriv tauRay u = 1) → s =ᶠ[𝓝 u0] sigma)) ∧
  -- (2) Converse direction, round-trip inverse comparisons, and optical root sign distinction
  ((∀ (Λ e0 beta0 : ℂ) (gAux : MetricField) (I : Point → Fin 6 → ℂ),
      I3IsCalibratedParallelNormalTractor Λ gAux I e0 beta0 →
        let σ : Point → ℂ := fun y => I y 0
        let gE : MetricField := normalRescaledMetric gAux (fun y => (σ y)⁻¹)
        (∀ᶠ x in 𝓝 (0 : Point),
          trMu (I x) = normalGradient gAux σ x ∧
          I x 5 = normalProlongationRho gAux σ x ∧
          I x = normalProlongationI gAux σ x ∧
          (∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0) ∧
          normalProlongationLambda gAux σ x = Λ) ∧
        IsMarkedEinsteinGerm Λ gE ∧
        ∃ (ι : Type) (_ : Fintype ι) (C : CalibratedAffineTuple ι),
          IsCalibratedAffineObject Λ C ∧
          CalibratedAffineRecovers C gE ∧
          C.e0 = e0 ∧ C.beta0 = beta0 ∧
          IsCalibratedAffineProjectiveExt C) ∧
   (∀ (Λ : ℂ) (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (gE : MetricField),
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      CalibratedAffineRecovers C₁ gE → CalibratedAffineRecovers C₂ gE →
        (∃ h : CalibratedAffineHom ι κ,
          IsCalibratedAffineComparison C₁ C₂ h ∧ h.base =ᶠ[𝓝 (0 : MPt)] id) ∧
        (∃ hInv : CalibratedAffineHom κ ι,
          IsCalibratedAffineComparison C₂ C₁ hInv ∧ hInv.base =ᶠ[𝓝 (0 : MPt)] id) ∧
        (let u := C₂.e0 / C₁.e0; u ≠ 0 ∧ C₂.beta0 * u ^ 2 = C₁.beta0)) ∧
   (let Ipos : Point → Fin 6 → ℂ := fun _ => trVec 1 0 0
    let Ineg : Point → Fin 6 → ℂ := fun _ => trVec (-1) 0 0
    I3IsCalibratedParallelNormalTractor 0 i3FlatMetric Ipos 1 1 ∧
    I3IsCalibratedParallelNormalTractor 0 i3FlatMetric Ineg (-1) 1 ∧
    normalRescaledMetric i3FlatMetric (fun y => (Ipos y 0)⁻¹) = i3FlatMetric ∧
    normalRescaledMetric i3FlatMetric (fun y => (Ineg y 0)⁻¹) = i3FlatMetric ∧
    Ipos 0 ≠ Ineg 0 ∧
    (i3ExteriorSquareOfTractor (Ipos 0)) 2 3 = 1 ∧
    (i3ExteriorSquareOfTractor (Ineg 0)) 2 3 = -1 ∧
    normalTractorScaleChange i3FlatMetric (fun y => (Ipos y 0)⁻¹) 0 (Ipos 0) = trI 0 ∧
    normalTractorScaleChange i3FlatMetric (fun y => (Ineg y 0)⁻¹) 0 (Ineg 0) = trI 0)) ∧
  -- (3) Constancy along all null directions implies full parallelism (null span of ℂ⁴)
  ((∀ (M : Matrix Index Index ℂ) (L : Point →ₗ[ℂ] (Fin 6 → ℂ)),
      (∀ a b : Index, M a b = M b a) → M.det ≠ 0 →
      (∀ v : Point, metricPair M v v = 0 → L v = 0) →
      ∀ v : Point, L v = 0) ∧
   (∀ (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point),
      (∀ a b : Index, g x a b = g x b a) → (g x).det ≠ 0 →
      ((∀ v : Point, metricPair (g x) v v = 0 → normalTractorD g I x v = 0) ↔
        ∀ v : Point, normalTractorD g I x v = 0))) ∧
  -- (4) Flat normalization test σ_C(x) = 1 + C η(x, x) and first-order jet contrast
  ((∀ C : ℂ,
      i3FlatTestDensity C 0 = 1 ∧
      (∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0) ∧
      (∀ x : Point, normalGradient i3FlatMetric (i3FlatTestDensity C) x = (2 * C) • x) ∧
      (∀ x : Point, ∀ a b : Index,
        normalHessian i3FlatMetric (i3FlatTestDensity C) x a b = 2 * C * FixedTangent.metric a b) ∧
      (∀ x : Point, normalLaplacian i3FlatMetric (i3FlatTestDensity C) x = 8 * C) ∧
      (∀ x : Point, normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x = -2 * C) ∧
      (∀ x : Point, ∀ a b : Index,
        normalTraceFreeHessianSchouten i3FlatMetric (i3FlatTestDensity C) x a b = 0) ∧
      (∀ x : Point,
        normalProlongationI i3FlatMetric (i3FlatTestDensity C) x =
          trVec (i3FlatTestDensity C x) ((2 * C) • x) (-2 * C)) ∧
      (∀ x v : Point,
        normalTractorD i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) x v = 0) ∧
      (∀ x : Point,
        metricPair FixedTangent.metric
          (normalGradient i3FlatMetric (i3FlatTestDensity C) x)
          (normalGradient i3FlatMetric (i3FlatTestDensity C) x) +
        2 * i3FlatTestDensity C x * normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x =
          -4 * C) ∧
      (∀ x : Point,
        trFormAt FixedTangent.metric
          (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x)
          (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x) = -4 * C) ∧
      (∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C) ∧
      I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric
        (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 ∧
      IsMarkedEinsteinGerm (12 * C)
        (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹))) ∧
   (∀ C₁ C₂ : ℂ, C₁ ≠ C₂ →
      i3FlatTestDensity C₁ 0 = i3FlatTestDensity C₂ 0 ∧
      fderiv ℂ (i3FlatTestDensity C₁) 0 = fderiv ℂ (i3FlatTestDensity C₂) 0 ∧
      normalProlongationRho i3FlatMetric (i3FlatTestDensity C₁) 0 ≠
        normalProlongationRho i3FlatMetric (i3FlatTestDensity C₂) 0 ∧
      normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₁) 0 ≠
        normalProlongationLambda i3FlatMetric (i3FlatTestDensity C₂) 0) ∧
   (∀ x : Point,
      let lamJet := jetTrunc 1 (fun t => normalProlongationLambda i3FlatMetric (i3FlatTestDensity t) x)
      lamJet = (12 : ℂ) • Amplitude.parameter 1 ∧
      Amplitude.residue 1 lamJet = 0 ∧
      lamJet ≠ 0)) ∧
  -- (5) Finite-jet Vandermonde projective fiber gluing over commutative rings and JetAlgebra
  ((∀ (R : Type) [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) (w₁ w₂ w₃ : R),
      IsUnit M.det → IsUnit N.det →
      IsUnit (w₂ - w₁) → IsUnit (w₃ - w₁) → IsUnit (w₃ - w₂) →
      i3ProjCollinear (M.mulVec ![w₁, 1]) (N.mulVec ![w₁, 1]) →
      i3ProjCollinear (M.mulVec ![w₂, 1]) (N.mulVec ![w₂, 1]) →
      i3ProjCollinear (M.mulVec ![w₃, 1]) (N.mulVec ![w₃, 1]) →
      ∃ a : R, IsUnit a ∧ M = a • N ∧ ∀ u : Fin 2 → R, i3ProjCollinear (M.mulVec u) (N.mulVec u)) ∧
   (∀ (k : ℕ) (M N : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra k))
      (w₁ w₂ w₃ : Amplitude.JetAlgebra k),
      IsUnit M.det → IsUnit N.det →
      Amplitude.residue k w₁ ≠ Amplitude.residue k w₂ →
      Amplitude.residue k w₁ ≠ Amplitude.residue k w₃ →
      Amplitude.residue k w₂ ≠ Amplitude.residue k w₃ →
      i3ProjCollinear (M.mulVec ![w₁, 1]) (N.mulVec ![w₁, 1]) →
      i3ProjCollinear (M.mulVec ![w₂, 1]) (N.mulVec ![w₂, 1]) →
      i3ProjCollinear (M.mulVec ![w₃, 1]) (N.mulVec ![w₃, 1]) →
      ∃ a : Amplitude.JetAlgebra k, IsUnit a ∧ M = a • N) ∧
   (let M : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra 1) := !![1, Amplitude.parameter 1; 0, 1]
    let N : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra 1) := 1
    IsUnit M.det ∧ IsUnit N.det ∧
    (∀ i j : Fin 2, Amplitude.residue 1 (M i j) = Amplitude.residue 1 (N i j)) ∧
    ¬ ∃ a : Amplitude.JetAlgebra 1, M = a • N)) ∧
  -- (6) Naturality under structured rooted physical operator comparisons and OpNormalizedCompIsoV2
  ((∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₂ →
        CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            ∀ (ι α β : Type) [Fintype α] [Fintype β]
              (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
              IsIndependentOperatorObjectV2 Λ O₁ →
              CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                ∀ (comp : OpPhysicalComparison ι κ)
                  {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                  (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                  (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
                    (fun _ => comp.affHom.base 0) rt),
                  IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
                      ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
                    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
                    (i3FullSpinMatrix comp.spin⁻¹).transpose * i3InfinityCov (Λ / 6) *
                      i3FullSpinMatrix comp.spin⁻¹ = i3InfinityCov (Λ / 6) ∧
                    i3FullSpinMatrix comp.spin * i3InfinityContra (Λ / 6) *
                      (i3FullSpinMatrix comp.spin).transpose = i3InfinityContra (Λ / 6)) ∧
   (∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (c₁ c₂ : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym),
      OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P →
        c₁.affHom.base =ᶠ[𝓝 (0 : MPt)] c₂.affHom.base ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
          c₁.affHom c₂.affHom ∧
        c₁.spin = c₂.spin ∧
        i3FullSpinMatrix c₁.spin = i3FullSpinMatrix c₂.spin ∧
        ∃ W_op : ι → κ → Set F1PhasePt,
          (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧
            W_op i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j ∧
            ∀ q ∈ W_op i j,
              opCompPhaseMap O₁ c₁.affHom i j q = opCompPhaseMap O₁ c₂.affHom i j q) ∧
          (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
            t' ≠ 0 →
            let p := O₁.Q 0 ab1 ab2 z
            let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
            AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
            atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i →
            atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
            atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j →
            atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
            AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
            AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
            f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W_op i j) ∧
          ∀ (i : ι) (j : κ) (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ O₁.UOp i →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
            Set.MapsTo (opCompPhaseMap O₁ c₁.affHom i j) V_tgt V_src →
            Set.MapsTo (opCompPhaseMap O₁ c₂.affHom i j) V_tgt V_src →
            ∀ A : F1ZSym, f1ZIsAnalytic 0 V_src A → f1FirstUnitClass V_tgt (c₁.kOp i j A) →
              f1ModFNeg2 V_tgt (c₂.kOp i j A) (c₁.kOp i j A) ∧
              ∀ q ∈ V_tgt, f1UnitLog (c₂.kOp i j A) q = f1UnitLog (c₁.kOp i j A) q))

end ProjectiveTwistorEinsteinGerms.Cards

end
