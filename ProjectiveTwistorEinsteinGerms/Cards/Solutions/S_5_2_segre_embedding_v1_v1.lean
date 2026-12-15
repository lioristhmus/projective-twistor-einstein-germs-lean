module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_segre_embedding_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft8_eikonal_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_highest_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_actual_stage_rows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_2_segre_embedding_v1` (Proposition 5.2, Plan 5.2-B helper)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators

private class SegreEmbHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_ft8_eikonal_incidence_v1 [h : SegreEmbHyp T_5_ft8_eikonal_incidence_v1] : T_5_ft8_eikonal_incidence_v1 := h.out
private abbrev C_5_jet_coeff_basic [h : SegreEmbHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := h.out
private abbrev C_5_jet_highest_mul [h : SegreEmbHyp T_5_jet_highest_mul] : T_5_jet_highest_mul := h.out
private abbrev C_5_jet_lift [h : SegreEmbHyp T_5_jet_lift] : T_5_jet_lift := h.out
private abbrev C_5_moser_actual_stage_rows_v1 [h : SegreEmbHyp T_5_moser_actual_stage_rows_v1] : T_5_moser_actual_stage_rows_v1 := h.out
private abbrev C_5_moser_adjacent_point_restriction_v1 [h : SegreEmbHyp T_5_moser_adjacent_point_restriction_v1] : T_5_moser_adjacent_point_restriction_v1 := h.out
private abbrev C_5_moser_flat_reference_cover_v1 [h : SegreEmbHyp T_5_moser_flat_reference_cover_v1] : T_5_moser_flat_reference_cover_v1 := h.out
private abbrev C_5_moser_scalar_residue_v1 [h : SegreEmbHyp T_5_moser_scalar_residue_v1] : T_5_moser_scalar_residue_v1 := h.out
private abbrev C_5_moser_stage_moving_point_v1 [h : SegreEmbHyp T_5_moser_stage_moving_point_v1] : T_5_moser_stage_moving_point_v1 := h.out
private abbrev C_6_amp_coeff_spatial_deriv [h : SegreEmbHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := h.out
private abbrev C_6_jet_coeff_trunc_formula [h : SegreEmbHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := h.out
private abbrev C_6_jet_multivariate_comp_inner [h : SegreEmbHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := h.out
private abbrev C_6_jet_multivariate_comp_lift [h : SegreEmbHyp T_6_jet_multivariate_comp_lift] : T_6_jet_multivariate_comp_lift := h.out
private abbrev C_6_jet_trunc_lift [h : SegreEmbHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := h.out
private abbrev C_6_jet_trunc_residue [h : SegreEmbHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out
private abbrev C_6_jet_trunc_ring_hom [h : SegreEmbHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := h.out
private abbrev C_6_jet_trunc_truncate [h : SegreEmbHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := h.out
private abbrev C_p1p1_cech_H1_vanish [h : SegreEmbHyp T_p1p1_cech_H1_vanish] : T_p1p1_cech_H1_vanish := h.out



private def prop52NorthLift {n : ℕ} (f : SpatialFiniteScalarFamily n) : ℂ → MPt → K5Dir → ℂ :=
  fun e x q => jetLift n (f (false, false) x q) e

private def prop52SkyLift {n : ℕ} (f : SpatialFiniteScalarFamily n) :
    P1P1Chart → ℂ × (MPt × K5Dir) → ℂ :=
  fun σ z => jetLift n (f σ.swap z.2.1 z.2.2) z.1

private structure Prop52StagePackage {n : ℕ} (C : GenerationStage n) where
  rep : JointFiniteScalarRepresentative C
  metricRadius : ℝ
  metricLe : metricRadius ≤ rep.baseRadius
  metricAtZero : ∀ x ∈ ball (0 : MPt) metricRadius,
    trialMetricOfGraph (prop52NorthLift rep.scalar) 0 x = FixedTangent.metric
  metricSymm : ∀ e x a b,
    trialMetricOfGraph (prop52NorthLift rep.scalar) e x a b =
      trialMetricOfGraph (prop52NorthLift rep.scalar) e x b a
  metricAnalytic : ∀ x ∈ ball (0 : MPt) metricRadius, ∀ a b : Index,
    AnalyticAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph (prop52NorthLift rep.scalar) p.1 p.2 a b)
      (0, x)
  wholeSkyEikonal : ∀ x ∈ ball (0 : MPt) metricRadius, ∀ σ p, p ∈ p1p1ChartDomain rep.directionRadius →
    nativeSkyQuadratic n (prop52SkyLift rep.scalar)
      (fun e y => (trialMetricOfGraph (prop52NorthLift rep.scalar) e y)⁻¹) x σ p = 0


/-- Ordered spin-index basis of chart `σ`: `(i₀, i₁, i₂, i₃)` so the flat covector in chart `σ`
is `(1, ϱ, ζ, ϱζ)`. -/
private def prop52ChartSpinIndex (σ : P1P1Chart) : Fin 4 → Index :=
  ![(p1Hat σ.1, p1Hat σ.2), (p1Other σ.1, p1Hat σ.2),
    (p1Hat σ.1, p1Other σ.2), (p1Other σ.1, p1Other σ.2)]

/-- The spatial covector `ℓ_σ(ε, x, θ)_a = ∂_{x^a} f_σ(ε, x, θ)` of the lifted scalar family. -/
private def prop52SkyCovectorC {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (e : ℂ) (x : MPt) (θ : K5Dir) : MPt :=
  fun a => fderiv ℂ (fun y => jetLift N (f σ.swap y θ) e) x (Pi.single a 1)

/-- The `A_N`-valued spatial covector `ℓ_σ(x, θ) ∈ A_N^4`. -/
private def prop52SkyCovectorJet {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (x : MPt) (θ : K5Dir) : Index → JetAlgebra N :=
  fun a => jetTrunc N (fun e => prop52SkyCovectorC f σ e x θ a)

/-- The `A_N`-valued spatial covector evaluated at a moving `A_N`-direction `θ : Fin 2 → A_N`. -/
private def prop52SkyCovectorEval {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (x : MPt) (θ : Fin 2 → JetAlgebra N) : Index → JetAlgebra N :=
  fun a => jetTrunc N (fun e =>
    prop52SkyCovectorC f σ e x ![jetLift N (θ 0) e, jetLift N (θ 1) e] a)

/-- Normalized affine projective coordinates `(ℓ_{i₁}/ℓ_{i₀}, ℓ_{i₂}/ℓ_{i₀})` of `[ℓ_σ]` in
chart `σ`. -/
private def prop52SegreAffineC {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (e : ℂ) (x : MPt) (θ : K5Dir) : K5Dir :=
  ![prop52SkyCovectorC f σ e x θ (prop52ChartSpinIndex σ 1) /
      prop52SkyCovectorC f σ e x θ (prop52ChartSpinIndex σ 0),
    prop52SkyCovectorC f σ e x θ (prop52ChartSpinIndex σ 2) /
      prop52SkyCovectorC f σ e x θ (prop52ChartSpinIndex σ 0)]

/-- The `3 × 3` projective Segre coordinate minor `(ℓ_σ, ∂_ϱ ℓ_σ, ∂_ζ ℓ_σ)` on indices
`(i₀, i₁, i₂)` over `A_N`. -/
private def prop52SegreMinor3 {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (x : MPt) (θ : K5Dir) : Matrix (Fin 3) (Fin 3) (JetAlgebra N) :=
  let idx := prop52ChartSpinIndex σ
  Matrix.of fun r c =>
    match r with
    | 0 => jetTrunc N (fun e => prop52SkyCovectorC f σ e x θ (idx c.castSucc))
    | 1 => jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC f σ e x q (idx c.castSucc)) θ (Pi.single 0 1))
    | 2 => jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC f σ e x q (idx c.castSucc)) θ (Pi.single 1 1))

/-- The `2 × 2` Jacobian of the normalized projective Segre coordinates `θ ↦ (ℓ_{i₁}/ℓ_{i₀},
ℓ_{i₂}/ℓ_{i₀})` over `A_N`. -/
private def prop52SegreJacobian2 {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (x : MPt) (θ : K5Dir) : Matrix (Fin 2) (Fin 2) (JetAlgebra N) :=
  Matrix.of fun r c =>
    jetTrunc N (fun e =>
      fderiv ℂ (fun q => prop52SegreAffineC f σ e x q r) θ (Pi.single c 1))

/-- The `A_N`-valued inverse auxiliary conformal metric `G_N(x) = j_ε^N(g_aux(ε, x)⁻¹)`. -/
private def prop52InverseMetricJet {N : ℕ} (f : SpatialFiniteScalarFamily N) (x : MPt) :
    Matrix Index Index (JetAlgebra N) :=
  fun a b => jetTrunc N (fun e => (trialMetricOfGraph (prop52NorthLift f) e x)⁻¹ a b)

/-- The incidence projection `q_σ : F → Z` sending `(x, θ)` to the 1-jet `j¹ f_σ(x, ·)(θ)`. -/
private def prop52IncidenceMap {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (e : ℂ) (p : MPt × K5Dir) : P9Pt :=
  k5Jet1 (fun q => jetLift N (f σ.swap p.1 q) e) p.2

/-- The contact two-form `dα = dϱ ∧ dw¹ + ds ∧ dζ` on `Z = ℂ⁵`. -/
private def prop52ContactDAlpha (U W : P9Pt) : ℂ :=
  U 2 * W 1 - U 1 * W 2 + U 3 * W 4 - U 4 * W 3

/-- The `A_N`-valued contact two-form `dα` on `A_N⁵`. -/
private def prop52ContactDAlphaJet {N : ℕ} (U W : Fin 5 → JetAlgebra N) : JetAlgebra N :=
  U 2 * W 1 - U 1 * W 2 + U 3 * W 4 - U 4 * W 3

/-- The canonical symplectic two-form `dϑ = dp_a ∧ dx^a` on `T^* M`. -/
private def prop52SymplecticDTheta (U W : MPt × MPt) : ℂ :=
  ∑ a : Index, (U.2 a * W.1 a - W.2 a * U.1 a)

/-- The `A_N`-valued canonical symplectic two-form `dϑ`. -/
private def prop52SymplecticDThetaJet {N : ℕ}
    (U W : (Index → JetAlgebra N) × (Index → JetAlgebra N)) : JetAlgebra N :=
  ∑ a : Index, (U.2 a * W.1 a - W.2 a * U.1 a)

/-- The differential `dι̃_σ(Y)` of the nonprojective covector lift `ι̃_σ(x, θ) = (x, ℓ_σ(x, θ))`. -/
private def prop52CovectorLiftDiff {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    (e : ℂ) (x : MPt) (θ : K5Dir) (Y : MPt × K5Dir) : MPt × MPt :=
  (Y.1, fun a => fderiv ℂ (fun p : MPt × K5Dir => prop52SkyCovectorC f σ e p.1 p.2 a) (x, θ) Y)

/-- Unit criterion in the local ring `A_N`: nonzero residue implies unit. -/
private theorem prop52_isUnit_of_residue_ne_zero {N : ℕ} (u : JetAlgebra N) (h : residue N u ≠ 0) :
    IsUnit u := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N), ← residue_kernel]
  exact h

/-- `prop52ChartSpinIndex σ` is a bijection `Fin 4 ≃ Index`. -/
private def prop52ChartSpinEquiv (σ : P1P1Chart) : Fin 4 ≃ Index where
  toFun := prop52ChartSpinIndex σ
  invFun a :=
    if a = (p1Hat σ.1, p1Hat σ.2) then 0
    else if a = (p1Other σ.1, p1Hat σ.2) then 1
    else if a = (p1Hat σ.1, p1Other σ.2) then 2
    else 3
  left_inv k := by
    rcases σ with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> fin_cases k <;> decide
  right_inv a := by
    rcases σ with ⟨s1, s2⟩
    rcases a with ⟨a1, a2⟩
    cases s1 <;> cases s2 <;> fin_cases a1 <;> fin_cases a2 <;> decide

/-- Flat metric entries in chart-ordered spin indices: only `(0,3)` and `(1,2)` are nonzero,
with values `±1` and `∓1`. -/
private theorem prop52_metric_chartSpinIndex (σ : P1P1Chart) (k l : Fin 4) :
    FixedTangent.metric (prop52ChartSpinIndex σ k) (prop52ChartSpinIndex σ l) =
      let s : ℂ := if σ.1 = σ.2 then 1 else -1
      if (k = 0 ∧ l = 3) ∨ (k = 3 ∧ l = 0) then s
      else if (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) then -s
      else 0 := by
  rcases σ with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> fin_cases k <;> fin_cases l <;>
    norm_num [prop52ChartSpinIndex, p1Hat, p1Other, FixedTangent.metric, FixedTangent.epsilonLower]

/-- Abstract polarized type `(Q, 𝒪(1,1))` cohomology vanishing (manuscript L812–813):
`H¹(Q, 𝒪(2,0)) = H¹(Q, 𝒪(0,2)) = H¹(Q, 𝒪_Q) = H¹(Q, 𝒪(1,1)) = 0`. -/
private theorem prop52_polarized_type_H1_vanish [SegreEmbHyp T_p1p1_cech_H1_vanish] (R R' : ℝ) (hR' : 1 < R') (hRR' : R' < R) :
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 2 0 R c → IsP1P1Coboundary1 2 0 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 0 2 R c → IsP1P1Coboundary1 0 2 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 0 0 R c → IsP1P1Coboundary1 0 0 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 1 1 R c → IsP1P1Coboundary1 1 1 R' c) :=
  ⟨fun c hc hcoc => C_p1p1_cech_H1_vanish 2 0 R R' c (by omega) (by omega) hR' hRR' hc hcoc,
   fun c hc hcoc => C_p1p1_cech_H1_vanish 0 2 R R' c (by omega) (by omega) hR' hRR' hc hcoc,
   fun c hc hcoc => C_p1p1_cech_H1_vanish 0 0 R R' c (by omega) (by omega) hR' hRR' hc hcoc,
   fun c hc hcoc => C_p1p1_cech_H1_vanish 1 1 R R' c (by omega) (by omega) hR' hRR' hc hcoc⟩

private theorem p52_flatScalar_chart_deriv (σ : P1P1Chart) (x : MPt) (θ : K5Dir) (k : Fin 4) :
    fderiv ℂ (fun y : MPt => sourceFlatScalar σ.swap y θ) x
        (Pi.single (prop52ChartSpinIndex σ k) 1) =
      ![1, θ 0, θ 1, θ 0 * θ 1] k := by
  let i := prop52ChartSpinIndex σ
  let L : MPt →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (i 0) +
      θ 0 • ContinuousLinearMap.proj (i 1) +
      θ 1 • ContinuousLinearMap.proj (i 2) +
      (θ 0 * θ 1) • ContinuousLinearMap.proj (i 3)
  have hEq : (fun y : MPt => sourceFlatScalar σ.swap y θ) = L := by
    funext y
    simp [L, i, prop52ChartSpinIndex, sourceFlatScalar]
  rw [hEq, L.hasFDerivAt.fderiv]
  rcases σ with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> fin_cases k <;>
    simp [L, i, prop52ChartSpinIndex, p1Hat, p1Other]

/-- At `ε = 0`, the spatial covector `ℓ_σ(0, x, θ)` in chart-ordered indices equals
`(1, ϱ, ζ, ϱζ)`. -/
private theorem prop52_covector_at_zero [SegreEmbHyp T_5_moser_flat_reference_cover_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] {N : ℕ} (C : GenerationStage N)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
    (x : MPt) (hx : x ∈ ball (0 : MPt) rep.baseRadius)
    (θ : K5Dir) (hθ : θ ∈ finiteScalarDirectionDomain rep.directionRadius) (k : Fin 4) :
    prop52SkyCovectorC rep.scalar σ 0 x θ (prop52ChartSpinIndex σ k) =
      ![1, θ 0, θ 1, θ 0 * θ 1] k := by
  have hEv : (fun y => jetLift N (rep.scalar σ.swap y θ) 0) =ᶠ[𝓝 x]
      fun y => sourceFlatScalar σ.swap y θ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [C_5_moser_stage_moving_point_v1.1]
    exact C_5_moser_flat_reference_cover_v1.2.2.2.2.1 C (fun i => rep.scalar i y) y
      rep.directionRadius rep.wide flat (rep.joint.normalized y hy) σ.swap θ hθ
  have hDer := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single (prop52ChartSpinIndex σ k) 1))
    (hEv.fderiv_eq (𝕜 := ℂ))
  exact hDer.trans (p52_flatScalar_chart_deriv σ x θ k)

/-- Joint analyticity of `F_σ(ε, x, θ) = jetLift N (rep.scalar σ.swap x θ) ε` at `(0, x, θ)`. -/
private theorem prop52_skyLift_analyticAt [SegreEmbHyp T_5_moser_actual_stage_rows_v1] {N : ℕ} (P : GenerationPresentation)
    (C : GenerationStage N) (good : IsFiniteContactStage C)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (logs : ∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (points : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
    (x : MPt) (hx : x ∈ ball (0 : MPt) rep.baseRadius)
    (θ : K5Dir) (hθ : θ ∈ finiteScalarDirectionDomain rep.directionRadius) :
    AnalyticAt ℂ (prop52SkyLift rep.scalar σ) (0, x, θ) := by
  let Cg : GenerationStage N := { C with graph := rep.scalar }
  have hNormCg (y : MPt) (hy : y ∈ ball (0 : MPt) rep.baseRadius) :
      IsNormalizedFiniteScalarFamilyOn Cg (fun i => Cg.graph i y) y rep.directionRadius :=
    ⟨(rep.joint.normalized y hy).hol, (rep.joint.normalized y hy).action,
      (rep.joint.normalized y hy).four⟩
  have hRows := C_5_moser_actual_stage_rows_v1 P Cg good rep.directionRadius
    rep.baseRadius rep.wide rep.positive flat logs points
    rep.joint.hol hNormCg rep.graph
  have hmem : (θ 0, θ 1) ∈ p1p1ChartDomain rep.directionRadius :=
    ⟨⟨hθ.1, False.elim⟩, ⟨hθ.2, False.elim⟩⟩
  have hEq : trialDirection (θ 0, θ 1) = θ := by funext j; fin_cases j <;> rfl
  have hR : AnalyticAt ℂ (prop52SkyLift rep.scalar σ) (0, x, trialDirection (θ 0, θ 1)) :=
    hRows.1 x hx σ (θ 0, θ 1) hmem
  rwa [hEq] at hR

/-- Joint analyticity of the spatial covector `(ε, x, θ) ↦ ℓ_σ(ε, x, θ)_a`. -/
private theorem prop52_covector_analyticAt {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    {e₀ : ℂ} {x₀ : MPt} {θ₀ : K5Dir}
    (hF : AnalyticAt ℂ (prop52SkyLift f σ) (e₀, x₀, θ₀)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × (MPt × K5Dir) => prop52SkyCovectorC f σ p.1 p.2.1 p.2.2 a)
      (e₀, x₀, θ₀) := by
  have hEq : (fun p : ℂ × (MPt × K5Dir) => prop52SkyCovectorC f σ p.1 p.2.1 p.2.2 a) =ᶠ[𝓝 (e₀, x₀, θ₀)]
      fun p : ℂ × (MPt × K5Dir) => fderiv ℂ (prop52SkyLift f σ) p (0, (Pi.single a 1, 0)) := by
    filter_upwards [hF.eventually_analyticAt] with p hp
    have hpath : HasFDerivAt (fun y : MPt => (p.1, y, p.2.2))
        ((0 : MPt →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir))) p.2.1 :=
      (hasFDerivAt_const p.1 p.2.1).prodMk ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
    have hd := hp.differentiableAt.hasFDerivAt.comp p.2.1 hpath
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1)) hd.fderiv
  let ev : ((ℂ × (MPt × K5Dir)) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (0, (Pi.single a 1, 0))
  exact ((ev.analyticAt _).comp (f := fderiv ℂ (prop52SkyLift f σ)) hF.fderiv).congr hEq.symm

/-- Complete `H⁰(𝒪(1,1))` system of the four spatial variations `∂_{x^a} f_i` (manuscript L813):
(1) unit four-corner evaluation matrix in the northern chart,
(2) `A_N`-linear independence of the four sections,
(3) `𝒪(1,1)` overlap transport with unit contact multiplier on oriented overlaps,
(4) flat residue equals the standard basis `(1, ϱ, ζ, ϱζ)`. -/
private theorem prop52_complete_O11_system [SegreEmbHyp T_5_jet_coeff_basic] [SegreEmbHyp T_5_moser_actual_stage_rows_v1] [SegreEmbHyp T_5_moser_flat_reference_cover_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] [SegreEmbHyp T_6_jet_trunc_residue] [SegreEmbHyp T_6_jet_trunc_ring_hom] {N : ℕ} (P : GenerationPresentation)
    (C : GenerationStage N) (good : IsFiniteContactStage C)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (logs : ∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (points : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (rep : JointFiniteScalarRepresentative C) (x : MPt) (hx : x ∈ ball (0 : MPt) rep.baseRadius) :
    (∀ a b : Index,
      finiteScalarFourEvaluation
        (fun q => prop52SkyCovectorJet rep.scalar (false, false) x q a) b =
        if b = a then 1 else 0) ∧
    (∀ c : Index → JetAlgebra N,
      (∀ q ∈ finiteScalarDirectionDomain rep.directionRadius,
        ∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x q a = 0) →
      ∀ a : Index, c a = 0) ∧
    (∀ σ τ, P.independent σ.swap τ.swap → ∀ p ∈ p1p1Overlap rep.directionRadius σ τ,
      ∃ (z : P9Pt) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N), (z 2, z 4) = p ∧
        z ∈ k5Overlap σ.swap τ.swap ∧ AnalyticAt ℂ a 0 ∧ a 0 = p1p1Coord σ τ p ∧
        a 0 ∈ p1p1ChartDomain rep.directionRadius ∧
        IsUnit c ∧ residue N c = k5Multiplier σ.swap τ.swap z ∧
        ∀ l : Index,
          jetTrunc N (fun e => prop52SkyCovectorC rep.scalar τ e x ![(a e).1, (a e).2] l) =
            c * prop52SkyCovectorJet rep.scalar σ x ![p.1, p.2] l) ∧
    (∀ σ θ, θ ∈ finiteScalarDirectionDomain rep.directionRadius → ∀ k : Fin 4,
      residue N (prop52SkyCovectorJet rep.scalar σ x θ (prop52ChartSpinIndex σ k)) =
        ![1, θ 0, θ 1, θ 0 * θ 1] k) := by
  have hCorner (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain rep.directionRadius) :
      AnalyticAt ℂ (fun p : ℂ × MPt => prop52NorthLift rep.scalar p.1 p.2 q) (0, x) := by
    have hF := prop52_skyLift_analyticAt P C good flat logs points rep (false, false) x hx q hq
    exact hF.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have hQmem (u v : Bool) : (![(if u then (1 : ℂ) else 0), (if v then (1 : ℂ) else 0)] : K5Dir) ∈
      finiteScalarDirectionDomain rep.directionRadius := by
    cases u <;> cases v <;>
      exact ⟨by simp; linarith [rep.wide], by simp; linarith [rep.wide]⟩
  have hFourLift (e : ℂ) (y : MPt) (hy : y ∈ ball (0 : MPt) rep.baseRadius) (b : Index) :
      generationEvaluation (fun q => jetLift N (rep.scalar (false, false) y q) e) b = y b := by
    have h4 := (rep.joint.normalized y hy).four
    have hb := congrFun h4 b
    have hEv := congrArg (fun u : JetAlgebra N => jetLift N u e) hb
    have hLin (u v : JetAlgebra N) : jetLift N (u + v) e = jetLift N u e + jetLift N v e := by
      simp [jetLift, map_add, Polynomial.eval_add]
    have hSub (u v : JetAlgebra N) : jetLift N (u - v) e = jetLift N u e - jetLift N v e := by
      simp [jetLift, map_sub, Polynomial.eval_sub]
    have hAlg (c : ℂ) : jetLift N (algebraMap ℂ (JetAlgebra N) c) e = c := by
      have poly : coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c) = Polynomial.C c := by
        ext k
        change jetCoeff N (algebraMap ℂ (JetAlgebra N) c) k = _
        rw [(C_5_jet_coeff_basic N).2.2.2.1]
        simp [Polynomial.coeff_C]
      change (coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c)).eval e = c
      rw [poly, Polynomial.eval_C]
    rw [hAlg] at hEv
    rcases b with ⟨b1, b2⟩
    fin_cases b1 <;> fin_cases b2
    · exact hEv
    · change jetLift N (rep.scalar (false, false) y ![0, 1]) e -
        jetLift N (rep.scalar (false, false) y ![0, 0]) e = y (0, 1)
      rw [← hSub]; exact hEv
    · change jetLift N (rep.scalar (false, false) y ![1, 0]) e -
        jetLift N (rep.scalar (false, false) y ![0, 0]) e = y (1, 0)
      rw [← hSub]; exact hEv
    · change jetLift N (rep.scalar (false, false) y ![1, 1]) e -
        jetLift N (rep.scalar (false, false) y ![1, 0]) e -
        jetLift N (rep.scalar (false, false) y ![0, 1]) e +
        jetLift N (rep.scalar (false, false) y ![0, 0]) e = y (1, 1)
      rw [← hSub, ← hSub, ← hLin]; exact hEv
  have hFour : ∀ a b : Index,
      finiteScalarFourEvaluation
        (fun q => prop52SkyCovectorJet rep.scalar (false, false) x q a) b =
        if b = a then 1 else 0 := by
    intro a b
    have hDerCorner (u v : Bool) :
        AnalyticAt ℂ (fun e : ℂ =>
          prop52SkyCovectorC rep.scalar (false, false) e x
            ![(if u then 1 else 0), (if v then 1 else 0)] a) 0 := by
      have hF := prop52_skyLift_analyticAt P C good flat logs points rep (false, false) x hx _
        (hQmem u v)
      exact (prop52_covector_analyticAt rep.scalar (false, false) hF a).comp
        (f := fun e : ℂ => (e, x, ![(if u then 1 else 0), (if v then 1 else 0)]))
        (analyticAt_id.prod analyticAt_const)
    have hSubTrunc {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
        jetTrunc N u - jetTrunc N v = jetTrunc N (fun e => u e - v e) := by
      have h := (C_6_jet_trunc_ring_hom N (fun e => u e - v e) v (hu.fun_sub hv) hv).1
      rw [show (fun e => u e - v e + v e) = u by funext e; exact sub_add_cancel _ _] at h
      exact sub_eq_of_eq_add h
    have hAddTrunc {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
        jetTrunc N u + jetTrunc N v = jetTrunc N (fun e => u e + v e) :=
      ((C_6_jet_trunc_ring_hom N u v hu hv).1).symm
    have hConst (c : ℂ) : jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c :=
      (C_6_jet_trunc_ring_hom N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 c
    have hEvEq (u v : Bool) : ∀ᶠ e in 𝓝 (0 : ℂ),
        DifferentiableAt ℂ (fun y => jetLift N (rep.scalar (false, false) y
          ![(if u then 1 else 0), (if v then 1 else 0)]) e) x := by
      have hA := hCorner ![(if u then 1 else 0), (if v then 1 else 0)] (hQmem u v)
      have hPath : Tendsto (fun e : ℂ => (e, x)) (𝓝 0) (𝓝 (0, x)) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto
      filter_upwards [hPath.eventually hA.eventually_analyticAt] with e he
      exact (he.comp (f := fun y : MPt => (e, y))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hPointwise : ∀ᶠ e in 𝓝 (0 : ℂ),
        generationEvaluation (fun q => prop52SkyCovectorC rep.scalar (false, false) e x q a) b =
          if b = a then 1 else 0 := by
      filter_upwards [hEvEq false false, hEvEq true false, hEvEq false true, hEvEq true true] with
        e h00 h10 h01 h11
      have hId : (fun y => generationEvaluation
            (fun q => jetLift N (rep.scalar (false, false) y q) e) b) =ᶠ[𝓝 x]
          fun y => y b := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact hFourLift e y hy b
      have hFderiv := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1)) (hId.fderiv_eq (𝕜 := ℂ))
      have hRhs : fderiv ℂ (fun y : MPt => y b) x (Pi.single a 1) = if b = a then 1 else 0 := by
        have hp : HasFDerivAt (fun y : MPt => y b) (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ) x :=
          (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).hasFDerivAt
        rw [hp.fderiv]
        simp [Pi.single_apply, eq_comm]
      rw [hRhs] at hFderiv
      rw [← hFderiv]
      simp only [Bool.false_eq_true, ↓reduceIte] at h00 h10 h01 h11
      rcases b with ⟨b1, b2⟩
      fin_cases b1 <;> fin_cases b2
      · rfl
      · exact (congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1))
          (h01.hasFDerivAt.fun_sub h00.hasFDerivAt).fderiv).symm
      · exact (congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1))
          (h10.hasFDerivAt.fun_sub h00.hasFDerivAt).fderiv).symm
      · exact (congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1))
          (((h11.hasFDerivAt.fun_sub h10.hasFDerivAt).fun_sub h01.hasFDerivAt).fun_add
            h00.hasFDerivAt).fderiv).symm
    have hTruncCongr {u v : ℂ → ℂ} (h : u =ᶠ[𝓝 0] v) : jetTrunc N u = jetTrunc N v := by
      unfold jetTrunc jetTruncPoly
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]
    have h00A := hDerCorner false false
    have h10A := hDerCorner true false
    have h01A := hDerCorner false true
    have h11A := hDerCorner true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00A h10A h01A h11A
    have hLHS : finiteScalarFourEvaluation
        (fun q => prop52SkyCovectorJet rep.scalar (false, false) x q a) b =
        jetTrunc N (fun e => generationEvaluation
          (fun q => prop52SkyCovectorC rep.scalar (false, false) e x q a) b) := by
      rcases b with ⟨b1, b2⟩
      fin_cases b1 <;> fin_cases b2
      · rfl
      · exact hSubTrunc h01A h00A
      · exact hSubTrunc h10A h00A
      · change jetTrunc N (fun e => prop52SkyCovectorC rep.scalar (false, false) e x ![1, 1] a) -
            jetTrunc N (fun e => prop52SkyCovectorC rep.scalar (false, false) e x ![1, 0] a) -
            jetTrunc N (fun e => prop52SkyCovectorC rep.scalar (false, false) e x ![0, 1] a) +
            jetTrunc N (fun e => prop52SkyCovectorC rep.scalar (false, false) e x ![0, 0] a) =
          jetTrunc N (fun e => prop52SkyCovectorC rep.scalar (false, false) e x ![1, 1] a -
            prop52SkyCovectorC rep.scalar (false, false) e x ![1, 0] a -
            prop52SkyCovectorC rep.scalar (false, false) e x ![0, 1] a +
            prop52SkyCovectorC rep.scalar (false, false) e x ![0, 0] a)
        rw [hSubTrunc h11A h10A, hSubTrunc (h11A.fun_sub h10A) h01A,
          hAddTrunc ((h11A.fun_sub h10A).fun_sub h01A) h00A]
    rw [hLHS, hTruncCongr hPointwise, hConst]
    by_cases hba : b = a
    · simp [hba]
    · simp [hba]
  refine ⟨hFour, ?_, ?_, ?_⟩
  · intro c hc b
    have hSumEval : finiteScalarFourEvaluation
        (fun q => ∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x q a) b =
        ∑ a : Index, c a * finiteScalarFourEvaluation
          (fun q => prop52SkyCovectorJet rep.scalar (false, false) x q a) b := by
      rcases b with ⟨b1, b2⟩
      fin_cases b1 <;> fin_cases b2
      · rfl
      · change (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![0, 1] a) -
            (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a) =
          ∑ a : Index, c a * (prop52SkyCovectorJet rep.scalar (false, false) x ![0, 1] a -
            prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a)
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      · change (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![1, 0] a) -
            (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a) =
          ∑ a : Index, c a * (prop52SkyCovectorJet rep.scalar (false, false) x ![1, 0] a -
            prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a)
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      · change (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![1, 1] a) -
            (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![1, 0] a) -
            (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![0, 1] a) +
            (∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a) =
          ∑ a : Index, c a * (prop52SkyCovectorJet rep.scalar (false, false) x ![1, 1] a -
            prop52SkyCovectorJet rep.scalar (false, false) x ![1, 0] a -
            prop52SkyCovectorJet rep.scalar (false, false) x ![0, 1] a +
            prop52SkyCovectorJet rep.scalar (false, false) x ![0, 0] a)
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hZero : finiteScalarFourEvaluation
        (fun q => ∑ a : Index, c a * prop52SkyCovectorJet rep.scalar (false, false) x q a) b = 0 := by
      have h00 := hc ![0, 0] (by simpa using hQmem false false)
      have h10 := hc ![1, 0] (by simpa using hQmem true false)
      have h01 := hc ![0, 1] (by simpa using hQmem false true)
      have h11 := hc ![1, 1] (by simpa using hQmem true true)
      rcases b with ⟨b1, b2⟩
      fin_cases b1 <;> fin_cases b2
      · exact h00
      · change _ - _ = 0; dsimp only; rw [h01, h00, sub_self]
      · change _ - _ = 0; dsimp only; rw [h10, h00, sub_self]
      · change _ - _ - _ + _ = 0; dsimp only; rw [h11, h10, h01, h00]; ring
    rw [hZero] at hSumEval
    simp_rw [hFour] at hSumEval
    simpa using hSumEval.symm
  · let Cg : GenerationStage N := { C with graph := rep.scalar }
    have hNormCg (y : MPt) (hy : y ∈ ball (0 : MPt) rep.baseRadius) :
        IsNormalizedFiniteScalarFamilyOn Cg (fun i => Cg.graph i y) y rep.directionRadius :=
      ⟨(rep.joint.normalized y hy).hol, (rep.joint.normalized y hy).action,
        (rep.joint.normalized y hy).four⟩
    have hRows := C_5_moser_actual_stage_rows_v1 P Cg good rep.directionRadius
      rep.baseRadius rep.wide rep.positive flat logs points
      rep.joint.hol hNormCg rep.graph
    intro σ τ hInd p hp
    obtain ⟨z, a, c, hz24, hzOv, haA, ha0, haDom, hcRes, hcEq⟩ := hRows.2.2 x hx σ τ hInd p hp
    have hcNe : k5Multiplier σ.swap τ.swap z ≠ 0 := by
      unfold k5Multiplier
      apply mul_ne_zero
      · by_cases h1 : σ.swap.1 = τ.swap.1
        · rw [ite_eq_left h1]; exact one_ne_zero
        · rw [ite_eq_right h1]; exact inv_ne_zero (hzOv.1 h1)
      · by_cases h2 : σ.swap.2 = τ.swap.2
        · rw [ite_eq_left h2]; exact one_ne_zero
        · rw [ite_eq_right h2]; exact inv_ne_zero (hzOv.2 h2)
    refine ⟨z, a, c, hz24, hzOv, haA, ha0, haDom,
      prop52_isUnit_of_residue_ne_zero c (hcRes.symm ▸ hcNe), hcRes, hcEq⟩
  · intro σ θ hθ k
    exact (C_6_jet_trunc_residue N _).trans (prop52_covector_at_zero C flat rep σ x hx θ hθ k)

/-- Legendrian contact pullback `q^* α = ℓ_f ∘ dp` and symplectic two-form identity
`q^* dα = ι̃^* dϑ` (manuscript L827–829, L838–841). -/
private theorem prop52_legendrian_contact_pullback {N : ℕ} (f : SpatialFiniteScalarFamily N)
    (σ : P1P1Chart) (e : ℂ) (x : MPt) (θ : K5Dir)
    (hF : AnalyticAt ℂ (fun p : MPt × K5Dir => jetLift N (f σ.swap p.1 p.2) e) (x, θ)) :
    (∀ Y : MPt × K5Dir,
      k5Alpha (prop52IncidenceMap f σ e (x, θ))
        (fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y) =
        ∑ a : Index, prop52SkyCovectorC f σ e x θ a * Y.1 a) ∧
    (∀ Y₁ Y₂ : MPt × K5Dir,
      prop52ContactDAlpha
        (fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y₁)
        (fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y₂) =
        prop52SymplecticDTheta
          (prop52CovectorLiftDiff f σ e x θ Y₁)
          (prop52CovectorLiftDiff f σ e x θ Y₂)) := by
  let g : MPt × K5Dir → ℂ := fun p => jetLift N (f σ.swap p.1 p.2) e
  let g0 : MPt × K5Dir → ℂ := fun p => fderiv ℂ (fun q => g (p.1, q)) p.2 (Pi.single 0 1)
  let g1 : MPt × K5Dir → ℂ := fun p => fderiv ℂ (fun q => g (p.1, q)) p.2 (Pi.single 1 1)
  have hDirEq (j : Fin 2) : (fun p : MPt × K5Dir => fderiv ℂ (fun q => g (p.1, q)) p.2 (Pi.single j 1)) =ᶠ[𝓝 (x, θ)]
      DirectionalDerivatives.directional (0, Pi.single j 1) g := by
    filter_upwards [hF.eventually_analyticAt] with p hp
    have hpath : HasFDerivAt (fun q : K5Dir => (p.1, q))
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single j 1))
      (hp.differentiableAt.hasFDerivAt.comp p.2 hpath).fderiv
  have hSpatEq (a : Index) : (fun p : MPt × K5Dir => prop52SkyCovectorC f σ e p.1 p.2 a) =ᶠ[𝓝 (x, θ)]
      DirectionalDerivatives.directional (Pi.single a 1, 0) g := by
    filter_upwards [hF.eventually_analyticAt] with p hp
    have hpath : HasFDerivAt (fun y : MPt => (y, p.2))
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1))
      (hp.differentiableAt.hasFDerivAt.comp p.1 hpath).fderiv
  have hg0A : AnalyticAt ℂ g0 (x, θ) :=
    (DirectionalDerivatives.analyticAt_directional hF (0, Pi.single 0 1)).congr (hDirEq 0).symm
  have hg1A : AnalyticAt ℂ g1 (x, θ) :=
    (DirectionalDerivatives.analyticAt_directional hF (0, Pi.single 1 1)).congr (hDirEq 1).symm
  have hq0D : HasFDerivAt (fun p : MPt × K5Dir => p.2 0)
      ((ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ MPt K5Dir)) (x, θ) :=
    ((ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ MPt K5Dir)).hasFDerivAt
  have hq1D : HasFDerivAt (fun p : MPt × K5Dir => p.2 1)
      ((ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ MPt K5Dir)) (x, θ) :=
    ((ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ MPt K5Dir)).hasFDerivAt
  have hComp (m : Fin 5) : DifferentiableAt ℂ (fun p => prop52IncidenceMap f σ e p m) (x, θ) := by
    fin_cases m
    · exact hF.differentiableAt.sub (hq0D.differentiableAt.mul hg0A.differentiableAt)
    · exact hg0A.differentiableAt
    · exact hq0D.differentiableAt
    · exact hg1A.differentiableAt.neg
    · exact hq1D.differentiableAt
  have hIncD : DifferentiableAt ℂ (prop52IncidenceMap f σ e) (x, θ) :=
    differentiableAt_pi.mpr hComp
  have hIncComp (Y : MPt × K5Dir) (m : Fin 5) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y m =
        fderiv ℂ (fun p => prop52IncidenceMap f σ e p m) (x, θ) Y := by
    have hd := ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).hasFDerivAt).comp (x, θ) hIncD.hasFDerivAt
    exact (congrArg (fun L : (MPt × K5Dir) →L[ℂ] ℂ => L Y) hd.fderiv).symm
  have hV0 (Y : MPt × K5Dir) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y 0 =
        fderiv ℂ g (x, θ) Y - (Y.2 0 * g0 (x, θ) + θ 0 * fderiv ℂ g0 (x, θ) Y) := by
    rw [hIncComp Y 0]
    change fderiv ℂ (fun p : MPt × K5Dir => g p - p.2 0 * g0 p) (x, θ) Y = _
    have hd := hF.differentiableAt.hasFDerivAt.fun_sub (hq0D.fun_mul hg0A.differentiableAt.hasFDerivAt)
    have he := congrArg (fun L : (MPt × K5Dir) →L[ℂ] ℂ => L Y) hd.fderiv
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul] at he
    linear_combination he
  have hV1 (Y : MPt × K5Dir) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y 1 = fderiv ℂ g0 (x, θ) Y :=
    hIncComp Y 1
  have hV2 (Y : MPt × K5Dir) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y 2 = Y.2 0 := by
    rw [hIncComp Y 2]
    change fderiv ℂ (fun p : MPt × K5Dir => p.2 0) (x, θ) Y = Y.2 0
    rw [hq0D.fderiv]; rfl
  have hV3 (Y : MPt × K5Dir) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y 3 = -fderiv ℂ g1 (x, θ) Y := by
    rw [hIncComp Y 3]
    exact congrArg (fun L : (MPt × K5Dir) →L[ℂ] ℂ => L Y) hg1A.differentiableAt.hasFDerivAt.neg.fderiv
  have hV4 (Y : MPt × K5Dir) :
      fderiv ℂ (prop52IncidenceMap f σ e) (x, θ) Y 4 = Y.2 1 := by
    rw [hIncComp Y 4]
    change fderiv ℂ (fun p : MPt × K5Dir => p.2 1) (x, θ) Y = Y.2 1
    rw [hq1D.fderiv]; rfl
  have hDecomp (L : (MPt × K5Dir) →L[ℂ] ℂ) (Y : MPt × K5Dir) :
      L Y = (∑ a : Index, L (Pi.single a 1, 0) * Y.1 a) +
        L (0, Pi.single 0 1) * Y.2 0 + L (0, Pi.single 1 1) * Y.2 1 := by
    have hY : Y = (∑ a : Index, Y.1 a • ((Pi.single a 1, 0) : MPt × K5Dir)) +
        Y.2 0 • ((0, Pi.single 0 1) : MPt × K5Dir) +
        Y.2 1 • ((0, Pi.single 1 1) : MPt × K5Dir) := by
      ext1
      · funext b
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · funext j
        fin_cases j <;> simp [Prod.snd_sum]
    conv_lhs => rw [hY]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    have hComm : (∑ a : Index, Y.1 a * L (Pi.single a 1, 0)) =
        ∑ a : Index, L (Pi.single a 1, 0) * Y.1 a :=
      Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    rw [hComm]
    ring
  constructor
  · intro Y
    unfold k5Alpha
    rw [hV0 Y, hV1 Y, hV4 Y]
    change (fderiv ℂ g (x, θ) Y - (Y.2 0 * g0 (x, θ) + θ 0 * fderiv ℂ g0 (x, θ) Y)) +
      θ 0 * fderiv ℂ g0 (x, θ) Y + (-g1 (x, θ)) * Y.2 1 = _
    rw [hDecomp (fderiv ℂ g (x, θ)) Y]
    have h0 : fderiv ℂ g (x, θ) (0, Pi.single 0 1) = g0 (x, θ) := (hDirEq 0).self_of_nhds.symm
    have h1 : fderiv ℂ g (x, θ) (0, Pi.single 1 1) = g1 (x, θ) := (hDirEq 1).self_of_nhds.symm
    have hS (a : Index) : fderiv ℂ g (x, θ) (Pi.single a 1, 0) = prop52SkyCovectorC f σ e x θ a :=
      (hSpatEq a).self_of_nhds.symm
    simp_rw [h0, h1, hS]
    ring
  · intro Y₁ Y₂
    unfold prop52ContactDAlpha prop52SymplecticDTheta prop52CovectorLiftDiff
    rw [hV1 Y₁, hV2 Y₁, hV3 Y₁, hV4 Y₁, hV1 Y₂, hV2 Y₂, hV3 Y₂, hV4 Y₂]
    dsimp only
    have hEq0 : fderiv ℂ g0 (x, θ) = fderiv ℂ (DirectionalDerivatives.directional (0, Pi.single 0 1) g) (x, θ) :=
      (hDirEq 0).fderiv_eq (𝕜 := ℂ)
    have hEq1 : fderiv ℂ g1 (x, θ) = fderiv ℂ (DirectionalDerivatives.directional (0, Pi.single 1 1) g) (x, θ) :=
      (hDirEq 1).fderiv_eq (𝕜 := ℂ)
    have hEqS (a : Index) :
        fderiv ℂ (fun p : MPt × K5Dir => prop52SkyCovectorC f σ e p.1 p.2 a) (x, θ) =
          fderiv ℂ (DirectionalDerivatives.directional (Pi.single a 1, 0) g) (x, θ) :=
      (hSpatEq a).fderiv_eq (𝕜 := ℂ)
    rw [hEq0, hEq1]
    simp_rw [hEqS]
    let D0 := fderiv ℂ (DirectionalDerivatives.directional (0, Pi.single 0 1) g) (x, θ)
    let D1 := fderiv ℂ (DirectionalDerivatives.directional (0, Pi.single 1 1) g) (x, θ)
    let DS := fun a : Index => fderiv ℂ (DirectionalDerivatives.directional (Pi.single a 1, 0) g) (x, θ)
    have hComm01 : D0 (0, Pi.single 1 1) = D1 (0, Pi.single 0 1) :=
      DirectionalDerivatives.directional_commute hF (0, Pi.single 1 1) (0, Pi.single 0 1)
    have hCommS0 (a : Index) : D0 (Pi.single a 1, 0) = DS a (0, Pi.single 0 1) :=
      DirectionalDerivatives.directional_commute hF (Pi.single a 1, 0) (0, Pi.single 0 1)
    have hCommS1 (a : Index) : D1 (Pi.single a 1, 0) = DS a (0, Pi.single 1 1) :=
      DirectionalDerivatives.directional_commute hF (Pi.single a 1, 0) (0, Pi.single 1 1)
    have hCommSS (a b : Index) : DS a (Pi.single b 1, 0) = DS b (Pi.single a 1, 0) :=
      DirectionalDerivatives.directional_commute hF (Pi.single b 1, 0) (Pi.single a 1, 0)
    have hLHS :
        Y₁.2 0 * D0 Y₂ - D0 Y₁ * Y₂.2 0 + (-D1 Y₁) * Y₂.2 1 - Y₁.2 1 * (-D1 Y₂) =
        ∑ a : Index,
          ((DS a (0, Pi.single 0 1) * Y₁.2 0 + DS a (0, Pi.single 1 1) * Y₁.2 1) * Y₂.1 a -
           (DS a (0, Pi.single 0 1) * Y₂.2 0 + DS a (0, Pi.single 1 1) * Y₂.2 1) * Y₁.1 a) := by
      rw [hDecomp D0 Y₂, hDecomp D0 Y₁, hDecomp D1 Y₁, hDecomp D1 Y₂]
      simp_rw [hComm01, hCommS0, hCommS1]
      have h1 : Y₁.2 0 * (∑ a : Index, DS a (0, Pi.single 0 1) * Y₂.1 a) =
          ∑ a : Index, DS a (0, Pi.single 0 1) * Y₁.2 0 * Y₂.1 a := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      have h2 : (∑ a : Index, DS a (0, Pi.single 0 1) * Y₁.1 a) * Y₂.2 0 =
          ∑ a : Index, DS a (0, Pi.single 0 1) * Y₂.2 0 * Y₁.1 a := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      have h3 : (∑ a : Index, DS a (0, Pi.single 1 1) * Y₁.1 a) * Y₂.2 1 =
          ∑ a : Index, DS a (0, Pi.single 1 1) * Y₂.2 1 * Y₁.1 a := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      have h4 : Y₁.2 1 * (∑ a : Index, DS a (0, Pi.single 1 1) * Y₂.1 a) =
          ∑ a : Index, DS a (0, Pi.single 1 1) * Y₁.2 1 * Y₂.1 a := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      have hGoal : (∑ a : Index,
            ((DS a (0, Pi.single 0 1) * Y₁.2 0 + DS a (0, Pi.single 1 1) * Y₁.2 1) * Y₂.1 a -
             (DS a (0, Pi.single 0 1) * Y₂.2 0 + DS a (0, Pi.single 1 1) * Y₂.2 1) * Y₁.1 a)) =
          (∑ a : Index, DS a (0, Pi.single 0 1) * Y₁.2 0 * Y₂.1 a) -
          (∑ a : Index, DS a (0, Pi.single 0 1) * Y₂.2 0 * Y₁.1 a) -
          (∑ a : Index, DS a (0, Pi.single 1 1) * Y₂.2 1 * Y₁.1 a) +
          (∑ a : Index, DS a (0, Pi.single 1 1) * Y₁.2 1 * Y₂.1 a) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hGoal, ← h1, ← h2, ← h3, ← h4]
      ring
    have hAnti :
        ∑ a : Index, ((∑ b : Index, DS a (Pi.single b 1, 0) * Y₁.1 b) * Y₂.1 a -
          (∑ b : Index, DS a (Pi.single b 1, 0) * Y₂.1 b) * Y₁.1 a) = 0 := by
      rw [Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hCommSS b a]
      ring
    have hRHS :
        ∑ a : Index, (DS a Y₁ * Y₂.1 a - DS a Y₂ * Y₁.1 a) =
        ∑ a : Index,
          ((DS a (0, Pi.single 0 1) * Y₁.2 0 + DS a (0, Pi.single 1 1) * Y₁.2 1) * Y₂.1 a -
           (DS a (0, Pi.single 0 1) * Y₂.2 0 + DS a (0, Pi.single 1 1) * Y₂.2 1) * Y₁.1 a) := by
      have hSplit :
          (∑ a : Index, (DS a Y₁ * Y₂.1 a - DS a Y₂ * Y₁.1 a)) -
          (∑ a : Index,
            ((DS a (0, Pi.single 0 1) * Y₁.2 0 + DS a (0, Pi.single 1 1) * Y₁.2 1) * Y₂.1 a -
             (DS a (0, Pi.single 0 1) * Y₂.2 0 + DS a (0, Pi.single 1 1) * Y₂.2 1) * Y₁.1 a)) =
          ∑ a : Index, ((∑ b : Index, DS a (Pi.single b 1, 0) * Y₁.1 b) * Y₂.1 a -
            (∑ b : Index, DS a (Pi.single b 1, 0) * Y₂.1 b) * Y₁.1 a) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [hDecomp (DS a) Y₁, hDecomp (DS a) Y₂]
        ring
      exact sub_eq_zero.mp (hSplit.trans hAnti)
    exact hLHS.trans hRHS.symm

/-- Unit coordinate minors over `A_N` (manuscript L838): both the `3 × 3` Segre minor
`prop52SegreMinor3` and the `2 × 2` projective Jacobian `prop52SegreJacobian2` have residue
determinant `1` and hence are units in `A_N`. -/
private theorem prop52_segre_unit_minors [SegreEmbHyp T_5_moser_flat_reference_cover_v1] [SegreEmbHyp T_5_moser_scalar_residue_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] [SegreEmbHyp T_6_jet_trunc_residue] {N : ℕ} (C : GenerationStage N)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
    (x : MPt) (hx : x ∈ ball (0 : MPt) rep.baseRadius)
    (θ : K5Dir) (hθ : θ ∈ finiteScalarDirectionDomain rep.directionRadius) :
    IsUnit (prop52SkyCovectorJet rep.scalar σ x θ (prop52ChartSpinIndex σ 0)) ∧
    IsUnit (prop52SegreMinor3 rep.scalar σ x θ).det ∧
    IsUnit (prop52SegreJacobian2 rep.scalar σ x θ).det := by
  have hOp := C_5_moser_scalar_residue_v1.1 rep.directionRadius
  have hCovEv (k : Fin 4) :
      (fun q => prop52SkyCovectorC rep.scalar σ 0 x q (prop52ChartSpinIndex σ k)) =ᶠ[𝓝 θ]
        fun q => ![1, q 0, q 1, q 0 * q 1] k := by
    filter_upwards [hOp.mem_nhds hθ] with q hq
    exact prop52_covector_at_zero C flat rep σ x hx q hq k
  have hCov0 : residue N (prop52SkyCovectorJet rep.scalar σ x θ (prop52ChartSpinIndex σ 0)) = 1 :=
    (C_6_jet_trunc_residue N _).trans (prop52_covector_at_zero C flat rep σ x hx θ hθ 0)
  have hMinorRes : (residue N).toRingHom.mapMatrix (prop52SegreMinor3 rep.scalar σ x θ) =
      !![1, θ 0, θ 1; 0, 1, 0; 0, 0, 1] := by
    ext r c
    change residue N (prop52SegreMinor3 rep.scalar σ x θ r c) = _
    fin_cases r <;> fin_cases c
    · exact hCov0
    · exact (C_6_jet_trunc_residue N _).trans (prop52_covector_at_zero C flat rep σ x hx θ hθ 1)
    · exact (C_6_jet_trunc_residue N _).trans (prop52_covector_at_zero C flat rep σ x hx θ hθ 2)
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 0)) θ (Pi.single 0 1))) = 0
      rw [C_6_jet_trunc_residue, (hCovEv 0).fderiv_eq (𝕜 := ℂ)]
      exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single 0 1)) (hasFDerivAt_const (1 : ℂ) θ).fderiv
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 1)) θ (Pi.single 0 1))) = 1
      rw [C_6_jet_trunc_residue, (hCovEv 1).fderiv_eq (𝕜 := ℂ)]
      have hd : HasFDerivAt (fun q : K5Dir => q 0) (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ) θ :=
        (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).hasFDerivAt
      change fderiv ℂ (fun q : K5Dir => q 0) θ (Pi.single 0 1) = 1
      rw [hd.fderiv]; simp
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 2)) θ (Pi.single 0 1))) = 0
      rw [C_6_jet_trunc_residue, (hCovEv 2).fderiv_eq (𝕜 := ℂ)]
      have hd : HasFDerivAt (fun q : K5Dir => q 1) (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ) θ :=
        (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).hasFDerivAt
      change fderiv ℂ (fun q : K5Dir => q 1) θ (Pi.single 0 1) = 0
      rw [hd.fderiv]; simp
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 0)) θ (Pi.single 1 1))) = 0
      rw [C_6_jet_trunc_residue, (hCovEv 0).fderiv_eq (𝕜 := ℂ)]
      exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single 1 1)) (hasFDerivAt_const (1 : ℂ) θ).fderiv
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 1)) θ (Pi.single 1 1))) = 0
      rw [C_6_jet_trunc_residue, (hCovEv 1).fderiv_eq (𝕜 := ℂ)]
      have hd : HasFDerivAt (fun q : K5Dir => q 0) (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ) θ :=
        (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).hasFDerivAt
      change fderiv ℂ (fun q : K5Dir => q 0) θ (Pi.single 1 1) = 0
      rw [hd.fderiv]; simp
    · change residue N (jetTrunc N (fun e =>
        fderiv ℂ (fun q => prop52SkyCovectorC rep.scalar σ e x q (prop52ChartSpinIndex σ 2)) θ (Pi.single 1 1))) = 1
      rw [C_6_jet_trunc_residue, (hCovEv 2).fderiv_eq (𝕜 := ℂ)]
      have hd : HasFDerivAt (fun q : K5Dir => q 1) (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ) θ :=
        (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).hasFDerivAt
      change fderiv ℂ (fun q : K5Dir => q 1) θ (Pi.single 1 1) = 1
      rw [hd.fderiv]; simp
  have hAffEv (r : Fin 2) :
      (fun q => prop52SegreAffineC rep.scalar σ 0 x q r) =ᶠ[𝓝 θ] fun q => q r := by
    filter_upwards [hOp.mem_nhds hθ] with q hq
    unfold prop52SegreAffineC
    rw [prop52_covector_at_zero C flat rep σ x hx q hq 0,
      prop52_covector_at_zero C flat rep σ x hx q hq 1,
      prop52_covector_at_zero C flat rep σ x hx q hq 2]
    fin_cases r <;> simp
  have hJacRes : (residue N).toRingHom.mapMatrix (prop52SegreJacobian2 rep.scalar σ x θ) = 1 := by
    ext r c
    change residue N (prop52SegreJacobian2 rep.scalar σ x θ r c) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r c
    rw [prop52SegreJacobian2, Matrix.of_apply, C_6_jet_trunc_residue, (hAffEv r).fderiv_eq (𝕜 := ℂ)]
    have hd : HasFDerivAt (fun q : K5Dir => q r) (ContinuousLinearMap.proj r : K5Dir →L[ℂ] ℂ) θ :=
      (ContinuousLinearMap.proj r : K5Dir →L[ℂ] ℂ).hasFDerivAt
    rw [hd.fderiv]
    fin_cases r <;> fin_cases c <;> simp
  refine ⟨prop52_isUnit_of_residue_ne_zero _ (by rw [hCov0]; exact one_ne_zero), ?_, ?_⟩
  · apply prop52_isUnit_of_residue_ne_zero
    change (residue N).toRingHom (prop52SegreMinor3 rep.scalar σ x θ).det ≠ 0
    rw [RingHom.map_det, hMinorRes]
    simp [Matrix.det_fin_three]
  · apply prop52_isUnit_of_residue_ne_zero
    change (residue N).toRingHom (prop52SegreJacobian2 rep.scalar σ x θ).det ≠ 0
    rw [RingHom.map_det, hJacRes, Matrix.det_one]
    exact one_ne_zero

private theorem p52_jetLift_analyticAt_2 (N : ℕ) (a : JetAlgebra N) (z₀ : ℂ) :
    AnalyticAt ℂ (jetLift N a) z₀ := by
  have eq : jetLift N a = fun ε =>
      ∑ k ∈ Finset.range ((coefficientPolynomial N a).natDegree + 1),
        (coefficientPolynomial N a).coeff k * ε ^ k := by
    funext ε
    exact (coefficientPolynomial N a).eval_eq_sum_range ε
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.fun_mul (analyticAt_id.pow k)

private theorem p52_trunc_sum [SegreEmbHyp T_6_jet_trunc_ring_hom] {ι : Type*} (N : ℕ) (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    jetTrunc N (fun ε => ∑ i ∈ s, F i ε) = ∑ i ∈ s, jetTrunc N (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := (C_6_jet_trunc_ring_hom N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
    simpa only [map_zero] using h0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hA : AnalyticAt ℂ (F a) 0 := hF a (Finset.mem_insert_self a s)
    have hS : AnalyticAt ℂ (fun ε => ∑ i ∈ s, F i ε) 0 :=
      Finset.analyticAt_fun_sum s (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    rw [(C_6_jet_trunc_ring_hom N (F a) (fun ε => ∑ i ∈ s, F i ε) hA hS).1,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private theorem p52_hensel_step [SegreEmbHyp T_5_jet_highest_mul] [SegreEmbHyp T_5_jet_lift] [SegreEmbHyp T_5_moser_adjacent_point_restriction_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] [SegreEmbHyp T_6_amp_coeff_spatial_deriv] [SegreEmbHyp T_6_jet_coeff_trunc_formula] [SegreEmbHyp T_6_jet_multivariate_comp_inner] [SegreEmbHyp T_6_jet_multivariate_comp_lift] [SegreEmbHyp T_6_jet_trunc_lift] [SegreEmbHyp T_6_jet_trunc_residue] [SegreEmbHyp T_6_jet_trunc_ring_hom] [SegreEmbHyp T_6_jet_trunc_truncate] (n : ℕ) (H : ℂ × K5Dir → K5Dir) (U : Set K5Dir) (hU : IsOpen U)
    (hHA : ∀ q ∈ U, AnalyticAt ℂ H (0, q))
    (hH0 : ∀ q ∈ U, H (0, q) = q)
    (θ₁ θ₂ : Fin 2 → JetAlgebra (n + 1))
    (hq₀ : (![residue (n + 1) (θ₁ 0), residue (n + 1) (θ₁ 1)] : K5Dir) ∈ U)
    (hLow : ∀ k : Fin 2, restriction n (θ₁ k) = restriction n (θ₂ k)) :
    let q₁ : ℂ → K5Dir := fun ε => ![jetLift (n + 1) (θ₁ 0) ε, jetLift (n + 1) (θ₁ 1) ε]
    let q₂ : ℂ → K5Dir := fun ε => ![jetLift (n + 1) (θ₂ 0) ε, jetLift (n + 1) (θ₂ 1) ε]
    ∀ k : Fin 2,
      jetTrunc (n + 1) (fun ε => H (ε, q₂ ε) k) - jetTrunc (n + 1) (fun ε => H (ε, q₁ ε) k) =
        θ₂ k - θ₁ k := by
  intro q₁ q₂ k
  let q₀ : K5Dir := ![residue (n + 1) (θ₁ 0), residue (n + 1) (θ₁ 1)]
  have hq₁0 : q₁ 0 = q₀ := by
    funext j; fin_cases j <;> exact C_5_moser_stage_moving_point_v1.1 (n + 1) _
  have hq₂0 : q₂ 0 = q₀ := by
    funext j
    fin_cases j
    · exact (C_5_moser_stage_moving_point_v1.1 (n + 1) (θ₂ 0)).trans
        ((C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n (θ₂ 0)).symm.trans
          ((congrArg (residue n) (hLow 0).symm).trans
            (C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n (θ₁ 0))))
    · exact (C_5_moser_stage_moving_point_v1.1 (n + 1) (θ₂ 1)).trans
        ((C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n (θ₂ 1)).symm.trans
          ((congrArg (residue n) (hLow 1).symm).trans
            (C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n (θ₁ 1))))
  have hq₁A : AnalyticAt ℂ q₁ 0 := by
    apply analyticAt_pi_iff.mpr
    intro j; fin_cases j <;> exact p52_jetLift_analyticAt_2 (n + 1) _ 0
  have hq₂A : AnalyticAt ℂ q₂ 0 := by
    apply analyticAt_pi_iff.mpr
    intro j; fin_cases j <;> exact p52_jetLift_analyticAt_2 (n + 1) _ 0
  let G : ℂ × K5Dir → ℂ := fun p => H p k - p.2 k
  have hGA : AnalyticAt ℂ G ((0 : ℂ), q₀) := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × K5Dir => H p k) ((0 : ℂ), q₀) :=
      ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).analyticAt (H ((0 : ℂ), q₀))).comp_of_eq (hHA q₀ hq₀) rfl
    have h2 : AnalyticAt ℂ (fun p : ℂ × K5Dir => p.2 k) ((0 : ℂ), q₀) :=
      ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).analyticAt q₀).comp_of_eq
        (analyticAt_snd (p := ((0 : ℂ), q₀))) rfl
    exact h1.fun_sub h2
  obtain ⟨ρ, hρ, hGBall⟩ := Metric.mem_nhds_iff.mp (hGA.eventually_analyticAt.and
    (Filter.Tendsto.eventually (continuousAt_snd.tendsto) (hU.mem_nhds hq₀)))
  have hGOn : AnalyticOnNhd ℂ G (ball (0 : ℂ) ρ ×ˢ ball q₀ ρ) := by
    intro p hp
    apply (hGBall _).1
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
  have hCoeffA (j : ℕ) : AnalyticAt ℂ (fun q => ampTaylorCoeff (fun δ => G (δ, q)) j) q₀ :=
    (C_6_amp_coeff_spatial_deriv K5Dir (ball q₀ ρ) ρ G isOpen_ball hρ hGOn).1 j q₀ (mem_ball_self hρ)
  have hLiftPoly (q : K5Dir) (ε : ℂ) :
      jetLift (n + 1) (jetTrunc (n + 1) (fun δ => G (δ, q))) ε =
        ∑ j ∈ Finset.range (n + 2), ampTaylorCoeff (fun δ => G (δ, q)) j * ε ^ j := by
    have hdeg : (coefficientPolynomial (n + 1) (jetTrunc (n + 1) (fun δ => G (δ, q)))).natDegree < n + 2 := by
      by_cases hp : coefficientPolynomial (n + 1) (jetTrunc (n + 1) (fun δ => G (δ, q))) = 0
      · rw [hp, Polynomial.natDegree_zero]; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (coefficientPolynomial_degree_lt (n + 1) _)
    rw [jetLift, Polynomial.eval_eq_sum_range' hdeg]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change jetCoeff (n + 1) (jetTrunc (n + 1) (fun δ => G (δ, q))) j * ε ^ j = _
    rw [C_6_jet_coeff_trunc_formula (n + 1), ite_eq_left hjn]
  have hG0 (q : K5Dir) (hq : q ∈ ball q₀ ρ) : ampTaylorCoeff (fun δ => G (δ, q)) 0 = 0 := by
    have hmemU : q ∈ U := (hGBall (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact Metric.mem_ball.mp hq : ((0 : ℂ), q) ∈ ball ((0 : ℂ), q₀) ρ)).2
    simp [ampTaylorCoeff, G, hH0 q hmemU]
  have hTruncCongr {u v : ℂ → ℂ} (h : u =ᶠ[𝓝 0] v) : jetTrunc (n + 1) u = jetTrunc (n + 1) v := by
    unfold jetTrunc jetTruncPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [ampTaylorCoeff, h.iteratedDeriv_eq j]
  have hGExpand (θ : Fin 2 → JetAlgebra (n + 1))
      (q : ℂ → K5Dir) (hqDef : q = fun ε => ![jetLift (n + 1) (θ 0) ε, jetLift (n + 1) (θ 1) ε])
      (hqA : AnalyticAt ℂ q 0) (hq0 : q 0 = q₀) :
      jetTrunc (n + 1) (fun ε => G (ε, q ε)) =
        ∑ m ∈ Finset.range (n + 1),
          jetTrunc (n + 1) (fun ε => ampTaylorCoeff (fun δ => G (δ, q ε)) (m + 1)) *
            jetTrunc (n + 1) (fun ε => ε ^ (m + 1)) := by
    have hLift := C_6_jet_multivariate_comp_lift (Fin 2) (n + 1) G q hqA (hq0.symm ▸ hGA)
    have hqBack (ε : ℂ) : (fun i => jetLift (n + 1) (jetTruncVec (n + 1) q i) ε) = q ε := by
      funext i
      have hti : jetTruncVec (n + 1) q i = θ i := by
        rw [hqDef]
        fin_cases i <;> exact C_6_jet_trunc_lift (n + 1) _
      rw [hti, hqDef]
      fin_cases i <;> rfl
    have hEv : (fun ε => jetLift (n + 1) (jetTrunc (n + 1) (fun δ =>
          G (δ, fun i => jetLift (n + 1) (jetTruncVec (n + 1) q i) ε))) ε) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ m ∈ Finset.range (n + 1),
          ampTaylorCoeff (fun δ => G (δ, q ε)) (m + 1) * ε ^ (m + 1) := by
      have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ), q ε ∈ ball q₀ ρ := by
        have hT : Tendsto q (𝓝 0) (𝓝 q₀) := by rw [← hq0]; exact hqA.continuousAt.tendsto
        exact hT.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
      filter_upwards [hNear] with ε hε
      rw [hqBack ε, hLiftPoly (q ε) ε, Finset.sum_range_succ', hG0 (q ε) hε, zero_mul, add_zero]
    rw [hLift, hTruncCongr hEv, p52_trunc_sum (n + 1)]
    · apply Finset.sum_congr rfl
      intro m _
      have hcA : AnalyticAt ℂ (fun ε => ampTaylorCoeff (fun δ => G (δ, q ε)) (m + 1)) 0 :=
        (hq0.symm ▸ hCoeffA (m + 1)).comp hqA
      exact (C_6_jet_trunc_ring_hom (n + 1) _ _ hcA (analyticAt_id.pow (m + 1))).2.1
    · intro m _
      have hcA : AnalyticAt ℂ (fun ε => ampTaylorCoeff (fun δ => G (δ, q ε)) (m + 1)) 0 :=
        (hq0.symm ▸ hCoeffA (m + 1)).comp hqA
      exact hcA.fun_mul (analyticAt_id.pow (m + 1))
  have hGEq : jetTrunc (n + 1) (fun ε => G (ε, q₂ ε)) = jetTrunc (n + 1) (fun ε => G (ε, q₁ ε)) := by
    rw [hGExpand θ₂ q₂ rfl hq₂A hq₂0, hGExpand θ₁ q₁ rfl hq₁A hq₁0]
    apply Finset.sum_congr rfl
    intro m _
    let a₁ := jetTrunc (n + 1) (fun ε => ampTaylorCoeff (fun δ => G (δ, q₁ ε)) (m + 1))
    let a₂ := jetTrunc (n + 1) (fun ε => ampTaylorCoeff (fun δ => G (δ, q₂ ε)) (m + 1))
    let b := jetTrunc (n + 1) (fun ε => ε ^ (m + 1))
    have hVec : jetTruncVec n q₁ = jetTruncVec n q₂ := by
      funext i
      have h1 : jetTruncVec n q₁ i = restriction n (θ₁ i) := by
        calc
          jetTruncVec n q₁ i = restriction n (jetTruncVec (n + 1) q₁ i) :=
            (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm
          _ = restriction n (θ₁ i) := congrArg (restriction n) (by fin_cases i <;> exact C_6_jet_trunc_lift (n + 1) _)
      have h2 : jetTruncVec n q₂ i = restriction n (θ₂ i) := by
        calc
          jetTruncVec n q₂ i = restriction n (jetTruncVec (n + 1) q₂ i) :=
            (C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm
          _ = restriction n (θ₂ i) := congrArg (restriction n) (by fin_cases i <;> exact C_6_jet_trunc_lift (n + 1) _)
      rw [h1, h2, hLow i]
    have hResEq : restriction n a₂ = restriction n a₁ := by
      change restriction n (jetTrunc (n + 1) _) = restriction n (jetTrunc (n + 1) _)
      rw [C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n),
        C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n)]
      have hOutA : AnalyticAt ℂ (fun p : ℂ × K5Dir => ampTaylorCoeff (fun δ => G (δ, p.2)) (m + 1)) ((0 : ℂ), q₁ 0) :=
        (hCoeffA (m + 1)).comp_of_eq (analyticAt_snd (p := ((0 : ℂ), q₁ 0))) hq₁0
      exact (C_6_jet_multivariate_comp_inner (Fin 2) n
        (fun p : ℂ × K5Dir => ampTaylorCoeff (fun δ => G (δ, p.2)) (m + 1))
        q₁ q₂ hq₁A hq₂A hOutA hVec).symm
    have hDiffMem : a₂ - a₁ ∈ highestIdeal n := by
      have hZero : restriction n (a₂ - a₁) = 0 := by rw [map_sub, hResEq, sub_self]
      obtain ⟨c, hc, _⟩ := (C_5_jet_lift n).2.2.2.2.1 0 (a₂ - a₁) |>.mp hZero
      have hLift0 : jetCoeffLift n 0 = 0 := by
        have h := (C_5_jet_lift n).2.2.2.1 (0 : ℂ) 0
        simpa using h
      rw [hLift0, zero_add] at hc
      exact (mem_highestIdeal_iff n (a₂ - a₁)).mpr ⟨c, hc⟩
    have hbMem : b ∈ parameterIdeal (n + 1) := by
      rw [← residue_kernel]
      change residue (n + 1) (jetTrunc (n + 1) (fun ε => ε ^ (m + 1))) = 0
      rw [C_6_jet_trunc_residue]
      exact zero_pow (Nat.succ_ne_zero m)
    have hMulZero : (a₂ - a₁) * b = 0 := ((C_5_jet_highest_mul n).1 b (a₂ - a₁) hbMem hDiffMem).2
    rw [sub_mul] at hMulZero
    exact sub_eq_zero.mp hMulZero
  have hSplit (θ : Fin 2 → JetAlgebra (n + 1))
      (q : ℂ → K5Dir) (hqDef : q = fun ε => ![jetLift (n + 1) (θ 0) ε, jetLift (n + 1) (θ 1) ε])
      (hqA : AnalyticAt ℂ q 0) (hq0 : q 0 = q₀) :
      jetTrunc (n + 1) (fun ε => H (ε, q ε) k) = θ k + jetTrunc (n + 1) (fun ε => G (ε, q ε)) := by
    have hqkA : AnalyticAt ℂ (fun ε => q ε k) 0 :=
      ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).analyticAt (q 0)).comp_of_eq hqA rfl
    have hGqA : AnalyticAt ℂ (fun ε => G (ε, q ε)) 0 :=
      hGA.comp_of_eq (analyticAt_id.prod hqA) (Prod.ext rfl hq0)
    have hSum : (fun ε => q ε k + G (ε, q ε)) = fun ε => H (ε, q ε) k := by
      funext ε; simp [G]
    have hT := (C_6_jet_trunc_ring_hom (n + 1) (fun ε => q ε k) (fun ε => G (ε, q ε)) hqkA hGqA).1
    rw [hSum] at hT
    have hqk : jetTrunc (n + 1) (fun ε => q ε k) = θ k := by
      rw [hqDef]
      fin_cases k <;> exact C_6_jet_trunc_lift (n + 1) _
    rw [hqk] at hT
    exact hT
  rw [hSplit θ₂ q₂ rfl hq₂A hq₂0, hSplit θ₁ q₁ rfl hq₁A hq₁0, hGEq]
  ring

private theorem p52_hensel_invert [SegreEmbHyp T_5_jet_coeff_basic] [SegreEmbHyp T_5_jet_highest_mul] [SegreEmbHyp T_5_jet_lift] [SegreEmbHyp T_5_moser_adjacent_point_restriction_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] [SegreEmbHyp T_6_amp_coeff_spatial_deriv] [SegreEmbHyp T_6_jet_coeff_trunc_formula] [SegreEmbHyp T_6_jet_multivariate_comp_inner] [SegreEmbHyp T_6_jet_multivariate_comp_lift] [SegreEmbHyp T_6_jet_trunc_lift] [SegreEmbHyp T_6_jet_trunc_residue] [SegreEmbHyp T_6_jet_trunc_ring_hom] [SegreEmbHyp T_6_jet_trunc_truncate] (N : ℕ) (H : ℂ × K5Dir → K5Dir) (U : Set K5Dir) (hU : IsOpen U)
    (hHA : ∀ q ∈ U, AnalyticAt ℂ H (0, q))
    (hH0 : ∀ q ∈ U, H (0, q) = q)
    (u : Fin 2 → JetAlgebra N)
    (hu : (![residue N (u 0), residue N (u 1)] : K5Dir) ∈ U) :
    ∃! θ : Fin 2 → JetAlgebra N,
      (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ U ∧
      ∀ k : Fin 2,
        jetTrunc N (fun ε => H (ε, ![jetLift N (θ 0) ε, jetLift N (θ 1) ε]) k) = u k := by
  induction N with
  | zero =>
    have hZeroEq (a : JetAlgebra 0) : a = algebraMap ℂ (JetAlgebra 0) (residue 0 a) := by
      apply (C_5_jet_coeff_basic 0).2.2.2.2.2
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rw [(C_5_jet_coeff_basic 0).2.2.2.1]
      simp only [↓reduceIte]
      rw [← C_5_moser_stage_moving_point_v1.1 0 a, jetCoeff, jetLift, Polynomial.coeff_zero_eq_eval_zero]
    have hRes (θ : Fin 2 → JetAlgebra 0)
        (hθ : (![residue 0 (θ 0), residue 0 (θ 1)] : K5Dir) ∈ U) (k : Fin 2) :
        jetTrunc 0 (fun ε => H (ε, ![jetLift 0 (θ 0) ε, jetLift 0 (θ 1) ε]) k) = θ k := by
      rw [hZeroEq (jetTrunc 0 _), hZeroEq (θ k)]
      congr 1
      rw [C_6_jet_trunc_residue]
      have h0 : (![jetLift 0 (θ 0) 0, jetLift 0 (θ 1) 0] : K5Dir) = ![residue 0 (θ 0), residue 0 (θ 1)] := by
        funext j; fin_cases j <;> exact C_5_moser_stage_moving_point_v1.1 0 _
      rw [h0, hH0 _ hθ]
      fin_cases k <;> rfl
    refine ⟨u, ⟨hu, fun k => hRes u hu k⟩, ?_⟩
    intro θ ⟨hθ, hEq⟩
    funext k
    exact (hRes θ hθ k).symm.trans (hEq k)
  | succ n ih =>
    let u₀ : Fin 2 → JetAlgebra n := fun k => restriction n (u k)
    have hResU : (![residue n (u₀ 0), residue n (u₀ 1)] : K5Dir) =
        ![residue (n + 1) (u 0), residue (n + 1) (u 1)] := by
      funext k; fin_cases k <;> exact C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n _
    obtain ⟨θ₀, ⟨hθ₀U, hθ₀Eq⟩, hθ₀Uniq⟩ := ih u₀ (hResU.symm ▸ hu)
    let θt : Fin 2 → JetAlgebra (n + 1) := fun k => jetCoeffLift n (θ₀ k)
    have hθtLow (k : Fin 2) : restriction n (θt k) = θ₀ k := (C_5_jet_lift n).1 (θ₀ k)
    have hθtRes : (![residue (n + 1) (θt 0), residue (n + 1) (θt 1)] : K5Dir) =
        ![residue n (θ₀ 0), residue n (θ₀ 1)] := by
      funext k
      fin_cases k <;>
        exact (C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n _).symm.trans
          (congrArg (residue n) (hθtLow _))
    have hθtU : (![residue (n + 1) (θt 0), residue (n + 1) (θt 1)] : K5Dir) ∈ U :=
      hθtRes.symm ▸ hθ₀U
    have hRedEval (θ : Fin 2 → JetAlgebra (n + 1))
        (hθU : (![residue (n + 1) (θ 0), residue (n + 1) (θ 1)] : K5Dir) ∈ U) (k : Fin 2) :
        restriction n (jetTrunc (n + 1) (fun ε => H (ε, ![jetLift (n + 1) (θ 0) ε, jetLift (n + 1) (θ 1) ε]) k)) =
          jetTrunc n (fun ε => H (ε, ![jetLift n (restriction n (θ 0)) ε, jetLift n (restriction n (θ 1)) ε]) k) := by
      rw [C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n)]
      let qA : ℂ → K5Dir := fun ε => ![jetLift (n + 1) (θ 0) ε, jetLift (n + 1) (θ 1) ε]
      let qB : ℂ → K5Dir := fun ε => ![jetLift n (restriction n (θ 0)) ε, jetLift n (restriction n (θ 1)) ε]
      have hqAA : AnalyticAt ℂ qA 0 := analyticAt_pi_iff.mpr fun j => by fin_cases j <;> exact p52_jetLift_analyticAt_2 (n + 1) _ 0
      have hqBA : AnalyticAt ℂ qB 0 := analyticAt_pi_iff.mpr fun j => by fin_cases j <;> exact p52_jetLift_analyticAt_2 n _ 0
      have hqA0 : qA 0 = ![residue (n + 1) (θ 0), residue (n + 1) (θ 1)] := by
        funext j; fin_cases j <;> exact C_5_moser_stage_moving_point_v1.1 (n + 1) _
      have hVec : jetTruncVec n qA = jetTruncVec n qB := by
        funext j
        fin_cases j
        · exact ((C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm.trans
            (congrArg (restriction n) (C_6_jet_trunc_lift (n + 1) (θ 0)))).trans
            (C_6_jet_trunc_lift n (restriction n (θ 0))).symm
        · exact ((C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) _).symm.trans
            (congrArg (restriction n) (C_6_jet_trunc_lift (n + 1) (θ 1)))).trans
            (C_6_jet_trunc_lift n (restriction n (θ 1))).symm
      have hHk : AnalyticAt ℂ (fun p : ℂ × K5Dir => H p k) ((0 : ℂ), qA 0) :=
        ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).analyticAt (H ((0 : ℂ), qA 0))).comp_of_eq (hqA0.symm ▸ hHA _ hθU) rfl
      exact C_6_jet_multivariate_comp_inner (Fin 2) n (fun p => H p k) qA qB hqAA hqBA hHk hVec
    let δ : Fin 2 → JetAlgebra (n + 1) := fun k =>
      u k - jetTrunc (n + 1) (fun ε => H (ε, ![jetLift (n + 1) (θt 0) ε, jetLift (n + 1) (θt 1) ε]) k)
    have hδLow (k : Fin 2) : restriction n (δ k) = 0 := by
      dsimp only [δ]
      rw [map_sub, hRedEval θt hθtU k]
      simp_rw [hθtLow]
      rw [hθ₀Eq k]
      exact sub_self _
    let θ : Fin 2 → JetAlgebra (n + 1) := fun k => θt k + δ k
    have hθLow (k : Fin 2) : restriction n (θ k) = restriction n (θt k) := by
      dsimp only [θ]; rw [map_add, hδLow k, add_zero]
    have hθRes : (![residue (n + 1) (θ 0), residue (n + 1) (θ 1)] : K5Dir) =
        ![residue (n + 1) (θt 0), residue (n + 1) (θt 1)] := by
      funext k
      fin_cases k <;>
        exact (C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n _).symm.trans
          ((congrArg (residue n) (hθLow _)).trans
            (C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n _))
    refine ⟨θ, ⟨hθRes.symm ▸ hθtU, ?_⟩, ?_⟩
    · intro k
      have hStep := p52_hensel_step n H U hU hHA hH0 θt θ hθtU (fun j => (hθLow j).symm) k
      have hDiff : θ k - θt k = δ k := add_sub_cancel_left (θt k) (δ k)
      rw [hDiff] at hStep
      dsimp only [δ] at hStep
      linear_combination hStep
    · intro θ' ⟨hθ'U, hθ'Eq⟩
      have hLow' : (fun k => restriction n (θ' k)) = θ₀ := by
        apply hθ₀Uniq (fun k => restriction n (θ' k))
        refine ⟨?_, ?_⟩
        · have hR : (![residue n (restriction n (θ' 0)), residue n (restriction n (θ' 1))] : K5Dir) =
              ![residue (n + 1) (θ' 0), residue (n + 1) (θ' 1)] := by
            funext j; fin_cases j <;> exact C_5_moser_adjacent_point_restriction_v1.2.2.2.2.2.1 n _
          exact hR.symm ▸ hθ'U
        · intro k
          rw [← hRedEval θ' hθ'U k, hθ'Eq k]
      have hSameLow (k : Fin 2) : restriction n (θ k) = restriction n (θ' k) := by
        rw [hθLow k, hθtLow k, ← congrFun hLow' k]
      funext k
      have hStep := p52_hensel_step n H U hU hHA hH0 θ θ' (hθRes.symm ▸ hθtU) hSameLow k
      have hEq1 : jetTrunc (n + 1) (fun ε => H (ε, ![jetLift (n + 1) (θ 0) ε, jetLift (n + 1) (θ 1) ε]) k) = u k := by
        have hS := p52_hensel_step n H U hU hHA hH0 θt θ hθtU (fun j => (hθLow j).symm) k
        have hDiff : θ k - θt k = δ k := add_sub_cancel_left (θt k) (δ k)
        rw [hDiff] at hS
        dsimp only [δ] at hS
        linear_combination hS
      rw [hθ'Eq k, hEq1, sub_self] at hStep
      exact (sub_eq_zero.mp hStep.symm)

private theorem p52_null_fourth_coord_unique {N : ℕ} (σ : P1P1Chart)
    (G : Matrix Index Index (JetAlgebra N))
    (hSymm : ∀ a b, G a b = G b a)
    (hResG : ∀ a b, residue N (G a b) = FixedTangent.metric a b)
    (p₁ p₂ : Index → JetAlgebra N)
    (h0 : p₁ (prop52ChartSpinIndex σ 0) = p₂ (prop52ChartSpinIndex σ 0))
    (hUnit0 : IsUnit (p₁ (prop52ChartSpinIndex σ 0)))
    (h1 : p₁ (prop52ChartSpinIndex σ 1) = p₂ (prop52ChartSpinIndex σ 1))
    (h2 : p₁ (prop52ChartSpinIndex σ 2) = p₂ (prop52ChartSpinIndex σ 2))
    (hNull1 : dotProduct p₁ (G.mulVec p₁) = 0)
    (hNull2 : dotProduct p₂ (G.mulVec p₂) = 0) :
    p₁ = p₂ := by
  let e := prop52ChartSpinEquiv σ
  let i := prop52ChartSpinIndex σ
  have hQuad (p : Index → JetAlgebra N) :
      dotProduct p (G.mulVec p) =
        ∑ a : Fin 4, ∑ b : Fin 4, p (i a) * G (i a) (i b) * p (i b) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro b _
    change p (i a) * (G (i a) (i b) * p (i b)) = _
    ring
  have hDiff : dotProduct p₁ (G.mulVec p₁) - dotProduct p₂ (G.mulVec p₂) = 0 := by
    rw [hNull1, hNull2, sub_self]
  rw [hQuad p₁, hQuad p₂] at hDiff
  simp only [Fin.sum_univ_four] at hDiff
  have hSymm' (a b : Fin 4) : G (i b) (i a) = G (i a) (i b) := hSymm (i b) (i a)
  have hFact : (p₁ (i 3) - p₂ (i 3)) *
      (G (i 3) (i 3) * (p₁ (i 3) + p₂ (i 3)) +
        2 * (G (i 3) (i 0) * p₁ (i 0) + G (i 3) (i 1) * p₁ (i 1) + G (i 3) (i 2) * p₁ (i 2))) = 0 := by
    have hEq := hDiff
    rw [h0, h1, h2] at hEq ⊢
    rw [hSymm' 3 0, hSymm' 3 1, hSymm' 3 2] at hEq
    linear_combination hEq
  have hUnitFac : IsUnit (G (i 3) (i 3) * (p₁ (i 3) + p₂ (i 3)) +
      2 * (G (i 3) (i 0) * p₁ (i 0) + G (i 3) (i 1) * p₁ (i 1) + G (i 3) (i 2) * p₁ (i 2))) := by
    apply prop52_isUnit_of_residue_ne_zero
    simp only [map_add, map_mul, map_ofNat, hResG]
    rw [prop52_metric_chartSpinIndex σ 3 3, prop52_metric_chartSpinIndex σ 3 0,
      prop52_metric_chartSpinIndex σ 3 1, prop52_metric_chartSpinIndex σ 3 2]
    have hRes0 : residue N (p₁ (i 0)) ≠ 0 := by
      intro hZ
      have hU := hUnit0.map (residue N).toRingHom
      rw [show (residue N).toRingHom (p₁ (i 0)) = 0 from hZ] at hU
      exact hU.ne_zero rfl
    have hSgn : (if σ.1 = σ.2 then (1 : ℂ) else -1) ≠ 0 := by
      by_cases hs : σ.1 = σ.2 <;> simp [hs]
    simp only [Fin.reduceEq, and_false, or_self, ↓reduceIte, zero_mul, zero_add,
      and_true, or_true, add_zero]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hSgn hRes0)
  have h3 : p₁ (i 3) = p₂ (i 3) := by
    obtain ⟨w, hw⟩ := hUnitFac
    have h3' := congrArg (· * ((w⁻¹ : (JetAlgebra N)ˣ) : JetAlgebra N)) hFact
    rw [← hw, mul_assoc, w.mul_inv, mul_one, zero_mul] at h3'
    exact sub_eq_zero.mp h3'
  funext a
  have ha : a = i (e.symm a) := (e.apply_symm_apply a).symm
  rw [ha]
  generalize e.symm a = k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Fiberwise Segre isomorphism `ι : F ≃ 𝒞_{g_aux}` over `A_N` (manuscript L831–838):
(1) Every `A_N`-point `θ : Fin 2 → A_N` in chart `σ` maps to an `A_N`-null covector
    `ℓ_σ(x, θ) ∈ 𝒞_{g_aux}(x)` with unit normalizing coordinate `ℓ_σ(x, θ)_{i₀}`.
(2) Conversely, every `A_N`-null covector `p ∈ 𝒞_{g_aux}(x)` in the affine chart `{p_{i₀} ∈ A_Nˣ}`
    whose normalized residue `(p_{i₁}/p_{i₀}, p_{i₂}/p_{i₀})` lies in `finiteScalarDirectionDomain r`
    is uniquely `p = λ • ℓ_σ(x, θ)` for a unique `θ : Fin 2 → A_N` (with residue in the chart) and
    a unique unit `λ ∈ A_Nˣ`. -/
private theorem prop52_fiberwise_segre_isomorphism [SegreEmbHyp T_5_ft8_eikonal_incidence_v1] [SegreEmbHyp T_5_jet_coeff_basic] [SegreEmbHyp T_5_jet_highest_mul] [SegreEmbHyp T_5_jet_lift] [SegreEmbHyp T_5_moser_actual_stage_rows_v1] [SegreEmbHyp T_5_moser_adjacent_point_restriction_v1] [SegreEmbHyp T_5_moser_flat_reference_cover_v1] [SegreEmbHyp T_5_moser_scalar_residue_v1] [SegreEmbHyp T_5_moser_stage_moving_point_v1] [SegreEmbHyp T_6_amp_coeff_spatial_deriv] [SegreEmbHyp T_6_jet_coeff_trunc_formula] [SegreEmbHyp T_6_jet_multivariate_comp_inner] [SegreEmbHyp T_6_jet_multivariate_comp_lift] [SegreEmbHyp T_6_jet_trunc_lift] [SegreEmbHyp T_6_jet_trunc_residue] [SegreEmbHyp T_6_jet_trunc_ring_hom] [SegreEmbHyp T_6_jet_trunc_truncate] {N : ℕ} (P : GenerationPresentation)
    (C : GenerationStage N) (good : IsFiniteContactStage C)
    (flat : ∀ i j z, z ∈ C.overlap i j →
      stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (logs : ∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (points : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (pkg : Prop52StagePackage C)
    (x : MPt) (hx : x ∈ ball (0 : MPt) pkg.metricRadius) (σ : P1P1Chart) :
    let G := prop52InverseMetricJet pkg.rep.scalar x
    let i := prop52ChartSpinIndex σ
    (∀ θ : Fin 2 → JetAlgebra N,
      (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ finiteScalarDirectionDomain pkg.rep.directionRadius →
      IsUnit (prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0)) ∧
      dotProduct (prop52SkyCovectorEval pkg.rep.scalar σ x θ)
        (G.mulVec (prop52SkyCovectorEval pkg.rep.scalar σ x θ)) = 0) ∧
    (∀ p : Index → JetAlgebra N,
      IsUnit (p (i 0)) →
      dotProduct p (G.mulVec p) = 0 →
      (![residue N (p (i 1)) / residue N (p (i 0)),
         residue N (p (i 2)) / residue N (p (i 0))] : K5Dir) ∈
        finiteScalarDirectionDomain pkg.rep.directionRadius →
      ∃! θ : Fin 2 → JetAlgebra N,
        (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ finiteScalarDirectionDomain pkg.rep.directionRadius ∧
        ∃! c : JetAlgebra N, IsUnit c ∧
          ∀ a : Index, p a = c * prop52SkyCovectorEval pkg.rep.scalar σ x θ a) := by
  intro G i
  have hxBase : x ∈ ball (0 : MPt) pkg.rep.baseRadius := ball_subset_ball pkg.metricLe hx
  have hOp := C_5_moser_scalar_residue_v1.1 pkg.rep.directionRadius
  have hMet0 : trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) 0 x = FixedTangent.metric :=
    pkg.metricAtZero x hx
  have hDet0 : (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) 0 x).det ≠ 0 := by
    rw [hMet0]
    have hU := Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self
    exact hU.ne_zero
  have hInvA (a b : Index) :
      AnalyticAt ℂ (fun e : ℂ => (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ a b) 0 := by
    have hM (u v : Index) :
        AnalyticAt ℂ (fun e : ℂ => trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x u v) 0 :=
      (pkg.metricAnalytic x hx u v).comp (f := fun e : ℂ => (e, x))
        (analyticAt_id.prod analyticAt_const)
    exact AnalyticMatrixInverse.analyticAt_inverse_component
      (fun e => trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x) hM hDet0 a b
  have hInv0 (a b : Index) :
      (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) 0 x)⁻¹ a b = FixedTangent.metric a b := by
    rw [hMet0]
    have hInv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
      Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
    rw [hInv]
  have hResG (a b : Index) : residue N (G a b) = FixedTangent.metric a b :=
    (C_6_jet_trunc_residue N _).trans (hInv0 a b)
  have hSymmG (a b : Index) : G a b = G b a := by
    change jetTrunc N (fun e => (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ a b) =
      jetTrunc N (fun e => (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ b a)
    have hEq (e : ℂ) : (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ a b =
        (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ b a := by
      have hs : (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)ᵀ =
          trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x := by
        ext u v; exact pkg.metricSymm e x v u
      have hi : ((trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹)ᵀ =
          (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hs]
      exact congrFun (congrFun hi b) a
    simp_rw [hEq]
  have hCovSliceA (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain pkg.rep.directionRadius) (a : Index) :
      AnalyticAt ℂ (fun p : ℂ × K5Dir => prop52SkyCovectorC pkg.rep.scalar σ p.1 x p.2 a) (0, q) := by
    have hF := prop52_skyLift_analyticAt P C good flat logs points pkg.rep σ x hxBase q hq
    exact (prop52_covector_analyticAt pkg.rep.scalar σ hF a).comp_of_eq
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hAffA (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain pkg.rep.directionRadius) :
      AnalyticAt ℂ (fun p : ℂ × K5Dir => prop52SegreAffineC pkg.rep.scalar σ p.1 x p.2) (0, q) := by
    have h0ne : prop52SkyCovectorC pkg.rep.scalar σ 0 x q (i 0) ≠ 0 := by
      rw [prop52_covector_at_zero C flat pkg.rep σ x hxBase q hq 0]
      exact one_ne_zero
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k
    · exact (hCovSliceA q hq (i 1)).div (hCovSliceA q hq (i 0)) h0ne
    · exact (hCovSliceA q hq (i 2)).div (hCovSliceA q hq (i 0)) h0ne
  have hAff0 (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain pkg.rep.directionRadius) :
      prop52SegreAffineC pkg.rep.scalar σ 0 x q = q := by
    funext k
    unfold prop52SegreAffineC
    rw [prop52_covector_at_zero C flat pkg.rep σ x hxBase q hq 0,
      prop52_covector_at_zero C flat pkg.rep σ x hxBase q hq 1,
      prop52_covector_at_zero C flat pkg.rep σ x hxBase q hq 2]
    fin_cases k <;> simp
  have hNullEval : ∀ θ : Fin 2 → JetAlgebra N,
      (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ finiteScalarDirectionDomain pkg.rep.directionRadius →
      IsUnit (prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0)) ∧
      dotProduct (prop52SkyCovectorEval pkg.rep.scalar σ x θ)
        (G.mulVec (prop52SkyCovectorEval pkg.rep.scalar σ x θ)) = 0 := by
    intro θ hθ
    let q : ℂ → K5Dir := fun e => ![jetLift N (θ 0) e, jetLift N (θ 1) e]
    have hqA : AnalyticAt ℂ q 0 := analyticAt_pi_iff.mpr fun j => by fin_cases j <;> exact p52_jetLift_analyticAt_2 N _ 0
    have hq0 : q 0 = ![residue N (θ 0), residue N (θ 1)] := by
      funext j; fin_cases j <;> exact C_5_moser_stage_moving_point_v1.1 N _
    have hUnit0 : IsUnit (prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0)) := by
      apply prop52_isUnit_of_residue_ne_zero
      rw [prop52SkyCovectorEval, C_6_jet_trunc_residue]
      change prop52SkyCovectorC pkg.rep.scalar σ 0 x (q 0) (i 0) ≠ 0
      rw [hq0, prop52_covector_at_zero C flat pkg.rep σ x hxBase _ hθ 0]
      exact one_ne_zero
    refine ⟨hUnit0, ?_⟩
    let E : ℂ × K5Dir → ℂ := fun p =>
      ∑ a : Index, prop52SkyCovectorC pkg.rep.scalar σ p.1 x p.2 a *
        ∑ b : Index, (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) p.1 x)⁻¹ a b *
          prop52SkyCovectorC pkg.rep.scalar σ p.1 x p.2 b
    have hEA : AnalyticAt ℂ E (0, q 0) := by
      apply Finset.analyticAt_fun_sum
      intro a _
      refine (hCovSliceA (q 0) (hq0.symm ▸ hθ) a).fun_mul ?_
      apply Finset.analyticAt_fun_sum
      intro b _
      have hInvP : AnalyticAt ℂ (fun p : ℂ × K5Dir =>
          (trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) p.1 x)⁻¹ a b) ((0 : ℂ), q 0) :=
        (hInvA a b).comp_of_eq (analyticAt_fst (p := ((0 : ℂ), q 0))) rfl
      exact hInvP.fun_mul (hCovSliceA (q 0) (hq0.symm ▸ hθ) b)
    have hEZero : ∀ᶠ u in 𝓝 (q 0), jetTrunc N (fun e => E (e, u)) = 0 := by
      filter_upwards [hOp.mem_nhds (hq0.symm ▸ hθ)] with u hu
      have hmem : (u 0, u 1) ∈ p1p1ChartDomain pkg.rep.directionRadius := ⟨⟨hu.1, False.elim⟩, ⟨hu.2, False.elim⟩⟩
      have hEik := pkg.wholeSkyEikonal x hx σ (u 0, u 1) hmem
      have huEq : (![u 0, u 1] : K5Dir) = u := by funext j; fin_cases j <;> rfl
      have hEvEq : (fun e => E (e, u)) =ᶠ[𝓝 (0 : ℂ)]
          fun e => trialSkyEnergy (fun z => prop52SkyLift pkg.rep.scalar σ (e, z))
            ((trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹) (x, u) := by
        have hF := prop52_skyLift_analyticAt P C good flat logs points pkg.rep σ x hxBase u hu
        have hPath : Tendsto (fun e : ℂ => (e, x, u)) (𝓝 0) (𝓝 (0, x, u)) :=
          (continuousAt_id.prodMk continuousAt_const).tendsto
        filter_upwards [hPath.eventually hF.eventually_analyticAt] with e he
        have hCovEq (a : Index) : prop52SkyCovectorC pkg.rep.scalar σ e x u a =
            trialSkyCovector (fun z => prop52SkyLift pkg.rep.scalar σ (e, z)) (x, u) a := by
          have hSliceA : AnalyticAt ℂ (fun z : MPt × K5Dir => prop52SkyLift pkg.rep.scalar σ (e, z)) (x, u) :=
            he.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
          have hp : HasFDerivAt (fun y : MPt => (y, u))
              ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)) x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
          exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1))
            (hSliceA.differentiableAt.hasFDerivAt.comp x hp).fderiv
        unfold E trialSkyEnergy Matrix.mulVec dotProduct
        simp_rw [hCovEq]
      have hCongr : jetTrunc N (fun e => E (e, u)) =
          jetTrunc N (fun e => trialSkyEnergy (fun z => prop52SkyLift pkg.rep.scalar σ (e, z))
            ((trialMetricOfGraph (prop52NorthLift pkg.rep.scalar) e x)⁻¹) (x, u)) := by
        unfold jetTrunc jetTruncPoly
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        simp only [ampTaylorCoeff, hEvEq.iteratedDeriv_eq k]
      rw [hCongr]
      unfold nativeSkyQuadratic at hEik
      simpa only [trialDirection, huEq] using hEik
    have hAlong : jetTrunc N (fun e => E (e, q e)) = 0 :=
      C_5_ft8_eikonal_incidence_v1.2.1 N E q hEA hqA hEZero
    have hCovQA (a : Index) : AnalyticAt ℂ (fun e => prop52SkyCovectorC pkg.rep.scalar σ e x (q e) a) 0 :=
      (hCovSliceA (q 0) (hq0.symm ▸ hθ) a).comp_of_eq (analyticAt_id.prod hqA) rfl
    have hExpand : jetTrunc N (fun e => E (e, q e)) =
        dotProduct (prop52SkyCovectorEval pkg.rep.scalar σ x θ)
          (G.mulVec (prop52SkyCovectorEval pkg.rep.scalar σ x θ)) := by
      unfold E dotProduct Matrix.mulVec
      rw [p52_trunc_sum N Finset.univ _ (fun a _ => (hCovQA a).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ (fun b _ => (hInvA a b).fun_mul (hCovQA b))))]
      apply Finset.sum_congr rfl
      intro a _
      rw [(C_6_jet_trunc_ring_hom N _ _ (hCovQA a)
        (Finset.analyticAt_fun_sum Finset.univ (fun b _ => (hInvA a b).fun_mul (hCovQA b)))).2.1,
        p52_trunc_sum N Finset.univ _ (fun b _ => (hInvA a b).fun_mul (hCovQA b))]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact (C_6_jet_trunc_ring_hom N _ _ (hInvA a b) (hCovQA b)).2.1
    exact hExpand.symm.trans hAlong
  refine ⟨hNullEval, ?_⟩
  intro p hp0 hpNull hpRes
  obtain ⟨u0, hu0⟩ := hp0
  let invP0 : JetAlgebra N := (u0⁻¹ : (JetAlgebra N)ˣ)
  have hInvP0 : p (i 0) * invP0 = 1 := by rw [← hu0]; exact u0.mul_inv
  have hInvP0' : invP0 * p (i 0) = 1 := by rw [← hu0]; exact u0.inv_mul
  let u : Fin 2 → JetAlgebra N := ![p (i 1) * invP0, p (i 2) * invP0]
  have hResInv : residue N invP0 = (residue N (p (i 0)))⁻¹ := by
    have h1 : residue N (p (i 0)) * residue N invP0 = 1 := by
      rw [← map_mul, hInvP0, map_one]
    have hne : residue N (p (i 0)) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
    exact eq_inv_of_mul_eq_one_right h1
  have huMem : (![residue N (u 0), residue N (u 1)] : K5Dir) ∈
      finiteScalarDirectionDomain pkg.rep.directionRadius := by
    have hEq : (![residue N (u 0), residue N (u 1)] : K5Dir) =
        ![residue N (p (i 1)) / residue N (p (i 0)), residue N (p (i 2)) / residue N (p (i 0))] := by
      funext k
      fin_cases k <;> simp [u, map_mul, hResInv, div_eq_mul_inv]
    exact hEq.symm ▸ hpRes
  obtain ⟨θ, ⟨hθU, hθEq⟩, hθUniq⟩ := p52_hensel_invert N
    (fun p : ℂ × K5Dir => prop52SegreAffineC pkg.rep.scalar σ p.1 x p.2)
    (finiteScalarDirectionDomain pkg.rep.directionRadius) hOp hAffA hAff0 u huMem
  have hAffMul (θ' : Fin 2 → JetAlgebra N)
      (hθ'U : (![residue N (θ' 0), residue N (θ' 1)] : K5Dir) ∈ finiteScalarDirectionDomain pkg.rep.directionRadius)
      (k : Fin 2) :
      jetTrunc N (fun e => prop52SegreAffineC pkg.rep.scalar σ e x ![jetLift N (θ' 0) e, jetLift N (θ' 1) e] k) *
        prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i 0) =
        prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i (if k = 0 then 1 else 2)) := by
    let q : ℂ → K5Dir := fun e => ![jetLift N (θ' 0) e, jetLift N (θ' 1) e]
    have hqA : AnalyticAt ℂ q 0 := analyticAt_pi_iff.mpr fun j => by fin_cases j <;> exact p52_jetLift_analyticAt_2 N _ 0
    have hq0 : q 0 = ![residue N (θ' 0), residue N (θ' 1)] := by
      funext j; fin_cases j <;> exact C_5_moser_stage_moving_point_v1.1 N _
    have hAffK : AnalyticAt ℂ (fun e => prop52SegreAffineC pkg.rep.scalar σ e x (q e) k) 0 := by
      have h1 : AnalyticAt ℂ (fun p : ℂ × K5Dir => prop52SegreAffineC pkg.rep.scalar σ p.1 x p.2 k) ((0 : ℂ), q 0) :=
        ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).analyticAt _).comp_of_eq (hAffA (q 0) (hq0.symm ▸ hθ'U)) rfl
      exact h1.comp_of_eq (analyticAt_id.prod hqA) rfl
    have hCov0A : AnalyticAt ℂ (fun e => prop52SkyCovectorC pkg.rep.scalar σ e x (q e) (i 0)) 0 :=
      (hCovSliceA (q 0) (hq0.symm ▸ hθ'U) (i 0)).comp_of_eq (analyticAt_id.prod hqA) rfl
    change jetTrunc N (fun e => prop52SegreAffineC pkg.rep.scalar σ e x (q e) k) *
        jetTrunc N (fun e => prop52SkyCovectorC pkg.rep.scalar σ e x (q e) (i 0)) = _
    rw [← (C_6_jet_trunc_ring_hom N _ _ hAffK hCov0A).2.1]
    have hNe0 : ∀ᶠ e in 𝓝 (0 : ℂ), prop52SkyCovectorC pkg.rep.scalar σ e x (q e) (i 0) ≠ 0 := by
      apply hCov0A.continuousAt.eventually_ne
      rw [hq0, prop52_covector_at_zero C flat pkg.rep σ x hxBase _ hθ'U 0]
      exact one_ne_zero
    have hEv : (fun e => prop52SegreAffineC pkg.rep.scalar σ e x (q e) k *
          prop52SkyCovectorC pkg.rep.scalar σ e x (q e) (i 0)) =ᶠ[𝓝 0]
        fun e => prop52SkyCovectorC pkg.rep.scalar σ e x (q e) (i (if k = 0 then 1 else 2)) := by
      filter_upwards [hNe0] with e he
      unfold prop52SegreAffineC
      fin_cases k <;> exact div_mul_cancel₀ _ he
    unfold prop52SkyCovectorEval jetTrunc jetTruncPoly
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    simp only [ampTaylorCoeff, hEv.iteratedDeriv_eq m]
    rfl
  refine ⟨θ, ⟨hθU, ?_⟩, ?_⟩
  · obtain ⟨hEll0U, hEllNull⟩ := hNullEval θ hθU
    obtain ⟨v0, hv0⟩ := hEll0U
    let c : JetAlgebra N := p (i 0) * (v0⁻¹ : (JetAlgebra N)ˣ)
    have hcUnit : IsUnit c := by
      dsimp only [c]; rw [← hu0]; exact (u0 * v0⁻¹).isUnit
    have hScale : ∀ a : Index, p a = c * prop52SkyCovectorEval pkg.rep.scalar σ x θ a := by
      let p₂ : Index → JetAlgebra N := fun a => c * prop52SkyCovectorEval pkg.rep.scalar σ x θ a
      have hp2Null : dotProduct p₂ (G.mulVec p₂) = 0 := by
        have hEq : dotProduct p₂ (G.mulVec p₂) =
            c * c * dotProduct (prop52SkyCovectorEval pkg.rep.scalar σ x θ)
              (G.mulVec (prop52SkyCovectorEval pkg.rep.scalar σ x θ)) := by
          simp only [p₂, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
        rw [hEq, hEllNull, mul_zero]
      have h0eq : p (i 0) = p₂ (i 0) := by
        dsimp only [p₂, c]
        rw [← hv0, mul_assoc, v0.inv_mul, mul_one]
      have h1eq : p (i 1) = p₂ (i 1) := by
        have hm := hAffMul θ hθU 0
        rw [hθEq 0] at hm
        dsimp only [p₂, c]
        have hEq1 : u 0 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0) =
            prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 1) := by simpa using hm
        calc
          p (i 1) = p (i 0) * (p (i 1) * invP0) := by
            rw [mul_comm (p (i 1)) invP0, ← mul_assoc, hInvP0, one_mul]
          _ = p (i 0) * ((v0⁻¹ : (JetAlgebra N)ˣ) * (u 0 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0))) := by
            change p (i 0) * (p (i 1) * invP0) =
              p (i 0) * ((v0⁻¹ : (JetAlgebra N)ˣ) * (p (i 1) * invP0 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0)))
            rw [← hv0]
            have : ((v0⁻¹ : (JetAlgebra N)ˣ) : JetAlgebra N) * (p (i 1) * invP0 * (v0 : JetAlgebra N)) =
                p (i 1) * invP0 := by
              rw [mul_comm (p (i 1) * invP0) (v0 : JetAlgebra N), ← mul_assoc, v0.inv_mul, one_mul]
            rw [this]
          _ = p (i 0) * (v0⁻¹ : (JetAlgebra N)ˣ) * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 1) := by
            rw [hEq1, mul_assoc]
      have h2eq : p (i 2) = p₂ (i 2) := by
        have hm := hAffMul θ hθU 1
        rw [hθEq 1] at hm
        dsimp only [p₂, c]
        have hEq2 : u 1 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0) =
            prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 2) := by simpa using hm
        calc
          p (i 2) = p (i 0) * (p (i 2) * invP0) := by
            rw [mul_comm (p (i 2)) invP0, ← mul_assoc, hInvP0, one_mul]
          _ = p (i 0) * ((v0⁻¹ : (JetAlgebra N)ˣ) * (u 1 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0))) := by
            change p (i 0) * (p (i 2) * invP0) =
              p (i 0) * ((v0⁻¹ : (JetAlgebra N)ˣ) * (p (i 2) * invP0 * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0)))
            rw [← hv0]
            have : ((v0⁻¹ : (JetAlgebra N)ˣ) : JetAlgebra N) * (p (i 2) * invP0 * (v0 : JetAlgebra N)) =
                p (i 2) * invP0 := by
              rw [mul_comm (p (i 2) * invP0) (v0 : JetAlgebra N), ← mul_assoc, v0.inv_mul, one_mul]
            rw [this]
          _ = p (i 0) * (v0⁻¹ : (JetAlgebra N)ˣ) * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 2) := by
            rw [hEq2, mul_assoc]
      exact congrFun (p52_null_fourth_coord_unique σ G hSymmG hResG p p₂ h0eq (hu0 ▸ u0.isUnit) h1eq h2eq hpNull hp2Null)
    refine ⟨c, ⟨hcUnit, hScale⟩, ?_⟩
    intro c' ⟨_, hc'⟩
    have hEq0 : c' * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0) =
        c * prop52SkyCovectorEval pkg.rep.scalar σ x θ (i 0) :=
      (hc' (i 0)).symm.trans (hScale (i 0))
    have hCancel := congrArg (· * ((v0⁻¹ : (JetAlgebra N)ˣ) : JetAlgebra N)) hEq0
    simpa only [← hv0, mul_assoc, v0.mul_inv, mul_one] using hCancel
  · intro θ' ⟨hθ'U, c', ⟨hc'U, hc'Eq⟩, _⟩
    apply hθUniq θ'
    refine ⟨hθ'U, ?_⟩
    intro k
    obtain ⟨hEll0U', _⟩ := hNullEval θ' hθ'U
    have hm := hAffMul θ' hθ'U k
    have hMul : (jetTrunc N (fun e => prop52SegreAffineC pkg.rep.scalar σ e x
          ![jetLift N (θ' 0) e, jetLift N (θ' 1) e] k)) *
          (c' * prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i 0)) =
        u k * (c' * prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i 0)) := by
      have hL : (jetTrunc N (fun e => prop52SegreAffineC pkg.rep.scalar σ e x
            ![jetLift N (θ' 0) e, jetLift N (θ' 1) e] k)) *
            (c' * prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i 0)) =
          c' * prop52SkyCovectorEval pkg.rep.scalar σ x θ' (i (if k = 0 then 1 else 2)) := by
        rw [mul_left_comm, hm]
      rw [hL, ← hc'Eq (i 0), ← hc'Eq (i (if k = 0 then 1 else 2))]
      fin_cases k
      · change p (i 1) = p (i 1) * invP0 * p (i 0)
        rw [mul_assoc, hInvP0', mul_one]
      · change p (i 2) = p (i 2) * invP0 * p (i 0)
        rw [mul_assoc, hInvP0', mul_one]
    obtain ⟨w, hw⟩ := hc'U.mul hEll0U'
    have hCancel := congrArg (· * ((w⁻¹ : (JetAlgebra N)ˣ) : JetAlgebra N)) hMul
    simpa only [← hw, mul_assoc, w.mul_inv, mul_one] using hCancel



@[expose] public section

theorem S_5_2_segre_embedding_v1_v1
    (h_1 : T_5_ft8_eikonal_incidence_v1)
    (h_2 : T_5_jet_coeff_basic)
    (h_3 : T_5_jet_highest_mul)
    (h_4 : T_5_jet_lift)
    (h_5 : T_5_moser_actual_stage_rows_v1)
    (h_6 : T_5_moser_adjacent_point_restriction_v1)
    (h_7 : T_5_moser_flat_reference_cover_v1)
    (h_8 : T_5_moser_scalar_residue_v1)
    (h_9 : T_5_moser_stage_moving_point_v1)
    (h_10 : T_6_amp_coeff_spatial_deriv)
    (h_11 : T_6_jet_coeff_trunc_formula)
    (h_12 : T_6_jet_multivariate_comp_inner)
    (h_13 : T_6_jet_multivariate_comp_lift)
    (h_14 : T_6_jet_trunc_lift)
    (h_15 : T_6_jet_trunc_residue)
    (h_16 : T_6_jet_trunc_ring_hom)
    (h_17 : T_6_jet_trunc_truncate)
    (h_18 : T_p1p1_cech_H1_vanish) :
    T_5_2_segre_embedding_v1 := by
  have : SegreEmbHyp T_5_ft8_eikonal_incidence_v1 := ⟨h_1⟩
  have : SegreEmbHyp T_5_jet_coeff_basic := ⟨h_2⟩
  have : SegreEmbHyp T_5_jet_highest_mul := ⟨h_3⟩
  have : SegreEmbHyp T_5_jet_lift := ⟨h_4⟩
  have : SegreEmbHyp T_5_moser_actual_stage_rows_v1 := ⟨h_5⟩
  have : SegreEmbHyp T_5_moser_adjacent_point_restriction_v1 := ⟨h_6⟩
  have : SegreEmbHyp T_5_moser_flat_reference_cover_v1 := ⟨h_7⟩
  have : SegreEmbHyp T_5_moser_scalar_residue_v1 := ⟨h_8⟩
  have : SegreEmbHyp T_5_moser_stage_moving_point_v1 := ⟨h_9⟩
  have : SegreEmbHyp T_6_amp_coeff_spatial_deriv := ⟨h_10⟩
  have : SegreEmbHyp T_6_jet_coeff_trunc_formula := ⟨h_11⟩
  have : SegreEmbHyp T_6_jet_multivariate_comp_inner := ⟨h_12⟩
  have : SegreEmbHyp T_6_jet_multivariate_comp_lift := ⟨h_13⟩
  have : SegreEmbHyp T_6_jet_trunc_lift := ⟨h_14⟩
  have : SegreEmbHyp T_6_jet_trunc_residue := ⟨h_15⟩
  have : SegreEmbHyp T_6_jet_trunc_ring_hom := ⟨h_16⟩
  have : SegreEmbHyp T_6_jet_trunc_truncate := ⟨h_17⟩
  have : SegreEmbHyp T_p1p1_cech_H1_vanish := ⟨h_18⟩
  refine ⟨fun u hu => prop52_isUnit_of_residue_ne_zero u hu,
    fun R R' hR' hRR' => prop52_polarized_type_H1_vanish R R' hR' hRR',
    fun C flat rep σ x hx θ hθ k => prop52_covector_at_zero C flat rep σ x hx θ hθ k,
    fun P C good flat logs points rep σ x hx θ hθ =>
      prop52_skyLift_analyticAt P C good flat logs points rep σ x hx θ hθ,
    prop52_covector_analyticAt,
    fun P C good flat logs points rep x hx =>
      prop52_complete_O11_system P C good flat logs points rep x hx,
    fun f σ e x θ hF => prop52_legendrian_contact_pullback f σ e x θ hF,
    fun C flat rep σ x hx θ hθ => prop52_segre_unit_minors C flat rep σ x hx θ hθ,
    fun P C good flat logs points rep rM hLe hAtZero hSymm hAnalytic hEik x hx σ =>
      prop52_fiberwise_segre_isomorphism P C good flat logs points
        ⟨rep, rM, hLe, hAtZero, hSymm, hAnalytic, hEik⟩ x hx σ⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
