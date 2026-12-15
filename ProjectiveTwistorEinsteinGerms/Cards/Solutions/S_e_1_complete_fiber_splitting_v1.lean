module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_complete_fiber_splitting
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_coboundary_contour_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem E.1 (Stage 2): Curved contour-derivative identity and §E.1 complete-fiber splitting
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open ActualMatrixGaugeCurvature ActualCoordinateCalculus ActualMetricCovariantSlotCommutator
open SpinConnectionAlgebra
open scoped BigOperators Matrix Topology ContDiff

private theorem e1_clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ L₂ : E →L[ℂ] F) (v : E) :
    (L₁ + L₂) v = L₁ v + L₂ v := rfl

private theorem e1_clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (L : E →L[ℂ] F) (v : E) :
    (c • L) v = c • L v := rfl

private theorem e1_two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem e1_ci_add {f g : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (fun ζ => f ζ + g ζ) 0 1 := hf.add hg

private theorem e1_ci_sub {f g : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (fun ζ => f ζ - g ζ) 0 1 := hf.sub hg

private theorem e1_ci_neg {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    CircleIntegrable (fun ζ => -f ζ) 0 1 := hf.neg

private theorem e1_circleIntegral_neg (f : ℂ → ℂ) :
    (∮ ζ in C(0, 1), -f ζ) = -(∮ ζ in C(0, 1), f ζ) := by
  unfold circleIntegral
  simp only [smul_neg, intervalIntegral.integral_neg]

/-! ### Part 1: Frame connection analyticity and `η`-skewness -/

private theorem e1_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * g x * E x = metric) : (E x).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz] at h
  simp only [zero_mul, mul_zero] at h
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm

private theorem e1_frameConn_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) :
    AnalyticEntries (fun y => e1FrameConnMatrix g E y m) x := by
  have hgA := (hg.2.2 x hx).1
  have hdet := (hg.2.2 x hx).2.1
  have hEA := (hE.2 x hx).1
  have hO := (hE.2 x hx).2.1
  have hInv : AnalyticEntries (fun y => (E y)⁻¹) x := fun i j =>
    AnalyticMatrixInverse.analyticAt_inverse_component E hEA (e1_frame_det_ne_zero g E x hO) i j
  have hPart : AnalyticEntries (matrixPartial m E) x := fun i j =>
    analytic_coordPartial_at (fun y => E y i j) x (hEA i j) m
  have hConn : AnalyticEntries (fun y => e1CoordConnMatrix g y m) x := fun r c =>
    analyticAt_connection g x hgA hdet m c r
  have hSum : AnalyticEntries (fun y => matrixPartial m E y + e1CoordConnMatrix g y m * E y) x :=
    fun i j => (hPart i j).fun_add (analyticEntries_mul _ E x hConn hEA i j)
  exact analyticEntries_mul _ _ x hInv hSum

private theorem e1_frameConn_etaSkew (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) :
    EtaSkew (e1FrameConnMatrix g E x m) := by
  have hgA := (hg.2.2 x hx).1
  have hdet := (hg.2.2 x hx).2.1
  have hEA := (hE.2 x hx).1
  have hO := (hE.2 x hx).2.1
  have hSymNear : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hg.2.2 y hy).2.2.1)
  have hONear : (fun y => (E y)ᵀ * g y * E y) =ᶠ[𝓝 x] (fun _ => metric) :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hE.2 y hy).2.1)
  have hET : AnalyticEntries (fun y => (E y)ᵀ) x := fun i j => hEA j i
  have hZero : matrixPartial m (fun y => (E y)ᵀ * g y * E y) x = 0 := by
    rw [partial_congr hONear m]
    ext i j
    change coordPartial m (fun _ => metric i j) x = 0
    simp [coordPartial]
  have hProd : matrixPartial m (fun y => (E y)ᵀ * g y * E y) x =
      (matrixPartial m E x)ᵀ * g x * E x +
        (E x)ᵀ * matrixPartial m g x * E x +
        (E x)ᵀ * g x * matrixPartial m E x := by
    rw [partial_mul (fun y => (E y)ᵀ * g y) E x (analyticEntries_mul _ g x hET hgA) hEA m,
      partial_mul (fun y => (E y)ᵀ) g x hET hgA m]
    have hT : matrixPartial m (fun y => (E y)ᵀ) x = (matrixPartial m E x)ᵀ := rfl
    rw [hT, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]
  have hInv : g x * ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hMetricCompat : matrixPartial m g x =
      (e1CoordConnMatrix g x m)ᵀ * g x + g x * e1CoordConnMatrix g x m := by
    ext b c
    have hlow1 := CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hInv m b c
    have hlow2 := CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hInv m c b
    have hmc := CoordinateCurvature.lowerConnection_metric_compatibility (metricFirst g x)
      (fun i j k => by
        change coordPartial i (fun y => g y j k) x = coordPartial i (fun y => g y k j) x
        exact coordPartial_congr (hSymNear.mono (fun y hy => hy j k)) i) m b c
    rw [← hlow1, ← hlow2] at hmc
    change metricFirst g x m b c =
      (∑ r, e1CoordConnMatrix g x m r b * g x r c) + ∑ r, g x b r * e1CoordConnMatrix g x m r c
    rw [← hmc]
    have hs1 : (∑ r, g x c r * connection g (ordinaryMetricInverse g) x m b r) =
        ∑ r, e1CoordConnMatrix g x m r b * g x r c := by
      apply Finset.sum_congr rfl; intro r _
      rw [(hg.2.2 x hx).2.2.1 c r]
      change g x r c * e1CoordConnMatrix g x m r b = e1CoordConnMatrix g x m r b * g x r c
      ring
    rw [hs1]
    rfl
  rw [hMetricCompat] at hProd
  have hEinv : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr (e1_frame_det_ne_zero g E x hO))
  have hCov : matrixPartial m E x + e1CoordConnMatrix g x m * E x =
      E x * e1FrameConnMatrix g E x m := by
    unfold e1FrameConnMatrix
    rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
  have hCovT : (matrixPartial m E x)ᵀ + (E x)ᵀ * (e1CoordConnMatrix g x m)ᵀ =
      (e1FrameConnMatrix g E x m)ᵀ * (E x)ᵀ := by
    have ht := congrArg Matrix.transpose hCov
    simpa only [Matrix.transpose_add, Matrix.transpose_mul] using ht
  have hEq0 : (e1FrameConnMatrix g E x m)ᵀ * metric + metric * e1FrameConnMatrix g E x m = 0 := by
    have h1 : (e1FrameConnMatrix g E x m)ᵀ * ((E x)ᵀ * g x * E x) +
        ((E x)ᵀ * g x * E x) * e1FrameConnMatrix g E x m =
        matrixPartial m (fun y => (E y)ᵀ * g y * E y) x := by
      rw [hProd]
      calc (e1FrameConnMatrix g E x m)ᵀ * ((E x)ᵀ * g x * E x) +
            ((E x)ᵀ * g x * E x) * e1FrameConnMatrix g E x m
          = ((e1FrameConnMatrix g E x m)ᵀ * (E x)ᵀ) * g x * E x +
            (E x)ᵀ * g x * (E x * e1FrameConnMatrix g E x m) := by
              simp only [Matrix.mul_assoc]
        _ = ((matrixPartial m E x)ᵀ + (E x)ᵀ * (e1CoordConnMatrix g x m)ᵀ) * g x * E x +
            (E x)ᵀ * g x * (matrixPartial m E x + e1CoordConnMatrix g x m * E x) := by
              rw [hCovT, hCov]
        _ = (matrixPartial m E x)ᵀ * g x * E x +
            (E x)ᵀ * ((e1CoordConnMatrix g x m)ᵀ * g x + g x * e1CoordConnMatrix g x m) * E x +
            (E x)ᵀ * g x * matrixPartial m E x := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
              abel
    rw [hO, hZero] at h1
    exact h1
  intro i j
  have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hEq0
  change (∑ k, e1FrameConnMatrix g E x m k i * metric k j) +
      (∑ k, metric i k * e1FrameConnMatrix g E x m k j) = 0 at hij
  rw [← hij]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  ring

private theorem e1_primedSpinConn_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) (p q : SpinIndex) :
    AnalyticAt ℂ (fun y => e1PrimedSpinConn g E y m p q) x := by
  unfold e1PrimedSpinConn SpinConnectionAlgebra.beta
  have hF := e1_frameConn_analytic Λ g ρ E hg hE x hx m
  refine analyticAt_const.fun_mul ?_
  exact Finset.analyticAt_fun_sum Finset.univ (fun c _ => hF (c, p) (c, q))

private theorem e1_primedSpinConnDir_traceFree (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (v : Point) :
    TraceFree (e1PrimedSpinConnDir g E x v) := by
  unfold TraceFree e1PrimedSpinConnDir
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  rw [← Finset.mul_sum]
  have ht : (∑ a : SpinIndex, e1PrimedSpinConn g E x m a a) = 0 :=
    trace_beta _ (e1_frameConn_etaSkew Λ g ρ E hg hE x hx m)
  rw [ht, mul_zero]

/-! ### Part 2: Elementary spinor and alpha-field algebraic identities -/

private theorem e1_alphaPiUp_eq (a : Bool) (ζ : ℂ) :
    e1AlphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    e1AlphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;>
    simp [e1AlphaPiUp, e1AlphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem e1_alphaSpinQuad_eq (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;>
    simp [e1AlphaSpinQuad, e1AlphaPiLow, e1_alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem e1_alphaSpinQuad_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad (c • B) a ζ = c * e1AlphaSpinQuad B a ζ := by
  simp only [e1AlphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  apply Finset.sum_congr rfl; intro B' _
  ring

private theorem e1_alphaSpinQuad_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad (B₁ + B₂) a ζ = e1AlphaSpinQuad B₁ a ζ + e1AlphaSpinQuad B₂ a ζ := by
  simp only [e1AlphaSpinQuad, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem e1_alphaLineAlpha_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    e1AlphaLineAlpha (c • B) a ζ = c * e1AlphaLineAlpha B a ζ := by
  cases a <;> simp only [e1AlphaLineAlpha, Matrix.smul_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem e1_alphaLineAlpha_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    e1AlphaLineAlpha (B₁ + B₂) a ζ = e1AlphaLineAlpha B₁ a ζ + e1AlphaLineAlpha B₂ a ζ := by
  cases a <;> simp only [e1AlphaLineAlpha, Matrix.add_apply,
    Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem e1_primedSpinConnDir_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (c : ℂ) (v : Point) :
    e1PrimedSpinConnDir g E x (c • v) = c • e1PrimedSpinConnDir g E x v := by
  simp only [e1PrimedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem e1_primedSpinConnDir_add (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x u v : Point) :
    e1PrimedSpinConnDir g E x (u + v) =
      e1PrimedSpinConnDir g E x u + e1PrimedSpinConnDir g E x v := by
  simp only [e1PrimedSpinConnDir, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem e1_alphaSpaceVec_north (E : Point → Matrix Index Index ℂ) (A : SpinIndex)
    (x : Point) (ζ : ℂ) :
    e1AlphaSpaceVec E false A (x, ζ) =
      (-ζ) • e1FrameVec E x A 0 + e1FrameVec E x A 1 := by
  funext r
  unfold e1AlphaSpaceVec e1FrameVec
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, e1_alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte]
  fin_cases A <;> simp <;> ring

private theorem e1_alphaSpaceVec_chart (E : Point → Matrix Index Index ℂ) (A : SpinIndex)
    (x : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    e1AlphaSpaceVec E false A (x, ζ) = ζ • e1AlphaSpaceVec E true A (x, ζ⁻¹) := by
  funext r
  unfold e1AlphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, e1_alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte]
  fin_cases A <;> simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, mul_zero, add_zero, zero_add] <;>
    (have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ; linear_combination -E x r (_, 1) * h1)

private theorem e1_alphaSpinQuad_chart_inv (B : SpinMatrix) (ζ : ℂ) (hζ : ζ ≠ 0) :
    -(ζ⁻¹ ^ 2) * e1AlphaSpinQuad B false ζ = -e1AlphaSpinQuad B true ζ⁻¹ := by
  rw [e1_alphaSpinQuad_eq, e1_alphaSpinQuad_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  linear_combination -(B 1 1 - B 0 0) * ζ⁻¹ * h1 + B 1 0 * (ζ * ζ⁻¹ + 1) * h1

private theorem e1_alphaSpinQuad_div_eq_diff (B : SpinMatrix) (ζ : ℂ) (hζ : ζ ≠ 0) :
    ζ⁻¹ * e1AlphaSpinQuad B false ζ =
      e1AlphaLineAlpha B false ζ - e1AlphaLineAlpha B true ζ⁻¹ := by
  rw [e1_alphaSpinQuad_eq]
  simp only [e1AlphaLineAlpha, Bool.false_eq_true, ↓reduceIte]
  have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  linear_combination (B 1 1 - B 0 0) * h1 - B 1 0 * ζ * h1

/-! ### Part 3: Chart-change equivariance of `e1RelDerivL` (Clause 2) -/

private def e1ChartInv (p : Point × ℂ) : Point × ℂ := (p.1, p.2⁻¹)

private theorem e1_toSpan_comp_snd (c : ℂ) :
    (ContinuousLinearMap.toSpanSingleton ℂ c).comp (ContinuousLinearMap.snd ℂ Point ℂ) =
      c • ContinuousLinearMap.snd ℂ Point ℂ := by
  apply ContinuousLinearMap.ext; intro w
  change w.2 • c = c • w.2
  simp only [smul_eq_mul, mul_comm]

private theorem e1_hasFDerivAt_chartInv (x : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    HasFDerivAt e1ChartInv
      ((ContinuousLinearMap.fst ℂ Point ℂ).prod
        ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ)) (x, ζ) := by
  have h1 : HasFDerivAt (fun p : Point × ℂ => p.1) (ContinuousLinearMap.fst ℂ Point ℂ) (x, ζ) :=
    (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  have h2 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ
  have h2' : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ⁻¹ ^ 2)) ζ := by
    simpa only [inv_pow] using h2
  have h2f : HasFDerivAt (fun p : Point × ℂ => p.2⁻¹)
      ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
    have hc := h2'.hasFDerivAt.comp (x, ζ) (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    rwa [e1_toSpan_comp_snd] at hc
  exact h1.prodMk h2f

private theorem e1_fderiv_chartInv_alphaField (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (A : SpinIndex) (x : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    fderiv ℂ e1ChartInv (x, ζ) (e1AlphaField g E false A (x, ζ)) =
      ζ • e1AlphaField g E true A (x, ζ⁻¹) := by
  rw [(e1_hasFDerivAt_chartInv x ζ hζ).fderiv]
  apply Prod.ext
  · change e1AlphaSpaceVec E false A (x, ζ) = ζ • e1AlphaSpaceVec E true A (x, ζ⁻¹)
    exact e1_alphaSpaceVec_chart E A x ζ hζ
  · change (-(ζ⁻¹ ^ 2)) * (1 * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
        (e1AlphaSpaceVec E false A (x, ζ))) false ζ) =
      ζ * ((-1 : ℂ) * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
        (e1AlphaSpaceVec E true A (x, ζ⁻¹))) true ζ⁻¹)
    rw [e1_alphaSpaceVec_chart E A x ζ hζ, e1_primedSpinConnDir_smul, e1_alphaSpinQuad_smul]
    have hq := e1_alphaSpinQuad_chart_inv
      (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))) ζ hζ
    linear_combination ζ * hq

private theorem e1_relDerivL_chart_change (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {P : Set Point} {r₁ r₂ : ℝ} {w : ℤ} {fN fS : Point × ℂ → ℂ}
    (hP : IsOpen P) (hr₁ : 0 < r₁)
    (hfS : DifferentiableOn ℂ fS (P ×ˢ {ξ : ℂ | r₂⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < r₁⁻¹}))
    (hrel : ∀ x ∈ P, ∀ ζ : ℂ, r₁ < ‖ζ‖ → ‖ζ‖ < r₂ → fN (x, ζ) = ζ ^ w * fS (x, ζ⁻¹))
    {x : Point} (hx : x ∈ P) {ζ : ℂ} (hζ1 : r₁ < ‖ζ‖) (hζ2 : ‖ζ‖ < r₂) (A : SpinIndex) :
    e1RelDerivL g E false A w fN (x, ζ) =
      ζ ^ (w + 1) * e1RelDerivL g E true A w fS (x, ζ⁻¹) := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
  have hAnnN : IsOpen (P ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :=
    hP.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hAnnS : IsOpen (P ×ˢ {z : ℂ | r₂⁻¹ < ‖z‖ ∧ ‖z‖ < r₁⁻¹}) :=
    hP.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hmemN : (x, ζ) ∈ P ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := ⟨hx, hζ1, hζ2⟩
  have hmemS : (x, ζ⁻¹) ∈ P ×ˢ {z : ℂ | r₂⁻¹ < ‖z‖ ∧ ‖z‖ < r₁⁻¹} := by
    refine ⟨hx, ?_, ?_⟩
    · rw [norm_inv]; exact inv_strictAnti₀ (by linarith) hζ2
    · rw [norm_inv]; exact inv_strictAnti₀ hr₁ hζ1
  have hdS : DifferentiableAt ℂ fS (x, ζ⁻¹) := hfS.differentiableAt (hAnnS.mem_nhds hmemS)
  have hinv_d : HasFDerivAt e1ChartInv (fderiv ℂ e1ChartInv (x, ζ)) (x, ζ) :=
    (e1_hasFDerivAt_chartInv x ζ hζ0).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun p => fS (e1ChartInv p))
      ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1ChartInv (x, ζ))) (x, ζ) :=
    hdS.hasFDerivAt.comp (x, ζ) hinv_d
  have hpow : HasFDerivAt (fun p : Point × ℂ => p.2 ^ w)
      (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
    have hd : HasDerivAt (fun z : ℂ => z ^ w) ((w : ℂ) * ζ ^ (w - 1)) ζ :=
      hasDerivAt_zpow w ζ (Or.inl hζ0)
    have hc := hd.hasFDerivAt.comp (x, ζ) (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    rwa [e1_toSpan_comp_snd] at hc
  have hprod := hpow.fun_mul hcomp
  have hev : fN =ᶠ[𝓝 (x, ζ)] (fun p : Point × ℂ => p.2 ^ w * fS (e1ChartInv p)) :=
    Filter.Eventually.mono (hAnnN.mem_nhds hmemN) (fun p hp => hrel p.1 hp.1 p.2 hp.2.1 hp.2.2)
  have hfderiv_eq : fderiv ℂ fN (x, ζ) =
      ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1ChartInv (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) := by
    rw [hev.fderiv_eq, hprod.fderiv]
    rfl
  set LN := e1AlphaField g E false A (x, ζ)
  set LS := e1AlphaField g E true A (x, ζ⁻¹)
  set BN := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ))
  set BS := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
  have hBN : BN = ζ • BS := by
    show e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)) =
      ζ • e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
    rw [e1_alphaSpaceVec_chart E A x ζ hζ0, e1_primedSpinConnDir_smul]
  have hdζ : LN.2 = ζ * e1AlphaSpinQuad BS false ζ := by
    change 1 * e1AlphaSpinQuad BN false ζ = ζ * e1AlphaSpinQuad BS false ζ
    rw [one_mul, hBN, e1_alphaSpinQuad_smul]
  have hαN : e1AlphaLineAlpha BN false ζ = ζ * e1AlphaLineAlpha BS false ζ := by
    rw [hBN, e1_alphaLineAlpha_smul]
  have hsub : e1AlphaSpinQuad BS false ζ - ζ * e1AlphaLineAlpha BS false ζ =
      -(ζ * e1AlphaLineAlpha BS true ζ⁻¹) := by
    have hq := e1_alphaSpinQuad_div_eq_diff BS ζ hζ0
    have hz1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
    linear_combination ζ * hq - e1AlphaSpinQuad BS false ζ * hz1
  have hzp1 : ζ ^ (w - 1) * ζ = ζ ^ w := by
    rw [zpow_sub_one₀ hζ0, mul_assoc, inv_mul_cancel₀ hζ0, mul_one]
  have hzp2 : ζ ^ w * ζ = ζ ^ (w + 1) := (zpow_add_one₀ hζ0 w).symm
  have hfN_val : fN (x, ζ) = ζ ^ w * fS (x, ζ⁻¹) := hrel x hx ζ hζ1 hζ2
  unfold e1RelDerivL
  change fderiv ℂ fN (x, ζ) LN - (w : ℂ) * e1AlphaLineAlpha BN false ζ * fN (x, ζ) =
    ζ ^ (w + 1) * (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹))
  rw [hfderiv_eq]
  have happ : (ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1ChartInv (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ)) LN =
      ζ ^ w * (fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ e1ChartInv (x, ζ) LN)) +
        fS (x, ζ⁻¹) * ((w : ℂ) * ζ ^ (w - 1) * LN.2) := by
    change ζ ^ w * fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ e1ChartInv (x, ζ) LN) +
      fS (x, ζ⁻¹) * (((w : ℂ) * ζ ^ (w - 1)) * LN.2) = _
    ring
  rw [happ, e1_fderiv_chartInv_alphaField g E A x ζ hζ0, map_smul, smul_eq_mul,
    hfN_val, hdζ, hαN]
  linear_combination (w : ℂ) * fS (x, ζ⁻¹) * ζ ^ w * hsub +
    (w : ℂ) * fS (x, ζ⁻¹) * e1AlphaSpinQuad BS false ζ * hzp1 +
    (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹)) * hzp2

/-! ### Part 4: Differentiation under the circle integral and integration by parts -/

private theorem e1_circleMap_hasDerivAt (θ : ℝ) :
    HasDerivAt (circleMap 0 1) (deriv (circleMap 0 1) θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h0
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I))
      (Complex.exp ((θ : ℂ) * I) * I) θ := h1.cexp
  have h3 : (fun t : ℝ => Complex.exp ((t : ℂ) * I)) = circleMap 0 1 := by
    funext t; simp [circleMap]
  rw [h3] at h2
  rw [deriv_circleMap]
  simpa [circleMap] using h2

private theorem e1_circleIntegral_deriv_eq_zero (hOsgood : T_holo_osgood)
    {U : Set ℂ} {g : ℂ → ℂ} (hU : IsOpen U) (hsph : sphere (0 : ℂ) 1 ⊆ U)
    (hg : DifferentiableOn ℂ g U) :
    (∮ ζ in C(0, 1), deriv g ζ) = 0 := by
  have hA : AnalyticOnNhd ℂ g U := hOsgood ℂ U g hU hg
  have hd_cont : ContinuousOn (deriv g) U := fun z hz => (hA z hz).deriv.continuousAt.continuousWithinAt
  have hγ : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => g (circleMap 0 1 t))
        (deriv (circleMap 0 1) θ • deriv g (circleMap 0 1 θ)) θ := by
    intro θ _
    have h1 := e1_circleMap_hasDerivAt θ
    have h2 : HasDerivAt g (deriv g (circleMap 0 1 θ)) (circleMap 0 1 θ) :=
      (hg.differentiableAt (hU.mem_nhds (hsph (hγ θ)))).hasDerivAt
    exact h2.scomp θ h1
  have hcont_int : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ • deriv g (circleMap 0 1 θ)) := by
    have hc1 : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ) := by
      have : (fun θ : ℝ => deriv (circleMap 0 1) θ) = fun θ => circleMap 0 1 θ * I :=
        funext (fun θ => deriv_circleMap 0 1 θ)
      rw [this]
      exact (continuous_circleMap 0 1).mul continuous_const
    have hc2 : Continuous (fun θ : ℝ => deriv g (circleMap 0 1 θ)) :=
      hd_cont.comp_continuous (continuous_circleMap 0 1) (fun θ => hsph (hγ θ))
    exact hc1.smul hc2
  unfold circleIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_int.intervalIntegrable _ _)]
  have hend : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  rw [hend, sub_self]

private theorem e1_fderiv_circleIntegral (hIntFDeriv : T_holo_interval_integral_fderiv)
    {P : Set Point} {R : ℝ} {F : Point × ℂ → ℂ} {w : ℂ → ℂ}
    (hP : IsOpen P) (hR : 1 < R) (hw : Continuous w)
    (hF : DifferentiableOn ℂ F (P ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}))
    {x : Point} (hx : x ∈ P) (v : Point) :
    fderiv ℂ (fun y : Point => ∮ ζ in C(0, 1), w ζ * F (y, ζ)) x v =
      ∮ ζ in C(0, 1), w ζ * fderiv ℂ (fun y : Point => F (y, ζ)) x v := by
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hγ : ∀ θ : ℝ, circleMap 0 1 θ ∈ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R} := fun θ => by
    have h1 : ‖circleMap 0 1 θ‖ = 1 := mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ)
    exact ⟨by rw [h1]; exact hRinv, by rw [h1]; exact hR⟩
  have hderiv_circ : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ) := by
    have : (fun θ : ℝ => deriv (circleMap 0 1) θ) = fun θ => circleMap 0 1 θ * I :=
      funext (fun θ => deriv_circleMap 0 1 θ)
    rw [this]
    exact (continuous_circleMap 0 1).mul continuous_const
  set Φ : Point → ℝ → ℂ :=
    fun y θ => deriv (circleMap 0 1) θ • (w (circleMap 0 1 θ) * F (y, circleMap 0 1 θ))
  have hΦ_cont : ContinuousOn (fun p : Point × ℝ => Φ p.1 p.2)
      (P ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun p : Point × ℝ => deriv (circleMap 0 1) p.2)
        (P ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := (hderiv_circ.comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun p : Point × ℝ => w (circleMap 0 1 p.2))
        (P ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      ((hw.comp (continuous_circleMap 0 1)).comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : Point × ℝ => F (p.1, circleMap 0 1 p.2))
        (P ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      hF.continuousOn.comp
        (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, hγ p.2⟩)
    exact h1.smul (h2.mul h3)
  have hΦ_diff : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), DifferentiableOn ℂ (fun y => Φ y θ) P := by
    intro θ _
    have hFθ : DifferentiableOn ℂ (fun y : Point => F (y, circleMap 0 1 θ)) P :=
      hF.comp (differentiable_id.prodMk (differentiable_const (circleMap 0 1 θ))).differentiableOn
        (fun y hy => ⟨hy, hγ θ⟩)
    exact (differentiableOn_const (deriv (circleMap 0 1) θ)).smul
      ((differentiableOn_const (w (circleMap 0 1 θ))).mul hFθ)
  have hres := (hIntFDeriv Point P Φ 0 (2 * Real.pi) hP (by positivity) hΦ_cont hΦ_diff).2 x hx v
  change fderiv ℂ (fun y : Point => ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ y θ) x v =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ • (w (circleMap 0 1 θ) * fderiv ℂ (fun y => F (y, circleMap 0 1 θ)) x v)
  rw [hres]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hFθ : DifferentiableAt ℂ (fun y : Point => F (y, circleMap 0 1 θ)) x :=
    (hF.comp (differentiable_id.prodMk (differentiable_const (circleMap 0 1 θ))).differentiableOn
      (fun y hy => ⟨hy, hγ θ⟩)).differentiableAt (hP.mem_nhds hx)
  have h1 : HasFDerivAt (fun y : Point => Φ y θ)
      ((deriv (circleMap 0 1) θ * w (circleMap 0 1 θ)) •
        fderiv ℂ (fun y : Point => F (y, circleMap 0 1 θ)) x) x := by
    have hmul := hFθ.hasFDerivAt.const_mul (deriv (circleMap 0 1) θ * w (circleMap 0 1 θ))
    have heq : (fun y : Point => Φ y θ) =
        fun y => (deriv (circleMap 0 1) θ * w (circleMap 0 1 θ)) * F (y, circleMap 0 1 θ) := by
      funext y; simp [Φ, smul_eq_mul, mul_assoc]
    rw [heq]
    exact hmul
  rw [h1.fderiv]
  change (deriv (circleMap 0 1) θ * w (circleMap 0 1 θ)) *
      fderiv ℂ (fun y => F (y, circleMap 0 1 θ)) x v =
    deriv (circleMap 0 1) θ * (w (circleMap 0 1 θ) * fderiv ℂ (fun y => F (y, circleMap 0 1 θ)) x v)
  ring

private theorem e1_fderiv_prod_split {F : Point × ℂ → ℂ} {x : Point} {ζ : ℂ}
    (hF : DifferentiableAt ℂ F (x, ζ)) (v : Point) (dζ : ℂ) :
    fderiv ℂ F (x, ζ) (v, dζ) =
      fderiv ℂ (fun y => F (y, ζ)) x v + dζ * deriv (fun t => F (x, t)) ζ := by
  have h1 : HasFDerivAt (fun y : Point => F (y, ζ))
      ((fderiv ℂ F (x, ζ)).comp (ContinuousLinearMap.inl ℂ Point ℂ)) x := by
    have hinl : HasFDerivAt (fun y : Point => (y, ζ)) (ContinuousLinearMap.inl ℂ Point ℂ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const ζ x)
    exact hF.hasFDerivAt.comp x hinl
  have h2 : HasDerivAt (fun t : ℂ => F (x, t)) (fderiv ℂ F (x, ζ) (0, 1)) ζ := by
    have hinr : HasDerivAt (fun t : ℂ => (x, t)) ((0 : Point), (1 : ℂ)) ζ :=
      (hasDerivAt_const ζ x).prodMk (hasDerivAt_id ζ)
    exact hF.hasFDerivAt.comp_hasDerivAt ζ hinr
  have hsum : (v, dζ) = (v, (0 : ℂ)) + dζ • ((0 : Point), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  rw [hsum, map_add, map_smul, smul_eq_mul, h1.fderiv, h2.deriv]
  rfl

/-! ### Part 5: Universal curved contour-derivative identity (Clause 3) -/

private def e1SpinCount4 (B : Fin 4 → SpinIndex) : ℕ := ∑ i : Fin 4, (B i : ℕ)

private def e1SpinCount3 (B : Fin 3 → SpinIndex) : ℕ := ∑ i : Fin 3, (B i : ℕ)

private theorem e1SpinCount4_lt_five (B : Fin 4 → SpinIndex) : e1SpinCount4 B < 5 := by
  have hle : ∀ i : Fin 4, (B i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (B i).isLt
  calc e1SpinCount4 B = ∑ i : Fin 4, (B i : ℕ) := rfl
    _ ≤ ∑ _i : Fin 4, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hle i)
    _ = 4 := by simp
    _ < 5 := by omega

private theorem e1SpinCount3_lt_four (B : Fin 3 → SpinIndex) : e1SpinCount3 B < 4 := by
  have hle : ∀ i : Fin 3, (B i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (B i).isLt
  calc e1SpinCount3 B = ∑ i : Fin 3, (B i : ℕ) := rfl
    _ ≤ ∑ _i : Fin 3, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hle i)
    _ = 3 := by simp
    _ < 4 := by omega

private theorem e1_prod_piLow4_eq_pow (B : Fin 4 → SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ e1SpinCount4 B := by
  have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i; generalize B i = bi; fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e1SpinCount4
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private theorem e1_prod_piLow3_eq_pow (B : Fin 3 → SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) = ζ ^ e1SpinCount3 B := by
  have h1 : ∀ i : Fin 3, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i; generalize B i = bi; fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e1SpinCount3
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private theorem e1_vecCons4_val {α : Type*} (a b0 b1 b2 : α) :
    Matrix.vecCons a ![b0, b1, b2] 0 = a ∧
    Matrix.vecCons a ![b0, b1, b2] 1 = b0 ∧
    Matrix.vecCons a ![b0, b1, b2] 2 = b1 ∧
    Matrix.vecCons a ![b0, b1, b2] 3 = b2 := ⟨rfl, rfl, rfl, rfl⟩

/-- Exact algebraic polynomial identity matching the integration-by-parts spin-connection kernel
against the covariant derivative of a symmetric 4-spinor for every `B : Fin 3 → SpinIndex`. -/
private theorem e1_ibp_poly_identity (B0 B1 : SpinMatrix) (h0 : TraceFree B0) (h1 : TraceFree B1)
    (B : Fin 3 → SpinIndex) (ζ : ℂ) :
    let m := e1SpinCount3 B
    let dq0 := deriv (fun t : ℂ => t ^ (m + 1) * e1AlphaSpinQuad B0 false t) ζ
    let dq1 := deriv (fun t : ℂ => t ^ m * e1AlphaSpinQuad B1 false t) ζ
    (dq0 - dq1 + 6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) =
      -(∑ k : Fin 4, ∑ C' : SpinIndex,
          B1 C' (Matrix.vecCons 0 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) +
      (∑ k : Fin 4, ∑ C' : SpinIndex,
          B0 C' (Matrix.vecCons 1 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i))) := by
  have ht0 : B0 0 0 + B0 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using h0
  have ht1 : B1 0 0 + B1 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using h1
  have hderiv_poly : ∀ (M : SpinMatrix) (n : ℕ),
      deriv (fun t : ℂ => t ^ n * e1AlphaSpinQuad M false t) ζ =
        (n : ℂ) * ζ ^ (n - 1) * M 0 1 +
        ((n + 1 : ℕ) : ℂ) * ζ ^ n * (M 1 1 - M 0 0) -
        ((n + 2 : ℕ) : ℂ) * ζ ^ (n + 1) * M 1 0 := by
    intro M n
    have hfn : (fun t : ℂ => t ^ n * e1AlphaSpinQuad M false t) =
        fun t : ℂ => M 0 1 * t ^ n + (M 1 1 - M 0 0) * t ^ (n + 1) - M 1 0 * t ^ (n + 2) := by
      funext t
      rw [e1_alphaSpinQuad_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℂ => M 0 1 * t ^ n) (M 0 1 * ((n : ℂ) * ζ ^ (n - 1))) ζ :=
      (hasDerivAt_pow n ζ).const_mul (M 0 1)
    have hd2 : HasDerivAt (fun t : ℂ => (M 1 1 - M 0 0) * t ^ (n + 1))
        ((M 1 1 - M 0 0) * (((n + 1 : ℕ) : ℂ) * ζ ^ n)) ζ := by
      have h := (hasDerivAt_pow (n + 1) ζ).const_mul (M 1 1 - M 0 0)
      rwa [Nat.add_sub_cancel] at h
    have hd3 : HasDerivAt (fun t : ℂ => M 1 0 * t ^ (n + 2))
        (M 1 0 * (((n + 2 : ℕ) : ℂ) * ζ ^ (n + 1))) ζ :=
      (hasDerivAt_pow (n + 2) ζ).const_mul (M 1 0)
    rw [((hd1.fun_add hd2).fun_sub hd3).deriv]
    ring
  dsimp only
  rw [hderiv_poly B0 (e1SpinCount3 B + 1), hderiv_poly B1 (e1SpinCount3 B)]
  have hB : B = ![B 0, B 1, B 2] := by
    funext i; fin_cases i <;> rfl
  rw [hB]
  generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2
  have hpi0 : e1AlphaPiLow false ζ 0 = 1 := rfl
  have hpi1 : e1AlphaPiLow false ζ 1 = ζ := rfl
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    (simp only [e1SpinCount3, e1AlphaLineAlpha, Fin.sum_univ_three, Fin.sum_univ_four,
      Fin.sum_univ_two, Fin.prod_univ_four, Bool.false_eq_true, ↓reduceIte,
      Function.update_apply, Fin.isValue, Fin.reduceEq,
      (e1_vecCons4_val _ _ _ _).1, (e1_vecCons4_val _ _ _ _).2.1,
      (e1_vecCons4_val _ _ _ _).2.2.1, (e1_vecCons4_val _ _ _ _).2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
     norm_num [hpi0, hpi1]
     first | linear_combination 5 * ht1 - 5 * ζ * ht0
           | linear_combination 5 * ζ * ht1 - 5 * ζ ^ 2 * ht0
           | linear_combination 5 * ζ ^ 2 * ht1 - 5 * ζ ^ 3 * ht0
           | linear_combination 5 * ζ ^ 3 * ht1 - 5 * ζ ^ 4 * ht0)

private theorem e1_contour_massless_div_eq (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {P : Set Point} {R : ℝ} {F : Point × ℂ → ℂ}
    (hP : IsOpen P) (hPρ : P ⊆ ball (0 : Point) ρ) (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (P ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}))
    {x : Point} (hx : x ∈ P) (A : SpinIndex) (B : Fin 3 → SpinIndex) :
    e1MasslessDiv g E (e1Spin4Contour F) x A B =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        circleIntegral (fun ζ : ℂ =>
          (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) *
            e1RelDerivL g E false A (-6) F (x, ζ)) 0 1 := by
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  set U_ann : Set ℂ := {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}
  have hU_ann : IsOpen U_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ U_ann := fun ζ hζ => by
    have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    exact ⟨by rw [h1]; exact hRinv, by rw [h1]; exact hR⟩
  set v0 := e1FrameVec E x A 0
  set v1 := e1FrameVec E x A 1
  set B0 := e1PrimedSpinConnDir g E x v0
  set B1 := e1PrimedSpinConnDir g E x v1
  have htr0 : TraceFree B0 := e1_primedSpinConnDir_traceFree Λ g ρ E hg hE x (hPρ hx) v0
  have htr1 : TraceFree B1 := e1_primedSpinConnDir_traceFree Λ g ρ E hg hE x (hPρ hx) v1
  set m := e1SpinCount3 B
  have hd_v1 : fderiv ℂ (fun y => e1Spin4Contour F y (Matrix.vecCons 0 B)) x v1 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, 1), ζ ^ m * fderiv ℂ (fun y => F (y, ζ)) x v1 := by
    have hw : ∀ ζ, (∏ i : Fin 4, e1AlphaPiLow false ζ (Matrix.vecCons 0 B i)) = ζ ^ m := fun ζ => by
      rw [Fin.prod_univ_succ]
      change e1AlphaPiLow false ζ 0 * (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) = ζ ^ m
      rw [e1_prod_piLow3_eq_pow]
      change (1 : ℂ) * ζ ^ m = ζ ^ m
      ring
    have hfun : (fun y => e1Spin4Contour F y (Matrix.vecCons 0 B)) =
        fun y => (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ ζ in C(0, 1), ζ ^ m * F (y, ζ) := by
      funext y; unfold e1Spin4Contour; congr 1
      exact circleIntegral.integral_congr zero_le_one (fun ζ _ => by rw [hw ζ])
    rw [hfun]
    have hdiff_c : DifferentiableAt ℂ (fun y => ∮ ζ in C(0, 1), ζ ^ m * F (y, ζ)) x := by
      have h1 := (hIntFDeriv Point P
        (fun y θ => deriv (circleMap 0 1) θ • (circleMap 0 1 θ ^ m * F (y, circleMap 0 1 θ)))
        0 (2 * Real.pi) hP (by positivity) ?_ ?_).1
      · exact h1.differentiableAt (hP.mem_nhds hx)
      · have hdc : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ) := by
          have : (fun θ : ℝ => deriv (circleMap 0 1) θ) = fun θ => circleMap 0 1 θ * I :=
            funext (fun θ => deriv_circleMap 0 1 θ)
          rw [this]; exact (continuous_circleMap 0 1).mul continuous_const
        exact (hdc.comp continuous_snd).continuousOn.smul
          ((((continuous_circleMap 0 1).pow m).comp continuous_snd).continuousOn.mul
            (hF.continuousOn.comp
              (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd)).continuousOn
              (fun p hp => ⟨hp.1, hsph_sub (circleMap_mem_sphere 0 zero_le_one p.2)⟩)))
      · intro θ _
        have hFθ : DifferentiableOn ℂ (fun y => F (y, circleMap 0 1 θ)) P :=
          hF.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
            (fun y hy => ⟨hy, hsph_sub (circleMap_mem_sphere 0 zero_le_one θ)⟩)
        exact (differentiableOn_const (deriv (circleMap 0 1) θ)).smul
          ((differentiableOn_const (circleMap 0 1 θ ^ m)).mul hFθ)
    rw [(hdiff_c.hasFDerivAt.const_mul _).fderiv]
    change (2 * (Real.pi : ℂ) * I)⁻¹ * fderiv ℂ (fun y => ∮ ζ in C(0, 1), ζ ^ m * F (y, ζ)) x v1 = _
    rw [e1_fderiv_circleIntegral hIntFDeriv hP hR (continuous_pow m) hF hx v1]
  have hd_v0 : fderiv ℂ (fun y => e1Spin4Contour F y (Matrix.vecCons 1 B)) x v0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, 1), ζ ^ (m + 1) * fderiv ℂ (fun y => F (y, ζ)) x v0 := by
    have hw : ∀ ζ, (∏ i : Fin 4, e1AlphaPiLow false ζ (Matrix.vecCons 1 B i)) = ζ ^ (m + 1) := fun ζ => by
      rw [Fin.prod_univ_succ]
      change e1AlphaPiLow false ζ 1 * (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) = ζ ^ (m + 1)
      rw [e1_prod_piLow3_eq_pow]
      change ζ * ζ ^ m = ζ ^ (m + 1)
      ring
    have hfun : (fun y => e1Spin4Contour F y (Matrix.vecCons 1 B)) =
        fun y => (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ ζ in C(0, 1), ζ ^ (m + 1) * F (y, ζ) := by
      funext y; unfold e1Spin4Contour; congr 1
      exact circleIntegral.integral_congr zero_le_one (fun ζ _ => by rw [hw ζ])
    rw [hfun]
    have hdiff_c : DifferentiableAt ℂ (fun y => ∮ ζ in C(0, 1), ζ ^ (m + 1) * F (y, ζ)) x := by
      have h1 := (hIntFDeriv Point P
        (fun y θ => deriv (circleMap 0 1) θ • (circleMap 0 1 θ ^ (m + 1) * F (y, circleMap 0 1 θ)))
        0 (2 * Real.pi) hP (by positivity) ?_ ?_).1
      · exact h1.differentiableAt (hP.mem_nhds hx)
      · have hdc : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ) := by
          have : (fun θ : ℝ => deriv (circleMap 0 1) θ) = fun θ => circleMap 0 1 θ * I :=
            funext (fun θ => deriv_circleMap 0 1 θ)
          rw [this]; exact (continuous_circleMap 0 1).mul continuous_const
        exact (hdc.comp continuous_snd).continuousOn.smul
          ((((continuous_circleMap 0 1).pow (m + 1)).comp continuous_snd).continuousOn.mul
            (hF.continuousOn.comp
              (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd)).continuousOn
              (fun p hp => ⟨hp.1, hsph_sub (circleMap_mem_sphere 0 zero_le_one p.2)⟩)))
      · intro θ _
        have hFθ : DifferentiableOn ℂ (fun y => F (y, circleMap 0 1 θ)) P :=
          hF.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
            (fun y hy => ⟨hy, hsph_sub (circleMap_mem_sphere 0 zero_le_one θ)⟩)
        exact (differentiableOn_const (deriv (circleMap 0 1) θ)).smul
          ((differentiableOn_const (circleMap 0 1 θ ^ (m + 1))).mul hFθ)
    rw [(hdiff_c.hasFDerivAt.const_mul _).fderiv]
    change (2 * (Real.pi : ℂ) * I)⁻¹ *
        fderiv ℂ (fun y => ∮ ζ in C(0, 1), ζ ^ (m + 1) * F (y, ζ)) x v0 = _
    rw [e1_fderiv_circleIntegral hIntFDeriv hP hR (continuous_pow (m + 1)) hF hx v0]
  set q : ℂ → ℂ := fun ζ =>
    ζ ^ m * e1AlphaSpinQuad B1 false ζ - ζ ^ (m + 1) * e1AlphaSpinQuad B0 false ζ
  have hFx : DifferentiableOn ℂ (fun ζ => F (x, ζ)) U_ann :=
    hF.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      (fun ζ hζ => ⟨hx, hζ⟩)
  have hqM_diff : ∀ M : SpinMatrix, Differentiable ℂ (fun t => e1AlphaSpinQuad M false t) := by
    intro M
    have heq : (fun t => e1AlphaSpinQuad M false t) =
        fun t => M 0 1 + (M 1 1 - M 0 0) * t - M 1 0 * t ^ 2 := by
      funext t; rw [e1_alphaSpinQuad_eq]; simp
    rw [heq]
    exact ((differentiable_const _).fun_add ((differentiable_const _).fun_mul differentiable_id)).fun_sub
      ((differentiable_const _).fun_mul (differentiable_pow 2))
  have hq_diff : Differentiable ℂ q :=
    ((differentiable_pow m).fun_mul (hqM_diff B1)).fun_sub
      ((differentiable_pow (m + 1)).fun_mul (hqM_diff B0))
  have hibp := e1_circleIntegral_deriv_eq_zero hOsgood hU_ann hsph_sub
    (hq_diff.differentiableOn.fun_mul hFx)
  have hAn : AnalyticOnNhd ℂ F (P ×ˢ U_ann) := hOsgood (Point × ℂ) (P ×ˢ U_ann) F (hP.prod hU_ann) hF
  have hF_ci : ∀ w : ℂ → ℂ, Continuous w →
      CircleIntegrable (fun ζ => w ζ * F (x, ζ)) 0 1 := fun w hw =>
    (hw.continuousOn.mul (hFx.continuousOn.mono hsph_sub)).circleIntegrable zero_le_one
  have hdFx_ci : ∀ w : ℂ → ℂ, Continuous w →
      CircleIntegrable (fun ζ => w ζ * fderiv ℂ (fun y => F (y, ζ)) x v0) 0 1 := by
    intro w hw
    have hc : ContinuousOn (fun ζ => fderiv ℂ (fun y => F (y, ζ)) x v0) U_ann := by
      have heq : Set.EqOn (fun ζ => fderiv ℂ (fun y => F (y, ζ)) x v0)
          (fun ζ => fderiv ℂ F (x, ζ) (v0, 0)) U_ann := fun ζ hζ => by
        have h1 := e1_fderiv_prod_split (hF.differentiableAt ((hP.prod hU_ann).mem_nhds ⟨hx, hζ⟩)) v0 0
        simpa using h1.symm
      refine ContinuousOn.congr ?_ heq
      have hfd : ContinuousOn (fun p : Point × ℂ => fderiv ℂ F p (v0, 0)) (P ×ˢ U_ann) := fun p hp =>
        ((ContinuousLinearMap.apply ℂ ℂ (v0, (0 : ℂ))).continuous.continuousAt.comp
          (hAn p hp).fderiv.continuousAt).continuousWithinAt
      exact hfd.comp (continuous_const.prodMk continuous_id).continuousOn (fun ζ hζ => ⟨hx, hζ⟩)
    exact (hw.continuousOn.mul (hc.mono hsph_sub)).circleIntegrable zero_le_one
  have hdFx1_ci : ∀ w : ℂ → ℂ, Continuous w →
      CircleIntegrable (fun ζ => w ζ * fderiv ℂ (fun y => F (y, ζ)) x v1) 0 1 := by
    intro w hw
    have hc : ContinuousOn (fun ζ => fderiv ℂ (fun y => F (y, ζ)) x v1) U_ann := by
      have heq : Set.EqOn (fun ζ => fderiv ℂ (fun y => F (y, ζ)) x v1)
          (fun ζ => fderiv ℂ F (x, ζ) (v1, 0)) U_ann := fun ζ hζ => by
        have h1 := e1_fderiv_prod_split (hF.differentiableAt ((hP.prod hU_ann).mem_nhds ⟨hx, hζ⟩)) v1 0
        simpa using h1.symm
      refine ContinuousOn.congr ?_ heq
      have hfd : ContinuousOn (fun p : Point × ℂ => fderiv ℂ F p (v1, 0)) (P ×ˢ U_ann) := fun p hp =>
        ((ContinuousLinearMap.apply ℂ ℂ (v1, (0 : ℂ))).continuous.continuousAt.comp
          (hAn p hp).fderiv.continuousAt).continuousWithinAt
      exact hfd.comp (continuous_const.prodMk continuous_id).continuousOn (fun ζ hζ => ⟨hx, hζ⟩)
    exact (hw.continuousOn.mul (hc.mono hsph_sub)).circleIntegrable zero_le_one
  have hdFζ_ci : CircleIntegrable (fun ζ => q ζ * deriv (fun t => F (x, t)) ζ) 0 1 := by
    have hc : ContinuousOn (fun ζ => deriv (fun t => F (x, t)) ζ) U_ann :=
      fun ζ hζ => ((hOsgood ℂ U_ann (fun t => F (x, t)) hU_ann hFx) ζ hζ).deriv.continuousAt.continuousWithinAt
    exact (hq_diff.continuous.continuousOn.mul (hc.mono hsph_sub)).circleIntegrable zero_le_one
  have hq'_cont : Continuous (deriv q) := by
    have hq_an : AnalyticOnNhd ℂ q Set.univ := hOsgood ℂ Set.univ q isOpen_univ hq_diff.differentiableOn
    exact continuous_iff_continuousAt.mpr (fun z => (hq_an z trivial).deriv.continuousAt)
  have hderiv_split : Set.EqOn (deriv (fun ζ => q ζ * F (x, ζ)))
      (fun ζ => deriv q ζ * F (x, ζ) + q ζ * deriv (fun t => F (x, t)) ζ) (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    exact (hq_diff.differentiableAt.hasDerivAt.fun_mul
      (hFx.differentiableAt (hU_ann.mem_nhds (hsph_sub hζ))).hasDerivAt).deriv
  have hibp' : (∮ ζ in C(0, 1), q ζ * deriv (fun t => F (x, t)) ζ) =
      -(∮ ζ in C(0, 1), deriv q ζ * F (x, ζ)) := by
    rw [circleIntegral.integral_congr zero_le_one hderiv_split,
      circleIntegral.integral_add (hF_ci (deriv q) hq'_cont) hdFζ_ci] at hibp
    linear_combination hibp
  have hrhs_congr : Set.EqOn
      (fun ζ : ℂ => (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) *
        e1RelDerivL g E false A (-6) F (x, ζ))
      (fun ζ : ℂ =>
        (ζ ^ m * fderiv ℂ (fun y => F (y, ζ)) x v1 -
          ζ ^ (m + 1) * fderiv ℂ (fun y => F (y, ζ)) x v0) +
        (q ζ * deriv (fun t => F (x, t)) ζ +
          (6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) *
            F (x, ζ)))
      (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    have hFd : DifferentiableAt ℂ F (x, ζ) :=
      hF.differentiableAt ((hP.prod hU_ann).mem_nhds ⟨hx, hsph_sub hζ⟩)
    have hX : e1AlphaSpaceVec E false A (x, ζ) = (-ζ) • v0 + v1 :=
      e1_alphaSpaceVec_north E A x ζ
    have hBX : e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)) = (-ζ) • B0 + B1 := by
      rw [hX, e1_primedSpinConnDir_add, e1_primedSpinConnDir_smul]
    have hL2 : (e1AlphaField g E false A (x, ζ)).2 =
        e1AlphaSpinQuad B1 false ζ - ζ * e1AlphaSpinQuad B0 false ζ := by
      change 1 * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)))
          false ζ = _
      rw [one_mul, hBX, e1_alphaSpinQuad_add, e1_alphaSpinQuad_smul]
      ring
    have hα : e1AlphaLineAlpha (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)))
        false ζ = e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ := by
      rw [hBX, e1_alphaLineAlpha_add, e1_alphaLineAlpha_smul]
      ring
    have hsplit := e1_fderiv_prod_split hFd (e1AlphaSpaceVec E false A (x, ζ))
      (e1AlphaField g E false A (x, ζ)).2
    have hFd_lin : fderiv ℂ (fun y => F (y, ζ)) x (e1AlphaSpaceVec E false A (x, ζ)) =
        (-ζ) * fderiv ℂ (fun y => F (y, ζ)) x v0 + fderiv ℂ (fun y => F (y, ζ)) x v1 := by
      rw [hX, map_add, map_smul, smul_eq_mul]
    show (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) * e1RelDerivL g E false A (-6) F (x, ζ) = _
    rw [e1_prod_piLow3_eq_pow B ζ]
    unfold e1RelDerivL
    have hpair : e1AlphaField g E false A (x, ζ) =
        (e1AlphaSpaceVec E false A (x, ζ), (e1AlphaField g E false A (x, ζ)).2) := rfl
    rw [hpair, hsplit, hFd_lin, hL2, hα]
    show ζ ^ m * (((-ζ) * fderiv ℂ (fun y => F (y, ζ)) x v0 +
          fderiv ℂ (fun y => F (y, ζ)) x v1 +
          (e1AlphaSpinQuad B1 false ζ - ζ * e1AlphaSpinQuad B0 false ζ) *
            deriv (fun t => F (x, t)) ζ) -
          ((-6 : ℤ) : ℂ) * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ) *
            F (x, ζ)) = _
    simp only [q, Int.cast_neg, Int.cast_ofNat, pow_succ']
    ring
  have hα_cont : Continuous (fun ζ : ℂ =>
      6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) := by
    have hlin : ∀ M : SpinMatrix, Continuous (fun ζ : ℂ => e1AlphaLineAlpha M false ζ) := fun M => by
      simp only [e1AlphaLineAlpha, Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.sub (continuous_const.mul continuous_id)
    exact (continuous_const.mul (continuous_pow m)).mul
      ((hlin B1).sub (continuous_id.mul (hlin B0)))
  have hsum_ci : ∀ (M : SpinMatrix) (a : SpinIndex),
      (∑ k : Fin 4, ∑ C' : SpinIndex,
        M C' (Matrix.vecCons a B k) * e1Spin4Contour F x (Function.update (Matrix.vecCons a B) k C')) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, 1),
          (∑ k : Fin 4, ∑ C' : SpinIndex,
            M C' (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
            F (x, ζ) := by
    intro M a
    have hterm : ∀ (k : Fin 4) (C' : SpinIndex),
        M C' (Matrix.vecCons a B k) * e1Spin4Contour F x (Function.update (Matrix.vecCons a B) k C') =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ ζ in C(0, 1),
            (M C' (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
              F (x, ζ) := by
      intro k C'
      unfold e1Spin4Contour
      rw [← mul_left_comm, ← circleIntegral.integral_const_mul]
      congr 1
      exact circleIntegral.integral_congr zero_le_one (fun ζ _ => by ring)
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hci_inner : ∀ (k : Fin 4) (C' : SpinIndex),
        CircleIntegrable (fun ζ : ℂ =>
          (M C' (Matrix.vecCons a B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
            F (x, ζ)) 0 1 := by
      intro k C'
      refine hF_ci _ ?_
      have heq : (fun ζ : ℂ => M C' (Matrix.vecCons a B k) *
          (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) =
          fun ζ => M C' (Matrix.vecCons a B k) *
            ζ ^ e1SpinCount4 (Function.update (Matrix.vecCons a B) k C') :=
        funext (fun ζ => by rw [e1_prod_piLow4_eq_pow])
      rw [heq]
      exact continuous_const.mul (continuous_pow _)
    have hci_k : ∀ k : Fin 4,
        CircleIntegrable (fun ζ : ℂ =>
          ∑ C' : SpinIndex,
            (M C' (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
              F (x, ζ)) 0 1 := by
      intro k
      rw [show (fun ζ : ℂ => ∑ C' : SpinIndex,
          (M C' (Matrix.vecCons a B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
            F (x, ζ)) =
          fun ζ =>
            ((M 0 (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k 0 i))) * F (x, ζ)) +
            ((M 1 (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k 1 i))) * F (x, ζ))
        from funext (fun ζ => Fin.sum_univ_two _)]
      exact e1_ci_add (hci_inner k 0) (hci_inner k 1)
    have hstep1 : ∀ k : Fin 4,
        (∑ C' : SpinIndex, ∮ ζ in C(0, 1),
          (M C' (Matrix.vecCons a B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
            F (x, ζ)) =
        ∮ ζ in C(0, 1),
          (∑ C' : SpinIndex,
            (M C' (Matrix.vecCons a B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons a B) k C' i))) *
              F (x, ζ)) := by
      intro k
      simp only [Fin.sum_univ_two]
      rw [← circleIntegral.integral_add (hci_inner k 0) (hci_inner k 1)]
    simp_rw [hstep1, Fin.sum_univ_four]
    rw [← circleIntegral.integral_add (hci_k 0) (hci_k 1),
      ← circleIntegral.integral_add (e1_ci_add (hci_k 0) (hci_k 1)) (hci_k 2),
      ← circleIntegral.integral_add (e1_ci_add (e1_ci_add (hci_k 0) (hci_k 1)) (hci_k 2)) (hci_k 3)]
    refine circleIntegral.integral_congr zero_le_one (fun ζ _ => ?_)
    simp only [Fin.sum_univ_two]
    ring
  have hderiv_q : ∀ ζ : ℂ, deriv q ζ =
      deriv (fun t : ℂ => t ^ m * e1AlphaSpinQuad B1 false t) ζ -
        deriv (fun t : ℂ => t ^ (m + 1) * e1AlphaSpinQuad B0 false t) ζ := by
    intro ζ
    exact (((differentiable_pow m).fun_mul (hqM_diff B1)).differentiableAt.hasDerivAt.fun_sub
      ((differentiable_pow (m + 1)).fun_mul (hqM_diff B0)).differentiableAt.hasDerivAt).deriv
  have hpoly_eq : Set.EqOn
      (fun ζ : ℂ =>
        (-(deriv q ζ) +
          6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) *
          F (x, ζ))
      (fun ζ : ℂ =>
        (-(∑ k : Fin 4, ∑ C' : SpinIndex,
            B1 C' (Matrix.vecCons 0 B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) +
          (∑ k : Fin 4, ∑ C' : SpinIndex,
            B0 C' (Matrix.vecCons 1 B k) *
              (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i)))) *
          F (x, ζ))
      (sphere (0 : ℂ) 1) := by
    intro ζ _
    dsimp only
    have hp := e1_ibp_poly_identity B0 B1 htr0 htr1 B ζ
    rw [hderiv_q ζ]
    congr 1
    linear_combination hp
  have hci_s1 := hdFx1_ci (fun ζ => ζ ^ m) (continuous_pow m)
  have hci_s0 := hdFx_ci (fun ζ => ζ ^ (m + 1)) (continuous_pow (m + 1))
  have hci_α := hF_ci _ hα_cont
  have hci_dq := hF_ci (deriv q) hq'_cont
  have hci_rhs_int :
      (∮ ζ in C(0, 1), (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) *
          e1RelDerivL g E false A (-6) F (x, ζ)) =
      ((∮ ζ in C(0, 1), ζ ^ m * fderiv ℂ (fun y => F (y, ζ)) x v1) -
        (∮ ζ in C(0, 1), ζ ^ (m + 1) * fderiv ℂ (fun y => F (y, ζ)) x v0)) +
      (∮ ζ in C(0, 1),
        (-(deriv q ζ) +
          6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) *
          F (x, ζ)) := by
    rw [circleIntegral.integral_congr zero_le_one hrhs_congr,
      circleIntegral.integral_add (e1_ci_sub hci_s1 hci_s0) (e1_ci_add hdFζ_ci hci_α),
      circleIntegral.integral_sub hci_s1 hci_s0,
      circleIntegral.integral_add hdFζ_ci hci_α, hibp']
    have hcomb : -(∮ ζ in C(0, 1), deriv q ζ * F (x, ζ)) +
        (∮ ζ in C(0, 1),
          (6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) *
            F (x, ζ)) =
        ∮ ζ in C(0, 1),
          (-(deriv q ζ) +
            6 * ζ ^ m * (e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ)) *
            F (x, ζ) := by
      rw [← e1_circleIntegral_neg, ← circleIntegral.integral_add (e1_ci_neg hci_dq) hci_α]
      refine circleIntegral.integral_congr zero_le_one (fun ζ _ => by ring)
    rw [hcomb]
  have hci_b1 : CircleIntegrable (fun ζ : ℂ =>
      (∑ k : Fin 4, ∑ C' : SpinIndex,
        B1 C' (Matrix.vecCons 0 B k) *
          (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) *
        F (x, ζ)) 0 1 := by
    refine hF_ci _ ?_
    refine continuous_finsetSum _ (fun k _ => continuous_finsetSum _ (fun C' _ => ?_))
    have heq : (fun ζ : ℂ => B1 C' (Matrix.vecCons 0 B k) *
        (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) =
        fun ζ => B1 C' (Matrix.vecCons 0 B k) *
          ζ ^ e1SpinCount4 (Function.update (Matrix.vecCons 0 B) k C') :=
      funext (fun ζ => by rw [e1_prod_piLow4_eq_pow])
    rw [heq]; exact continuous_const.mul (continuous_pow _)
  have hci_b0 : CircleIntegrable (fun ζ : ℂ =>
      (∑ k : Fin 4, ∑ C' : SpinIndex,
        B0 C' (Matrix.vecCons 1 B k) *
          (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i))) *
        F (x, ζ)) 0 1 := by
    refine hF_ci _ ?_
    refine continuous_finsetSum _ (fun k _ => continuous_finsetSum _ (fun C' _ => ?_))
    have heq : (fun ζ : ℂ => B0 C' (Matrix.vecCons 1 B k) *
        (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i))) =
        fun ζ => B0 C' (Matrix.vecCons 1 B k) *
          ζ ^ e1SpinCount4 (Function.update (Matrix.vecCons 1 B) k C') :=
      funext (fun ζ => by rw [e1_prod_piLow4_eq_pow])
    rw [heq]; exact continuous_const.mul (continuous_pow _)
  rw [hci_rhs_int, circleIntegral.integral_congr zero_le_one hpoly_eq]
  have hsplit_b : (∮ ζ in C(0, 1),
      (-(∑ k : Fin 4, ∑ C' : SpinIndex,
          B1 C' (Matrix.vecCons 0 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) +
        (∑ k : Fin 4, ∑ C' : SpinIndex,
          B0 C' (Matrix.vecCons 1 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i)))) *
        F (x, ζ)) =
      -(∮ ζ in C(0, 1),
        (∑ k : Fin 4, ∑ C' : SpinIndex,
          B1 C' (Matrix.vecCons 0 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 0 B) k C' i))) *
          F (x, ζ)) +
      (∮ ζ in C(0, 1),
        (∑ k : Fin 4, ∑ C' : SpinIndex,
          B0 C' (Matrix.vecCons 1 B k) *
            (∏ i : Fin 4, e1AlphaPiLow false ζ (Function.update (Matrix.vecCons 1 B) k C' i))) *
          F (x, ζ)) := by
    rw [← e1_circleIntegral_neg, ← circleIntegral.integral_add (e1_ci_neg hci_b1) hci_b0]
    refine circleIntegral.integral_congr zero_le_one (fun ζ _ => by ring)
  rw [hsplit_b]
  unfold e1MasslessDiv e1FrameCovDeriv
  dsimp only
  change (fderiv ℂ (fun y => e1Spin4Contour F y (Matrix.vecCons 0 B)) x v1 -
      ∑ k : Fin 4, ∑ C' : SpinIndex,
        B1 C' (Matrix.vecCons 0 B k) * e1Spin4Contour F x (Function.update (Matrix.vecCons 0 B) k C')) -
    (fderiv ℂ (fun y => e1Spin4Contour F y (Matrix.vecCons 1 B)) x v0 -
      ∑ k : Fin 4, ∑ C' : SpinIndex,
        B0 C' (Matrix.vecCons 1 B k) * e1Spin4Contour F x (Function.update (Matrix.vecCons 1 B) k C')) = _
  rw [hd_v1, hd_v0, hsum_ci B1 0, hsum_ci B0 1]
  ring

/-! ### Part 6: Five-term lift recovery and explicit §E.1 splitting (Clause 4) -/

private theorem e1_symm_eq_fieldComp {ψ : Point → (Fin 4 → SpinIndex) → ℂ} {S : Set Point}
    (hsym : IsSymmSpin4 ψ S) {x : Point} (hx : x ∈ S) (B : Fin 4 → SpinIndex) :
    ψ x B = e1FieldComp ψ ⟨e1SpinCount4 B, e1SpinCount4_lt_five B⟩ x := by
  have hB : B = ![B 0, B 1, B 2, B 3] := by funext i; fin_cases i <;> rfl
  have hperm : ∀ b0 b1 b2 b3 : SpinIndex,
      ∃ σ : Equiv.Perm (Fin 4),
        (![b0, b1, b2, b3] : Fin 4 → SpinIndex) ∘ σ =
          fun i : Fin 4 => if (i : ℕ) < e1SpinCount4 ![b0, b1, b2, b3] then 1 else 0 := by
    intro b0 b1 b2 b3
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 2, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 2, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 1 2, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 2 3, by funext i; fin_cases i <;> decide⟩
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
  obtain ⟨σ, hσ⟩ := hperm (B 0) (B 1) (B 2) (B 3)
  rw [hB, ← hsym x hx ![B 0, B 1, B 2, B 3] σ, hσ]
  rfl

private theorem e1_circleIntegral_zpow_unit (hOsgood : T_holo_osgood) (m : ℤ) :
    (∮ ζ in C(0, 1), ζ ^ m) = if m = -1 then 2 * Real.pi * I else 0 := by
  by_cases hm : m = -1
  · subst hm
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    unfold circleIntegral
    have hcongr : ∀ θ : ℝ, deriv (circleMap 0 1) θ • (circleMap 0 1 θ) ^ (-1 : ℤ) = I := by
      intro θ
      have hne : circleMap 0 1 θ ≠ 0 := by
        intro h0
        have h1 := mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ)
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      rw [deriv_circleMap, zpow_neg_one, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]
    have hm1 : ((m + 1 : ℤ) : ℂ) ≠ 0 := by
      intro h0
      have h1 : m + 1 = 0 := Int.cast_eq_zero.mp h0
      exact hm (by omega)
    set g : ℂ → ℂ := fun ζ => ((m + 1 : ℤ) : ℂ)⁻¹ * ζ ^ (m + 1)
    have hU : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    have hsph : sphere (0 : ℂ) 1 ⊆ {z : ℂ | z ≠ 0} := fun z hz h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp hz
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hg : DifferentiableOn ℂ g {z : ℂ | z ≠ 0} := fun z hz =>
      ((differentiableAt_const _).fun_mul
        (hasDerivAt_zpow (m + 1) z (Or.inl hz)).differentiableAt).differentiableWithinAt
    have hder : Set.EqOn (fun ζ : ℂ => ζ ^ m) (deriv g) (sphere (0 : ℂ) 1) := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := hsph hζ
      have hd := (hasDerivAt_zpow (m + 1) ζ (Or.inl hζ0)).const_mul ((m + 1 : ℤ) : ℂ)⁻¹
      have he : m + 1 - 1 = m := by ring
      rw [he] at hd
      rw [hd.deriv, ← mul_assoc, inv_mul_cancel₀ hm1, one_mul]
    rw [circleIntegral.integral_congr zero_le_one hder]
    exact e1_circleIntegral_deriv_eq_zero hOsgood hU hsph hg

private theorem e1_fiveTermLift_contour (hOsgood : T_holo_osgood)
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ} {S : Set Point}
    (hsym : IsSymmSpin4 ψ S) {x : Point} (hx : x ∈ S) (B : Fin 4 → SpinIndex) :
    e1Spin4Contour (e1FiveTermLift ψ) x B = ψ x B := by
  set k := e1SpinCount4 B
  have hk : k < 5 := e1SpinCount4_lt_five B
  have hcongr : Set.EqOn
      (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1FiveTermLift ψ (x, ζ))
      (fun ζ : ℂ => ∑ j : Fin 5, e1FieldComp ψ j x * ζ ^ ((k : ℤ) - (j : ℕ) - 1))
      (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp hζ
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    show (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
        (∑ j : Fin 5, e1FieldComp ψ j x * ζ ^ (-((j : ℕ) : ℤ) - 1)) = _
    rw [e1_prod_piLow4_eq_pow B ζ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hpow : ζ ^ k * ζ ^ (-((j : ℕ) : ℤ) - 1) = ζ ^ ((k : ℤ) - (j : ℕ) - 1) := by
      rw [← zpow_natCast ζ k, ← zpow_add₀ hζ0]
      congr 1; ring
    rw [← mul_left_comm, hpow]
  have hci : ∀ j : Fin 5,
      CircleIntegrable (fun ζ : ℂ => e1FieldComp ψ j x * ζ ^ ((k : ℤ) - (j : ℕ) - 1)) 0 1 := by
    intro j
    refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp hζ
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    exact (continuousAt_const.mul (continuousAt_zpow₀ ζ _ (Or.inl hζ0))).continuousWithinAt
  have hsum_int : (∮ ζ in C(0, 1), ∑ j : Fin 5, e1FieldComp ψ j x * ζ ^ ((k : ℤ) - (j : ℕ) - 1)) =
      ∑ j : Fin 5, e1FieldComp ψ j x * (∮ ζ in C(0, 1), ζ ^ ((k : ℤ) - (j : ℕ) - 1)) := by
    simp only [Fin.sum_univ_five]
    rw [circleIntegral.integral_add
        (e1_ci_add (e1_ci_add (e1_ci_add (hci 0) (hci 1)) (hci 2)) (hci 3)) (hci 4),
      circleIntegral.integral_add (e1_ci_add (e1_ci_add (hci 0) (hci 1)) (hci 2)) (hci 3),
      circleIntegral.integral_add (e1_ci_add (hci 0) (hci 1)) (hci 2),
      circleIntegral.integral_add (hci 0) (hci 1),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul]
  unfold e1Spin4Contour
  rw [circleIntegral.integral_congr zero_le_one hcongr, hsum_int]
  simp_rw [e1_circleIntegral_zpow_unit hOsgood]
  have heq_sum : (∑ j : Fin 5, e1FieldComp ψ j x *
      if (k : ℤ) - (j : ℕ) - 1 = -1 then 2 * (Real.pi : ℂ) * I else 0) =
      e1FieldComp ψ ⟨k, hk⟩ x * (2 * (Real.pi : ℂ) * I) := by
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have hne' : (k : ℤ) - (j : ℕ) - 1 ≠ -1 := by
        intro he
        apply hne
        apply Fin.ext
        dsimp only
        omega
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heq_sum, ← mul_assoc, mul_comm _ (e1FieldComp ψ ⟨k, hk⟩ x), mul_assoc,
    inv_mul_cancel₀ e1_two_pi_I_ne_zero, mul_one, ← e1_symm_eq_fieldComp hsym hx B]

private theorem e1_frameCovDeriv_comp (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ} {S : Set Point}
    (hsym : IsSymmSpin4 ψ S) {x : Point} (hx : x ∈ S)
    (A A' : SpinIndex) (j : Fin 5) :
    let Bm := e1PrimedSpinConnDir g E x (e1FrameVec E x A A')
    e1FrameCovDeriv g E ψ x A A' (fun i : Fin 4 => if (i : ℕ) < (j : ℕ) then 1 else 0) =
      fderiv ℂ (fun y => e1FieldComp ψ j y) x (e1FrameVec E x A A') -
        (if (j : ℕ) = 0 then
          4 * Bm 0 0 * e1FieldComp ψ 0 x + 4 * Bm 1 0 * e1FieldComp ψ 1 x
        else if (j : ℕ) = 1 then
          (3 * Bm 0 0 + Bm 1 1) * e1FieldComp ψ 1 x +
            3 * Bm 1 0 * e1FieldComp ψ 2 x + Bm 0 1 * e1FieldComp ψ 0 x
        else if (j : ℕ) = 2 then
          (2 * Bm 0 0 + 2 * Bm 1 1) * e1FieldComp ψ 2 x +
            2 * Bm 1 0 * e1FieldComp ψ 3 x + 2 * Bm 0 1 * e1FieldComp ψ 1 x
        else if (j : ℕ) = 3 then
          (Bm 0 0 + 3 * Bm 1 1) * e1FieldComp ψ 3 x +
            Bm 1 0 * e1FieldComp ψ 4 x + 3 * Bm 0 1 * e1FieldComp ψ 2 x
        else
          4 * Bm 1 1 * e1FieldComp ψ 4 x + 4 * Bm 0 1 * e1FieldComp ψ 3 x) := by
  dsimp only
  unfold e1FrameCovDeriv
  dsimp only
  congr 1
  have hc : ∀ B : Fin 4 → SpinIndex,
      ψ x B = e1FieldComp ψ ⟨e1SpinCount4 B, e1SpinCount4_lt_five B⟩ x :=
    fun B => e1_symm_eq_fieldComp hsym hx B
  fin_cases j <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_two]
     simp_rw [hc]
     norm_num [e1SpinCount4, Function.update_apply, Fin.sum_univ_four]
     ring)

private theorem e1_fiveTerm_conn_id (M : SpinMatrix) (hM : M 0 0 + M 1 1 = 0)
    (p0 p1 p2 p3 p4 ζ u : ℂ) (hzu : ζ * u = 1) :
    (M 0 1 + (M 1 1 - M 0 0) * ζ - M 1 0 * ζ ^ 2) *
      (p0 * (-1 * u ^ 2) + p1 * (-2 * u ^ 3) + p2 * (-3 * u ^ 4) +
        p3 * (-4 * u ^ 5) + p4 * (-5 * u ^ 6)) +
    6 * (M 1 1 - M 1 0 * ζ) *
      (p0 * u + p1 * u ^ 2 + p2 * u ^ 3 + p3 * u ^ 4 + p4 * u ^ 5) =
    -5 * M 1 0 * p0 -
      (4 * M 0 0 * p0 + 4 * M 1 0 * p1) * u -
      ((3 * M 0 0 + M 1 1) * p1 + 3 * M 1 0 * p2 + M 0 1 * p0) * u ^ 2 -
      ((2 * M 0 0 + 2 * M 1 1) * p2 + 2 * M 1 0 * p3 + 2 * M 0 1 * p1) * u ^ 3 -
      ((M 0 0 + 3 * M 1 1) * p3 + M 1 0 * p4 + 3 * M 0 1 * p2) * u ^ 4 -
      (4 * M 1 1 * p4 + 4 * M 0 1 * p3) * u ^ 5 -
      5 * M 0 1 * p4 * u ^ 6 := by
  linear_combination
    5 * (p0 * u + p1 * u ^ 2 + p2 * u ^ 3 + p3 * u ^ 4 + p4 * u ^ 5) * hM +
    (-(M 1 1 - M 0 0) * (p0 * u + 2 * p1 * u ^ 2 + 3 * p2 * u ^ 3 + 4 * p3 * u ^ 4 + 5 * p4 * u ^ 5) +
      M 1 0 * (ζ * u + 1) * (p0 + 2 * p1 * u + 3 * p2 * u ^ 2 + 4 * p3 * u ^ 3 + 5 * p4 * u ^ 4) -
      6 * M 1 0 * (p0 + p1 * u + p2 * u ^ 2 + p3 * u ^ 3 + p4 * u ^ 4)) * hzu

private theorem e1_fiveTermLift_split_eq (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ)
    {x : Point} (hx : x ∈ ball (0 : Point) ρ') {ζ : ℂ} (hζ : ζ ≠ 0) (A : SpinIndex) :
    ζ ^ (-5 : ℤ) * e1SplitSouthL g E ψ A (x, ζ⁻¹) - e1SplitNorthL g E ψ A (x, ζ) =
      e1RelDerivL g E false A (-6) (e1FiveTermLift ψ) (x, ζ) := by
  have hxρ : x ∈ ball (0 : Point) ρ := ball_subset_ball hρ' hx
  set v0 := e1FrameVec E x A 0
  set v1 := e1FrameVec E x A 1
  set B0 := e1PrimedSpinConnDir g E x v0
  set B1 := e1PrimedSpinConnDir g E x v1
  have ht0 : B0 0 0 + B0 1 1 = 0 := by
    simpa only [TraceFree, Fin.sum_univ_two] using
      e1_primedSpinConnDir_traceFree Λ g ρ E hg hE x hxρ v0
  have ht1 : B1 0 0 + B1 1 1 = 0 := by
    simpa only [TraceFree, Fin.sum_univ_two] using
      e1_primedSpinConnDir_traceFree Λ g ρ E hg hE x hxρ v1
  have hcomp_an : ∀ j : Fin 5, AnalyticAt ℂ (e1FieldComp ψ j) x := fun j =>
    hψ.2.1 _ x hx
  have hlift_diff : DifferentiableAt ℂ (e1FiveTermLift ψ) (x, ζ) := by
    unfold e1FiveTermLift
    have hterm : ∀ j : Fin 5,
        DifferentiableAt ℂ (fun p : Point × ℂ => e1FieldComp ψ j p.1 * p.2 ^ (-((j : ℕ) : ℤ) - 1))
          (x, ζ) := fun j => by
      have h1 : DifferentiableAt ℂ (fun p : Point × ℂ => e1FieldComp ψ j p.1) (x, ζ) := by
        have h1' : DifferentiableAt ℂ (e1FieldComp ψ j ∘ Prod.fst) (x, ζ) :=
          (hcomp_an j).differentiableAt.comp (x, ζ) differentiableAt_fst
        exact h1'
      have h2 : DifferentiableAt ℂ (fun p : Point × ℂ => p.2 ^ (-((j : ℕ) : ℤ) - 1)) (x, ζ) := by
        have h2' : DifferentiableAt ℂ ((fun z : ℂ => z ^ (-((j : ℕ) : ℤ) - 1)) ∘ Prod.snd) (x, ζ) :=
          (hasDerivAt_zpow (-((j : ℕ) : ℤ) - 1) ζ (Or.inl hζ)).differentiableAt.comp (x, ζ)
            differentiableAt_snd
        exact h2'
      exact h1.fun_mul h2
    exact DifferentiableAt.fun_sum (fun j _ => hterm j)
  have hsplit := e1_fderiv_prod_split hlift_diff (e1AlphaSpaceVec E false A (x, ζ))
    (e1AlphaField g E false A (x, ζ)).2
  have hX : e1AlphaSpaceVec E false A (x, ζ) = (-ζ) • v0 + v1 :=
    e1_alphaSpaceVec_north E A x ζ
  have hBX : e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)) = (-ζ) • B0 + B1 := by
    rw [hX, e1_primedSpinConnDir_add, e1_primedSpinConnDir_smul]
  have hL2 : (e1AlphaField g E false A (x, ζ)).2 =
      e1AlphaSpinQuad B1 false ζ - ζ * e1AlphaSpinQuad B0 false ζ := by
    change 1 * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)))
        false ζ = _
    rw [one_mul, hBX, e1_alphaSpinQuad_add, e1_alphaSpinQuad_smul]
    ring
  have hα : e1AlphaLineAlpha (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)))
      false ζ = e1AlphaLineAlpha B1 false ζ - ζ * e1AlphaLineAlpha B0 false ζ := by
    rw [hBX, e1_alphaLineAlpha_add, e1_alphaLineAlpha_smul]
    ring
  have hfx : fderiv ℂ (fun y => e1FiveTermLift ψ (y, ζ)) x (e1AlphaSpaceVec E false A (x, ζ)) =
      ∑ j : Fin 5, ((-ζ) * fderiv ℂ (e1FieldComp ψ j) x v0 + fderiv ℂ (e1FieldComp ψ j) x v1) *
        ζ ^ (-((j : ℕ) : ℤ) - 1) := by
    have hf1 : HasFDerivAt (fun y => e1FiveTermLift ψ (y, ζ))
        (∑ j : Fin 5, ζ ^ (-((j : ℕ) : ℤ) - 1) • fderiv ℂ (e1FieldComp ψ j) x) x := by
      have heq : (fun y => e1FiveTermLift ψ (y, ζ)) =
          fun y => ∑ j : Fin 5, ζ ^ (-((j : ℕ) : ℤ) - 1) * e1FieldComp ψ j y := by
        funext y; unfold e1FiveTermLift
        apply Finset.sum_congr rfl; intro j _; ring
      rw [heq]
      exact HasFDerivAt.fun_sum (fun j _ =>
        ((hcomp_an j).differentiableAt.hasFDerivAt).const_mul (ζ ^ (-((j : ℕ) : ℤ) - 1)))
    rw [hf1.fderiv]
    simp only [sum_apply, e1_clm_smul_apply, smul_eq_mul, hX, map_add, map_smul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hfζ : deriv (fun t => e1FiveTermLift ψ (x, t)) ζ =
      ∑ j : Fin 5, e1FieldComp ψ j x *
        (((-((j : ℕ) : ℤ) - 1 : ℤ) : ℂ) * ζ ^ (-((j : ℕ) : ℤ) - 2)) := by
    unfold e1FiveTermLift
    have hd : HasDerivAt (fun t => ∑ j : Fin 5, e1FieldComp ψ j x * t ^ (-((j : ℕ) : ℤ) - 1))
        (∑ j : Fin 5, e1FieldComp ψ j x *
          (((-((j : ℕ) : ℤ) - 1 : ℤ) : ℂ) * ζ ^ (-((j : ℕ) : ℤ) - 2))) ζ := by
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      have hp := hasDerivAt_zpow (-((j : ℕ) : ℤ) - 1) ζ (Or.inl hζ)
      have he : (-((j : ℕ) : ℤ) - 1 - 1 : ℤ) = -((j : ℕ) : ℤ) - 2 := by ring
      rw [he] at hp
      exact hp.const_mul (e1FieldComp ψ j x)
    exact hd.deriv
  have hdiv : ∀ B3 : Fin 3 → SpinIndex,
      e1FrameCovDeriv g E ψ x A 1 (Matrix.vecCons 0 B3) =
        e1FrameCovDeriv g E ψ x A 0 (Matrix.vecCons 1 B3) :=
    fun B3 => sub_eq_zero.mp (hψ.2.2.2 x hx A B3)
  have hd_eq : ∀ (A' : SpinIndex) (B4 : Fin 4 → SpinIndex),
      e1FrameCovDeriv g E ψ x A A' B4 =
        e1FrameCovDeriv g E ψ x A A'
          (fun i : Fin 4 => if (i : ℕ) < e1SpinCount4 B4 then 1 else 0) := by
    intro A' B4
    have hperm : ∃ σ : Equiv.Perm (Fin 4),
        B4 ∘ σ = fun i : Fin 4 => if (i : ℕ) < e1SpinCount4 B4 then 1 else 0 := by
      have hB : B4 = ![B4 0, B4 1, B4 2, B4 3] := by funext i; fin_cases i <;> rfl
      rw [hB]
      generalize B4 0 = b0; generalize B4 1 = b1; generalize B4 2 = b2; generalize B4 3 = b3
      fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3
      · exact ⟨1, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 2, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 2, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨1, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 1 2, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨1, by funext i; fin_cases i <;> decide⟩
      · exact ⟨Equiv.swap 2 3, by funext i; fin_cases i <;> decide⟩
      · exact ⟨1, by funext i; fin_cases i <;> decide⟩
      · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    obtain ⟨σ, hσ⟩ := hperm
    rw [← hσ]
    unfold e1FrameCovDeriv
    dsimp only
    have hfd_eq : fderiv ℂ (fun y => ψ y B4) x (e1FrameVec E x A A') =
        fderiv ℂ (fun y => ψ y (B4 ∘ σ)) x (e1FrameVec E x A A') := by
      have hev : (fun y => ψ y B4) =ᶠ[𝓝 x] (fun y => ψ y (B4 ∘ σ)) :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hψ.2.2.1 y hy B4 σ).symm)
      rw [hev.fderiv_eq]
    rw [hfd_eq]
    congr 1
    refine (Equiv.sum_comp σ (fun k => ∑ C' : SpinIndex,
      e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B4 k) *
        ψ x (Function.update B4 k C'))).symm.trans ?_
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro C' _
    congr 1
    have hupd : Function.update (B4 ∘ σ) k C' = Function.update B4 (σ k) C' ∘ σ := by
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · have hsi : σ i ≠ σ k := fun h => hi (σ.injective h)
        simp [hi, hsi]
    rw [hupd]
    exact (hψ.2.2.1 x hx (Function.update B4 (σ k) C') σ).symm
  have hm0 := hdiv ![0, 0, 0]
  have hm1 := hdiv ![1, 0, 0]
  have hm2 := hdiv ![1, 1, 0]
  have hm3 := hdiv ![1, 1, 1]
  rw [hd_eq 1 ![0, 0, 0, 0], hd_eq 0 ![1, 0, 0, 0]] at hm0
  rw [hd_eq 1 ![0, 1, 0, 0], hd_eq 0 ![1, 1, 0, 0]] at hm1
  rw [hd_eq 1 ![0, 1, 1, 0], hd_eq 0 ![1, 1, 1, 0]] at hm2
  rw [hd_eq 1 ![0, 1, 1, 1], hd_eq 0 ![1, 1, 1, 1]] at hm3
  have hc0 := fun A' => e1_frameCovDeriv_comp g E hψ.2.2.1 hx A A' 0
  have hc1 := fun A' => e1_frameCovDeriv_comp g E hψ.2.2.1 hx A A' 1
  have hc2 := fun A' => e1_frameCovDeriv_comp g E hψ.2.2.1 hx A A' 2
  have hc3 := fun A' => e1_frameCovDeriv_comp g E hψ.2.2.1 hx A A' 3
  have hc4 := fun A' => e1_frameCovDeriv_comp g E hψ.2.2.1 hx A A' 4
  dsimp only [e1SpinCount4] at hm0 hm1 hm2 hm3
  norm_num [Fin.sum_univ_four] at hm0 hm1 hm2 hm3
  dsimp only at hc0 hc1 hc2 hc3 hc4
  norm_num at hc0 hc1 hc2 hc3 hc4
  unfold e1SplitNorthL e1SplitSouthL e1RelDerivL
  dsimp only
  have hpair : e1AlphaField g E false A (x, ζ) =
      (e1AlphaSpaceVec E false A (x, ζ), (e1AlphaField g E false A (x, ζ)).2) := rfl
  rw [hpair, hsplit, hfx, hfζ, hL2, hα]
  rw [hc0.1, hc4.2]
  rw [hc0.2, hc1.1] at hm0
  rw [hc1.2, hc2.1] at hm1
  rw [hc2.2, hc3.1] at hm2
  rw [hc3.2, hc4.1] at hm3
  have hv0 : e1FrameVec E x A 0 = v0 := rfl
  have hv1 : e1FrameVec E x A 1 = v1 := rfl
  have hB0 : e1PrimedSpinConnDir g E x v0 = B0 := rfl
  have hB1 : e1PrimedSpinConnDir g E x v1 = B1 := rfl
  simp only [hv0, hv1, hB0, hB1] at hm0 hm1 hm2 hm3 ⊢
  have hf3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hf4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [e1FiveTermLift, e1_alphaSpinQuad_eq, e1AlphaLineAlpha, Bool.false_eq_true, ↓reduceIte,
    Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, hf3, hf4, Fin.isValue,
    Int.cast_neg, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
  set u := ζ⁻¹
  have hzu : ζ * u = 1 := mul_inv_cancel₀ hζ
  have hz1 : ζ ^ (-1 : ℤ) = u := zpow_neg_one ζ
  have hz2 : ζ ^ (-2 : ℤ) = u ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz3 : ζ ^ (-3 : ℤ) = u ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz4 : ζ ^ (-4 : ℤ) = u ^ 4 := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz5 : ζ ^ (-5 : ℤ) = u ^ 5 := by
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz6 : ζ ^ (-6 : ℤ) = u ^ 6 := by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz01 : (-((0 : ℕ) : ℤ) - 1 : ℤ) = -1 := rfl
  have hz11 : (-((1 : ℕ) : ℤ) - 1 : ℤ) = -2 := rfl
  have hz21 : (-((2 : ℕ) : ℤ) - 1 : ℤ) = -3 := rfl
  have hz31 : (-((3 : ℕ) : ℤ) - 1 : ℤ) = -4 := rfl
  have hz41 : (-((4 : ℕ) : ℤ) - 1 : ℤ) = -5 := rfl
  have hz02 : (-((0 : ℕ) : ℤ) - 2 : ℤ) = -2 := rfl
  have hz12 : (-((1 : ℕ) : ℤ) - 2 : ℤ) = -3 := rfl
  have hz22 : (-((2 : ℕ) : ℤ) - 2 : ℤ) = -4 := rfl
  have hz32 : (-((3 : ℕ) : ℤ) - 2 : ℤ) = -5 := rfl
  have hz42 : (-((4 : ℕ) : ℤ) - 2 : ℤ) = -6 := rfl
  simp only [hz01, hz11, hz21, hz31, hz41, hz02, hz12, hz22, hz32, hz42,
    hz1, hz2, hz3, hz4, hz5, hz6]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hb0 := e1_fiveTerm_conn_id B0 ht0 (e1FieldComp ψ 0 x) (e1FieldComp ψ 1 x)
    (e1FieldComp ψ 2 x) (e1FieldComp ψ 3 x) (e1FieldComp ψ 4 x) ζ u hzu
  have hb1 := e1_fiveTerm_conn_id B1 ht1 (e1FieldComp ψ 0 x) (e1FieldComp ψ 1 x)
    (e1FieldComp ψ 2 x) (e1FieldComp ψ 3 x) (e1FieldComp ψ 4 x) ζ u hzu
  linear_combination
    -hb1 + ζ * hb0 - u * hm0 - u ^ 2 * hm1 - u ^ 3 * hm2 - u ^ 4 * hm3 +
    ((fderiv ℂ (e1FieldComp ψ 0) x v0 -
        (4 * B0 0 0 * e1FieldComp ψ 0 x + 4 * B0 1 0 * e1FieldComp ψ 1 x)) +
      (fderiv ℂ (e1FieldComp ψ 1) x v0 -
        ((3 * B0 0 0 + B0 1 1) * e1FieldComp ψ 1 x + 3 * B0 1 0 * e1FieldComp ψ 2 x +
          B0 0 1 * e1FieldComp ψ 0 x)) * u +
      (fderiv ℂ (e1FieldComp ψ 2) x v0 -
        ((2 * B0 0 0 + 2 * B0 1 1) * e1FieldComp ψ 2 x + 2 * B0 1 0 * e1FieldComp ψ 3 x +
          2 * B0 0 1 * e1FieldComp ψ 1 x)) * u ^ 2 +
      (fderiv ℂ (e1FieldComp ψ 3) x v0 -
        ((B0 0 0 + 3 * B0 1 1) * e1FieldComp ψ 3 x + B0 1 0 * e1FieldComp ψ 4 x +
          3 * B0 0 1 * e1FieldComp ψ 2 x)) * u ^ 3 +
      (fderiv ℂ (e1FieldComp ψ 4) x v0 -
        (4 * B0 1 1 * e1FieldComp ψ 4 x + 4 * B0 0 1 * e1FieldComp ψ 3 x)) * u ^ 4 -
      5 * B0 0 1 * e1FieldComp ψ 4 x * u ^ 5) * hzu

/-! ### Part 7: Analyticity of splitting components and `e1SplitNorm` -/

private theorem e1_frameVec_apply (E : Point → Matrix Index Index ℂ) (x : Point)
    (A A' : SpinIndex) (r : Index) : e1FrameVec E x A A' r = E x r (A, A') := by
  unfold e1FrameVec
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem e1_primedSpinConnDir_frameVec_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (A A' i j : SpinIndex) :
    AnalyticAt ℂ (fun y => e1PrimedSpinConnDir g E y (e1FrameVec E y A A') i j) x := by
  have heq : (fun y => e1PrimedSpinConnDir g E y (e1FrameVec E y A A') i j) =
      fun y => ∑ m : Index, E y m (A, A') * e1PrimedSpinConn g E y m i j := by
    funext y
    simp only [e1PrimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      e1_frameVec_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
    ((hE.2 x hx).1 m (A, A')).fun_mul (e1_primedSpinConn_analytic Λ g ρ E hg hE x hx m i j))

private theorem e1_frameCovDeriv_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ') (A A' : SpinIndex) (B : Fin 4 → SpinIndex) :
    AnalyticAt ℂ (fun y => e1FrameCovDeriv g E ψ y A A' B) x := by
  have hxρ : x ∈ ball (0 : Point) ρ := ball_subset_ball hρ' hx
  have h1 : AnalyticAt ℂ (fun y => fderiv ℂ (fun z => ψ z B) y (e1FrameVec E y A A')) x := by
    have heq : (fun y => fderiv ℂ (fun z => ψ z B) y (e1FrameVec E y A A')) =
        fun y => ∑ m : Index,
          DirectionalDerivatives.directional (Pi.single m (1 : ℂ)) (fun z => ψ z B) y *
            E y m (A, A') := by
      funext y
      rw [clm_apply_coordinate_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [e1_frameVec_apply]; rfl
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
      (DirectionalDerivatives.analyticAt_directional (hψ.2.1 B x hx) (Pi.single m 1)).fun_mul
        ((hE.2 x hxρ).1 m (A, A')))
  have h2 : AnalyticAt ℂ (fun y =>
      ∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E y (e1FrameVec E y A A') C' (B k) *
          ψ y (Function.update B k C')) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun k _ =>
      Finset.analyticAt_fun_sum Finset.univ (fun C' _ =>
        (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE x hxρ A A' C' (B k)).fun_mul
          (hψ.2.1 _ x hx)))
  exact h1.fun_sub h2

private theorem e1_splitNorthL_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ) (A : SpinIndex) :
    AnalyticOnNhd ℂ (e1SplitNorthL g E ψ A) (ball (0 : Point) ρ' ×ˢ Set.univ) := by
  intro p hp
  have hx : p.1 ∈ ball (0 : Point) ρ' := hp.1
  have hxρ : p.1 ∈ ball (0 : Point) ρ := ball_subset_ball hρ' hx
  have hd0 : AnalyticAt ℂ (fun q : Point × ℂ => e1FrameCovDeriv g E ψ q.1 A 0 (fun _ => 0)) p :=
    (e1_frameCovDeriv_analytic Λ g ρ E hg hE hρ' hψ p.1 hx A 0 (fun _ => 0)).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hB1 : AnalyticAt ℂ (fun q : Point × ℂ =>
      e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 A 1) 1 0) p :=
    (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE p.1 hxρ A 1 1 0).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hB0 : AnalyticAt ℂ (fun q : Point × ℂ =>
      e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 A 0) 1 0) p :=
    (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE p.1 hxρ A 0 1 0).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hp0 : AnalyticAt ℂ (fun q : Point × ℂ => e1FieldComp ψ 0 q.1) p :=
    (hψ.2.1 (fun i : Fin 4 => if (i : ℕ) < (0 : Fin 5) then 1 else 0) p.1 hx).comp
      (analyticAt_fst (𝕜 := ℂ))
  exact (hd0.fun_add ((analyticAt_const.fun_mul hB1).fun_mul hp0)).fun_sub
    (((analyticAt_const.fun_mul hB0).fun_mul hp0).fun_mul (analyticAt_snd (𝕜 := ℂ)))

private theorem e1_splitSouthL_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ) (A : SpinIndex) :
    AnalyticOnNhd ℂ (e1SplitSouthL g E ψ A) (ball (0 : Point) ρ' ×ˢ Set.univ) := by
  intro p hp
  have hx : p.1 ∈ ball (0 : Point) ρ' := hp.1
  have hxρ : p.1 ∈ ball (0 : Point) ρ := ball_subset_ball hρ' hx
  have hd4 : AnalyticAt ℂ (fun q : Point × ℂ => e1FrameCovDeriv g E ψ q.1 A 1 (fun _ => 1)) p :=
    (e1_frameCovDeriv_analytic Λ g ρ E hg hE hρ' hψ p.1 hx A 1 (fun _ => 1)).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hB0 : AnalyticAt ℂ (fun q : Point × ℂ =>
      e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 A 0) 0 1) p :=
    (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE p.1 hxρ A 0 0 1).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hB1 : AnalyticAt ℂ (fun q : Point × ℂ =>
      e1PrimedSpinConnDir g E q.1 (e1FrameVec E q.1 A 1) 0 1) p :=
    (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE p.1 hxρ A 1 0 1).comp
      (analyticAt_fst (𝕜 := ℂ))
  have hp4 : AnalyticAt ℂ (fun q : Point × ℂ => e1FieldComp ψ 4 q.1) p :=
    (hψ.2.1 (fun i : Fin 4 => if (i : ℕ) < (4 : Fin 5) then 1 else 0) p.1 hx).comp
      (analyticAt_fst (𝕜 := ℂ))
  exact (hd4.fun_add ((analyticAt_const.fun_mul hB0).fun_mul hp4)).fun_sub
    (((analyticAt_const.fun_mul hB1).fun_mul hp4).fun_mul (analyticAt_snd (𝕜 := ℂ)))

private theorem e1_alphaFreeMinor_analytic (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (p : Point × ℂ) (hx : p.1 ∈ ball (0 : Point) ρ) (B A : SpinIndex) :
    AnalyticAt ℂ (fun q => e1AlphaFreeMinor E a q B A) p := by
  have hE1 (r c : Index) : AnalyticAt ℂ (fun q : Point × ℂ => E q.1 r c) p :=
    ((hE.2 p.1 hx).1 r c).comp (analyticAt_fst (𝕜 := ℂ))
  have heq : (fun q : Point × ℂ => e1AlphaFreeMinor E a q B A) =
      if a then fun q => (-1 : ℂ) * E q.1 (B, 0) (A, 0) + q.2 * E q.1 (B, 0) (A, 1)
      else fun q => (-q.2) * E q.1 (B, 1) (A, 0) + E q.1 (B, 1) (A, 1) := by
    cases a <;> funext q <;>
      (simp only [e1AlphaFreeMinor, e1AlphaFree, e1AlphaU, e1AlphaV, e1AlphaSpaceVec,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, e1_alphaPiUp_eq,
        Bool.false_eq_true, ↓reduceIte]
       fin_cases A <;> simp <;> ring)
  rw [heq]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (((analyticAt_snd (𝕜 := ℂ)).fun_neg).fun_mul (hE1 (B, 1) (A, 0))).fun_add
      (hE1 (B, 1) (A, 1))
  · simp only [↓reduceIte]
    exact (analyticAt_const.fun_mul (hE1 (B, 0) (A, 0))).fun_add
      ((analyticAt_snd (𝕜 := ℂ)).fun_mul (hE1 (B, 0) (A, 1)))

private theorem e1_splitNorm_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hα : HasFlatCommutingAlpha g E R₀)
    (hψ : IsNegMasslessOn g E ρ' ψ) (a : Bool) (A : SpinIndex) :
    AnalyticOnNhd ℂ (e1SplitNorm g E ψ a A) (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) := by
  intro p hp
  have hxρ' : p.1 ∈ ball (0 : Point) ρ' := ball_subset_ball hR₀ hp.1
  have hxρ : p.1 ∈ ball (0 : Point) ρ := ball_subset_ball hρ' hxρ'
  have hM : ∀ i j, AnalyticAt ℂ (fun q => e1AlphaFreeMinor E a q i j) p :=
    fun i j => e1_alphaFreeMinor_analytic g ρ E hE a p hxρ i j
  have hdet : (e1AlphaFreeMinor E a p).det ≠ 0 := (hα.2 a p hp.1 hp.2).1
  unfold e1SplitNorm
  refine Finset.analyticAt_fun_sum Finset.univ (fun C _ => ?_)
  have hinv := AnalyticMatrixInverse.analyticAt_inverse_component
    (e1AlphaFreeMinor E a) hM hdet C A
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hinv.fun_mul (e1_splitNorthL_analytic Λ g ρ E hg hE hρ' hψ C p ⟨hxρ', trivial⟩)
  · simp only [↓reduceIte]
    exact hinv.fun_mul (e1_splitSouthL_analytic Λ g ρ E hg hE hρ' hψ C p ⟨hxρ', trivial⟩)

/-! ### Part 8: Proof of `d_α k = 0` (`e1RelDiff1E = 0`) on `B_{R₀} × D_4` -/

private theorem e1_relDiff1E_relDerivE_zero (g : MetricField)
    (E : Point → Matrix Index Index ℂ) {R₀ : ℝ}
    (hα : HasFlatCommutingAlpha g E R₀) (a : Bool) (w : ℤ)
    {f : Point × ℂ → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) (hf : AnalyticAt ℂ f p) :
    e1RelDiff1E g E a w (fun A q => e1RelDerivE g E a A w f q) p = 0 := by
  set E0 := e1AlphaFieldNorm g E a 0
  set E1 := e1AlphaFieldNorm g E a 1
  set α0 := e1AlphaRelConn g E a 0
  set α1 := e1AlphaRelConn g E a 1
  have hdata := hα.2 a p hp.1 hp.2
  have hE0 : AnalyticAt ℂ E0 p := (hdata.2.1 0).1
  have hE1 : AnalyticAt ℂ E1 p := (hdata.2.1 1).1
  have hLie : fderiv ℂ E1 p (E0 p) - fderiv ℂ E0 p (E1 p) = 0 := hdata.2.2.1
  have hα0 : AnalyticAt ℂ α0 p := hdata.2.2.2.1 0
  have hα1 : AnalyticAt ℂ α1 p := hdata.2.2.2.1 1
  have hdα : fderiv ℂ α1 p (E0 p) = fderiv ℂ α0 p (E1 p) := hdata.2.2.2.2
  have hstep : ∀ (V : Point × ℂ → Point × ℂ) (α : Point × ℂ → ℂ),
      AnalyticAt ℂ V p → AnalyticAt ℂ α p → ∀ v : Point × ℂ,
        fderiv ℂ (fun q => fderiv ℂ f q (V q) - (w : ℂ) * α q * f q) p v =
          (fderiv ℂ f p (fderiv ℂ V p v) + fderiv ℂ (fderiv ℂ f) p v (V p)) -
          (w : ℂ) * (fderiv ℂ α p v * f p + α p * fderiv ℂ f p v) := by
    intro V α hV hαA v
    have hd1 : DifferentiableAt ℂ (fun q => fderiv ℂ f q (V q)) p :=
      hf.fderiv.differentiableAt.clm_apply hV.differentiableAt
    have hd2 : DifferentiableAt ℂ (fun q => (w : ℂ) * α q * f q) p :=
      ((differentiableAt_const (w : ℂ)).fun_mul hαA.differentiableAt).fun_mul hf.differentiableAt
    have hsub := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L v) (fderiv_fun_sub hd1 hd2)
    change fderiv ℂ (fun q => fderiv ℂ f q (V q) - (w : ℂ) * α q * f q) p v =
      fderiv ℂ (fun q => fderiv ℂ f q (V q)) p v -
        fderiv ℂ (fun q => (w : ℂ) * α q * f q) p v at hsub
    rw [hsub]
    have h1 := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L v)
      (fderiv_clm_apply hf.fderiv.differentiableAt hV.differentiableAt)
    simp only [e1_clm_add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h1
    have h2' : HasFDerivAt (fun q => (w : ℂ) * (α q * f q))
        ((w : ℂ) • (α p • fderiv ℂ f p + f p • fderiv ℂ α p)) p :=
      (hαA.differentiableAt.hasFDerivAt.fun_mul hf.differentiableAt.hasFDerivAt).const_mul (w : ℂ)
    have h2eq : (fun q => (w : ℂ) * α q * f q) = fun q => (w : ℂ) * (α q * f q) := by
      funext q; ring
    rw [h2eq, h2'.fderiv, h1]
    simp only [e1_clm_smul_apply, e1_clm_add_apply, smul_eq_mul]
    ring
  have hfc : ContDiffAt ℂ ω f p := hf.contDiffAt
  have hsym : fderiv ℂ (fderiv ℂ f) p (E0 p) (E1 p) = fderiv ℂ (fderiv ℂ f) p (E1 p) (E0 p) :=
    hfc.isSymmSndFDerivAt (by simp) (E0 p) (E1 p)
  have hlie_app : fderiv ℂ f p (fderiv ℂ E1 p (E0 p)) - fderiv ℂ f p (fderiv ℂ E0 p (E1 p)) = 0 := by
    rw [← map_sub, hLie, map_zero]
  unfold e1RelDiff1E e1RelDerivE
  change (fderiv ℂ (fun q => fderiv ℂ f q (E1 q) - (w : ℂ) * α1 q * f q) p (E0 p) -
      (w : ℂ) * α0 p * (fderiv ℂ f p (E1 p) - (w : ℂ) * α1 p * f p)) -
    (fderiv ℂ (fun q => fderiv ℂ f q (E0 q) - (w : ℂ) * α0 q * f q) p (E1 p) -
      (w : ℂ) * α1 p * (fderiv ℂ f p (E0 p) - (w : ℂ) * α0 p * f p)) = 0
  rw [hstep E1 α1 hE1 hα1 (E0 p), hstep E0 α0 hE0 hα0 (E1 p), hsym, hdα]
  linear_combination hlie_app

private theorem e1_alphaFieldNorm_fst (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    (e1AlphaFieldNorm g E a A p).1 =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaSpaceVec E a C p := by
  unfold e1AlphaFieldNorm
  simp only [Prod.fst_sum, Prod.smul_fst]
  rfl

private theorem e1_primedSpinConnDir_sum (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {ι : Type*} (s : Finset ι) (x : Point) (v : ι → Point) :
    e1PrimedSpinConnDir g E x (∑ i ∈ s, v i) = ∑ i ∈ s, e1PrimedSpinConnDir g E x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p q
    simp [e1PrimedSpinConnDir]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, e1_primedSpinConnDir_add, ih]

private theorem e1_alphaLineAlpha_sum {ι : Type*} (s : Finset ι) (B : ι → SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    e1AlphaLineAlpha (∑ i ∈ s, B i) a ζ = ∑ i ∈ s, e1AlphaLineAlpha (B i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => cases a <;> simp [e1AlphaLineAlpha]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, e1_alphaLineAlpha_add, ih]

private theorem e1_relDerivE_eq_sum_relDerivL (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (w : ℤ)
    (f : Point × ℂ → ℂ) (p : Point × ℂ) :
    e1RelDerivE g E a A w f p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) * e1RelDerivL g E a C w f p := by
  have h1 : fderiv ℂ f p (e1AlphaFieldNorm g E a A p) =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        fderiv ℂ f p (e1AlphaField g E a C p) := by
    unfold e1AlphaFieldNorm
    rw [map_sum]
    apply Finset.sum_congr rfl; intro C _
    rw [map_smul, smul_eq_mul]
  have h2 : e1AlphaRelConn g E a A p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        e1AlphaLineAlpha (e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a C p)) a p.2 := by
    unfold e1AlphaRelConn
    rw [e1_alphaFieldNorm_fst, e1_primedSpinConnDir_sum]
    simp_rw [e1_primedSpinConnDir_smul]
    rw [e1_alphaLineAlpha_sum]
    apply Finset.sum_congr rfl; intro C _
    exact e1_alphaLineAlpha_smul _ _ _ _
  unfold e1RelDerivE e1RelDerivL
  rw [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro C _
  ring

private def e1AlphaTransMat (E : Point → Matrix Index Index ℂ) (p : Point × ℂ) :
    Matrix SpinIndex SpinIndex ℂ :=
  p.2 • (e1AlphaFreeMinor E true (e1ChartInv p) * (e1AlphaFreeMinor E false p)⁻¹)

private theorem e1_alphaTransMat_eq_fieldNorm (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (p : Point × ℂ) (hζ : p.2 ≠ 0) (B A : SpinIndex) :
    e1AlphaTransMat E p B A = (e1AlphaFieldNorm g E false A p).1 (B, 0) := by
  unfold e1AlphaTransMat
  rw [e1_alphaFieldNorm_fst]
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro C _
  have hchart := congrArg (fun v : Point => v (B, 0))
    (e1_alphaSpaceVec_chart E C p.1 p.2 hζ)
  change p.2 * (e1AlphaFree true (e1AlphaSpaceVec E true C (p.1, p.2⁻¹)) B *
      (e1AlphaFreeMinor E false p)⁻¹ C A) =
    (e1AlphaFreeMinor E false p)⁻¹ C A * e1AlphaSpaceVec E false C (p.1, p.2) (B, 0)
  rw [hchart]
  simp only [e1AlphaFree, ↓reduceIte, e1AlphaU, Pi.smul_apply, smul_eq_mul]
  ring

private theorem e1_relDerivE_chart_change (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {R₀ : ℝ} (hα : HasFlatCommutingAlpha g E R₀)
    {fN fS : Point × ℂ → ℂ}
    (hfS : DifferentiableOn ℂ fS (ball (0 : Point) R₀ ×ˢ {ξ : ℂ | (4 : ℝ)⁻¹ < ‖ξ‖ ∧ ‖ξ‖ < 4}))
    (hrel : ∀ x ∈ ball (0 : Point) R₀, ∀ ζ : ℂ, (4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 →
      fN (x, ζ) = ζ ^ (-6 : ℤ) * fS (x, ζ⁻¹))
    {x : Point} (hx : x ∈ ball (0 : Point) R₀)
    {ζ : ℂ} (hζ1 : (4 : ℝ)⁻¹ < ‖ζ‖) (hζ2 : ‖ζ‖ < 4) (A : SpinIndex) :
    e1RelDerivE g E false A (-6) fN (x, ζ) =
      ζ ^ (-6 : ℤ) *
        ∑ B : SpinIndex, e1AlphaTransMat E (x, ζ) B A *
          e1RelDerivE g E true B (-6) fS (x, ζ⁻¹) := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
  have hζinv4 : ζ⁻¹ ∈ ball (0 : ℂ) 4 := by
    rw [mem_ball_zero_iff, norm_inv]
    have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) hζ1
    simpa only [inv_inv] using hlt
  have hdetS : (e1AlphaFreeMinor E true (x, ζ⁻¹)).det ≠ 0 := (hα.2 true (x, ζ⁻¹) hx hζinv4).1
  have hMS_inv : (e1AlphaFreeMinor E true (x, ζ⁻¹))⁻¹ * e1AlphaFreeMinor E true (x, ζ⁻¹) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetS)
  have hL_from_E : ∀ C : SpinIndex,
      e1RelDerivL g E true C (-6) fS (x, ζ⁻¹) =
        ∑ B : SpinIndex, e1AlphaFreeMinor E true (x, ζ⁻¹) B C *
          e1RelDerivE g E true B (-6) fS (x, ζ⁻¹) := by
    intro C
    simp_rw [e1_relDerivE_eq_sum_relDerivL, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ D : SpinIndex,
        (∑ B : SpinIndex, e1AlphaFreeMinor E true (x, ζ⁻¹) B C *
          ((e1AlphaFreeMinor E true (x, ζ⁻¹))⁻¹ D B * e1RelDerivL g E true D (-6) fS (x, ζ⁻¹))) =
        (if D = C then (1 : ℂ) else 0) * e1RelDerivL g E true D (-6) fS (x, ζ⁻¹) := by
      intro D
      have h1 : (∑ B : SpinIndex, e1AlphaFreeMinor E true (x, ζ⁻¹) B C *
          ((e1AlphaFreeMinor E true (x, ζ⁻¹))⁻¹ D B * e1RelDerivL g E true D (-6) fS (x, ζ⁻¹))) =
          (((e1AlphaFreeMinor E true (x, ζ⁻¹))⁻¹ * e1AlphaFreeMinor E true (x, ζ⁻¹)) D C) *
            e1RelDerivL g E true D (-6) fS (x, ζ⁻¹) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro B _; ring
      rw [h1, hMS_inv, Matrix.one_apply]
    simp_rw [hterm]
    simp
  have hL_cc := fun C =>
    e1_relDerivL_chart_change g E isOpen_ball (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
      (by simpa only [inv_inv] using hfS) hrel hx hζ1 hζ2 C
  rw [e1_relDerivE_eq_sum_relDerivL]
  simp_rw [hL_cc, hL_from_E]
  have hzp : ζ ^ ((-6 : ℤ) + 1) = ζ ^ (-6 : ℤ) * ζ := zpow_add_one₀ hζ0 (-6)
  simp_rw [hzp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro B _
  unfold e1AlphaTransMat e1ChartInv
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro C _
  ring

private theorem e1_omega_chart_change (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hα : HasFlatCommutingAlpha g E R₀)
    (hψ : IsNegMasslessOn g E ρ' ψ)
    {x : Point} (hx : x ∈ ball (0 : Point) R₀)
    {ζ : ℂ} (hζ1 : (4 : ℝ)⁻¹ < ‖ζ‖) (hζ2 : ‖ζ‖ < 4) :
    (e1AlphaFreeMinor E false (x, ζ)).det *
        e1RelDiff1E g E false (-6) (e1SplitNorm g E ψ false) (x, ζ) =
      ζ ^ (-4 : ℤ) * (e1AlphaFreeMinor E true (x, ζ⁻¹)).det *
        e1RelDiff1E g E true (-6) (e1SplitNorm g E ψ true) (x, ζ⁻¹) := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
  have hζ_ball : ζ ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr hζ2
  set U_ann : Set ℂ := {z : ℂ | (4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4}
  have hU_ann : IsOpen U_ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set Ω_ann : Set (Point × ℂ) := ball (0 : Point) R₀ ×ˢ U_ann
  have hΩ_ann : IsOpen Ω_ann := isOpen_ball.prod hU_ann
  have hp_mem : (x, ζ) ∈ Ω_ann := ⟨hx, hζ1, hζ2⟩
  have hΩ_sub : Ω_ann ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := fun q hq =>
    ⟨hq.1, mem_ball_zero_iff.mpr hq.2.2⟩
  have hinv_mem : ∀ q ∈ Ω_ann, e1ChartInv q ∈ Ω_ann := fun q hq => by
    refine ⟨hq.1, ?_, ?_⟩
    · show (4 : ℝ)⁻¹ < ‖q.2⁻¹‖
      rw [norm_inv]; exact inv_strictAnti₀ (by linarith [hq.2.1]) hq.2.2
    · show ‖q.2⁻¹‖ < 4
      rw [norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) hq.2.1
      simpa only [inv_inv] using hlt
  have hq0 : ∀ q ∈ Ω_ann, q.2 ≠ 0 := fun q hq h0 => by
    have h1 := hq.2.1; rw [h0, norm_zero] at h1; linarith
  set kN := e1SplitNorm g E ψ false
  set kS := e1SplitNorm g E ψ true
  set uS : SpinIndex → Point × ℂ → ℂ := fun B q => q.2 ^ (-6 : ℤ) * kS B (e1ChartInv q)
  set gN : SpinIndex → Point × ℂ → ℂ := fun A q =>
    ∑ B : SpinIndex, e1AlphaTransMat E q B A * uS B q
  have hkN_an : ∀ A, AnalyticOnNhd ℂ (kN A) (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) :=
    fun A => e1_splitNorm_analytic Λ g ρ E hg hE hR₀ hρ' hα hψ false A
  have hkS_an : ∀ B, AnalyticOnNhd ℂ (kS B) (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) :=
    fun B => e1_splitNorm_analytic Λ g ρ E hg hE hR₀ hρ' hα hψ true B
  have huS_diff : ∀ B, DifferentiableOn ℂ (uS B) Ω_ann := by
    intro B q hq
    have hq_inv : DifferentiableAt ℂ e1ChartInv q :=
      (e1_hasFDerivAt_chartInv q.1 q.2 (hq0 q hq)).differentiableAt
    have hkS_at : DifferentiableAt ℂ (kS B) (e1ChartInv q) :=
      (hkS_an B (e1ChartInv q) (hΩ_sub (hinv_mem q hq))).differentiableAt
    have hpow : DifferentiableAt ℂ (fun p : Point × ℂ => p.2 ^ (-6 : ℤ)) q :=
      (hasDerivAt_zpow (-6) q.2 (Or.inl (hq0 q hq))).differentiableAt.comp q differentiableAt_snd
    exact (hpow.fun_mul (hkS_at.comp q hq_inv)).differentiableWithinAt
  have hP_ev : ∀ B A, (fun q => e1AlphaTransMat E q B A) =ᶠ[𝓝 (x, ζ)]
      (fun q => (e1AlphaFieldNorm g E false A q).1 (B, 0)) := fun B A =>
    Filter.Eventually.mono (hΩ_ann.mem_nhds hp_mem)
      (fun q hq => e1_alphaTransMat_eq_fieldNorm g E q (hq0 q hq) B A)
  have hP_diff : ∀ B A, DifferentiableAt ℂ (fun q => e1AlphaTransMat E q B A) (x, ζ) := by
    intro B A
    let πB : (Point × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (B, (0 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    have h1 : DifferentiableAt ℂ (fun q => πB (e1AlphaFieldNorm g E false A q)) (x, ζ) :=
      πB.differentiableAt.comp (x, ζ) ((hα.2 false (x, ζ) hx hζ_ball).2.1 A).1.differentiableAt
    exact h1.congr_of_eventuallyEq (hP_ev B A)
  have hP_curl : ∀ B : SpinIndex,
      fderiv ℂ (fun q => e1AlphaTransMat E q B 1) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) -
      fderiv ℂ (fun q => e1AlphaTransMat E q B 0) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) = 0 := by
    intro B
    let πB : (Point × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (B, (0 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    have hfd : ∀ A : SpinIndex,
        fderiv ℂ (fun q => e1AlphaTransMat E q B A) (x, ζ) =
          πB.comp (fderiv ℂ (e1AlphaFieldNorm g E false A) (x, ζ)) := by
      intro A
      rw [(hP_ev B A).fderiv_eq]
      have hcomp := πB.hasFDerivAt.comp (x, ζ)
        ((hα.2 false (x, ζ) hx hζ_ball).2.1 A).1.differentiableAt.hasFDerivAt
      exact hcomp.fderiv
    rw [hfd 1, hfd 0]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← map_sub]
    have hlie : fderiv ℂ (e1AlphaFieldNorm g E false 1) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) -
        fderiv ℂ (e1AlphaFieldNorm g E false 0) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) = 0 :=
      (hα.2 false (x, ζ) hx hζ_ball).2.2.1
    rw [hlie, map_zero]
  have hsplit_norm : ∀ A : SpinIndex, ∀ q ∈ Ω_ann,
      gN A q - kN A q = e1RelDerivE g E false A (-6) (e1FiveTermLift ψ) q := by
    intro A q hq
    have hq_inv_mem := hΩ_sub (hinv_mem q hq)
    have hdetS : (e1AlphaFreeMinor E true (e1ChartInv q)).det ≠ 0 :=
      (hα.2 true (e1ChartInv q) hq_inv_mem.1 hq_inv_mem.2).1
    have hMS_inv : (e1AlphaFreeMinor E true (e1ChartInv q))⁻¹ *
        e1AlphaFreeMinor E true (e1ChartInv q) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetS)
    have hkS_from_L : ∀ C : SpinIndex,
        e1SplitSouthL g E ψ C (e1ChartInv q) =
          ∑ B : SpinIndex, e1AlphaFreeMinor E true (e1ChartInv q) B C * kS B (e1ChartInv q) := by
      intro C
      have hterm : ∀ B : SpinIndex,
          e1AlphaFreeMinor E true (e1ChartInv q) B C * kS B (e1ChartInv q) =
            ∑ D : SpinIndex, e1AlphaFreeMinor E true (e1ChartInv q) B C *
              ((e1AlphaFreeMinor E true (e1ChartInv q))⁻¹ D B *
                e1SplitSouthL g E ψ D (e1ChartInv q)) := by
        intro B
        simp only [kS, e1SplitNorm, ↓reduceIte, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcoll : ∀ D : SpinIndex,
          (∑ B : SpinIndex, e1AlphaFreeMinor E true (e1ChartInv q) B C *
            ((e1AlphaFreeMinor E true (e1ChartInv q))⁻¹ D B *
              e1SplitSouthL g E ψ D (e1ChartInv q))) =
          (if D = C then (1 : ℂ) else 0) * e1SplitSouthL g E ψ D (e1ChartInv q) := by
        intro D
        have h1 : (∑ B : SpinIndex, e1AlphaFreeMinor E true (e1ChartInv q) B C *
            ((e1AlphaFreeMinor E true (e1ChartInv q))⁻¹ D B *
              e1SplitSouthL g E ψ D (e1ChartInv q))) =
            (((e1AlphaFreeMinor E true (e1ChartInv q))⁻¹ *
              e1AlphaFreeMinor E true (e1ChartInv q)) D C) *
              e1SplitSouthL g E ψ D (e1ChartInv q) := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro B _; ring
        rw [h1, hMS_inv, Matrix.one_apply]
      simp_rw [hcoll]
      simp
    rw [e1_relDerivE_eq_sum_relDerivL]
    have hsplitL : ∀ C : SpinIndex,
        e1RelDerivL g E false C (-6) (e1FiveTermLift ψ) q =
          q.2 ^ (-5 : ℤ) * e1SplitSouthL g E ψ C (e1ChartInv q) - e1SplitNorthL g E ψ C q :=
      fun C => (e1_fiveTermLift_split_eq Λ g ρ E hg hE hρ' hψ
        (ball_subset_ball hR₀ hq.1) (hq0 q hq) C).symm
    simp_rw [hsplitL, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [hkS_from_L]
    have hzp : q.2 ^ (-5 : ℤ) = q.2 ^ (-6 : ℤ) * q.2 := by
      have h1 := zpow_add_one₀ (hq0 q hq) (-6)
      simpa using h1
    simp_rw [hzp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro B _
    unfold e1AlphaTransMat uS
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro C _
    ring
  have hlift_an : AnalyticAt ℂ (e1FiveTermLift ψ) (x, ζ) := by
    unfold e1FiveTermLift
    refine Finset.analyticAt_fun_sum Finset.univ (fun j _ => ?_)
    have hcomp : AnalyticAt ℂ (e1FieldComp ψ j) (x, ζ).1 :=
      hψ.2.1 _ x (ball_subset_ball hR₀ hx)
    have h1 : AnalyticAt ℂ (fun q : Point × ℂ => e1FieldComp ψ j q.1) (x, ζ) := by
      have h1' : AnalyticAt ℂ (e1FieldComp ψ j ∘ fun q : Point × ℂ => q.1) (x, ζ) :=
        hcomp.comp (analyticAt_fst (𝕜 := ℂ))
      exact h1'
    have hpow_eq : (fun q : Point × ℂ => q.2 ^ (-((j : ℕ) : ℤ) - 1)) =
        fun q : Point × ℂ => (q.2 ^ ((j : ℕ) + 1))⁻¹ := by
      funext q
      rw [show (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
    have h2 : AnalyticAt ℂ (fun q : Point × ℂ => q.2 ^ (-((j : ℕ) : ℤ) - 1)) (x, ζ) := by
      rw [hpow_eq]
      exact ((analyticAt_snd (𝕜 := ℂ)).pow ((j : ℕ) + 1)).fun_inv (pow_ne_zero _ hζ0)
    exact h1.fun_mul h2
  have hdiff_zero : e1RelDiff1E g E false (-6) (fun A q => gN A q - kN A q) (x, ζ) = 0 := by
    have hev : ∀ A : SpinIndex,
        (fun q => gN A q - kN A q) =ᶠ[𝓝 (x, ζ)]
          (fun q => e1RelDerivE g E false A (-6) (e1FiveTermLift ψ) q) := fun A =>
      Filter.Eventually.mono (hΩ_ann.mem_nhds hp_mem) (fun q hq => hsplit_norm A q hq)
    have hval : ∀ A : SpinIndex,
        gN A (x, ζ) - kN A (x, ζ) = e1RelDerivE g E false A (-6) (e1FiveTermLift ψ) (x, ζ) :=
      fun A => hsplit_norm A (x, ζ) hp_mem
    unfold e1RelDiff1E e1RelDerivE
    dsimp only
    rw [(hev 1).fderiv_eq, (hev 0).fderiv_eq, hval 1, hval 0]
    exact e1_relDiff1E_relDerivE_zero g E hα false (-6) (hΩ_sub hp_mem) hlift_an
  have hgN_diff : ∀ A, DifferentiableAt ℂ (gN A) (x, ζ) := fun A =>
    DifferentiableAt.fun_sum (fun B _ =>
      (hP_diff B A).fun_mul ((huS_diff B).differentiableAt (hΩ_ann.mem_nhds hp_mem)))
  have hkN_diff : ∀ A, DifferentiableAt ℂ (kN A) (x, ζ) :=
    fun A => (hkN_an A (x, ζ) (hΩ_sub hp_mem)).differentiableAt
  have hsub_rel : e1RelDiff1E g E false (-6) (fun A q => gN A q - kN A q) (x, ζ) =
      e1RelDiff1E g E false (-6) gN (x, ζ) - e1RelDiff1E g E false (-6) kN (x, ζ) := by
    unfold e1RelDiff1E e1RelDerivE
    have h1 := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaFieldNorm g E false 0 (x, ζ)))
      (fderiv_fun_sub (hgN_diff 1) (hkN_diff 1))
    have h0 := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaFieldNorm g E false 1 (x, ζ)))
      (fderiv_fun_sub (hgN_diff 0) (hkN_diff 0))
    change (fderiv ℂ (fun q => gN 1 q - kN 1 q) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) - _) -
      (fderiv ℂ (fun q => gN 0 q - kN 0 q) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) - _) = _
    change fderiv ℂ (fun q => gN 1 q - kN 1 q) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) =
      fderiv ℂ (gN 1) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) -
        fderiv ℂ (kN 1) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) at h1
    change fderiv ℂ (fun q => gN 0 q - kN 0 q) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) =
      fderiv ℂ (gN 0) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) -
        fderiv ℂ (kN 0) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) at h0
    rw [h1, h0]; ring
  have hgN_rel : ∀ (C A : SpinIndex),
      e1RelDerivE g E false C (-6) (gN A) (x, ζ) =
        ∑ B : SpinIndex,
          (fderiv ℂ (fun q => e1AlphaTransMat E q B A) (x, ζ) (e1AlphaFieldNorm g E false C (x, ζ)) *
            uS B (x, ζ) +
          e1AlphaTransMat E (x, ζ) B A * e1RelDerivE g E false C (-6) (uS B) (x, ζ)) := by
    intro C A
    have hfd_sum : fderiv ℂ (gN A) (x, ζ) (e1AlphaFieldNorm g E false C (x, ζ)) =
        ∑ B : SpinIndex,
          (fderiv ℂ (fun q => e1AlphaTransMat E q B A) (x, ζ) (e1AlphaFieldNorm g E false C (x, ζ)) *
            uS B (x, ζ) +
          e1AlphaTransMat E (x, ζ) B A *
            fderiv ℂ (uS B) (x, ζ) (e1AlphaFieldNorm g E false C (x, ζ))) := by
      have hfd := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaFieldNorm g E false C (x, ζ)))
        (fderiv_fun_sum (u := Finset.univ) (fun B _ =>
          (hP_diff B A).fun_mul ((huS_diff B).differentiableAt (hΩ_ann.mem_nhds hp_mem))))
      rw [sum_apply] at hfd
      rw [hfd]
      apply Finset.sum_congr rfl; intro B _
      have hm := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaFieldNorm g E false C (x, ζ)))
        (fderiv_fun_mul (hP_diff B A) ((huS_diff B).differentiableAt (hΩ_ann.mem_nhds hp_mem)))
      simp only [e1_clm_add_apply, e1_clm_smul_apply, smul_eq_mul] at hm
      rw [hm]; ring
    unfold e1RelDerivE
    rw [hfd_sum]
    simp only [gN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro B _; ring
  have huS_rel : ∀ (C B : SpinIndex),
      e1RelDerivE g E false C (-6) (uS B) (x, ζ) =
        ζ ^ (-6 : ℤ) * ∑ D : SpinIndex, e1AlphaTransMat E (x, ζ) D C *
          e1RelDerivE g E true D (-6) (kS B) (x, ζ⁻¹) := fun C B =>
    e1_relDerivE_chart_change g E hα
      ((hkS_an B).differentiableOn.mono hΩ_sub) (fun _ _ _ _ _ => rfl) hx hζ1 hζ2 C
  have hgN_d1 : e1RelDiff1E g E false (-6) gN (x, ζ) =
      ζ ^ (-6 : ℤ) * (e1AlphaTransMat E (x, ζ)).det *
        e1RelDiff1E g E true (-6) kS (x, ζ⁻¹) := by
    unfold e1RelDiff1E
    rw [hgN_rel 0 1, hgN_rel 1 0, ← Finset.sum_sub_distrib]
    have hzero_c : ∀ B : SpinIndex,
        (fderiv ℂ (fun q => e1AlphaTransMat E q B 1) (x, ζ) (e1AlphaFieldNorm g E false 0 (x, ζ)) *
            uS B (x, ζ) +
          e1AlphaTransMat E (x, ζ) B 1 * e1RelDerivE g E false 0 (-6) (uS B) (x, ζ)) -
        (fderiv ℂ (fun q => e1AlphaTransMat E q B 0) (x, ζ) (e1AlphaFieldNorm g E false 1 (x, ζ)) *
            uS B (x, ζ) +
          e1AlphaTransMat E (x, ζ) B 0 * e1RelDerivE g E false 1 (-6) (uS B) (x, ζ)) =
        e1AlphaTransMat E (x, ζ) B 1 * e1RelDerivE g E false 0 (-6) (uS B) (x, ζ) -
          e1AlphaTransMat E (x, ζ) B 0 * e1RelDerivE g E false 1 (-6) (uS B) (x, ζ) := by
      intro B
      linear_combination uS B (x, ζ) * hP_curl B
    simp_rw [hzero_c, huS_rel, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have hEqN : e1RelDiff1E g E false (-6) kN (x, ζ) =
      ζ ^ (-6 : ℤ) * (e1AlphaTransMat E (x, ζ)).det *
        e1RelDiff1E g E true (-6) kS (x, ζ⁻¹) := by
    rw [hsub_rel, hgN_d1] at hdiff_zero
    linear_combination -hdiff_zero
  have hdetN : (e1AlphaFreeMinor E false (x, ζ)).det ≠ 0 := (hα.2 false (x, ζ) hx hζ_ball).1
  have hdetP : (e1AlphaTransMat E (x, ζ)).det =
      ζ ^ (2 : ℕ) * (e1AlphaFreeMinor E true (x, ζ⁻¹)).det *
        ((e1AlphaFreeMinor E false (x, ζ)).det)⁻¹ := by
    unfold e1AlphaTransMat e1ChartInv
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_nonsing_inv, Fintype.card_fin]
    simp only [Ring.inverse_eq_inv]
    ring
  have hzp4 : ζ ^ (-6 : ℤ) * ζ ^ (2 : ℕ) = ζ ^ (-4 : ℤ) := by
    rw [← zpow_natCast ζ 2, ← zpow_add₀ hζ0]
    rfl
  rw [hEqN, hdetP]
  have hcancel : (e1AlphaFreeMinor E false (x, ζ)).det *
      ((e1AlphaFreeMinor E false (x, ζ)).det)⁻¹ = 1 := mul_inv_cancel₀ hdetN
  linear_combination
    ζ ^ (-6 : ℤ) * ζ ^ (2 : ℕ) * (e1AlphaFreeMinor E true (x, ζ⁻¹)).det *
      e1RelDiff1E g E true (-6) kS (x, ζ⁻¹) * hcancel +
    (e1AlphaFreeMinor E true (x, ζ⁻¹)).det * e1RelDiff1E g E true (-6) kS (x, ζ⁻¹) * hzp4

private theorem e1_relDiff1E_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hα : HasFlatCommutingAlpha g E R₀)
    (hψ : IsNegMasslessOn g E ρ' ψ) (a : Bool) :
    AnalyticOnNhd ℂ (e1RelDiff1E g E a (-6) (e1SplitNorm g E ψ a))
      (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) := by
  intro p hp
  have hk_an := fun A => e1_splitNorm_analytic Λ g ρ E hg hE hR₀ hρ' hα hψ a A p hp
  have hE_an := fun A => ((hα.2 a p hp.1 hp.2).2.1 A).1
  have hα_an := fun A => (hα.2 a p hp.1 hp.2).2.2.2.1 A
  have hD_an : ∀ A B : SpinIndex,
      AnalyticAt ℂ (e1RelDerivE g E a A (-6) (e1SplitNorm g E ψ a B)) p := by
    intro A B
    have hfd_apply : AnalyticAt ℂ (fun q =>
        fderiv ℂ (e1SplitNorm g E ψ a B) q (e1AlphaFieldNorm g E a A q)) p := by
      have heq : (fun q => fderiv ℂ (e1SplitNorm g E ψ a B) q (e1AlphaFieldNorm g E a A q)) =
          fun q =>
            (∑ m : Index,
              DirectionalDerivatives.directional (Pi.single m (1 : ℂ), (0 : ℂ))
                (e1SplitNorm g E ψ a B) q * (e1AlphaFieldNorm g E a A q).1 m) +
            DirectionalDerivatives.directional ((0 : Point), (1 : ℂ))
              (e1SplitNorm g E ψ a B) q * (e1AlphaFieldNorm g E a A q).2 := by
        funext q
        have hv : e1AlphaFieldNorm g E a A q =
            (∑ m : Index, (e1AlphaFieldNorm g E a A q).1 m • (Pi.single m (1 : ℂ), (0 : ℂ))) +
              (e1AlphaFieldNorm g E a A q).2 • ((0 : Point), (1 : ℂ)) := by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
            exact (pi_eq_sum_univ' (e1AlphaFieldNorm g E a A q).1)
          · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
              Finset.sum_const_zero, zero_add, mul_one]
        conv_lhs => rw [hv]
        rw [map_add, map_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro m _
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        · rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rw [heq]
      have hfst_m : ∀ m : Index, AnalyticAt ℂ (fun q => (e1AlphaFieldNorm g E a A q).1 m) p := by
        intro m
        let πm : (Point × ℂ) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj m).comp (ContinuousLinearMap.fst ℂ Point ℂ)
        exact (πm.analyticAt _).comp (hE_an A)
      have hsnd : AnalyticAt ℂ (fun q => (e1AlphaFieldNorm g E a A q).2) p :=
        ((ContinuousLinearMap.snd ℂ Point ℂ).analyticAt _).comp (hE_an A)
      exact (Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
        (DirectionalDerivatives.analyticAt_directional (hk_an B) (Pi.single m 1, 0)).fun_mul
          (hfst_m m))).fun_add
        ((DirectionalDerivatives.analyticAt_directional (hk_an B) (0, 1)).fun_mul hsnd)
    exact hfd_apply.fun_sub ((analyticAt_const.fun_mul (hα_an A)).fun_mul (hk_an B))
  exact (hD_an 0 1).fun_sub (hD_an 1 0)

private theorem e1_splitNorm_relDiff1E_zero (hNegZero : T_holo_entire_negative_growth_zero)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hα : HasFlatCommutingAlpha g E R₀)
    (hψ : IsNegMasslessOn g E ρ' ψ) (a : Bool) {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) :
    e1RelDiff1E g E a (-6) (e1SplitNorm g E ψ a) p = 0 := by
  rcases p with ⟨x, z⟩
  have hx : x ∈ ball (0 : Point) R₀ := hp.1
  have hz4 : ‖z‖ < 4 := mem_ball_zero_iff.mp hp.2
  have hxρ : x ∈ ball (0 : Point) ρ := ball_subset_ball hρ' (ball_subset_ball hR₀ hx)
  set ωN : ℂ → ℂ := fun ζ =>
    (e1AlphaFreeMinor E false (x, ζ)).det *
      e1RelDiff1E g E false (-6) (e1SplitNorm g E ψ false) (x, ζ)
  set ωS : ℂ → ℂ := fun ξ =>
    (e1AlphaFreeMinor E true (x, ξ)).det *
      e1RelDiff1E g E true (-6) (e1SplitNorm g E ψ true) (x, ξ)
  have hωN_diff : DifferentiableOn ℂ ωN (ball (0 : ℂ) 4) := fun ζ hζ => by
    have hdet_an : AnalyticAt ℂ (fun q => (e1AlphaFreeMinor E false q).det) (x, ζ) :=
      AnalyticMatrixInverse.analyticAt_det (e1AlphaFreeMinor E false)
        (fun i j => e1_alphaFreeMinor_analytic g ρ E hE false (x, ζ) hxρ i j)
    have hr_an := e1_relDiff1E_analytic Λ g ρ E hg hE hR₀ hρ' hα hψ false (x, ζ) ⟨hx, hζ⟩
    exact ((hdet_an.fun_mul hr_an).differentiableAt.comp ζ
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  have hωS_diff : DifferentiableOn ℂ ωS (ball (0 : ℂ) 4) := fun ξ hξ => by
    have hdet_an : AnalyticAt ℂ (fun q => (e1AlphaFreeMinor E true q).det) (x, ξ) :=
      AnalyticMatrixInverse.analyticAt_det (e1AlphaFreeMinor E true)
        (fun i j => e1_alphaFreeMinor_analytic g ρ E hE true (x, ξ) hxρ i j)
    have hr_an := e1_relDiff1E_analytic Λ g ρ E hg hE hR₀ hρ' hα hψ true (x, ξ) ⟨hx, hξ⟩
    exact ((hdet_an.fun_mul hr_an).differentiableAt.comp ξ
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  have hrelNS : ∀ ζ : ℂ, (4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 → ωN ζ = ζ ^ (-4 : ℤ) * ωS ζ⁻¹ := by
    intro ζ h1 h2
    have hcc := e1_omega_chart_change Λ g ρ E hg hE hR₀ hρ' hα hψ hx h1 h2
    simpa only [ωN, ωS, mul_assoc] using hcc
  have hrelSN : ∀ ξ : ℂ, (4 : ℝ)⁻¹ < ‖ξ‖ → ‖ξ‖ < 4 → ωS ξ = ξ ^ (-4 : ℤ) * ωN ξ⁻¹ := by
    intro ξ h1 h2
    have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have hi1 : (4 : ℝ)⁻¹ < ‖ξ⁻¹‖ := by
      rw [norm_inv]; exact inv_strictAnti₀ (by linarith) h2
    have hi2 : ‖ξ⁻¹‖ < 4 := by
      rw [norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) h1
      simpa only [inv_inv] using hlt
    have hcc := hrelNS ξ⁻¹ hi1 hi2
    rw [inv_inv] at hcc
    rw [hcc, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hξ0]
    simp
  have hq42 : (4 : ℝ)⁻¹ < (2 : ℝ)⁻¹ := by norm_num
  have hq21 : (2 : ℝ)⁻¹ < 1 := by norm_num
  set f : ℂ → ℂ := fun w => if ‖w‖ < 2 then ωN w else w ^ (-4 : ℤ) * ωS w⁻¹
  set g_ent : ℂ → ℂ := fun w => if ‖w‖ < 2 then ωS w else w ^ (-4 : ℤ) * ωN w⁻¹
  have hf_diff : Differentiable ℂ f := by
    intro w
    by_cases hw : ‖w‖ < 2
    · have hmem : w ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr hw
      have hev : f =ᶠ[𝓝 w] ωN := Filter.Eventually.mono (isOpen_ball.mem_nhds hmem)
        (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
      have hd : DifferentiableAt ℂ ωN w :=
        hωN_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
      exact hd.congr_of_eventuallyEq hev
    · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
      have hU : IsOpen {t : ℂ | 1 < ‖t‖} := isOpen_lt continuous_const continuous_norm
      have hev : f =ᶠ[𝓝 w] (fun t => t ^ (-4 : ℤ) * ωS t⁻¹) :=
        Filter.Eventually.mono (hU.mem_nhds hw1) (fun t ht => by
          by_cases ht2 : ‖t‖ < 2
          · rw [show f t = ωN t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
            exact hrelNS t (by linarith) (by linarith)
          · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
      have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
      have hwinv4 : w⁻¹ ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff, norm_inv]
        have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
        linarith
      have hd : DifferentiableAt ℂ (fun t => t ^ (-4 : ℤ) * ωS t⁻¹) w :=
        (hasDerivAt_zpow (-4) w (Or.inl hw0)).differentiableAt.fun_mul
          ((hωS_diff.differentiableAt (isOpen_ball.mem_nhds hwinv4)).comp w
            (hasDerivAt_inv hw0).differentiableAt)
      exact hd.congr_of_eventuallyEq hev
  have hg_diff : Differentiable ℂ g_ent := by
    intro w
    by_cases hw : ‖w‖ < 2
    · have hmem : w ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr hw
      have hev : g_ent =ᶠ[𝓝 w] ωS := Filter.Eventually.mono (isOpen_ball.mem_nhds hmem)
        (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
      have hd : DifferentiableAt ℂ ωS w :=
        hωS_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
      exact hd.congr_of_eventuallyEq hev
    · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
      have hU : IsOpen {t : ℂ | 1 < ‖t‖} := isOpen_lt continuous_const continuous_norm
      have hev : g_ent =ᶠ[𝓝 w] (fun t => t ^ (-4 : ℤ) * ωN t⁻¹) :=
        Filter.Eventually.mono (hU.mem_nhds hw1) (fun t ht => by
          by_cases ht2 : ‖t‖ < 2
          · rw [show g_ent t = ωS t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
            exact hrelSN t (by linarith) (by linarith)
          · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
      have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
      have hwinv4 : w⁻¹ ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff, norm_inv]
        have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
        linarith
      have hd : DifferentiableAt ℂ (fun t => t ^ (-4 : ℤ) * ωN t⁻¹) w :=
        (hasDerivAt_zpow (-4) w (Or.inl hw0)).differentiableAt.fun_mul
          ((hωN_diff.differentiableAt (isOpen_ball.mem_nhds hwinv4)).comp w
            (hasDerivAt_inv hw0).differentiableAt)
      exact hd.congr_of_eventuallyEq hev
  have hfg : ∀ w : ℂ, w ≠ 0 → f w = w ^ (-4 : ℤ) * g_ent w⁻¹ := by
    intro w hw0
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    by_cases hw2 : ‖w‖ < 2
    · rw [show f w = ωN w from ite_eq_left_iff.mpr (fun h => (h hw2).elim)]
      by_cases hwi2 : ‖w⁻¹‖ < 2
      · rw [show g_ent w⁻¹ = ωS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
        have hgt : (2 : ℝ)⁻¹ < ‖w‖ := by
          rw [norm_inv] at hwi2
          have := inv_strictAnti₀ (by positivity : (0 : ℝ) < ‖w‖⁻¹) hwi2
          simpa only [inv_inv] using this
        exact hrelNS w (by linarith) (by linarith)
      · rw [show g_ent w⁻¹ = (w⁻¹) ^ (-4 : ℤ) * ωN (w⁻¹)⁻¹ from
          ite_eq_right_iff.mpr (fun h => (hwi2 h).elim)]
        rw [inv_inv, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]
        simp
    · rw [show f w = w ^ (-4 : ℤ) * ωS w⁻¹ from ite_eq_right_iff.mpr (fun h => (hw2 h).elim)]
      have hwi2 : ‖w⁻¹‖ < 2 := by
        rw [norm_inv]
        have hge : (2 : ℝ) ≤ ‖w‖ := not_lt.mp hw2
        have hle : ‖w‖⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
        linarith
      rw [show g_ent w⁻¹ = ωS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
  have hgf : ∀ w : ℂ, w ≠ 0 → g_ent w = w ^ (-4 : ℤ) * f w⁻¹ := by
    intro w hw0
    have h1 := hfg w⁻¹ (inv_ne_zero hw0)
    rw [inv_inv] at h1
    rw [h1, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]
    simp
  have hf_zero : ∀ w : ℂ, f w = 0 :=
    hNegZero (-4) f g_ent (by norm_num) hf_diff hg_diff.continuous hfg
  have hg_zero : ∀ w : ℂ, g_ent w = 0 :=
    hNegZero (-4) g_ent f (by norm_num) hg_diff hf_diff.continuous hgf
  have hωN_zero : ωN z = 0 := by
    by_cases hz2 : ‖z‖ < 2
    · have h1 := hf_zero z
      rwa [show f z = ωN z from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
    · have h1 := hf_zero z
      rw [show f z = z ^ (-4 : ℤ) * ωS z⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
      rw [hrelNS z (by linarith [not_lt.mp hz2]) hz4]
      exact h1
  have hωS_zero : ωS z = 0 := by
    by_cases hz2 : ‖z‖ < 2
    · have h1 := hg_zero z
      rwa [show g_ent z = ωS z from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
    · have h1 := hg_zero z
      rw [show g_ent z = z ^ (-4 : ℤ) * ωN z⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
      rw [hrelSN z (by linarith [not_lt.mp hz2]) hz4]
      exact h1
  cases a
  · exact (mul_eq_zero.mp hωN_zero).resolve_left (hα.2 false (x, z) hx hp.2).1
  · exact (mul_eq_zero.mp hωS_zero).resolve_left (hα.2 true (x, z) hx hp.2).1

/-! ### Part 9: Compact uniform derivative-linear norm bound -/

private theorem e1_splitNorm_compact_bound (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ : ℝ} (hR₀ : R₀ ≤ ρ) (hα : HasFlatCommutingAlpha g E R₀)
    {r₁ : ℝ} (hr₁R : r₁ < R₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        0 ≤ M₀ → 0 ≤ M₁ →
        (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
          ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
        ∀ a A, ∀ p ∈ closedBall (0 : Point) r₁ ×ˢ closedBall (0 : ℂ) 3,
          ‖e1SplitNorm g E ψ a A p‖ ≤ C * (M₀ + M₁) := by
  set Kx : Set Point := closedBall (0 : Point) r₁
  set K : Set (Point × ℂ) := Kx ×ˢ closedBall (0 : ℂ) 3
  have hKx_sub_R0 : Kx ⊆ ball (0 : Point) R₀ := closedBall_subset_ball hr₁R
  have hKx_sub_ρ : Kx ⊆ ball (0 : Point) ρ := hKx_sub_R0.trans (ball_subset_ball hR₀)
  have hK_sub : K ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := fun p hp =>
    ⟨hKx_sub_R0 hp.1, closedBall_subset_ball (by norm_num : (3 : ℝ) < 4) hp.2⟩
  have hKx_comp : IsCompact Kx := isCompact_closedBall (0 : Point) r₁
  have hK_comp : IsCompact K := hKx_comp.prod (isCompact_closedBall (0 : ℂ) 3)
  have hinv_cont : ContinuousOn
      (fun p : Point × ℂ => ∑ a : Bool, ∑ C : SpinIndex, ∑ A : SpinIndex,
        ‖(e1AlphaFreeMinor E a p)⁻¹ C A‖) K := by
    refine continuousOn_finsetSum _ (fun a _ =>
      continuousOn_finsetSum _ (fun C _ => continuousOn_finsetSum _ (fun A _ => ?_)))
    intro p hp
    have hp' := hK_sub hp
    have hM := fun i j => e1_alphaFreeMinor_analytic g ρ E hE a p (ball_subset_ball hR₀ hp'.1) i j
    have hdet := (hα.2 a p hp'.1 hp'.2).1
    exact (AnalyticMatrixInverse.analyticAt_inverse_component
      (e1AlphaFreeMinor E a) hM hdet C A).continuousAt.norm.continuousWithinAt
  obtain ⟨C_inv0, hC_inv0⟩ := hK_comp.exists_bound_of_continuousOn hinv_cont
  set C_inv := max 0 C_inv0
  have hC_inv_nn : 0 ≤ C_inv := le_max_left 0 C_inv0
  have hinv_le : ∀ a C A, ∀ p ∈ K, ‖(e1AlphaFreeMinor E a p)⁻¹ C A‖ ≤ C_inv := by
    intro a C A p hp
    have h1 : ‖(e1AlphaFreeMinor E a p)⁻¹ C A‖ ≤
        ∑ a' : Bool, ∑ C' : SpinIndex, ∑ A' : SpinIndex, ‖(e1AlphaFreeMinor E a' p)⁻¹ C' A'‖ := by
      have s1 := Finset.single_le_sum (f := fun A' => ‖(e1AlphaFreeMinor E a p)⁻¹ C A'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ A)
      have s2 := Finset.single_le_sum (f := fun C' => ∑ A' : SpinIndex,
        ‖(e1AlphaFreeMinor E a p)⁻¹ C' A'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ C)
      have s3 := Finset.single_le_sum (f := fun a' => ∑ C' : SpinIndex, ∑ A' : SpinIndex,
        ‖(e1AlphaFreeMinor E a' p)⁻¹ C' A'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ a)
      exact (s1.trans s2).trans s3
    have hsum_nn : 0 ≤ ∑ a' : Bool, ∑ C' : SpinIndex, ∑ A' : SpinIndex,
        ‖(e1AlphaFreeMinor E a' p)⁻¹ C' A'‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    have h2 := hC_inv0 p hp
    rw [Real.norm_of_nonneg hsum_nn] at h2
    exact h1.trans (h2.trans (le_max_right 0 C_inv0))
  have hE_cont : ContinuousOn
      (fun x : Point => ∑ C : SpinIndex, ∑ A' : SpinIndex, ‖e1FrameVec E x C A'‖) Kx := by
    refine continuousOn_finsetSum _ (fun C _ => continuousOn_finsetSum _ (fun A' _ => ?_))
    intro x hx
    have hvec : ContinuousAt (fun y => e1FrameVec E y C A') x :=
      continuousAt_pi.mpr (fun r => by
        simp_rw [e1_frameVec_apply]
        exact ((hE.2 x (hKx_sub_ρ hx)).1 r (C, A')).continuousAt)
    exact hvec.norm.continuousWithinAt
  obtain ⟨C_E0, hC_E0⟩ := hKx_comp.exists_bound_of_continuousOn hE_cont
  set C_E := max 0 C_E0
  have hC_E_nn : 0 ≤ C_E := le_max_left 0 C_E0
  have hE_le : ∀ C A', ∀ x ∈ Kx, ‖e1FrameVec E x C A'‖ ≤ C_E := by
    intro C A' x hx
    have h1 : ‖e1FrameVec E x C A'‖ ≤
        ∑ C' : SpinIndex, ∑ A'' : SpinIndex, ‖e1FrameVec E x C' A''‖ :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ A')).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          (Finset.mem_univ C))
    have hsum_nn : 0 ≤ ∑ C' : SpinIndex, ∑ A'' : SpinIndex, ‖e1FrameVec E x C' A''‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have h2 := hC_E0 x hx
    rw [Real.norm_of_nonneg hsum_nn] at h2
    exact h1.trans (h2.trans (le_max_right 0 C_E0))
  have hB_cont : ContinuousOn
      (fun x : Point => ∑ C : SpinIndex, ∑ A' : SpinIndex, ∑ i : SpinIndex, ∑ j : SpinIndex,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i j‖) Kx := by
    refine continuousOn_finsetSum _ (fun C _ => continuousOn_finsetSum _ (fun A' _ =>
      continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))))
    intro x hx
    exact (e1_primedSpinConnDir_frameVec_analytic Λ g ρ E hg hE x (hKx_sub_ρ hx) C A' i j).continuousAt.norm.continuousWithinAt
  obtain ⟨C_B0, hC_B0⟩ := hKx_comp.exists_bound_of_continuousOn hB_cont
  set C_B := max 0 C_B0
  have hC_B_nn : 0 ≤ C_B := le_max_left 0 C_B0
  have hB_le : ∀ C A' i j, ∀ x ∈ Kx,
      ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i j‖ ≤ C_B := by
    intro C A' i j x hx
    have h1 : ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i j‖ ≤
        ∑ C' : SpinIndex, ∑ A'' : SpinIndex, ∑ i' : SpinIndex, ∑ j' : SpinIndex,
          ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C' A'') i' j'‖ := by
      have s1 := Finset.single_le_sum (f := fun j' =>
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i j'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have s2 := Finset.single_le_sum (f := fun i' => ∑ j' : SpinIndex,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      have s3 := Finset.single_le_sum (f := fun A'' => ∑ i' : SpinIndex, ∑ j' : SpinIndex,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C A'') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ A')
      have s4 := Finset.single_le_sum (f := fun C' => ∑ A'' : SpinIndex, ∑ i' : SpinIndex,
        ∑ j' : SpinIndex, ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C' A'') i' j'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => norm_nonneg _)))) (Finset.mem_univ C)
      exact ((s1.trans s2).trans s3).trans s4
    have hsum_nn : 0 ≤ ∑ C' : SpinIndex, ∑ A'' : SpinIndex, ∑ i' : SpinIndex, ∑ j' : SpinIndex,
        ‖e1PrimedSpinConnDir g E x (e1FrameVec E x C' A'') i' j'‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
    have h2 := hC_B0 x hx
    rw [Real.norm_of_nonneg hsum_nn] at h2
    exact h1.trans (h2.trans (le_max_right 0 C_B0))
  refine ⟨max 1 (2 * C_inv * (C_E + 28 * C_B)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ρ' ψ M₀ M₁ _ _ _ hM₀ hM₁ hbd a A p hp
  have hx : p.1 ∈ Kx := hp.1
  have hz3 : ‖p.2‖ ≤ 3 := mem_closedBall_zero_iff.mp hp.2
  have hcov_le : ∀ C A' B, ‖e1FrameCovDeriv g E ψ p.1 C A' B‖ ≤ C_E * M₁ + 8 * C_B * M₀ := by
    intro C A' B
    unfold e1FrameCovDeriv
    dsimp only
    have h1 : ‖fderiv ℂ (fun y => ψ y B) p.1 (e1FrameVec E p.1 C A')‖ ≤ C_E * M₁ := by
      calc ‖fderiv ℂ (fun y => ψ y B) p.1 (e1FrameVec E p.1 C A')‖
          ≤ ‖fderiv ℂ (fun y => ψ y B) p.1‖ * ‖e1FrameVec E p.1 C A'‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * C_E := mul_le_mul (hbd p.1 hx B).2 (hE_le C A' p.1 hx) (norm_nonneg _) hM₁
        _ = C_E * M₁ := mul_comm _ _
    have h2 : ‖∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
          ψ p.1 (Function.update B k C')‖ ≤ 8 * C_B * M₀ := by
      calc ‖∑ k : Fin 4, ∑ C' : SpinIndex,
            e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
              ψ p.1 (Function.update B k C')‖
          ≤ ∑ k : Fin 4, ‖∑ C' : SpinIndex,
              e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
                ψ p.1 (Function.update B k C')‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin 4, ∑ C' : SpinIndex,
              ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C A') C' (B k) *
                ψ p.1 (Function.update B k C')‖ :=
            Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _k : Fin 4, ∑ _C' : SpinIndex, C_B * M₀ := by
            refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun C' _ => ?_))
            rw [norm_mul]
            exact mul_le_mul (hB_le C A' C' (B k) p.1 hx) (hbd p.1 hx _).1 (norm_nonneg _) hC_B_nn
        _ = 8 * C_B * M₀ := by simp; ring
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hsplitL_le : ∀ C : SpinIndex,
      ‖if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p‖ ≤
        C_E * M₁ + 28 * C_B * M₀ := by
    intro C
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, e1SplitNorthL]
      have hd := hcov_le C 0 (fun _ => 0)
      have hb1 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 1 0 *
          e1FieldComp ψ 0 p.1‖ ≤ 5 * C_B * M₀ := by
        rw [norm_mul, norm_mul, h5]
        have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 1 0‖ *
            ‖e1FieldComp ψ 0 p.1‖ ≤ C_B * M₀ :=
          mul_le_mul (hB_le C 1 1 0 p.1 hx) (hbd p.1 hx _).1 (norm_nonneg _) hC_B_nn
        linarith
      have hb0 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0 *
          e1FieldComp ψ 0 p.1 * p.2‖ ≤ 15 * C_B * M₀ := by
        rw [norm_mul, norm_mul, norm_mul, h5]
        have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0‖ *
            ‖e1FieldComp ψ 0 p.1‖ ≤ C_B * M₀ :=
          mul_le_mul (hB_le C 0 1 0 p.1 hx) (hbd p.1 hx _).1 (norm_nonneg _) hC_B_nn
        have h2 : (5 * ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0‖ *
            ‖e1FieldComp ψ 0 p.1‖) * ‖p.2‖ ≤ (5 * (C_B * M₀)) * 3 :=
          mul_le_mul (by linarith) hz3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖(e1FrameCovDeriv g E ψ p.1 C 0 (fun _ => 0) +
              5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 1 0 * e1FieldComp ψ 0 p.1) -
            5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0 * e1FieldComp ψ 0 p.1 * p.2‖
          ≤ ‖e1FrameCovDeriv g E ψ p.1 C 0 (fun _ => 0) +
              5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 1 0 * e1FieldComp ψ 0 p.1‖ +
            ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0 * e1FieldComp ψ 0 p.1 * p.2‖ :=
            norm_sub_le _ _
        _ ≤ (‖e1FrameCovDeriv g E ψ p.1 C 0 (fun _ => 0)‖ +
              ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 1 0 * e1FieldComp ψ 0 p.1‖) +
            ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 1 0 * e1FieldComp ψ 0 p.1 * p.2‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ C_E * M₁ + 28 * C_B * M₀ := by linarith
    · simp only [↓reduceIte, e1SplitSouthL]
      have hd := hcov_le C 1 (fun _ => 1)
      have hb0 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 *
          e1FieldComp ψ 4 p.1‖ ≤ 5 * C_B * M₀ := by
        rw [norm_mul, norm_mul, h5]
        have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1‖ *
            ‖e1FieldComp ψ 4 p.1‖ ≤ C_B * M₀ :=
          mul_le_mul (hB_le C 0 0 1 p.1 hx) (hbd p.1 hx _).1 (norm_nonneg _) hC_B_nn
        linarith
      have hb1 : ‖(5 : ℂ) * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 *
          e1FieldComp ψ 4 p.1 * p.2‖ ≤ 15 * C_B * M₀ := by
        rw [norm_mul, norm_mul, norm_mul, h5]
        have h1 : ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1‖ *
            ‖e1FieldComp ψ 4 p.1‖ ≤ C_B * M₀ :=
          mul_le_mul (hB_le C 1 0 1 p.1 hx) (hbd p.1 hx _).1 (norm_nonneg _) hC_B_nn
        have h2 : (5 * ‖e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1‖ *
            ‖e1FieldComp ψ 4 p.1‖) * ‖p.2‖ ≤ (5 * (C_B * M₀)) * 3 :=
          mul_le_mul (by linarith) hz3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖(e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1) +
              5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1) -
            5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖
          ≤ ‖e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1) +
              5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1‖ +
            ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖ :=
            norm_sub_le _ _
        _ ≤ (‖e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1)‖ +
              ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1‖) +
            ‖5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ C_E * M₁ + 28 * C_B * M₀ := by linarith
  have hsum : ‖e1SplitNorm g E ψ a A p‖ ≤ 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) := by
    unfold e1SplitNorm
    calc ‖∑ C : SpinIndex, (e1AlphaFreeMinor E a p)⁻¹ C A *
            if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p‖
        ≤ ∑ C : SpinIndex, ‖(e1AlphaFreeMinor E a p)⁻¹ C A *
            if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p‖ := norm_sum_le _ _
      _ ≤ ∑ _C : SpinIndex, C_inv * (C_E * M₁ + 28 * C_B * M₀) := by
          refine Finset.sum_le_sum (fun C _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hinv_le a C A p hp) (hsplitL_le C) (norm_nonneg _) hC_inv_nn
      _ = 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) := by simp; ring
  have hle1 : C_E * M₁ + 28 * C_B * M₀ ≤ (C_E + 28 * C_B) * (M₀ + M₁) := by
    have hnn1 : 0 ≤ C_E * M₀ := mul_nonneg hC_E_nn hM₀
    have hnn2 : 0 ≤ 28 * C_B * M₁ :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28) hC_B_nn) hM₁
    linarith
  have hle2 : 2 * C_inv * (C_E * M₁ + 28 * C_B * M₀) ≤
      (2 * C_inv * (C_E + 28 * C_B)) * (M₀ + M₁) := by
    have := mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_inv_nn)
    linarith
  have hle3 : (2 * C_inv * (C_E + 28 * C_B)) * (M₀ + M₁) ≤
      max 1 (2 * C_inv * (C_E + 28 * C_B)) * (M₀ + M₁) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hM₀ hM₁)
  exact hsum.trans (hle2.trans hle3)

/-! ### Part 10: Final Stage 2 theorem -/

theorem S_e_1_complete_fiber_splitting_v1
    (hCobZero : T_cousin_p1_coboundary_contour_zero)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood) :
    T_e_1_complete_fiber_splitting := by
  intro Λ g ρ E hg hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx m
    exact ⟨e1_frameConn_analytic Λ g ρ E hg hE x hx m,
      e1_frameConn_etaSkew Λ g ρ E hg hE x hx m,
      fun p q => e1_primedSpinConn_analytic Λ g ρ E hg hE x hx m p q,
      trace_beta _ (e1_frameConn_etaSkew Λ g ρ E hg hE x hx m)⟩
  · intro P r₁ r₂ w fN fS hP _ hr₁ _ _ hfS hrel x hx ζ hζ1 hζ2 A
    exact e1_relDerivL_chart_change g E hP hr₁ hfS hrel hx hζ1 hζ2 A
  · intro P R F hP hPρ hR hF x hx A B
    exact e1_contour_massless_div_eq hIntFDeriv hOsgood Λ g ρ E hg hE hP hPρ hR hF hx A B
  · intro r R F aN aS hr hrρ hR hF haN haS hcob
    have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have hsph_sub : sphere (0 : ℂ) 1 ⊆ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R} := fun ζ hζ => by
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨by rw [h1]; exact hRinv, by rw [h1]; exact hR⟩
    refine ⟨hr, ?_, ?_, ?_⟩
    · intro B
      have hdiff : DifferentiableOn ℂ (fun x => e1Spin4Contour F x B) (ball (0 : Point) r) := by
        unfold e1Spin4Contour
        refine (differentiableOn_const ((2 * Real.pi * Complex.I : ℂ)⁻¹)).fun_mul
          (hCircDiff Point (ball (0 : Point) r)
            (fun x ζ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F (x, ζ)) 0 1
            isOpen_ball ?_ ?_)
        · have hw : Continuous (fun p : Point × ℂ => ∏ i : Fin 4, e1AlphaPiLow false p.2 (B i)) := by
            have heq : (fun p : Point × ℂ => ∏ i : Fin 4, e1AlphaPiLow false p.2 (B i)) =
                fun p => p.2 ^ e1SpinCount4 B := funext (fun p => e1_prod_piLow4_eq_pow B p.2)
            rw [heq]; exact (continuous_pow _).comp continuous_snd
          refine hw.continuousOn.mul (hF.continuousOn.mono (fun p hp => ⟨hp.1, ?_⟩))
          have h1 : p.2 ∈ sphere (0 : ℂ) 1 := by simpa only [abs_one] using hp.2
          exact hsph_sub h1
        · intro ζ hζ
          have h1 : ζ ∈ sphere (0 : ℂ) 1 := by simpa only [abs_one] using hζ
          have hFζ : DifferentiableOn ℂ (fun x : Point => F (x, ζ)) (ball (0 : Point) r) :=
            hF.comp (differentiable_id.prodMk (differentiable_const ζ)).differentiableOn
              (fun x hx => ⟨hx, hsph_sub h1⟩)
          exact (differentiableOn_const (∏ i : Fin 4, e1AlphaPiLow false ζ (B i))).fun_mul hFζ
      exact hOsgood Point (ball (0 : Point) r) _ isOpen_ball hdiff
    · intro x _ B σ
      unfold e1Spin4Contour
      congr 1
      refine circleIntegral.integral_congr zero_le_one (fun ζ _ => ?_)
      change (∏ i : Fin 4, e1AlphaPiLow false ζ (B (σ i))) * F (x, ζ) =
        (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F (x, ζ)
      rw [Equiv.prod_comp σ (fun i => e1AlphaPiLow false ζ (B i))]
    · intro x hx A B
      rw [e1_contour_massless_div_eq hIntFDeriv hOsgood Λ g ρ E hg hE
        isOpen_ball (ball_subset_ball hrρ) hR hF hx A B]
      have hcongr : Set.EqOn
          (fun ζ : ℂ => (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) *
            e1RelDerivL g E false A (-6) F (x, ζ))
          (fun ζ : ℂ => ζ ^ e1SpinCount3 B *
            (ζ ^ (-(((4 : ℕ) : ℤ) + 1)) * aS A (x, ζ⁻¹) - aN A (x, ζ)))
          (sphere (0 : ℂ) 1) := by
        intro ζ hζ
        have hmem := hsph_sub hζ
        change (∏ i : Fin 3, e1AlphaPiLow false ζ (B i)) * e1RelDerivL g E false A (-6) F (x, ζ) =
          ζ ^ e1SpinCount3 B * (ζ ^ (-5 : ℤ) * aS A (x, ζ⁻¹) - aN A (x, ζ))
        rw [e1_prod_piLow3_eq_pow B ζ, hcob A x hx ζ hmem.1 hmem.2]
      have hdaN : DifferentiableOn ℂ (fun ζ => aN A (x, ζ)) (ball (0 : ℂ) R) :=
        (haN A).comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
          (fun ζ hζ => ⟨hx, hζ⟩)
      have hdaS : DifferentiableOn ℂ (fun ξ => aS A (x, ξ)) (ball (0 : ℂ) R) :=
        (haS A).comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
          (fun ξ hξ => ⟨hx, hξ⟩)
      have hzero := hCobZero (fun ζ => aN A (x, ζ)) (fun ξ => aS A (x, ξ)) 4 R hR hdaN hdaS
        (e1SpinCount3 B) (e1SpinCount3_lt_four B)
      rw [circleIntegral.integral_congr zero_le_one hcongr, hzero, mul_zero]
  · intro ρ' ψ hρ' hψ
    refine ⟨?_, ?_, ?_⟩
    · intro x hx B
      exact e1_fiveTermLift_contour hOsgood hψ.2.2.1 hx B
    · intro A
      exact ⟨e1_splitNorthL_analytic Λ g ρ E hg hE hρ' hψ A,
        e1_splitSouthL_analytic Λ g ρ E hg hE hρ' hψ A⟩
    · intro x hx ζ hζ A
      exact e1_fiveTermLift_split_eq Λ g ρ E hg hE hρ' hψ hx hζ A
  · intro R₀ hR₀ hα
    refine ⟨?_, ?_⟩
    · intro ρ' ψ hR₀ρ' hρ' hψ
      exact ⟨fun a A => e1_splitNorm_analytic Λ g ρ E hg hE hR₀ρ' hρ' hα hψ a A,
        fun a p hp => e1_splitNorm_relDiff1E_zero hNegZero Λ g ρ E hg hE hR₀ρ' hρ' hα hψ a hp⟩
    · intro r₁ _ hr₁R
      exact e1_splitNorm_compact_bound Λ g ρ E hg hE hR₀ hα hr₁R

end ProjectiveTwistorEinsteinGerms.Cards
