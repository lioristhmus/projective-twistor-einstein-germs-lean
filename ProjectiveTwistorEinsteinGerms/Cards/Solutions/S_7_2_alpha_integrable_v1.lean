module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
import ProjectiveTwistorEinsteinGerms.Curvature.Converse
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open ActualMatrixGaugeCurvature ActualCoordinateCalculus ActualMetricCovariantSlotCommutator
open SpinConnectionAlgebra OrderZeroCurvature
open scoped BigOperators Matrix Topology

/-! ### Part 1: Basic algebraic identities for spinors, sums, CLMs, and `sl₂ ⊕ sl₂` -/

private theorem clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ L₂ : E →L[ℂ] F) (x : E) :
    (L₁ + L₂) x = L₁ x + L₂ x := rfl

private theorem clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (L : E →L[ℂ] F) (x : E) :
    (c • L) x = c • L x := rfl

private theorem clm_fst_apply (x : Point × ℂ) : ContinuousLinearMap.fst ℂ Point ℂ x = x.1 := rfl

private theorem clm_snd_apply (x : Point × ℂ) : ContinuousLinearMap.snd ℂ Point ℂ x = x.2 := rfl

private theorem fin2_eq_zero_or_one (i : SpinIndex) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

private theorem sum3_cycle1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := by
      apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm

private theorem sum3_cycle2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem sum4_pair_swap {α : Type*} [Fintype α] (f : α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm

private theorem alphaPiUp_eq (a : Bool) (ζ : ℂ) :
    alphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    alphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;>
    simp [alphaPiUp, alphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem alphaSpinQuad_eq (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;>
    simp [alphaSpinQuad, alphaPiLow, alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem alphaSpinQuad_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  simp only [alphaSpinQuad, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem alphaSpinQuad_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  simp only [alphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  apply Finset.sum_congr rfl; intro B' _
  ring

private theorem alphaSpinQuad_sub (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ - B₂) a ζ = alphaSpinQuad B₁ a ζ - alphaSpinQuad B₂ a ζ := by
  have h := alphaSpinQuad_add B₁ ((-1 : ℂ) • B₂) a ζ
  rw [alphaSpinQuad_smul] at h
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using h

private theorem alphaSpinQuad_sum {ι : Type*} (s : Finset ι) (f : ι → SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (∑ i ∈ s, f i) a ζ = ∑ i ∈ s, alphaSpinQuad (f i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alphaSpinQuad]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, alphaSpinQuad_add, ih, Finset.sum_insert hi]

private theorem alphaSpinQuad_deriv_zeta (B : SpinMatrix) (hB : TraceFree B) (a : Bool) (ζ : ℂ) :
    HasDerivAt (fun z => alphaSpinQuad B a z)
      ((if a then (-2 : ℂ) else 2) * alphaLineAlpha B a ζ) ζ := by
  have htr : B 0 0 + B 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hB
  have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * ζ) ζ := by
    have h := (hasDerivAt_id ζ).mul (hasDerivAt_id ζ)
    have h' : HasDerivAt (fun z : ℂ => z * z) (2 * ζ) ζ := by
      apply h.congr_deriv; dsimp only [id_eq]; ring
    simpa only [pow_two] using h'
  cases a
  · simp only [alphaSpinQuad_eq, Bool.false_eq_true, ↓reduceIte, alphaLineAlpha]
    have h1 : HasDerivAt (fun z : ℂ => B 0 1 + (B 1 1 - B 0 0) * z - B 1 0 * z ^ 2)
        ((B 1 1 - B 0 0) * 1 - B 1 0 * (2 * ζ)) ζ :=
      (((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0)).const_add (B 0 1)).sub (hsq.const_mul (B 1 0))
    apply h1.congr_deriv
    linear_combination htr * (-1)
  · simp only [alphaSpinQuad_eq, ↓reduceIte, alphaLineAlpha]
    have h1 : HasDerivAt (fun z : ℂ => -B 1 0 + (B 1 1 - B 0 0) * z + B 0 1 * z ^ 2)
        ((B 1 1 - B 0 0) * 1 + B 0 1 * (2 * ζ)) ζ :=
      (((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0)).const_add (-B 1 0)).add (hsq.const_mul (B 0 1))
    apply h1.congr_deriv
    linear_combination htr

private theorem alphaSpinQuad_commutator (B₁ B₂ : SpinMatrix) (h₁ : TraceFree B₁)
    (h₂ : TraceFree B₂) (a : Bool) (ζ : ℂ) :
    2 * (alphaSpinQuad B₁ a ζ * alphaLineAlpha B₂ a ζ -
      alphaSpinQuad B₂ a ζ * alphaLineAlpha B₁ a ζ) =
      alphaSpinQuad (B₁ * B₂ - B₂ * B₁) a ζ := by
  have ht₁ : B₁ 0 0 = -B₁ 1 1 := by
    have h : B₁ 0 0 + B₁ 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using h₁
    linear_combination h
  have ht₂ : B₂ 0 0 = -B₂ 1 1 := by
    have h : B₂ 0 0 + B₂ 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using h₂
    linear_combination h
  cases a <;>
    simp only [alphaSpinQuad_eq, alphaLineAlpha, Bool.false_eq_true, ↓reduceIte,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ht₁, ht₂] <;> ring

private def alphaPiSlope (a : Bool) (A' : SpinIndex) : ℂ :=
  if a then (if A' = 0 then 0 else 1) else (if A' = 0 then -1 else 0)

private theorem alphaPiUp_deriv_zeta (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    HasDerivAt (fun z => alphaPiUp a z A') (alphaPiSlope a A') ζ := by
  cases a <;> rcases fin2_eq_zero_or_one A' with rfl | rfl
  · simp only [alphaPiUp_eq, alphaPiSlope, Bool.false_eq_true, ↓reduceIte]
    exact (hasDerivAt_id ζ).neg
  · simp only [alphaPiUp_eq, alphaPiSlope, Bool.false_eq_true, ↓reduceIte, Fin.one_eq_zero_iff]
    exact hasDerivAt_const ζ (1 : ℂ)
  · simp only [alphaPiUp_eq, alphaPiSlope, ↓reduceIte]
    exact hasDerivAt_const ζ (-1 : ℂ)
  · simp only [alphaPiUp_eq, alphaPiSlope, ↓reduceIte, Fin.one_eq_zero_iff]
    exact hasDerivAt_id ζ

private theorem alphaPiUp_hasFDerivAt (a : Bool) (A' : SpinIndex) (q : Point × ℂ) :
    HasFDerivAt (fun z : Point × ℂ => alphaPiUp a z.2 A')
      (alphaPiSlope a A' • ContinuousLinearMap.snd ℂ Point ℂ) q := by
  have h : HasFDerivAt (fun z : Point × ℂ => alphaPiUp a z.2 A')
      ((ContinuousLinearMap.toSpanSingleton ℂ (alphaPiSlope a A')).comp
        (ContinuousLinearMap.snd ℂ Point ℂ)) q :=
    (alphaPiUp_deriv_zeta a q.2 A').hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
  have hL : alphaPiSlope a A' • ContinuousLinearMap.snd ℂ Point ℂ =
      (ContinuousLinearMap.toSpanSingleton ℂ (alphaPiSlope a A')).comp
        (ContinuousLinearMap.snd ℂ Point ℂ) := by
    apply ContinuousLinearMap.ext; intro w
    change alphaPiSlope a A' * w.2 = w.2 * alphaPiSlope a A'
    ring
  rwa [hL]

private theorem alphaPiUp_horiz_cov (B : SpinMatrix) (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    ((if a then -1 else 1) * alphaSpinQuad B a ζ) * alphaPiSlope a A' +
      (B.mulVec (alphaPiUp a ζ)) A' =
    alphaLineAlpha B a ζ * alphaPiUp a ζ A' := by
  cases a <;> rcases fin2_eq_zero_or_one A' with rfl | rfl <;>
    simp [alphaSpinQuad_eq, alphaPiUp_eq, alphaLineAlpha, alphaPiSlope, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private theorem tensorSum_commutator (A₁ B₁ A₂ B₂ : SpinMatrix) :
    tensorSum A₁ B₁ * tensorSum A₂ B₂ - tensorSum A₂ B₂ * tensorSum A₁ B₁ =
      tensorSum (A₁ * A₂ - A₂ * A₁) (B₁ * B₂ - B₂ * B₁) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [tensorSum, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem traceFree_commutator (A₁ A₂ : SpinMatrix) :
    TraceFree (A₁ * A₂ - A₂ * A₁) := by
  unfold TraceFree
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem beta_commutator_of_etaSkew (M N : Matrix Index Index ℂ)
    (hM : EtaSkew M) (hN : EtaSkew N) :
    SpinConnectionAlgebra.beta (M * N - N * M) =
      SpinConnectionAlgebra.beta M * SpinConnectionAlgebra.beta N -
        SpinConnectionAlgebra.beta N * SpinConnectionAlgebra.beta M := by
  conv_lhs => rw [SpinConnectionAlgebra.decomposition M hM,
    SpinConnectionAlgebra.decomposition N hN, tensorSum_commutator]
  exact beta_tensorSum _ _ (traceFree_commutator _ _)

private theorem beta_add (M N : Matrix Index Index ℂ) :
    SpinConnectionAlgebra.beta (M + N) =
      SpinConnectionAlgebra.beta M + SpinConnectionAlgebra.beta N := by
  ext a b
  simp only [SpinConnectionAlgebra.beta, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

private theorem beta_sub (M N : Matrix Index Index ℂ) :
    SpinConnectionAlgebra.beta (M - N) =
      SpinConnectionAlgebra.beta M - SpinConnectionAlgebra.beta N := by
  ext a b
  simp only [SpinConnectionAlgebra.beta, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

private theorem beta_smul (c : ℂ) (M : Matrix Index Index ℂ) :
    SpinConnectionAlgebra.beta (c • M) = c • SpinConnectionAlgebra.beta M := by
  ext a b
  simp only [SpinConnectionAlgebra.beta, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem beta_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix Index Index ℂ) :
    SpinConnectionAlgebra.beta (∑ i ∈ s, f i) = ∑ i ∈ s, SpinConnectionAlgebra.beta (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a b
    simp [SpinConnectionAlgebra.beta]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, beta_add, ih, Finset.sum_insert hi]

private theorem alphaThetaForm_horizLift (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (v : Point) :
    alphaThetaForm g E a p (alphaHorizLift g E a p v) = 0 := by
  cases a <;> simp [alphaThetaForm, alphaHorizLift]

private theorem alphaThetaForm_add (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p w₁ w₂ : Point × ℂ) :
    alphaThetaForm g E a p (w₁ + w₂) =
      alphaThetaForm g E a p w₁ + alphaThetaForm g E a p w₂ := by
  have hB : primedSpinConnDir g E p.1 (w₁.1 + w₂.1) =
      primedSpinConnDir g E p.1 w₁.1 + primedSpinConnDir g E p.1 w₂.1 := by
    simp only [primedSpinConnDir, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  cases a <;> simp [alphaThetaForm, hB, alphaSpinQuad_add] <;> ring

private theorem alphaThetaForm_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (c : ℂ) (w : Point × ℂ) :
    alphaThetaForm g E a p (c • w) = c * alphaThetaForm g E a p w := by
  have hB : primedSpinConnDir g E p.1 (c • w.1) =
      c • primedSpinConnDir g E p.1 w.1 := by
    simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  cases a <;> simp [alphaThetaForm, hB, alphaSpinQuad_smul] <;> ring

private theorem alphaThetaForm_sub (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p w₁ w₂ : Point × ℂ) :
    alphaThetaForm g E a p (w₁ - w₂) =
      alphaThetaForm g E a p w₁ - alphaThetaForm g E a p w₂ := by
  have h := alphaThetaForm_add g E a p w₁ ((-1 : ℂ) • w₂)
  rw [alphaThetaForm_smul] at h
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using h

private theorem alphaThetaForm_eq_zero_of_fst_zero (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (p w : Point × ℂ)
    (h1 : w.1 = 0) (h2 : alphaThetaForm g E a p w = 0) : w = 0 := by
  have hB : primedSpinConnDir g E p.1 w.1 = 0 := by simp [primedSpinConnDir, h1]
  have hQ : alphaSpinQuad (primedSpinConnDir g E p.1 w.1) a p.2 = 0 := by
    simp [hB, alphaSpinQuad]
  rw [alphaThetaForm, hQ, add_zero] at h2
  apply Prod.ext h1
  cases a
  · simpa using h2
  · simpa using h2

private theorem connection_symm (g inverse : MetricField) (x : Point)
    (hSymNear : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c m : Index) :
    connection g inverse x b c m = connection g inverse x c b m := by
  unfold connection
  congr 1
  funext n
  unfold CoordinateCurvature.lowerConnection metricFirst
  rw [coordPartial_congr (hSymNear.mono (fun y hy => hy b c)) n]
  ring

/-! ### Part 2: Frame connection analyticity, `η`-skewness, and vanishing at `0` -/

private theorem frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * g x * E x = metric) : (E x).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz] at h
  simp only [zero_mul, mul_zero] at h
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm

private theorem frame_analyticEntries_inv (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hE : AnalyticEntries E x) (hO : (E x)ᵀ * g x * E x = metric) :
    AnalyticEntries (fun y => (E y)⁻¹) x := by
  intro i j
  exact AnalyticMatrixInverse.analyticAt_inverse_component E hE (frame_det_ne_zero g E x hO) i j

private theorem frameConn_analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) :
    AnalyticEntries (fun y => frameConnMatrix g E y m) x := by
  have hgA := (hg.2.2 x hx).1
  have hdet := (hg.2.2 x hx).2.1
  have hEA := (hE.2 x hx).1
  have hO := (hE.2 x hx).2.1
  have hInv := frame_analyticEntries_inv g E x hEA hO
  have hPart : AnalyticEntries (matrixPartial m E) x := fun i j =>
    analytic_coordPartial_at (fun y => E y i j) x (hEA i j) m
  have hConn : AnalyticEntries (fun y => coordConnMatrix g y m) x := fun r c =>
    analyticAt_connection g x hgA hdet m c r
  have hSum : AnalyticEntries (fun y => matrixPartial m E y + coordConnMatrix g y m * E y) x :=
    fun i j => (hPart i j).fun_add (analyticEntries_mul _ E x hConn hEA i j)
  exact analyticEntries_mul _ _ x hInv hSum

private theorem frameConn_etaSkew (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) :
    EtaSkew (frameConnMatrix g E x m) := by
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
      (coordConnMatrix g x m)ᵀ * g x + g x * coordConnMatrix g x m := by
    ext b c
    have hlow1 := CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hInv m b c
    have hlow2 := CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hInv m c b
    have hmc := CoordinateCurvature.lowerConnection_metric_compatibility (metricFirst g x)
      (fun i j k => by
        change coordPartial i (fun y => g y j k) x = coordPartial i (fun y => g y k j) x
        exact coordPartial_congr (hSymNear.mono (fun y hy => hy j k)) i) m b c
    rw [← hlow1, ← hlow2] at hmc
    change metricFirst g x m b c =
      (∑ r, coordConnMatrix g x m r b * g x r c) + ∑ r, g x b r * coordConnMatrix g x m r c
    rw [← hmc]
    have hs1 : (∑ r, g x c r * connection g (ordinaryMetricInverse g) x m b r) =
        ∑ r, coordConnMatrix g x m r b * g x r c := by
      apply Finset.sum_congr rfl; intro r _
      rw [(hg.2.2 x hx).2.2.1 c r]
      change g x r c * coordConnMatrix g x m r b = coordConnMatrix g x m r b * g x r c
      ring
    rw [hs1]
    rfl
  rw [hMetricCompat] at hProd
  have hEinv : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E x hO))
  have hCov : matrixPartial m E x + coordConnMatrix g x m * E x =
      E x * frameConnMatrix g E x m := by
    unfold frameConnMatrix
    rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
  have hCovT : (matrixPartial m E x)ᵀ + (E x)ᵀ * (coordConnMatrix g x m)ᵀ =
      (frameConnMatrix g E x m)ᵀ * (E x)ᵀ := by
    have ht := congrArg Matrix.transpose hCov
    simpa only [Matrix.transpose_add, Matrix.transpose_mul] using ht
  have hSkewMat : (frameConnMatrix g E x m)ᵀ * metric + metric * frameConnMatrix g E x m = 0 := by
    rw [← hO]
    calc
      (frameConnMatrix g E x m)ᵀ * ((E x)ᵀ * g x * E x) +
          (E x)ᵀ * g x * E x * frameConnMatrix g E x m
        = ((frameConnMatrix g E x m)ᵀ * (E x)ᵀ) * g x * E x +
            (E x)ᵀ * g x * (E x * frameConnMatrix g E x m) := by
          simp only [Matrix.mul_assoc]
      _ = ((matrixPartial m E x)ᵀ + (E x)ᵀ * (coordConnMatrix g x m)ᵀ) * g x * E x +
            (E x)ᵀ * g x * (matrixPartial m E x + coordConnMatrix g x m * E x) := by
          rw [hCov, hCovT]
      _ = (matrixPartial m E x)ᵀ * g x * E x +
            (E x)ᵀ * ((coordConnMatrix g x m)ᵀ * g x + g x * coordConnMatrix g x m) * E x +
            (E x)ᵀ * g x * matrixPartial m E x := by
          noncomm_ring
      _ = 0 := hProd.symm.trans hZero
  intro i j
  have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hSkewMat
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  have h1 : (∑ k, metric k j * frameConnMatrix g E x m k i) =
      ∑ k, frameConnMatrix g E x m k i * metric k j := by
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h1]
  exact hij

private theorem frameConn_zero (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E) (m : Index) :
    frameConnMatrix g E 0 m = 0 ∧
      primedSpinConn g E 0 m = 0 ∧ unprimedSpinConn g E 0 m = 0 := by
  have h0mem : (0 : Point) ∈ ball (0 : Point) ρ := Metric.mem_ball_self hg.1
  have hgA := (hg.2.2 0 h0mem).1
  have hdet := (hg.2.2 0 h0mem).2.1
  have hSymNear : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j, g y i j = g y j i :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds h0mem) (fun y hy => (hg.2.2 y hy).2.2.1)
  have hRadNear : ∀ᶠ y in 𝓝 (0 : Point), ∀ k : Index,
      (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) y a b k * y a * y b) = 0 :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds h0mem) (fun y hy => (hg.2.2 y hy).2.2.2.2)
  have hMarkT : FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g hgA) := by
    refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g hgA hSymNear, ?_⟩
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, hg.2.1]
    rfl
  have hGeoT : FormalNormalMetric.GeodesicNormal (ActualMarkedMetricTaylor.matrixTaylor g hgA) :=
    ActualRadialNormalBridge.geodesicNormal_of_actual_radial g hgA hdet hSymNear hRadNear
  have hConn0 (a b r : Index) :
      connection g (ordinaryMetricInverse g) 0 a b r = 0 :=
    ActualNormalMetricFirstJet.actual_connection_zero g hgA hdet hSymNear hMarkT hGeoT a b r
  let ray : ℂ → Point := fun t => t • (Pi.single m (1 : ℂ) : Point)
  have hRay : ContinuousAt ray 0 :=
    ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single m (1 : ℂ) : Point)).continuousAt
  have hRay0 : ray 0 = (0 : Point) := zero_smul ℂ _
  have hPart0 (r k : Index) : coordPartial m (fun y => E y r k) 0 = 0 := by
    have hE0 := (hE.2 0 h0mem).1 r k
    have hCont1 : ContinuousAt (fun t : ℂ => coordPartial m (fun y => E y r k) (ray t)) 0 := by
      have hf : ContinuousAt (coordPartial m (fun y => E y r k)) (ray 0) := by
        rw [hRay0]; exact (analytic_coordPartial_at _ 0 hE0 m).continuousAt
      exact hf.comp hRay
    have hCont2 : ContinuousAt (fun t : ℂ => -∑ b : Index,
        connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k) 0 := by
      have hterm (b : Index) : ContinuousAt (fun t : ℂ =>
          connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k) 0 := by
        have hc1 : ContinuousAt (fun y : Point =>
            connection g (ordinaryMetricInverse g) y m b r) (ray 0) := by
          rw [hRay0]; exact (analyticAt_connection g 0 hgA hdet m b r).continuousAt
        have hc2 : ContinuousAt (fun y : Point => E y b k) (ray 0) := by
          rw [hRay0]; exact ((hE.2 0 h0mem).1 b k).continuousAt
        exact (hc1.comp hRay).mul (hc2.comp hRay)
      have hsum : ∀ s : Finset Index, ContinuousAt (fun t : ℂ => ∑ b ∈ s,
          connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k) 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert b s hb ih =>
          have hfun : (fun t : ℂ => ∑ x ∈ insert b s,
              connection g (ordinaryMetricInverse g) (ray t) m x r * E (ray t) x k) =
            fun t => connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k +
              ∑ x ∈ s, connection g (ordinaryMetricInverse g) (ray t) m x r * E (ray t) x k := by
            funext t; exact Finset.sum_insert hb
          rw [hfun]
          exact (hterm b).add ih
      exact (hsum Finset.univ).neg
    have hSeq : Tendsto (fun n : ℕ => ((ρ / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ρ / (2 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) h1
        exact tendsto_const_nhds.div_atTop h2
      have hcomp : Tendsto (fun n : ℕ => ((ρ / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ))
          atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      rwa [Complex.ofReal_zero] at hcomp
    have hEqSeq (n : ℕ) :
        let t : ℂ := ((ρ / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
        coordPartial m (fun y => E y r k) (ray t) =
          -∑ b : Index, connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k := by
      intro t
      have ht_pos : 0 < ρ / (2 * ((n : ℝ) + 1)) := by positivity [hg.1]
      have ht_ne : t ≠ 0 := by
        intro htz
        have hr := congrArg Complex.re htz
        change ρ / (2 * ((n : ℝ) + 1)) = 0 at hr
        linarith
      have hnorm : ‖ray t‖ < ρ := by
        change ‖t • (Pi.single m (1 : ℂ) : Point)‖ < ρ
        rw [norm_smul, Pi.norm_single, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        have hden : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        exact div_lt_self hg.1 hden
      have hmem : ray t ∈ ball (0 : Point) ρ := mem_ball_zero_iff.mpr hnorm
      have hrad := (hE.2 _ hmem).2.2 r k
      have hdiff := ((hE.2 _ hmem).1 r k).differentiableAt
      change fderiv ℂ (fun y => E y r k) (ray t) (t • (Pi.single m (1 : ℂ) : Point)) + _ = 0 at hrad
      rw [map_smul, smul_eq_mul, ← ActualSpinTaylor.coordPartial_eq_fderiv _ _ hdiff m] at hrad
      have hsum : (∑ a : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) (ray t) a b r * (ray t) a * E (ray t) b k) =
          t * ∑ b : Index, connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k := by
        rw [Finset.sum_eq_single m]
        · simp only [ray, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
        · intro a _ ham
          simp [ray, Pi.single_eq_of_ne ham]
        · intro hm
          exact False.elim (hm (Finset.mem_univ m))
      rw [hsum] at hrad
      have hfac : t * (coordPartial m (fun y => E y r k) (ray t) +
          ∑ b : Index, connection g (ordinaryMetricInverse g) (ray t) m b r * E (ray t) b k) = 0 := by
        linear_combination hrad
      have hz := (mul_eq_zero.mp hfac).resolve_left ht_ne
      linear_combination hz
    have hlim1 := hCont1.tendsto.comp hSeq
    have hlim2 := hCont2.tendsto.comp hSeq
    have heq := tendsto_nhds_unique (hlim1.congr hEqSeq) hlim2
    simp only [hRay0, hConn0, zero_mul, Finset.sum_const_zero, neg_zero] at heq
    exact heq
  have hfc0 : frameConnMatrix g E 0 m = 0 := by
    unfold frameConnMatrix
    have hp : matrixPartial m E 0 = 0 := by ext r k; exact hPart0 r k
    have hc : coordConnMatrix g 0 m = 0 := by ext r c; exact hConn0 m c r
    rw [hp, hc, Matrix.zero_mul, add_zero, Matrix.mul_zero]
  refine ⟨hfc0, ?_, ?_⟩
  · ext a b; simp [primedSpinConn, hfc0, SpinConnectionAlgebra.beta]
  · ext a b; simp [unprimedSpinConn, hfc0, SpinConnectionAlgebra.alpha]

/-! ### Part 3: Primed spin curvature and vanishing under `negativeWeylSpinor = 0` -/

private theorem frameCurvature_eq_conjugate (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a b : Index) :
    ActualMatrixGaugeCurvature.curvature (fun c y => frameConnMatrix g E y c) x a b =
      (E x)⁻¹ * Matrix.of (fun r c => raisedCurvature g (ordinaryMetricInverse g) x a b c r) * E x := by
  have hT : AnalyticEntries (fun y => (E y)⁻¹) x :=
    frame_analyticEntries_inv g E x (hE.2 x hx).1 (hE.2 x hx).2.1
  have hG (c : Index) : AnalyticEntries (fun y => coordConnMatrix g y c) x := fun r n =>
    analyticAt_connection g x (hg.2.2 x hx).1 (hg.2.2 x hx).2.1 c n r
  have hO (c : Index) : AnalyticEntries (fun y => frameConnMatrix g E y c) x :=
    frameConn_analytic Λ g ρ E hg hE x hx c
  have hfirst (c : Index) : matrixPartial c (fun y => (E y)⁻¹) =ᶠ[𝓝 x]
      (fun y => (E y)⁻¹ * coordConnMatrix g y c - frameConnMatrix g E y c * (E y)⁻¹) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hEA := (hE.2 y hy).1
    have hEy := (hE.2 y hy).2.1
    have hdetE := frame_det_ne_zero g E y hEy
    have hInvR : E y * (E y)⁻¹ = 1 := Matrix.mul_nonsing_inv (E y) (isUnit_iff_ne_zero.mpr hdetE)
    have hInvNear : (fun z => (E z)⁻¹ * E z) =ᶠ[𝓝 y] (fun _ => (1 : Matrix Index Index ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact Matrix.nonsing_inv_mul (E z)
        (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E z (hE.2 z hz).2.1))
    have hZero : matrixPartial c (fun z => (E z)⁻¹ * E z) y = 0 := by
      rw [partial_congr hInvNear c]
      ext i j
      change coordPartial c (fun _ => (1 : Matrix Index Index ℂ) i j) y = 0
      simp [coordPartial]
    have hMul := partial_mul (fun z => (E z)⁻¹) E y
      (frame_analyticEntries_inv g E y hEA hEy) hEA c
    rw [hZero] at hMul
    have hDer : matrixPartial c (fun z => (E z)⁻¹) y =
        -((E y)⁻¹ * matrixPartial c E y * (E y)⁻¹) := by
      have h1 : matrixPartial c (fun z => (E z)⁻¹) y * E y =
          -((E y)⁻¹ * matrixPartial c E y) := eq_neg_of_add_eq_zero_left hMul.symm
      have h2 := congrArg (fun M => M * (E y)⁻¹) h1
      simpa only [Matrix.mul_assoc, hInvR, Matrix.mul_one, Matrix.neg_mul] using h2
    rw [hDer]
    unfold frameConnMatrix
    rw [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hInvR,
      Matrix.mul_one]
    noncomm_ring
  have hconj := ActualMatrixGaugeCurvature.curvature_conjugate
    (fun y => (E y)⁻¹) (fun c y => coordConnMatrix g y c)
    (fun c y => frameConnMatrix g E y c) (E x) x
    (Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E x (hE.2 x hx).2.1)))
    hT hG hO hfirst a b
  have hR : ActualMatrixGaugeCurvature.curvature (fun c y => coordConnMatrix g y c) x a b =
      Matrix.of (fun r c => raisedCurvature g (ordinaryMetricInverse g) x a b c r) := by
    ext r c
    change (coordPartial a (fun y => connection g (ordinaryMetricInverse g) y b c r) x -
        coordPartial b (fun y => connection g (ordinaryMetricInverse g) y a c r) x) +
      ((∑ n : Index, connection g (ordinaryMetricInverse g) x a n r *
          connection g (ordinaryMetricInverse g) x b c n) -
        ∑ n : Index, connection g (ordinaryMetricInverse g) x b n r *
          connection g (ordinaryMetricInverse g) x a c n) = _
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hR] at hconj
  have hInvL : (E x)⁻¹ * E x = 1 :=
    Matrix.nonsing_inv_mul (E x) (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E x (hE.2 x hx).2.1))
  calc
    ActualMatrixGaugeCurvature.curvature (fun c y => frameConnMatrix g E y c) x a b
      = (E x)⁻¹ * (E x * ActualMatrixGaugeCurvature.curvature
          (fun c y => frameConnMatrix g E y c) x a b * (E x)⁻¹) * E x := by
        simp only [Matrix.mul_assoc, hInvL, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hInvL, Matrix.one_mul]
    _ = _ := by rw [← hconj]

private theorem primedCurvCoord_eq_beta (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a b : Index) :
    primedCurvCoord g E x a b =
      SpinConnectionAlgebra.beta
        (ActualMatrixGaugeCurvature.curvature (fun c y => frameConnMatrix g E y c) x a b) := by
  unfold primedCurvCoord
  rw [ActualMatrixGaugeCurvature.curvature, beta_add, beta_sub,
    beta_commutator_of_etaSkew _ _ (frameConn_etaSkew Λ g ρ E hg hE x hx a)
      (frameConn_etaSkew Λ g ρ E hg hE x hx b)]
  congr 1
  ext p q
  have hpart (k l : Index) :
      coordPartial k (fun y => primedSpinConn g E y l p q) x =
        SpinConnectionAlgebra.beta (matrixPartial k (fun y => frameConnMatrix g E y l) x) p q := by
    have hA (c : SpinIndex) : DifferentiableAt ℂ
        (fun y => frameConnMatrix g E y l (c, p) (c, q)) x :=
      (frameConn_analytic Λ g ρ E hg hE x hx l (c, p) (c, q)).differentiableAt
    change coordPartial k (fun y => (1 / 2 : ℂ) * ∑ c : SpinIndex,
        frameConnMatrix g E y l (c, p) (c, q)) x = _
    rw [WaveMetricGeometry.coordPartial_const_mul,
      coordPartial_finset_sum Finset.univ _ x (fun c _ => hA c) k]
    rfl
  change coordPartial a (fun y => primedSpinConn g E y b p q) x -
      coordPartial b (fun y => primedSpinConn g E y a p q) x =
    SpinConnectionAlgebra.beta (matrixPartial a (fun y => frameConnMatrix g E y b) x) p q -
      SpinConnectionAlgebra.beta (matrixPartial b (fun y => frameConnMatrix g E y a) x) p q
  rw [hpart a b, hpart b a]

private theorem framedCurvature_isAlgebraic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (x : Point) (hx : x ∈ ball (0 : Point) ρ) :
    OrderZeroCurvature.IsAlgebraic (framedCurvature g E x) := by
  have hAlg := ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g x
    (hg.2.2 x hx).1 (hg.2.2 x hx).2.1
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hg.2.2 y hy).2.2.1))
  have hR (a b c d : Index) :
      ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a, b, c, d]) =
        curvature g (ordinaryMetricInverse g) x a b c d := rfl
  constructor
  · intro a b c d
    unfold framedCurvature
    simp_rw [hR]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro c' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d' _
    rw [hAlg.first_swap a' b' c' d']
    ring
  · intro a b c d
    unfold framedCurvature
    simp_rw [hR]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d' _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro c' _
    rw [hAlg.last_swap a' b' c' d']
    ring
  · intro a b c d
    unfold framedCurvature
    simp_rw [hR]
    rw [sum4_pair_swap]
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    rw [hAlg.pair_swap a' b' c' d']
    ring
  · intro a b c d
    unfold framedCurvature
    simp_rw [hR]
    have h2 : (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        curvature g (ordinaryMetricInverse g) x a' b' c' d' *
          E x a' b * E x b' c * E x c' a * E x d' d) =
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          curvature g (ordinaryMetricInverse g) x b' c' a' d' *
            E x a' a * E x b' b * E x c' c * E x d' d := by
      rw [sum3_cycle2]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      ring
    have h3 : (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        curvature g (ordinaryMetricInverse g) x a' b' c' d' *
          E x a' c * E x b' a * E x c' b * E x d' d) =
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          curvature g (ordinaryMetricInverse g) x c' a' b' d' *
            E x a' a * E x b' b * E x c' c * E x d' d := by
      rw [sum3_cycle1]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      ring
    rw [h2, h3]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro c' _
    apply Finset.sum_eq_zero; intro d' _
    have hb := hAlg.bianchi a' b' c' d'
    linear_combination E x a' a * E x b' b * E x c' c * E x d' d * hb

private theorem framedCurvature_ricci (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (b c : Index) :
    OrderZeroCurvature.ricci (framedCurvature g E x) b c = Λ * metric b c := by
  have hO := (hE.2 x hx).2.1
  have hdetg := (hg.2.2 x hx).2.1
  have hdetE := frame_det_ne_zero g E x hO
  have hInv : ordinaryMetricInverse g x = E x * metricInverse * (E x)ᵀ := by
    have hmul : g x * (E x * metricInverse * (E x)ᵀ) = 1 := by
      have h1 : (E x)ᵀ * (g x * (E x * metricInverse * (E x)ᵀ)) = (E x)ᵀ := by
        calc
          (E x)ᵀ * (g x * (E x * metricInverse * (E x)ᵀ))
            = ((E x)ᵀ * g x * E x) * metricInverse * (E x)ᵀ := by simp only [Matrix.mul_assoc]
          _ = metric * metric * (E x)ᵀ := by rw [hO, metricInverse_eq_metric]
          _ = (E x)ᵀ := by rw [metric_mul_self, Matrix.one_mul]
      have hdetET : ((E x)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdetE
      have h2 := congrArg (fun M => ((E x)ᵀ)⁻¹ * M) h1
      simpa only [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetET), Matrix.one_mul] using h2
    have hL : ordinaryMetricInverse g x * g x = 1 :=
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdetg)
    calc
      ordinaryMetricInverse g x = ordinaryMetricInverse g x * 1 := (Matrix.mul_one _).symm
      _ = ordinaryMetricInverse g x * (g x * (E x * metricInverse * (E x)ᵀ)) := by rw [hmul]
      _ = (ordinaryMetricInverse g x * g x) * (E x * metricInverse * (E x)ᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = E x * metricInverse * (E x)ᵀ := by rw [hL, Matrix.one_mul]
  have hEntry (a' d' : Index) :
      (∑ a : Index, ∑ d : Index, metricInverse a d * E x a' a * E x d' d) =
        ordinaryMetricInverse g x a' d' := by
    rw [hInv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro a _
    ring
  have hR (a' b' c' d' : Index) :
      ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) =
        curvature g (ordinaryMetricInverse g) x a' b' c' d' := rfl
  unfold OrderZeroCurvature.ricci framedCurvature
  simp_rw [hR]
  have hswap :
      (∑ a : Index, ∑ d : Index, metricInverse a d *
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          curvature g (ordinaryMetricInverse g) x a' b' c' d' *
            E x a' a * E x b' b * E x c' c * E x d' d) =
      ∑ b' : Index, ∑ c' : Index,
        (∑ a' : Index, ∑ d' : Index, ordinaryMetricInverse g x a' d' *
          curvature g (ordinaryMetricInverse g) x a' b' c' d') * E x b' b * E x c' c := by
    calc
      (∑ a : Index, ∑ d : Index, metricInverse a d *
          ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            curvature g (ordinaryMetricInverse g) x a' b' c' d' *
              E x a' a * E x b' b * E x c' c * E x d' d)
        = ∑ a : Index, ∑ d : Index, ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            (metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro d _
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _
          apply Finset.sum_congr rfl; intro d' _
          ring
      _ = ∑ a' : Index, ∑ a : Index, ∑ d : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            (metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c) :=
          sum3_cycle2 _
      _ = ∑ a' : Index, ∑ b' : Index, ∑ a : Index, ∑ d : Index, ∑ c' : Index, ∑ d' : Index,
            (metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c) := by
          apply Finset.sum_congr rfl; intro a' _; exact sum3_cycle2 _
      _ = ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ a : Index, ∑ d : Index, ∑ d' : Index,
            (metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c) := by
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _; exact sum3_cycle2 _
      _ = ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index, ∑ a : Index, ∑ d : Index,
            (metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c) := by
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _; exact sum3_cycle2 _
      _ = ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
            ordinaryMetricInverse g x a' d' *
              curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c := by
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _
          apply Finset.sum_congr rfl; intro d' _
          trans (∑ a : Index, (∑ d : Index, metricInverse a d * E x a' a * E x d' d) *
              (curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c))
          · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
          · rw [← Finset.sum_mul, hEntry a' d']; ring
      _ = ∑ b' : Index, ∑ c' : Index, ∑ a' : Index, ∑ d' : Index,
            ordinaryMetricInverse g x a' d' *
              curvature g (ordinaryMetricInverse g) x a' b' c' d' * E x b' b * E x c' c := by
          exact sum3_cycle1 _
      _ = ∑ b' : Index, ∑ c' : Index,
            (∑ a' : Index, ∑ d' : Index, ordinaryMetricInverse g x a' d' *
              curvature g (ordinaryMetricInverse g) x a' b' c' d') * E x b' b * E x c' c := by
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro c' _
          simp only [Finset.sum_mul]
  rw [hswap]
  have hEin := (hg.2.2 x hx).2.2.2.1
  calc
    (∑ b' : Index, ∑ c' : Index,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b' c' * E x b' b * E x c' c)
      = ∑ b' : Index, ∑ c' : Index, (Λ * g x b' c') * E x b' b * E x c' c := by
        apply Finset.sum_congr rfl; intro b' _
        apply Finset.sum_congr rfl; intro c' _
        rw [hEin b' c']
    _ = Λ * ((E x)ᵀ * g x * E x) b c := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro b' _
        ring
    _ = Λ * metric b c := by rw [hO]

private theorem beta_raised_weylPlus_zero (ψplus : Spinor.SymmetricFour ℂ) (i j : Index) :
    SpinConnectionAlgebra.beta
      (fun p c => ∑ d : Index, metric p d * OrderZeroCurvature.weyl ψplus 0 i j c d) = 0 := by
  ext p' c'
  unfold SpinConnectionAlgebra.beta OrderZeroCurvature.weyl
  have hcomp0 (a b c d : SpinIndex) : Spinor.component (0 : Spinor.SymmetricFour ℂ) a b c d = 0 := rfl
  simp only [Matrix.zero_apply, hcomp0, zero_mul, sub_zero]
  suffices h0 : ∑ u : SpinIndex, ∑ d : Index,
      metric (u, p') d * (-Spinor.component ψplus i.1 j.1 u d.1 *
        epsilonLower i.2 j.2 * epsilonLower c' d.2) = 0 by
    rw [h0, mul_zero]
  have hfactor (u : SpinIndex) :
      (∑ d : Index, metric (u, p') d * (-Spinor.component ψplus i.1 j.1 u d.1 *
        epsilonLower i.2 j.2 * epsilonLower c' d.2)) =
      (-(∑ d1 : SpinIndex, epsilonLower u d1 * Spinor.component ψplus i.1 j.1 u d1)) *
        (epsilonLower i.2 j.2 * ∑ d2 : SpinIndex, epsilonLower p' d2 * epsilonLower c' d2) := by
    calc
      (∑ d : Index, metric (u, p') d * (-Spinor.component ψplus i.1 j.1 u d.1 *
          epsilonLower i.2 j.2 * epsilonLower c' d.2))
        = ∑ d1 : SpinIndex, ∑ d2 : SpinIndex,
            (epsilonLower u d1 * epsilonLower p' d2) *
              (-Spinor.component ψplus i.1 j.1 u d1 *
                epsilonLower i.2 j.2 * epsilonLower c' d2) := by
          rw [Fintype.sum_prod_type]; rfl
      _ = ∑ d1 : SpinIndex,
            (-(epsilonLower u d1 * Spinor.component ψplus i.1 j.1 u d1)) *
              (epsilonLower i.2 j.2 * ∑ d2 : SpinIndex, epsilonLower p' d2 * epsilonLower c' d2) := by
          apply Finset.sum_congr rfl; intro d1 _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d2 _; ring
      _ = (-(∑ d1 : SpinIndex, epsilonLower u d1 * Spinor.component ψplus i.1 j.1 u d1)) *
            (epsilonLower i.2 j.2 * ∑ d2 : SpinIndex, epsilonLower p' d2 * epsilonLower c' d2) := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  simp_rw [hfactor]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have htr : ∑ u : SpinIndex, ∑ d1 : SpinIndex,
      epsilonLower u d1 * Spinor.component ψplus i.1 j.1 u d1 = 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : epsilonLower 0 0 = 0 := by simp [epsilonLower]
    have h11 : epsilonLower 1 1 = 0 := by simp [epsilonLower]
    have h01 : epsilonLower 0 1 = 1 := by simp [epsilonLower]
    have h10 : epsilonLower 1 0 = -1 := by simp [epsilonLower]
    rw [h00, h11, h01, h10, Spinor.component_swap23 ψplus i.1 j.1 1 0]
    ring
  rw [htr, neg_zero, zero_mul]

private theorem beta_raised_scalarPart (Λ : ℂ) (i j : Index) (p' c' : SpinIndex) :
    SpinConnectionAlgebra.beta
      (fun p c => ∑ d : Index, metric p d * OrderZeroCurvature.scalarPart Λ i j c d) p' c' =
      -(Λ / 6) * epsilonLower i.1 j.1 *
        ((if p' = i.2 then (1 : ℂ) else 0) * epsilonLower j.2 c' +
          (if p' = j.2 then (1 : ℂ) else 0) * epsilonLower i.2 c') := by
  have hinner (p c : Index) :
      (∑ d : Index, metric p d * OrderZeroCurvature.scalarPart Λ i j c d) =
      (Λ / 3) * ((1 : Matrix Index Index ℂ) p i * metric j c -
        (1 : Matrix Index Index ℂ) p j * metric i c) := by
    unfold OrderZeroCurvature.scalarPart
    have hdot (q : Index) : (∑ d : Index, metric p d * metric q d) = (1 : Matrix Index Index ℂ) p q := by
      have h := congrArg (fun M : Matrix Index Index ℂ => M p q) FixedTangent.metric_mul_self
      rw [Matrix.mul_apply] at h
      convert h using 1
      apply Finset.sum_congr rfl; intro d _
      rw [FixedTangent.metric_symmetric q d]
    calc
      (∑ d : Index, metric p d * (Λ / 3 * (metric i d * metric j c - metric j d * metric i c)))
        = (Λ / 3) * ((∑ d : Index, metric p d * metric i d) * metric j c -
            (∑ d : Index, metric p d * metric j d) * metric i c) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1 <;> (apply Finset.sum_congr rfl; intro d _; ring)
      _ = _ := by rw [hdot i, hdot j]
  unfold SpinConnectionAlgebra.beta
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum1 : (∑ u : SpinIndex, (1 : Matrix Index Index ℂ) (u, p') i * metric j (u, c')) =
      (if p' = i.2 then (1 : ℂ) else 0) * (epsilonLower j.1 i.1 * epsilonLower j.2 c') := by
    rw [Finset.sum_eq_single i.1]
    · rcases i with ⟨a, a'⟩
      by_cases h : p' = a' <;> simp [Matrix.one_apply, FixedTangent.metric, h]
    · intro u _ hui
      have hne : (u, p') ≠ i := fun h => hui (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne, zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i.1))
  have hsum2 : (∑ u : SpinIndex, (1 : Matrix Index Index ℂ) (u, p') j * metric i (u, c')) =
      (if p' = j.2 then (1 : ℂ) else 0) * (epsilonLower i.1 j.1 * epsilonLower i.2 c') := by
    rw [Finset.sum_eq_single j.1]
    · rcases j with ⟨b, b'⟩
      by_cases h : p' = b' <;> simp [Matrix.one_apply, FixedTangent.metric, h]
    · intro u _ huj
      have hne : (u, p') ≠ j := fun h => huj (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne, zero_mul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j.1))
  rw [hsum1, hsum2, FixedTangent.epsilonLower_swap j.1 i.1]
  ring

private theorem primedCurvature_frame_eval (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (i j : Index) :
    primedCurvature g E x (fun m => E x m i) (fun n => E x n j) =
      SpinConnectionAlgebra.beta
        (fun p c => ∑ d : Index, metric p d * framedCurvature g E x i j c d) := by
  unfold primedCurvature
  simp_rw [primedCurvCoord_eq_beta Λ g ρ E hg hE x hx, ← beta_smul, ← beta_sum]
  congr 1
  ext p c
  have hO := (hE.2 x hx).2.1
  have hdetE := frame_det_ne_zero g E x hO
  have hInvR : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr hdetE)
  have hME : metric * (E x)⁻¹ = (E x)ᵀ * g x := by
    rw [← hO, Matrix.mul_assoc, Matrix.mul_assoc, hInvR, Matrix.mul_one]
  have hFrameCurv (m n d : Index) :
      (metric * ActualMatrixGaugeCurvature.curvature
          (fun k y => frameConnMatrix g E y k) x m n) d c =
        ∑ c' : Index, ∑ d' : Index,
          curvature g (ordinaryMetricInverse g) x m n c' d' * E x c' c * E x d' d := by
    rw [frameCurvature_eq_conjugate Λ g ρ E hg hE x hx m n,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hME, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro c' _
    rw [Matrix.mul_apply]
    calc
      (∑ k' : Index, ((E x)ᵀ * g x) d k' *
          Matrix.of (fun r c => raisedCurvature g (ordinaryMetricInverse g) x m n c r) k' c') *
          E x c' c
        = ∑ k' : Index, (∑ d' : Index, E x d' d * g x d' k') *
            raisedCurvature g (ordinaryMetricInverse g) x m n c' k' * E x c' c := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k' _
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      _ = ∑ k' : Index, ∑ d' : Index,
            E x d' d * (g x d' k' * raisedCurvature g (ordinaryMetricInverse g) x m n c' k') * E x c' c := by
          apply Finset.sum_congr rfl; intro k' _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro d' _; ring
      _ = ∑ d' : Index, ∑ k' : Index,
            E x d' d * (g x d' k' * raisedCurvature g (ordinaryMetricInverse g) x m n c' k') * E x c' c :=
          Finset.sum_comm
      _ = ∑ d' : Index, curvature g (ordinaryMetricInverse g) x m n c' d' * E x c' c * E x d' d := by
          apply Finset.sum_congr rfl; intro d' _
          unfold CoordinateFields.curvature
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k' _; ring
  have hBack (m n : Index) :
      ActualMatrixGaugeCurvature.curvature (fun k y => frameConnMatrix g E y k) x m n p c =
        ∑ d : Index, metric p d *
          ∑ c' : Index, ∑ d' : Index,
            curvature g (ordinaryMetricInverse g) x m n c' d' * E x c' c * E x d' d := by
    have hmul : ActualMatrixGaugeCurvature.curvature
        (fun k y => frameConnMatrix g E y k) x m n =
      metric * (metric * ActualMatrixGaugeCurvature.curvature
        (fun k y => frameConnMatrix g E y k) x m n) := by
      rw [← Matrix.mul_assoc, metric_mul_self, Matrix.one_mul]
    conv_lhs => rw [hmul]
    simp only [Matrix.mul_apply, hFrameCurv]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hBack]
  unfold framedCurvature
  have hR (a' b' c' d' : Index) :
      ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) =
        curvature g (ordinaryMetricInverse g) x a' b' c' d' := rfl
  simp_rw [hR]
  calc
    (∑ m : Index, ∑ n : Index, (E x m i * E x n j) *
        ∑ d : Index, metric p d *
          ∑ c' : Index, ∑ d' : Index,
            curvature g (ordinaryMetricInverse g) x m n c' d' * E x c' c * E x d' d)
      = ∑ m : Index, ∑ n : Index, ∑ d : Index,
          metric p d *
            ∑ c' : Index, ∑ d' : Index,
              curvature g (ordinaryMetricInverse g) x m n c' d' *
                E x m i * E x n j * E x c' c * E x d' d := by
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro d' _; ring
    _ = ∑ d : Index, ∑ m : Index, ∑ n : Index,
          metric p d *
            ∑ c' : Index, ∑ d' : Index,
              curvature g (ordinaryMetricInverse g) x m n c' d' *
                E x m i * E x n j * E x c' c * E x d' d := sum3_cycle2 _
    _ = ∑ d : Index, metric p d *
          ∑ m : Index, ∑ n : Index, ∑ c' : Index, ∑ d' : Index,
            curvature g (ordinaryMetricInverse g) x m n c' d' *
              E x m i * E x n j * E x c' c * E x d' d := by
        apply Finset.sum_congr rfl; intro d _
        simp only [Finset.mul_sum]

private theorem primedCurvature_frame_formula (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (i j : Index) (p' c' : SpinIndex) :
    primedCurvature g E x (fun m => E x m i) (fun n => E x n j) p' c' =
      -(Λ / 6) * epsilonLower i.1 j.1 *
        ((if p' = i.2 then (1 : ℂ) else 0) * epsilonLower j.2 c' +
          (if p' = j.2 then (1 : ℂ) else 0) * epsilonLower i.2 c') := by
  rw [primedCurvature_frame_eval Λ g ρ E hg hE x hx i j]
  have hRec := OrderZeroCurvature.einstein_reconstruction Λ (framedCurvature g E x)
    (framedCurvature_isAlgebraic Λ g ρ E hg x hx)
    (framedCurvature_ricci Λ g ρ E hg hE x hx)
  have hMinusZero : decodedMinus (weylPart Λ (framedCurvature g E x)) = 0 := by
    apply Spinor.component_ext
    intro A B C D
    rw [Spinor.component_eq_record]
    have hrec := record_decodedMinus (weylPart Λ (framedCurvature g E x))
    have hz : minusRecord (weylPart Λ (framedCurvature g E x)) = 0 := by
      funext k
      fin_cases k <;> exact hW x hx _ _ _ _
    simp only [hrec, hz, Pi.zero_apply]
    rfl
  rw [hMinusZero] at hRec
  rw [← hRec]
  let M₁ : Matrix Index Index ℂ := fun p c =>
    ∑ d : Index, metric p d *
      OrderZeroCurvature.weyl (decodedPlus (weylPart Λ (framedCurvature g E x))) 0 i j c d
  let M₂ : Matrix Index Index ℂ := fun p c =>
    ∑ d : Index, metric p d * OrderZeroCurvature.scalarPart Λ i j c d
  have hSplit :
      (fun p c => ∑ d : Index, metric p d *
        OrderZeroCurvature.einstein (decodedPlus (weylPart Λ (framedCurvature g E x))) 0 Λ i j c d :
          Matrix Index Index ℂ) = M₁ + M₂ := by
    ext p c
    rw [Matrix.add_apply]
    simp only [M₁, M₂, OrderZeroCurvature.einstein, mul_add, Finset.sum_add_distrib]
  change SpinConnectionAlgebra.beta
    (fun p c => ∑ d : Index, metric p d *
      OrderZeroCurvature.einstein (decodedPlus (weylPart Λ (framedCurvature g E x))) 0 Λ i j c d :
        Matrix Index Index ℂ) p' c' = _
  rw [hSplit, beta_add, beta_raised_weylPlus_zero, zero_add]
  exact beta_raised_scalarPart Λ i j p' c'

private theorem primedCurvature_bilinear_left (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (u : ι → Point) (v : Point) :
    primedCurvature g E x (∑ k ∈ s, c k • u k) v =
      ∑ k ∈ s, c k • primedCurvature g E x (u k) v := by
  ext p q
  simp only [primedCurvature, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _
  ring

private theorem primedCurvature_bilinear_right (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (u : Point) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → Point) :
    primedCurvature g E x u (∑ k ∈ s, c k • v k) =
      ∑ k ∈ s, c k • primedCurvature g E x u (v k) := by
  ext p q
  simp only [primedCurvature, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _
  ring

private theorem alphaSpaceVec_as_sum (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    alphaSpaceVec E a A p =
      ∑ A' : SpinIndex, alphaPiUp a p.2 A' • (fun m => E p.1 m (A, A')) := by
  funext m
  simp only [alphaSpaceVec, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single A]
  · apply Finset.sum_congr rfl; intro A' _
    simp only [↓reduceIte]; ring
  · intro B _ hBA
    apply Finset.sum_eq_zero; intro A' _
    simp [hBA]
  · intro hA
    exact False.elim (hA (Finset.mem_univ A))

private theorem vec_as_frame_sum (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * g x * E x = metric) (v : Point) :
    v = ∑ j : Index, (((E x)⁻¹.mulVec v) j) • (fun n => E x n j) := by
  have hR : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E x hO))
  have hv : (E x).mulVec ((E x)⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  funext n
  conv_lhs => rw [← hv]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem primedCurvature_quad_zero (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a : Bool) (ζ : ℂ)
    (A : SpinIndex) (v : Point) :
    alphaSpinQuad (primedCurvature g E x (alphaSpaceVec E a A (x, ζ)) v) a ζ = 0 := by
  rw [alphaSpaceVec_as_sum, vec_as_frame_sum g E x (hE.2 x hx).2.1 v,
    primedCurvature_bilinear_left]
  rw [alphaSpinQuad_sum]
  simp_rw [alphaSpinQuad_smul, primedCurvature_bilinear_right, alphaSpinQuad_sum,
    alphaSpinQuad_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro j _
  have hpull :
      (∑ A' : SpinIndex, alphaPiUp a ζ A' * (((E x)⁻¹.mulVec v) j *
        alphaSpinQuad (primedCurvature g E x (fun m => E x m (A, A')) (fun n => E x n j)) a ζ)) =
      ((E x)⁻¹.mulVec v) j * ∑ A' : SpinIndex, alphaPiUp a ζ A' *
        alphaSpinQuad (primedCurvature g E x (fun m => E x m (A, A')) (fun n => E x n j)) a ζ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro A' _; ring
  rw [hpull]
  suffices h0 : ∑ A' : SpinIndex, alphaPiUp a ζ A' *
      alphaSpinQuad (primedCurvature g E x (fun m => E x m (A, A')) (fun n => E x n j)) a ζ = 0 by
    rw [h0, mul_zero]
  have hterm (A' : SpinIndex) :
      alphaSpinQuad (primedCurvature g E x (fun m => E x m (A, A')) (fun n => E x n j)) a ζ =
        ∑ p' : SpinIndex, ∑ c' : SpinIndex,
          alphaPiLow a ζ p' * (-(Λ / 6) * epsilonLower A j.1 *
            ((if p' = A' then (1 : ℂ) else 0) * epsilonLower j.2 c' +
              (if p' = j.2 then (1 : ℂ) else 0) * epsilonLower A' c')) * alphaPiUp a ζ c' := by
    unfold alphaSpinQuad
    apply Finset.sum_congr rfl; intro p' _
    apply Finset.sum_congr rfl; intro c' _
    rw [primedCurvature_frame_formula Λ g ρ E hg hE hW x hx (A, A') j p' c']
  simp_rw [hterm]
  rcases j with ⟨B, B'⟩
  cases a <;> fin_cases A <;> fin_cases B <;> fin_cases B' <;>
    simp [alphaPiLow, alphaPiUp_eq, epsilonLower, Fin.sum_univ_two] <;> ring

private theorem primedCurvature_alpha_mulVec_zero (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a : Bool) (ζ : ℂ) :
    (primedCurvature g E x (alphaSpaceVec E a 0 (x, ζ)) (alphaSpaceVec E a 1 (x, ζ))).mulVec
      (alphaPiUp a ζ) = 0 := by
  rw [alphaSpaceVec_as_sum E a 0 (x, ζ), alphaSpaceVec_as_sum E a 1 (x, ζ),
    primedCurvature_bilinear_left]
  funext p'
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    primedCurvature_bilinear_right, Pi.zero_apply]
  have hterm (A' B' c' : SpinIndex) :=
    primedCurvature_frame_formula Λ g ρ E hg hE hW x hx (0, A') (1, B') p' c'
  simp_rw [hterm]
  cases a <;> fin_cases p' <;>
    simp [alphaPiUp_eq, epsilonLower, Fin.sum_univ_two] <;> ring

/-! ### Part 4: Directional derivatives on `Point × ℂ` and Lie bracket of `L₀, L₁` -/

private theorem fderiv_prod_scalar (f : Point × ℂ → ℂ) (p w : Point × ℂ)
    (hf : DifferentiableAt ℂ f p) :
    fderiv ℂ f p w =
      (∑ m : Index, w.1 m * coordPartial m (fun y => f (y, p.2)) p.1) +
        w.2 * deriv (fun z => f (p.1, z)) p.2 := by
  have h1 : HasFDerivAt (fun y : Point => f (y, p.2))
      ((fderiv ℂ f p).comp (ContinuousLinearMap.inl ℂ Point ℂ)) p.1 := by
    have hinl : HasFDerivAt (fun y : Point => (y, p.2))
        (ContinuousLinearMap.inl ℂ Point ℂ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact hf.hasFDerivAt.comp p.1 hinl
  have h2 : HasDerivAt (fun z : ℂ => f (p.1, z)) (fderiv ℂ f p (0, (1 : ℂ))) p.2 := by
    have hinr : HasDerivAt (fun z : ℂ => (p.1, z)) ((0 : Point), (1 : ℂ)) p.2 := by
      simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
        (hasDerivAt_id p.2).hasFDerivAt).hasDerivAt
    exact hf.hasFDerivAt.comp_hasDerivAt p.2 hinr
  have hdecomp : w = (w.1, 0) + w.2 • ((0 : Point), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hdecomp, map_add, map_smul, smul_eq_mul]
  congr 1
  · have hsum : (w.1, (0 : ℂ)) = ContinuousLinearMap.inl ℂ Point ℂ w.1 := rfl
    rw [hsum, ← ContinuousLinearMap.comp_apply, ← h1.fderiv, clm_apply_coordinate_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [ActualSpinTaylor.coordPartial_eq_fderiv _ p.1 h1.differentiableAt m, mul_comm]
  · rw [h2.deriv]

private theorem analyticAt_alphaPiLow (a : Bool) (A' : SpinIndex) (p : Point × ℂ) :
    AnalyticAt ℂ (fun q : Point × ℂ => alphaPiLow a q.2 A') p := by
  cases a <;> rcases fin2_eq_zero_or_one A' with rfl | rfl
  · simp only [alphaPiLow, Bool.false_eq_true, ↓reduceIte]; exact analyticAt_const
  · simp only [alphaPiLow, Bool.false_eq_true, ↓reduceIte, Fin.one_eq_zero_iff]; exact analyticAt_snd
  · simp only [alphaPiLow, ↓reduceIte]; exact analyticAt_snd
  · simp only [alphaPiLow, ↓reduceIte, Fin.one_eq_zero_iff]; exact analyticAt_const

private theorem analyticAt_alphaPiUp (a : Bool) (B' : SpinIndex) (p : Point × ℂ) :
    AnalyticAt ℂ (fun q : Point × ℂ => alphaPiUp a q.2 B') p := by
  cases a <;> rcases fin2_eq_zero_or_one B' with rfl | rfl
  · simp only [alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte]; exact analyticAt_snd.neg
  · simp only [alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte]; exact analyticAt_const
  · simp only [alphaPiUp_eq, ↓reduceIte]; exact analyticAt_const
  · simp only [alphaPiUp_eq, ↓reduceIte]; exact analyticAt_snd

private theorem analyticAt_alphaSpaceVec (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) (hE : AnalyticEntries E p.1) :
    AnalyticAt ℂ (alphaSpaceVec E a A) p := by
  apply AnalyticAt.pi; intro r
  change AnalyticAt ℂ (fun q : Point × ℂ => ∑ idx : Index,
      E q.1 r idx * (if idx.1 = A then alphaPiUp a q.2 idx.2 else 0)) p
  apply Finset.analyticAt_fun_sum; intro idx _
  have h1 : AnalyticAt ℂ (fun q : Point × ℂ => E q.1 r idx) p :=
    (hE r idx).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : Point × ℂ =>
      if idx.1 = A then alphaPiUp a q.2 idx.2 else 0) p := by
    by_cases hA : idx.1 = A
    · simp only [hA, ↓reduceIte]
      exact analyticAt_alphaPiUp a idx.2 p
    · simp only [hA, ↓reduceIte]; exact analyticAt_const
  exact h1.fun_mul h2

private theorem analyticAt_primedSpinConn (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (m : Index) (i j : SpinIndex) :
    AnalyticAt ℂ (fun y => primedSpinConn g E y m i j) x := by
  unfold primedSpinConn SpinConnectionAlgebra.beta
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_sum; intro c _
  exact frameConn_analytic Λ g ρ E hg hE x hx m (c, i) (c, j)

private theorem analyticAt_alphaSpinQuad_conn (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (n : Index) (p : Point × ℂ) (hx : p.1 ∈ ball (0 : Point) ρ) :
    AnalyticAt ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn g E q.1 n) a q.2) p := by
  unfold alphaSpinQuad
  apply Finset.analyticAt_fun_sum; intro A' _
  apply Finset.analyticAt_fun_sum; intro B' _
  have hB : AnalyticAt ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 n A' B') p :=
    (analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx n A' B').comp analyticAt_fst
  exact ((analyticAt_alphaPiLow a A' p).fun_mul hB).fun_mul (analyticAt_alphaPiUp a B' p)

private theorem analyticAt_alphaHorizLift (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (v : Point × ℂ → Point) (p : Point × ℂ)
    (hx : p.1 ∈ ball (0 : Point) ρ) (hv : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (fun q => alphaHorizLift g E a q (v q)) p := by
  apply hv.prod
  apply AnalyticAt.fun_mul analyticAt_const
  have heq : (fun q : Point × ℂ => alphaSpinQuad (primedSpinConnDir g E q.1 (v q)) a q.2) =
      fun q => ∑ m : Index, v q m * alphaSpinQuad (primedSpinConn g E q.1 m) a q.2 := by
    funext q
    unfold primedSpinConnDir
    rw [alphaSpinQuad_sum]
    simp_rw [alphaSpinQuad_smul]
  rw [heq]
  apply Finset.analyticAt_fun_sum; intro m _
  have hvm : AnalyticAt ℂ (fun q : Point × ℂ => v q m) p :=
    ((ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).analyticAt (v p)).comp hv
  exact hvm.fun_mul (analyticAt_alphaSpinQuad_conn Λ g ρ E hg hE a m p hx)

private theorem analyticAt_alphaField (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (A : SpinIndex) (p : Point × ℂ) (hx : p.1 ∈ ball (0 : Point) ρ) :
    AnalyticAt ℂ (alphaField g E a A) p :=
  analyticAt_alphaHorizLift Λ g ρ E hg hE a (alphaSpaceVec E a A) p hx
    (analyticAt_alphaSpaceVec E a A p (hE.2 p.1 hx).1)

private theorem lieBracket_alphaField_fst (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (p : Point × ℂ) (hx : p.1 ∈ ball (0 : Point) ρ) :
    let X₀ := alphaSpaceVec E a 0 p
    let X₁ := alphaSpaceVec E a 1 p
    let c₀ := unprimedSpinConnDir g E p.1 X₀ 0 1 - unprimedSpinConnDir g E p.1 X₁ 0 0 -
      alphaLineAlpha (primedSpinConnDir g E p.1 X₁) a p.2
    let c₁ := unprimedSpinConnDir g E p.1 X₀ 1 1 +
      alphaLineAlpha (primedSpinConnDir g E p.1 X₀) a p.2 - unprimedSpinConnDir g E p.1 X₁ 1 0
    (VectorField.lieBracket ℂ (alphaField g E a 0) (alphaField g E a 1) p).1 =
      c₀ • X₀ + c₁ • X₁ := by
  intro X₀ X₁ c₀ c₁
  have hEA := (hE.2 p.1 hx).1
  have hO := (hE.2 p.1 hx).2.1
  have hEinv : E p.1 * (E p.1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E p.1) (isUnit_iff_ne_zero.mpr (frame_det_ne_zero g E p.1 hO))
  have hCov (m : Index) :
      matrixPartial m E p.1 + coordConnMatrix g p.1 m * E p.1 =
        E p.1 * frameConnMatrix g E p.1 m := by
    unfold frameConnMatrix
    rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
  have hFstDiff (A : SpinIndex) (r : Index) :
      DifferentiableAt ℂ (fun q : Point × ℂ => (alphaField g E a A q).1 r) p :=
    ((ContinuousLinearMap.proj r : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt.comp p
        (analyticAt_alphaField Λ g ρ E hg hE a A p hx).differentiableAt
  have hStep (A B : SpinIndex) (r : Index) :
      fderiv ℂ (fun q : Point × ℂ => (alphaField g E a B q).1 r) p (alphaField g E a A p) +
        (∑ m : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) p.1 m n r *
            (alphaSpaceVec E a A p) m * (alphaSpaceVec E a B p) n) =
      (∑ C : SpinIndex, unprimedSpinConnDir g E p.1 (alphaSpaceVec E a A p) C B *
          alphaSpaceVec E a C p r) +
        alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)) a p.2 *
          alphaSpaceVec E a B p r := by
    rw [fderiv_prod_scalar _ p (alphaField g E a A p) (hFstDiff B r)]
    have hPartX (m : Index) :
        coordPartial m (fun y => alphaSpaceVec E a B (y, p.2) r) p.1 =
          ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) p.1 * alphaPiUp a p.2 B' := by
      have hfun : (fun y : Point => alphaSpaceVec E a B (y, p.2) r) =
          fun y => ∑ B' : SpinIndex, E y r (B, B') * alphaPiUp a p.2 B' := by
        funext y
        rw [alphaSpaceVec_as_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro B' _; ring
      rw [hfun, coordPartial_finset_sum Finset.univ _ p.1
        (fun B' _ => (hEA r (B, B')).differentiableAt.fun_mul (differentiableAt_const _)) m]
      apply Finset.sum_congr rfl; intro B' _
      rw [coordPartial_mul _ _ p.1 (hEA r (B, B')).differentiableAt (differentiableAt_const _) m]
      simp [coordPartial]
    have hPartZ :
        deriv (fun z => alphaSpaceVec E a B (p.1, z) r) p.2 =
          ∑ B' : SpinIndex, E p.1 r (B, B') * alphaPiSlope a B' := by
      have hfun : (fun z : ℂ => alphaSpaceVec E a B (p.1, z) r) =
          fun z => E p.1 r (B, 0) * alphaPiUp a z 0 + E p.1 r (B, 1) * alphaPiUp a z 1 := by
        funext z
        rw [alphaSpaceVec_as_sum, Fin.sum_univ_two]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, Fin.sum_univ_two]
      exact (((alphaPiUp_deriv_zeta a p.2 0).const_mul (E p.1 r (B, 0))).add
        ((alphaPiUp_deriv_zeta a p.2 1).const_mul (E p.1 r (B, 1)))).deriv
    change (∑ m : Index, alphaSpaceVec E a A p m *
        coordPartial m (fun y => alphaSpaceVec E a B (y, p.2) r) p.1) +
        (alphaField g E a A p).2 * deriv (fun z => alphaSpaceVec E a B (p.1, z) r) p.2 +
        (∑ m : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) p.1 m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) = _
    simp_rw [hPartX]
    rw [hPartZ]
    have hXcomb :
        (∑ m : Index, alphaSpaceVec E a A p m *
          ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) p.1 * alphaPiUp a p.2 B') +
        (∑ m : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) p.1 m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) =
        ∑ C : SpinIndex, unprimedSpinConnDir g E p.1 (alphaSpaceVec E a A p) C B *
          alphaSpaceVec E a C p r +
        ∑ P' : SpinIndex, E p.1 r (B, P') *
          ((primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)).mulVec (alphaPiUp a p.2)) P' := by
      have hcov_apply (m : Index) (B' : SpinIndex) :
          coordPartial m (fun y => E y r (B, B')) p.1 +
            (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r * E p.1 n (B, B')) =
          (∑ C : SpinIndex, E p.1 r (C, B') * unprimedSpinConn g E p.1 m C B) +
            ∑ P' : SpinIndex, E p.1 r (B, P') * primedSpinConn g E p.1 m P' B' := by
        have hm := congrArg (fun M : Matrix Index Index ℂ => M r (B, B')) (hCov m)
        simp only [Matrix.add_apply, Matrix.mul_apply, coordConnMatrix, Matrix.of_apply] at hm
        change matrixPartial m E p.1 r (B, B') +
            (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r * E p.1 n (B, B')) = _
        rw [hm, Fintype.sum_prod_type]
        have hdec := SpinConnectionAlgebra.decomposition (frameConnMatrix g E p.1 m)
          (frameConn_etaSkew Λ g ρ E hg hE p.1 hx m)
        have hdec_pt (C P' : SpinIndex) :
            frameConnMatrix g E p.1 m (C, P') (B, B') =
              unprimedSpinConn g E p.1 m C B * (if P' = B' then 1 else 0) +
                (if C = B then 1 else 0) * primedSpinConn g E p.1 m P' B' :=
          congrArg (fun M : Matrix Index Index ℂ => M (C, P') (B, B')) hdec
        simp_rw [hdec_pt, mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro C _
          rw [Finset.sum_eq_single B']
          · simp only [↓reduceIte, mul_one]
          · intro P' _ hP'; simp [hP']
          · intro h; exact False.elim (h (Finset.mem_univ B'))
        · rw [Finset.sum_eq_single B]
          · apply Finset.sum_congr rfl; intro P' _
            simp only [↓reduceIte, one_mul]
          · intro C _ hC
            apply Finset.sum_eq_zero; intro P' _
            simp [hC]
          · intro h; exact False.elim (h (Finset.mem_univ B))
      have hGam : (∑ m : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) p.1 m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) =
          ∑ m : Index, alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
            (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r * E p.1 n (B, B')) *
              alphaPiUp a p.2 B' := by
        apply Finset.sum_congr rfl; intro m _
        calc
          (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r *
              alphaSpaceVec E a A p m * alphaSpaceVec E a B p n)
            = ∑ n : Index, ∑ B' : SpinIndex,
                connection g (ordinaryMetricInverse g) p.1 m n r *
                  alphaSpaceVec E a A p m * (alphaPiUp a p.2 B' * E p.1 n (B, B')) := by
              apply Finset.sum_congr rfl; intro n _
              rw [alphaSpaceVec_as_sum E a B p]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          _ = ∑ B' : SpinIndex, ∑ n : Index,
                connection g (ordinaryMetricInverse g) p.1 m n r *
                  alphaSpaceVec E a A p m * (alphaPiUp a p.2 B' * E p.1 n (B, B')) :=
              Finset.sum_comm
          _ = alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
                (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r * E p.1 n (B, B')) *
                  alphaPiUp a p.2 B' := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _
              rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n _; ring
      rw [hGam, ← Finset.sum_add_distrib]
      have hLHS :
          (∑ m : Index, (alphaSpaceVec E a A p m *
              ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) p.1 * alphaPiUp a p.2 B' +
            alphaSpaceVec E a A p m *
              ∑ B' : SpinIndex, (∑ n : Index, connection g (ordinaryMetricInverse g) p.1 m n r *
                E p.1 n (B, B')) * alphaPiUp a p.2 B')) =
          ∑ m : Index, alphaSpaceVec E a A p m *
            ∑ B' : SpinIndex, ((∑ C : SpinIndex, E p.1 r (C, B') * unprimedSpinConn g E p.1 m C B) +
              ∑ P' : SpinIndex, E p.1 r (B, P') * primedSpinConn g E p.1 m P' B') *
              alphaPiUp a p.2 B' := by
        apply Finset.sum_congr rfl; intro m _
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro B' _
        rw [← add_mul, hcov_apply m B']
      rw [hLHS]
      simp only [add_mul, Finset.sum_add_distrib, mul_add]
      congr 1
      · calc
          (∑ m : Index, alphaSpaceVec E a A p m *
              ∑ B' : SpinIndex, (∑ C : SpinIndex, E p.1 r (C, B') * unprimedSpinConn g E p.1 m C B) *
                alphaPiUp a p.2 B')
            = ∑ m : Index, ∑ B' : SpinIndex, ∑ C : SpinIndex,
                alphaSpaceVec E a A p m * unprimedSpinConn g E p.1 m C B *
                  (alphaPiUp a p.2 B' * E p.1 r (C, B')) := by
              apply Finset.sum_congr rfl; intro m _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _
              rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro C _; ring
          _ = ∑ C : SpinIndex, ∑ m : Index, ∑ B' : SpinIndex,
                alphaSpaceVec E a A p m * unprimedSpinConn g E p.1 m C B *
                  (alphaPiUp a p.2 B' * E p.1 r (C, B')) := sum3_cycle2 _
          _ = ∑ C : SpinIndex, unprimedSpinConnDir g E p.1 (alphaSpaceVec E a A p) C B *
                alphaSpaceVec E a C p r := by
              apply Finset.sum_congr rfl; intro C _
              rw [alphaSpaceVec_as_sum E a C p]
              simp only [unprimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _
              rw [Finset.mul_sum]
      · calc
          (∑ m : Index, alphaSpaceVec E a A p m *
              ∑ B' : SpinIndex, (∑ P' : SpinIndex, E p.1 r (B, P') * primedSpinConn g E p.1 m P' B') *
                alphaPiUp a p.2 B')
            = ∑ m : Index, ∑ B' : SpinIndex, ∑ P' : SpinIndex,
                E p.1 r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn g E p.1 m P' B' *
                  alphaPiUp a p.2 B') := by
              apply Finset.sum_congr rfl; intro m _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _
              rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro P' _; ring
          _ = ∑ P' : SpinIndex, ∑ m : Index, ∑ B' : SpinIndex,
                E p.1 r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn g E p.1 m P' B' *
                  alphaPiUp a p.2 B') := sum3_cycle2 _
          _ = ∑ P' : SpinIndex, ∑ B' : SpinIndex, ∑ m : Index,
                E p.1 r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn g E p.1 m P' B' *
                  alphaPiUp a p.2 B') := by
              apply Finset.sum_congr rfl; intro P' _; exact Finset.sum_comm
          _ = ∑ P' : SpinIndex, E p.1 r (B, P') *
                ((primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)).mulVec (alphaPiUp a p.2)) P' := by
              apply Finset.sum_congr rfl; intro P' _
              simp only [primedSpinConnDir, Matrix.mulVec, dotProduct, Matrix.sum_apply,
                Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _
              rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ m : Index, alphaSpaceVec E a A p m *
          ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) p.1 * alphaPiUp a p.2 B') +
        (alphaField g E a A p).2 *
          (∑ B' : SpinIndex, E p.1 r (B, B') * alphaPiSlope a B') +
        (∑ m : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) p.1 m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n)
        = (∑ C : SpinIndex, unprimedSpinConnDir g E p.1 (alphaSpaceVec E a A p) C B *
            alphaSpaceVec E a C p r) +
          ∑ P' : SpinIndex, E p.1 r (B, P') *
            ((alphaField g E a A p).2 * alphaPiSlope a P' +
              ((primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)).mulVec (alphaPiUp a p.2)) P') := by
          have hre : (alphaField g E a A p).2 *
              (∑ B' : SpinIndex, E p.1 r (B, B') * alphaPiSlope a B') =
              ∑ P' : SpinIndex, E p.1 r (B, P') * ((alphaField g E a A p).2 * alphaPiSlope a P') := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro P' _; ring
          simp only [mul_add, Finset.sum_add_distrib]
          linear_combination hXcomb + hre
      _ = (∑ C : SpinIndex, unprimedSpinConnDir g E p.1 (alphaSpaceVec E a A p) C B *
            alphaSpaceVec E a C p r) +
          alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)) a p.2 *
            alphaSpaceVec E a B p r := by
          congr 1
          conv_rhs => rw [alphaSpaceVec_as_sum E a B p]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro P' _
          have hcov := alphaPiUp_horiz_cov (primedSpinConnDir g E p.1 (alphaSpaceVec E a A p))
            a p.2 P'
          change E p.1 r (B, P') *
            (((if a then -1 else 1) * alphaSpinQuad (primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)) a p.2) *
              alphaPiSlope a P' +
              ((primedSpinConnDir g E p.1 (alphaSpaceVec E a A p)).mulVec (alphaPiUp a p.2)) P') = _
          rw [hcov]
          ring
  funext r
  have hcomp (A : SpinIndex) (w : Point × ℂ) :
      (fderiv ℂ (alphaField g E a A) p w).1 r =
        fderiv ℂ (fun q : Point × ℂ => (alphaField g E a A q).1 r) p w := by
    let P : Point × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj r : Point →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    have hP : HasFDerivAt (fun q : Point × ℂ => (alphaField g E a A q).1 r)
        (P.comp (fderiv ℂ (alphaField g E a A) p)) p :=
      P.hasFDerivAt.comp p (analyticAt_alphaField Λ g ρ E hg hE a A p hx).differentiableAt.hasFDerivAt
    rw [hP.fderiv]
    rfl
  have hSymNear : ∀ᶠ y in 𝓝 p.1, ∀ i j, g y i j = g y j i :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hg.2.2 y hy).2.2.1)
  have hTor :
      (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) p.1 m n r * X₀ m * X₁ n) =
      ∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) p.1 m n r * X₁ m * X₀ n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    rw [connection_symm g (ordinaryMetricInverse g) p.1 hSymNear m n r]
    ring
  have h01 := hStep 0 1 r
  have h10 := hStep 1 0 r
  change (fderiv ℂ (alphaField g E a 1) p (alphaField g E a 0 p)).1 r -
      (fderiv ℂ (alphaField g E a 0) p (alphaField g E a 1 p)).1 r = _
  rw [hcomp 1, hcomp 0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at h01 h10 ⊢
  linear_combination h01 - h10 - hTor

private theorem alphaThetaForm_lieBracket_horiz (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (a : Bool) (U V : Point × ℂ → Point × ℂ) (p : Point × ℂ)
    (hx : p.1 ∈ ball (0 : Point) ρ)
    (hU : AnalyticAt ℂ U p) (hV : AnalyticAt ℂ V p)
    (hHorizU : ∀ᶠ q in 𝓝 p, alphaThetaForm g E a q (U q) = 0)
    (hHorizV : ∀ᶠ q in 𝓝 p, alphaThetaForm g E a q (V q) = 0) :
    alphaThetaForm g E a p (VectorField.lieBracket ℂ U V p) =
      -alphaSpinQuad (primedCurvature g E p.1 (U p).1 (V p).1) a p.2 := by
  have hDiff (W : Point × ℂ → Point × ℂ) (hW : AnalyticAt ℂ W p)
      (hHoriz : ∀ᶠ q in 𝓝 p, alphaThetaForm g E a q (W q) = 0) (w : Point × ℂ) :
      alphaThetaForm g E a p (fderiv ℂ W p w) +
        alphaSpinQuad (∑ m : Index, ∑ n : Index, (w.1 m * (W p).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) a p.2 +
        w.2 * ((if a then (-2 : ℂ) else 2) *
          alphaLineAlpha (primedSpinConnDir g E p.1 (W p).1) a p.2) = 0 := by
    have hZero : fderiv ℂ (fun q => alphaThetaForm g E a q (W q)) p w = 0 := by
      have hHorizEq : (fun q => alphaThetaForm g E a q (W q)) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := hHoriz
      have he := (hHorizEq.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [he, (hasFDerivAt_const (0 : ℂ) p).fderiv]
      rfl
    have hW2 : HasFDerivAt (fun q => (W q).2)
        ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W p)) p :=
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp p hW.differentiableAt.hasFDerivAt
    have hW1 (n : Index) : HasFDerivAt (fun q => (W q).1 n)
        (((ContinuousLinearMap.proj n : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).comp (fderiv ℂ W p)) p :=
      ((ContinuousLinearMap.proj n : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp p hW.differentiableAt.hasFDerivAt
    have hTerm (n : Index) :
        HasFDerivAt (fun q => (W q).1 n * alphaSpinQuad (primedSpinConn g E q.1 n) a q.2)
          (((W p).1 n) • fderiv ℂ (fun q : Point × ℂ =>
              alphaSpinQuad (primedSpinConn g E q.1 n) a q.2) p +
            (alphaSpinQuad (primedSpinConn g E p.1 n) a p.2) •
              (((ContinuousLinearMap.proj n : Point →L[ℂ] ℂ).comp
                (ContinuousLinearMap.fst ℂ Point ℂ)).comp (fderiv ℂ W p))) p :=
      (hW1 n).fun_mul
        (analyticAt_alphaSpinQuad_conn Λ g ρ E hg hE a n p hx).differentiableAt.hasFDerivAt
    have hFunEq : (fun q => alphaThetaForm g E a q (W q)) =
        fun q => (if a then (W q).2 else -(W q).2) +
          ∑ n : Index, (W q).1 n * alphaSpinQuad (primedSpinConn g E q.1 n) a q.2 := by
      funext q
      unfold alphaThetaForm primedSpinConnDir
      rw [alphaSpinQuad_sum]
      simp_rw [alphaSpinQuad_smul]
    have hFirst : HasFDerivAt (fun q => if a then (W q).2 else -(W q).2)
        (if a then (ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W p)
          else -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W p))) p := by
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hW2.fun_neg
      · simp only [↓reduceIte]; exact hW2
    have hTotal := hFirst.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) (fun n _ => hTerm n))
    rw [← hFunEq] at hTotal
    have heval := congrArg (fun L : Point × ℂ →L[ℂ] ℂ => L w) hTotal.fderiv
    rw [hZero] at heval
    have hQderiv (n : Index) :
        fderiv ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn g E q.1 n) a q.2) p w =
          (∑ m : Index, w.1 m * alphaSpinQuad
            (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) a p.2) +
          w.2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn g E p.1 n) a p.2) := by
      have hQan := analyticAt_alphaSpinQuad_conn Λ g ρ E hg hE a n p hx
      rw [fderiv_prod_scalar _ p w hQan.differentiableAt]
      congr 1
      · apply Finset.sum_congr rfl; intro m _
        congr 1
        have hDiffB (i j : SpinIndex) :
            DifferentiableAt ℂ (fun y => primedSpinConn g E y n i j) p.1 :=
          (analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx n i j).differentiableAt
        simp_rw [alphaSpinQuad_eq]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.of_apply]
          have hsub1 : DifferentiableAt ℂ
              (fun y => primedSpinConn g E y n 1 1 - primedSpinConn g E y n 0 0) p.1 :=
            (hDiffB 1 1).fun_sub (hDiffB 0 0)
          have hmul1 : DifferentiableAt ℂ
              (fun y => (primedSpinConn g E y n 1 1 - primedSpinConn g E y n 0 0) * p.2) p.1 :=
            hsub1.fun_mul (differentiableAt_const _)
          have hmul2 : DifferentiableAt ℂ
              (fun y => primedSpinConn g E y n 1 0 * p.2 ^ 2) p.1 :=
            (hDiffB 1 0).fun_mul (differentiableAt_const _)
          rw [coordPartial_sub _ _ p.1 ((hDiffB 0 1).fun_add hmul1) hmul2 m,
            coordPartial_add _ _ p.1 (hDiffB 0 1) hmul1 m,
            coordPartial_mul _ _ p.1 hsub1 (differentiableAt_const _) m,
            coordPartial_sub _ _ p.1 (hDiffB 1 1) (hDiffB 0 0) m,
            coordPartial_mul _ _ p.1 (hDiffB 1 0) (differentiableAt_const _) m]
          simp [coordPartial]
        · simp only [↓reduceIte, Matrix.of_apply]
          have hneg0 : DifferentiableAt ℂ (fun y => -primedSpinConn g E y n 1 0) p.1 :=
            (hDiffB 1 0).fun_neg
          have hsub1 : DifferentiableAt ℂ
              (fun y => primedSpinConn g E y n 1 1 - primedSpinConn g E y n 0 0) p.1 :=
            (hDiffB 1 1).fun_sub (hDiffB 0 0)
          have hmul1 : DifferentiableAt ℂ
              (fun y => (primedSpinConn g E y n 1 1 - primedSpinConn g E y n 0 0) * p.2) p.1 :=
            hsub1.fun_mul (differentiableAt_const _)
          have hmul2 : DifferentiableAt ℂ
              (fun y => primedSpinConn g E y n 0 1 * p.2 ^ 2) p.1 :=
            (hDiffB 0 1).fun_mul (differentiableAt_const _)
          rw [coordPartial_add _ _ p.1 (hneg0.fun_add hmul1) hmul2 m,
            coordPartial_add _ _ p.1 hneg0 hmul1 m,
            coordPartial_mul _ _ p.1 hsub1 (differentiableAt_const _) m,
            coordPartial_sub _ _ p.1 (hDiffB 1 1) (hDiffB 0 0) m,
            coordPartial_mul _ _ p.1 (hDiffB 0 1) (differentiableAt_const _) m]
          have hnegP : coordPartial m (fun y => -primedSpinConn g E y n 1 0) p.1 =
              -coordPartial m (fun y => primedSpinConn g E y n 1 0) p.1 := by
            have := WaveMetricGeometry.coordPartial_const_mul (-1 : ℂ)
              (fun y => primedSpinConn g E y n 1 0) p.1 m
            simpa only [neg_one_mul] using this
          rw [hnegP]
          simp [coordPartial]
      · congr 1
        exact (alphaSpinQuad_deriv_zeta (primedSpinConn g E p.1 n)
          (trace_beta _ (frameConn_etaSkew Λ g ρ E hg hE p.1 hx n)) a p.2).deriv
    have hLineSum :
        (∑ n : Index, (W p).1 n * alphaLineAlpha (primedSpinConn g E p.1 n) a p.2) =
          alphaLineAlpha (primedSpinConnDir g E p.1 (W p).1) a p.2 := by
      cases a <;>
        simp only [alphaLineAlpha, primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Bool.false_eq_true, ↓reduceIte, mul_sub, Finset.sum_sub_distrib,
          Finset.sum_mul]
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
    simp only [clm_add_apply, sum_apply, clm_smul_apply, ContinuousLinearMap.comp_apply,
      clm_fst_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at heval
    have hFirstVal : (if a then (ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W p)
        else -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ W p))) w =
        (if a then (fderiv ℂ W p w).2 else -(fderiv ℂ W p w).2) := by
      cases a <;> simp
    rw [hFirstVal] at heval
    simp_rw [hQderiv] at heval
    have hThetaDW :
        (if a then (fderiv ℂ W p w).2 else -(fderiv ℂ W p w).2) +
          ∑ n : Index, alphaSpinQuad (primedSpinConn g E p.1 n) a p.2 * (fderiv ℂ W p w).1 n =
        alphaThetaForm g E a p (fderiv ℂ W p w) := by
      unfold alphaThetaForm primedSpinConnDir
      rw [alphaSpinQuad_sum]
      simp_rw [alphaSpinQuad_smul]
      congr 1
      apply Finset.sum_congr rfl; intro n _; ring
    have hMatSum :
        alphaSpinQuad (∑ m : Index, ∑ n : Index, (w.1 m * (W p).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) a p.2 =
        ∑ n : Index, (W p).1 n * ∑ m : Index, w.1 m * alphaSpinQuad
          (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) a p.2 := by
      simp_rw [alphaSpinQuad_sum, alphaSpinQuad_smul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro m _; ring
    rw [hMatSum, ← hLineSum]
    simp only [mul_add, Finset.sum_add_distrib] at heval ⊢
    have hreord :
        (∑ n : Index, (W p).1 n * (w.2 * ((if a then (-2 : ℂ) else 2) *
          alphaLineAlpha (primedSpinConn g E p.1 n) a p.2))) =
        w.2 * ((if a then (-2 : ℂ) else 2) *
          ∑ n : Index, (W p).1 n * alphaLineAlpha (primedSpinConn g E p.1 n) a p.2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; ring
    linear_combination -heval - hThetaDW - hreord
  have hUV := hDiff V hV hHorizV (U p)
  have hVU := hDiff U hU hHorizU (V p)
  have hU2 : (U p).2 = (if a then -1 else 1) *
      alphaSpinQuad (primedSpinConnDir g E p.1 (U p).1) a p.2 := by
    have hz := hHorizU.self_of_nhds
    unfold alphaThetaForm at hz
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢; linear_combination -hz
    · simp only [↓reduceIte] at hz ⊢; linear_combination hz
  have hV2 : (V p).2 = (if a then -1 else 1) *
      alphaSpinQuad (primedSpinConnDir g E p.1 (V p).1) a p.2 := by
    have hz := hHorizV.self_of_nhds
    unfold alphaThetaForm at hz
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢; linear_combination -hz
    · simp only [↓reduceIte] at hz ⊢; linear_combination hz
  have hTrU : TraceFree (primedSpinConnDir g E p.1 (U p).1) := by
    unfold TraceFree primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro m _
    rw [← Finset.mul_sum]
    have ht : ∑ i, primedSpinConn g E p.1 m i i = 0 :=
      trace_beta _ (frameConn_etaSkew Λ g ρ E hg hE p.1 hx m)
    rw [ht, mul_zero]
  have hTrV : TraceFree (primedSpinConnDir g E p.1 (V p).1) := by
    unfold TraceFree primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro m _
    rw [← Finset.mul_sum]
    have ht : ∑ i, primedSpinConn g E p.1 m i i = 0 :=
      trace_beta _ (frameConn_etaSkew Λ g ρ E hg hE p.1 hx m)
    rw [ht, mul_zero]
  have hCommTerm :
      (U p).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConnDir g E p.1 (V p).1) a p.2) -
      (V p).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConnDir g E p.1 (U p).1) a p.2) =
      alphaSpinQuad (primedSpinConnDir g E p.1 (U p).1 * primedSpinConnDir g E p.1 (V p).1 -
        primedSpinConnDir g E p.1 (V p).1 * primedSpinConnDir g E p.1 (U p).1) a p.2 := by
    rw [hU2, hV2, ← alphaSpinQuad_commutator _ _ hTrU hTrV a p.2]
    cases a <;> simp <;> ring
  have hCurvSplit :
      primedCurvature g E p.1 (U p).1 (V p).1 =
        (∑ m : Index, ∑ n : Index, ((U p).1 m * (V p).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) -
        (∑ m : Index, ∑ n : Index, ((V p).1 m * (U p).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn g E y n i j) p.1)) +
        (primedSpinConnDir g E p.1 (U p).1 * primedSpinConnDir g E p.1 (V p).1 -
          primedSpinConnDir g E p.1 (V p).1 * primedSpinConnDir g E p.1 (U p).1) := by
    ext i j
    simp only [primedCurvature, primedCurvCoord, primedSpinConnDir, Matrix.add_apply,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply,
      smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap1 :
        (∑ m : Index, ∑ n : Index,
          (U p).1 m * (V p).1 n * coordPartial n (fun y => primedSpinConn g E y m i j) p.1) =
        ∑ m : Index, ∑ n : Index,
          (V p).1 m * (U p).1 n * coordPartial m (fun y => primedSpinConn g E y n i j) p.1 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _; ring
    have hmul1 :
        (∑ k : SpinIndex, (∑ m : Index, (U p).1 m * primedSpinConn g E p.1 m i k) *
          (∑ n : Index, (V p).1 n * primedSpinConn g E p.1 n k j)) =
        ∑ m : Index, ∑ n : Index, (U p).1 m * (V p).1 n *
          ∑ k : SpinIndex, primedSpinConn g E p.1 m i k * primedSpinConn g E p.1 n k j := by
      calc
        (∑ k : SpinIndex, (∑ m : Index, (U p).1 m * primedSpinConn g E p.1 m i k) *
            (∑ n : Index, (V p).1 n * primedSpinConn g E p.1 n k j))
          = ∑ k : SpinIndex, ∑ m : Index, ∑ n : Index,
              (U p).1 m * (V p).1 n * (primedSpinConn g E p.1 m i k * primedSpinConn g E p.1 n k j) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _; ring
        _ = ∑ m : Index, ∑ n : Index, ∑ k : SpinIndex,
              (U p).1 m * (V p).1 n * (primedSpinConn g E p.1 m i k * primedSpinConn g E p.1 n k j) :=
            sum3_cycle1 _
        _ = ∑ m : Index, ∑ n : Index, (U p).1 m * (V p).1 n *
              ∑ k : SpinIndex, primedSpinConn g E p.1 m i k * primedSpinConn g E p.1 n k j := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
    have hmul2 :
        (∑ k : SpinIndex, (∑ m : Index, (V p).1 m * primedSpinConn g E p.1 m i k) *
          (∑ n : Index, (U p).1 n * primedSpinConn g E p.1 n k j)) =
        ∑ m : Index, ∑ n : Index, (U p).1 m * (V p).1 n *
          ∑ k : SpinIndex, primedSpinConn g E p.1 n i k * primedSpinConn g E p.1 m k j := by
      calc
        (∑ k : SpinIndex, (∑ m : Index, (V p).1 m * primedSpinConn g E p.1 m i k) *
            (∑ n : Index, (U p).1 n * primedSpinConn g E p.1 n k j))
          = ∑ k : SpinIndex, ∑ n : Index, ∑ m : Index,
              (U p).1 m * (V p).1 n * (primedSpinConn g E p.1 n i k * primedSpinConn g E p.1 m k j) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
        _ = ∑ n : Index, ∑ m : Index, ∑ k : SpinIndex,
              (U p).1 m * (V p).1 n * (primedSpinConn g E p.1 n i k * primedSpinConn g E p.1 m k j) :=
            sum3_cycle1 _
        _ = ∑ m : Index, ∑ n : Index, ∑ k : SpinIndex,
              (U p).1 m * (V p).1 n * (primedSpinConn g E p.1 n i k * primedSpinConn g E p.1 m k j) :=
            Finset.sum_comm
        _ = ∑ m : Index, ∑ n : Index, (U p).1 m * (V p).1 n *
              ∑ k : SpinIndex, primedSpinConn g E p.1 n i k * primedSpinConn g E p.1 m k j := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
    rw [hswap1, hmul1, hmul2]
  rw [hCurvSplit, alphaSpinQuad_add, alphaSpinQuad_sub]
  change alphaThetaForm g E a p (fderiv ℂ V p (U p) - fderiv ℂ U p (V p)) = _
  rw [alphaThetaForm_sub]
  linear_combination hUV - hVU - hCommTerm

private theorem lieBracket_alphaField_span (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a : Bool) (ζ : ℂ) :
    ∃ c₀ c₁ : ℂ,
      VectorField.lieBracket ℂ (alphaField g E a 0) (alphaField g E a 1) (x, ζ) =
        c₀ • alphaField g E a 0 (x, ζ) + c₁ • alphaField g E a 1 (x, ζ) := by
  let p : Point × ℂ := (x, ζ)
  let X₀ := alphaSpaceVec E a 0 p
  let X₁ := alphaSpaceVec E a 1 p
  let c₀ := unprimedSpinConnDir g E x X₀ 0 1 - unprimedSpinConnDir g E x X₁ 0 0 -
    alphaLineAlpha (primedSpinConnDir g E x X₁) a ζ
  let c₁ := unprimedSpinConnDir g E x X₀ 1 1 +
    alphaLineAlpha (primedSpinConnDir g E x X₀) a ζ - unprimedSpinConnDir g E x X₁ 1 0
  refine ⟨c₀, c₁, ?_⟩
  apply sub_eq_zero.mp
  apply alphaThetaForm_eq_zero_of_fst_zero g E a p
  · change (VectorField.lieBracket ℂ (alphaField g E a 0) (alphaField g E a 1) p).1 -
        (c₀ • X₀ + c₁ • X₁) = 0
    rw [lieBracket_alphaField_fst Λ g ρ E hg hE a p hx, sub_self]
  · rw [alphaThetaForm_sub, alphaThetaForm_add, alphaThetaForm_smul, alphaThetaForm_smul]
    have h0 : alphaThetaForm g E a p (alphaField g E a 0 p) = 0 :=
      alphaThetaForm_horizLift g E a p _
    have h1 : alphaThetaForm g E a p (alphaField g E a 1 p) = 0 :=
      alphaThetaForm_horizLift g E a p _
    have hB := alphaThetaForm_lieBracket_horiz Λ g ρ E hg hE a
      (alphaField g E a 0) (alphaField g E a 1) p hx
      (analyticAt_alphaField Λ g ρ E hg hE a 0 p hx)
      (analyticAt_alphaField Λ g ρ E hg hE a 1 p hx)
      (Filter.Eventually.of_forall (fun q => alphaThetaForm_horizLift g E a q _))
      (Filter.Eventually.of_forall (fun q => alphaThetaForm_horizLift g E a q _))
    have hQ0 : alphaSpinQuad (primedCurvature g E p.1 (alphaField g E a 0 p).1
        (alphaField g E a 1 p).1) a p.2 = 0 :=
      primedCurvature_quad_zero Λ g ρ E hg hE hW x hx a ζ 0 X₁
    rw [hB, hQ0, neg_zero, h0, h1]
    ring

/-! ### Part 5: Uniform domain for normalized commuting fields and closedness of `alphaRelConn` -/

private theorem exists_freeMinor_radius (ρ : ℝ) (hρ : 0 < ρ)
    (E : Point → Matrix Index Index ℂ) (hE0 : E 0 = 1)
    (hEcont : ∀ i j, ContinuousAt (fun y => E y i j) 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ ρ ∧
      ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E a p).det ≠ 0 := by
  have hNear : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j : Index,
      ‖E x i j - (1 : Matrix Index Index ℂ) i j‖ < 1 / 100 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun y => ‖E y i j - (1 : Matrix Index Index ℂ) i j‖) 0 :=
      ((hEcont i j).sub continuousAt_const).norm
    have h0 : ‖E 0 i j - (1 : Matrix Index Index ℂ) i j‖ < 1 / 100 := by
      rw [hE0, sub_self, norm_zero]; norm_num
    exact hc.eventually (gt_mem_nhds h0)
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, min_le_right _ _, ?_⟩
  intro a p hp1 hp2
  have hbound := hr₁sub (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hp1))
  have hζ : ‖p.2‖ < 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hp2
  let M := alphaFreeMinor E a p
  have hEntry (B A : SpinIndex) :
      ‖M B A - (if a then (-1 : Matrix SpinIndex SpinIndex ℂ) else 1) B A‖ < 1 / 20 := by
    cases a
    · have hM : M B A = E p.1 (B, 1) (A, 1) - p.2 * E p.1 (B, 1) (A, 0) := by
        simp [M, alphaFreeMinor, alphaFree, alphaV, alphaSpaceVec_as_sum, alphaPiUp_eq,
          Fin.sum_univ_two]
        ring
      have h1 : (1 : Matrix Index Index ℂ) (B, 1) (A, 1) =
          (1 : Matrix SpinIndex SpinIndex ℂ) B A := by
        by_cases hBA : B = A
        · subst hBA; simp
        · rw [Matrix.one_apply_ne (fun h => hBA (congrArg Prod.fst h)), Matrix.one_apply_ne hBA]
      have h2 : (1 : Matrix Index Index ℂ) (B, 1) (A, 0) = 0 :=
        Matrix.one_apply_ne (by simp)
      have he1 := hbound (B, 1) (A, 1)
      have he2 := hbound (B, 1) (A, 0)
      rw [h1] at he1
      rw [h2, sub_zero] at he2
      have hdiff : M B A - (1 : Matrix SpinIndex SpinIndex ℂ) B A =
          (E p.1 (B, 1) (A, 1) - (1 : Matrix SpinIndex SpinIndex ℂ) B A) -
            p.2 * E p.1 (B, 1) (A, 0) := by rw [hM]; ring
      rw [show (if false then (-1 : Matrix SpinIndex SpinIndex ℂ) else 1) B A =
          (1 : Matrix SpinIndex SpinIndex ℂ) B A from rfl, hdiff]
      have htri := norm_sub_le (E p.1 (B, 1) (A, 1) - (1 : Matrix SpinIndex SpinIndex ℂ) B A)
        (p.2 * E p.1 (B, 1) (A, 0))
      rw [norm_mul] at htri
      have hmul : ‖p.2‖ * ‖E p.1 (B, 1) (A, 0)‖ < 4 * (1 / 100) := by nlinarith [norm_nonneg p.2]
      linarith
    · have hM : M B A = -E p.1 (B, 0) (A, 0) + p.2 * E p.1 (B, 0) (A, 1) := by
        simp [M, alphaFreeMinor, alphaFree, alphaU, alphaSpaceVec_as_sum, alphaPiUp_eq,
          Fin.sum_univ_two]
      have h1 : (1 : Matrix Index Index ℂ) (B, 0) (A, 0) =
          (1 : Matrix SpinIndex SpinIndex ℂ) B A := by
        by_cases hBA : B = A
        · subst hBA; simp
        · rw [Matrix.one_apply_ne (fun h => hBA (congrArg Prod.fst h)), Matrix.one_apply_ne hBA]
      have h2 : (1 : Matrix Index Index ℂ) (B, 0) (A, 1) = 0 :=
        Matrix.one_apply_ne (by simp)
      have he1 := hbound (B, 0) (A, 0)
      have he2 := hbound (B, 0) (A, 1)
      rw [h1] at he1
      rw [h2, sub_zero] at he2
      have hdiff : M B A - (-1 : Matrix SpinIndex SpinIndex ℂ) B A =
          -(E p.1 (B, 0) (A, 0) - (1 : Matrix SpinIndex SpinIndex ℂ) B A) +
            p.2 * E p.1 (B, 0) (A, 1) := by
        simp only [Matrix.neg_apply, hM]; ring
      rw [show (if true then (-1 : Matrix SpinIndex SpinIndex ℂ) else 1) B A =
          (-1 : Matrix SpinIndex SpinIndex ℂ) B A from rfl, hdiff]
      have htri := norm_add_le (-(E p.1 (B, 0) (A, 0) - (1 : Matrix SpinIndex SpinIndex ℂ) B A))
        (p.2 * E p.1 (B, 0) (A, 1))
      rw [norm_neg, norm_mul] at htri
      have hmul : ‖p.2‖ * ‖E p.1 (B, 0) (A, 1)‖ < 4 * (1 / 100) := by nlinarith [norm_nonneg p.2]
      linarith
  let s : ℂ := if a then -1 else 1
  have hs2 : s * s = 1 := by cases a <;> norm_num [s]
  have hsn : ‖s‖ = 1 := by cases a <;> norm_num [s]
  have h00 : ‖M 0 0 - s‖ < 1 / 20 := by
    have := hEntry 0 0; cases a <;> simpa [s] using this
  have h11 : ‖M 1 1 - s‖ < 1 / 20 := by
    have := hEntry 1 1; cases a <;> simpa [s] using this
  have h01 : ‖M 0 1‖ < 1 / 20 := by
    have := hEntry 0 1; cases a <;> simpa [Matrix.one_apply] using this
  have h10 : ‖M 1 0‖ < 1 / 20 := by
    have := hEntry 1 0; cases a <;> simpa [Matrix.one_apply] using this
  have hM11 : ‖M 1 1‖ < 21 / 20 := by
    have := norm_sub_le (M 1 1 - s) (-s)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, hsn] at this
    linarith
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hclose : ‖M.det - 1‖ < 1 / 2 := by
    have heq : M.det - 1 = (M 0 0 - s) * M 1 1 + s * (M 1 1 - s) - M 0 1 * M 1 0 := by
      rw [hdet]; linear_combination hs2
    rw [heq]
    have t1 := norm_sub_le ((M 0 0 - s) * M 1 1 + s * (M 1 1 - s)) (M 0 1 * M 1 0)
    have t2 := norm_add_le ((M 0 0 - s) * M 1 1) (s * (M 1 1 - s))
    rw [norm_mul] at t1
    rw [norm_mul, norm_mul, hsn, one_mul] at t2
    nlinarith [norm_nonneg (M 0 0 - s), norm_nonneg (M 1 1), norm_nonneg (M 0 1), norm_nonneg (M 1 0)]
  intro hz
  rw [hz, zero_sub, norm_neg, norm_one] at hclose
  linarith

private theorem analyticAt_freeMinor_inv (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) (hE : AnalyticEntries E p.1) (hdet : (alphaFreeMinor E a p).det ≠ 0)
    (i j : SpinIndex) :
    AnalyticAt ℂ (fun q : Point × ℂ => (alphaFreeMinor E a q)⁻¹ i j) p := by
  have hM (r c : SpinIndex) : AnalyticAt ℂ (fun q : Point × ℂ => alphaFreeMinor E a q r c) p := by
    have hV := analyticAt_alphaSpaceVec E a c p hE
    have hproj : AnalyticAt ℂ (fun q : Point × ℂ =>
        alphaSpaceVec E a c q (if a then (r, 0) else (r, 1))) p :=
      ((ContinuousLinearMap.proj (if a then (r, 0) else (r, 1)) : Point →L[ℂ] ℂ).analyticAt _).comp hV
    cases a <;> simpa [alphaFreeMinor, alphaFree, alphaU, alphaV] using hproj
  exact AnalyticMatrixInverse.analyticAt_inverse_component (alphaFreeMinor E a) hM hdet i j

private theorem alphaFieldNorm_free (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (hdet : (alphaFreeMinor E a p).det ≠ 0) (A : SpinIndex) :
    alphaFree a (alphaFieldNorm g E a A p).1 = Pi.single A 1 := by
  have hmul : alphaFreeMinor E a p * (alphaFreeMinor E a p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  funext B
  have hB := congrArg (fun M : SpinMatrix => M B A) hmul
  simp only [Matrix.mul_apply, Matrix.one_apply] at hB
  cases a
  · change (∑ C : SpinIndex, (alphaFreeMinor E false p)⁻¹ C A *
      alphaSpaceVec E false C p (B, 1)) = (Pi.single A (1 : ℂ) : SpinIndex → ℂ) B
    rw [Pi.single_apply]
    convert hB using 1
    apply Finset.sum_congr rfl; intro C _
    simp [alphaFreeMinor, alphaFree, alphaV]; ring
  · change (∑ C : SpinIndex, (alphaFreeMinor E true p)⁻¹ C A *
      alphaSpaceVec E true C p (B, 0)) = (Pi.single A (1 : ℂ) : SpinIndex → ℂ) B
    rw [Pi.single_apply]
    convert hB using 1
    apply Finset.sum_congr rfl; intro C _
    simp [alphaFreeMinor, alphaFree, alphaU]; ring

private theorem lieBracket_linear_comb {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L₀ L₁ : W → W) (f₀ f₁ g₀ g₁ : W → ℂ) (p : W)
    (hL₀ : DifferentiableAt ℂ L₀ p) (hL₁ : DifferentiableAt ℂ L₁ p)
    (hf₀ : DifferentiableAt ℂ f₀ p) (hf₁ : DifferentiableAt ℂ f₁ p)
    (hg₀ : DifferentiableAt ℂ g₀ p) (hg₁ : DifferentiableAt ℂ g₁ p)
    (c₀ c₁ : ℂ) (hbr : VectorField.lieBracket ℂ L₀ L₁ p = c₀ • L₀ p + c₁ • L₁ p) :
    ∃ d₀ d₁ : ℂ,
      VectorField.lieBracket ℂ (fun q => f₀ q • L₀ q + f₁ q • L₁ q)
        (fun q => g₀ q • L₀ q + g₁ q • L₁ q) p = d₀ • L₀ p + d₁ • L₁ p := by
  let U := fun q => f₀ q • L₀ q + f₁ q • L₁ q
  let V := fun q => g₀ q • L₀ q + g₁ q • L₁ q
  have hDU : fderiv ℂ U p (V p) =
      (fderiv ℂ f₀ p (V p)) • L₀ p + f₀ p • fderiv ℂ L₀ p (V p) +
      ((fderiv ℂ f₁ p (V p)) • L₁ p + f₁ p • fderiv ℂ L₁ p (V p)) := by
    have h1 := (hf₀.hasFDerivAt.smul hL₀.hasFDerivAt).add (hf₁.hasFDerivAt.smul hL₁.hasFDerivAt)
    have h2 := congrArg (fun T : W →L[ℂ] W => T (V p)) h1.fderiv
    simp only [clm_add_apply, ContinuousLinearMap.smulRight_apply, clm_smul_apply] at h2
    exact h2.trans (by abel)
  have hDV : fderiv ℂ V p (U p) =
      (fderiv ℂ g₀ p (U p)) • L₀ p + g₀ p • fderiv ℂ L₀ p (U p) +
      ((fderiv ℂ g₁ p (U p)) • L₁ p + g₁ p • fderiv ℂ L₁ p (U p)) := by
    have h1 := (hg₀.hasFDerivAt.smul hL₀.hasFDerivAt).add (hg₁.hasFDerivAt.smul hL₁.hasFDerivAt)
    have h2 := congrArg (fun T : W →L[ℂ] W => T (U p)) h1.fderiv
    simp only [clm_add_apply, ContinuousLinearMap.smulRight_apply, clm_smul_apply] at h2
    exact h2.trans (by abel)
  have hLin0 : fderiv ℂ L₀ p (V p) = g₀ p • fderiv ℂ L₀ p (L₀ p) + g₁ p • fderiv ℂ L₀ p (L₁ p) := by
    simp [V, map_add, map_smul]
  have hLin1 : fderiv ℂ L₁ p (V p) = g₀ p • fderiv ℂ L₁ p (L₀ p) + g₁ p • fderiv ℂ L₁ p (L₁ p) := by
    simp [V, map_add, map_smul]
  have hLin0' : fderiv ℂ L₀ p (U p) = f₀ p • fderiv ℂ L₀ p (L₀ p) + f₁ p • fderiv ℂ L₀ p (L₁ p) := by
    simp [U, map_add, map_smul]
  have hLin1' : fderiv ℂ L₁ p (U p) = f₀ p • fderiv ℂ L₁ p (L₀ p) + f₁ p • fderiv ℂ L₁ p (L₁ p) := by
    simp [U, map_add, map_smul]
  refine ⟨fderiv ℂ g₀ p (U p) - fderiv ℂ f₀ p (V p) + (f₀ p * g₁ p - f₁ p * g₀ p) * c₀,
    fderiv ℂ g₁ p (U p) - fderiv ℂ f₁ p (V p) + (f₀ p * g₁ p - f₁ p * g₀ p) * c₁, ?_⟩
  change fderiv ℂ V p (U p) - fderiv ℂ U p (V p) = _
  rw [hDV, hDU, hLin0, hLin1, hLin0', hLin1']
  have hbr' : fderiv ℂ L₁ p (L₀ p) - fderiv ℂ L₀ p (L₁ p) = c₀ • L₀ p + c₁ • L₁ p := hbr
  calc
    (fderiv ℂ g₀ p (U p) • L₀ p +
        g₀ p • (f₀ p • fderiv ℂ L₀ p (L₀ p) + f₁ p • fderiv ℂ L₀ p (L₁ p)) +
      (fderiv ℂ g₁ p (U p) • L₁ p +
        g₁ p • (f₀ p • fderiv ℂ L₁ p (L₀ p) + f₁ p • fderiv ℂ L₁ p (L₁ p)))) -
      (fderiv ℂ f₀ p (V p) • L₀ p +
        f₀ p • (g₀ p • fderiv ℂ L₀ p (L₀ p) + g₁ p • fderiv ℂ L₀ p (L₁ p)) +
      (fderiv ℂ f₁ p (V p) • L₁ p +
        f₁ p • (g₀ p • fderiv ℂ L₁ p (L₀ p) + g₁ p • fderiv ℂ L₁ p (L₁ p))))
      = (fderiv ℂ g₀ p (U p) - fderiv ℂ f₀ p (V p)) • L₀ p +
        (fderiv ℂ g₁ p (U p) - fderiv ℂ f₁ p (V p)) • L₁ p +
        (f₀ p * g₁ p - f₁ p * g₀ p) • (fderiv ℂ L₁ p (L₀ p) - fderiv ℂ L₀ p (L₁ p)) := by
      module
    _ = _ := by
      rw [hbr']
      module

private theorem alphaFieldNorm_commute (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (R₀ : ℝ) (hR₀ρ : R₀ ≤ ρ)
    (hdetAll : ∀ (a : Bool) (q : Point × ℂ), q.1 ∈ ball (0 : Point) R₀ → q.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a q).det ≠ 0)
    (a : Bool) (p : Point × ℂ) (hp1 : p.1 ∈ ball (0 : Point) R₀) (hp2 : p.2 ∈ ball (0 : ℂ) 4) :
    VectorField.lieBracket ℂ (alphaFieldNorm g E a 0) (alphaFieldNorm g E a 1) p = 0 := by
  have hx : p.1 ∈ ball (0 : Point) ρ := Metric.ball_subset_ball hR₀ρ hp1
  have hEA := (hE.2 p.1 hx).1
  have hdet := hdetAll a p hp1 hp2
  obtain ⟨c₀, c₁, hbr⟩ := lieBracket_alphaField_span Λ g ρ E hg hE hW p.1 hx a p.2
  have hE0_eq : alphaFieldNorm g E a 0 = fun q =>
      ((alphaFreeMinor E a q)⁻¹ 0 0) • alphaField g E a 0 q +
      ((alphaFreeMinor E a q)⁻¹ 1 0) • alphaField g E a 1 q := by
    funext q; simp [alphaFieldNorm, Fin.sum_univ_two]
  have hE1_eq : alphaFieldNorm g E a 1 = fun q =>
      ((alphaFreeMinor E a q)⁻¹ 0 1) • alphaField g E a 0 q +
      ((alphaFreeMinor E a q)⁻¹ 1 1) • alphaField g E a 1 q := by
    funext q; simp [alphaFieldNorm, Fin.sum_univ_two]
  obtain ⟨d₀, d₁, hd⟩ := lieBracket_linear_comb (alphaField g E a 0) (alphaField g E a 1)
    (fun q => (alphaFreeMinor E a q)⁻¹ 0 0) (fun q => (alphaFreeMinor E a q)⁻¹ 1 0)
    (fun q => (alphaFreeMinor E a q)⁻¹ 0 1) (fun q => (alphaFreeMinor E a q)⁻¹ 1 1) p
    (analyticAt_alphaField Λ g ρ E hg hE a 0 p hx).differentiableAt
    (analyticAt_alphaField Λ g ρ E hg hE a 1 p hx).differentiableAt
    (analyticAt_freeMinor_inv E a p hEA hdet 0 0).differentiableAt
    (analyticAt_freeMinor_inv E a p hEA hdet 1 0).differentiableAt
    (analyticAt_freeMinor_inv E a p hEA hdet 0 1).differentiableAt
    (analyticAt_freeMinor_inv E a p hEA hdet 1 1).differentiableAt
    c₀ c₁ hbr
  rw [← hE0_eq, ← hE1_eq] at hd
  let projFree : Point × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun B =>
      (ContinuousLinearMap.proj (if a then (B, 0) else (B, 1)) : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ Point ℂ)
  have hproj_eq (w : Point × ℂ) : projFree w = alphaFree a w.1 := by
    funext B; cases a <;> rfl
  have hConst (A : SpinIndex) :
      (fun q : Point × ℂ => projFree (alphaFieldNorm g E a A q)) =ᶠ[𝓝 p]
        (fun _ => (Pi.single A (1 : ℂ) : Fin 2 → ℂ)) := by
    have hOpen : IsOpen (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) := isOpen_ball.prod isOpen_ball
    filter_upwards [hOpen.mem_nhds ⟨hp1, hp2⟩] with q hq
    rw [hproj_eq, alphaFieldNorm_free g E a q (hdetAll a q hq.1 hq.2) A]
  have hDiffNorm (A : SpinIndex) : DifferentiableAt ℂ (alphaFieldNorm g E a A) p := by
    unfold alphaFieldNorm
    exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun C _ =>
      ((analyticAt_freeMinor_inv E a p hEA hdet C A).differentiableAt.hasFDerivAt.smul
        (analyticAt_alphaField Λ g ρ E hg hE a C p hx).differentiableAt.hasFDerivAt))).differentiableAt
  have hFreeZero (A : SpinIndex) (w : Point × ℂ) :
      projFree (fderiv ℂ (alphaFieldNorm g E a A) p w) = 0 := by
    have hcomp := projFree.hasFDerivAt.comp p (hDiffNorm A).hasFDerivAt
    have hzero := ((hConst A).fderiv (𝕜 := ℂ)).self_of_nhds
    rw [(hasFDerivAt_const (Pi.single A (1 : ℂ) : Fin 2 → ℂ) p).fderiv] at hzero
    exact congrArg (fun L : Point × ℂ →L[ℂ] (Fin 2 → ℂ) => L w) (hcomp.fderiv.symm.trans hzero)
  have hBrFree : projFree (VectorField.lieBracket ℂ (alphaFieldNorm g E a 0)
      (alphaFieldNorm g E a 1) p) = 0 := by
    change projFree (fderiv ℂ (alphaFieldNorm g E a 1) p (alphaFieldNorm g E a 0 p) -
      fderiv ℂ (alphaFieldNorm g E a 0) p (alphaFieldNorm g E a 1 p)) = 0
    rw [map_sub, hFreeZero 1, hFreeZero 0, sub_self]
  rw [hd, map_add, map_smul, map_smul, hproj_eq, hproj_eq] at hBrFree
  have hMat : (alphaFreeMinor E a p).mulVec ![d₀, d₁] = 0 := by
    funext B
    have hB := congrFun hBrFree B
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hB ⊢
    change alphaFree a (alphaField g E a 0 p).1 B * d₀ +
      alphaFree a (alphaField g E a 1 p).1 B * d₁ = 0
    linear_combination hB
  have hInvL : (alphaFreeMinor E a p)⁻¹ * alphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hd01 : ![d₀, d₁] = (0 : SpinIndex → ℂ) := by
    have := congrArg (alphaFreeMinor E a p)⁻¹.mulVec hMat
    rw [Matrix.mulVec_mulVec, hInvL, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hd0 : d₀ = 0 := congrFun hd01 0
  have hd1 : d₁ = 0 := congrFun hd01 1
  rw [hd, hd0, hd1, zero_smul, zero_smul, add_zero]

private theorem alphaRelConn_closed (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (hW : ∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0)
    (R₀ : ℝ) (hR₀ρ : R₀ ≤ ρ)
    (hdetAll : ∀ (a : Bool) (q : Point × ℂ), q.1 ∈ ball (0 : Point) R₀ → q.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a q).det ≠ 0)
    (a : Bool) (p : Point × ℂ) (hp1 : p.1 ∈ ball (0 : Point) R₀) (hp2 : p.2 ∈ ball (0 : ℂ) 4) :
    fderiv ℂ (alphaRelConn g E a 1) p (alphaFieldNorm g E a 0 p) =
      fderiv ℂ (alphaRelConn g E a 0) p (alphaFieldNorm g E a 1 p) := by
  have hx : p.1 ∈ ball (0 : Point) ρ := Metric.ball_subset_ball hR₀ρ hp1
  have hOpen : IsOpen (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) := isOpen_ball.prod isOpen_ball
  let E₀ := alphaFieldNorm g E a 0
  let E₁ := alphaFieldNorm g E a 1
  let B₀ := fun q : Point × ℂ => primedSpinConnDir g E q.1 (E₀ q).1
  let B₁ := fun q : Point × ℂ => primedSpinConnDir g E q.1 (E₁ q).1
  let π := fun q : Point × ℂ => alphaPiUp a q.2
  have hAnE (A : SpinIndex) (q : Point × ℂ) (hq : q ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) :
      AnalyticAt ℂ (alphaFieldNorm g E a A) q := by
    have hqx : q.1 ∈ ball (0 : Point) ρ := Metric.ball_subset_ball hR₀ρ hq.1
    unfold alphaFieldNorm
    apply Finset.analyticAt_fun_sum; intro C _
    exact (analyticAt_freeMinor_inv E a q (hE.2 q.1 hqx).1 (hdetAll a q hq.1 hq.2) C A).smul
      (analyticAt_alphaField Λ g ρ E hg hE a C q hqx)
  have hAnPi (A' : SpinIndex) : AnalyticAt ℂ (fun q : Point × ℂ => π q A') p :=
    analyticAt_alphaPiUp a A' p
  have hAnB (A : SpinIndex) (i j : SpinIndex) :
      AnalyticAt ℂ (fun q : Point × ℂ => primedSpinConnDir g E q.1 (alphaFieldNorm g E a A q).1 i j) p := by
    simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.analyticAt_fun_sum; intro m _
    have hv : AnalyticAt ℂ (fun q : Point × ℂ => (alphaFieldNorm g E a A q).1 m) p :=
      (((ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt _).comp (hAnE A p ⟨hp1, hp2⟩)
    have hbm : AnalyticAt ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 m i j) p :=
      (analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx m i j).comp analyticAt_fst
    exact hv.fun_mul hbm
  have hAnRel (A : SpinIndex) : AnalyticAt ℂ (alphaRelConn g E a A) p := by
    unfold alphaRelConn alphaLineAlpha
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hAnB A 1 1).fun_sub ((hAnB A 1 0).fun_mul analyticAt_snd)
    · simp only [↓reduceIte]
      exact (hAnB A 0 0).fun_sub ((hAnB A 0 1).fun_mul analyticAt_snd)
  have hDpi_eq (A : SpinIndex) (A' : SpinIndex) :
      (fun q : Point × ℂ => alphaPiSlope a A' * (alphaFieldNorm g E a A q).2 +
          ((primedSpinConnDir g E q.1 (alphaFieldNorm g E a A q).1).mulVec (π q)) A') =ᶠ[𝓝 p]
      (fun q : Point × ℂ => alphaRelConn g E a A q * π q A') := by
    filter_upwards [hOpen.mem_nhds ⟨hp1, hp2⟩] with q _
    have hHoriz : alphaThetaForm g E a q (alphaFieldNorm g E a A q) = 0 := by
      unfold alphaFieldNorm alphaField
      rw [Fin.sum_univ_two, alphaThetaForm_add, alphaThetaForm_smul, alphaThetaForm_smul,
        alphaThetaForm_horizLift, alphaThetaForm_horizLift]
      ring
    have hq2 : (alphaFieldNorm g E a A q).2 = (if a then -1 else 1) *
        alphaSpinQuad (primedSpinConnDir g E q.1 (alphaFieldNorm g E a A q).1) a q.2 := by
      unfold alphaThetaForm at hHoriz
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte] at hHoriz ⊢; linear_combination -hHoriz
      · simp only [↓reduceIte] at hHoriz ⊢; linear_combination hHoriz
    rw [hq2, mul_comm (alphaPiSlope a A')]
    exact alphaPiUp_horiz_cov (primedSpinConnDir g E q.1 (alphaFieldNorm g E a A q).1) a q.2 A'
  have hPiDeriv (A' : SpinIndex) (w : Point × ℂ) :
      fderiv ℂ (fun z : Point × ℂ => π z A') p w = alphaPiSlope a A' * w.2 := by
    rw [(alphaPiUp_hasFDerivAt a A' p).fderiv]
    simp [clm_snd_apply]
  have hDiffId (A B : SpinIndex) (A' : SpinIndex) :
      alphaPiSlope a A' * (fderiv ℂ (alphaFieldNorm g E a B) p (alphaFieldNorm g E a A p)).2 +
        ∑ C' : SpinIndex,
          (fderiv ℂ (fun q => primedSpinConnDir g E q.1 (alphaFieldNorm g E a B q).1 A' C') p
              (alphaFieldNorm g E a A p) * π p C' +
            primedSpinConnDir g E p.1 (alphaFieldNorm g E a B p).1 A' C' *
              (alphaPiSlope a C' * (alphaFieldNorm g E a A p).2)) =
      fderiv ℂ (alphaRelConn g E a B) p (alphaFieldNorm g E a A p) * π p A' +
        alphaRelConn g E a B p * (alphaPiSlope a A' * (alphaFieldNorm g E a A p).2) := by
    have hL1 : HasFDerivAt (fun q : Point × ℂ => alphaPiSlope a A' * (alphaFieldNorm g E a B q).2)
        (alphaPiSlope a A' •
          ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ (alphaFieldNorm g E a B) p))) p :=
      ((ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp p
        (hAnE B p ⟨hp1, hp2⟩).differentiableAt.hasFDerivAt).const_mul (alphaPiSlope a A')
    have hL2 : HasFDerivAt
        (fun q => ((primedSpinConnDir g E q.1 (alphaFieldNorm g E a B q).1).mulVec (π q)) A')
        (∑ C' : SpinIndex,
          ((primedSpinConnDir g E p.1 (alphaFieldNorm g E a B p).1 A' C') •
              fderiv ℂ (fun z => π z C') p +
            (π p C') • fderiv ℂ (fun q => primedSpinConnDir g E q.1 (alphaFieldNorm g E a B q).1 A' C') p)) p := by
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun C' _ =>
        ((hAnB B A' C').differentiableAt.hasFDerivAt.fun_mul (hAnPi C').differentiableAt.hasFDerivAt))
      simpa only [Matrix.mulVec, dotProduct] using hsum
    have hR : HasFDerivAt (fun q => alphaRelConn g E a B q * π q A')
        ((alphaRelConn g E a B p) • fderiv ℂ (fun z => π z A') p +
          (π p A') • fderiv ℂ (alphaRelConn g E a B) p) p :=
      (hAnRel B).differentiableAt.hasFDerivAt.fun_mul (hAnPi A').differentiableAt.hasFDerivAt
    have hLHS := hL1.fun_add hL2
    have heq := ((hDpi_eq B A').fderiv (𝕜 := ℂ)).self_of_nhds
    rw [hLHS.fderiv, hR.fderiv] at heq
    have hv := congrArg (fun L : Point × ℂ →L[ℂ] ℂ => L (alphaFieldNorm g E a A p)) heq
    simp only [clm_add_apply, sum_apply, clm_smul_apply, ContinuousLinearMap.comp_apply,
      clm_snd_apply, smul_eq_mul, hPiDeriv] at hv
    convert hv using 1
    · congr 1
      apply Finset.sum_congr rfl; intro C' _; ring
    · ring
  have hBdiff (A B : SpinIndex) (A' C' : SpinIndex) :
      fderiv ℂ (fun q => primedSpinConnDir g E q.1 (alphaFieldNorm g E a B q).1 A' C') p
          (alphaFieldNorm g E a A p) =
        (∑ m : Index, ∑ n : Index, (alphaFieldNorm g E a A p).1 m *
          (alphaFieldNorm g E a B p).1 n *
          coordPartial m (fun y => primedSpinConn g E y n A' C') p.1) +
        ∑ n : Index, (fderiv ℂ (alphaFieldNorm g E a B) p (alphaFieldNorm g E a A p)).1 n *
          primedSpinConn g E p.1 n A' C' := by
    have hsum : HasFDerivAt
        (fun q : Point × ℂ => ∑ n : Index, (alphaFieldNorm g E a B q).1 n *
          primedSpinConn g E q.1 n A' C')
        (∑ n : Index,
          (((alphaFieldNorm g E a B p).1 n) •
            fderiv ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 n A' C') p +
           (primedSpinConn g E p.1 n A' C') •
            (((ContinuousLinearMap.proj n : Point →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ Point ℂ)).comp (fderiv ℂ (alphaFieldNorm g E a B) p)))) p :=
      HasFDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
        ((((ContinuousLinearMap.proj n : Point →L[ℂ] ℂ).comp
            (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp p
              (hAnE B p ⟨hp1, hp2⟩).differentiableAt.hasFDerivAt).fun_mul
          ((analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx n A' C').comp
            analyticAt_fst).differentiableAt.hasFDerivAt))
    have hv := congrArg (fun L : Point × ℂ →L[ℂ] ℂ => L (alphaFieldNorm g E a A p)) hsum.fderiv
    simp only [sum_apply, clm_add_apply, clm_smul_apply, ContinuousLinearMap.comp_apply,
      clm_fst_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hv
    have hfdB (n : Index) :
        fderiv ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 n A' C') p
            (alphaFieldNorm g E a A p) =
          ∑ m : Index, (alphaFieldNorm g E a A p).1 m *
            coordPartial m (fun y => primedSpinConn g E y n A' C') p.1 := by
      have hAn : AnalyticAt ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 n A' C') p :=
        (analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx n A' C').comp analyticAt_fst
      rw [fderiv_prod_scalar _ p _ hAn.differentiableAt]
      simp [deriv_const]
    have hEqFun : (fun q : Point × ℂ => primedSpinConnDir g E q.1 (alphaFieldNorm g E a B q).1 A' C') =
        fun q => ∑ n : Index, (alphaFieldNorm g E a B q).1 n * primedSpinConn g E q.1 n A' C' := by
      funext q
      simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hEqFun, hv]
    simp_rw [hfdB, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _; ring
    · apply Finset.sum_congr rfl; intro n _; ring
  have hCurv0 : (primedCurvature g E p.1 (E₀ p).1 (E₁ p).1).mulVec (π p) = 0 := by
    have hE0_sum : (E₀ p).1 =
        (alphaFreeMinor E a p)⁻¹ 0 0 • alphaSpaceVec E a 0 p +
        (alphaFreeMinor E a p)⁻¹ 1 0 • alphaSpaceVec E a 1 p := by
      simp [E₀, alphaFieldNorm, Fin.sum_univ_two, alphaField, alphaHorizLift]
    have hE1_sum : (E₁ p).1 =
        (alphaFreeMinor E a p)⁻¹ 0 1 • alphaSpaceVec E a 0 p +
        (alphaFreeMinor E a p)⁻¹ 1 1 • alphaSpaceVec E a 1 p := by
      simp [E₁, alphaFieldNorm, Fin.sum_univ_two, alphaField, alphaHorizLift]
    have hSkew (u v : Point) :
        primedCurvature g E p.1 u v = -primedCurvature g E p.1 v u := by
      ext i j
      simp only [primedCurvature, primedCurvCoord, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    have hSelf (u : Point) : primedCurvature g E p.1 u u = 0 := by
      have h := hSkew u u
      ext i j
      have hij := congrArg (fun M : SpinMatrix => M i j) h
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linear_combination (1 / 2 : ℂ) * hij
    have hBil : primedCurvature g E p.1 (E₀ p).1 (E₁ p).1 =
        ((alphaFreeMinor E a p)⁻¹ 0 0 * (alphaFreeMinor E a p)⁻¹ 1 1 -
          (alphaFreeMinor E a p)⁻¹ 1 0 * (alphaFreeMinor E a p)⁻¹ 0 1) •
          primedCurvature g E p.1 (alphaSpaceVec E a 0 p) (alphaSpaceVec E a 1 p) := by
      rw [hE0_sum, hE1_sum]
      have hL : primedCurvature g E p.1
          ((alphaFreeMinor E a p)⁻¹ 0 0 • alphaSpaceVec E a 0 p +
            (alphaFreeMinor E a p)⁻¹ 1 0 • alphaSpaceVec E a 1 p)
          ((alphaFreeMinor E a p)⁻¹ 0 1 • alphaSpaceVec E a 0 p +
            (alphaFreeMinor E a p)⁻¹ 1 1 • alphaSpaceVec E a 1 p) =
          ∑ k : Fin 2, ((alphaFreeMinor E a p)⁻¹ k 0) •
            primedCurvature g E p.1 (alphaSpaceVec E a k p)
              (∑ l : Fin 2, ((alphaFreeMinor E a p)⁻¹ l 1) • alphaSpaceVec E a l p) := by
        simpa [Fin.sum_univ_two] using primedCurvature_bilinear_left g E p.1 Finset.univ
          (fun k : Fin 2 => (alphaFreeMinor E a p)⁻¹ k 0)
          (fun k : Fin 2 => alphaSpaceVec E a k p)
          (∑ l : Fin 2, ((alphaFreeMinor E a p)⁻¹ l 1) • alphaSpaceVec E a l p)
      rw [hL]
      simp_rw [primedCurvature_bilinear_right, Fin.sum_univ_two, hSelf, smul_zero, zero_add,
        add_zero, hSkew (alphaSpaceVec E a 1 p) (alphaSpaceVec E a 0 p)]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    rw [hBil, Matrix.smul_mulVec, primedCurvature_alpha_mulVec_zero Λ g ρ E hg hE hW p.1 hx a p.2,
      smul_zero]
  have hMain (A' : SpinIndex) :
      (fderiv ℂ (alphaRelConn g E a 1) p (E₀ p) -
        fderiv ℂ (alphaRelConn g E a 0) p (E₁ p)) * π p A' = 0 := by
    have h01 := hDiffId 0 1 A'
    have h10 := hDiffId 1 0 A'
    have hD0 (C' : SpinIndex) := (hDpi_eq 0 C').self_of_nhds
    have hD1 (C' : SpinIndex) := (hDpi_eq 1 C').self_of_nhds
    have hB01 (C' : SpinIndex) := hBdiff 0 1 A' C'
    have hB10 (C' : SpinIndex) := hBdiff 1 0 A' C'
    have hbr := sub_eq_zero.mp (alphaFieldNorm_commute Λ g ρ E hg hE hW R₀ hR₀ρ hdetAll a p hp1 hp2)
    have hbr1 : (fderiv ℂ E₁ p (E₀ p)).1 = (fderiv ℂ E₀ p (E₁ p)).1 := congrArg Prod.fst hbr
    have hbr2 : (fderiv ℂ E₁ p (E₀ p)).2 = (fderiv ℂ E₀ p (E₁ p)).2 := congrArg Prod.snd hbr
    have hPiComm : alphaPiSlope a A' * (fderiv ℂ E₁ p (E₀ p)).2 -
        alphaPiSlope a A' * (fderiv ℂ E₀ p (E₁ p)).2 = 0 := by rw [hbr2, sub_self]
    have hfd0 (C' : SpinIndex) :
        alphaPiSlope a C' * (E₀ p).2 =
          alphaRelConn g E a 0 p * π p C' - ∑ D' : SpinIndex, B₀ p C' D' * π p D' := by
      have h := hD0 C'
      simp only [Matrix.mulVec, dotProduct] at h
      linear_combination h
    have hfd1 (C' : SpinIndex) :
        alphaPiSlope a C' * (E₁ p).2 =
          alphaRelConn g E a 1 p * π p C' - ∑ D' : SpinIndex, B₁ p C' D' * π p D' := by
      have h := hD1 C'
      simp only [Matrix.mulVec, dotProduct] at h
      linear_combination h
    have hDiffSub :
        (fderiv ℂ (alphaRelConn g E a 1) p (E₀ p) -
          fderiv ℂ (alphaRelConn g E a 0) p (E₁ p)) * π p A' =
        ∑ C' : SpinIndex,
          ((∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            (coordPartial m (fun y => primedSpinConn g E y n A' C') p.1 -
             coordPartial n (fun y => primedSpinConn g E y m A' C') p.1)) +
           ∑ D' : SpinIndex, (B₀ p A' D' * B₁ p D' C' - B₁ p A' D' * B₀ p D' C')) * π p C' := by
      have hBsub (C' : SpinIndex) :
          fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₁ q).1 A' C') p (E₀ p) -
            fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₀ q).1 A' C') p (E₁ p) =
          ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            (coordPartial m (fun y => primedSpinConn g E y n A' C') p.1 -
             coordPartial n (fun y => primedSpinConn g E y m A' C') p.1) := by
        rw [hB01 C', hB10 C', hbr1]
        have hswap : (∑ m : Index, ∑ n : Index, (E₁ p).1 m * (E₀ p).1 n *
            coordPartial m (fun y => primedSpinConn g E y n A' C') p.1) =
          ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            coordPartial n (fun y => primedSpinConn g E y m A' C') p.1 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro n _; ring
        rw [add_sub_add_right_eq_sub, hswap, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro m _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro n _; ring
      have hCommPi :
          (∑ C' : SpinIndex, B₁ p A' C' * (alphaPiSlope a C' * (E₀ p).2)) -
          (∑ C' : SpinIndex, B₀ p A' C' * (alphaPiSlope a C' * (E₁ p).2)) =
          (alphaRelConn g E a 0 p * ∑ C' : SpinIndex, B₁ p A' C' * π p C' -
           alphaRelConn g E a 1 p * ∑ C' : SpinIndex, B₀ p A' C' * π p C') +
          ∑ C' : SpinIndex, (∑ D' : SpinIndex, (B₀ p A' D' * B₁ p D' C' - B₁ p A' D' * B₀ p D' C')) *
            π p C' := by
        conv_lhs => simp only [hfd0, hfd1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have h1 : (∑ C' : SpinIndex, B₁ p A' C' * (alphaRelConn g E a 0 p * π p C')) =
            alphaRelConn g E a 0 p * ∑ C' : SpinIndex, B₁ p A' C' * π p C' := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro C' _; ring
        have h2 : (∑ C' : SpinIndex, B₀ p A' C' * (alphaRelConn g E a 1 p * π p C')) =
            alphaRelConn g E a 1 p * ∑ C' : SpinIndex, B₀ p A' C' * π p C' := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro C' _; ring
        have h3 : (∑ C' : SpinIndex, ∑ D' : SpinIndex, B₀ p A' C' * (B₁ p C' D' * π p D')) -
            (∑ C' : SpinIndex, ∑ D' : SpinIndex, B₁ p A' C' * (B₀ p C' D' * π p D')) =
            ∑ C' : SpinIndex, (∑ D' : SpinIndex,
              (B₀ p A' D' * B₁ p D' C' - B₁ p A' D' * B₀ p D' C')) * π p C' := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro C' _
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro D' _; ring
        rw [h1, h2]
        linear_combination h3
      have hRsub :
          alphaRelConn g E a 1 p * (alphaPiSlope a A' * (E₀ p).2) -
            alphaRelConn g E a 0 p * (alphaPiSlope a A' * (E₁ p).2) =
          alphaRelConn g E a 0 p * ∑ C' : SpinIndex, B₁ p A' C' * π p C' -
            alphaRelConn g E a 1 p * ∑ C' : SpinIndex, B₀ p A' C' * π p C' := by
        rw [hfd0 A', hfd1 A']; ring
      have h01' :
          alphaPiSlope a A' * (fderiv ℂ E₁ p (E₀ p)).2 +
          (∑ C' : SpinIndex, fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₁ q).1 A' C') p (E₀ p) * π p C') +
          (∑ C' : SpinIndex, B₁ p A' C' * (alphaPiSlope a C' * (E₀ p).2)) =
          fderiv ℂ (alphaRelConn g E a 1) p (E₀ p) * π p A' +
          alphaRelConn g E a 1 p * (alphaPiSlope a A' * (E₀ p).2) := by
        simpa only [Finset.sum_add_distrib, add_assoc] using h01
      have h10' :
          alphaPiSlope a A' * (fderiv ℂ E₀ p (E₁ p)).2 +
          (∑ C' : SpinIndex, fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₀ q).1 A' C') p (E₁ p) * π p C') +
          (∑ C' : SpinIndex, B₀ p A' C' * (alphaPiSlope a C' * (E₁ p).2)) =
          fderiv ℂ (alphaRelConn g E a 0) p (E₁ p) * π p A' +
          alphaRelConn g E a 0 p * (alphaPiSlope a A' * (E₁ p).2) := by
        simpa only [Finset.sum_add_distrib, add_assoc] using h10
      have hBsum :
          (∑ C' : SpinIndex, fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₁ q).1 A' C') p (E₀ p) * π p C') -
          (∑ C' : SpinIndex, fderiv ℂ (fun q => primedSpinConnDir g E q.1 (E₀ q).1 A' C') p (E₁ p) * π p C') =
          ∑ C' : SpinIndex, (∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            (coordPartial m (fun y => primedSpinConn g E y n A' C') p.1 -
             coordPartial n (fun y => primedSpinConn g E y m A' C') p.1)) * π p C' := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro C' _
        rw [← sub_mul, hBsub C']
      simp_rw [add_mul, Finset.sum_add_distrib]
      linear_combination -(h01' - h10') + hPiComm + hBsum + hCommPi - hRsub
    have hCurvEntry (C' : SpinIndex) :
        (∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            (coordPartial m (fun y => primedSpinConn g E y n A' C') p.1 -
             coordPartial n (fun y => primedSpinConn g E y m A' C') p.1)) +
          ∑ D' : SpinIndex, (B₀ p A' D' * B₁ p D' C' - B₁ p A' D' * B₀ p D' C') =
        primedCurvature g E p.1 (E₀ p).1 (E₁ p).1 A' C' := by
      have hmulA :
          (∑ D' : SpinIndex, B₀ p A' D' * B₁ p D' C') =
          ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            ∑ D' : SpinIndex, primedSpinConn g E p.1 m A' D' * primedSpinConn g E p.1 n D' C' := by
        calc
          (∑ D' : SpinIndex, B₀ p A' D' * B₁ p D' C')
            = ∑ D' : SpinIndex, ∑ m : Index, ∑ n : Index,
                (E₀ p).1 m * (E₁ p).1 n *
                  (primedSpinConn g E p.1 m A' D' * primedSpinConn g E p.1 n D' C') := by
              apply Finset.sum_congr rfl; intro D' _
              simp only [B₀, B₁, primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n _; ring
          _ = ∑ m : Index, ∑ n : Index, ∑ D' : SpinIndex,
                (E₀ p).1 m * (E₁ p).1 n *
                  (primedSpinConn g E p.1 m A' D' * primedSpinConn g E p.1 n D' C') :=
              sum3_cycle1 _
          _ = ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
                ∑ D' : SpinIndex, primedSpinConn g E p.1 m A' D' * primedSpinConn g E p.1 n D' C' := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
      have hmulB :
          (∑ D' : SpinIndex, B₁ p A' D' * B₀ p D' C') =
          ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
            ∑ D' : SpinIndex, primedSpinConn g E p.1 n A' D' * primedSpinConn g E p.1 m D' C' := by
        calc
          (∑ D' : SpinIndex, B₁ p A' D' * B₀ p D' C')
            = ∑ D' : SpinIndex, ∑ n : Index, ∑ m : Index,
                (E₀ p).1 m * (E₁ p).1 n *
                  (primedSpinConn g E p.1 n A' D' * primedSpinConn g E p.1 m D' C') := by
              apply Finset.sum_congr rfl; intro D' _
              simp only [B₀, B₁, primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro n _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro m _; ring
          _ = ∑ n : Index, ∑ m : Index, ∑ D' : SpinIndex,
                (E₀ p).1 m * (E₁ p).1 n *
                  (primedSpinConn g E p.1 n A' D' * primedSpinConn g E p.1 m D' C') :=
              sum3_cycle1 _
          _ = ∑ m : Index, ∑ n : Index, ∑ D' : SpinIndex,
                (E₀ p).1 m * (E₁ p).1 n *
                  (primedSpinConn g E p.1 n A' D' * primedSpinConn g E p.1 m D' C') :=
              Finset.sum_comm
          _ = ∑ m : Index, ∑ n : Index, (E₀ p).1 m * (E₁ p).1 n *
                ∑ D' : SpinIndex, primedSpinConn g E p.1 n A' D' * primedSpinConn g E p.1 m D' C' := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, hmulA, hmulB]
      simp only [primedCurvature, primedCurvCoord, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
      conv_lhs => simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _
      ring
    rw [hDiffSub]
    have hCurvA' := congrFun hCurv0 A'
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hCurvA'
    rw [← hCurvA']
    apply Finset.sum_congr rfl; intro C' _
    rw [hCurvEntry C']
  cases a
  · have h1 := hMain 1
    simp only [π, alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte, mul_one] at h1
    exact sub_eq_zero.mp h1
  · have h0 := hMain 0
    simp only [π, alphaPiUp_eq, ↓reduceIte, mul_neg, mul_one, neg_eq_zero] at h0
    exact sub_eq_zero.mp h0

/-! ### Main Theorem -/

/-- Complete proof of Block AQ (`T_7_2_alpha_integrable`). -/
theorem S_7_2_alpha_integrable_v1 : T_7_2_alpha_integrable := by
  intro Λ g ρ E hg hE hW
  refine ⟨fun x hx m => ⟨frameConn_analytic Λ g ρ E hg hE x hx m,
      frameConn_etaSkew Λ g ρ E hg hE x hx m⟩,
    fun m => frameConn_zero Λ g ρ E hg hE m,
    fun x hx a ζ A v => primedCurvature_quad_zero Λ g ρ E hg hE hW x hx a ζ A v,
    fun x hx a ζ => primedCurvature_alpha_mulVec_zero Λ g ρ E hg hE hW x hx a ζ,
    fun x hx a ζ => lieBracket_alphaField_span Λ g ρ E hg hE hW x hx a ζ, ?_⟩
  have h0mem : (0 : Point) ∈ ball (0 : Point) ρ := Metric.mem_ball_self hg.1
  obtain ⟨R₀, hR₀pos, hR₀ρ, hdetAll⟩ :=
    exists_freeMinor_radius ρ hg.1 E hE.1 (fun i j => ((hE.2 0 h0mem).1 i j).continuousAt)
  refine ⟨R₀, hR₀pos, hR₀ρ, ?_⟩
  intro a p hp1 hp2
  have hx : p.1 ∈ ball (0 : Point) ρ := Metric.ball_subset_ball hR₀ρ hp1
  have hdet := hdetAll a p hp1 hp2
  have hAnNorm (A : SpinIndex) : AnalyticAt ℂ (alphaFieldNorm g E a A) p := by
    unfold alphaFieldNorm
    apply Finset.analyticAt_fun_sum; intro C _
    exact (analyticAt_freeMinor_inv E a p (hE.2 p.1 hx).1 hdet C A).smul
      (analyticAt_alphaField Λ g ρ E hg hE a C p hx)
  refine ⟨hdet, fun A => ⟨hAnNorm A, alphaFieldNorm_free g E a p hdet A, ?_⟩,
    alphaFieldNorm_commute Λ g ρ E hg hE hW R₀ hR₀ρ hdetAll a p hp1 hp2, ?_,
    alphaRelConn_closed Λ g ρ E hg hE hW R₀ hR₀ρ hdetAll a p hp1 hp2⟩
  · unfold alphaFieldNorm alphaField
    rw [Fin.sum_univ_two, alphaThetaForm_add, alphaThetaForm_smul, alphaThetaForm_smul,
      alphaThetaForm_horizLift, alphaThetaForm_horizLift]
    ring
  · intro A
    have hAnB (i j : SpinIndex) :
        AnalyticAt ℂ (fun q : Point × ℂ =>
          primedSpinConnDir g E q.1 (alphaFieldNorm g E a A q).1 i j) p := by
      simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.analyticAt_fun_sum; intro m _
      have hv : AnalyticAt ℂ (fun q : Point × ℂ => (alphaFieldNorm g E a A q).1 m) p :=
        (((ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt _).comp (hAnNorm A)
      have hbm : AnalyticAt ℂ (fun q : Point × ℂ => primedSpinConn g E q.1 m i j) p :=
        (analyticAt_primedSpinConn Λ g ρ E hg hE p.1 hx m i j).comp analyticAt_fst
      exact hv.fun_mul hbm
    unfold alphaRelConn alphaLineAlpha
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hAnB 1 1).fun_sub ((hAnB 1 0).fun_mul analyticAt_snd)
    · simp only [↓reduceIte]
      exact (hAnB 0 0).fun_sub ((hAnB 0 1).fun_mul analyticAt_snd)

end ProjectiveTwistorEinsteinGerms.Cards
