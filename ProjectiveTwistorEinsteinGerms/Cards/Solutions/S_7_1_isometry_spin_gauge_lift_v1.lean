module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_isometry_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Solution for `T_7_1_isometry_spin_gauge_lift`

Constructs the local analytic `SL(2, ℂ) × SL(2, ℂ)` spin-frame lift `(A, B)` of a fixed-mark
analytic isometry `χ` between orthonormal frames `E_h` and `E_g` (`pullback χ g =ᶠ[𝓝 0] h`)
via radial linear ODE transport (`T_holo_linear_ode_family`), and proves the exact gauge
transformation laws for `primedSpinConnDir`, `alphaThetaForm`, `alphaField`, and `alphaLineAlpha`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open SpinConnectionAlgebra SpinTransportProduct FullSpinGroup
open ActualNonlinearMetricPullback ActualCoordinateCalculus ActualMatrixGaugeCurvature
open ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators Matrix

/-! ### Part 1: Matrix & Spinor Algebra Helpers -/

private theorem sg_det_metric_ne_zero : (metric : Matrix Index Index ℂ).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem sg_orthonormal_det_ne_zero (g : Matrix Index Index ℂ)
    (E : Matrix Index Index ℂ) (hO : Eᵀ * g * E = metric) :
    g.det ≠ 0 ∧ E.det ≠ 0 := by
  have hd := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  refine ⟨fun hg0 => sg_det_metric_ne_zero (by rw [← hd, hg0, mul_zero, zero_mul]),
    fun hE0 => sg_det_metric_ne_zero (by rw [← hd, hE0, zero_mul, zero_mul])⟩

private theorem sg_eta_orth_inv_eq (Q : Matrix Index Index ℂ)
    (hQ : Qᵀ * metric * Q = metric) :
    Q⁻¹ = metric * Qᵀ * metric := by
  have hd : Q.det ≠ 0 := (sg_orthonormal_det_ne_zero metric Q hQ).2
  have hmul : (metric * Qᵀ * metric) * Q = 1 := by
    calc (metric * Qᵀ * metric) * Q
        = metric * (Qᵀ * metric * Q) := by simp only [Matrix.mul_assoc]
      _ = metric * metric := by rw [hQ]
      _ = 1 := FixedTangent.metric_mul_self
  calc Q⁻¹ = 1 * Q⁻¹ := (Matrix.one_mul _).symm
    _ = ((metric * Qᵀ * metric) * Q) * Q⁻¹ := by rw [hmul]
    _ = (metric * Qᵀ * metric) * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = metric * Qᵀ * metric := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]

private theorem sg_eta_orth_right (Q : Matrix Index Index ℂ)
    (hQ : Qᵀ * metric * Q = metric) :
    Q * metric * Qᵀ = metric := by
  have hd : Q.det ≠ 0 := (sg_orthonormal_det_ne_zero metric Q hQ).2
  have hinv := sg_eta_orth_inv_eq Q hQ
  have h1 : Q * (metric * Qᵀ * metric) = 1 := by
    rw [← hinv]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  calc Q * metric * Qᵀ = (Q * metric * Qᵀ) * 1 := (Matrix.mul_one _).symm
    _ = (Q * metric * Qᵀ) * (metric * metric) := by rw [FixedTangent.metric_mul_self]
    _ = (Q * (metric * Qᵀ * metric)) * metric := by simp only [Matrix.mul_assoc]
    _ = metric := by rw [h1, Matrix.one_mul]

private theorem sg_productMatrix_mul (A B C D : SpinMatrix) :
    productMatrix A B * productMatrix C D = productMatrix (A * C) (B * D) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [productMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem sg_spinMatrix_inv_eq (A : SpinMatrix) (hdet : A.det = 1) :
    A⁻¹ = Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] := by
  have hmul : Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] * A = 1 := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using hdet
    ext i j
    match i, j with
    | 0, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte]
      linear_combination hd
    | 0, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte]
      ring
    | 1, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      ring
    | 1, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte]
      linear_combination hd
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  calc A⁻¹ = 1 * A⁻¹ := (Matrix.one_mul _).symm
    _ = (Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] * A) * A⁻¹ := by rw [hmul]
    _ = Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

private theorem sg_productMatrix_inv (A B : SpinMatrix) (hA : A.det = 1) (hB : B.det = 1) :
    (productMatrix A B)⁻¹ = productMatrix A⁻¹ B⁻¹ := by
  have hAu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hBu : IsUnit B.det := by rw [hB]; exact isUnit_one
  have hR : productMatrix A B * productMatrix A⁻¹ B⁻¹ = 1 := by
    rw [sg_productMatrix_mul, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_nonsing_inv _ hBu,
      productMatrix_one]
  have hL : productMatrix A⁻¹ B⁻¹ * productMatrix A B = 1 := by
    rw [sg_productMatrix_mul, Matrix.nonsing_inv_mul _ hAu, Matrix.nonsing_inv_mul _ hBu,
      productMatrix_one]
  have hu : IsUnit (productMatrix A B).det := Matrix.isUnit_det_of_right_inverse hR
  calc (productMatrix A B)⁻¹ = 1 * (productMatrix A B)⁻¹ := (Matrix.one_mul _).symm
    _ = (productMatrix A⁻¹ B⁻¹ * productMatrix A B) * (productMatrix A B)⁻¹ := by rw [hL]
    _ = productMatrix A⁻¹ B⁻¹ * (productMatrix A B * (productMatrix A B)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = productMatrix A⁻¹ B⁻¹ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

private theorem sg_conj_tensorSum (A B α β : SpinMatrix) (hA : A.det = 1) (hB : B.det = 1) :
    productMatrix A⁻¹ B⁻¹ * tensorSum α β * productMatrix A B =
      tensorSum (A⁻¹ * α * A) (B⁻¹ * β * B) := by
  have hAu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hBu : IsUnit B.det := by rw [hB]; exact isUnit_one
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hAu
  have hBiB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBu
  ext ⟨a, a'⟩ ⟨b, b'⟩
  have h1 : ∀ p q, (A⁻¹ * A) p q = if p = q then 1 else 0 := fun p q => by
    rw [hAiA, Matrix.one_apply]
  have h2 : ∀ p q, (B⁻¹ * B) p q = if p = q then 1 else 0 := fun p q => by
    rw [hBiB, Matrix.one_apply]
  calc (productMatrix A⁻¹ B⁻¹ * tensorSum α β * productMatrix A B) (a, a') (b, b')
      = (A⁻¹ * α * A) a b * (B⁻¹ * B) a' b' + (A⁻¹ * A) a b * (B⁻¹ * β * B) a' b' := by
        fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
          simp only [productMatrix, tensorSum, Matrix.mul_apply, Fintype.sum_prod_type,
            Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring
    _ = tensorSum (A⁻¹ * α * A) (B⁻¹ * β * B) (a, a') (b, b') := by
        rw [h1 a b, h2 a' b']; rfl

private theorem sg_traceFree_conj (A α : SpinMatrix) (hA : A.det = 1) (hα : TraceFree α) :
    TraceFree (A⁻¹ * α * A) := by
  have htr : α 0 0 + α 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hα
  rw [sg_spinMatrix_inv_eq A hA]
  unfold TraceFree
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) * htr

private theorem sg_traceFree_inv_deriv (A dA : SpinMatrix) (hA : A.det = 1)
    (hdet0 : dA 0 0 * A 1 1 + A 0 0 * dA 1 1 - (dA 0 1 * A 1 0 + A 0 1 * dA 1 0) = 0) :
    TraceFree (A⁻¹ * dA) := by
  rw [sg_spinMatrix_inv_eq A hA]
  unfold TraceFree
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination hdet0

private theorem sg_etaSkew_of_symm_mul (N : Matrix Index Index ℂ)
    (h : Nᵀ * metric + metric * N = 0) : EtaSkew N := by
  intro i j
  have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  calc (∑ k, metric k j * N k i) + (∑ k, metric i k * N k j)
      = (∑ k, N k i * metric k j) + (∑ k, metric i k * N k j) := by
        congr 1; apply Finset.sum_congr rfl; intro k _; ring
    _ = 0 := hij

private theorem sg_etaSkew_of_right_symm_mul (N : Matrix Index Index ℂ)
    (h : N * metric + metric * Nᵀ = 0) : EtaSkew N := by
  have hm : metric * (N * metric + metric * Nᵀ) * metric = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : Nᵀ * metric + metric * N = 0 := by
    calc Nᵀ * metric + metric * N
        = (metric * metric) * Nᵀ * metric + metric * N * (metric * metric) := by
          rw [FixedTangent.metric_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = metric * (N * metric + metric * Nᵀ) * metric := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = 0 := hm
  exact sg_etaSkew_of_symm_mul N h2

private theorem sg_etaSkew_neg (N : Matrix Index Index ℂ) (h : EtaSkew N) : EtaSkew (-N) := by
  intro i j
  have hij := h i j
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linear_combination -hij

/-! ### Part 2: `frameConnMatrix` EtaSkewness & Isometry Gauge Law -/

private theorem sg_frameConnMatrix_etaSkew (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hgsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hE : ∀ i j, AnalyticAt ℂ (fun y => E y i j) x)
    (hO : ∀ᶠ y in 𝓝 x, (E y)ᵀ * g y * E y = metric) (m : Index) :
    EtaSkew (frameConnMatrix g E x m) := by
  have hEx := hO.self_of_nhds
  obtain ⟨hgdet, hEdet⟩ := sg_orthonormal_det_ne_zero (g x) (E x) hEx
  have hEt : ∀ i j, AnalyticAt ℂ (fun y => (E y)ᵀ i j) x := fun i j => hE j i
  have h0 : matrixPartial m (fun y => (E y)ᵀ * g y * E y) x = 0 := by
    rw [partial_congr hO m]
    ext i j
    change coordPartial m (fun _ => metric i j) x = 0
    rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x (differentiableAt_const _) m,
      (hasFDerivAt_const (metric i j) x).fderiv]
    rfl
  have h1 : matrixPartial m (fun y => (E y)ᵀ * g y * E y) x =
      (matrixPartial m E x)ᵀ * g x * E x +
        (E x)ᵀ * matrixPartial m g x * E x +
        (E x)ᵀ * g x * matrixPartial m E x := by
    have hEtd : AnalyticEntries (fun y => (E y)ᵀ) x := hEt
    have hgd : AnalyticEntries g x := hg
    have hEd : AnalyticEntries E x := hE
    rw [partial_mul (fun y => (E y)ᵀ * g y) E x (analyticEntries_mul _ _ x hEtd hgd) hEd m,
      partial_mul (fun y => (E y)ᵀ) g x hEtd hgd m, Matrix.add_mul]
    have htr : matrixPartial m (fun y => (E y)ᵀ) x = (matrixPartial m E x)ᵀ := by
      ext i j; rfl
    rw [htr]
  have hmg : matrixPartial m g x =
      (coordConnMatrix g x m)ᵀ * g x + g x * coordConnMatrix g x m := by
    ext i j
    have hc := ActualMetricCompatibility.actual_metric_compatible g x hgdet hgsym m i j
    simpa only [matrixPartial, coordConnMatrix, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply] using hc
  have hsum : (matrixPartial m E x + coordConnMatrix g x m * E x)ᵀ * g x * E x +
      (E x)ᵀ * g x * (matrixPartial m E x + coordConnMatrix g x m * E x) = 0 := by
    rw [h1, hmg] at h0
    rw [Matrix.transpose_add, Matrix.transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] at h0 ⊢
    rw [← h0]
    abel
  have hEq : matrixPartial m E x + coordConnMatrix g x m * E x =
      E x * frameConnMatrix g E x m := by
    unfold frameConnMatrix
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEdet), Matrix.one_mul]
  rw [hEq, Matrix.transpose_mul] at hsum
  have hfin : (frameConnMatrix g E x m)ᵀ * metric + metric * frameConnMatrix g E x m = 0 := by
    calc (frameConnMatrix g E x m)ᵀ * metric + metric * frameConnMatrix g E x m
        = (frameConnMatrix g E x m)ᵀ * ((E x)ᵀ * g x * E x) +
            ((E x)ᵀ * g x * E x) * frameConnMatrix g E x m := by rw [hEx]
      _ = (frameConnMatrix g E x m)ᵀ * (E x)ᵀ * g x * E x +
            (E x)ᵀ * g x * (E x * frameConnMatrix g E x m) := by simp only [Matrix.mul_assoc]
      _ = 0 := hsum
  exact sg_etaSkew_of_symm_mul _ hfin

private theorem sg_coordPartial_matrix_comp (F : Point → Matrix Index Index ℂ) (χ : Point → Point)
    (x : Point) (hF : ∀ i j, DifferentiableAt ℂ (fun y => F y i j) (χ x))
    (hχ : DifferentiableAt ℂ χ x) (m : Index) :
    matrixPartial m (fun y => F (χ y)) x =
      ∑ q : Index, jacobian χ x q m • matrixPartial q F (χ x) := by
  ext i j
  change coordPartial m (fun y => F (χ y) i j) x =
    (∑ q : Index, jacobian χ x q m • matrixPartial q F (χ x)) i j
  rw [coordPartial_comp (fun y => F y i j) χ x (hF i j) hχ m]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixPartial]
  apply Finset.sum_congr rfl
  intro q _
  rw [coordPartial_component χ x hχ m q, mul_comm]
  rfl

private theorem sg_frameConn_isometry_law (g h : MetricField)
    (E_g E_h : Point → Matrix Index Index ℂ) (χ : Point → Point) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (χ x))
    (hgsym : ∀ᶠ y in 𝓝 (χ x), ∀ i j, g y i j = g y j i)
    (hEg : ∀ i j, AnalyticAt ℂ (fun y => E_g y i j) (χ x))
    (hEh : ∀ i j, AnalyticAt ℂ (fun y => E_h y i j) x)
    (hOg : (E_g (χ x))ᵀ * g (χ x) * E_g (χ x) = metric)
    (hOh : (E_h x)ᵀ * h x * E_h x = metric)
    (hpb : pullback χ g =ᶠ[𝓝 x] h) (m : Index) :
    let P : Point → Matrix Index Index ℂ := fun y => (E_g (χ y))⁻¹ * jacobian χ y * E_h y
    frameConnMatrix h E_h x m =
      (P x)⁻¹ * (∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) * P x +
        (P x)⁻¹ * matrixPartial m P x := by
  intro P
  obtain ⟨_, hEgdet⟩ := sg_orthonormal_det_ne_zero (g (χ x)) (E_g (χ x)) hOg
  obtain ⟨hhdet, hEhdet⟩ := sg_orthonormal_det_ne_zero (h x) (E_h x) hOh
  have hpbx : pullback χ g x = h x := hpb.self_of_nhds
  have hpbdet : (pullback χ g x).det ≠ 0 := hpbx.symm ▸ hhdet
  obtain ⟨hJdet, _⟩ := ActualLCTransformation.pullback_det_factors χ g x hpbdet
  have hPdet : (P x).det ≠ 0 := by
    simp only [P, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hEgdet) hJdet) hEhdet
  have hEg_inv : E_g (χ x) * (E_g (χ x))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEgdet)
  have hJ_inv : jacobian χ x * (jacobian χ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJdet)
  have hP_inv_L : (P x)⁻¹ * P x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPdet)
  have hEq_JEh : (fun y => jacobian χ y * E_h y) =ᶠ[𝓝 x] (fun y => E_g (χ y) * P y) := by
    have hEg_an : AnalyticAt ℂ (fun y => (E_g (χ y)).det) x :=
      (AnalyticMatrixInverse.analyticAt_det E_g hEg).comp hχ
    have hdet_ev : ∀ᶠ y in 𝓝 x, (E_g (χ y)).det ≠ 0 :=
      hEg_an.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hEgdet)
    filter_upwards [hdet_ev] with y hy
    simp only [P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),
      Matrix.one_mul]
  have hP_an : AnalyticEntries P x := by
    have hEgi : AnalyticEntries (fun y => (E_g (χ y))⁻¹) x := fun i j =>
      (AnalyticMatrixInverse.analyticAt_inverse_component E_g hEg hEgdet i j).comp hχ
    have hJa : AnalyticEntries (jacobian χ) x := fun i j =>
      ActualCoordinateCalculus.jacobian_analytic_at χ x hχ i j
    exact analyticEntries_mul _ _ x (analyticEntries_mul _ _ x hEgi hJa) hEh
  have hEgc_an : AnalyticEntries (fun y => E_g (χ y)) x := fun i j => (hEg i j).comp hχ
  have hJa_an : AnalyticEntries (jacobian χ) x := fun i j =>
    ActualCoordinateCalculus.jacobian_analytic_at χ x hχ i j
  have hLHS_part : matrixPartial m (fun y => jacobian χ y * E_h y) x =
      matrixPartial m (jacobian χ) x * E_h x + jacobian χ x * matrixPartial m E_h x :=
    partial_mul (jacobian χ) E_h x hJa_an hEh m
  have hRHS_part : matrixPartial m (fun y => E_g (χ y) * P y) x =
      (∑ q : Index, jacobian χ x q m • matrixPartial q E_g (χ x)) * P x +
        E_g (χ x) * matrixPartial m P x := by
    rw [partial_mul (fun y => E_g (χ y)) P x hEgc_an hP_an m,
      sg_coordPartial_matrix_comp E_g χ x (fun i j => (hEg i j).differentiableAt)
        hχ.differentiableAt m]
  have hpart_eq : matrixPartial m (jacobian χ) x * E_h x + jacobian χ x * matrixPartial m E_h x =
      (∑ q : Index, jacobian χ x q m • matrixPartial q E_g (χ x)) * P x +
        E_g (χ x) * matrixPartial m P x := by
    rw [← hLHS_part, ← hRHS_part]
    exact partial_congr hEq_JEh m
  have hconn_eq : ∀ a b r,
      connection h (ordinaryMetricInverse h) x a b r =
        connection (pullback χ g) (fun y => (pullback χ g y)⁻¹) x a b r := by
    intro a b r
    have hinv : ordinaryMetricInverse h =ᶠ[𝓝 x] (fun y => (pullback χ g y)⁻¹) :=
      hpb.mono fun y hy => by change (h y)⁻¹ = (pullback χ g y)⁻¹; rw [hy]
    have hfirst : ∀ i b' c', metricFirst h x i b' c' = metricFirst (pullback χ g) x i b' c' :=
      fun i b' c' => coordPartial_congr (hpb.symm.mono fun y hy => congrFun (congrFun hy b') c') i
    unfold connection
    simp only [Matrix.mulVec, dotProduct, hinv.self_of_nhds,
      CoordinateCurvature.lowerConnection, hfirst]
  have hLC : matrixPartial m (jacobian χ) x +
      (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * jacobian χ x =
      jacobian χ x * coordConnMatrix h x m := by
    ext p b
    have hlc := ActualLCTransformation.LC_coordinate_formula χ g x hχ hg hgsym hpbdet m p b
    have h1 : (jacobian χ x * coordConnMatrix h x m) p b =
        ∑ r : Index, jacobian χ x p r *
          connection (pullback χ g) (fun y => (pullback χ g y)⁻¹) x m b r := by
      simp only [Matrix.mul_apply, coordConnMatrix, Matrix.of_apply, hconn_eq]
    rw [h1, hlc]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, matrixPartial, coordConnMatrix, Matrix.of_apply]
    congr 1
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro q _
    ring
  have hEP_eq : E_g (χ x) * P x = jacobian χ x * E_h x := hEq_JEh.self_of_nhds.symm
  have hbig : jacobian χ x * (matrixPartial m E_h x + coordConnMatrix h x m * E_h x) =
      E_g (χ x) * ((∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) * P x +
        matrixPartial m P x) := by
    have hleft : jacobian χ x * (matrixPartial m E_h x + coordConnMatrix h x m * E_h x) =
        (matrixPartial m (jacobian χ) x * E_h x + jacobian χ x * matrixPartial m E_h x) +
        (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * (jacobian χ x * E_h x) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← hLC, Matrix.add_mul, Matrix.mul_assoc]
      abel
    have hright_sum : E_g (χ x) * (∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) =
        (∑ q : Index, jacobian χ x q m • matrixPartial q E_g (χ x)) +
        (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * E_g (χ x) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      congr 1
      unfold frameConnMatrix
      rw [← Matrix.mul_assoc, hEg_inv, Matrix.one_mul]
    calc jacobian χ x * (matrixPartial m E_h x + coordConnMatrix h x m * E_h x)
        = (matrixPartial m (jacobian χ) x * E_h x + jacobian χ x * matrixPartial m E_h x) +
            (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * (jacobian χ x * E_h x) :=
            hleft
      _ = ((∑ q : Index, jacobian χ x q m • matrixPartial q E_g (χ x)) * P x +
            E_g (χ x) * matrixPartial m P x) +
            (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * (E_g (χ x) * P x) :=
            congrArg₂ (· + ·) hpart_eq (congrArg _ hEP_eq.symm)
      _ = ((∑ q : Index, jacobian χ x q m • matrixPartial q E_g (χ x)) +
            (∑ q : Index, jacobian χ x q m • coordConnMatrix g (χ x) q) * E_g (χ x)) * P x +
            E_g (χ x) * matrixPartial m P x := by
            rw [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = (E_g (χ x) * (∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q)) * P x +
            E_g (χ x) * matrixPartial m P x := by rw [← hright_sum]
      _ = E_g (χ x) * ((∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) * P x +
            matrixPartial m P x) := by rw [Matrix.mul_add, Matrix.mul_assoc]
  have hinv_eq : (P x)⁻¹ * (E_g (χ x))⁻¹ = (E_h x)⁻¹ * (jacobian χ x)⁻¹ := by
    have h1 : ((P x)⁻¹ * (E_g (χ x))⁻¹) * (jacobian χ x * E_h x) = 1 := by
      rw [← hEP_eq, Matrix.mul_assoc (P x)⁻¹, ← Matrix.mul_assoc (E_g (χ x))⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hEgdet), Matrix.one_mul, hP_inv_L]
    have h2 : (jacobian χ x * E_h x) * ((E_h x)⁻¹ * (jacobian χ x)⁻¹) = 1 := by
      rw [Matrix.mul_assoc (jacobian χ x), ← Matrix.mul_assoc (E_h x),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEhdet), Matrix.one_mul, hJ_inv]
    calc (P x)⁻¹ * (E_g (χ x))⁻¹
        = ((P x)⁻¹ * (E_g (χ x))⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = ((P x)⁻¹ * (E_g (χ x))⁻¹) * ((jacobian χ x * E_h x) * ((E_h x)⁻¹ * (jacobian χ x)⁻¹)) := by
          rw [h2]
      _ = (((P x)⁻¹ * (E_g (χ x))⁻¹) * (jacobian χ x * E_h x)) * ((E_h x)⁻¹ * (jacobian χ x)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (E_h x)⁻¹ * (jacobian χ x)⁻¹ := by rw [h1, Matrix.one_mul]
  have hL_simp : ((P x)⁻¹ * (E_g (χ x))⁻¹) *
      (jacobian χ x * (matrixPartial m E_h x + coordConnMatrix h x m * E_h x)) =
      frameConnMatrix h E_h x m := by
    rw [hinv_eq]
    unfold frameConnMatrix
    rw [Matrix.mul_assoc (E_h x)⁻¹, ← Matrix.mul_assoc (jacobian χ x)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJdet), Matrix.one_mul]
  have hR_simp : ((P x)⁻¹ * (E_g (χ x))⁻¹) *
      (E_g (χ x) * ((∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) * P x +
        matrixPartial m P x)) =
      (P x)⁻¹ * (∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q) * P x +
        (P x)⁻¹ * matrixPartial m P x := by
    rw [Matrix.mul_assoc (P x)⁻¹, ← Matrix.mul_assoc (E_g (χ x))⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hEgdet), Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_assoc]
  exact hL_simp.symm.trans ((congrArg (((P x)⁻¹ * (E_g (χ x))⁻¹) * ·) hbig).trans hR_simp)

/-! ### Part 3: Local `SO(4, ℂ) → SL(2, ℂ) × SL(2, ℂ)` Spin Lift via `T_holo_linear_ode_family` -/

private abbrev SpinMatVec := SpinIndex × SpinIndex → ℂ

private def sgVecToMat (v : SpinMatVec) : SpinMatrix := fun a b => v (a, b)

private def sgMatToVec (M : SpinMatrix) : SpinMatVec := fun p => M p.1 p.2

private def sgLeftMulCLM : SpinMatVec →L[ℂ] (SpinMatVec →L[ℂ] SpinMatVec) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C =>
        LinearMap.toContinuousLinearMap
          { toFun := fun U p => ∑ k : SpinIndex, C (p.1, k) * U (k, p.2)
            map_add' := fun U V => by
              funext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c U => by
              funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _; ring }
      map_add' := fun C₁ C₂ => by
        ext U p; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c C => by
        ext U p; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }

private theorem sgLeftMulCLM_apply (C : SpinMatrix) (U : SpinMatVec) (a b : SpinIndex) :
    sgLeftMulCLM (sgMatToVec C) U (a, b) = (C * sgVecToMat U) a b := by
  rfl

private theorem sg_det_eq_one_of_ode (C : ℝ → SpinMatrix) (U : ℝ → SpinMatVec)
    (hTr : ∀ s ∈ Set.Icc (0 : ℝ) 1, TraceFree (C s))
    (h0 : U 0 = sgMatToVec 1)
    (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (-(sgLeftMulCLM (sgMatToVec (C s)) (U s))) (Set.Icc (0 : ℝ) 1) s)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (sgVecToMat (U s)).det = 1 := by
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a b : SpinIndex,
      HasDerivWithinAt (fun τ => U τ (a, b)) (-((C t * sgVecToMat (U t)) a b)) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht a b
    have hproj : HasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b)) (U t) :=
      ContinuousLinearMap.hasFDerivAt _
    have h1 := hproj.comp_hasDerivWithinAt t (hD t ht)
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.neg_apply,
      sgLeftMulCLM_apply] using h1
  have hdet_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ => (sgVecToMat (U τ)).det) 0 (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have htr : C t 0 0 + C t 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hTr t ht
    have hfn : (fun τ => (sgVecToMat (U τ)).det) =
        fun τ => U τ (0, 0) * U τ (1, 1) - U τ (0, 1) * U τ (1, 0) := by
      funext τ; exact Matrix.det_fin_two _
    rw [hfn]
    have hd := ((hcomp t ht 0 0).mul (hcomp t ht 1 1)).sub ((hcomp t ht 0 1).mul (hcomp t ht 1 0))
    refine hd.congr_deriv ?_
    simp only [Matrix.mul_apply, sgVecToMat, Fin.sum_univ_two]
    linear_combination -(U t (0, 0) * U t (1, 1) - U t (0, 1) * U t (1, 0)) * htr
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hdet_d t ht).differentiableWithinAt)
    (fun t ht => by
      rw [(hdet_d t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
      ext; simp)
    (Set.left_mem_Icc.mpr (by norm_num)) hs
  have hdet0 : (sgVecToMat (U 0)).det = 1 := by
    rw [h0]; exact Matrix.det_one
  exact hconst.symm.trans hdet0

private theorem sg_lift_so4_to_spin (hODE : T_holo_linear_ode_family)
    (P : Point → Matrix Index Index ℂ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hP_an : ∀ i j, AnalyticOnNhd ℂ (fun x => P x i j) (ball (0 : Point) r₀))
    (hP_0 : P 0 = 1)
    (hP_orth : ∀ x ∈ ball (0 : Point) r₀, (P x)ᵀ * metric * P x = metric) :
    ∃ (r₁ : ℝ) (A B : Point → SpinMatrix),
      0 < r₁ ∧ r₁ ≤ r₀ ∧
      (∀ p q, AnalyticOnNhd ℂ (fun x => A x p q) (ball (0 : Point) r₁)) ∧
      (∀ p q, AnalyticOnNhd ℂ (fun x => B x p q) (ball (0 : Point) r₁)) ∧
      A 0 = 1 ∧ B 0 = 1 ∧
      ∀ x ∈ ball (0 : Point) r₁, (A x).det = 1 ∧ (B x).det = 1 ∧
        P x = productMatrix (A x) (B x) := by
  let smulMap : Point × ℂ → Point := fun q => q.2 • q.1
  let dP : Point × ℂ → Matrix Index Index ℂ := fun q i j =>
    fderiv ℂ (fun x : Point => P x i j) (smulMap q) q.1
  let M : Point × ℂ → Matrix Index Index ℂ := fun q =>
    -(dP q * (P (smulMap q))⁻¹)
  let αM : Point × ℂ → SpinMatrix := fun q => alpha (M q)
  let βM : Point × ℂ → SpinMatrix := fun q => beta (M q)
  let opA : Point × ℂ → (SpinMatVec →L[ℂ] SpinMatVec) := fun q => sgLeftMulCLM (sgMatToVec (αM q))
  let opB : Point × ℂ → (SpinMatVec →L[ℂ] SpinMatVec) := fun q => sgLeftMulCLM (sgMatToVec (βM q))
  have hsmul_an : AnalyticOnNhd ℂ smulMap Set.univ := fun q _ =>
    analyticAt_snd.smul analyticAt_fst
  -- Analyticity of `M, αM, βM, opA, opB` at every `q` with `smulMap q ∈ ball 0 r₀`
  have hM_an_at : ∀ q : Point × ℂ, smulMap q ∈ ball (0 : Point) r₀ →
      (∀ i j, AnalyticAt ℂ (fun z : Point × ℂ => M z i j) q) ∧
      AnalyticAt ℂ opA q ∧ AnalyticAt ℂ opB q := by
    intro q hq
    have hdP_at : ∀ i j, AnalyticAt ℂ (fun z : Point × ℂ => dP z i j) q := by
      intro i j
      have hf : AnalyticAt ℂ (fun x : Point => fderiv ℂ (fun z => P z i j) x) (smulMap q) :=
        (hP_an i j (smulMap q) hq).fderiv
      have hcomp : AnalyticAt ℂ (fun z : Point × ℂ => fderiv ℂ (fun x => P x i j) (smulMap z)) q :=
        hf.comp (hsmul_an q trivial)
      exact ((ContinuousLinearMap.id ℂ (Point →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
        hcomp analyticAt_fst
    have hPinv_at : ∀ i j, AnalyticAt ℂ (fun z : Point × ℂ => (P (smulMap z))⁻¹ i j) q := by
      intro i j
      have hdet : (P (smulMap q)).det ≠ 0 := (sg_orthonormal_det_ne_zero metric _ (hP_orth _ hq)).2
      exact (AnalyticMatrixInverse.analyticAt_inverse_component P
        (fun a b => hP_an a b (smulMap q) hq) hdet i j).comp (hsmul_an q trivial)
    have hM_at : ∀ i j, AnalyticAt ℂ (fun z : Point × ℂ => M z i j) q := by
      intro i j
      change AnalyticAt ℂ (fun z : Point × ℂ => -(∑ k : Index, dP z i k * (P (smulMap z))⁻¹ k j)) q
      exact (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
        (hdP_at i k).fun_mul (hPinv_at k j)).fun_neg
    have hα_at : AnalyticAt ℂ (fun z : Point × ℂ => sgMatToVec (αM z)) q :=
      AnalyticAt.pi fun ⟨a, b⟩ => analyticAt_const.fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun c _ => hM_at (a, c) (b, c))
    have hβ_at : AnalyticAt ℂ (fun z : Point × ℂ => sgMatToVec (βM z)) q :=
      AnalyticAt.pi fun ⟨a, b⟩ => analyticAt_const.fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun c _ => hM_at (c, a) (c, b))
    exact ⟨hM_at, (sgLeftMulCLM.analyticAt _).comp hα_at, (sgLeftMulCLM.analyticAt _).comp hβ_at⟩
  -- Derivative of `s ↦ P(s • y)` and `EtaSkew (M (y, t))`
  have hd_P_ray : ∀ (y : Point) (t : ℂ), t • y ∈ ball (0 : Point) r₀ →
      ∀ i j, HasDerivAt (fun s : ℂ => P (s • y) i j) (dP (y, t) i j) t := by
    intro y t ht i j
    have hd1 : HasDerivAt (fun s : ℂ => s • y) y t := by
      have h := (hasDerivAt_id' t).smul_const y
      rwa [one_smul] at h
    exact (hP_an i j (t • y) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd1
  have hM_skew : ∀ (y : Point) (t : ℂ), t • y ∈ ball (0 : Point) r₀ → EtaSkew (M (y, t)) := by
    intro y t ht
    have hnb : ∀ᶠ s in 𝓝 t, s • y ∈ ball (0 : Point) r₀ :=
      ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds ht))
    have hzero : dP (y, t) * metric * (P (t • y))ᵀ + P (t • y) * metric * (dP (y, t))ᵀ = 0 := by
      ext i j
      have hterm : ∀ k l : Index,
          HasDerivAt (fun s : ℂ => P (s • y) i k * metric k l * P (s • y) j l)
            (dP (y, t) i k * metric k l * P (t • y) j l +
              P (t • y) i k * metric k l * dP (y, t) j l) t := fun k l =>
        (((hd_P_ray y t ht i k).mul_const (metric k l)).mul (hd_P_ray y t ht j l)).congr_deriv (by ring)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k l
      have heq1 : (fun s : ℂ => (P (s • y) * metric * (P (s • y))ᵀ) i j) =
          fun s : ℂ => ∑ l : Index, ∑ k : Index, P (s • y) i k * metric k l * P (s • y) j l := by
        funext s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      have h0 : HasDerivAt (fun s : ℂ => (P (s • y) * metric * (P (s • y))ᵀ) i j) 0 t :=
        (hasDerivAt_const t (metric i j)).congr_of_eventuallyEq
          (hnb.mono fun s hs => congrArg (fun X : Matrix Index Index ℂ => X i j)
            (sg_eta_orth_right (P (s • y)) (hP_orth _ hs)))
      rw [← heq1] at hsum
      have hu := hsum.unique h0
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Finset.sum_mul, Finset.sum_add_distrib] using hu
    have hQ := hP_orth (t • y) ht
    have hQinv : (P (t • y))⁻¹ = metric * (P (t • y))ᵀ * metric := sg_eta_orth_inv_eq _ hQ
    have hN : (dP (y, t) * (P (t • y))⁻¹) * metric + metric * (dP (y, t) * (P (t • y))⁻¹)ᵀ = 0 := by
      have h1 : (dP (y, t) * (P (t • y))⁻¹) * metric = dP (y, t) * metric * (P (t • y))ᵀ := by
        rw [hQinv]
        calc dP (y, t) * (metric * (P (t • y))ᵀ * metric) * metric
            = dP (y, t) * metric * (P (t • y))ᵀ * (metric * metric) := by simp only [Matrix.mul_assoc]
          _ = dP (y, t) * metric * (P (t • y))ᵀ := by rw [FixedTangent.metric_mul_self, Matrix.mul_one]
      have h2 : metric * (dP (y, t) * (P (t • y))⁻¹)ᵀ = P (t • y) * metric * (dP (y, t))ᵀ := by
        have htr : ((P (t • y))⁻¹)ᵀ = metric * P (t • y) * metric := by
          rw [hQinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          have hm : (metric : Matrix Index Index ℂ)ᵀ = metric := by ext a b; exact metric_symmetric b a
          rw [hm, Matrix.mul_assoc]
        rw [Matrix.transpose_mul, htr]
        calc metric * (metric * P (t • y) * metric * (dP (y, t))ᵀ)
            = (metric * metric) * P (t • y) * metric * (dP (y, t))ᵀ := by simp only [Matrix.mul_assoc]
          _ = P (t • y) * metric * (dP (y, t))ᵀ := by rw [FixedTangent.metric_mul_self, Matrix.one_mul]
      rw [h1, h2]; exact hzero
    exact sg_etaSkew_neg _ (sg_etaSkew_of_right_symm_mul _ hN)
  -- At `x = 0`, `M (0, t) = 0`, so `opA (0, t) = 0` and `opB (0, t) = 0`
  have hop_zero : ∀ t : ℂ, opA ((0 : Point), t) = 0 ∧ opB ((0 : Point), t) = 0 := by
    intro t
    have hd0 : dP ((0 : Point), t) = 0 := by
      ext i j; simp [dP]
    have hM0 : M ((0 : Point), t) = 0 := by
      simp [M, hd0]
    have hα0 : sgMatToVec (αM ((0 : Point), t)) = 0 := by
      ext ⟨a, b⟩; simp [sgMatToVec, αM, alpha, hM0]
    have hβ0 : sgMatToVec (βM ((0 : Point), t)) = 0 := by
      ext ⟨a, b⟩; simp [sgMatToVec, βM, beta, hM0]
    exact ⟨by simp [opA, hα0], by simp [opB, hβ0]⟩
  -- By compactness of `[0, 1]`, find `0 < r₁ ≤ r₀` where `‖opA (x, s)‖ ≤ 1/2` and `‖opB (x, s)‖ ≤ 1/2`
  have hopen_small : IsOpen {q : Point × ℂ | smulMap q ∈ ball (0 : Point) r₀ ∧
      ‖opA q‖ < 1 / 2 ∧ ‖opB q‖ < 1 / 2} := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqb, hqa, hqb'⟩
    obtain ⟨_, hAa, hBa⟩ := hM_an_at q hqb
    have h1 : {z : Point × ℂ | smulMap z ∈ ball (0 : Point) r₀} ∈ 𝓝 q :=
      (hsmul_an q trivial).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hqb)
    have h2 : {z : Point × ℂ | ‖opA z‖ < 1 / 2} ∈ 𝓝 q :=
      (continuous_norm.continuousAt.comp hAa.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hqa)
    have h3 : {z : Point × ℂ | ‖opB z‖ < 1 / 2} ∈ 𝓝 q :=
      (continuous_norm.continuousAt.comp hBa.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hqb')
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  have hTube : ({(0 : Point)} ×ˢ ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) ⊆
      {q : Point × ℂ | smulMap q ∈ ball (0 : Point) r₀ ∧ ‖opA q‖ < 1 / 2 ∧ ‖opB q‖ < 1 / 2} := by
    rintro ⟨x, t⟩ ⟨hx, _, _, rfl⟩
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp only [Set.mem_ofPred_eq, smulMap, smul_zero, (hop_zero _).1, (hop_zero _).2, norm_zero]
    exact ⟨mem_ball_self hr₀, by norm_num, by norm_num⟩
  have hcomp_Icc : IsCompact ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨U₀, V₀, hU₀_open, hV₀_open, h0U₀, hIccV₀, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hcomp_Icc hopen_small hTube
  obtain ⟨r_t, hr_t, hball_sub⟩ := Metric.isOpen_iff.mp hU₀_open 0 (h0U₀ (Set.mem_singleton 0))
  let r₁ : ℝ := min r₀ r_t
  have hr₁ : 0 < r₁ := lt_min hr₀ hr_t
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  have hsmall : ∀ x ∈ ball (0 : Point) r₁, ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      (s : ℂ) • x ∈ ball (0 : Point) r₀ ∧
      AnalyticAt ℂ opA (x, (s : ℂ)) ∧ ‖opA (x, (s : ℂ))‖ ≤ 1 / 2 ∧
      AnalyticAt ℂ opB (x, (s : ℂ)) ∧ ‖opB (x, (s : ℂ))‖ ≤ 1 / 2 := by
    intro x hx s hs
    have hxU : x ∈ U₀ := hball_sub (Metric.ball_subset_ball (min_le_right _ _) hx)
    have hsV : (s : ℂ) ∈ V₀ := hIccV₀ ⟨s, hs, rfl⟩
    obtain ⟨hb, ha, hb'⟩ := hUV_sub (show ((x, (s : ℂ)) : Point × ℂ) ∈ U₀ ×ˢ V₀ from ⟨hxU, hsV⟩)
    obtain ⟨_, hAa, hBa⟩ := hM_an_at (x, (s : ℂ)) hb
    exact ⟨hb, hAa, le_of_lt ha, hBa, le_of_lt hb'⟩
  -- Invoke `T_holo_linear_ode_family` for `opA` and `opB`
  obtain ⟨YA, hYA_an, hYA_ode⟩ := hODE Point SpinMatVec (ball (0 : Point) r₁) opA (sgMatToVec 1)
    (fun x hx s hs => ⟨(hsmall x hx s hs).2.1, (hsmall x hx s hs).2.2.1⟩)
  obtain ⟨YB, hYB_an, hYB_ode⟩ := hODE Point SpinMatVec (ball (0 : Point) r₁) opB (sgMatToVec 1)
    (fun x hx s hs => ⟨(hsmall x hx s hs).2.2.2.1, (hsmall x hx s hs).2.2.2.2⟩)
  let A : Point → SpinMatrix := fun x => sgVecToMat (YA x 1)
  let B : Point → SpinMatrix := fun x => sgVecToMat (YB x 1)
  have hA_an : ∀ p q, AnalyticOnNhd ℂ (fun x => A x p q) (ball (0 : Point) r₁) := fun p q x hx =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (p, q)).analyticAt _).comp
      (hYA_an x hx)
  have hB_an : ∀ p q, AnalyticOnNhd ℂ (fun x => B x p q) (ball (0 : Point) r₁) := fun p q x hx =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (p, q)).analyticAt _).comp
      (hYB_an x hx)
  have hA0 : A 0 = 1 := by
    have huniq := (hYA_ode 0 (mem_ball_self hr₁)).2.2 (fun _ => sgMatToVec 1) rfl
      (fun s _ => by
        rw [(hop_zero (s : ℂ)).1, zero_apply, neg_zero]
        exact hasDerivWithinAt_const s _ _)
      1 (Set.right_mem_Icc.mpr (by norm_num))
    ext p q
    exact congrFun huniq.symm (p, q)
  have hB0 : B 0 = 1 := by
    have huniq := (hYB_ode 0 (mem_ball_self hr₁)).2.2 (fun _ => sgMatToVec 1) rfl
      (fun s _ => by
        rw [(hop_zero (s : ℂ)).2, zero_apply, neg_zero]
        exact hasDerivWithinAt_const s _ _)
      1 (Set.right_mem_Icc.mpr (by norm_num))
    ext p q
    exact congrFun huniq.symm (p, q)
  refine ⟨r₁, A, B, hr₁, hr₁_le, hA_an, hB_an, hA0, hB0, ?_⟩
  intro x hx
  have hTrA : ∀ s ∈ Set.Icc (0 : ℝ) 1, TraceFree (αM (x, (s : ℂ))) := fun s hs =>
    trace_alpha _ (hM_skew x (s : ℂ) (hsmall x hx s hs).1)
  have hTrB : ∀ s ∈ Set.Icc (0 : ℝ) 1, TraceFree (βM (x, (s : ℂ))) := fun s hs =>
    trace_beta _ (hM_skew x (s : ℂ) (hsmall x hx s hs).1)
  have hAdet : (A x).det = 1 :=
    sg_det_eq_one_of_ode (fun s => αM (x, (s : ℂ))) (YA x) hTrA
      (hYA_ode x hx).1 (hYA_ode x hx).2.1 1 (Set.right_mem_Icc.mpr (by norm_num))
  have hBdet : (B x).det = 1 :=
    sg_det_eq_one_of_ode (fun s => βM (x, (s : ℂ))) (YB x) hTrB
      (hYB_ode x hx).1 (hYB_ode x hx).2.1 1 (Set.right_mem_Icc.mpr (by norm_num))
  -- Prove `P x = productMatrix (A x) (B x)` by differentiating `F(s) = (P(s•x))ᵀ * metric * productMatrix (YA x s) (YB x s)`
  let R : ℝ → Matrix Index Index ℂ := fun s => productMatrix (sgVecToMat (YA x s)) (sgVecToMat (YB x s))
  let F : ℝ → Matrix Index Index ℂ := fun s => (P ((s : ℂ) • x))ᵀ * metric * R s
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun τ => F τ i j) 0 (Set.Icc (0 : ℝ) 1) s := by
    intro s hs i j
    have hsx := (hsmall x hx s hs).1
    have hYA_c : ∀ a b, HasDerivWithinAt (fun τ : ℝ => sgVecToMat (YA x τ) a b)
        (-((αM (x, (s : ℂ)) * sgVecToMat (YA x s)) a b)) (Set.Icc (0 : ℝ) 1) s := by
      intro a b
      have hproj : HasFDerivAt
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b)) (YA x s) :=
        ContinuousLinearMap.hasFDerivAt _
      have h1 := hproj.comp_hasDerivWithinAt s ((hYA_ode x hx).2.1 s hs)
      simpa only [opA, sgVecToMat, Function.comp_def, ContinuousLinearMap.proj_apply, Pi.neg_apply,
        sgLeftMulCLM_apply] using h1
    have hYB_c : ∀ a b, HasDerivWithinAt (fun τ : ℝ => sgVecToMat (YB x τ) a b)
        (-((βM (x, (s : ℂ)) * sgVecToMat (YB x s)) a b)) (Set.Icc (0 : ℝ) 1) s := by
      intro a b
      have hproj : HasFDerivAt
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinIndex × SpinIndex => ℂ) (a, b)) (YB x s) :=
        ContinuousLinearMap.hasFDerivAt _
      have h1 := hproj.comp_hasDerivWithinAt s ((hYB_ode x hx).2.1 s hs)
      simpa only [opB, sgVecToMat, Function.comp_def, ContinuousLinearMap.proj_apply, Pi.neg_apply,
        sgLeftMulCLM_apply] using h1
    have hR_d : ∀ a b, HasDerivWithinAt (fun τ : ℝ => R τ a b)
        (-((M (x, (s : ℂ)) * R s) a b)) (Set.Icc (0 : ℝ) 1) s := by
      intro a b
      have hd := (hYA_c a.1 b.1).mul (hYB_c a.2 b.2)
      refine hd.congr_deriv ?_
      have hdec : M (x, (s : ℂ)) = tensorSum (αM (x, (s : ℂ))) (βM (x, (s : ℂ))) :=
        decomposition _ (hM_skew x (s : ℂ) hsx)
      rw [hdec]
      have htm := tensorSum_mul_productMatrix (αM (x, (s : ℂ))) (βM (x, (s : ℂ)))
        (sgVecToMat (YA x s)) (sgVecToMat (YB x s)) a b
      change -((αM (x, (s : ℂ)) * sgVecToMat (YA x s)) a.1 b.1) * sgVecToMat (YB x s) a.2 b.2 +
        sgVecToMat (YA x s) a.1 b.1 * -((βM (x, (s : ℂ)) * sgVecToMat (YB x s)) a.2 b.2) =
        -((tensorSum (αM (x, (s : ℂ))) (βM (x, (s : ℂ))) * R s) a b)
      rw [htm]; ring
    have hP_d : ∀ a b, HasDerivWithinAt (fun τ : ℝ => P ((τ : ℂ) • x) a b)
        (dP (x, (s : ℂ)) a b) (Set.Icc (0 : ℝ) 1) s := fun a b =>
      (hd_P_ray x (s : ℂ) hsx a b).comp_ofReal.hasDerivWithinAt
    have hterm : ∀ k l : Index,
        HasDerivWithinAt (fun τ : ℝ => P ((τ : ℂ) • x) k i * metric k l * R τ l j)
          (dP (x, (s : ℂ)) k i * metric k l * R s l j +
            P ((s : ℂ) • x) k i * metric k l * (-((M (x, (s : ℂ)) * R s) l j))) (Set.Icc (0 : ℝ) 1) s :=
      fun k l => (((hP_d k i).mul_const (metric k l)).mul (hR_d l j)).congr_deriv (by ring)
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun l _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => hterm k l
    have heq1 : (fun τ : ℝ => F τ i j) =
        fun τ : ℝ => ∑ l : Index, ∑ k : Index, P ((τ : ℂ) • x) k i * metric k l * R τ l j := by
      funext τ; simp only [F, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [heq1]
    refine hsum.congr_deriv ?_
    -- Show the derivative matrix equals 0
    have horth_d : (dP (x, (s : ℂ)))ᵀ * metric * P ((s : ℂ) • x) +
        (P ((s : ℂ) • x))ᵀ * metric * dP (x, (s : ℂ)) = 0 := by
      have hnb : ∀ᶠ z : ℂ in 𝓝 (s : ℂ), z • x ∈ ball (0 : Point) r₀ :=
        ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds hsx))
      ext a b
      have ht : ∀ k l : Index,
          HasDerivAt (fun z : ℂ => P (z • x) k a * metric k l * P (z • x) l b)
            (dP (x, (s : ℂ)) k a * metric k l * P ((s : ℂ) • x) l b +
              P ((s : ℂ) • x) k a * metric k l * dP (x, (s : ℂ)) l b) (s : ℂ) := fun k l =>
        (((hd_P_ray x (s : ℂ) hsx k a).mul_const (metric k l)).mul
          (hd_P_ray x (s : ℂ) hsx l b)).congr_deriv (by ring)
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ht k l
      have heq' : (fun z : ℂ => ((P (z • x))ᵀ * metric * P (z • x)) a b) =
          fun z : ℂ => ∑ l : Index, ∑ k : Index, P (z • x) k a * metric k l * P (z • x) l b := by
        funext z; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      have h0 : HasDerivAt (fun z : ℂ => ((P (z • x))ᵀ * metric * P (z • x)) a b) 0 (s : ℂ) :=
        (hasDerivAt_const (s : ℂ) (metric a b)).congr_of_eventuallyEq
          (hnb.mono fun z hz => congrArg (fun X : Matrix Index Index ℂ => X a b) (hP_orth _ hz))
      rw [← heq'] at hs'
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Finset.sum_mul, Finset.sum_add_distrib] using hs'.unique h0
    have hQdet : (P ((s : ℂ) • x)).det ≠ 0 := (sg_orthonormal_det_ne_zero metric _ (hP_orth _ hsx)).2
    have hQQi : P ((s : ℂ) • x) * (P ((s : ℂ) • x))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQdet)
    have hmat0 : (dP (x, (s : ℂ)))ᵀ * metric * R s +
        (P ((s : ℂ) • x))ᵀ * metric * (-(M (x, (s : ℂ)) * R s)) = 0 := by
      calc (dP (x, (s : ℂ)))ᵀ * metric * R s +
            (P ((s : ℂ) • x))ᵀ * metric * (-(M (x, (s : ℂ)) * R s))
          = (dP (x, (s : ℂ)))ᵀ * metric * (P ((s : ℂ) • x) * (P ((s : ℂ) • x))⁻¹) * R s +
            (P ((s : ℂ) • x))ᵀ * metric * (dP (x, (s : ℂ)) * (P ((s : ℂ) • x))⁻¹ * R s) := by
            rw [hQQi, Matrix.mul_one]; simp only [M, smulMap, neg_mul, neg_neg]
        _ = ((dP (x, (s : ℂ)))ᵀ * metric * P ((s : ℂ) • x) +
              (P ((s : ℂ) • x))ᵀ * metric * dP (x, (s : ℂ))) * ((P ((s : ℂ) • x))⁻¹ * R s) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [horth_d, Matrix.zero_mul]
    have hmat_ij := congrArg (fun X : Matrix Index Index ℂ => X i j) hmat0
    simpa only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      mul_neg] using hmat_ij
  have hF1 : F 1 = F 0 := by
    ext i j
    exact ((convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hF_deriv s hs i j).differentiableWithinAt)
      (fun s hs => by
        rw [(hF_deriv s hs i j).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by norm_num) s hs)]
        ext; simp)
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))).symm
  have hF0 : F 0 = metric := by
    have h1 : sgVecToMat (YA x 0) = 1 := by rw [(hYA_ode x hx).1]; rfl
    have h2 : sgVecToMat (YB x 0) = 1 := by rw [(hYB_ode x hx).1]; rfl
    simp only [F, R, Complex.ofReal_zero, zero_smul, hP_0, h1, h2, productMatrix_one,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hF1' : (P x)ᵀ * metric * productMatrix (A x) (B x) = metric := by
    simpa only [F, R, Complex.ofReal_one, one_smul, hF0] using hF1
  have hPx_orth : (P x)ᵀ * metric * P x = metric := hP_orth x (Metric.ball_subset_ball hr₁_le hx)
  have hPx_inv : (P x)⁻¹ = metric * (P x)ᵀ * metric := sg_eta_orth_inv_eq _ hPx_orth
  have hPx_det : (P x).det ≠ 0 := (sg_orthonormal_det_ne_zero metric _ hPx_orth).2
  refine ⟨hAdet, hBdet, ?_⟩
  calc P x = P x * 1 := (Matrix.mul_one _).symm
    _ = P x * (metric * metric) := by rw [FixedTangent.metric_mul_self]
    _ = P x * (metric * ((P x)ᵀ * metric * productMatrix (A x) (B x))) := by rw [hF1']
    _ = (P x * (metric * (P x)ᵀ * metric)) * productMatrix (A x) (B x) := by
        simp only [Matrix.mul_assoc]
    _ = (P x * (P x)⁻¹) * productMatrix (A x) (B x) := by rw [← hPx_inv]
    _ = productMatrix (A x) (B x) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPx_det), Matrix.one_mul]

/-! ### Part 4: Spinor & Möbius Gauge Identities -/

private theorem sg_alphaThetaForm_eq_neg_epsilonPair (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (p W : Point × ℂ) :
    let dPi : SpinIndex → ℂ := if a then ![0, W.2] else ![-W.2, 0]
    let Bv := primedSpinConnDir g E p.1 W.1
    alphaThetaForm g E a p W =
      -epsilonPair (alphaPiUp a p.2) (dPi + Bv.mulVec (alphaPiUp a p.2)) := by
  cases a <;>
    simp only [alphaThetaForm, alphaSpinQuad, alphaPiLow, alphaPiUp, epsilonPair, epsilonUpper,
      epsilonLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

private theorem sg_B_mulVec_alphaPiUp (B : SpinMatrix) (a : Bool) (ζ : ℂ)
    (hμ : spinMobiusMult B a ζ ≠ 0) :
    B.mulVec (alphaPiUp a ζ) = spinMobiusMult B a ζ • alphaPiUp a (spinMobius B a ζ) := by
  cases a
  · simp only [spinMobiusMult, Bool.false_eq_true, ↓reduceIte] at hμ
    have hdiv : (B 1 1 - B 1 0 * ζ) * ((B 0 0 * ζ - B 0 1) / (B 1 1 - B 1 0 * ζ)) =
        B 0 0 * ζ - B 0 1 := mul_div_cancel₀ _ hμ
    ext A'
    match A' with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
        spinMobiusMult, spinMobius, Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte,
        Fin.isValue, zero_ne_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      linear_combination hdiv
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
        spinMobiusMult, spinMobius, Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte,
        Fin.isValue, zero_ne_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      ring
  · simp only [spinMobiusMult, ↓reduceIte] at hμ
    have hdiv : (B 0 0 - B 0 1 * ζ) * ((B 1 1 * ζ - B 1 0) / (B 0 0 - B 0 1 * ζ)) =
        B 1 1 * ζ - B 1 0 := mul_div_cancel₀ _ hμ
    ext A'
    match A' with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
        spinMobiusMult, spinMobius, Fin.sum_univ_two, ↓reduceIte,
        Fin.isValue, zero_ne_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      ring
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
        spinMobiusMult, spinMobius, Fin.sum_univ_two, ↓reduceIte,
        Fin.isValue, zero_ne_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      linear_combination -hdiv

private theorem sg_epsilonPair_preserved_mat (B : SpinMatrix) (hdet : B.det = 1) (u v : Spinor) :
    epsilonPair (B.mulVec u) (B.mulVec v) = epsilonPair u v := by
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa only [Matrix.det_fin_two] using hdet
  simp only [epsilonPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hd

private theorem sg_epsilonPair_add_right (u v w : Spinor) :
    epsilonPair u (v + w) = epsilonPair u v + epsilonPair u w := by
  simp only [epsilonPair, Pi.add_apply]; ring

private theorem sg_epsilonPair_smul_left (c : ℂ) (u v : Spinor) :
    epsilonPair (c • u) v = c * epsilonPair u v := by
  simp only [epsilonPair, Pi.smul_apply, smul_eq_mul]; ring

private theorem sg_epsilonPair_smul_right (c : ℂ) (u v : Spinor) :
    epsilonPair u (c • v) = c * epsilonPair u v := by
  simp only [epsilonPair, Pi.smul_apply, smul_eq_mul]; ring

private theorem sg_epsilonPair_self (u : Spinor) : epsilonPair u u = 0 := by
  simp only [epsilonPair]; ring

private theorem sg_covDeriv_alphaPiUp_eq_lineAlpha (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (p : Point × ℂ) (C : SpinIndex) :
    let L := alphaField g E a C p
    let dPi : SpinIndex → ℂ := if a then ![0, L.2] else ![-L.2, 0]
    let Bv := primedSpinConnDir g E p.1 L.1
    dPi + Bv.mulVec (alphaPiUp a p.2) =
      alphaLineAlpha Bv a p.2 • alphaPiUp a p.2 := by
  cases a <;> ext A' <;>
    (match A' with
    | 0 =>
      simp only [alphaField, alphaHorizLift, alphaSpinQuad, alphaLineAlpha, alphaPiUp, alphaPiLow,
        epsilonUpper, epsilonLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      ring
    | 1 =>
      simp only [alphaField, alphaHorizLift, alphaSpinQuad, alphaLineAlpha, alphaPiUp, alphaPiLow,
        epsilonUpper, epsilonLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

private theorem sg_alphaField_unique_of_theta_zero (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (p W : Point × ℂ)
    (hθ : alphaThetaForm g E a p W = 0) :
    W = alphaHorizLift g E a p W.1 := by
  refine Prod.ext rfl ?_
  simp only [alphaThetaForm, alphaHorizLift] at hθ ⊢
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hθ ⊢
  · linear_combination -hθ
  · linear_combination hθ

/-! ### Part 5: Main Theorem -/

theorem S_7_1_isometry_spin_gauge_lift_v1 (hODE : T_holo_linear_ode_family) :
    T_7_1_isometry_spin_gauge_lift := by
  intro g h E_g E_h ρ χ hρ hg_an hg_sym hh_an hh_sym hEg_an hEg0 hEg_orth
    hEh_an hEh0 hEh_orth hχ_an hχ0 hDχ0 hpb
  -- Step 1: Choose `r₀ ≤ ρ` where `χ` is analytic, maps into `ball 0 ρ`, and `pullback χ g = h`
  obtain ⟨r_pb, hr_pb, hpb_ball⟩ := Metric.eventually_nhds_iff.mp hpb
  obtain ⟨r_χa, hr_χa, hχ_an_ball⟩ := Metric.eventually_nhds_iff.mp hχ_an.eventually_analyticAt
  have hχ_map_ev : ∀ᶠ x in 𝓝 (0 : Point), χ x ∈ ball (0 : Point) ρ :=
    hχ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hχ0]; exact mem_ball_self hρ))
  obtain ⟨r_χm, hr_χm, hχ_map_ball⟩ := Metric.eventually_nhds_iff.mp hχ_map_ev
  let r₀ : ℝ := min ρ (min r_pb (min r_χa r_χm))
  have hr₀ : 0 < r₀ := lt_min hρ (lt_min hr_pb (lt_min hr_χa hr_χm))
  have hχ_an_r0 : AnalyticOnNhd ℂ χ (ball (0 : Point) r₀) := fun x hx =>
    hχ_an_ball (by
      have hx' : dist x 0 < r₀ := hx
      exact hx'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hχ_map_r0 : ∀ x ∈ ball (0 : Point) r₀, χ x ∈ ball (0 : Point) ρ := fun x hx =>
    hχ_map_ball (by
      have hx' : dist x 0 < r₀ := hx
      exact hx'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hpb_r0 : ∀ x ∈ ball (0 : Point) r₀, pullback χ g x = h x := fun x hx =>
    hpb_ball (by
      have hx' : dist x 0 < r₀ := hx
      exact hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  -- Step 2: Form `P x = (E_g (χ x))⁻¹ * jacobian χ x * E_h x` and lift via `sg_lift_so4_to_spin`
  let P : Point → Matrix Index Index ℂ := fun x => (E_g (χ x))⁻¹ * jacobian χ x * E_h x
  have hP_an : ∀ i j, AnalyticOnNhd ℂ (fun x => P x i j) (ball (0 : Point) r₀) := by
    intro i j x hx
    have hχx := hχ_map_r0 x hx
    have hEg_det : (E_g (χ x)).det ≠ 0 := (sg_orthonormal_det_ne_zero _ _ (hEg_orth _ hχx)).2
    have hEgi : AnalyticEntries (fun y => (E_g (χ y))⁻¹) x := fun a b =>
      (AnalyticMatrixInverse.analyticAt_inverse_component E_g
        (fun p q => hEg_an p q (χ x) hχx) hEg_det a b).comp (hχ_an_r0 x hx)
    have hJa : AnalyticEntries (jacobian χ) x := fun a b =>
      ActualCoordinateCalculus.jacobian_analytic_at χ x (hχ_an_r0 x hx) a b
    have hEhx : AnalyticEntries E_h x := fun a b =>
      hEh_an a b x (Metric.ball_subset_ball (min_le_left _ _) hx)
    exact analyticEntries_mul _ _ x (analyticEntries_mul _ _ x hEgi hJa) hEhx i j
  have hP0 : P 0 = 1 := by
    have hJ0 : jacobian χ 0 = 1 := by
      change LinearMap.toMatrix' (fderiv ℂ χ 0).toLinearMap = 1
      rw [hDχ0.fderiv]; exact LinearMap.toMatrix'_id
    have h1inv : (1 : Matrix Index Index ℂ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1 : Matrix Index Index ℂ)⁻¹,
        Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
    simp only [P, hχ0, hEg0, hEh0, hJ0, h1inv, Matrix.mul_one]
  have hP_orth : ∀ x ∈ ball (0 : Point) r₀, (P x)ᵀ * metric * P x = metric := by
    intro x hx
    have hχx := hχ_map_r0 x hx
    have hEg_det : (E_g (χ x)).det ≠ 0 := (sg_orthonormal_det_ne_zero _ _ (hEg_orth _ hχx)).2
    have hEg_inv : E_g (χ x) * (E_g (χ x))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEg_det)
    have hEq : E_g (χ x) * P x = jacobian χ x * E_h x := by
      simp only [P, ← Matrix.mul_assoc, hEg_inv, Matrix.one_mul]
    calc (P x)ᵀ * metric * P x
        = (P x)ᵀ * ((E_g (χ x))ᵀ * g (χ x) * E_g (χ x)) * P x := by rw [hEg_orth _ hχx]
      _ = (E_g (χ x) * P x)ᵀ * g (χ x) * (E_g (χ x) * P x) := by
          rw [Matrix.transpose_mul (E_g (χ x)) (P x)]; simp only [Matrix.mul_assoc]
      _ = (jacobian χ x * E_h x)ᵀ * g (χ x) * (jacobian χ x * E_h x) := by rw [hEq]
      _ = (E_h x)ᵀ * ((jacobian χ x)ᵀ * g (χ x) * jacobian χ x) * E_h x := by
          rw [Matrix.transpose_mul (jacobian χ x) (E_h x)]; simp only [Matrix.mul_assoc]
      _ = (E_h x)ᵀ * h x * E_h x := by rw [← pullback, hpb_r0 x hx]
      _ = metric := hEh_orth x (Metric.ball_subset_ball (min_le_left _ _) hx)
  obtain ⟨r_s, A, B, hr_s, hr_s_le, hA_an, hB_an, hA0, hB0, hAB⟩ :=
    sg_lift_so4_to_spin hODE P r₀ hr₀ hP_an hP0 hP_orth
  -- Step 3: Shrink `r₁ ≤ r_s` so `‖B x p q - (1 : SpinMatrix) p q‖ < 1 / 20` on `ball 0 r₁`
  have hB_near : ∀ᶠ x in 𝓝 (0 : Point), ∀ p q : SpinIndex, ‖B x p q - (1 : SpinMatrix) p q‖ < 1 / 20 := by
    rw [Filter.eventually_all]; intro p
    rw [Filter.eventually_all]; intro q
    have hc : ContinuousAt (fun x => B x p q) 0 := (hB_an p q 0 (mem_ball_self hr_s)).continuousAt
    have h0 : B 0 p q = (1 : SpinMatrix) p q := by rw [hB0]
    have hmem : Metric.ball ((1 : SpinMatrix) p q) (1 / 20 : ℝ) ∈ 𝓝 (B 0 p q) := by
      rw [h0]; exact Metric.ball_mem_nhds _ (by norm_num)
    exact Filter.Eventually.mono (hc.preimage_mem_nhds hmem) fun x hx => by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
  obtain ⟨r_b, hr_b, hB_ball⟩ := Metric.eventually_nhds_iff.mp hB_near
  let r₁ : ℝ := min r_s r_b
  have hr₁ : 0 < r₁ := lt_min hr_s hr_b
  have hr₁_le_rs : r₁ ≤ r_s := min_le_left _ _
  have hr₁_le_r0 : r₁ ≤ r₀ := hr₁_le_rs.trans hr_s_le
  have hr₁_le_ρ : r₁ ≤ ρ := hr₁_le_r0.trans (min_le_left _ _)
  have hsub_rs : ball (0 : Point) r₁ ⊆ ball (0 : Point) r_s := Metric.ball_subset_ball hr₁_le_rs
  have hsub_r0 : ball (0 : Point) r₁ ⊆ ball (0 : Point) r₀ := Metric.ball_subset_ball hr₁_le_r0
  have hsub_ρ : ball (0 : Point) r₁ ⊆ ball (0 : Point) ρ := Metric.ball_subset_ball hr₁_le_ρ
  -- Step 4: Verify `‖spinMobiusMult (B x) a ζ - 1‖ < 1 / 4` on `ball 0 r₁ × ball 0 4`
  have hμ_bound : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
      ‖spinMobiusMult (B p.1) a p.2 - 1‖ < 1 / 4 := by
    intro a p hx hζ
    have hBsm := hB_ball (by
      have hx' : dist p.1 0 < r₁ := hx
      exact hx'.trans_le (min_le_right _ _))
    have hζn : ‖p.2‖ < 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hζ
    cases a
    · have h11 : ‖B p.1 1 1 - 1‖ < 1 / 20 := by simpa [Matrix.one_apply] using hBsm 1 1
      have h10 : ‖B p.1 1 0‖ < 1 / 20 := by simpa [Matrix.one_apply] using hBsm 1 0
      calc ‖spinMobiusMult (B p.1) false p.2 - 1‖
          = ‖(B p.1 1 1 - 1) - B p.1 1 0 * p.2‖ := by
            simp only [spinMobiusMult, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
        _ ≤ ‖B p.1 1 1 - 1‖ + ‖B p.1 1 0 * p.2‖ := norm_sub_le _ _
        _ = ‖B p.1 1 1 - 1‖ + ‖B p.1 1 0‖ * ‖p.2‖ := by rw [norm_mul]
        _ < 1 / 20 + (1 / 20) * 4 := by
            have hmul : ‖B p.1 1 0‖ * ‖p.2‖ < (1 / 20 : ℝ) * 4 :=
              mul_lt_mul'' h10 hζn (norm_nonneg _) (norm_nonneg _)
            linarith
        _ = 1 / 4 := by norm_num
    · have h00 : ‖B p.1 0 0 - 1‖ < 1 / 20 := by simpa [Matrix.one_apply] using hBsm 0 0
      have h01 : ‖B p.1 0 1‖ < 1 / 20 := by simpa [Matrix.one_apply] using hBsm 0 1
      calc ‖spinMobiusMult (B p.1) true p.2 - 1‖
          = ‖(B p.1 0 0 - 1) - B p.1 0 1 * p.2‖ := by
            simp only [spinMobiusMult, ↓reduceIte]; congr 1; ring
        _ ≤ ‖B p.1 0 0 - 1‖ + ‖B p.1 0 1 * p.2‖ := norm_sub_le _ _
        _ = ‖B p.1 0 0 - 1‖ + ‖B p.1 0 1‖ * ‖p.2‖ := by rw [norm_mul]
        _ < 1 / 20 + (1 / 20) * 4 := by
            have hmul : ‖B p.1 0 1‖ * ‖p.2‖ < (1 / 20 : ℝ) * 4 :=
              mul_lt_mul'' h01 hζn (norm_nonneg _) (norm_nonneg _)
            linarith
        _ = 1 / 4 := by norm_num
  have hμ_ne : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
      spinMobiusMult (B p.1) a p.2 ≠ 0 := by
    intro a p hx hζ h0
    have hb := hμ_bound a p hx hζ
    rw [h0, zero_sub, norm_neg, norm_one] at hb
    linarith
  -- Step 5: Primed spin-connection gauge law
  have hB_conn_m : ∀ x ∈ ball (0 : Point) r₁, ∀ m : Index,
      primedSpinConn h E_h x m =
        (B x)⁻¹ * (∑ q : Index, jacobian χ x q m • primedSpinConn g E_g (χ x) q) * B x +
          (B x)⁻¹ * Matrix.of (fun p q => coordPartial m (fun y => B y p q) x) := by
    intro x hx m
    have hx_r0 := hsub_r0 hx
    have hx_rs := hsub_rs hx
    have hχx := hχ_map_r0 x hx_r0
    obtain ⟨hAdet, hBdet, hP_eq⟩ := hAB x hx_rs
    let Ω : Matrix Index Index ℂ := ∑ q : Index, jacobian χ x q m • frameConnMatrix g E_g (χ x) q
    have hlaw : frameConnMatrix h E_h x m = (P x)⁻¹ * Ω * P x + (P x)⁻¹ * matrixPartial m P x :=
      sg_frameConn_isometry_law g h E_g E_h χ x (hχ_an_r0 x hx_r0)
        (fun i j => hg_an i j (χ x) hχx)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hχx) hg_sym)
        (fun i j => hEg_an i j (χ x) hχx)
        (fun i j => hEh_an i j x (hsub_ρ hx))
        (hEg_orth _ hχx) (hEh_orth x (hsub_ρ hx))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_r0) hpb_r0) m
    have hP_ev : P =ᶠ[𝓝 x] (fun y => productMatrix (A y) (B y)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_rs) fun y hy => (hAB y hy).2.2
    have hP_part : matrixPartial m P x =
        matrixPartial m (fun y => productMatrix (A y) (B y)) x := partial_congr hP_ev m
    let dA : SpinMatrix := Matrix.of (fun p q => coordPartial m (fun y => A y p q) x)
    let dB : SpinMatrix := Matrix.of (fun p q => coordPartial m (fun y => B y p q) x)
    have hdAB : (productMatrix (A x) (B x))⁻¹ *
        matrixPartial m (fun y => productMatrix (A y) (B y)) x =
        tensorSum ((A x)⁻¹ * dA) ((B x)⁻¹ * dB) := by
      rw [sg_productMatrix_inv (A x) (B x) hAdet hBdet]
      have hpart : matrixPartial m (fun y => productMatrix (A y) (B y)) x =
          productMatrix dA (B x) + productMatrix (A x) dB := by
        ext ⟨a, a'⟩ ⟨b, b'⟩
        change coordPartial m (fun y => A y a b * B y a' b') x =
          dA a b * B x a' b' + A x a b * dB a' b'
        exact coordPartial_mul (fun y => A y a b) (fun y => B y a' b') x
          (hA_an a b x hx_rs).differentiableAt (hB_an a' b' x hx_rs).differentiableAt m
      rw [hpart, Matrix.mul_add, sg_productMatrix_mul, sg_productMatrix_mul,
        Matrix.nonsing_inv_mul (B x) (by rw [hBdet]; exact isUnit_one),
        Matrix.nonsing_inv_mul (A x) (by rw [hAdet]; exact isUnit_one)]
      ext ⟨a, a'⟩ ⟨b, b'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        simp [productMatrix, tensorSum]
    have hdetA_d : dA 0 0 * A x 1 1 + A x 0 0 * dA 1 1 -
        (dA 0 1 * A x 1 0 + A x 0 1 * dA 1 0) = 0 := by
      have hconst : (fun y => A y 0 0 * A y 1 1 - A y 0 1 * A y 1 0) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_rs) fun y hy => by
          simpa only [Matrix.det_fin_two] using (hAB y hy).1
      have h0 : coordPartial m (fun y => A y 0 0 * A y 1 1 - A y 0 1 * A y 1 0) x = 0 := by
        rw [coordPartial_congr hconst m, ActualSpinTaylor.coordPartial_eq_fderiv _ x (differentiableAt_const _) m,
          (hasFDerivAt_const (1 : ℂ) x).fderiv]; rfl
      rw [coordPartial_sub _ _ x
          ((hA_an 0 0 x hx_rs).differentiableAt.fun_mul (hA_an 1 1 x hx_rs).differentiableAt)
          ((hA_an 0 1 x hx_rs).differentiableAt.fun_mul (hA_an 1 0 x hx_rs).differentiableAt) m,
        coordPartial_mul _ _ x (hA_an 0 0 x hx_rs).differentiableAt (hA_an 1 1 x hx_rs).differentiableAt m,
        coordPartial_mul _ _ x (hA_an 0 1 x hx_rs).differentiableAt (hA_an 1 0 x hx_rs).differentiableAt m] at h0
      exact h0
    have hdA_tr : TraceFree ((A x)⁻¹ * dA) := sg_traceFree_inv_deriv (A x) dA hAdet hdetA_d
    have hΩ_skew : EtaSkew Ω := by
      intro i j
      have hsk : ∀ q : Index, EtaSkew (frameConnMatrix g E_g (χ x) q) := fun q =>
        sg_frameConnMatrix_etaSkew g E_g (χ x)
          (fun a b => hg_an a b (χ x) hχx)
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hχx) hg_sym)
          (fun a b => hEg_an a b (χ x) hχx)
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hχx) hEg_orth) q
      have hL : (∑ k : Index, metric k j * Ω k i) =
          ∑ q : Index, jacobian χ x q m * ∑ k : Index, metric k j * frameConnMatrix g E_g (χ x) q k i := by
        simp only [Ω, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro k _; ring
      have hR : (∑ k : Index, metric i k * Ω k j) =
          ∑ q : Index, jacobian χ x q m * ∑ k : Index, metric i k * frameConnMatrix g E_g (χ x) q k j := by
        simp only [Ω, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hL, hR, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro q _
      rw [← mul_add, hsk q i j, mul_zero]
    have hΩ_dec : Ω = tensorSum (alpha Ω) (beta Ω) := decomposition Ω hΩ_skew
    have hβΩ : beta Ω = ∑ q : Index, jacobian χ x q m • primedSpinConn g E_g (χ x) q := by
      ext p q'
      simp only [Ω, primedSpinConn, beta, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; ring
    have hhlaw' : frameConnMatrix h E_h x m =
        tensorSum ((A x)⁻¹ * alpha Ω * A x + (A x)⁻¹ * dA)
          ((B x)⁻¹ * beta Ω * B x + (B x)⁻¹ * dB) := by
      have hconj : (P x)⁻¹ * Ω * P x =
          tensorSum ((A x)⁻¹ * alpha Ω * A x) ((B x)⁻¹ * beta Ω * B x) := by
        conv_lhs => rw [hP_eq, sg_productMatrix_inv (A x) (B x) hAdet hBdet, hΩ_dec]
        exact sg_conj_tensorSum (A x) (B x) (alpha Ω) (beta Ω) hAdet hBdet
      have hterm2 : (P x)⁻¹ * matrixPartial m P x = tensorSum ((A x)⁻¹ * dA) ((B x)⁻¹ * dB) := by
        rw [hP_eq, hP_part]; exact hdAB
      rw [hlaw, hconj, hterm2]
      ext ⟨a, a'⟩ ⟨b, b'⟩
      simp only [tensorSum, Matrix.add_apply]; ring
    have htr1 : TraceFree ((A x)⁻¹ * alpha Ω * A x + (A x)⁻¹ * dA) := by
      unfold TraceFree
      simp only [Matrix.add_apply, Finset.sum_add_distrib]
      have ha1 := sg_traceFree_conj (A x) (alpha Ω) hAdet (trace_alpha Ω hΩ_skew)
      unfold TraceFree at ha1 hdA_tr
      rw [ha1, hdA_tr, add_zero]
    change beta (frameConnMatrix h E_h x m) = _
    rw [hhlaw', beta_tensorSum _ _ htr1, hβΩ]
  have hB_conn_dir : ∀ x ∈ ball (0 : Point) r₁, ∀ v : Point, ∀ p q : SpinIndex,
      (B x * primedSpinConnDir h E_h x v) p q =
        (primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x) p q +
          fderiv ℂ (fun y => B y p q) x v := by
    intro x hx v p q
    have hx_rs := hsub_rs hx
    have hBdet : (B x).det = 1 := (hAB x hx_rs).2.1
    have hBu : IsUnit (B x).det := by rw [hBdet]; exact isUnit_one
    have hBBi : B x * (B x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hBu
    have hdir : primedSpinConnDir h E_h x v =
        (B x)⁻¹ * primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x +
          (B x)⁻¹ * Matrix.of (fun r s => fderiv ℂ (fun y => B y r s) x v) := by
      unfold primedSpinConnDir
      simp_rw [hB_conn_m x hx, smul_add, Finset.sum_add_distrib]
      congr 1
      · have h1 : (∑ m : Index, v m • ((B x)⁻¹ *
            (∑ q' : Index, jacobian χ x q' m • primedSpinConn g E_g (χ x) q') * B x)) =
            (B x)⁻¹ * (∑ m : Index, v m •
              (∑ q' : Index, jacobian χ x q' m • primedSpinConn g E_g (χ x) q')) * B x := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          apply Finset.sum_congr rfl; intro m _
          rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [h1]; congr 2
        have hfx : ∀ q' : Index, fderiv ℂ χ x v q' = ∑ m : Index, v m * jacobian χ x q' m := by
          intro q'
          have hcomp : fderiv ℂ χ x v = ∑ m : Index, v m • fderiv ℂ χ x (Pi.single m (1 : ℂ)) := by
            conv_lhs => rw [pi_eq_sum_univ' v]
            simp only [map_sum, map_smul]
          rw [hcomp]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jacobian_apply]
        ext r s
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hfx, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q' _; ring
      · ext r s
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
          Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        have hfv : fderiv ℂ (fun y => B y k s) x v =
            ∑ m : Index, v m * coordPartial m (fun y => B y k s) x := by
          rw [clm_apply_coordinate_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x (hB_an k s x hx_rs).differentiableAt m,
            mul_comm]
        rw [hfv, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
    have hmul_dir : B x * primedSpinConnDir h E_h x v =
        primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x +
          Matrix.of (fun r s => fderiv ℂ (fun y => B y r s) x v) := by
      rw [hdir, Matrix.mul_add]
      congr 1
      · calc B x * ((B x)⁻¹ * primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x)
            = (B x * (B x)⁻¹) * (primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x) := by
                simp only [Matrix.mul_assoc]
          _ = primedSpinConnDir g E_g (χ x) (fderiv ℂ χ x v) * B x := by
                rw [hBBi, Matrix.one_mul]
      · rw [← Matrix.mul_assoc, hBBi, Matrix.one_mul]
    rw [hmul_dir, Matrix.add_apply, Matrix.of_apply]
  -- Step 6: Analyticity of `spinMobiusMult`, `spinMobius`, `spinIncidenceLift`
  have hμ_an : ∀ a : Bool, AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobiusMult (B p.1) a p.2)
      (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) := by
    intro a p ⟨hx, _⟩
    have hx_rs := hsub_rs hx
    cases a
    · exact ((hB_an 1 1 p.1 hx_rs).comp analyticAt_fst).sub
        (((hB_an 1 0 p.1 hx_rs).comp analyticAt_fst).mul analyticAt_snd)
    · exact ((hB_an 0 0 p.1 hx_rs).comp analyticAt_fst).sub
        (((hB_an 0 1 p.1 hx_rs).comp analyticAt_fst).mul analyticAt_snd)
  have hmob_an : ∀ a : Bool, AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobius (B p.1) a p.2)
      (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) := by
    intro a p hp
    have hx_rs := hsub_rs hp.1
    have hnum : AnalyticAt ℂ (fun q : Point × ℂ =>
        if a then B q.1 1 1 * q.2 - B q.1 1 0 else B q.1 0 0 * q.2 - B q.1 0 1) p := by
      cases a
      · exact (((hB_an 0 0 p.1 hx_rs).comp analyticAt_fst).mul analyticAt_snd).sub
          ((hB_an 0 1 p.1 hx_rs).comp analyticAt_fst)
      · exact (((hB_an 1 1 p.1 hx_rs).comp analyticAt_fst).mul analyticAt_snd).sub
          ((hB_an 1 0 p.1 hx_rs).comp analyticAt_fst)
    exact hnum.div (hμ_an a p hp) (hμ_ne a p hp.1 hp.2)
  have hΦ_an : ∀ a : Bool, AnalyticOnNhd ℂ (spinIncidenceLift χ B a)
      (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) := fun a p hp =>
    AnalyticAt.prod ((hχ_an_r0 p.1 (hsub_r0 hp.1)).comp analyticAt_fst) (hmob_an a p hp)
  -- Step 7: Assemble the main theorem
  refine ⟨r₁, A, B, hr₁, hr₁_le_ρ, fun x hx => hχ_an_r0 x (hsub_r0 hx),
    fun x hx => ⟨hχ_map_r0 x (hsub_r0 hx), hpb_r0 x (hsub_r0 hx)⟩,
    fun p q x hx => hA_an p q x (hsub_rs hx),
    fun p q x hx => hB_an p q x (hsub_rs hx),
    hA0, hB0, ?_, hB_conn_dir, fun a => ⟨hμ_an a, hmob_an a, hΦ_an a⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨hAdet, hBdet, hP_eq⟩ := hAB x (hsub_rs hx)
    have hχx := hχ_map_r0 x (hsub_r0 hx)
    have hEg_det : (E_g (χ x)).det ≠ 0 := (sg_orthonormal_det_ne_zero _ _ (hEg_orth _ hχx)).2
    have hEq : jacobian χ x * E_h x = E_g (χ x) * P x := by
      simp only [P, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEg_det), Matrix.one_mul]
    exact ⟨hAdet, hBdet, hEq.trans (by rw [hP_eq])⟩
  · intro a p hx hζ
    have hx_r0 := hsub_r0 hx
    have hx_rs := hsub_rs hx
    have hχx := hχ_map_r0 p.1 hx_r0
    obtain ⟨hAdet, hBdet, hP_eq⟩ := hAB p.1 hx_rs
    have hBdet2 : B p.1 0 0 * B p.1 1 1 - B p.1 0 1 * B p.1 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using hBdet
    have hμb := hμ_bound a p hx hζ
    have hμne := hμ_ne a p hx hζ
    have hdmob : deriv (fun ζ => spinMobius (B p.1) a ζ) p.2 = (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 2 := by
      cases a
      · have h1 : HasDerivAt (fun ζ : ℂ => B p.1 0 0 * ζ - B p.1 0 1) (B p.1 0 0) p.2 := by
          simpa only [mul_one] using ((hasDerivAt_id' p.2).const_mul (B p.1 0 0)).sub_const (B p.1 0 1)
        have h2 : HasDerivAt (fun ζ : ℂ => B p.1 1 1 - B p.1 1 0 * ζ) (-B p.1 1 0) p.2 := by
          simpa only [mul_one, zero_sub] using
            (hasDerivAt_const p.2 (B p.1 1 1)).fun_sub ((hasDerivAt_id' p.2).const_mul (B p.1 1 0))
        have hd := h1.div h2 hμne
        have hfn : (fun ζ => spinMobius (B p.1) false ζ) =
            (fun ζ => B p.1 0 0 * ζ - B p.1 0 1) / (fun ζ => B p.1 1 1 - B p.1 1 0 * ζ) := rfl
        rw [hfn, hd.deriv]
        simp only [spinMobiusMult, Bool.false_eq_true, ↓reduceIte] at hμne ⊢
        field_simp [hμne]
        linear_combination hBdet2
      · have h1 : HasDerivAt (fun ζ : ℂ => B p.1 1 1 * ζ - B p.1 1 0) (B p.1 1 1) p.2 := by
          simpa only [mul_one] using ((hasDerivAt_id' p.2).const_mul (B p.1 1 1)).sub_const (B p.1 1 0)
        have h2 : HasDerivAt (fun ζ : ℂ => B p.1 0 0 - B p.1 0 1 * ζ) (-B p.1 0 1) p.2 := by
          simpa only [mul_one, zero_sub] using
            (hasDerivAt_const p.2 (B p.1 0 0)).fun_sub ((hasDerivAt_id' p.2).const_mul (B p.1 0 1))
        have hd := h1.div h2 hμne
        have hfn : (fun ζ => spinMobius (B p.1) true ζ) =
            (fun ζ => B p.1 1 1 * ζ - B p.1 1 0) / (fun ζ => B p.1 0 0 - B p.1 0 1 * ζ) := rfl
        rw [hfn, hd.deriv]
        simp only [spinMobiusMult, ↓reduceIte] at hμne ⊢
        field_simp [hμne]
        linear_combination hBdet2
    have hdual : (∑ A' : SpinIndex, ((B p.1).mulVec (alphaDualSpinor a)) A' *
        alphaPiLow a (spinMobius (B p.1) a p.2) A') = (spinMobiusMult (B p.1) a p.2)⁻¹ := by
      cases a <;>
        simp only [alphaDualSpinor, alphaPiLow, spinMobius, spinMobiusMult, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_ne_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hμne ⊢ <;>
        (field_simp [hμne]; linear_combination hBdet2)
    have hfd_Φ_fst : ∀ W : Point × ℂ,
        (fderiv ℂ (spinIncidenceLift χ B a) p W).1 = fderiv ℂ χ p.1 W.1 := by
      intro W
      have h1 := ((hχ_an_r0 p.1 hx_r0).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        (hmob_an a p ⟨hx, hζ⟩).differentiableAt.hasFDerivAt
      change (fderiv ℂ (fun q : Point × ℂ => ((χ ∘ Prod.fst) q, spinMobius (B q.1) a q.2)) p W).1 = _
      rw [h1.fderiv]; rfl
    have hfd_Φ_snd : ∀ W : Point × ℂ,
        (fderiv ℂ (spinIncidenceLift χ B a) p W).2 =
          fderiv ℂ (fun q : Point × ℂ => spinMobius (B q.1) a q.2) p W := by
      intro W
      have h1 := ((hχ_an_r0 p.1 hx_r0).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        (hmob_an a p ⟨hx, hζ⟩).differentiableAt.hasFDerivAt
      change (fderiv ℂ (fun q : Point × ℂ => ((χ ∘ Prod.fst) q, spinMobius (B q.1) a q.2)) p W).2 = _
      rw [h1.fderiv]; rfl
    have hdiff_Bpi : ∀ W : Point × ℂ,
        let dPi_q : SpinIndex → ℂ := if a then ![0, W.2] else ![-W.2, 0]
        let dζ' : ℂ := (fderiv ℂ (spinIncidenceLift χ B a) p W).2
        let dPi_W : SpinIndex → ℂ := if a then ![0, dζ'] else ![-dζ', 0]
        let dμ : ℂ := fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p W
        let dB_vec : SpinIndex → ℂ := fun r =>
          ∑ s : SpinIndex, fderiv ℂ (fun y => B y r s) p.1 W.1 * alphaPiUp a p.2 s
        dB_vec + (B p.1).mulVec dPi_q =
          dμ • alphaPiUp a (spinMobius (B p.1) a p.2) +
            spinMobiusMult (B p.1) a p.2 • dPi_W := by
      intro W
      have hopen : IsOpen (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) := isOpen_ball.prod isOpen_ball
      have hB_df : ∀ r s : SpinIndex,
          HasFDerivAt (fun q : Point × ℂ => B q.1 r s)
            ((fderiv ℂ (fun y => B y r s) p.1).comp (ContinuousLinearMap.fst ℂ Point ℂ)) p :=
        fun r s => (hB_an r s p.1 hx_rs).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst
      have hμ_df : HasFDerivAt (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2)
          (fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p) p :=
        (hμ_an a p ⟨hx, hζ⟩).differentiableAt.hasFDerivAt
      have hmob_df : HasFDerivAt (fun q : Point × ℂ => spinMobius (B q.1) a q.2)
          (fderiv ℂ (fun q : Point × ℂ => spinMobius (B q.1) a q.2) p) p :=
        (hmob_an a p ⟨hx, hζ⟩).differentiableAt.hasFDerivAt
      have hLHS_eq : ∀ r : SpinIndex,
          (fun q : Point × ℂ => (B q.1).mulVec (alphaPiUp a q.2) r) =ᶠ[𝓝 p]
          (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2 *
            alphaPiUp a (spinMobius (B q.1) a q.2) r) := by
        intro r
        filter_upwards [hopen.mem_nhds ⟨hx, hζ⟩] with q hq
        exact congrFun (sg_B_mulVec_alphaPiUp (B q.1) a q.2 (hμ_ne a q hq.1 hq.2)) r
      have hfstW : (ContinuousLinearMap.fst ℂ Point ℂ) W = W.1 := rfl
      have hsndW : (ContinuousLinearMap.snd ℂ Point ℂ) W = W.2 := rfl
      ext r
      rw [hfd_Φ_snd W]
      cases a
      · match r with
        | 0 =>
          have heq_f := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L W) (hLHS_eq 0).fderiv_eq
          have hL := ((hB_df 0 0).mul hasFDerivAt_snd.neg).add (hB_df 0 1)
          have hLfn : (fun q : Point × ℂ => (B q.1).mulVec (alphaPiUp false q.2) 0) =
              (fun q : Point × ℂ => B q.1 0 0) * (-Prod.snd) + (fun q : Point × ℂ => B q.1 0 1) := by
            funext q
            simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
              Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
              Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
            ring
          have hR := hμ_df.mul hmob_df.neg
          have hRfn : (fun q : Point × ℂ => spinMobiusMult (B q.1) false q.2 *
                alphaPiUp false (spinMobius (B q.1) false q.2) 0) =
              (fun q : Point × ℂ => spinMobiusMult (B q.1) false q.2) *
                (-(fun q : Point × ℂ => spinMobius (B q.1) false q.2)) := by
            funext q
            simp only [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
              Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
              Pi.mul_apply, Pi.neg_apply]; ring
          rw [hLfn, hRfn, hL.fderiv, hR.fderiv] at heq_f
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two, Bool.false_eq_true,
            ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, add_apply, smul_apply, neg_apply,
            ContinuousLinearMap.comp_apply, hfstW, hsndW] at heq_f ⊢
          linear_combination heq_f
        | 1 =>
          have heq_f := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L W) (hLHS_eq 1).fderiv_eq
          have hL := ((hB_df 1 0).mul hasFDerivAt_snd.neg).add (hB_df 1 1)
          have hLfn : (fun q : Point × ℂ => (B q.1).mulVec (alphaPiUp false q.2) 1) =
              (fun q : Point × ℂ => B q.1 1 0) * (-Prod.snd) + (fun q : Point × ℂ => B q.1 1 1) := by
            funext q
            simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
              Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
              Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
            ring
          have hRfn : (fun q : Point × ℂ => spinMobiusMult (B q.1) false q.2 *
                alphaPiUp false (spinMobius (B q.1) false q.2) 1) =
              fun q => spinMobiusMult (B q.1) false q.2 := by
            funext q
            simp only [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
              Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_ne_zero]; ring
          rw [hLfn, hRfn, hL.fderiv, hμ_df.fderiv] at heq_f
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two, Bool.false_eq_true,
            ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, add_apply, smul_apply, neg_apply,
            ContinuousLinearMap.comp_apply, hfstW, hsndW] at heq_f ⊢
          linear_combination heq_f
      · match r with
        | 0 =>
          have heq_f := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L W) (hLHS_eq 0).fderiv_eq
          have hL := (hB_df 0 0).neg.add ((hB_df 0 1).mul hasFDerivAt_snd)
          have hLfn : (fun q : Point × ℂ => (B q.1).mulVec (alphaPiUp true q.2) 0) =
              (-(fun q : Point × ℂ => B q.1 0 0)) + (fun q : Point × ℂ => B q.1 0 1) * Prod.snd := by
            funext q
            simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
              Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
              Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
            ring
          have hRfn : (fun q : Point × ℂ => spinMobiusMult (B q.1) true q.2 *
                alphaPiUp true (spinMobius (B q.1) true q.2) 0) =
              -(fun q : Point × ℂ => spinMobiusMult (B q.1) true q.2) := by
            funext q
            simp only [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
              ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Pi.neg_apply]; ring
          rw [hLfn, hRfn, hL.fderiv, hμ_df.neg.fderiv] at heq_f
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
            ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, add_apply, smul_apply, neg_apply,
            ContinuousLinearMap.comp_apply, hfstW, hsndW] at heq_f ⊢
          linear_combination heq_f
        | 1 =>
          have heq_f := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L W) (hLHS_eq 1).fderiv_eq
          have hL := (hB_df 1 0).neg.add ((hB_df 1 1).mul hasFDerivAt_snd)
          have hLfn : (fun q : Point × ℂ => (B q.1).mulVec (alphaPiUp true q.2) 1) =
              (-(fun q : Point × ℂ => B q.1 1 0)) + (fun q : Point × ℂ => B q.1 1 1) * Prod.snd := by
            funext q
            simp only [Matrix.mulVec, dotProduct, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
              Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
              Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
            ring
          have hR := hμ_df.mul hmob_df
          have hRfn : (fun q : Point × ℂ => spinMobiusMult (B q.1) true q.2 *
                alphaPiUp true (spinMobius (B q.1) true q.2) 1) =
              (fun q : Point × ℂ => spinMobiusMult (B q.1) true q.2) *
                (fun q : Point × ℂ => spinMobius (B q.1) true q.2) := by
            funext q
            simp only [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
              ↓reduceIte, Fin.isValue, one_ne_zero, Pi.mul_apply]; ring
          rw [hLfn, hRfn, hL.fderiv, hR.fderiv] at heq_f
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two,
            ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, add_apply, smul_apply, neg_apply,
            ContinuousLinearMap.comp_apply, hfstW, hsndW] at heq_f ⊢
          linear_combination heq_f
    have hcov_trans : ∀ W : Point × ℂ,
        let dPi_q : SpinIndex → ℂ := if a then ![0, W.2] else ![-W.2, 0]
        let W' := fderiv ℂ (spinIncidenceLift χ B a) p W
        let dPi_W : SpinIndex → ℂ := if a then ![0, W'.2] else ![-W'.2, 0]
        let dμ : ℂ := fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p W
        let Bq := primedSpinConnDir h E_h p.1 W.1
        let Bg := primedSpinConnDir g E_g (χ p.1) W'.1
        (B p.1).mulVec (dPi_q + Bq.mulVec (alphaPiUp a p.2)) =
          dμ • alphaPiUp a (spinMobius (B p.1) a p.2) +
            spinMobiusMult (B p.1) a p.2 • (dPi_W + Bg.mulVec (alphaPiUp a (spinMobius (B p.1) a p.2))) := by
      intro W
      dsimp only
      have h1 : (B p.1).mulVec ((primedSpinConnDir h E_h p.1 W.1).mulVec (alphaPiUp a p.2)) =
          (primedSpinConnDir g E_g (χ p.1) (fderiv ℂ (spinIncidenceLift χ B a) p W).1).mulVec
            ((B p.1).mulVec (alphaPiUp a p.2)) +
          (fun r => ∑ s : SpinIndex, fderiv ℂ (fun y => B y r s) p.1 W.1 * alphaPiUp a p.2 s) := by
        ext r
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfd_Φ_fst W]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, hB_conn_dir p.1 hx W.1, add_mul,
          Finset.sum_add_distrib]
      rw [Matrix.mulVec_add, h1, sg_B_mulVec_alphaPiUp (B p.1) a p.2 hμne, Matrix.mulVec_smul]
      have hd := hdiff_Bpi W
      dsimp only at hd
      calc (B p.1).mulVec (if a = true then ![0, W.2] else ![-W.2, 0]) +
              (spinMobiusMult (B p.1) a p.2 •
                (primedSpinConnDir g E_g (χ p.1) (fderiv ℂ (spinIncidenceLift χ B a) p W).1).mulVec
                  (alphaPiUp a (spinMobius (B p.1) a p.2)) +
                fun r => ∑ s : SpinIndex, fderiv ℂ (fun y => B y r s) p.1 W.1 * alphaPiUp a p.2 s)
          = ((fun r => ∑ s : SpinIndex, fderiv ℂ (fun y => B y r s) p.1 W.1 * alphaPiUp a p.2 s) +
              (B p.1).mulVec (if a = true then ![0, W.2] else ![-W.2, 0])) +
              spinMobiusMult (B p.1) a p.2 •
                (primedSpinConnDir g E_g (χ p.1) (fderiv ℂ (spinIncidenceLift χ B a) p W).1).mulVec
                  (alphaPiUp a (spinMobius (B p.1) a p.2)) := by abel
        _ = (fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p W •
              alphaPiUp a (spinMobius (B p.1) a p.2) +
              spinMobiusMult (B p.1) a p.2 •
                (if a = true then ![0, (fderiv ℂ (spinIncidenceLift χ B a) p W).2]
                  else ![-(fderiv ℂ (spinIncidenceLift χ B a) p W).2, 0])) +
              spinMobiusMult (B p.1) a p.2 •
                (primedSpinConnDir g E_g (χ p.1) (fderiv ℂ (spinIncidenceLift χ B a) p W).1).mulVec
                  (alphaPiUp a (spinMobius (B p.1) a p.2)) := by rw [hd]
        _ = fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p W •
              alphaPiUp a (spinMobius (B p.1) a p.2) +
              spinMobiusMult (B p.1) a p.2 •
                ((if a = true then ![0, (fderiv ℂ (spinIncidenceLift χ B a) p W).2]
                  else ![-(fderiv ℂ (spinIncidenceLift χ B a) p W).2, 0]) +
                  (primedSpinConnDir g E_g (χ p.1) (fderiv ℂ (spinIncidenceLift χ B a) p W).1).mulVec
                    (alphaPiUp a (spinMobius (B p.1) a p.2))) := by rw [smul_add]; abel
    have htheta_law : ∀ W : Point × ℂ,
        alphaThetaForm h E_h a p W =
          spinMobiusMult (B p.1) a p.2 ^ 2 *
            alphaThetaForm g E_g a (spinIncidenceLift χ B a p)
              (fderiv ℂ (spinIncidenceLift χ B a) p W) := by
      intro W
      rw [sg_alphaThetaForm_eq_neg_epsilonPair h E_h a p W,
        sg_alphaThetaForm_eq_neg_epsilonPair g E_g a (spinIncidenceLift χ B a p)
          (fderiv ℂ (spinIncidenceLift χ B a) p W)]
      dsimp only [spinIncidenceLift]
      rw [← sg_epsilonPair_preserved_mat (B p.1) hBdet, sg_B_mulVec_alphaPiUp (B p.1) a p.2 hμne,
        hcov_trans W, sg_epsilonPair_add_right, sg_epsilonPair_smul_left, sg_epsilonPair_smul_left,
        sg_epsilonPair_smul_right, sg_epsilonPair_smul_right, sg_epsilonPair_self]
      ring
    have hfield_law : ∀ C : SpinIndex,
        fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p) =
          spinMobiusMult (B p.1) a p.2 •
            ∑ D : SpinIndex, A p.1 D C •
              alphaField g E_g a D (spinIncidenceLift χ B a p) := by
      intro C
      have hθ0 : alphaThetaForm h E_h a p (alphaField h E_h a C p) = 0 := by
        simp only [alphaThetaForm, alphaField, alphaHorizLift]
        cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      have hθW : alphaThetaForm g E_g a (spinIncidenceLift χ B a p)
          (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)) = 0 := by
        have ht := htheta_law (alphaField h E_h a C p)
        rw [hθ0] at ht
        exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero 2 hμne)
      have hhoriz := sg_alphaField_unique_of_theta_zero g E_g a (spinIncidenceLift χ B a p)
        (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)) hθW
      have hfst_eq : (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1 =
          spinMobiusMult (B p.1) a p.2 •
            ∑ D : SpinIndex, A p.1 D C •
              alphaSpaceVec E_g a D (spinIncidenceLift χ B a p) := by
        rw [hfd_Φ_fst]
        have hJ_mul : fderiv ℂ χ p.1 (alphaField h E_h a C p).1 =
            (jacobian χ p.1).mulVec (alphaSpaceVec E_h a C p) := by
          change fderiv ℂ χ p.1 (alphaSpaceVec E_h a C p) =
            (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ χ p.1).toLinearMap)) (alphaSpaceVec E_h a C p)
          rw [Matrix.toLin'_toMatrix']; rfl
        have hEg_det : (E_g (χ p.1)).det ≠ 0 := (sg_orthonormal_det_ne_zero _ _ (hEg_orth _ hχx)).2
        have hJEh : jacobian χ p.1 * E_h p.1 = E_g (χ p.1) * productMatrix (A p.1) (B p.1) := by
          have h1 : jacobian χ p.1 * E_h p.1 = E_g (χ p.1) * P p.1 := by
            simp only [P, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hEg_det), Matrix.one_mul]
          rw [h1, hP_eq]
        rw [hJ_mul]
        unfold alphaSpaceVec
        rw [Matrix.mulVec_mulVec, hJEh, ← Matrix.mulVec_mulVec]
        have hvec : (productMatrix (A p.1) (B p.1)).mulVec
              (fun idx : Index => if idx.1 = C then alphaPiUp a p.2 idx.2 else 0) =
            spinMobiusMult (B p.1) a p.2 • ∑ D : SpinIndex, A p.1 D C •
              (fun idx : Index => if idx.1 = D then alphaPiUp a (spinMobius (B p.1) a p.2) idx.2 else 0) := by
          ext ⟨D, D'⟩
          have hBp := congrFun (sg_B_mulVec_alphaPiUp (B p.1) a p.2 hμne) D'
          simp only [Matrix.mulVec, dotProduct, productMatrix, Fintype.sum_prod_type,
            Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hBp ⊢
          have hL : (∑ a_1 : SpinIndex, ∑ b_1 : SpinIndex,
              A p.1 D a_1 * B p.1 D' b_1 * if a_1 = C then alphaPiUp a p.2 b_1 else 0) =
              A p.1 D C * (∑ b_1 : SpinIndex, B p.1 D' b_1 * alphaPiUp a p.2 b_1) := by
            rw [Finset.sum_eq_single C]
            · simp only [↓reduceIte, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b' _; ring
            · intro E _ hEC
              apply Finset.sum_eq_zero; intro b' _; simp [hEC]
            · intro h; exact absurd (Finset.mem_univ C) h
          have hR : (∑ x : SpinIndex, A p.1 x C *
              if D = x then alphaPiUp a (spinMobius (B p.1) a p.2) D' else 0) =
              A p.1 D C * alphaPiUp a (spinMobius (B p.1) a p.2) D' := by
            rw [Finset.sum_eq_single D]
            · simp only [↓reduceIte]
            · intro E _ hED; simp [hED.symm]
            · intro h; exact absurd (Finset.mem_univ D) h
          rw [hL, hR, hBp]; ring
        rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_sum]
        congr 1; apply Finset.sum_congr rfl; intro D _
        rw [Matrix.mulVec_smul]; rfl
      have hlin : ∀ (c : ℂ) (v : Point),
          alphaHorizLift g E_g a (spinIncidenceLift χ B a p) (c • v) =
            c • alphaHorizLift g E_g a (spinIncidenceLift χ B a p) v := by
        intro c v
        refine Prod.ext rfl ?_
        simp only [alphaHorizLift, primedSpinConnDir, alphaSpinQuad, Pi.smul_apply, smul_eq_mul,
          Prod.smul_snd]
        have hsc : (∑ m : Index, (c * v m) • primedSpinConn g E_g (χ p.1) m) =
            c • primedSpinConnDir g E_g (χ p.1) v := by
          unfold primedSpinConnDir
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro m _; rw [mul_smul]
        change (if a then (-1 : ℂ) else 1) *
            ∑ A', ∑ B', alphaPiLow a (spinMobius (B p.1) a p.2) A' *
              (∑ m : Index, (c * v m) • primedSpinConn g E_g (χ p.1) m) A' B' *
              alphaPiUp a (spinMobius (B p.1) a p.2) B' =
          c * ((if a then (-1 : ℂ) else 1) *
            ∑ A', ∑ B', alphaPiLow a (spinMobius (B p.1) a p.2) A' *
              primedSpinConnDir g E_g (χ p.1) v A' B' *
              alphaPiUp a (spinMobius (B p.1) a p.2) B')
        rw [hsc]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm c, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro A' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro B' _; ring
      have hadd : ∀ (v₁ v₂ : Point),
          alphaHorizLift g E_g a (spinIncidenceLift χ B a p) (v₁ + v₂) =
            alphaHorizLift g E_g a (spinIncidenceLift χ B a p) v₁ +
              alphaHorizLift g E_g a (spinIncidenceLift χ B a p) v₂ := by
        intro v₁ v₂
        refine Prod.ext rfl ?_
        simp only [alphaHorizLift, primedSpinConnDir, alphaSpinQuad, Pi.add_apply, Prod.snd_add]
        have had : (∑ m : Index, (v₁ m + v₂ m) • primedSpinConn g E_g (χ p.1) m) =
            primedSpinConnDir g E_g (χ p.1) v₁ + primedSpinConnDir g E_g (χ p.1) v₂ := by
          unfold primedSpinConnDir
          simp_rw [add_smul]; rw [Finset.sum_add_distrib]
        change (if a then (-1 : ℂ) else 1) *
            ∑ A', ∑ B', alphaPiLow a (spinMobius (B p.1) a p.2) A' *
              (∑ m : Index, (v₁ m + v₂ m) • primedSpinConn g E_g (χ p.1) m) A' B' *
              alphaPiUp a (spinMobius (B p.1) a p.2) B' = _
        rw [had, ← mul_add]
        congr 1
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        rfl
      rw [hhoriz, hfst_eq, hlin, Fin.sum_univ_two, hadd, hlin, hlin, Fin.sum_univ_two]
      rfl
    have hline_law : ∀ C : SpinIndex,
        fderiv ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) a q.2) p (alphaField h E_h a C p) +
          spinMobiusMult (B p.1) a p.2 *
            alphaLineAlpha
              (primedSpinConnDir g E_g (χ p.1)
                (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1)
              a (spinMobius (B p.1) a p.2) =
          alphaLineAlpha (primedSpinConnDir h E_h p.1 (alphaSpaceVec E_h a C p)) a p.2 *
            spinMobiusMult (B p.1) a p.2 := by
      intro C
      have hcov := hcov_trans (alphaField h E_h a C p)
      dsimp only at hcov
      have hL_q := sg_covDeriv_alphaPiUp_eq_lineAlpha h E_h a p C
      dsimp only at hL_q
      rw [hL_q, Matrix.mulVec_smul, sg_B_mulVec_alphaPiUp (B p.1) a p.2 hμne, smul_smul] at hcov
      have hL_W : (if a then ![(0 : ℂ), (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).2]
            else ![-(fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).2, 0]) +
          (primedSpinConnDir g E_g (χ p.1)
            (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1).mulVec
            (alphaPiUp a (spinMobius (B p.1) a p.2)) =
          alphaLineAlpha
            (primedSpinConnDir g E_g (χ p.1)
              (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1)
            a (spinMobius (B p.1) a p.2) •
            alphaPiUp a (spinMobius (B p.1) a p.2) := by
        have hθ0 : alphaThetaForm h E_h a p (alphaField h E_h a C p) = 0 := by
          simp only [alphaThetaForm, alphaField, alphaHorizLift]
          cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
        have hθW : alphaThetaForm g E_g a (spinIncidenceLift χ B a p)
            (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)) = 0 := by
          have ht := htheta_law (alphaField h E_h a C p)
          rw [hθ0] at ht
          exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero 2 hμne)
        have hW2 : (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).2 =
            (if a then (-1 : ℂ) else 1) *
              alphaSpinQuad (primedSpinConnDir g E_g (χ p.1)
                (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)).1)
                a (spinMobius (B p.1) a p.2) :=
          congrArg Prod.snd (sg_alphaField_unique_of_theta_zero g E_g a (spinIncidenceLift χ B a p)
            (fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_h a C p)) hθW)
        cases a <;> ext A' <;>
          (match A' with
          | 0 =>
            simp only [hW2, alphaSpinQuad, alphaLineAlpha, alphaPiUp, alphaPiLow, epsilonUpper,
              epsilonLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.false_eq_true,
              ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Matrix.cons_val_zero]
            ring
          | 1 =>
            simp only [hW2, alphaSpinQuad, alphaLineAlpha, alphaPiUp, alphaPiLow, epsilonUpper,
              epsilonLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.false_eq_true,
              ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring)
      rw [hL_W, smul_smul, ← add_smul] at hcov
      have hfst_L : (alphaField h E_h a C p).1 = alphaSpaceVec E_h a C p := rfl
      rw [hfst_L] at hcov
      cases a
      · have h1 := congrFun hcov 1
        simp only [Pi.smul_apply, smul_eq_mul, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
          Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_ne_zero] at h1
        linear_combination -h1
      · have h0 := congrFun hcov 0
        simp only [Pi.smul_apply, smul_eq_mul, alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower,
          Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero] at h0
        linear_combination h0
    exact ⟨hμb, hμne, hdmob, hdual, htheta_law, hfield_law, hline_law⟩
  · intro x ζ hx hζ hζne hζi
    have hμf : spinMobiusMult (B x) false ζ ≠ 0 := hμ_ne false (x, ζ) hx hζ
    have hμt : spinMobiusMult (B x) true ζ⁻¹ ≠ 0 := hμ_ne true (x, ζ⁻¹) hx hζi
    have hnum_ne : B x 0 0 * ζ - B x 0 1 ≠ 0 := by
      have heq : B x 0 0 * ζ - B x 0 1 = ζ * spinMobiusMult (B x) true ζ⁻¹ := by
        simp only [spinMobiusMult, ↓reduceIte]; field_simp [hζne]
      rw [heq]; exact mul_ne_zero hζne hμt
    have hmob_ne : spinMobius (B x) false ζ ≠ 0 := by
      simp only [spinMobius, Bool.false_eq_true, ↓reduceIte]
      exact div_ne_zero hnum_ne hμf
    refine ⟨hmob_ne, ?_, ?_⟩
    · simp only [spinMobius, spinMobiusMult, Bool.false_eq_true, ↓reduceIte] at hμf hμt hnum_ne ⊢
      field_simp [hμf, hμt, hnum_ne, hζne]
    · simp only [spinMobius, spinMobiusMult, Bool.false_eq_true, ↓reduceIte] at hμf ⊢
      field_simp [hμf, hζne]

end ProjectiveTwistorEinsteinGerms.Cards
