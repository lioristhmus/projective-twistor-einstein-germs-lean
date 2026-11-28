module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_spin_frame_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_radial_frame_eq_of_same_metric
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stage 1 Proof of Card 2A (`S_6_3_radial_spin_frame_lift_v1_v1`)

Proves `T_6_3_radial_spin_frame_lift_v1` using only the three closed Stage 1 cards
`T_4_1_christoffel_cauchy_bound`, `T_holo_linear_ode_family`, and
`T_4_2_physical_radial_frame_eq_of_same_metric`, plus verified core modules in the `p41l32` profile.
All helper definitions and lemmas are `private` so that only the target theorem is exported.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open MetricFrameConnection SpinConnectionAlgebra MultiParameterNativeJets
open scoped Topology BigOperators Matrix

/-! ### Part 0: Self-Contained Solder & Spin Calculus Helpers (Verified Profile Only) -/

private theorem rsf_solder_congruence (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a) :
    (solderMatrix M).transpose * M * solderMatrix M = FixedTangent.metric := by
  ext i j
  calc ((solderMatrix M).transpose * M * solderMatrix M) i j
      = MetricFrameOperations.pair M (fun a => solderMatrix M a i) (fun b => solderMatrix M b j) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, MetricFrameOperations.pair]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = FixedTangent.metric i j :=
        (MetricSolder.solder_pair M hD hM (Pi.single i 1) (Pi.single j 1)).trans
          (MetricFrameConnection.pair_single FixedTangent.metric i j)

private theorem rsf_tensorSum_mul (A B P Q : SpinMatrix) :
    tensorSum A B * spinTensorMatrix P Q =
      spinTensorMatrix (A * P) Q + spinTensorMatrix P (B * Q) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    norm_num [Matrix.mul_apply, tensorSum, spinTensorMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private def rsf_directional (B : Point → Matrix Index Index ℂ) (x v : Point) :
    Matrix Index Index ℂ :=
  fun i j => fderiv ℂ (fun z => B z i j) x v

private theorem rsf_directional_mul (B T : Point → Matrix Index Index ℂ) (x v : Point)
    (hB : ∀ i j, DifferentiableAt ℂ (fun z => B z i j) x)
    (hT : ∀ i j, DifferentiableAt ℂ (fun z => T z i j) x) :
    rsf_directional (fun z => B z * T z) x v =
      rsf_directional B x v * T x + B x * rsf_directional T x v := by
  ext i j
  change fderiv ℂ (fun z => ∑ k, B z i k * T z k j) x v = _
  have hs := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hB i k).hasFDerivAt.fun_mul (hT k j).hasFDerivAt)
  have he := congrArg (fun L : Point →L[ℂ] ℂ => L v) hs.fderiv
  calc fderiv ℂ (fun z => ∑ k, B z i k * T z k j) x v
      = ∑ k, (B x i k • fderiv ℂ (fun z => T z k j) x +
          T x k j • fderiv ℂ (fun z => B z i k) x) v := by
        simpa only [FunLike.coe_sum, Finset.sum_apply] using he
    _ = ∑ k, (B x i k * fderiv ℂ (fun z => T z k j) x v +
          T x k j * fderiv ℂ (fun z => B z i k) x v) := rfl
    _ = ∑ k, (fderiv ℂ (fun z => B z i k) x v * T x k j +
          B x i k * fderiv ℂ (fun z => T z k j) x v) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [Matrix.add_apply, Matrix.mul_apply, rsf_directional, Finset.sum_add_distrib]

private def rsf_radial (K : Index → Matrix Index Index ℂ) (x : Point) : Matrix Index Index ℂ :=
  ∑ a, x a • K a

private def rsf_coordinateConnection (g inverse : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ :=
  fun m n => connection g inverse x a n m

private def rsf_coordinateSolderDerivative (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ :=
  fun m i => coordPartial a (fun z => solderMatrix (g z) m i) x

private theorem rsf_directional_coordinates (f : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) :
    fderiv ℂ f x x = ∑ a, x a * coordPartial a f x := by
  have hb : (∑ a : Index, x a • Pi.single a (1 : ℂ)) = x := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc fderiv ℂ f x x
      = fderiv ℂ f x (∑ a : Index, x a • Pi.single a (1 : ℂ)) := congrArg _ hb.symm
    _ = ∑ a, x a * fderiv ℂ f x (Pi.single a (1 : ℂ)) := by simp
    _ = ∑ a, x a * coordPartial a f x :=
        Finset.sum_congr rfl fun a _ => by rw [ActualSpinTaylor.coordPartial_eq_fderiv f x hf a]

private theorem rsf_solder_radial_connection (g inverse : MetricField) (x : Point)
    (hD : IndefiniteMetricFrame.Admissible (g x)) (hM : ∀ b c, g x b c = g x c b)
    (hB : ∀ i j, DifferentiableAt ℂ (fun z => solderMatrix (g z) i j) x) :
    solderMatrix (g x) * rsf_radial (frameConnection g inverse x) x =
      rsf_directional (fun z => solderMatrix (g z)) x x +
        rsf_radial (rsf_coordinateConnection g inverse x) x * solderMatrix (g x) := by
  have hsd : rsf_directional (fun z => solderMatrix (g z)) x x =
      rsf_radial (rsf_coordinateSolderDerivative g x) x := by
    ext i j
    simpa only [rsf_directional, rsf_radial, rsf_coordinateSolderDerivative, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using
      rsf_directional_coordinates (fun z => solderMatrix (g z) i j) x (hB i j)
  have hsc : ∀ a : Index, solderMatrix (g x) * frameConnection g inverse x a =
      rsf_coordinateSolderDerivative g x a +
        rsf_coordinateConnection g inverse x a * solderMatrix (g x) := fun a => by
    unfold frameConnection
    rw [← Matrix.mul_assoc, solderMatrix_mul_inverse (g x) hD hM, Matrix.one_mul]
    rfl
  rw [hsd]
  simp only [rsf_radial, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul]
  simp_rw [hsc, smul_add]
  rw [Finset.sum_add_distrib]

private theorem rsf_product_radial_parallel (B T : Point → Matrix Index Index ℂ)
    (Ω Γ : Matrix Index Index ℂ) (x : Point)
    (hB : ∀ i j, DifferentiableAt ℂ (fun z => B z i j) x)
    (hT : ∀ i j, DifferentiableAt ℂ (fun z => T z i j) x)
    (hIntertwine : B x * Ω = rsf_directional B x x + Γ * B x)
    (hEuler : rsf_directional T x x = -(Ω * T x)) :
    rsf_directional (fun z => B z * T z) x x + Γ * (B x * T x) = 0 := by
  rw [rsf_directional_mul B T x x hB hT, hEuler]
  calc (rsf_directional B x x * T x + B x * -(Ω * T x)) + Γ * (B x * T x)
      = (rsf_directional B x x + Γ * B x) * T x - (B x * Ω) * T x := by
        simp only [mul_neg, ← mul_assoc, add_mul, sub_eq_add_neg]; abel
    _ = 0 := by rw [← hIntertwine, sub_self]

private theorem rsf_analyticAt_spin_coefficients
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) {u : P × Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u)
    (hD : IndefiniteMetricFrame.Admissible (g u.1 u.2))
    (hM : ∀ a b, g u.1 u.2 a b = g u.1 u.2 b a) (a : Index) :
    (∀ i j, AnalyticAt ℂ (fun y : P × Point =>
      spinUnprimed (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a i j) u) ∧
    (∀ i j, AnalyticAt ℂ (fun y : P × Point =>
      spinPrimed (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a i j) u) := by
  have hdet_g : (g u.1 u.2).det ≠ 0 := by
    have he := congrArg Matrix.det (rsf_solder_congruence (g u.1 u.2) hD hM)
    rw [Matrix.det_mul, Matrix.det_mul] at he
    intro hz; rw [hz, mul_zero, zero_mul] at he
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero he.symm
  have hsold : ∀ m i, AnalyticAt ℂ (fun y : P × Point => solderMatrix (g y.1 y.2) m i) u :=
    fun m i => MetricSolder.analyticAt_solder_component hg hD (Pi.single i 1) m
  have hdet_s : (solderMatrix (g u.1 u.2)).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (solderMatrix_mul_inverse _ hD hM)).ne_zero
  have hsinv : ∀ i j, AnalyticAt ℂ (fun y : P × Point => (solderMatrix (g y.1 y.2))⁻¹ i j) u :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _ hsold hdet_s i j
  have hconn : ∀ a' b' m, AnalyticAt ℂ (fun y : P × Point =>
      connection (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a' b' m) u := fun a' b' m =>
    GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet_g a' b' m
  have hcov : ∀ i m, AnalyticAt ℂ (fun y : P × Point =>
      covariantSolder (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a i m) u := fun i m => by
    change AnalyticAt ℂ (fun y : P × Point =>
      coordinatePartial a (fun z : P × Point => solderMatrix (g z.1 z.2) m i) y +
        ∑ n, connection (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
          y.2 a n m * solderMatrix (g y.1 y.2) n i) u
    exact (analyticAt_coordinatePartial (hsold m i) a).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ => (hconn a n m).fun_mul (hsold n i))
  have hfc : ∀ i j, AnalyticAt ℂ (fun y : P × Point =>
      frameConnection (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        y.2 a i j) u := fun i j => by
    change AnalyticAt ℂ (fun y : P × Point =>
      ∑ n, (solderMatrix (g y.1 y.2))⁻¹ i n *
        covariantSolder (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
          y.2 a j n) u
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ => (hsinv i n).fun_mul (hcov j n)
  constructor
  · intro i j
    change AnalyticAt ℂ (fun y : P × Point => (1 / 2 : ℂ) *
      ∑ n : SpinIndex, frameConnection (g y.1)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1)) y.2 a (i, n) (j, n)) u
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum Finset.univ fun n _ => hfc (i, n) (j, n))
  · intro i j
    change AnalyticAt ℂ (fun y : P × Point => (1 / 2 : ℂ) *
      ∑ n : SpinIndex, frameConnection (g y.1)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1)) y.2 a (n, i) (n, j)) u
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum Finset.univ fun n _ => hfc (n, i) (n, j))

/-! ### Part 1: Elementary Cauchy Bounds and Universal Solder Admissibility -/

private theorem rsf_shift_eq (x : Point) (i : Index) :
    shift x i = fun t : ℂ => x + t • (Pi.single i (1 : ℂ) : Point) := by
  funext t j
  by_cases h : j = i
  · subst h; simp [shift]
  · simp [shift, h]

private theorem rsf_single_le_one (i : Index) : ‖(Pi.single i (1 : ℂ) : Point)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

private theorem rsf_partial_bound (ρ₀ K : ℝ) (hρ₀ : 0 < ρ₀)
    (f : Point → ℂ) (hf : ∀ y ∈ Metric.ball (0 : Point) ρ₀, AnalyticAt ℂ f y)
    (hK : ∀ y ∈ Metric.ball (0 : Point) ρ₀, ‖f y‖ ≤ K)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) (ρ₀ / 2)) (i : Index) :
    ‖coordPartial i f x‖ ≤ K / (ρ₀ / 2) := by
  have hr : 0 < ρ₀ / 2 := half_pos hρ₀
  have hxn : ‖x‖ < ρ₀ / 2 := mem_ball_zero_iff.mp hx
  have hmem : ∀ t : ℂ, ‖t‖ ≤ ρ₀ / 2 → shift x i t ∈ Metric.ball (0 : Point) ρ₀ := by
    intro t ht
    rw [rsf_shift_eq, mem_ball_zero_iff]
    have hs : ‖t • (Pi.single i (1 : ℂ) : Point)‖ ≤ ‖t‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (rsf_single_le_one i)
    calc ‖x + t • (Pi.single i (1 : ℂ) : Point)‖
        ≤ ‖x‖ + ‖t • (Pi.single i (1 : ℂ) : Point)‖ := norm_add_le _ _
      _ < ρ₀ := by linarith
  have hsh : ∀ t : ℂ, DifferentiableAt ℂ (shift x i) t := fun t => by
    rw [rsf_shift_eq]
    exact (differentiableAt_const x).add (differentiableAt_id.smul_const _)
  have hd : DiffContOnCl ℂ (fun t : ℂ => f (shift x i t)) (Metric.ball (0 : ℂ) (ρ₀ / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hr.ne']
    intro t ht
    exact ((hf _ (hmem t (mem_closedBall_zero_iff.mp ht))).differentiableAt.comp t
      (hsh t)).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun t ht => hK _ (hmem t (le_of_eq (mem_sphere_zero_iff_norm.mp ht))))

private theorem rsf_smul_mem_ball {r t : ℝ} {x : Point}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Metric.ball (0 : Point) r) :
    (t : ℂ) • x ∈ Metric.ball (0 : Point) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    _ < r := by rw [one_mul]; exact hx

private theorem rsf_metric_sub_bound (ρ K : ℝ) (hρ : 0 < ρ)
    (f : Point → ℂ) (hf : ∀ y ∈ Metric.ball (0 : Point) ρ, AnalyticAt ℂ f y)
    (hK : ∀ y ∈ Metric.ball (0 : Point) ρ, ‖f y‖ ≤ K)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) (ρ / 2)) :
    ‖f x - f 0‖ ≤ (8 * K / ρ) * ‖x‖ := by
  let γ : ℝ → ℂ := fun t => f ((t : ℂ) • x)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (fderiv ℂ f ((t : ℂ) • x) x) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have htx : (t : ℂ) • x ∈ Metric.ball (0 : Point) (ρ / 2) := rsf_smul_mem_ball ht hx
    have htxρ : (t : ℂ) • x ∈ Metric.ball (0 : Point) ρ :=
      Metric.ball_subset_ball (half_le_self hρ.le) htx
    have hfd : HasFDerivAt f (fderiv ℂ f ((t : ℂ) • x)) ((t : ℂ) • x) :=
      (hf _ htxρ).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa only [one_smul] using h1.smul_const x
    exact (hfd.restrictScalars ℝ |>.comp_hasDerivAt t hline).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℂ f ((t : ℂ) • x) x‖ ≤ (8 * K / ρ) * ‖x‖ := by
    intro t ht
    have htx : (t : ℂ) • x ∈ Metric.ball (0 : Point) (ρ / 2) := rsf_smul_mem_ball ht hx
    have htxρ : (t : ℂ) • x ∈ Metric.ball (0 : Point) ρ :=
      Metric.ball_subset_ball (half_le_self hρ.le) htx
    have hscale : fderiv ℂ f ((t : ℂ) • x) x = ∑ a : Index, x a * coordPartial a f ((t : ℂ) • x) := by
      have hb : (∑ a : Index, x a • Pi.single a (1 : ℂ)) = x := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc fderiv ℂ f ((t : ℂ) • x) x
          = fderiv ℂ f ((t : ℂ) • x) (∑ a : Index, x a • Pi.single a (1 : ℂ)) :=
              congrArg _ hb.symm
        _ = ∑ a : Index, x a * fderiv ℂ f ((t : ℂ) • x) (Pi.single a (1 : ℂ)) := by simp
        _ = ∑ a : Index, x a * coordPartial a f ((t : ℂ) • x) :=
              Finset.sum_congr rfl fun a _ => by
                rw [ActualSpinTaylor.coordPartial_eq_fderiv f _ (hf _ htxρ).differentiableAt a]
    rw [hscale]
    calc ‖∑ a : Index, x a * coordPartial a f ((t : ℂ) • x)‖
        ≤ ∑ a : Index, ‖x a * coordPartial a f ((t : ℂ) • x)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Index, ‖x‖ * (K / (ρ / 2)) := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm x a)
              (rsf_partial_bound ρ K hρ f hf hK _ htx a)
              (norm_nonneg _) (norm_nonneg _)
      _ = (8 * K / ρ) * ‖x‖ := by
            have hcard : (Finset.univ : Finset Index).card = 4 := by simp
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
            field_simp [hρ.ne']
            ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : γ 1 = f x := by simp [γ]
  have h0 : γ 0 = f 0 := by simp [γ]
  rw [h1, h0] at hmv
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hmv

private theorem rsf_solderMatrix_metric : solderMatrix FixedTangent.metric = 1 := by
  ext i j
  change MetricSolder.solder FixedTangent.metric (Pi.single j 1) i = (1 : Matrix Index Index ℂ) i j
  rw [MetricSolder.solder_metric, Pi.single_apply, Matrix.one_apply]

/-- Universal constants `ε_adm > 0`, `C_solder ≥ 1` (independent of any family) guaranteeing
admissibility and uniform bounds on `solderMatrix` and `(solderMatrix)⁻¹` near `FixedTangent.metric`. -/
private theorem rsf_universal_solder_ball :
    ∃ (ε_adm C_solder : ℝ), 0 < ε_adm ∧ 1 ≤ C_solder ∧
      ∀ M : Matrix Index Index ℂ,
        (∀ a b : Index, ‖M a b - FixedTangent.metric a b‖ < ε_adm) →
        IndefiniteMetricFrame.Admissible M ∧
        (∀ i j : Index, ‖solderMatrix M i j‖ ≤ C_solder ∧ ‖(solderMatrix M)⁻¹ i j‖ ≤ C_solder) := by
  let M₀ : Index → Index → ℂ := fun a b => FixedTangent.metric a b
  have hM : ∀ a b : Index, AnalyticAt ℂ (fun M : Index → Index → ℂ => Matrix.of M a b) M₀ :=
    fun a b =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => Index → ℂ) a)).analyticAt M₀
  have hadm : ∀ᶠ M : Index → Index → ℂ in 𝓝 M₀, IndefiniteMetricFrame.Admissible (Matrix.of M) :=
    AnalyticMetricFrame.eventually_admissible_of_flat (M := fun M : Index → Index → ℂ => Matrix.of M)
      hM rfl
  have hsold : ∀ i j : Index, AnalyticAt ℂ
      (fun M : Index → Index → ℂ => solderMatrix (Matrix.of M) i j) M₀ := fun i j =>
    MetricSolder.analyticAt_solder_component (M := fun M : Index → Index → ℂ => Matrix.of M)
      hM IndefiniteMetricFrame.admissible_metric (Pi.single j 1) i
  have hdet1 : (solderMatrix (Matrix.of M₀)).det ≠ 0 := by
    change (solderMatrix FixedTangent.metric).det ≠ 0
    rw [rsf_solderMatrix_metric, Matrix.det_one]
    exact one_ne_zero
  have hsinv : ∀ i j : Index, AnalyticAt ℂ
      (fun M : Index → Index → ℂ => (solderMatrix (Matrix.of M))⁻¹ i j) M₀ := fun i j =>
    AnalyticMatrixInverse.analyticAt_inverse_component
      (fun M : Index → Index → ℂ => solderMatrix (Matrix.of M)) hsold hdet1 i j
  have hbd_s : ∀ᶠ M : Index → Index → ℂ in 𝓝 M₀,
      ∀ i j : Index, ‖solderMatrix (Matrix.of M) i j‖ ≤ 2 ∧
        ‖(solderMatrix (Matrix.of M))⁻¹ i j‖ ≤ 2 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have h1 : ∀ᶠ M : Index → Index → ℂ in 𝓝 M₀, ‖solderMatrix (Matrix.of M) i j‖ < 2 := by
      have h0 : ‖solderMatrix (Matrix.of M₀) i j‖ < 2 := by
        change ‖solderMatrix FixedTangent.metric i j‖ < 2
        rw [rsf_solderMatrix_metric, Matrix.one_apply]
        split_ifs <;> norm_num
      exact (hsold i j).continuousAt.norm.eventually (gt_mem_nhds h0)
    have h2 : ∀ᶠ M : Index → Index → ℂ in 𝓝 M₀, ‖(solderMatrix (Matrix.of M))⁻¹ i j‖ < 2 := by
      have h0 : ‖(solderMatrix (Matrix.of M₀))⁻¹ i j‖ < 2 := by
        change ‖(solderMatrix FixedTangent.metric)⁻¹ i j‖ < 2
        rw [rsf_solderMatrix_metric,
          show (1 : Matrix Index Index ℂ)⁻¹ = 1 from Matrix.inv_eq_right_inv (Matrix.mul_one 1),
          Matrix.one_apply]
        split_ifs <;> norm_num
      exact (hsinv i j).continuousAt.norm.eventually (gt_mem_nhds h0)
    filter_upwards [h1, h2] with M hm1 hm2
    exact ⟨hm1.le, hm2.le⟩
  obtain ⟨ε_adm, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hadm.and hbd_s)
  refine ⟨ε_adm, 2, hε, by norm_num, fun M hMlt => ?_⟩
  let Mf : Index → Index → ℂ := fun a b => M a b
  have hdist : dist Mf M₀ < ε_adm := by
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hε).mpr fun a => (pi_norm_lt_iff hε).mpr fun b => hMlt a b
  exact hball hdist

/-! ### Part 2: Spin Matrix Multiplication Operator and Local Symmetry Helper -/

private def rsf_spinMulLin (c : SpinIndex → SpinIndex → ℂ) :
    (SpinIndex → SpinIndex → ℂ) →ₗ[ℂ] (SpinIndex → SpinIndex → ℂ) where
  toFun Y := fun i k => ∑ b : SpinIndex, c i b * Y b k
  map_add' Y Z := by
    funext i k
    show ∑ b : SpinIndex, c i b * (Y b k + Z b k) =
      ∑ b : SpinIndex, c i b * Y b k + ∑ b : SpinIndex, c i b * Z b k
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' a Y := by
    funext i k
    show ∑ b : SpinIndex, c i b * (a * Y b k) = a * ∑ b : SpinIndex, c i b * Y b k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def rsf_spinMulOp :
    (SpinIndex → SpinIndex → ℂ) →L[ℂ]
      ((SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → SpinIndex → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => LinearMap.toContinuousLinearMap (rsf_spinMulLin c)
      map_add' := fun c d => by
        apply ContinuousLinearMap.ext; intro Y; funext i k
        show ∑ b : SpinIndex, (c i b + d i b) * Y b k =
          ∑ b : SpinIndex, c i b * Y b k + ∑ b : SpinIndex, d i b * Y b k
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun a c => by
        apply ContinuousLinearMap.ext; intro Y; funext i k
        show ∑ b : SpinIndex, a * c i b * Y b k = a * ∑ b : SpinIndex, c i b * Y b k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }

private theorem rsf_spinMulOp_apply (c Y : SpinIndex → SpinIndex → ℂ) (i k : SpinIndex) :
    rsf_spinMulOp c Y i k = ∑ b : SpinIndex, c i b * Y b k := rfl

private theorem rsf_spinMulOp_norm_le (c : SpinIndex → SpinIndex → ℂ) (B : ℝ)
    (hB0 : 0 ≤ B) (hc : ∀ i b, ‖c i b‖ ≤ B) :
    ‖rsf_spinMulOp c‖ ≤ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun Y => ?_
  have h2 : 0 ≤ 2 * B * ‖Y‖ := mul_nonneg (by linarith) (norm_nonneg Y)
  refine (pi_norm_le_iff_of_nonneg h2).mpr fun i => (pi_norm_le_iff_of_nonneg h2).mpr fun k => ?_
  rw [rsf_spinMulOp_apply]
  calc ‖∑ b : SpinIndex, c i b * Y b k‖
      ≤ ∑ b : SpinIndex, ‖c i b * Y b k‖ := norm_sum_le _ _
    _ ≤ ∑ _b : SpinIndex, B * ‖Y‖ := Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul (hc i b) ((norm_le_pi_norm (Y b) k).trans (norm_le_pi_norm Y b))
            (norm_nonneg _) hB0
    _ = 2 * B * ‖Y‖ := by
          have hcard : (Finset.univ : Finset SpinIndex).card = 2 := by simp
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Symmetrized copy of a metric field, used to invoke `MetricFrameConnection.frameConnection_eta_skew`
when the original metric is only known to be symmetric on a ball. -/
private def rsf_symmetrize (g : MetricField) : MetricField :=
  fun y i j => (g y i j + g y j i) / 2

private theorem rsf_symmetrize_symm (g : MetricField) (y : Point) (i j : Index) :
    rsf_symmetrize g y i j = rsf_symmetrize g y j i := by
  unfold rsf_symmetrize; ring

private theorem rsf_symmetrize_eventuallyEq {g : MetricField} {r : ℝ} {x : Point}
    (hx : x ∈ Metric.ball (0 : Point) r)
    (hsym : ∀ y ∈ Metric.ball (0 : Point) r, ∀ i j, g y i j = g y j i) :
    rsf_symmetrize g =ᶠ[𝓝 x] g := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  ext i j
  unfold rsf_symmetrize
  rw [hsym y hy j i]
  ring

private theorem rsf_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point}
    (h : f₁ =ᶠ[𝓝 x] f₂) (a : Index) : coordPartial a f₁ x = coordPartial a f₂ x := by
  unfold coordPartial
  have hsh : (fun t : ℂ => f₁ (shift x a t)) =ᶠ[𝓝 (0 : ℂ)] fun t : ℂ => f₂ (shift x a t) := by
    have hc : ContinuousAt (shift x a) 0 := by
      rw [rsf_shift_eq]
      exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : shift x a 0 = x := by rw [rsf_shift_eq]; simp
    exact hc.tendsto.eventually (by rwa [h0])
  exact hsh.deriv_eq

private theorem rsf_local_spin_decomposition {g : MetricField} {r : ℝ} {x : Point}
    (hx : x ∈ Metric.ball (0 : Point) r)
    (hg : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b, AnalyticAt ℂ (fun z => g z a b) y)
    (hsym : ∀ y ∈ Metric.ball (0 : Point) r, ∀ a b, g y a b = g y b a)
    (hadm : IndefiniteMetricFrame.Admissible (g x)) (a : Index) :
    TraceFree (spinUnprimed g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a) ∧
    TraceFree (spinPrimed g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a) ∧
    frameConnection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a =
      tensorSum
        (spinUnprimed g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a)
        (spinPrimed g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a) := by
  let gs := rsf_symmetrize g
  have hev : gs =ᶠ[𝓝 x] g := rsf_symmetrize_eventuallyEq hx hsym
  have hgs_x : gs x = g x := hev.self_of_nhds
  have hgsA : ∀ i j, AnalyticAt ℂ (fun z => gs z i j) x := fun i j =>
    (hg x hx i j).congr (hev.mono fun y hy => congrFun (congrFun hy.symm i) j)
  have hdom : x ∈ AnalyticMetricFrame.domain gs := by
    have hD : IndefiniteMetricFrame.Admissible (gs x) := by rwa [hgs_x]
    have he (j : Fin 4) : ∀ᶠ y : Point in 𝓝 x,
        IndefiniteMetricFrame.scalar (gs y) j ∈ AnalyticSquareRoot.domain :=
      (AnalyticMetricFrame.analyticAt_scalar hgsA hD j).continuousAt.eventually
        (AnalyticSquareRoot.isOpen_domain.mem_nhds (hD j))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [he 0, he 1, he 2, he 3] with y h0 h1 h2 h3
    intro j; fin_cases j <;> assumption
  have hdet_gs : (gs x).det ≠ 0 := by
    have hD : IndefiniteMetricFrame.Admissible (gs x) := by rwa [hgs_x]
    have he := congrArg Matrix.det (rsf_solder_congruence (gs x) hD (rsf_symmetrize_symm g x))
    rw [Matrix.det_mul, Matrix.det_mul] at he
    intro hz; rw [hz, mul_zero, zero_mul] at he
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero he.symm
  have hi : gs x * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gs x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_gs)
  have hskew : EtaSkew (frameConnection gs
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gs) x a) :=
    MetricFrameConnection.frameConnection_eta_skew gs
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gs) x hdom
      (fun y i j => rsf_symmetrize_symm g y i j) hgsA hi a
  have hfc_eq : frameConnection gs (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gs) x a =
      frameConnection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a := by
    have hconn : ∀ b c m,
        connection gs (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gs) x b c m =
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x b c m := by
      intro b c m
      unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
        CoordinateCurvature.lowerConnection metricFirst
      rw [hgs_x]
      have hmf : ∀ p q r', coordPartial p (fun z => gs z q r') x = coordPartial p (fun z => g z q r') x :=
        fun p q r' => rsf_coordPartial_congr (hev.mono fun y hy => congrFun (congrFun hy q) r') p
      simp_rw [hmf]
    unfold frameConnection
    rw [hgs_x]
    congr 1
    ext m j
    unfold covariantSolder solderDerivative connectionVector
    simp only [Pi.add_apply, hgs_x]
    congr 1
    · exact rsf_coordPartial_congr
        (hev.mono fun y hy => congrFun (congrFun (congrArg solderMatrix hy) m) j) a
    · refine Finset.sum_congr rfl fun n _ => by rw [hconn a n m]
  have hskew_g : EtaSkew (frameConnection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a) := by
    rwa [← hfc_eq]
  exact ⟨trace_alpha _ hskew_g, trace_beta _ hskew_g, decomposition _ hskew_g⟩

/-! ### Part 3: Determinant Preservation and Uniqueness for Trace-Free `2 × 2` Radial ODEs -/

private theorem rsf_det_eq_one_of_traceFree_ode
    (M : ℝ → SpinMatrix) (A : ℝ → SpinMatrix)
    (h0 : M 0 = 1)
    (hode : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => M s i j) (-((A t * M t) i j)) (Icc (0 : ℝ) 1) t)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, TraceFree (A t)) :
    (M 1).det = 1 := by
  let f : ℝ → ℂ := fun s => (M s).det
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hfeq : f = fun s => M s 0 0 * M s 1 1 - M s 0 1 * M s 1 0 :=
      funext fun s => Matrix.det_fin_two (M s)
    rw [hfeq]
    have hcomb := ((hode t ht 0 0).mul (hode t ht 1 1)).sub ((hode t ht 0 1).mul (hode t ht 1 0))
    have hzero : (-((A t * M t) 0 0) * M t 1 1 + M t 0 0 * -((A t * M t) 1 1)) -
        (-((A t * M t) 0 1) * M t 1 0 + M t 0 1 * -((A t * M t) 1 0)) = 0 := by
      have htr' : A t 0 0 + A t 1 1 = 0 := by
        simpa [TraceFree, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr t ht
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0) * htr'
    rw [hzero] at hcomb
    exact hcomb
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (fun _ _ => by rw [norm_zero]) (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
  change (M 1).det = (M 0).det at hmv
  rw [hmv, h0, Matrix.det_one]

private theorem rsf_spin_ode_unique
    (M₁ M₂ : ℝ → SpinMatrix) (A : ℝ → SpinMatrix)
    (h10 : M₁ 0 = 1) (h20 : M₂ 0 = 1)
    (hdet1 : (M₁ 1).det = 1)
    (hode1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => M₁ s i j) (-((A t * M₁ t) i j)) (Icc (0 : ℝ) 1) t)
    (hode2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => M₂ s i j) (-((A t * M₂ t) i j)) (Icc (0 : ℝ) 1) t)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, TraceFree (A t)) :
    M₁ 1 = M₂ 1 := by
  let B : ℝ → SpinMatrix := fun s => !![M₁ s 1 1, -M₁ s 0 1; -M₁ s 1 0, M₁ s 0 0]
  have hBderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => (B s * M₂ s) i j) 0 (Icc (0 : ℝ) 1) t := by
    intro t ht i j
    have htr' : A t 0 0 + A t 1 1 = 0 := by
      simpa [TraceFree, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr t ht
    fin_cases i <;> fin_cases j
    · have heq : (fun s : ℝ => (B s * M₂ s) 0 0) =
          fun s => M₁ s 1 1 * M₂ s 0 0 + (-M₁ s 0 1) * M₂ s 1 0 :=
        funext fun s => by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivWithinAt (fun s : ℝ => (B s * M₂ s) 0 0) 0 (Icc (0 : ℝ) 1) t
      rw [heq]
      have h := ((hode1 t ht 1 1).mul (hode2 t ht 0 0)).add
        ((hode1 t ht 0 1).neg.mul (hode2 t ht 1 0))
      convert h using 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.neg_apply]
      linear_combination (M₁ t 1 1 * M₂ t 0 0 - M₁ t 0 1 * M₂ t 1 0) * htr'
    · have heq : (fun s : ℝ => (B s * M₂ s) 0 1) =
          fun s => M₁ s 1 1 * M₂ s 0 1 + (-M₁ s 0 1) * M₂ s 1 1 :=
        funext fun s => by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivWithinAt (fun s : ℝ => (B s * M₂ s) 0 1) 0 (Icc (0 : ℝ) 1) t
      rw [heq]
      have h := ((hode1 t ht 1 1).mul (hode2 t ht 0 1)).add
        ((hode1 t ht 0 1).neg.mul (hode2 t ht 1 1))
      convert h using 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.neg_apply]
      linear_combination (M₁ t 1 1 * M₂ t 0 1 - M₁ t 0 1 * M₂ t 1 1) * htr'
    · have heq : (fun s : ℝ => (B s * M₂ s) 1 0) =
          fun s => (-M₁ s 1 0) * M₂ s 0 0 + M₁ s 0 0 * M₂ s 1 0 :=
        funext fun s => by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivWithinAt (fun s : ℝ => (B s * M₂ s) 1 0) 0 (Icc (0 : ℝ) 1) t
      rw [heq]
      have h := ((hode1 t ht 1 0).neg.mul (hode2 t ht 0 0)).add
        ((hode1 t ht 0 0).mul (hode2 t ht 1 0))
      convert h using 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.neg_apply]
      linear_combination (M₁ t 0 0 * M₂ t 1 0 - M₁ t 1 0 * M₂ t 0 0) * htr'
    · have heq : (fun s : ℝ => (B s * M₂ s) 1 1) =
          fun s => (-M₁ s 1 0) * M₂ s 0 1 + M₁ s 0 0 * M₂ s 1 1 :=
        funext fun s => by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivWithinAt (fun s : ℝ => (B s * M₂ s) 1 1) 0 (Icc (0 : ℝ) 1) t
      rw [heq]
      have h := ((hode1 t ht 1 0).neg.mul (hode2 t ht 0 1)).add
        ((hode1 t ht 0 0).mul (hode2 t ht 1 1))
      convert h using 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.neg_apply]
      linear_combination (M₁ t 0 0 * M₂ t 1 1 - M₁ t 1 0 * M₂ t 0 1) * htr'
  have hBM : B 1 * M₂ 1 = 1 := by
    ext i j
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => hBderiv t ht i j) (fun _ _ => by rw [norm_zero])
      (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
    rw [hmv]
    have hB0 : B 0 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [B, h10]
    rw [hB0, h20, Matrix.one_mul]
  have hM1B : M₁ 1 * B 1 = 1 := by
    have hd : M₁ 1 0 0 * M₁ 1 1 1 - M₁ 1 0 1 * M₁ 1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  calc M₁ 1 = M₁ 1 * (B 1 * M₂ 1) := by rw [hBM, Matrix.mul_one]
    _ = (M₁ 1 * B 1) * M₂ 1 := (Matrix.mul_assoc _ _ _).symm
    _ = M₂ 1 := by rw [hM1B, Matrix.one_mul]

/-! ### Part 4: Clause (1) — General Bounded Analytic Family Spin-Frame Lift -/

private def rsf_spinCoef {Q : Type} (h : Q × Point → Matrix Index Index ℂ) (prim : Bool)
    (z : (Q × Point) × ℂ) : SpinIndex → SpinIndex → ℂ :=
  fun i j =>
    (∑ a : Index, z.1.2 a •
      (if prim then
        spinPrimed (fun y => h (z.1.1, y))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
          (z.2 • z.1.2) a
      else
        spinUnprimed (fun y => h (z.1.1, y))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
          (z.2 • z.1.2) a)) i j

private theorem rsf_spinCoef_scale {Q : Type} (h : Q × Point → Matrix Index Index ℂ) (prim : Bool)
    (q : Q) (x : Point) (t s : ℝ) (i j : SpinIndex) :
    rsf_spinCoef h prim ((q, (t : ℂ) • x), (s : ℂ)) i j =
      (t : ℂ) * rsf_spinCoef h prim ((q, x), ((t * s : ℝ) : ℂ)) i j := by
  unfold rsf_spinCoef
  dsimp only
  have hpt : (s : ℂ) • ((t : ℂ) • x) = ((t * s : ℝ) : ℂ) • x := by
    rw [smul_smul, Complex.ofReal_mul, mul_comm]
  rw [hpt]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rsf_traceFree_radial (x : Point) (K : Index → SpinMatrix)
    (hK : ∀ a : Index, TraceFree (K a)) :
    TraceFree (∑ a : Index, x a • K a) := by
  simp only [TraceFree, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum]
  have ha := hK a
  simp only [TraceFree] at ha
  rw [ha, mul_zero]

private theorem rsf_clause1
    (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family) :
    ∀ ρ K : ℝ, 0 < ρ → ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (U : Set Q) (h : Q × Point → Matrix Index Index ℂ),
        IsOpen U →
        (∀ a b, AnalyticOnNhd ℂ (fun p => h p a b) (U ×ˢ Metric.ball (0 : Point) ρ)) →
        (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ,
          (∀ a b, h p a b = h p b a) ∧ (h p).det ≠ 0 ∧
          ∀ a b, ‖h p a b‖ ≤ K ∧ ‖(h p)⁻¹ a b‖ ≤ K) →
        (∀ q ∈ U, h (q, 0) = FixedTangent.metric) →
        ∃ (Sp Sm : Q × Point → SpinMatrix),
          (∀ i j, AnalyticOnNhd ℂ (fun p => Sp p i j) (U ×ˢ Metric.ball (0 : Point) ρ')) ∧
          (∀ i j, AnalyticOnNhd ℂ (fun p => Sm p i j) (U ×ˢ Metric.ball (0 : Point) ρ')) ∧
          ∀ q ∈ U,
            let Fq := spinInducedFrame (fun x => h (q, x)) (fun x => Sp (q, x)) (fun x => Sm (q, x))
            IsInitializedRadialSpinFrameOn (fun x => h (q, x)) ρ' Fq
              (fun x => Sp (q, x)) (fun x => Sm (q, x)) ∧
            IsRadialFrameOn (fun x => h (q, x)) ρ' Fq := by
  intro ρ K hρ
  obtain ⟨ε_adm, C_s, hε_adm, hCs1, hUniv⟩ := rsf_universal_solder_ball
  let K₀ : ℝ := max K 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hK_le : K ≤ K₀ := le_max_left K 1
  have hCs_pos : 0 < C_s := lt_of_lt_of_le zero_lt_one hCs1
  let r₁ : ℝ := min (ρ / 2) (ε_adm * ρ / (16 * K₀))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hρ)
    (div_pos (mul_pos hε_adm hρ) (by linarith))
  have hr₁_half : r₁ ≤ ρ / 2 := min_le_left _ _
  have hr₁_adm : r₁ ≤ ε_adm * ρ / (16 * K₀) := min_le_right _ _
  let B_cov : ℝ := 2 * C_s / r₁ + 4 * (12 * K₀ * K₀ / ρ) * C_s
  have hBcov_pos : 0 < B_cov := by
    have h1 : 0 < 2 * C_s / r₁ := div_pos (by linarith) hr₁_pos
    have h2 : 0 ≤ 4 * (12 * K₀ * K₀ / ρ) * C_s := by positivity
    linarith
  let B_fc : ℝ := 4 * C_s * B_cov
  have hBfc_pos : 0 < B_fc := mul_pos (by linarith) hBcov_pos
  let ρ' : ℝ := min (r₁ / 2) (1 / (16 * B_fc))
  have hρ'_pos : 0 < ρ' := lt_min (half_pos hr₁_pos) (div_pos one_pos (by linarith))
  have hρ'_half_r1 : ρ' ≤ r₁ / 2 := min_le_left _ _
  have hρ'_ode : ρ' ≤ 1 / (16 * B_fc) := min_le_right _ _
  have hρ'_le_r1 : ρ' ≤ r₁ := hρ'_half_r1.trans (half_le_self hr₁_pos.le)
  have hρ'_le_ρ2 : ρ' ≤ ρ / 2 := hρ'_le_r1.trans hr₁_half
  have hρ'_le_ρ : ρ' ≤ ρ := hρ'_le_ρ2.trans (half_le_self hρ.le)
  refine ⟨ρ', hρ'_pos, hρ'_le_ρ, ?_⟩
  intro Q _ _ _ U h _ hh hb h0
  have hAdm_r1 : ∀ q ∈ U, ∀ x ∈ Metric.ball (0 : Point) r₁,
      IndefiniteMetricFrame.Admissible (h (q, x)) ∧
      (∀ i j, ‖solderMatrix (h (q, x)) i j‖ ≤ C_s ∧ ‖(solderMatrix (h (q, x)))⁻¹ i j‖ ≤ C_s) := by
    intro q hq x hx
    apply hUniv (h (q, x))
    intro a b
    have hx2 : x ∈ Metric.ball (0 : Point) (ρ / 2) := Metric.ball_subset_ball hr₁_half hx
    have hsub := rsf_metric_sub_bound ρ K₀ hρ (fun y => h (q, y) a b)
      (fun y hy => (hh a b (q, y) ⟨hq, hy⟩).comp (analyticAt_const.prod analyticAt_id))
      (fun y hy => (hb (q, y) ⟨hq, hy⟩).2.2 a b |>.1.trans hK_le) x hx2
    rw [h0 q hq] at hsub
    have hxr1 : ‖x‖ < r₁ := mem_ball_zero_iff.mp hx
    have hbound : (8 * K₀ / ρ) * r₁ ≤ ε_adm / 2 := by
      have h1 : (8 * K₀ / ρ) * r₁ ≤ (8 * K₀ / ρ) * (ε_adm * ρ / (16 * K₀)) :=
        mul_le_mul_of_nonneg_left hr₁_adm (by positivity)
      calc (8 * K₀ / ρ) * r₁ ≤ (8 * K₀ / ρ) * (ε_adm * ρ / (16 * K₀)) := h1
        _ = ε_adm / 2 := by field_simp [hρ.ne', hK₀_pos.ne']; ring
    have hlt : (8 * K₀ / ρ) * ‖x‖ < (8 * K₀ / ρ) * r₁ :=
      mul_lt_mul_of_pos_left hxr1 (by positivity)
    linarith
  have hΓb : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : Point) (ρ / 2), ∀ a b m : Index,
      ‖connection (fun z => h (q, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z)))
          y a b m‖ ≤ 12 * K₀ * K₀ / ρ := by
    intro q hq
    apply hΓ ρ K₀ (fun z => h (q, z)) hρ
    · intro y hy a b
      exact (hh a b (q, y) ⟨hq, hy⟩).comp (analyticAt_const.prod analyticAt_id)
    · intro y hy a b
      exact ⟨(hb (q, y) ⟨hq, hy⟩).2.2 a b |>.1.trans hK_le,
        (hb (q, y) ⟨hq, hy⟩).2.2 a b |>.2.trans hK_le⟩
  have hSpinBd : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : Point) (r₁ / 2), ∀ a : Index, ∀ i j : SpinIndex,
      ‖spinUnprimed (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a i j‖ ≤ B_fc ∧
      ‖spinPrimed (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a i j‖ ≤ B_fc := by
    intro q hq y hy a
    have hy_r1 : y ∈ Metric.ball (0 : Point) r₁ := Metric.ball_subset_ball (half_le_self hr₁_pos.le) hy
    have hy_ρ2 : y ∈ Metric.ball (0 : Point) (ρ / 2) := Metric.ball_subset_ball hr₁_half hy_r1
    have hfc_bd : ∀ p₁ p₂ : Index,
        ‖frameConnection (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a p₁ p₂‖ ≤ B_fc := by
      intro p₁ p₂
      have hcov_bd : ∀ m' : Index,
          ‖covariantSolder (fun z => h (q, z))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a p₂ m'‖ ≤ B_cov := by
        intro m'
        unfold covariantSolder solderDerivative connectionVector
        have hpd : ‖coordPartial a (fun z => solderMatrix (h (q, z)) m' p₂) y‖ ≤ 2 * C_s / r₁ := by
          have hb1 := rsf_partial_bound r₁ C_s hr₁_pos (fun z => solderMatrix (h (q, z)) m' p₂)
            (fun z hz => MetricSolder.analyticAt_solder_component
              (M := fun w : Point => h (q, w))
              (fun c d => (hh c d (q, z) ⟨hq, Metric.ball_subset_ball (hr₁_half.trans (half_le_self hρ.le)) hz⟩).comp
                (analyticAt_const.prod analyticAt_id))
              (hAdm_r1 q hq z hz).1 (Pi.single p₂ 1) m')
            (fun z hz => (hAdm_r1 q hq z hz).2 m' p₂ |>.1) y hy a
          calc ‖coordPartial a (fun z => solderMatrix (h (q, z)) m' p₂) y‖
              ≤ C_s / (r₁ / 2) := hb1
            _ = 2 * C_s / r₁ := by field_simp [hr₁_pos.ne']
        have hsum_bd : ‖∑ n : Index, connection (fun z => h (q, z))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a n m' *
            solderMatrix (h (q, y)) n p₂‖ ≤ 4 * (12 * K₀ * K₀ / ρ) * C_s := by
          calc ‖∑ n : Index, connection (fun z => h (q, z))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a n m' *
                solderMatrix (h (q, y)) n p₂‖
              ≤ ∑ n : Index, ‖connection (fun z => h (q, z))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a n m' *
                  solderMatrix (h (q, y)) n p₂‖ := norm_sum_le _ _
            _ ≤ ∑ _n : Index, (12 * K₀ * K₀ / ρ) * C_s := Finset.sum_le_sum fun n _ => by
                  rw [norm_mul]
                  exact mul_le_mul (hΓb q hq y hy_ρ2 a n m') ((hAdm_r1 q hq y hy_r1).2 n p₂).1
                    (norm_nonneg _) (by positivity)
            _ = 4 * (12 * K₀ * K₀ / ρ) * C_s := by
                  have hcard : (Finset.univ : Finset Index).card = 4 := by simp
                  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]; ring
        exact (norm_add_le _ _).trans (add_le_add hpd hsum_bd)
      change ‖∑ m' : Index, (solderMatrix (h (q, y)))⁻¹ p₁ m' *
        covariantSolder (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a p₂ m'‖ ≤ B_fc
      calc ‖∑ m' : Index, (solderMatrix (h (q, y)))⁻¹ p₁ m' *
            covariantSolder (fun z => h (q, z))
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a p₂ m'‖
          ≤ ∑ m' : Index, ‖(solderMatrix (h (q, y)))⁻¹ p₁ m' *
              covariantSolder (fun z => h (q, z))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a p₂ m'‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _m' : Index, C_s * B_cov := Finset.sum_le_sum fun m' _ => by
              rw [norm_mul]
              exact mul_le_mul ((hAdm_r1 q hq y hy_r1).2 p₁ m').2 (hcov_bd m')
                (norm_nonneg _) hCs_pos.le
        _ = B_fc := by
              have hcard : (Finset.univ : Finset Index).card = 4 := by simp
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [B_fc]; ring
    intro i j
    constructor
    · change ‖(1 / 2 : ℂ) * ∑ n : SpinIndex, frameConnection (fun z => h (q, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (i, n) (j, n)‖ ≤ B_fc
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hs : ‖∑ n : SpinIndex, frameConnection (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (i, n) (j, n)‖ ≤ 2 * B_fc := by
        calc _ ≤ ∑ n : SpinIndex, ‖frameConnection (fun z => h (q, z))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (i, n) (j, n)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n : SpinIndex, B_fc := Finset.sum_le_sum fun n _ => hfc_bd (i, n) (j, n)
          _ = 2 * B_fc := by
              have hcard : (Finset.univ : Finset SpinIndex).card = 2 := by simp
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    · change ‖(1 / 2 : ℂ) * ∑ n : SpinIndex, frameConnection (fun z => h (q, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (n, i) (n, j)‖ ≤ B_fc
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hs : ‖∑ n : SpinIndex, frameConnection (fun z => h (q, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (n, i) (n, j)‖ ≤ 2 * B_fc := by
        calc _ ≤ ∑ n : SpinIndex, ‖frameConnection (fun z => h (q, z))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z))) y a (n, i) (n, j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n : SpinIndex, B_fc := Finset.sum_le_sum fun n _ => hfc_bd (n, i) (n, j)
          _ = 2 * B_fc := by
              have hcard : (Finset.univ : Finset SpinIndex).card = 2 := by simp
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
  have hcond : ∀ prim : Bool, ∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ', ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      AnalyticAt ℂ (fun z => rsf_spinMulOp (rsf_spinCoef h prim z)) (p, (s : ℂ)) ∧
      ‖rsf_spinMulOp (rsf_spinCoef h prim (p, (s : ℂ)))‖ ≤ 1 / 2 := by
    intro prim p hp s hs
    obtain ⟨hq, hx⟩ := hp
    have hsx : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) ρ' := rsf_smul_mem_ball hs hx
    have hsx_r1 : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) r₁ := Metric.ball_subset_ball hρ'_le_r1 hsx
    have hsx_r12 : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) (r₁ / 2) :=
      Metric.ball_subset_ball hρ'_half_r1 hsx
    have hsx_ρ : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) ρ := Metric.ball_subset_ball hρ'_le_ρ hsx
    constructor
    · have hu : ((p.1, (s : ℂ) • p.2) : Q × Point) ∈ U ×ˢ Metric.ball (0 : Point) ρ := ⟨hq, hsx_ρ⟩
      have hgu : ∀ a b, AnalyticAt ℂ (fun y : Q × Point => h (y.1, y.2) a b)
          (p.1, (s : ℂ) • p.2) := fun a b => hh a b _ hu
      have hφ : AnalyticAt ℂ (fun z : (Q × Point) × ℂ => (z.1.1, z.2 • z.1.2)) (p, (s : ℂ)) :=
        (analyticAt_fst.comp analyticAt_fst).prod
          (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
      have h12 : AnalyticAt ℂ (fun z : (Q × Point) × ℂ => z.1.2) (p, (s : ℂ)) :=
        AnalyticAt.comp (g := Prod.snd) (f := Prod.fst) (x := (p, (s : ℂ)))
          analyticAt_snd analyticAt_fst
      have hcoord : ∀ a, AnalyticAt ℂ (fun z : (Q × Point) × ℂ => z.1.2 a) (p, (s : ℂ)) :=
        fun a => AnalyticAt.comp (f := fun z : (Q × Point) × ℂ => z.1.2) (x := (p, (s : ℂ)))
          ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _) h12
      have hsc := fun a => rsf_analyticAt_spin_coefficients
        (g := fun (q : Q) (y : Point) => h (q, y)) (u := (p.1, (s : ℂ) • p.2))
        hgu (hAdm_r1 p.1 hq _ hsx_r1).1 (hb _ hu).1 a
      have hcoef : AnalyticAt ℂ (rsf_spinCoef h prim) (p, (s : ℂ)) := by
        unfold rsf_spinCoef
        refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
        have hsum_eq : (fun z : (Q × Point) × ℂ =>
            (∑ a : Index, z.1.2 a •
              (if prim then
                spinPrimed (fun y => h (z.1.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
                  (z.2 • z.1.2) a
              else
                spinUnprimed (fun y => h (z.1.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
                  (z.2 • z.1.2) a)) i j) =
            fun z => ∑ a : Index, z.1.2 a *
              (if prim then
                spinPrimed (fun y => h (z.1.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
                  (z.2 • z.1.2) a i j
              else
                spinUnprimed (fun y => h (z.1.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
                  (z.2 • z.1.2) a i j) := by
          funext z
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          cases prim <;> rfl
        rw [hsum_eq]
        refine Finset.analyticAt_fun_sum Finset.univ fun a _ => (hcoord a).fun_mul ?_
        cases prim
        · exact AnalyticAt.comp (f := fun z : (Q × Point) × ℂ => (z.1.1, z.2 • z.1.2))
            (x := (p, (s : ℂ))) ((hsc a).1 i j) hφ
        · exact AnalyticAt.comp (f := fun z : (Q × Point) × ℂ => (z.1.1, z.2 • z.1.2))
            (x := (p, (s : ℂ))) ((hsc a).2 i j) hφ
      exact (rsf_spinMulOp.analyticAt _).comp hcoef
    · have hent : ∀ i j, ‖rsf_spinCoef h prim (p, (s : ℂ)) i j‖ ≤ 4 * B_fc * ρ' := by
        intro i j
        unfold rsf_spinCoef
        dsimp only
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        calc ‖∑ a : Index, p.2 a *
              (if prim then
                spinPrimed (fun y => h (p.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                  ((s : ℂ) • p.2) a
              else
                spinUnprimed (fun y => h (p.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                  ((s : ℂ) • p.2) a) i j‖
            ≤ ∑ a : Index, ‖p.2 a *
              (if prim then
                spinPrimed (fun y => h (p.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                  ((s : ℂ) • p.2) a
              else
                spinUnprimed (fun y => h (p.1, y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                  ((s : ℂ) • p.2) a) i j‖ := norm_sum_le _ _
          _ ≤ ∑ _a : Index, ρ' * B_fc := Finset.sum_le_sum fun a _ => by
                rw [norm_mul]
                have hxa : ‖p.2 a‖ ≤ ρ' :=
                  (norm_le_pi_norm p.2 a).trans (mem_ball_zero_iff.mp hx).le
                have hsb : ‖(if prim then
                    spinPrimed (fun y => h (p.1, y))
                      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                      ((s : ℂ) • p.2) a
                  else
                    spinUnprimed (fun y => h (p.1, y))
                      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                      ((s : ℂ) • p.2) a) i j‖ ≤ B_fc := by
                  cases prim
                  · exact (hSpinBd p.1 hq _ hsx_r12 a i j).1
                  · exact (hSpinBd p.1 hq _ hsx_r12 a i j).2
                exact mul_le_mul hxa hsb (norm_nonneg _) hρ'_pos.le
          _ = 4 * B_fc * ρ' := by
                have hcard : (Finset.univ : Finset Index).card = 4 := by simp
                rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]; ring
      have hnorm := rsf_spinMulOp_norm_le _ (4 * B_fc * ρ') (by positivity) hent
      have hkey : 2 * (4 * B_fc * ρ') ≤ 1 / 2 := by
        have h1 : 16 * B_fc * ρ' ≤ 16 * B_fc * (1 / (16 * B_fc)) :=
          mul_le_mul_of_nonneg_left hρ'_ode (by linarith)
        have h2 : 16 * B_fc * (1 / (16 * B_fc)) = 1 := by field_simp [hBfc_pos.ne']
        linarith
      exact hnorm.trans hkey
  let idSpin : SpinIndex → SpinIndex → ℂ := fun i j => (1 : SpinMatrix) i j
  obtain ⟨Yp, hYpA, hYpProp⟩ := hode (Q × Point) (SpinIndex → SpinIndex → ℂ)
    (U ×ˢ Metric.ball (0 : Point) ρ') (fun z => rsf_spinMulOp (rsf_spinCoef h false z)) idSpin
    (hcond false)
  obtain ⟨Ym, hYmA, hYmProp⟩ := hode (Q × Point) (SpinIndex → SpinIndex → ℂ)
    (U ×ˢ Metric.ball (0 : Point) ρ') (fun z => rsf_spinMulOp (rsf_spinCoef h true z)) idSpin
    (hcond true)
  let Sp : Q × Point → SpinMatrix := fun p => Matrix.of (Yp p 1)
  let Sm : Q × Point → SpinMatrix := fun p => Matrix.of (Ym p 1)
  have hSpA : ∀ i j, AnalyticOnNhd ℂ (fun p => Sp p i j) (U ×ˢ Metric.ball (0 : Point) ρ') := by
    intro i j p hp
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => SpinIndex → ℂ) i)).analyticAt
        _ |>.comp (hYpA p hp)
  have hSmA : ∀ i j, AnalyticOnNhd ℂ (fun p => Sm p i j) (U ×ˢ Metric.ball (0 : Point) ρ') := by
    intro i j p hp
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => SpinIndex → ℂ) i)).analyticAt
        _ |>.comp (hYmA p hp)
  have hScale : ∀ (prim : Bool)
      (Y : (Q × Point) → ℝ → (SpinIndex → SpinIndex → ℂ)),
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ', Y p 0 = idSpin ∧
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Y p)
          (-(rsf_spinMulOp (rsf_spinCoef h prim (p, (s : ℂ))) (Y p s))) (Icc (0 : ℝ) 1) s) ∧
        ∀ Z : ℝ → (SpinIndex → SpinIndex → ℂ), Z 0 = idSpin →
          (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z
            (-(rsf_spinMulOp (rsf_spinCoef h prim (p, (s : ℂ))) (Z s))) (Icc (0 : ℝ) 1) s) →
          ∀ s ∈ Icc (0 : ℝ) 1, Z s = Y p s) →
      ∀ q ∈ U, ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ t ∈ Icc (0 : ℝ) 1,
        Y (q, (t : ℂ) • x) 1 = Y (q, x) t := by
    intro prim Y hY q hq x hx t ht
    have htx : (t : ℂ) • x ∈ Metric.ball (0 : Point) ρ' := rsf_smul_mem_ball ht hx
    let Z : ℝ → (SpinIndex → SpinIndex → ℂ) := fun s => Y (q, x) (t * s)
    have hZ0 : Z 0 = idSpin := by
      simp only [Z, mul_zero]; exact (hY (q, x) ⟨hq, hx⟩).1
    have hZode : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Z
          (-(rsf_spinMulOp (rsf_spinCoef h prim ((q, (t : ℂ) • x), (s : ℂ))) (Z s)))
          (Icc (0 : ℝ) 1) s := by
      intro s hs
      have hts : t * s ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
      have hmul : HasDerivWithinAt (fun u : ℝ => t * u) t (Icc (0 : ℝ) 1) s := by
        simpa only [zero_mul, zero_add, mul_one] using
          ((hasDerivAt_const s t).fun_mul (hasDerivAt_id' s)).hasDerivWithinAt
      have hmap : MapsTo (fun u : ℝ => t * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun u hu =>
        ⟨mul_nonneg ht.1 hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩
      have hcomp := ((hY (q, x) ⟨hq, hx⟩).2.1 (t * s) hts).scomp s hmul hmap
      have heq : t • (-(rsf_spinMulOp (rsf_spinCoef h prim ((q, x), ((t * s : ℝ) : ℂ))) (Z s))) =
          -(rsf_spinMulOp (rsf_spinCoef h prim ((q, (t : ℂ) • x), (s : ℂ))) (Z s)) := by
        funext i j
        simp only [Pi.smul_apply, Pi.neg_apply, Complex.real_smul, rsf_spinMulOp_apply,
          rsf_spinCoef_scale, Finset.mul_sum, mul_neg]
        congr 1
        refine Finset.sum_congr rfl fun _ _ => by ring
      simpa only [Function.comp_def, Z, heq] using hcomp
    have hu := (hY (q, (t : ℂ) • x) ⟨hq, htx⟩).2.2 Z hZ0 hZode 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [Z, mul_one] using hu.symm
  refine ⟨Sp, Sm, hSpA, hSmA, ?_⟩
  intro q hq
  let gq : MetricField := fun x => h (q, x)
  let Spq : Point → SpinMatrix := fun x => Sp (q, x)
  let Smq : Point → SpinMatrix := fun x => Sm (q, x)
  let Fq : Point → Matrix Index Index ℂ := spinInducedFrame gq Spq Smq
  have hSp0 : Spq 0 = 1 := by
    have h1 := hScale false Yp hYpProp q hq 0 (Metric.mem_ball_self hρ'_pos) 0 (left_mem_Icc.mpr zero_le_one)
    rw [Complex.ofReal_zero, zero_smul] at h1
    ext i j
    change Yp (q, 0) 1 i j = (1 : SpinMatrix) i j
    rw [h1, (hYpProp (q, 0) ⟨hq, Metric.mem_ball_self hρ'_pos⟩).1]
  have hSm0 : Smq 0 = 1 := by
    have h1 := hScale true Ym hYmProp q hq 0 (Metric.mem_ball_self hρ'_pos) 0 (left_mem_Icc.mpr zero_le_one)
    rw [Complex.ofReal_zero, zero_smul] at h1
    ext i j
    change Ym (q, 0) 1 i j = (1 : SpinMatrix) i j
    rw [h1, (hYmProp (q, 0) ⟨hq, Metric.mem_ball_self hρ'_pos⟩).1]
  have hSp_ode : ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => Spq ((s : ℂ) • x) i j)
        (-((∑ a : Index, x a • spinUnprimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a *
            Spq ((t : ℂ) • x)) i j))
        (Icc (0 : ℝ) 1) t := by
    intro x hx t ht i j
    have hev : EqOn (fun s : ℝ => Spq ((s : ℂ) • x) i j) (fun s : ℝ => Yp (q, x) s i j) (Icc (0 : ℝ) 1) :=
      fun s hs => congrFun (congrFun (hScale false Yp hYpProp q hq x hx s hs) i) j
    have hbase := (hYpProp (q, x) ⟨hq, hx⟩).2.1 t ht
    have hproj : HasDerivWithinAt (fun s : ℝ => Yp (q, x) s i j)
        ((-(rsf_spinMulOp (rsf_spinCoef h false ((q, x), (t : ℂ))) (Yp (q, x) t))) i j)
        (Icc (0 : ℝ) 1) t := by
      let ev : (SpinIndex → SpinIndex → ℂ) →L[ℝ] ℂ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => ℂ) j).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => SpinIndex → ℂ) i)).restrictScalars ℝ
      exact ev.hasFDerivAt.comp_hasDerivWithinAt t hbase
    have hval : (-(rsf_spinMulOp (rsf_spinCoef h false ((q, x), (t : ℂ))) (Yp (q, x) t))) i j =
        -((∑ a : Index, x a • spinUnprimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a *
            Spq ((t : ℂ) • x)) i j) := by
      have hsc := hScale false Yp hYpProp q hq x hx t ht
      rw [← Finset.sum_mul]
      change -(∑ b : SpinIndex, rsf_spinCoef h false ((q, x), (t : ℂ)) i b * Yp (q, x) t b j) =
        -(∑ b : SpinIndex, (∑ a : Index, x a • spinUnprimed gq
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a) i b *
          Yp (q, (t : ℂ) • x) 1 b j)
      rw [hsc]
      rfl
    rw [hval] at hproj
    exact hproj.congr hev (hev ht)
  have hSm_ode : ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => Smq ((s : ℂ) • x) i j)
        (-((∑ a : Index, x a • spinPrimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a *
            Smq ((t : ℂ) • x)) i j))
        (Icc (0 : ℝ) 1) t := by
    intro x hx t ht i j
    have hev : EqOn (fun s : ℝ => Smq ((s : ℂ) • x) i j) (fun s : ℝ => Ym (q, x) s i j) (Icc (0 : ℝ) 1) :=
      fun s hs => congrFun (congrFun (hScale true Ym hYmProp q hq x hx s hs) i) j
    have hbase := (hYmProp (q, x) ⟨hq, hx⟩).2.1 t ht
    have hproj : HasDerivWithinAt (fun s : ℝ => Ym (q, x) s i j)
        ((-(rsf_spinMulOp (rsf_spinCoef h true ((q, x), (t : ℂ))) (Ym (q, x) t))) i j)
        (Icc (0 : ℝ) 1) t := by
      let ev : (SpinIndex → SpinIndex → ℂ) →L[ℝ] ℂ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => ℂ) j).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SpinIndex => SpinIndex → ℂ) i)).restrictScalars ℝ
      exact ev.hasFDerivAt.comp_hasDerivWithinAt t hbase
    have hval : (-(rsf_spinMulOp (rsf_spinCoef h true ((q, x), (t : ℂ))) (Ym (q, x) t))) i j =
        -((∑ a : Index, x a • spinPrimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a *
            Smq ((t : ℂ) • x)) i j) := by
      have hsc := hScale true Ym hYmProp q hq x hx t ht
      rw [← Finset.sum_mul]
      change -(∑ b : SpinIndex, rsf_spinCoef h true ((q, x), (t : ℂ)) i b * Ym (q, x) t b j) =
        -(∑ b : SpinIndex, (∑ a : Index, x a • spinPrimed gq
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a) i b *
          Ym (q, (t : ℂ) • x) 1 b j)
      rw [hsc]
      rfl
    rw [hval] at hproj
    exact hproj.congr hev (hev ht)
  have hDec : ∀ y ∈ Metric.ball (0 : Point) ρ', ∀ a : Index,
      TraceFree (spinUnprimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) y a) ∧
      TraceFree (spinPrimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) y a) ∧
      frameConnection gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) y a =
        tensorSum
          (spinUnprimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) y a)
          (spinPrimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) y a) := by
    intro y hy a
    exact rsf_local_spin_decomposition (r := ρ') hy
      (fun z hz c d => (hh c d (q, z) ⟨hq, Metric.ball_subset_ball hρ'_le_ρ hz⟩).comp
        (analyticAt_const.prod analyticAt_id))
      (fun z hz c d => (hb (q, z) ⟨hq, Metric.ball_subset_ball hρ'_le_ρ hz⟩).1 c d)
      (hAdm_r1 q hq y (Metric.ball_subset_ball hρ'_le_r1 hy)).1 a
  have hDetP : ∀ x ∈ Metric.ball (0 : Point) ρ', (Spq x).det = 1 := by
    intro x hx
    have h1 := rsf_det_eq_one_of_traceFree_ode (fun s => Spq ((s : ℂ) • x))
      (fun t => ∑ a : Index, x a • spinUnprimed gq
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a)
      (by simp [hSp0])
      (fun t ht i j => by simpa only [← Finset.sum_mul] using hSp_ode x hx t ht i j)
      (fun t ht => rsf_traceFree_radial x _ fun a => (hDec _ (rsf_smul_mem_ball ht hx) a).1)
    simpa only [Complex.ofReal_one, one_smul] using h1
  have hDetM : ∀ x ∈ Metric.ball (0 : Point) ρ', (Smq x).det = 1 := by
    intro x hx
    have h1 := rsf_det_eq_one_of_traceFree_ode (fun s => Smq ((s : ℂ) • x))
      (fun t => ∑ a : Index, x a • spinPrimed gq
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) ((t : ℂ) • x) a)
      (by simp [hSm0])
      (fun t ht i j => by simpa only [← Finset.sum_mul] using hSm_ode x hx t ht i j)
      (fun t ht => rsf_traceFree_radial x _ fun a => (hDec _ (rsf_smul_mem_ball ht hx) a).2.1)
    simpa only [Complex.ofReal_one, one_smul] using h1
  have hSpA_q : ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ i j, AnalyticAt ℂ (fun z => Spq z i j) x :=
    fun x hx i j => (hSpA i j (q, x) ⟨hq, hx⟩).comp (analyticAt_const.prod analyticAt_id)
  have hSmA_q : ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ i j, AnalyticAt ℂ (fun z => Smq z i j) x :=
    fun x hx i j => (hSmA i j (q, x) ⟨hq, hx⟩).comp (analyticAt_const.prod analyticAt_id)
  have hEuler : ∀ x ∈ Metric.ball (0 : Point) ρ', ∀ i j : SpinIndex,
      fderiv ℂ (fun z => Spq z i j) x x =
        -((∑ a : Index, x a • spinUnprimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a * Spq x) i j) ∧
      fderiv ℂ (fun z => Smq z i j) x x =
        -((∑ a : Index, x a • spinPrimed gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a * Smq x) i j) := by
    intro x hx i j
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x (1 : ℝ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
        (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).smul_const x
    constructor
    · have hf1 : HasFDerivAt (fun z => Spq z i j)
          ((fderiv ℂ (fun z => Spq z i j) x).restrictScalars ℝ) ((1 : ℂ) • x) := by
        rw [one_smul]; exact (hSpA_q x hx i j).differentiableAt.hasFDerivAt.restrictScalars ℝ
      have h1 := hf1.comp_hasDerivAt (1 : ℝ) hline
      have h2 := hSp_ode x hx 1 (right_mem_Icc.mpr zero_le_one) i j
      simp only [Complex.ofReal_one, one_smul] at h2
      exact (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _
        h1.hasDerivWithinAt h2
    · have hf1 : HasFDerivAt (fun z => Smq z i j)
          ((fderiv ℂ (fun z => Smq z i j) x).restrictScalars ℝ) ((1 : ℂ) • x) := by
        rw [one_smul]; exact (hSmA_q x hx i j).differentiableAt.hasFDerivAt.restrictScalars ℝ
      have h1 := hf1.comp_hasDerivAt (1 : ℝ) hline
      have h2 := hSm_ode x hx 1 (right_mem_Icc.mpr zero_le_one) i j
      simp only [Complex.ofReal_one, one_smul] at h2
      exact (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _
        h1.hasDerivWithinAt h2
  refine ⟨⟨hρ'_pos, hSp0, hSm0, fun x hx =>
    ⟨(hAdm_r1 q hq x (Metric.ball_subset_ball hρ'_le_r1 hx)).1,
      hSpA_q x hx, hSmA_q x hx, hDetP x hx, hDetM x hx,
      fun t ht i j => ⟨hSp_ode x hx t ht i j, hSm_ode x hx t ht i j⟩,
      hEuler x hx, rfl⟩⟩, ?_⟩
  have hFq0 : Fq 0 = 1 := by
    unfold Fq spinInducedFrame
    have htm1 : spinTensorMatrix (1 : SpinMatrix) (1 : SpinMatrix) = (1 : Matrix Index Index ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [spinTensorMatrix]
    change solderMatrix (h (q, 0)) * spinTensorMatrix (Spq 0) (Smq 0) = 1
    rw [h0 q hq, hSp0, hSm0, rsf_solderMatrix_metric, htm1, Matrix.one_mul]
  refine ⟨hFq0, fun x hx => ?_⟩
  have hx_r1 : x ∈ Metric.ball (0 : Point) r₁ := Metric.ball_subset_ball hρ'_le_r1 hx
  have hx_ρ : x ∈ Metric.ball (0 : Point) ρ := Metric.ball_subset_ball hρ'_le_ρ hx
  have hadm_x := (hAdm_r1 q hq x hx_r1).1
  have hsym_x : ∀ a b, gq x a b = gq x b a := (hb (q, x) ⟨hq, hx_ρ⟩).1
  have hsoldA : ∀ i j, AnalyticAt ℂ (fun z => solderMatrix (gq z) i j) x := fun i j =>
    MetricSolder.analyticAt_solder_component (M := gq)
      (fun a b => (hh a b (q, x) ⟨hq, hx_ρ⟩).comp (analyticAt_const.prod analyticAt_id))
      hadm_x (Pi.single j 1) i
  have htenA : ∀ i j, AnalyticAt ℂ (fun z => spinTensorMatrix (Spq z) (Smq z) i j) x := fun i j =>
    (hSpA_q x hx i.1 j.1).fun_mul (hSmA_q x hx i.2 j.2)
  refine ⟨fun i k => Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      (hsoldA i m).fun_mul (htenA m k), ?_, ?_⟩
  · have hTgram : (spinTensorMatrix (Spq x) (Smq x))ᵀ * FixedTangent.metric *
        spinTensorMatrix (Spq x) (Smq x) = FixedTangent.metric := by
      let gSL : FullSpinGroup.Spin := (⟨Spq x, hDetP x hx⟩, ⟨Smq x, hDetM x hx⟩)
      ext a b
      have hcol := FullSpinGroup.metric_columns_preserved gSL a b
      rw [← hcol]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        FullSpinGroup.vectorMatrix, spinTensorMatrix]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    calc (spinInducedFrame gq Spq Smq x)ᵀ * gq x * spinInducedFrame gq Spq Smq x
        = (spinTensorMatrix (Spq x) (Smq x))ᵀ *
            ((solderMatrix (gq x))ᵀ * gq x * solderMatrix (gq x)) *
            spinTensorMatrix (Spq x) (Smq x) := by
          dsimp only [spinInducedFrame]
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (spinTensorMatrix (Spq x) (Smq x))ᵀ * FixedTangent.metric *
            spinTensorMatrix (Spq x) (Smq x) := by
          rw [rsf_solder_congruence (gq x) hadm_x hsym_x]
      _ = FixedTangent.metric := hTgram
  · have hIntertwine := rsf_solder_radial_connection gq
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x
      hadm_x hsym_x (fun i j => (hsoldA i j).differentiableAt)
    have hEulerT : rsf_directional (fun z => spinTensorMatrix (Spq z) (Smq z)) x x =
        -(rsf_radial (frameConnection gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x) x *
          spinTensorMatrix (Spq x) (Smq x)) := by
      let Ap : SpinMatrix := ∑ a : Index, x a • spinUnprimed gq
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a
      let Am : SpinMatrix := ∑ a : Index, x a • spinPrimed gq
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a
      have hrad_ts : rsf_radial (frameConnection gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x) x =
          tensorSum Ap Am := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        unfold rsf_radial
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hsum : ∀ a : Index, frameConnection gq
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a (i1, i2) (j1, j2) =
            tensorSum
              (spinUnprimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a)
              (spinPrimed gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x a)
              (i1, i2) (j1, j2) := fun a => congrFun (congrFun (hDec x hx a).2.2 (i1, i2)) (j1, j2)
        simp_rw [hsum, tensorSum, Ap, Am, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrad_ts, rsf_tensorSum_mul]
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      change fderiv ℂ (fun z => Spq z i1 j1 * Smq z i2 j2) x x =
        -(spinTensorMatrix (Ap * Spq x) (Smq x) (i1, i2) (j1, j2) +
          spinTensorMatrix (Spq x) (Am * Smq x) (i1, i2) (j1, j2))
      have hmul := ((hSpA_q x hx i1 j1).differentiableAt.hasFDerivAt.fun_mul
        (hSmA_q x hx i2 j2).differentiableAt.hasFDerivAt).fderiv
      have hev : fderiv ℂ (fun z => Spq z i1 j1 * Smq z i2 j2) x x =
          Spq x i1 j1 * fderiv ℂ (fun z => Smq z i2 j2) x x +
          Smq x i2 j2 * fderiv ℂ (fun z => Spq z i1 j1) x x :=
        congrArg (fun L : Point →L[ℂ] ℂ => L x) hmul
      rw [hev, (hEuler x hx i1 j1).1, (hEuler x hx i2 j2).2]
      simp only [← Finset.sum_mul]
      dsimp only [spinTensorMatrix, Ap, Am]
      ring
    have hPar := rsf_product_radial_parallel (fun z => solderMatrix (gq z))
      (fun z => spinTensorMatrix (Spq z) (Smq z))
      (rsf_radial (frameConnection gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x) x)
      (rsf_radial (rsf_coordinateConnection gq (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gq) x) x)
      x (fun i j => (hsoldA i j).differentiableAt) (fun i j => (htenA i j).differentiableAt)
      hIntertwine hEulerT
    intro m k
    have hmk := congrFun (congrFun hPar m) k
    simp only [Matrix.add_apply, Matrix.zero_apply, rsf_directional, Matrix.mul_apply, rsf_radial,
      rsf_coordinateConnection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hmk
    rw [← hmk]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    dsimp only [spinInducedFrame, gq, Spq, Smq]
    rw [Matrix.mul_apply]
    ring

/-! ### Part 5: `generationRayTupleWithFrame` Agreement on Geometric Domains -/

private theorem rsf_rayTuple_eq_on_domain
    {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ} {r : ℝ}
    (hFeq : ∀ x ∈ Metric.ball (0 : Point) r, F₁ x = F₂ x)
    (P : GenerationPresentation) (Λ : ℂ) (γ : Point → Point → ℂ → Point)
    (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (T : ℝ) :
    RayTupleEqOnDomain r
      (generationRayTupleWithFrame P Λ g F₁ γ A r T)
      (generationRayTupleWithFrame P Λ g F₂ γ A r T) := by
  let e := P.physicalChart
  have hDir : ∀ c w, w ∈ canonChart r c → canonDir F₁ c w = canonDir F₂ c w := fun c w hw => by
    unfold canonDir; rw [hFeq _ (mem_ball_zero_iff.mpr hw.1)]
  have hHit : ∀ x k c w' s τ, w' ∈ canonChart r c →
      (canonHitAt F₁ γ T x k c w' s τ ↔ canonHitAt F₂ γ T x k c w' s τ) := fun x k c w' s τ hw' => by
    unfold canonHitAt; rw [hDir c w' hw']
  have hOv : (fun i j => hitOverlap F₁ γ T r (e i) (e j)) =
      (fun i j => hitOverlap F₂ γ T r (e i) (e j)) := by
    funext i j; ext w
    unfold hitOverlap
    constructor
    · rintro ⟨hw, w', hw', s, τ, hh⟩
      refine ⟨hw, w', hw', s, τ, ?_⟩
      rw [hDir (e i) w hw] at hh
      exact (hHit _ _ (e j) w' s τ hw').mp hh
    · rintro ⟨hw, w', hw', s, τ, hh⟩
      refine ⟨hw, w', hw', s, τ, ?_⟩
      rw [← hDir (e i) w hw] at hh
      exact (hHit _ _ (e j) w' s τ hw').mpr hh
  have hPhi : ∀ i j, ∀ w ∈ canonChart r (e i),
      hitTransition F₁ γ T r e i j w = hitTransition F₂ γ T r e i j w := fun i j w hw => by
    unfold hitTransition
    congr 1; funext w'
    refine propext (and_congr_right fun hw' => ?_)
    rw [hDir (e i) w hw]
    exact exists_congr fun s => exists_congr fun τ => hHit _ _ (e j) w' s τ hw'
  have hAlpha : ∀ i, ∀ w ∈ canonChart r (e i),
      hilbertForm g F₁ e i w = hilbertForm g F₂ e i w := fun i w hw => by
    unfold hilbertForm hilbertCovec
    simp only [hDir (e i) w hw]
  have hScale : ∀ i j, ∀ w ∈ hitOverlap F₁ γ T r (e i) (e j),
      hitTransition F₁ γ T r e i j w ∈ canonChart r (e j) →
      hitContactScale F₁ γ T e (hitTransition F₁ γ T r e) i j w =
        hitContactScale F₂ γ T e (hitTransition F₂ γ T r e) i j w ∧
      tractorTransition F₁ γ A T e (hitTransition F₁ γ T r e) i j w =
        tractorTransition F₂ γ A T e (hitTransition F₂ γ T r e) i j w := by
    intro i j w hw hφw
    have hwU : w ∈ canonChart r (e i) := hw.1
    have hφ_eq := hPhi i j w hwU
    have hφw2 : hitTransition F₂ γ T r e i j w ∈ canonChart r (e j) := by rwa [← hφ_eq]
    constructor
    · unfold hitContactScale hitSpeed
      congr 1; congr 1; funext s
      refine propext (exists_congr fun τ => ?_)
      rw [hDir (e i) w hwU, hφ_eq]
      exact hHit _ _ (e j) _ s τ hφw2
    · unfold tractorTransition hitTime
      have hF_i : F₁ (hitBase (e i) w) = F₂ (hitBase (e i) w) :=
        hFeq _ (mem_ball_zero_iff.mpr hwU.1)
      have hF_j : F₁ (hitBase (e j) (hitTransition F₁ γ T r e i j w)) =
          F₂ (hitBase (e j) (hitTransition F₂ γ T r e i j w)) := by
        rw [hφ_eq]; exact hFeq _ (mem_ball_zero_iff.mpr hφw2.1)
      have hht : (Classical.epsilon fun τ : ℂ => ∃ s : ℂ,
          canonHitAt F₁ γ T (hitBase (e i) w) (canonDir F₁ (e i) w) (e j)
            (hitTransition F₁ γ T r e i j w) s τ) =
          (Classical.epsilon fun τ : ℂ => ∃ s : ℂ,
          canonHitAt F₂ γ T (hitBase (e i) w) (canonDir F₂ (e i) w) (e j)
            (hitTransition F₂ γ T r e i j w) s τ) := by
        congr 1; funext τ
        refine propext (exists_congr fun s => ?_)
        rw [hDir (e i) w hwU, hφ_eq]
        exact hHit _ _ (e j) _ s τ hφw2
      rw [hht, hF_i, hF_j, hDir (e i) w hwU]
  have hQ : ∀ x ∈ Metric.ball (0 : MPt) r, ∀ a b z,
      skyFamily F₁ γ T r e x a b z = skyFamily F₂ γ T r e x a b z := by
    intro x hx a b z
    unfold skyFamily skyBranch
    congr 2; congr 1; funext p
    unfold skyHits
    refine propext (and_congr_right fun hp1 => and_congr_right fun _ => ?_)
    rw [hFeq x hx]
    exact hHit _ _ _ p.1 p.2.1 p.2.2 hp1
  exact ⟨rfl, hOv, hPhi, hAlpha, hScale, hQ, rfl, rfl, rfl, rfl⟩

private theorem rsf_hitFlowData_iff
    {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ r K T : ℝ} (hr : 0 < r)
    (hFeq : ∀ x ∈ Metric.ball (0 : Point) r, F₁ x = F₂ x) :
    IsHitFlowData g F₁ γ ρ₀ r K T ↔ IsHitFlowData g F₂ γ ρ₀ r K T := by
  have hRF : IsRadialFrameOn g r F₁ ↔ IsRadialFrameOn g r F₂ := by
    constructor <;> intro hRF
    · refine ⟨by rw [← hFeq 0 (Metric.mem_ball_self hr)]; exact hRF.1, fun x hx => ?_⟩
      have hx_ev : ∀ i k, (fun y => F₂ y i k) =ᶠ[𝓝 x] (fun y => F₁ y i k) := fun i k =>
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
          congrFun (congrFun (hFeq y hy).symm i) k
      refine ⟨fun i k => ((hRF.2 x hx).1 i k).congr (hx_ev i k).symm,
        by rw [← hFeq x hx]; exact (hRF.2 x hx).2.1, fun m k => ?_⟩
      rw [(hx_ev m k).fderiv_eq, ← hFeq x hx]
      exact (hRF.2 x hx).2.2 m k
    · refine ⟨by rw [hFeq 0 (Metric.mem_ball_self hr)]; exact hRF.1, fun x hx => ?_⟩
      have hx_ev : ∀ i k, (fun y => F₁ y i k) =ᶠ[𝓝 x] (fun y => F₂ y i k) := fun i k =>
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
          congrFun (congrFun (hFeq y hy) i) k
      refine ⟨fun i k => ((hRF.2 x hx).1 i k).congr (hx_ev i k).symm,
        by rw [hFeq x hx]; exact (hRF.2 x hx).2.1, fun m k => ?_⟩
      rw [(hx_ev m k).fderiv_eq, hFeq x hx]
      exact (hRF.2 x hx).2.2 m k
  unfold IsHitFlowData
  constructor <;> intro h
  · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hRF.mp h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, fun d y z hy hz1 hz2 => ?_, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, fun y hy a b => ?_, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [← hFeq y (mem_ball_zero_iff.mpr hy)]; exact h.2.2.2.2.2.2.2.1 d y z hy hz1 hz2
    · rw [← hFeq y (mem_ball_zero_iff.mpr hy)]; exact h.2.2.2.2.2.2.2.2.2.2.1 y hy a b
  · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hRF.mpr h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, fun d y z hy hz1 hz2 => ?_, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, fun y hy a b => ?_, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [hFeq y (mem_ball_zero_iff.mpr hy)]; exact h.2.2.2.2.2.2.2.1 d y z hy hz1 hz2
    · rw [hFeq y (mem_ball_zero_iff.mpr hy)]; exact h.2.2.2.2.2.2.2.2.2.2.1 y hy a b

private theorem rsf_hitTransition_iff
    {F₁ F₂ : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {T r : ℝ} (e : K5Chart ≃ Bool × Bool)
    (hFeq : ∀ x ∈ Metric.ball (0 : Point) r, F₁ x = F₂ x) :
    IsHitTransition F₁ γ T r e (hitTransition F₁ γ T r e) ↔
      IsHitTransition F₂ γ T r e (hitTransition F₂ γ T r e) := by
  have hDir : ∀ c w, w ∈ canonChart r c → canonDir F₁ c w = canonDir F₂ c w := fun c w hw => by
    unfold canonDir; rw [hFeq _ (mem_ball_zero_iff.mpr hw.1)]
  have hHit : ∀ x k c w' s τ, w' ∈ canonChart r c →
      (canonHitAt F₁ γ T x k c w' s τ ↔ canonHitAt F₂ γ T x k c w' s τ) := fun x k c w' s τ hw' => by
    unfold canonHitAt; rw [hDir c w' hw']
  have hOv : ∀ i j, hitOverlap F₁ γ T r (e i) (e j) = hitOverlap F₂ γ T r (e i) (e j) := fun i j => by
    ext w; unfold hitOverlap
    constructor
    · rintro ⟨hw, w', hw', s, τ, hh⟩
      exact ⟨hw, w', hw', s, τ, (hHit _ _ (e j) w' s τ hw').mp (by rwa [hDir (e i) w hw] at hh)⟩
    · rintro ⟨hw, w', hw', s, τ, hh⟩
      exact ⟨hw, w', hw', s, τ, (hHit _ _ (e j) w' s τ hw').mpr (by rwa [← hDir (e i) w hw] at hh)⟩
  have hPhi : ∀ i j, ∀ w ∈ canonChart r (e i),
      hitTransition F₁ γ T r e i j w = hitTransition F₂ γ T r e i j w := fun i j w hw => by
    unfold hitTransition; congr 1; funext w'
    refine propext (and_congr_right fun hw' => ?_)
    rw [hDir (e i) w hw]
    exact exists_congr fun s => exists_congr fun τ => hHit _ _ (e j) w' s τ hw'
  constructor <;> intro h i j w hw
  · have hw1 : w ∈ hitOverlap F₁ γ T r (e i) (e j) := by rwa [hOv i j]
    obtain ⟨hφ, s, τ, hh, hu⟩ := h i j w hw1
    have hφeq := hPhi i j w hw.1
    rw [hφeq] at hφ hh hu
    refine ⟨hφ, s, τ, (hHit _ _ (e j) _ s τ hφ).mp (by rwa [hDir (e i) w hw.1] at hh),
      fun w' s' τ' hw' hh' => hu w' s' τ' hw' ((hHit _ _ (e j) w' s' τ' hw').mpr
        (by rwa [← hDir (e i) w hw.1] at hh'))⟩
  · have hw2 : w ∈ hitOverlap F₂ γ T r (e i) (e j) := by rwa [← hOv i j]
    obtain ⟨hφ, s, τ, hh, hu⟩ := h i j w hw2
    have hφeq := hPhi i j w hw.1
    rw [← hφeq] at hφ hh hu
    refine ⟨hφ, s, τ, (hHit _ _ (e j) _ s τ hφ).mpr (by rwa [← hDir (e i) w hw.1] at hh),
      fun w' s' τ' hw' hh' => hu w' s' τ' hw' ((hHit _ _ (e j) w' s' τ' hw').mp
        (by rwa [hDir (e i) w hw.1] at hh'))⟩

/-! ### Part 6: Clause (2) — Unique Binding to Any `IsRadialFrameOn g R F` -/

private theorem rsf_clause2
    (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family)
    (hEqFrame : T_4_2_physical_radial_frame_eq_of_same_metric) :
    ∀ (g : MetricField) (R : ℝ) (F : Point → Matrix Index Index ℂ),
      0 < R →
      (∀ x ∈ Metric.ball (0 : Point) R,
        (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧
        (∀ a b, g x a b = g x b a) ∧ (g x).det ≠ 0) →
      IsRadialFrameOn g R F →
      ∃ (rSpin : ℝ) (Sp Sm : Point → SpinMatrix),
        0 < rSpin ∧ rSpin ≤ R ∧
        IsInitializedRadialSpinFrameOn g rSpin F Sp Sm ∧
        (∀ Sp' Sm' : Point → SpinMatrix,
          IsInitializedRadialSpinFrameOn g rSpin F Sp' Sm' →
          ∀ x ∈ Metric.ball (0 : Point) rSpin, Sp' x = Sp x ∧ Sm' x = Sm x) ∧
        (∀ (P : GenerationPresentation) (Λ : ℂ) (γ : Point → Point → ℂ → Point)
          (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (r T : ℝ),
          0 < r → r ≤ rSpin →
          RayTupleEqOnDomain r
            (generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T)
            (generationRayTupleWithFrame P Λ g F γ A r T) ∧
          (∀ ρ₀ K : ℝ,
            IsHitFlowData g (spinInducedFrame g Sp Sm) γ ρ₀ r K T ↔ IsHitFlowData g F γ ρ₀ r K T) ∧
          (IsHitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart
              (hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart) ↔
            IsHitTransition F γ T r P.physicalChart
              (hitTransition F γ T r P.physicalChart))) := by
  intro g R F hR hg hRF
  have hg0 : g 0 = FixedTangent.metric := by
    have h1 := (hRF.2 0 (Metric.mem_ball_self hR)).2.1
    rw [hRF.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  have hcomp : IsCompact (Metric.closedBall (0 : Point) (R / 2)) := isCompact_closedBall _ _
  have hsub : Metric.closedBall (0 : Point) (R / 2) ⊆ Metric.ball (0 : Point) R :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  have hBnd : ∃ K : ℝ, ∀ x ∈ Metric.ball (0 : Point) (R / 2), ∀ a b : Index,
      ‖g x a b‖ ≤ K ∧ ‖(g x)⁻¹ a b‖ ≤ K := by
    have hex : ∀ a b : Index, ∃ K₁ K₂ : ℝ,
        (∀ x ∈ Metric.closedBall (0 : Point) (R / 2), ‖g x a b‖ ≤ K₁) ∧
        (∀ x ∈ Metric.closedBall (0 : Point) (R / 2), ‖(g x)⁻¹ a b‖ ≤ K₂) := by
      intro a b
      have hc1 : ContinuousOn (fun x => ‖g x a b‖) (Metric.closedBall (0 : Point) (R / 2)) :=
        fun x hx => ((hg x (hsub hx)).1 a b).continuousAt.norm.continuousWithinAt
      have hc2 : ContinuousOn (fun x => ‖(g x)⁻¹ a b‖) (Metric.closedBall (0 : Point) (R / 2)) :=
        fun x hx => (AnalyticMatrixInverse.analyticAt_inverse_component g
          (hg x (hsub hx)).1 (hg x (hsub hx)).2.2 a b).continuousAt.norm.continuousWithinAt
      obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn hc1
      obtain ⟨K₂, hK₂⟩ := hcomp.exists_bound_of_continuousOn hc2
      exact ⟨K₁, K₂, fun x hx => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK₁ x hx),
        fun x hx => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK₂ x hx)⟩
    choose K₁ K₂ hK₁ hK₂ using hex
    let K : ℝ := (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun a : Index =>
      Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun b : Index => max (K₁ a b) (K₂ a b))
    refine ⟨K, fun x hx a b => ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : Point) (R / 2) := Metric.ball_subset_closedBall hx
    have hle : max (K₁ a b) (K₂ a b) ≤ K :=
      (Finset.le_sup' (f := fun b' : Index => max (K₁ a b') (K₂ a b')) (Finset.mem_univ b)).trans
        (Finset.le_sup' (f := fun a' : Index =>
          Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun b' : Index => max (K₁ a' b') (K₂ a' b'))
          (Finset.mem_univ a))
    exact ⟨(hK₁ a b x hx').trans ((le_max_left _ _).trans hle),
      (hK₂ a b x hx').trans ((le_max_right _ _).trans hle)⟩
  obtain ⟨K, hK⟩ := hBnd
  obtain ⟨rSpin, hrSpin, hrSpin_le, hLift⟩ := rsf_clause1 hΓ hode (R / 2) K (half_pos hR)
  obtain ⟨Sp0, Sm0, _, _, hRes⟩ := hLift ℂ Set.univ (fun p => g p.2) isOpen_univ
    (fun a b p hp => (hg p.2 (Metric.ball_subset_ball (half_le_self hR.le) hp.2)).1 a b |>.comp
      analyticAt_snd)
    (fun p hp =>
      ⟨(hg p.2 (Metric.ball_subset_ball (half_le_self hR.le) hp.2)).2.1,
        (hg p.2 (Metric.ball_subset_ball (half_le_self hR.le) hp.2)).2.2,
        hK p.2 hp.2⟩)
    (fun _ _ => hg0)
  obtain ⟨hSpinInit, hRadSpin⟩ := hRes 0 (Set.mem_univ _)
  let Sp : Point → SpinMatrix := fun x => Sp0 (0, x)
  let Sm : Point → SpinMatrix := fun x => Sm0 (0, x)
  have hrSpinR : rSpin ≤ R := hrSpin_le.trans (half_le_self hR.le)
  have hFR : IsRadialFrameOn g rSpin F :=
    ⟨hRF.1, fun x hx => hRF.2 x (Metric.ball_subset_ball hrSpinR hx)⟩
  have hFeq : ∀ x ∈ Metric.ball (0 : Point) rSpin, spinInducedFrame g Sp Sm x = F x := fun x hx =>
    hEqFrame hRadSpin hFR
      (fun y hy => ⟨(hg y (Metric.ball_subset_ball hrSpinR (mem_ball_zero_iff.mpr hy))).1,
        (hg y (Metric.ball_subset_ball hrSpinR (mem_ball_zero_iff.mpr hy))).2.2⟩)
      (fun y hy => ⟨(hg y (Metric.ball_subset_ball hrSpinR (mem_ball_zero_iff.mpr hy))).1,
        (hg y (Metric.ball_subset_ball hrSpinR (mem_ball_zero_iff.mpr hy))).2.2⟩)
      (fun _ _ => rfl) x (mem_ball_zero_iff.mp hx)
  have hInitF : IsInitializedRadialSpinFrameOn g rSpin F Sp Sm :=
    ⟨hSpinInit.1, hSpinInit.2.1, hSpinInit.2.2.1, fun x hx =>
      let h := hSpinInit.2.2.2 x hx
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.trans (hFeq x hx)⟩⟩
  refine ⟨rSpin, Sp, Sm, hrSpin, hrSpinR, hInitF, ?_, ?_⟩
  · intro Sp' Sm' hInit' x hx
    have hDec : ∀ t ∈ Icc (0 : ℝ) 1,
        TraceFree (∑ a : Index, x a • spinUnprimed g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a) ∧
        TraceFree (∑ a : Index, x a • spinPrimed g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a) := by
      intro t ht
      have htx := rsf_smul_mem_ball ht hx
      have hd := fun a => rsf_local_spin_decomposition (r := rSpin) htx
        (fun z hz => (hg z (Metric.ball_subset_ball hrSpinR hz)).1)
        (fun z hz => (hg z (Metric.ball_subset_ball hrSpinR hz)).2.1)
        (hInitF.2.2.2 _ htx).1 a
      exact ⟨rsf_traceFree_radial x _ (fun a => (hd a).1),
        rsf_traceFree_radial x _ (fun a => (hd a).2.1)⟩
    constructor
    · have hu := rsf_spin_ode_unique (fun s => Sp' ((s : ℂ) • x)) (fun s => Sp ((s : ℂ) • x))
        (fun t => ∑ a : Index, x a • spinUnprimed g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a)
        (by simp [hInit'.2.1]) (by simp [hInitF.2.1])
        (by simpa only [Complex.ofReal_one, one_smul] using (hInit'.2.2.2 x hx).2.2.2.1)
        (fun t ht i j => by simpa only [← Finset.sum_mul] using ((hInit'.2.2.2 x hx).2.2.2.2.2.1 t ht i j).1)
        (fun t ht i j => by simpa only [← Finset.sum_mul] using ((hInitF.2.2.2 x hx).2.2.2.2.2.1 t ht i j).1)
        (fun t ht => (hDec t ht).1)
      simpa only [Complex.ofReal_one, one_smul] using hu
    · have hu := rsf_spin_ode_unique (fun s => Sm' ((s : ℂ) • x)) (fun s => Sm ((s : ℂ) • x))
        (fun t => ∑ a : Index, x a • spinPrimed g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a)
        (by simp [hInit'.2.2.1]) (by simp [hInitF.2.2.1])
        (by simpa only [Complex.ofReal_one, one_smul] using (hInit'.2.2.2 x hx).2.2.2.2.1)
        (fun t ht i j => by simpa only [← Finset.sum_mul] using ((hInit'.2.2.2 x hx).2.2.2.2.2.1 t ht i j).2)
        (fun t ht i j => by simpa only [← Finset.sum_mul] using ((hInitF.2.2.2 x hx).2.2.2.2.2.1 t ht i j).2)
        (fun t ht => (hDec t ht).2)
      simpa only [Complex.ofReal_one, one_smul] using hu
  · intro P Λ γ A r T hr hr_le
    have hFeq_r : ∀ x ∈ Metric.ball (0 : Point) r, spinInducedFrame g Sp Sm x = F x :=
      fun x hx => hFeq x (Metric.ball_subset_ball hr_le hx)
    exact ⟨rsf_rayTuple_eq_on_domain hFeq_r P Λ γ A T,
      fun ρ₀ K' => rsf_hitFlowData_iff hr hFeq_r,
      rsf_hitTransition_iff P.physicalChart hFeq_r⟩

/-! ### Part 7: Clause (3) — Binding to `A.frame`, `W.frame`, and §6.3 Storage Invariance -/

private theorem rsf_clause3a
    (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family)
    (hEqFrame : T_4_2_physical_radial_frame_eq_of_same_metric) :
    ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
      {E : Sec5ExecutionTranscript k} {F_norm : FiniteGenerationNormalization k},
      IsFullFiniteSourceNormalizationV2 P a E F_norm →
      ∀ N p, p ∈ F_norm.nearby →
        ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
          IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F_norm.domain N p) L A
            (E.readout N p) →
          ∀ᶠ ε in 𝓝 (0 : ℂ),
            ∃ (rSpin : ℝ) (Sp Sm : Point → SpinMatrix),
              0 < rSpin ∧ rSpin ≤ A.chartRadius ∧
              IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
              ∀ r : ℝ, 0 < r → r ≤ rSpin →
                RayTupleEqOnDomain r
                  (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                    (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε)
                    r A.timeRadius)
                  (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                    (A.frame ε) (A.geodesic ε) (A.parallelTractor ε)
                    r A.timeRadius) := by
  intro k P a E F_norm _ N p _ L A hTrans
  filter_upwards [hTrans.1] with ε hε
  have hHF := hε.1
  have hR : 0 < A.chartRadius := hHF.1
  have hRρ : A.chartRadius < A.ambientRadius := hHF.2.2.1
  obtain ⟨rSpin, Sp, Sm, hrSpin, hrSpin_le, hInit, _, hRay⟩ :=
    rsf_clause2 hΓ hode hEqFrame (L.metric ε) A.chartRadius (A.frame ε) hR
      (fun x hx => hHF.2.2.2.2.1 x ((mem_ball_zero_iff.mp hx).trans hRρ))
      hHF.2.2.2.2.2.1
  exact ⟨rSpin, Sp, Sm, hrSpin, hrSpin_le, hInit, fun r hr hr_le =>
    (hRay P (ε * a.label p) (A.geodesic ε) (A.parallelTractor ε) r A.timeRadius hr hr_le).1⟩

private theorem rsf_clause3b
    (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family)
    (hEqFrame : T_4_2_physical_radial_frame_eq_of_same_metric) :
    ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {Tb Tin : ℝ}
      {W : CartanGenerationWitness k},
      IsGenerationInput a →
      IsProp61AnalyticWitness P a Tb Tin W →
      ∀ K : Set (GenerationParam k), IsCompact K → K ⊆ a.base →
        ∃ (Ω : Set (GenerationParam k × ℂ)) (rSpin : ℝ)
          (Sp Sm : (GenerationParam k × ℂ) × Point → SpinMatrix),
          IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
          Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧
          0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
          (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
          (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
          ∀ p ε, (p, ε) ∈ Ω →
            IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε)
              (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
            ∀ r : ℝ, 0 < r → r ≤ rSpin →
              RayTupleEqOnDomain r
                (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                  (spinInducedFrame (W.metric p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)))
                  (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
                (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                  (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius) := by
  intro k P a Tb Tin W ha hW K hK hKbase
  obtain ⟨h1Tb, hTbTin, _hWTb, hWTin, hCW, hCWt, _, _⟩ := hW
  let Tmid : ℝ := (Tb + Tin) / 2
  have hTbMid : Tb < Tmid := by dsimp only [Tmid]; linarith
  have hMidTin : Tmid < Tin := by dsimp only [Tmid]; linarith
  have h1Mid : 1 < Tmid := h1Tb.trans hTbMid
  have hCWmid := hCWt Tmid h1Mid hMidTin
  obtain ⟨δ₁, hδ₁, hK₁⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hK₂⟩ := hK.exists_cthickening_subset_open ha.1 hKbase
  let δU : ℝ := min δ₁ δ₂
  have hδU : 0 < δU := lt_min hδ₁ hδ₂
  let U : Set (GenerationParam k) := thickening (δU / 2) K
  have hUo : IsOpen U := isOpen_thickening
  have hKU : K ⊆ U := self_subset_thickening (half_pos hδU) K
  have hclUbase : closure U ⊆ a.base :=
    (closure_minimal (thickening_subset_cthickening (δU / 2) K) isClosed_cthickening).trans
      ((cthickening_mono (by linarith [min_le_right δ₁ δ₂]) K).trans hK₂)
  have hclUcomp : IsCompact (closure U) :=
    hK₁.of_isClosed_subset isClosed_closure
      ((closure_minimal (thickening_subset_cthickening (δU / 2) K) isClosed_cthickening).trans
        (cthickening_mono (by linarith [min_le_left δ₁ δ₂]) K))
  let Ω : Set (GenerationParam k × ℂ) := U ×ˢ Metric.ball (0 : ℂ) Tmid
  have hΩo : IsOpen Ω := hUo.prod isOpen_ball
  have hKΩ : K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω :=
    prod_mono hKU (Metric.closedBall_subset_ball hTbMid)
  have hΩsub : Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin :=
    prod_mono (subset_closure.trans hclUbase) (Metric.ball_subset_ball hMidTin.le)
  obtain ⟨p₀, hp₀⟩ := ha.2.2.1
  have hHF0 := (hCW.2.2.2.2.2 p₀ (ha.2.2.2.1 hp₀) 0
    (Metric.mem_closedBall_self (by linarith))).2.2.2.1
  have hR_pos : 0 < W.chartRadius := hHF0.1
  have hR_lt : W.chartRadius < W.radius := hHF0.2.2.1
  let ρ : ℝ := W.chartRadius / 2
  have hρ_pos : 0 < ρ := half_pos hR_pos
  have hρ_lt_R : ρ < W.chartRadius := half_lt_self hR_pos
  have hρ_lt_rad : ρ < W.radius := hρ_lt_R.trans hR_lt
  let Cbox : Set ((GenerationParam k × ℂ) × Point) :=
    (closure U ×ˢ Metric.closedBall (0 : ℂ) Tmid) ×ˢ Metric.closedBall (0 : Point) ρ
  have hCcomp : IsCompact Cbox := (hclUcomp.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  have hCsub_an : ∀ v ∈ Cbox,
      v.1.1 ∈ a.base ∧ v.1.2 ∈ Metric.ball (0 : ℂ) W.Tin ∧ v.2 ∈ Metric.ball (0 : Point) W.radius := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    exact ⟨hclUbase hp, by rw [hWTin]; exact Metric.closedBall_subset_ball hMidTin hε,
      Metric.closedBall_subset_ball hρ_lt_rad hx⟩
  have hCprop : ∀ v ∈ Cbox,
      (∀ i j, W.metric v.1.1 v.1.2 v.2 i j = W.metric v.1.1 v.1.2 v.2 j i) ∧
      (W.metric v.1.1 v.1.2 v.2).det ≠ 0 := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    have hm := (hCWmid.2.2.2.2.2 p (hclUbase hp) ε hε).2.1.2.2 x
      (Metric.closedBall_subset_ball hρ_lt_rad hx)
    exact ⟨hm.2.2.1, hm.2.1⟩
  have hBnd : ∃ M : ℝ, ∀ v ∈ Cbox, ∀ i j : Index,
      ‖W.metric v.1.1 v.1.2 v.2 i j‖ ≤ M ∧ ‖(W.metric v.1.1 v.1.2 v.2)⁻¹ i j‖ ≤ M := by
    have hMetA : ∀ v ∈ Cbox, ∀ i j : Index,
        AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × Point => W.metric u.1.1 u.1.2 u.2 i j) v :=
      fun v hv i j =>
        (hCW.2.2.2.1 i j (v.1.1, v.1.2, v.2) (hCsub_an v hv)).comp
          (f := fun u : (GenerationParam k × ℂ) × Point => (u.1.1, u.1.2, u.2))
          ((analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
    have hex : ∀ i j : Index, ∃ M₁ M₂ : ℝ,
        (∀ v ∈ Cbox, ‖W.metric v.1.1 v.1.2 v.2 i j‖ ≤ M₁) ∧
        (∀ v ∈ Cbox, ‖(W.metric v.1.1 v.1.2 v.2)⁻¹ i j‖ ≤ M₂) := by
      intro i j
      have hc1 : ContinuousOn (fun v : (GenerationParam k × ℂ) × Point => ‖W.metric v.1.1 v.1.2 v.2 i j‖) Cbox :=
        fun v hv => (hMetA v hv i j).continuousAt.norm.continuousWithinAt
      have hc2 : ContinuousOn (fun v : (GenerationParam k × ℂ) × Point => ‖(W.metric v.1.1 v.1.2 v.2)⁻¹ i j‖) Cbox :=
        fun v hv => (AnalyticMatrixInverse.analyticAt_inverse_component
          (fun u : (GenerationParam k × ℂ) × Point => W.metric u.1.1 u.1.2 u.2)
          (hMetA v hv) (hCprop v hv).2 i j).continuousAt.norm.continuousWithinAt
      obtain ⟨M₁, hM₁⟩ := hCcomp.exists_bound_of_continuousOn hc1
      obtain ⟨M₂, hM₂⟩ := hCcomp.exists_bound_of_continuousOn hc2
      exact ⟨M₁, M₂, fun v hv => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₁ v hv),
        fun v hv => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₂ v hv)⟩
    choose M₁ M₂ hM₁ hM₂ using hex
    let M : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun i : Index =>
      Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun j : Index => max (M₁ i j) (M₂ i j)
    refine ⟨M, fun v hv i j => ?_⟩
    have hle : max (M₁ i j) (M₂ i j) ≤ M :=
      (Finset.le_sup' (f := fun j' : Index => max (M₁ i j') (M₂ i j')) (Finset.mem_univ j)).trans
        (Finset.le_sup' (f := fun i' : Index =>
          Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun j' : Index => max (M₁ i' j') (M₂ i' j'))
          (Finset.mem_univ i))
    exact ⟨(hM₁ i j v hv).trans ((le_max_left _ _).trans hle),
      (hM₂ i j v hv).trans ((le_max_right _ _).trans hle)⟩
  obtain ⟨M, hM⟩ := hBnd
  obtain ⟨rSpin, hrSpin, hrSpin_le, hLift⟩ := rsf_clause1 hΓ hode ρ M hρ_pos
  have hΩbox : Ω ×ˢ Metric.ball (0 : Point) ρ ⊆ Cbox :=
    prod_mono (prod_mono subset_closure Metric.ball_subset_closedBall) Metric.ball_subset_closedBall
  obtain ⟨Sp, Sm, hSpA, hSmA, hRes⟩ := hLift (GenerationParam k × ℂ) Ω
    (fun v => W.metric v.1.1 v.1.2 v.2) hΩo
    (fun i j v hv => (hCW.2.2.2.1 i j (v.1.1, v.1.2, v.2) (hCsub_an v (hΩbox hv))).comp
      (f := fun u : (GenerationParam k × ℂ) × Point => (u.1.1, u.1.2, u.2))
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)))
    (fun v hv => ⟨(hCprop v (hΩbox hv)).1, (hCprop v (hΩbox hv)).2, hM v (hΩbox hv)⟩)
    (fun q hq => (hCWmid.2.2.2.2.2 q.1 (hclUbase (subset_closure hq.1)) q.2
      (Metric.ball_subset_closedBall hq.2)).2.1.2.1)
  have hrSpinR : rSpin ≤ W.chartRadius := hrSpin_le.trans hρ_lt_R.le
  refine ⟨Ω, rSpin, Sp, Sm, hΩo, hKΩ, hΩsub, hrSpin, hrSpinR, hSpA, hSmA, fun p ε hpe => ?_⟩
  obtain ⟨hSpinInit, hRadSpin⟩ := hRes (p, ε) hpe
  have hCWpe := hCWmid.2.2.2.2.2 p (hclUbase (subset_closure hpe.1)) ε
    (Metric.ball_subset_closedBall hpe.2)
  have hRFW : IsRadialFrameOn (W.metric p ε) rSpin (W.frame p ε) :=
    ⟨hCWpe.2.2.1.1, fun x hx =>
      hCWpe.2.2.1.2 x (Metric.ball_subset_ball (hrSpinR.trans hR_lt.le) hx)⟩
  have hFeq : ∀ x ∈ Metric.ball (0 : Point) rSpin,
      spinInducedFrame (W.metric p ε) (fun y => Sp ((p, ε), y)) (fun y => Sm ((p, ε), y)) x =
        W.frame p ε x := fun x hx =>
    hEqFrame hRadSpin hRFW
      (fun y hy =>
        let hm := hCWpe.2.1.2.2 y (Metric.ball_subset_ball (hrSpinR.trans hR_lt.le)
          (mem_ball_zero_iff.mpr hy))
        ⟨hm.1, hm.2.1⟩)
      (fun y hy =>
        let hm := hCWpe.2.1.2.2 y (Metric.ball_subset_ball (hrSpinR.trans hR_lt.le)
          (mem_ball_zero_iff.mpr hy))
        ⟨hm.1, hm.2.1⟩)
      (fun _ _ => rfl) x (mem_ball_zero_iff.mp hx)
  have hInitW : IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε)
      (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) :=
    ⟨hSpinInit.1, hSpinInit.2.1, hSpinInit.2.2.1, fun x hx =>
      let h := hSpinInit.2.2.2 x hx
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.trans (hFeq x hx)⟩⟩
  refine ⟨hInitW, fun r _ hr_le => ?_⟩
  exact rsf_rayTuple_eq_on_domain (fun x hx => hFeq x (Metric.ball_subset_ball hr_le hx))
    P (ε * a.label p) (W.geodesic p ε) (W.parallelTractor p ε) W.timeRadius

private theorem rsf_clause3c :
    ∀ (P : GenerationPresentation) (Λ : ℂ) (g : MetricField)
      (F : Point → Matrix Index Index ℂ) (Sp Sm : Point → SpinMatrix)
      (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
      (rSpin r T : ℝ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart),
      IsInitializedRadialSpinFrameOn g rSpin F Sp Sm →
      0 < r → r ≤ rSpin →
      let physSpin := generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T
      let physF := generationRayTupleWithFrame P Λ g F γ A r T
      IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) →
      (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval Y true x ∈ Metric.ball (0 : MPt) r) →
      (IsLaunchChartNormalization P D Y physSpin normalized ↔
        IsLaunchChartNormalization P D Y physF normalized) ∧
      (IsPushedForwardSkies D Y physSpin normalized ↔
        IsPushedForwardSkies D Y physF normalized) ∧
      (IsConjugateNormalizedOverlaps D Y physSpin normalized ↔
        IsConjugateNormalizedOverlaps D Y physF normalized) ∧
      ((∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ canonChart r (P.physicalChart i)) →
        ∀ (flow : K5Chart → ℝ → P9Pt → P9Pt),
          (∀ i, ∀ z ∈ D.chart i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            P.toPhysical i (flow i t z) ∈ canonChart r (P.physicalChart i)) →
          (∀ i, ∀ z ∈ D.chart i,
            generationRayForms physSpin i (storedMoser Y i false z) =
              generationRayForms physF i (storedMoser Y i false z) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              generationRayForms physSpin i (P.toPhysical i (flow i t z)) =
                generationRayForms physF i (P.toPhysical i (flow i t z)))) := by
  intro P Λ g F Sp Sm γ A rSpin r T D Y normalized hInit _ hr_le physSpin physF hHitT hEvalR
  have hFeq : ∀ x ∈ Metric.ball (0 : Point) r, spinInducedFrame g Sp Sm x = F x := fun x hx =>
    (hInit.2.2.2 x (Metric.ball_subset_ball hr_le hx)).2.2.2.2.2.2.2
  have hRT := rsf_rayTuple_eq_on_domain (g := g) hFeq P Λ γ A T
  rcases normalized with ⟨U, O, φ, α, c, Q, G, H, I, Yp, Tp⟩
  obtain ⟨_, hOeq, hPhiEq, hAlphaEq, hScaleEq, hQeq, _, _, _, _⟩ := hRT
  have hPhi_on_O : ∀ i j, ∀ w ∈ hitOverlap F γ T r (P.physicalChart i) (P.physicalChart j),
      hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart i j w =
        hitTransition F γ T r P.physicalChart i j w ∧
      hitContactScale (spinInducedFrame g Sp Sm) γ T P.physicalChart
          (hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart) i j w =
        hitContactScale F γ T P.physicalChart (hitTransition F γ T r P.physicalChart) i j w := by
    intro i j w hw
    have hw1 : w ∈ hitOverlap (spinInducedFrame g Sp Sm) γ T r (P.physicalChart i) (P.physicalChart j) := by
      have h := congrFun (congrFun hOeq i) j
      exact h.symm ▸ hw
    have hφeq := hPhiEq i j w hw.1
    have hφin : hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart i j w ∈
        canonChart r (P.physicalChart j) := by
      rw [hφeq]; exact (hHitT i j w hw).1
    exact ⟨hφeq, (hScaleEq i j w hw1 hφin).1⟩
  have hCoord_of_in : ∀ (p₀ : K5Chart × P9Pt) (i : K5Chart),
      AtlasInChart (fun a b => hitOverlap F γ T r (P.physicalChart a) (P.physicalChart b)) p₀ i →
      atlasCoord (hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart) p₀ i =
        atlasCoord (hitTransition F γ T r P.physicalChart) p₀ i := fun p₀ i hin =>
    hPhiEq p₀.1 i p₀.2 hin.1
  have hOij : ∀ i j,
      hitOverlap (spinInducedFrame g Sp Sm) γ T r (P.physicalChart i) (P.physicalChart j) =
        hitOverlap F γ T r (P.physicalChart i) (P.physicalChart j) :=
    fun i j => congrFun (congrFun hOeq i) j
  have hAndIff : ∀ {P₁ P₂ Q₁ Q₂ : Prop}, (P₁ ↔ P₂) → (P₂ → (Q₁ ↔ Q₂)) → (P₁ ∧ Q₁ ↔ P₂ ∧ Q₂) :=
    fun hP hQ => ⟨fun ⟨h1, h2⟩ => ⟨hP.mp h1, (hQ (hP.mp h1)).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨hP.mpr h1, (hQ h1).mpr h2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsLaunchChartNormalization physSpin physF generationRayTupleWithFrame
    dsimp only
    refine and_congr_right fun _ => and_congr ?_ ?_
    · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun z =>
        forall_congr' fun _ => ?_
      rw [hOij i j]
      refine and_congr_right fun hw => ?_
      have hpc := hPhi_on_O i j _ hw
      rw [hpc.1, hpc.2]
    · refine forall_congr' fun x => forall_congr' fun hx =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun i => forall_congr' fun q =>
        forall_congr' fun _ => ?_
      have hqeq := hQeq (storedEval Y true x) (hEvalR x hx)
        (P.physicalChart i).1 (P.physicalChart i).2
        (Y (.graphDirectionInverse i 0) (x, q), Y (.graphDirectionInverse i 1) (x, q))
      rw [hqeq]
      refine hAndIff (by unfold AtlasInChart; rw [hOeq]) fun hin => ?_
      rw [hCoord_of_in _ i hin]
  · unfold IsPushedForwardSkies physSpin physF generationRayTupleWithFrame
    dsimp only
    refine forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun a => forall_congr' fun b => forall_congr' fun u => ?_
    rw [hQeq (storedEval Y true x) (hEvalR x hx) (!a) (!b) (-u.1, -u.2)]
    refine exists_congr fun j => exists_congr fun z => and_congr_right fun _ => ?_
    refine hAndIff (by unfold AtlasInChart; rw [hOeq]) fun hin => ?_
    rw [hCoord_of_in _ j hin]
  · unfold IsConjugateNormalizedOverlaps physSpin physF generationRayTupleWithFrame
    dsimp only
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have hset : {z | z ∈ D.chart i ∧
        storedMoser Y i false z ∈ hitOverlap (spinInducedFrame g Sp Sm) γ T r (P.physicalChart i) (P.physicalChart j) ∧
        hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart i j (storedMoser Y i false z) ∈
          storedMoser Y j false '' D.chart j} =
      {z | z ∈ D.chart i ∧
        storedMoser Y i false z ∈ hitOverlap F γ T r (P.physicalChart i) (P.physicalChart j) ∧
        hitTransition F γ T r P.physicalChart i j (storedMoser Y i false z) ∈
          storedMoser Y j false '' D.chart j} := by
      ext z
      change (z ∈ D.chart i ∧
        storedMoser Y i false z ∈ hitOverlap (spinInducedFrame g Sp Sm) γ T r (P.physicalChart i) (P.physicalChart j) ∧
        hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart i j (storedMoser Y i false z) ∈
          storedMoser Y j false '' D.chart j) ↔
        (z ∈ D.chart i ∧
        storedMoser Y i false z ∈ hitOverlap F γ T r (P.physicalChart i) (P.physicalChart j) ∧
        hitTransition F γ T r P.physicalChart i j (storedMoser Y i false z) ∈
          storedMoser Y j false '' D.chart j)
      rw [hOij i j]
      refine and_congr_right fun _ => and_congr_right fun hw => ?_
      rw [(hPhi_on_O i j _ hw).1]
    rw [hset]
  · intro hM flow hflow i z hz
    exact ⟨hAlphaEq i _ (hM i z hz), fun t ht => hAlphaEq i _ (hflow i z hz t ht)⟩

theorem S_6_3_radial_spin_frame_lift_v1_v1
    (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family)
    (hEqFrame : T_4_2_physical_radial_frame_eq_of_same_metric) :
    T_6_3_radial_spin_frame_lift_v1 :=
  ⟨rsf_clause1 hΓ hode,
   rsf_clause2 hΓ hode hEqFrame,
   rsf_clause3a hΓ hode hEqFrame,
   rsf_clause3b hΓ hode hEqFrame,
   rsf_clause3c⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
