module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_form_descent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open ActualMatrixGaugeCurvature ActualCoordinateCalculus ActualMetricCovariantSlotCommutator
open SpinConnectionAlgebra
open scoped BigOperators Matrix Topology ContDiff

/-! ### Part 1: Basic linear algebra, typed projections, `alphaVec5`, `det` calculus, and spinor identities -/

private abbrev dProj2 (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private abbrev dProj3 (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private abbrev dProj5 (i : Fin 5) : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private abbrev dProjIdx (i : Index) : Point →L[ℂ] ℂ := ContinuousLinearMap.proj i

private theorem d_fin2_eq (i : SpinIndex) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

private theorem d_one_ne_zero : (1 : SpinIndex) ≠ 0 := by decide

private theorem d_bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem d_hasFDerivAt_congr_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {f' g' : E →L[ℂ] F} {x : E}
    (h : HasFDerivAt f f' x) (heq : f' = g') : HasFDerivAt f g' x :=
  heq ▸ h

private theorem d_slice_fderiv_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E × F → G) (x : E) (y : F) (hf : DifferentiableAt ℂ f (x, y)) :
    HasFDerivAt (fun x' : E => f (x', y))
      ((fderiv ℂ f (x, y)).comp ((ContinuousLinearMap.id ℂ E).prod 0)) x :=
  hf.hasFDerivAt.comp x ((ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk (hasFDerivAt_const y x))

private theorem d_slice_fderiv_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E × F → G) (x : E) (y : F) (hf : DifferentiableAt ℂ f (x, y)) :
    HasFDerivAt (fun y' : F => f (x, y'))
      ((fderiv ℂ f (x, y)).comp ((0 : F →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F))) y :=
  hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (ContinuousLinearMap.id ℂ F).hasFDerivAt)

private theorem d_connection_symm (g inverse : MetricField) (x : Point)
    (hSymNear : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c m : Index) :
    connection g inverse x b c m = connection g inverse x c b m := by
  unfold connection
  congr 1
  funext n
  unfold CoordinateCurvature.lowerConnection metricFirst
  rw [coordPartial_congr (hSymNear.mono (fun y hy => hy b c)) n]
  ring

private theorem d_metric_mul_self : metric * metric = 1 := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]

private theorem d_frame_det_ne_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * h x * E x = metric) : (E x).det ≠ 0 := by
  have hmd : metric.det ≠ 0 := by
    intro hm0
    have h1 := congrArg Matrix.det d_metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one, hm0, mul_zero] at h1
    exact zero_ne_one h1
  intro he0
  have h1 := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, he0, zero_mul, mul_zero] at h1
  exact hmd h1.symm

private def dToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem d_continuous_toLp2_norm :
    Continuous (fun x : Point => ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖) :=
  continuous_norm.comp dToLp2CLM.continuous

private theorem d_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem d_norm_alphaFree_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private def dAlphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun A =>
    dProjIdx (if a then (A, (0 : SpinIndex)) else (A, (1 : SpinIndex)))

private theorem dAlphaFreeCLM_apply (a : Bool) (x : Point) :
    dAlphaFreeCLM a x = alphaFree a x := by
  ext A
  cases a <;> rfl

private def dAlphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun idx : Index =>
      if a then
        if idx.2 = 0 then 0
        else if idx.1 = 0 then dProj3 0
        else dProj3 1
      else
        if idx.2 = 0 then
          if idx.1 = 0 then dProj3 0
          else dProj3 1
        else 0)
    (dProj3 2)

private theorem dAlphaSectionCLM_apply (a : Bool) (z : Fin 3 → ℂ) :
    dAlphaSectionCLM a z = alphaSection a z := by
  apply Prod.ext
  · ext ⟨A, A'⟩
    cases a <;> fin_cases A <;> fin_cases A' <;>
      simp [dAlphaSectionCLM, alphaSection, alphaMkPoint]
  · cases a <;> rfl

private theorem d_alphaSectionVec_eq (a : Bool) (j : Fin 3) :
    alphaSectionVec a j = dAlphaSectionCLM a (Pi.single j 1) :=
  (dAlphaSectionCLM_apply a (Pi.single j 1)).symm

private def dAlphaVec5CLM : (Point × ℂ) →L[ℂ] (Fin 5 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 5 =>
    match i with
    | ⟨0, _⟩ => (dProjIdx ((0 : SpinIndex), (0 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    | ⟨1, _⟩ => (dProjIdx ((0 : SpinIndex), (1 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    | ⟨2, _⟩ => (dProjIdx ((1 : SpinIndex), (0 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    | ⟨3, _⟩ => (dProjIdx ((1 : SpinIndex), (1 : SpinIndex))).comp (ContinuousLinearMap.fst ℂ Point ℂ)
    | ⟨4, _⟩ => ContinuousLinearMap.snd ℂ Point ℂ

private theorem dAlphaVec5CLM_apply (W : Point × ℂ) :
    dAlphaVec5CLM W = alphaVec5 W := by
  ext i
  fin_cases i <;> rfl

private def dFin5ToProdCLM : (Fin 5 → ℂ) →L[ℂ] (Point × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun idx : Index =>
      match idx with
      | (⟨0, _⟩, ⟨0, _⟩) => dProj5 0
      | (⟨0, _⟩, ⟨1, _⟩) => dProj5 1
      | (⟨1, _⟩, ⟨0, _⟩) => dProj5 2
      | (⟨1, _⟩, ⟨1, _⟩) => dProj5 3)
    (dProj5 4)

private theorem d_vec5_fin5_left (W : Point × ℂ) :
    dFin5ToProdCLM (alphaVec5 W) = W := by
  apply Prod.ext
  · ext ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl
  · rfl

private theorem d_vec5_add (W₁ W₂ : Point × ℂ) :
    alphaVec5 (W₁ + W₂) = alphaVec5 W₁ + alphaVec5 W₂ := by
  simpa only [dAlphaVec5CLM_apply] using dAlphaVec5CLM.map_add W₁ W₂

private theorem d_vec5_smul (c : ℂ) (W : Point × ℂ) :
    alphaVec5 (c • W) = c • alphaVec5 W := by
  simpa only [dAlphaVec5CLM_apply] using dAlphaVec5CLM.map_smul c W

private def dVecFieldJac (U : Point × ℂ → Point × ℂ) (p : Point × ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => alphaVec5 (fderiv ℂ U p (dFin5ToProdCLM (Pi.single j 1))) i

private theorem d_vec5_basis_decomp (W : Point × ℂ) :
    W = ∑ j : Fin 5, alphaVec5 W j • dFin5ToProdCLM (Pi.single j 1) := by
  conv_lhs => rw [← d_vec5_fin5_left W]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private theorem d_vecFieldJac_mulVec (U : Point × ℂ → Point × ℂ) (p W : Point × ℂ) :
    (dVecFieldJac U p).mulVec (alphaVec5 W) = alphaVec5 (fderiv ℂ U p W) := by
  ext i
  conv_rhs => rw [d_vec5_basis_decomp W, map_sum]
  simp only [dVecFieldJac, Matrix.mulVec, dotProduct, map_smul, ← dAlphaVec5CLM_apply,
    map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem d_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h1 := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ f').prod
      (ContinuousLinearMap.toSpanSingleton ℂ g')) (1 : ℂ) = (f', g') := by
    apply Prod.ext <;> simp
  simpa only [h2] using h1.hasDerivAt

private theorem d_differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
      funext (fun y => Finset.prod_insert ha)
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem d_differentiableAt_det {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (M : E → Matrix α α ℂ) (x : E)
    (hM : ∀ i j, DifferentiableAt ℂ (fun y => M y i j) x) :
    DifferentiableAt ℂ (fun y => (M y).det) x := by
  have hfun : (fun y => (M y).det) = fun y =>
      ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact DifferentiableAt.fun_sum (fun σ _ =>
    (d_differentiableAt_finset_prod Finset.univ (fun i y => M y (σ i) i) x
      (fun i _ => hM (σ i) i)).const_mul _)

private theorem d_differentiableAt_det_inv {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (M : E → Matrix α α ℂ) (x : E)
    (hdet : (M x).det ≠ 0) (hM : ∀ i j, DifferentiableAt ℂ (fun y => M y i j) x) :
    DifferentiableAt ℂ (fun y => ((M y)⁻¹).det) x := by
  have hfun : (fun y => ((M y)⁻¹).det) = fun y => ((M y).det)⁻¹ := by
    funext y; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [hfun]
  exact (d_differentiableAt_det M x hM).inv hdet

private theorem d_hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ → ℂ) (f' : ι → ℂ) (t₀ : ℂ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t₀) * f' i) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℂ)
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t :=
      funext (fun t => Finset.prod_insert ha)
    rw [hfun]
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    apply hmul.congr_deriv
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

private theorem d_hasDerivAt_det {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℂ → Matrix α α ℂ) (M' : Matrix α α ℂ) (t₀ : ℂ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => (M t).det) (∑ i : α, ((M t₀).updateRow i (M' i)).det) t₀ := by
  have hdet (A : Matrix α α ℂ) :
      A.det = ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, A i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hfun : (fun t => (M t).det) =
      fun t => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M t i (σ i) :=
    funext (fun t => hdet (M t))
  rw [hfun]
  have hd : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M t i (σ i))
      (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i : α, (∏ j ∈ Finset.univ.erase i, M t₀ j (σ j)) * M' i (σ i)) t₀ :=
    HasDerivAt.fun_sum (fun σ _ =>
      (d_hasDerivAt_finset_prod Finset.univ (fun i t => M t i (σ i)) (fun i => M' i (σ i)) t₀
        (fun i _ => hM i (σ i))).const_mul _)
  apply hd.congr_deriv
  simp_rw [hdet, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro σ _
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (M t₀).updateRow i (M' i) j (σ j)) (Finset.mem_univ i)]
  have h0 : (M t₀).updateRow i (M' i) i (σ i) = M' i (σ i) := by simp
  rw [h0, mul_comm]
  congr 1
  apply Finset.prod_congr rfl; intro j hj
  simp [Finset.ne_of_mem_erase hj]

private theorem d_sum_det_updateRow_mul_right {α : Type*} [Fintype α] [DecidableEq α]
    (M C : Matrix α α ℂ) :
    (∑ i : α, (M.updateRow i ((M * C) i)).det) = C.trace * M.det := by
  have hlin (a b : ℂ) : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
    have h := ((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a
    simpa only [one_mul] using h
  have h1 : HasDerivAt (fun t : ℂ => (M + t • (M * C)).det)
      (∑ i : α, (M.updateRow i ((M * C) i)).det) 0 := by
    have hd := d_hasDerivAt_det (fun t : ℂ => M + t • (M * C)) (M * C) 0 (fun i j => by
      change HasDerivAt (fun t : ℂ => M i j + t * (M * C) i j) ((M * C) i j) 0
      exact hlin (M i j) ((M * C) i j))
    simpa only [zero_smul, add_zero] using hd
  have h2 : HasDerivAt (fun t : ℂ => M.det * (1 + t • C).det) (M.det * C.trace) 0 := by
    have hd1 : HasDerivAt (fun t : ℂ => (1 + t • C).det)
        (∑ i : α, ((1 : Matrix α α ℂ).updateRow i (C i)).det) 0 := by
      have hd := d_hasDerivAt_det (fun t : ℂ => (1 : Matrix α α ℂ) + t • C) C 0 (fun i j => by
        change HasDerivAt (fun t : ℂ => (1 : Matrix α α ℂ) i j + t * C i j) (C i j) 0
        exact hlin ((1 : Matrix α α ℂ) i j) (C i j))
      simpa only [zero_smul, add_zero] using hd
    have htr : (∑ i : α, ((1 : Matrix α α ℂ).updateRow i (C i)).det) = C.trace := by
      unfold Matrix.trace Matrix.diag
      apply Finset.sum_congr rfl; intro i _
      have hrow : C i = ∑ k : α, C i k • (1 : Matrix α α ℂ) k := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      conv_lhs => rw [hrow]
      rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
    rw [htr] at hd1
    exact hd1.const_mul M.det
  have heq : (fun t : ℂ => (M + t • (M * C)).det) = fun t : ℂ => M.det * (1 + t • C).det := by
    funext t
    have hfac : M + t • (M * C) = M * ((1 : Matrix α α ℂ) + t • C) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    rw [hfac, Matrix.det_mul]
  rw [heq] at h1
  exact (h1.unique h2).trans (mul_comm _ _)

private theorem d_hasDerivAt_det_inv {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℂ → Matrix α α ℂ) (M' : Matrix α α ℂ) (t₀ : ℂ)
    (hdet : (M t₀).det ≠ 0)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => ((M t)⁻¹).det) (-((M t₀)⁻¹ * M').trace * ((M t₀)⁻¹).det) t₀ := by
  have hd : HasDerivAt (fun t => (M t).det) (((M t₀)⁻¹ * M').trace * (M t₀).det) t₀ := by
    have h1 := d_hasDerivAt_det M M' t₀ hM
    have hfac : M' = M t₀ * ((M t₀)⁻¹ * M') := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
    have htr : (∑ i : α, ((M t₀).updateRow i (M' i)).det) =
        ((M t₀)⁻¹ * M').trace * (M t₀).det := by
      conv_lhs => rw [hfac]
      exact d_sum_det_updateRow_mul_right (M t₀) ((M t₀)⁻¹ * M')
    rwa [htr] at h1
  have hinv := hd.inv hdet
  have hfun : (fun t => ((M t)⁻¹).det) = fun t => ((M t).det)⁻¹ := by
    funext t; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [hfun]
  apply hinv.congr_deriv
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp [hdet]

private theorem d_det5_updateRow_0_span (R₀ R₁ R₂ R₃ R₄ : Fin 5 → ℂ) (a b : ℂ) :
    ((Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 0 (a • R₀ + b • R₁)).det =
      a * (Matrix.of ![R₀, R₁, R₂, R₃, R₄]).det := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have h0 : (Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 0 R₀ = Matrix.of ![R₀, R₁, R₂, R₃, R₄] := by
    ext i j; fin_cases i <;> rfl
  have h1 : ((Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 0 R₁).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (0 : Fin 5)) (j := (1 : Fin 5)) (by decide) (by simp; rfl)
  rw [h0, h1, mul_zero, add_zero]

private theorem d_det5_updateRow_1_span (R₀ R₁ R₂ R₃ R₄ : Fin 5 → ℂ) (a b : ℂ) :
    ((Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 1 (a • R₀ + b • R₁)).det =
      b * (Matrix.of ![R₀, R₁, R₂, R₃, R₄]).det := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have h0 : ((Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 1 R₀).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (1 : Fin 5)) (j := (0 : Fin 5)) (by decide) (by simp; rfl)
  have h1 : (Matrix.of ![R₀, R₁, R₂, R₃, R₄]).updateRow 1 R₁ = Matrix.of ![R₀, R₁, R₂, R₃, R₄] := by
    ext i j; fin_cases i <;> rfl
  rw [h0, h1, mul_zero, zero_add]

private theorem d_det5_add_span_rows (R₀ R₁ R₂ R₃ R₄ : Fin 5 → ℂ)
    (c₀ c₁ d₀ d₁ e₀ e₁ : ℂ) :
    (Matrix.of ![R₀, R₁, R₂ + c₀ • R₀ + c₁ • R₁, R₃ + d₀ • R₀ + d₁ • R₁,
      R₄ + e₀ • R₀ + e₁ • R₁]).det =
      (Matrix.of ![R₀, R₁, R₂, R₃, R₄]).det := by
  have step (M : Matrix (Fin 5) (Fin 5) ℂ) (k : Fin 5) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (p q : ℂ)
      (hM0 : M 0 = R₀) (hM1 : M 1 = R₁) :
      (M.updateRow k (M k + p • R₀ + q • R₁)).det = M.det := by
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hz0 : (M.updateRow k R₀).det = 0 :=
      Matrix.det_zero_of_row_eq hk0 (by simp [hM0, hk0.symm])
    have hz1 : (M.updateRow k R₁).det = 0 :=
      Matrix.det_zero_of_row_eq hk1 (by simp [hM1, hk1.symm])
    rw [hz0, hz1]; simp
  let M₀ := Matrix.of ![R₀, R₁, R₂, R₃, R₄]
  let M₁ := M₀.updateRow 2 (R₂ + c₀ • R₀ + c₁ • R₁)
  let M₂ := M₁.updateRow 3 (R₃ + d₀ • R₀ + d₁ • R₁)
  let M₃ := M₂.updateRow 4 (R₄ + e₀ • R₀ + e₁ • R₁)
  have hM₃ : M₃ = Matrix.of ![R₀, R₁, R₂ + c₀ • R₀ + c₁ • R₁,
      R₃ + d₀ • R₀ + d₁ • R₁, R₄ + e₀ • R₀ + e₁ • R₁] := by
    ext i j; fin_cases i <;> rfl
  rw [← hM₃]
  have s3 : M₃.det = M₂.det := step M₂ 4 (by decide) (by decide) e₀ e₁ rfl rfl
  have s2 : M₂.det = M₁.det := step M₁ 3 (by decide) (by decide) d₀ d₁ rfl rfl
  have s1 : M₁.det = M₀.det := step M₀ 2 (by decide) (by decide) c₀ c₁ rfl rfl
  rw [s3, s2, s1]

private theorem d_det5_swap23 (R₀ R₁ B₀ B₁ B₂ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, B₁, B₀, B₂]).det = -(Matrix.of ![R₀, R₁, B₀, B₁, B₂]).det := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (2 : Fin 5) 3
  have hperm : Matrix.of ![R₀, R₁, B₁, B₀, B₂] = (Matrix.of ![R₀, R₁, B₀, B₁, B₂]).submatrix σ id := by
    ext i j; fin_cases i <;> rfl
  rw [hperm, Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

private theorem d_det5_swap34 (R₀ R₁ B₀ B₁ B₂ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, B₀, B₂, B₁]).det = -(Matrix.of ![R₀, R₁, B₀, B₁, B₂]).det := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (3 : Fin 5) 4
  have hperm : Matrix.of ![R₀, R₁, B₀, B₂, B₁] = (Matrix.of ![R₀, R₁, B₀, B₁, B₂]).submatrix σ id := by
    ext i j; fin_cases i <;> rfl
  rw [hperm, Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

private theorem d_det5_linear_rows_3 (R₀ R₁ : Fin 5 → ℂ) (B : Fin 3 → Fin 5 → ℂ)
    (v₀ v₁ v₂ : Fin 3 → ℂ) :
    (Matrix.of ![R₀, R₁, ∑ j : Fin 3, v₀ j • B j, ∑ j : Fin 3, v₁ j • B j,
      ∑ j : Fin 3, v₂ j • B j]).det =
      (Matrix.of ![v₀, v₁, v₂]).det * (Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det := by
  have hrow2 (X Y : Fin 5 → ℂ) :
      (Matrix.of ![R₀, R₁, ∑ j : Fin 3, v₀ j • B j, X, Y]).det =
        ∑ j : Fin 3, v₀ j * (Matrix.of ![R₀, R₁, B j, X, Y]).det := by
    have hu : Matrix.of ![R₀, R₁, ∑ j : Fin 3, v₀ j • B j, X, Y] =
        (Matrix.of ![R₀, R₁, 0, X, Y]).updateRow 2 (v₀ 0 • B 0 + v₀ 1 • B 1 + v₀ 2 • B 2) := by
      ext i j; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hu, Matrix.det_updateRow_add, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Fin.sum_univ_three]
    have h (k : Fin 3) : (Matrix.of ![R₀, R₁, 0, X, Y]).updateRow 2 (B k) =
        Matrix.of ![R₀, R₁, B k, X, Y] := by ext i j; fin_cases i <;> rfl
    rw [h 0, h 1, h 2]
  have hrow3 (X Y : Fin 5 → ℂ) :
      (Matrix.of ![R₀, R₁, X, ∑ j : Fin 3, v₁ j • B j, Y]).det =
        ∑ j : Fin 3, v₁ j * (Matrix.of ![R₀, R₁, X, B j, Y]).det := by
    have hu : Matrix.of ![R₀, R₁, X, ∑ j : Fin 3, v₁ j • B j, Y] =
        (Matrix.of ![R₀, R₁, X, 0, Y]).updateRow 3 (v₁ 0 • B 0 + v₁ 1 • B 1 + v₁ 2 • B 2) := by
      ext i j; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hu, Matrix.det_updateRow_add, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Fin.sum_univ_three]
    have h (k : Fin 3) : (Matrix.of ![R₀, R₁, X, 0, Y]).updateRow 3 (B k) =
        Matrix.of ![R₀, R₁, X, B k, Y] := by ext i j; fin_cases i <;> rfl
    rw [h 0, h 1, h 2]
  have hrow4 (X Y : Fin 5 → ℂ) :
      (Matrix.of ![R₀, R₁, X, Y, ∑ j : Fin 3, v₂ j • B j]).det =
        ∑ j : Fin 3, v₂ j * (Matrix.of ![R₀, R₁, X, Y, B j]).det := by
    have hu : Matrix.of ![R₀, R₁, X, Y, ∑ j : Fin 3, v₂ j • B j] =
        (Matrix.of ![R₀, R₁, X, Y, 0]).updateRow 4 (v₂ 0 • B 0 + v₂ 1 • B 1 + v₂ 2 • B 2) := by
      ext i j; fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hu, Matrix.det_updateRow_add, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Fin.sum_univ_three]
    have h (k : Fin 3) : (Matrix.of ![R₀, R₁, X, Y, 0]).updateRow 4 (B k) =
        Matrix.of ![R₀, R₁, X, Y, B k] := by ext i j; fin_cases i <;> rfl
    rw [h 0, h 1, h 2]
  rw [hrow2]
  simp_rw [hrow3, hrow4]
  have hd23 (X Y : Fin 5 → ℂ) : (Matrix.of ![R₀, R₁, X, X, Y]).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (2 : Fin 5)) (j := (3 : Fin 5)) (by decide) rfl
  have hd24 (X Y : Fin 5 → ℂ) : (Matrix.of ![R₀, R₁, X, Y, X]).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (2 : Fin 5)) (j := (4 : Fin 5)) (by decide) rfl
  have hd34 (X Y : Fin 5 → ℂ) : (Matrix.of ![R₀, R₁, X, Y, Y]).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (3 : Fin 5)) (j := (4 : Fin 5)) (by decide) rfl
  have hp021 : (Matrix.of ![R₀, R₁, B 0, B 2, B 1]).det = -(Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det :=
    d_det5_swap34 R₀ R₁ (B 0) (B 1) (B 2)
  have hp102 : (Matrix.of ![R₀, R₁, B 1, B 0, B 2]).det = -(Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det :=
    d_det5_swap23 R₀ R₁ (B 0) (B 1) (B 2)
  have hp120 : (Matrix.of ![R₀, R₁, B 1, B 2, B 0]).det = (Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det := by
    rw [d_det5_swap34, d_det5_swap23, neg_neg]
  have hp201 : (Matrix.of ![R₀, R₁, B 2, B 0, B 1]).det = (Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det := by
    rw [d_det5_swap23, d_det5_swap34, neg_neg]
  have hp210 : (Matrix.of ![R₀, R₁, B 2, B 1, B 0]).det = -(Matrix.of ![R₀, R₁, B 0, B 1, B 2]).det := by
    rw [d_det5_swap23, hp120]
  rw [Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, hd23, hd24, hd34, hp021, hp102, hp120, hp201, hp210,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem d_det5_section_false (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 1 * R₁ 3 - R₀ 3 * R₁ 1) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private theorem d_det5_section_true (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 0 * R₁ 2 - R₀ 2 * R₁ 0) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

private theorem d_alphaPiUp_eq (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    alphaPiUp a ζ A' =
      if a then (if A' = 0 then -1 else ζ) else (if A' = 0 then -ζ else 1) := by
  cases a <;> rcases d_fin2_eq A' with rfl | rfl <;>
    norm_num [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]

private theorem d_alphaSpinQuad_eq (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;>
    simp [alphaSpinQuad, alphaPiLow, d_alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem d_alphaSpinQuad_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  cases a <;> simp [d_alphaSpinQuad_eq] <;> ring

private theorem d_alphaSpinQuad_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  cases a <;> simp [d_alphaSpinQuad_eq] <;> ring

private theorem d_alphaSpinQuad_sub (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ - B₂) a ζ = alphaSpinQuad B₁ a ζ - alphaSpinQuad B₂ a ζ := by
  cases a <;> simp [d_alphaSpinQuad_eq] <;> ring

private theorem d_alphaSpinQuad_sum {ι : Type*} (s : Finset ι) (f : ι → SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (∑ i ∈ s, f i) a ζ = ∑ i ∈ s, alphaSpinQuad (f i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => cases a <;> simp [d_alphaSpinQuad_eq]
  | insert i s hi ih => rw [Finset.sum_insert hi, d_alphaSpinQuad_add, ih, Finset.sum_insert hi]

private theorem d_alphaSpinQuad_deriv_zeta (B : SpinMatrix) (hB : TraceFree B) (a : Bool) (ζ : ℂ) :
    HasDerivAt (fun z => alphaSpinQuad B a z)
      ((if a then (-2 : ℂ) else 2) * alphaLineAlpha B a ζ) ζ := by
  have htr : B 0 0 + B 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hB
  have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * ζ) ζ := by
    have h := (hasDerivAt_id ζ).mul (hasDerivAt_id ζ)
    have h' : HasDerivAt (fun z : ℂ => z * z) (2 * ζ) ζ := by
      apply h.congr_deriv; dsimp only [id_eq]; ring
    simpa only [pow_two] using h'
  cases a
  · simp only [d_alphaSpinQuad_eq, Bool.false_eq_true, ↓reduceIte, alphaLineAlpha]
    have h1 : HasDerivAt (fun z : ℂ => B 0 1 + (B 1 1 - B 0 0) * z - B 1 0 * z ^ 2)
        ((B 1 1 - B 0 0) * 1 - B 1 0 * (2 * ζ)) ζ :=
      (((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0)).const_add (B 0 1)).sub (hsq.const_mul (B 1 0))
    apply h1.congr_deriv; linear_combination -htr
  · simp only [d_alphaSpinQuad_eq, ↓reduceIte, alphaLineAlpha]
    have h1 : HasDerivAt (fun z : ℂ => -B 1 0 + (B 1 1 - B 0 0) * z + B 0 1 * z ^ 2)
        ((B 1 1 - B 0 0) * 1 + B 0 1 * (2 * ζ)) ζ :=
      (((hasDerivAt_id ζ).const_mul (B 1 1 - B 0 0)).const_add (-B 1 0)).add (hsq.const_mul (B 0 1))
    apply h1.congr_deriv; linear_combination htr

private theorem d_alphaSpinQuad_commutator (B₁ B₂ : SpinMatrix) (h₁ : TraceFree B₁)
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
    simp only [d_alphaSpinQuad_eq, alphaLineAlpha, Bool.false_eq_true, ↓reduceIte,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ht₁, ht₂] <;> ring

private theorem d_alphaLineAlpha_swap (B : SpinMatrix) (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) :
    ((if a then (-1 : ℂ) else 1) * alphaSpinQuad B a ζ) / ζ =
      alphaLineAlpha B a ζ - alphaLineAlpha B (!a) ζ⁻¹ := by
  cases a <;> simp only [d_alphaSpinQuad_eq, alphaLineAlpha, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> field_simp [hζ] <;> ring

private theorem d_alphaSpinQuad_swap (B : SpinMatrix) (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) :
    alphaSpinQuad B (!a) ζ⁻¹ = (ζ ^ 2)⁻¹ * alphaSpinQuad B a ζ := by
  cases a <;> simp only [d_alphaSpinQuad_eq, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> field_simp [hζ] <;> ring

private theorem d_alphaThetaForm_add (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p w₁ w₂ : Point × ℂ) :
    alphaThetaForm g E a p (w₁ + w₂) =
      alphaThetaForm g E a p w₁ + alphaThetaForm g E a p w₂ := by
  have hB : primedSpinConnDir g E p.1 (w₁.1 + w₂.1) =
      primedSpinConnDir g E p.1 w₁.1 + primedSpinConnDir g E p.1 w₂.1 := by
    simp only [primedSpinConnDir, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  cases a <;> simp [alphaThetaForm, hB, d_alphaSpinQuad_add] <;> ring

private theorem d_alphaThetaForm_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (c : ℂ) (w : Point × ℂ) :
    alphaThetaForm g E a p (c • w) = c * alphaThetaForm g E a p w := by
  have hB : primedSpinConnDir g E p.1 (c • w.1) = c • primedSpinConnDir g E p.1 w.1 := by
    simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  cases a <;> simp [alphaThetaForm, hB, d_alphaSpinQuad_smul] <;> ring

private theorem d_alphaSpaceVec_as_sum (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) :
    alphaSpaceVec E a A p =
      ∑ A' : SpinIndex, alphaPiUp a p.2 A' • (fun m => E p.1 m (A, A')) := by
  funext m
  simp only [alphaSpaceVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single A]
  · apply Finset.sum_congr rfl; intro A' _; simp [mul_comm]
  · intro B _ hBA
    apply Finset.sum_eq_zero; intro A' _; simp [hBA]
  · intro h; exact False.elim (h (Finset.mem_univ A))

private theorem d_alphaSpaceVec_swap (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaSpaceVec E (!a) A (alphaChartSwap p) = p.2⁻¹ • alphaSpaceVec E a A p := by
  have hpi (A' : SpinIndex) : alphaPiUp (!a) p.2⁻¹ A' = p.2⁻¹ * alphaPiUp a p.2 A' := by
    cases a <;> rcases d_fin2_eq A' with rfl | rfl <;>
      simp [d_alphaPiUp_eq] <;> field_simp [hζ]
  rw [d_alphaSpaceVec_as_sum, d_alphaSpaceVec_as_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro A' _
  change alphaPiUp (!a) p.2⁻¹ A' • (fun m => E p.1 m (A, A')) = _
  rw [hpi A', smul_smul]

private def dSwapDerivCLM (ζ : ℂ) : (Point × ℂ) →L[ℂ] (Point × ℂ) :=
  (ContinuousLinearMap.id ℂ Point).prodMap (-((ζ ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ)

private theorem d_swapDerivCLM_fst (ζ : ℂ) (w : Point × ℂ) :
    (dSwapDerivCLM ζ w).1 = w.1 := rfl

private theorem d_hasFDerivAt_alphaChartSwap (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    HasFDerivAt alphaChartSwap (dSwapDerivCLM p.2) p := by
  have h1 : HasFDerivAt (fun q : Point × ℂ => q.1) (ContinuousLinearMap.fst ℂ Point ℂ) p :=
    (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
      ((-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ) p := by
    have hi := (hasDerivAt_inv hζ).hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have hL : (-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ =
        (ContinuousLinearMap.toSpanSingleton ℂ (-((p.2 ^ 2)⁻¹))).comp
          (ContinuousLinearMap.snd ℂ Point ℂ) := by
      apply ContinuousLinearMap.ext; intro w
      change -((p.2 ^ 2)⁻¹) * w.2 = w.2 * -((p.2 ^ 2)⁻¹)
      ring
    rwa [hL]
  exact h1.prodMk h2

private theorem d_swap_alphaField (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaField h E (!a) A (alphaChartSwap p) =
      p.2⁻¹ • dSwapDerivCLM p.2 (alphaField h E a A p) := by
  apply Prod.ext
  · change alphaSpaceVec E (!a) A (alphaChartSwap p) = p.2⁻¹ • alphaSpaceVec E a A p
    exact d_alphaSpaceVec_swap E a A p hζ
  · change (if !a then (-1 : ℂ) else 1) *
        alphaSpinQuad (primedSpinConnDir h E p.1 (alphaSpaceVec E (!a) A (alphaChartSwap p))) (!a) p.2⁻¹ =
      p.2⁻¹ * (-((p.2 ^ 2)⁻¹) *
        ((if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 (alphaSpaceVec E a A p)) a p.2))
    rw [d_alphaSpaceVec_swap E a A p hζ]
    have hB : primedSpinConnDir h E p.1 (p.2⁻¹ • alphaSpaceVec E a A p) =
        p.2⁻¹ • primedSpinConnDir h E p.1 (alphaSpaceVec E a A p) := by
      simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rw [hB, d_alphaSpinQuad_smul, d_alphaSpinQuad_swap _ a p.2 hζ]
    cases a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring

private theorem d_alphaThetaForm_swap (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p W : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaThetaForm h E (!a) (alphaChartSwap p) (dSwapDerivCLM p.2 W) =
      (p.2 ^ 2)⁻¹ * alphaThetaForm h E a p W := by
  change (if !a then -((p.2 ^ 2)⁻¹) * W.2 else -(-((p.2 ^ 2)⁻¹) * W.2)) +
      alphaSpinQuad (primedSpinConnDir h E p.1 W.1) (!a) p.2⁻¹ =
    (p.2 ^ 2)⁻¹ * ((if a then W.2 else -W.2) + alphaSpinQuad (primedSpinConnDir h E p.1 W.1) a p.2)
  rw [d_alphaSpinQuad_swap _ a p.2 hζ]
  cases a
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring

private theorem d_alphaThreeForm_swap (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p W₀ W₁ W₂ : Point × ℂ) (hζ : p.2 ≠ 0) :
    alphaThreeForm h E (!a) (alphaChartSwap p) (dSwapDerivCLM p.2 W₀) (dSwapDerivCLM p.2 W₁)
        (dSwapDerivCLM p.2 W₂) =
      (p.2 ^ 4)⁻¹ * alphaThreeForm h E a p W₀ W₁ W₂ := by
  unfold alphaThreeForm
  rw [d_swap_alphaField h E a 0 p hζ, d_swap_alphaField h E a 1 p hζ,
    d_vec5_smul, d_vec5_smul]
  let D : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1, 1, 1, 1, -((p.2 ^ 2)⁻¹)]
  have hDdet : D.det = -((p.2 ^ 2)⁻¹) := by
    rw [Matrix.det_diagonal]; simp [Fin.prod_univ_five]
  have hrow (W : Point × ℂ) (j : Fin 5) :
      alphaVec5 (dSwapDerivCLM p.2 W) j = ∑ k : Fin 5, alphaVec5 W k * D k j := by
    fin_cases j <;> simp [D, alphaVec5, dSwapDerivCLM, Fin.sum_univ_five]
    ring
  let M := Matrix.of ![alphaVec5 (alphaField h E a 0 p), alphaVec5 (alphaField h E a 1 p),
    alphaVec5 W₀, alphaVec5 W₁, alphaVec5 W₂]
  have hfac :
      Matrix.of ![p.2⁻¹ • alphaVec5 (dSwapDerivCLM p.2 (alphaField h E a 0 p)),
        p.2⁻¹ • alphaVec5 (dSwapDerivCLM p.2 (alphaField h E a 1 p)),
        alphaVec5 (dSwapDerivCLM p.2 W₀), alphaVec5 (dSwapDerivCLM p.2 W₁),
        alphaVec5 (dSwapDerivCLM p.2 W₂)] =
      Matrix.diagonal ![p.2⁻¹, p.2⁻¹, 1, 1, 1] * (M * D) := by
    ext i j
    rw [Matrix.diagonal_mul]
    fin_cases i <;> simp [M, Matrix.mul_apply, hrow]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hDdet]
  simp only [Fin.prod_univ_five, Matrix.cons_val, alphaChartSwap]
  cases a
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; field_simp [hζ]; ring
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; field_simp [hζ]; ring

private def dAlphaPiSlope (a : Bool) (A' : SpinIndex) : ℂ :=
  if a then (if A' = 0 then 0 else 1) else (if A' = 0 then -1 else 0)

private theorem d_alphaPiUp_deriv_zeta (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    HasDerivAt (fun z => alphaPiUp a z A') (dAlphaPiSlope a A') ζ := by
  cases a <;> rcases d_fin2_eq A' with rfl | rfl
  · simp only [d_alphaPiUp_eq, dAlphaPiSlope, Bool.false_eq_true, ↓reduceIte]
    exact (hasDerivAt_id ζ).neg
  · simp only [d_alphaPiUp_eq, dAlphaPiSlope, Bool.false_eq_true, ↓reduceIte, d_one_ne_zero]
    exact hasDerivAt_const ζ (1 : ℂ)
  · simp only [d_alphaPiUp_eq, dAlphaPiSlope, ↓reduceIte]
    exact hasDerivAt_const ζ (-1 : ℂ)
  · simp only [d_alphaPiUp_eq, dAlphaPiSlope, ↓reduceIte, d_one_ne_zero]
    exact hasDerivAt_id ζ

private theorem d_alphaPiUp_horiz_cov (B : SpinMatrix) (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    ((if a then -1 else 1) * alphaSpinQuad B a ζ) * dAlphaPiSlope a A' +
      (B.mulVec (alphaPiUp a ζ)) A' =
    alphaLineAlpha B a ζ * alphaPiUp a ζ A' := by
  cases a <;> rcases d_fin2_eq A' with rfl | rfl <;>
    simp [d_alphaSpinQuad_eq, d_alphaPiUp_eq, alphaLineAlpha, dAlphaPiSlope,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem d_differentiableAt_primedSpinConn
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point) (n : Index)
    (hFrame : ∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y n i j) x) (i j : SpinIndex) :
    DifferentiableAt ℂ (fun y => primedSpinConn h E y n i j) x := by
  have hfun : (fun y => primedSpinConn h E y n i j) =
      fun y => (1 / 2 : ℂ) * (frameConnMatrix h E y n (0, i) (0, j) +
        frameConnMatrix h E y n (1, i) (1, j)) := by
    funext y; simp [primedSpinConn, SpinConnectionAlgebra.beta, Fin.sum_univ_two]
  rw [hfun]
  exact (((hFrame (0, i) (0, j)).differentiableAt).add ((hFrame (1, i) (1, j)).differentiableAt)).const_mul _

private theorem d_differentiableAt_alphaSpinQuad_primed
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool) (p : Point × ℂ) (n : Index)
    (hFrame : ∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y n i j) p.1) :
    DifferentiableAt ℂ (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2) p := by
  have hBn (i j : SpinIndex) : DifferentiableAt ℂ (fun q : Point × ℂ => primedSpinConn h E q.1 n i j) p :=
    (d_differentiableAt_primedSpinConn h E p.1 n hFrame i j).comp (g := fun y => primedSpinConn h E y n i j) p
      differentiableAt_fst
  have hfQ : (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2) =
      fun q => if a then -primedSpinConn h E q.1 n 1 0 +
          (primedSpinConn h E q.1 n 1 1 - primedSpinConn h E q.1 n 0 0) * q.2 +
          primedSpinConn h E q.1 n 0 1 * q.2 ^ 2
        else primedSpinConn h E q.1 n 0 1 +
          (primedSpinConn h E q.1 n 1 1 - primedSpinConn h E q.1 n 0 0) * q.2 -
          primedSpinConn h E q.1 n 1 0 * q.2 ^ 2 :=
    funext (fun q => d_alphaSpinQuad_eq _ a q.2)
  rw [hfQ]
  cases a
  · exact ((hBn 0 1).add (((hBn 1 1).sub (hBn 0 0)).mul differentiableAt_snd)).sub
      ((hBn 1 0).mul (differentiableAt_snd.pow 2))
  · exact (((hBn 1 0).neg).add (((hBn 1 1).sub (hBn 0 0)).mul differentiableAt_snd)).add
      ((hBn 0 1).mul (differentiableAt_snd.pow 2))

private theorem d_differentiableAt_alphaField
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (p : Point × ℂ)
    (hEA : ∀ i k, AnalyticAt ℂ (fun y => E y i k) p.1)
    (hFrame : ∀ n i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y n i j) p.1) :
    DifferentiableAt ℂ (alphaField h E a A) p := by
  have h1 : DifferentiableAt ℂ (fun q : Point × ℂ => (alphaField h E a A q).1) p := by
    rw [differentiableAt_pi]; intro k
    have hfk : (fun q : Point × ℂ => (alphaField h E a A q).1 k) =
        fun q => ∑ B' : SpinIndex, E q.1 k (A, B') * alphaPiUp a q.2 B' := by
      funext q; change alphaSpaceVec E a A q k = _; rw [d_alphaSpaceVec_as_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro B' _; ring
    rw [hfk]
    exact DifferentiableAt.fun_sum (fun B' _ =>
      ((hEA k (A, B')).differentiableAt.comp (g := fun y => E y k (A, B')) p differentiableAt_fst).mul
        ((d_alphaPiUp_deriv_zeta a p.2 B').differentiableAt.comp (g := fun z => alphaPiUp a z B') p differentiableAt_snd))
  have h2 : DifferentiableAt ℂ (fun q : Point × ℂ => (alphaField h E a A q).2) p := by
    have hf2 : (fun q : Point × ℂ => (alphaField h E a A q).2) =
        fun q => (if a then (-1 : ℂ) else 1) * ∑ n : Index, (alphaField h E a A q).1 n *
          alphaSpinQuad (primedSpinConn h E q.1 n) a q.2 := by
      funext q; change (if a then (-1 : ℂ) else 1) *
        alphaSpinQuad (primedSpinConnDir h E q.1 (alphaSpaceVec E a A q)) a q.2 = _
      unfold primedSpinConnDir; rw [d_alphaSpinQuad_sum]
      congr 1; apply Finset.sum_congr rfl; intro n _; rw [d_alphaSpinQuad_smul]; rfl
    rw [hf2]
    exact (DifferentiableAt.fun_sum (fun n _ =>
      (differentiableAt_pi.mp h1 n).mul
        (d_differentiableAt_alphaSpinQuad_primed h E a p n (hFrame n)))).const_mul _
  exact h1.prodMk h2

/-! ### Part 2: Parallel transport factor `tFactor` and holomorphic line bundle `lam` -/

private def dTPhaseGen (R : SpinIndex → Point × ℂ → ℂ)
    (Γa : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    (lam 0 * R 0 (Γa ((s : ℂ) • lam) z) +
     lam 1 * R 1 (Γa ((s : ℂ) • lam) z))

private def dTPhase (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  dTPhaseGen (alphaRelConn h E a) (Γ a) lam z

private def dTFactor (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  Complex.exp (-dTPhase h E Γ a lam z)

private theorem d_tPhaseGen_ray_deriv
    (R : SpinIndex → Point × ℂ → ℂ) (V : SpinIndex → Point × ℂ → Point × ℂ)
    (R₀ r : ℝ) (Ua : Set (Fin 3 → ℂ))
    (Γa : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hFields : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (∀ A : SpinIndex, AnalyticAt ℂ (R A) p) ∧
      fderiv ℂ (R 1) p (V 0 p) = fderiv ℂ (R 0) p (V 1 p))
    (hΓSpec : ∀ z ∈ Ua, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γa lam z).1 ∈ ball (0 : Point) R₀ ∧ (Γa lam z).2 ∈ ball (0 : ℂ) 2 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γa mu z)
        ((dProj2 0).smulRight (V 0 (Γa lam z)) + (dProj2 1).smulRight (V 1 (Γa lam z)))
        lam)
    (z : Fin 3 → ℂ) (hz : z ∈ Ua) (lam dlam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    let Φz : (Fin 2 → ℂ) → ℝ → ℂ := fun mu u =>
      mu 0 * R 0 (Γa ((u : ℂ) • mu) z) + mu 1 * R 1 (Γa ((u : ℂ) • mu) z);
    let g : ℝ → ℂ := fun u =>
      (u : ℂ) * (dlam 0 * R 0 (Γa ((u : ℂ) • lam) z) + dlam 1 * R 1 (Γa ((u : ℂ) • lam) z));
    let val : ℂ :=
      dlam 0 * R 0 (Γa ((s : ℂ) • lam) z) + dlam 1 * R 1 (Γa ((s : ℂ) • lam) z) +
      (s : ℂ) * (dlam 0 * (lam 0 * fderiv ℂ (R 0) (Γa ((s : ℂ) • lam) z) (V 0 (Γa ((s : ℂ) • lam) z)) +
          lam 1 * fderiv ℂ (R 0) (Γa ((s : ℂ) • lam) z) (V 1 (Γa ((s : ℂ) • lam) z))) +
        dlam 1 * (lam 0 * fderiv ℂ (R 1) (Γa ((s : ℂ) • lam) z) (V 0 (Γa ((s : ℂ) • lam) z)) +
          lam 1 * fderiv ℂ (R 1) (Γa ((s : ℂ) • lam) z) (V 1 (Γa ((s : ℂ) • lam) z))));
    fderiv ℂ (fun mu => Φz mu s) lam dlam = val ∧ HasDerivAt g val s := by
  intro Φz g val
  have hsm : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hq1 := mem_ball_zero_iff.mp hlam
    nlinarith [hs.2, norm_nonneg lam]
  have hsp := hΓSpec z hz ((s : ℂ) • lam) hsm
  have hFl := hFields (Γa ((s : ℂ) • lam) z) hsp.1 (ball_subset_ball (by norm_num) hsp.2.1)
  have hdΓ_mu : HasFDerivAt (fun mu : Fin 2 → ℂ => Γa ((s : ℂ) • mu) z)
      (((s : ℂ) • (dProj2 0).smulRight (V 0 (Γa ((s : ℂ) • lam) z)) +
        (s : ℂ) • (dProj2 1).smulRight (V 1 (Γa ((s : ℂ) • lam) z)))) lam := by
    have hcomp := hsp.2.2.comp lam ((s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).hasFDerivAt
    refine d_hasFDerivAt_congr_deriv hcomp (by
      apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul])
  have hdA_mu (A : SpinIndex) :
      HasFDerivAt (fun mu : Fin 2 → ℂ => R A (Γa ((s : ℂ) • mu) z))
        ((fderiv ℂ (R A) (Γa ((s : ℂ) • lam) z)).comp
          ((s : ℂ) • (dProj2 0).smulRight (V 0 (Γa ((s : ℂ) • lam) z)) +
            (s : ℂ) • (dProj2 1).smulRight (V 1 (Γa ((s : ℂ) • lam) z)))) lam :=
    (hFl.1 A).differentiableAt.hasFDerivAt.comp lam hdΓ_mu
  have hdΦ_mu := ((dProj2 0).hasFDerivAt.fun_mul (hdA_mu 0)).fun_add ((dProj2 1).hasFDerivAt.fun_mul (hdA_mu 1))
  have hval_eq : fderiv ℂ (fun mu => Φz mu s) lam dlam = val := by
    have hfd : fderiv ℂ (fun mu => Φz mu s) lam = _ := hdΦ_mu.fderiv
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      map_add, map_smul, smul_eq_mul, hFl.2, val]
    ring
  have hd_ray : HasDerivAt (fun u : ℝ => (u : ℂ) • lam) lam s := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const lam
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using h1
  have hdΓ_s : HasDerivAt (fun u : ℝ => Γa ((u : ℂ) • lam) z)
      (lam 0 • V 0 (Γa ((s : ℂ) • lam) z) + lam 1 • V 1 (Γa ((s : ℂ) • lam) z)) s := by
    have hc := (hsp.2.2.restrictScalars ℝ).comp_hasDerivAt s hd_ray
    exact hc.congr_deriv (by
      change ((dProj2 0).smulRight (V 0 (Γa ((s : ℂ) • lam) z)) +
        (dProj2 1).smulRight (V 1 (Γa ((s : ℂ) • lam) z))) lam = _
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply])
  have hdA_s (A : SpinIndex) :
      HasDerivAt (fun u : ℝ => R A (Γa ((u : ℂ) • lam) z))
        (fderiv ℂ (R A) (Γa ((s : ℂ) • lam) z)
          (lam 0 • V 0 (Γa ((s : ℂ) • lam) z) + lam 1 • V 1 (Γa ((s : ℂ) • lam) z))) s := by
    have hR : HasFDerivAt (R A) ((fderiv ℂ (R A) (Γa ((s : ℂ) • lam) z)).restrictScalars ℝ)
        (Γa ((s : ℂ) • lam) z) :=
      (hFl.1 A).differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact (hR.comp_hasDerivAt s hdΓ_s).congr_deriv rfl
  have hdg := (Complex.ofRealCLM.hasDerivAt (x := s)).fun_mul
    (((hdA_s 0).const_mul (dlam 0)).fun_add ((hdA_s 1).const_mul (dlam 1)))
  refine ⟨hval_eq, hdg.congr_deriv ?_⟩
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, map_add, map_smul,
    smul_eq_mul, val]

private theorem d_tPhaseGen_diff_and_fderiv
    (hIntFderiv : T_holo_interval_integral_fderiv)
    (R : SpinIndex → Point × ℂ → ℂ)
    (V : SpinIndex → Point × ℂ → Point × ℂ)
    (R₀ r : ℝ) (Ua : Set (Fin 3 → ℂ))
    (Γa : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (hUopen : IsOpen Ua)
    (hFields : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (∀ A : SpinIndex, AnalyticAt ℂ (R A) p) ∧
      fderiv ℂ (R 1) p (V 0 p) = fderiv ℂ (R 0) p (V 1 p))
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γa q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ Ua))
    (hΓSpec : ∀ z ∈ Ua, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γa lam z).1 ∈ ball (0 : Point) R₀ ∧ (Γa lam z).2 ∈ ball (0 : ℂ) 2 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γa mu z)
        ((dProj2 0).smulRight (V 0 (Γa lam z)) + (dProj2 1).smulRight (V 1 (Γa lam z)))
        lam) :
    DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => dTPhaseGen R Γa q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ Ua) ∧
    ∀ z ∈ Ua, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt (fun mu : Fin 2 → ℂ => dTPhaseGen R Γa mu z)
        (R 0 (Γa lam z) • dProj2 0 + R 1 (Γa lam z) • dProj2 1)
        lam := by
  let W : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) := ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ Ua
  have hWopen : IsOpen W := isOpen_ball.prod hUopen
  let G : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γa q.1 q.2
  let Φ : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) → ℝ → ℂ := fun q s =>
    q.1 0 * R 0 (Γa ((s : ℂ) • q.1) q.2) + q.1 1 * R 1 (Γa ((s : ℂ) • q.1) q.2)
  have hscale_mem (q : (Fin 2 → ℂ) × (Fin 3 → ℂ)) (hq : q ∈ W) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ((s : ℂ) • q.1, q.2) ∈ W := by
    refine ⟨?_, hq.2⟩
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hq1 := mem_ball_zero_iff.mp hq.1
    nlinarith [hs.2, norm_nonneg q.1]
  have hΓ_in (q : (Fin 2 → ℂ) × (Fin 3 → ℂ)) (hq : q ∈ W) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (Γa ((s : ℂ) • q.1) q.2).1 ∈ ball (0 : Point) R₀ ∧
      (Γa ((s : ℂ) • q.1) q.2).2 ∈ ball (0 : ℂ) 4 := by
    have hsp := hΓSpec q.2 hq.2 ((s : ℂ) • q.1) (hscale_mem q hq s hs).1
    exact ⟨hsp.1, ball_subset_ball (by norm_num) hsp.2.1⟩
  have hΦCont : ContinuousOn (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => Φ p.1 p.2)
      (W ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    have hGCont : ContinuousAt (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        Γa ((p.2 : ℂ) • p.1.1) p.1.2) (q, s) := by
      have harg : ContinuousAt (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
          ((p.2 : ℂ) • p.1.1, p.1.2)) (q, s) :=
        ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_fst.comp continuous_fst)).continuousAt.prodMk
          (continuous_snd.comp continuous_fst).continuousAt
      exact (hΓAn _ (hscale_mem q hq s hs)).continuousAt.comp
        (g := G) (f := fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => ((p.2 : ℂ) • p.1.1, p.1.2)) harg
    have hA (A : SpinIndex) : ContinuousAt (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        R A (Γa ((p.2 : ℂ) • p.1.1) p.1.2)) (q, s) :=
      ((hFields _ (hΓ_in q hq s hs).1 (hΓ_in q hq s hs).2).1 A).continuousAt.comp
        (g := R A) (f := fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => Γa ((p.2 : ℂ) • p.1.1) p.1.2) hGCont
    have hc0 : ContinuousAt (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => p.1.1 0) (q, s) :=
      ((continuous_apply (0 : Fin 2)).comp (continuous_fst.comp continuous_fst)).continuousAt
    have hc1 : ContinuousAt (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => p.1.1 1) (q, s) :=
      ((continuous_apply (1 : Fin 2)).comp (continuous_fst.comp continuous_fst)).continuousAt
    exact ((hc0.mul (hA 0)).add (hc1.mul (hA 1))).continuousWithinAt
  have hΦDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : DifferentiableOn ℂ (fun q => Φ q s) W := by
    intro q hq
    have harg : DifferentiableAt ℂ (fun q' : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
        ((s : ℂ) • q'.1, q'.2)) q :=
      (differentiableAt_fst.const_smul (s : ℂ)).prodMk differentiableAt_snd
    have hG : DifferentiableAt ℂ (fun q' : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
        Γa ((s : ℂ) • q'.1) q'.2) q :=
      (hΓAn _ (hscale_mem q hq s hs)).differentiableAt.comp (g := G) q harg
    have hA (A : SpinIndex) : DifferentiableAt ℂ (fun q' : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
        R A (Γa ((s : ℂ) • q'.1) q'.2)) q :=
      ((hFields _ (hΓ_in q hq s hs).1 (hΓ_in q hq s hs).2).1 A).differentiableAt.comp
        (g := R A) q hG
    have hd0 : DifferentiableAt ℂ (fun q' : (Fin 2 → ℂ) × (Fin 3 → ℂ) => q'.1 0) q :=
      ((dProj2 0).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).differentiableAt
    have hd1 : DifferentiableAt ℂ (fun q' : (Fin 2 → ℂ) × (Fin 3 → ℂ) => q'.1 1) q :=
      ((dProj2 1).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).differentiableAt
    exact ((hd0.mul (hA 0)).add (hd1.mul (hA 1))).differentiableWithinAt
  obtain ⟨hDiffW, _⟩ := hIntFderiv ((Fin 2 → ℂ) × (Fin 3 → ℂ)) W Φ 0 1 hWopen zero_le_one
    hΦCont hΦDiff
  refine ⟨hDiffW, ?_⟩
  intro z hz lam hlam
  let Φz : (Fin 2 → ℂ) → ℝ → ℂ := fun mu s => Φ (mu, z) s
  have hΦzCont : ContinuousOn (fun p : (Fin 2 → ℂ) × ℝ => Φz p.1 p.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ Icc (0 : ℝ) 1) :=
    hΦCont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨⟨hp.1, hz⟩, hp.2⟩)
  have hΦzDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      DifferentiableOn ℂ (fun mu => Φz mu s) (ball (0 : Fin 2 → ℂ) (2 * r)) := by
    intro mu hmu
    have hPair : DifferentiableAt ℂ (fun x : Fin 2 → ℂ => (x, z)) mu :=
      (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).differentiableAt.prodMk (differentiableAt_const z)
    have hd := ((hΦDiff s hs (mu, z) ⟨hmu, hz⟩).differentiableAt (hWopen.mem_nhds ⟨hmu, hz⟩)).comp
      (g := fun q => Φ q s) mu hPair
    exact hd.differentiableWithinAt
  obtain ⟨hDiffB, hDerivB⟩ := hIntFderiv (Fin 2 → ℂ) (ball (0 : Fin 2 → ℂ) (2 * r)) Φz 0 1
    isOpen_ball zero_le_one hΦzCont hΦzDiff
  have hDiffAt : DifferentiableAt ℂ (fun mu : Fin 2 → ℂ => dTPhaseGen R Γa mu z) lam :=
    (hDiffB lam hlam).differentiableAt (isOpen_ball.mem_nhds hlam)
  have hFderivEq : fderiv ℂ (fun mu : Fin 2 → ℂ => dTPhaseGen R Γa mu z) lam =
      R 0 (Γa lam z) • dProj2 0 + R 1 (Γa lam z) • dProj2 1 := by
    apply ContinuousLinearMap.ext; intro dlam
    change fderiv ℂ (fun y => ∫ s in (0 : ℝ)..1, Φz y s) lam dlam = _
    rw [hDerivB lam hlam dlam]
    let g : ℝ → ℂ := fun u =>
      (u : ℂ) * (dlam 0 * R 0 (Γa ((u : ℂ) • lam) z) + dlam 1 * R 1 (Γa ((u : ℂ) • lam) z))
    have hRay (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
      d_tPhaseGen_ray_deriv R V R₀ r Ua Γa hFields hΓSpec z hz lam dlam hlam s hs
    have hFTC_deriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g (fderiv ℂ (fun mu => Φz mu s) lam dlam) s := by
      have hr := hRay s hs
      rw [hr.1]; exact hr.2
    have hInt : IntervalIntegrable (fun s : ℝ => fderiv ℂ (fun mu => Φz mu s) lam dlam)
        MeasureTheory.volume 0 1 := by
      have hContI : ContinuousOn (fun s : ℝ => fderiv ℂ (fun mu => Φz mu s) lam dlam) (Icc 0 1) := by
        apply ContinuousOn.congr _ (fun s hs => (hRay s hs).1)
        intro s hs
        have hsm := (hscale_mem (lam, z) ⟨hlam, hz⟩ s hs).1
        have hin := hΓ_in (lam, z) ⟨hlam, hz⟩ s hs
        have hFl := hFields _ hin.1 hin.2
        have hcΓ : ContinuousAt (fun u : ℝ => Γa ((u : ℂ) • lam) z) s :=
          (hΓAn _ ⟨hsm, hz⟩).continuousAt.comp (g := G) (f := fun u : ℝ => ((u : ℂ) • lam, z))
            ((Complex.continuous_ofReal.smul continuous_const).continuousAt.prodMk continuousAt_const)
        have hcA (A : SpinIndex) : ContinuousAt (fun u : ℝ => R A (Γa ((u : ℂ) • lam) z)) s :=
          (hFl.1 A).continuousAt.comp (g := R A) (f := fun u : ℝ => Γa ((u : ℂ) • lam) z) hcΓ
        have hcDF (A : SpinIndex) : ContinuousAt (fun u : ℝ => fderiv ℂ (R A) (Γa ((u : ℂ) • lam) z)) s :=
          (hFl.1 A).fderiv.continuousAt.comp (g := fderiv ℂ (R A)) (f := fun u : ℝ => Γa ((u : ℂ) • lam) z) hcΓ
        have hcE (B : SpinIndex) : ContinuousAt (fun u : ℝ => V B (Γa ((u : ℂ) • lam) z)) s := by
          have heqE : (fun u : ℝ => V B (Γa ((u : ℂ) • lam) z)) =ᶠ[𝓝 s]
              (fun u : ℝ => fderiv ℂ G (((u : ℂ) • lam, z)) (Pi.single B 1, 0)) := by
            have hOpenS : IsOpen {u : ℝ | (u : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r)} :=
              isOpen_ball.preimage (Complex.continuous_ofReal.smul continuous_const)
            filter_upwards [hOpenS.mem_nhds hsm] with u hu
            have hsp := hΓSpec z hz ((u : ℂ) • lam) hu
            have hslice := d_slice_fderiv_fst G ((u : ℂ) • lam) z (hΓAn _ ⟨hu, hz⟩).differentiableAt
            have hfe := hslice.unique hsp.2.2
            have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single B 1)) hfe
            rcases d_fin2_eq B with rfl | rfl <;>
              simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hv.symm
          have hcDFG : ContinuousAt (fun u : ℝ => fderiv ℂ G (((u : ℂ) • lam, z)) (Pi.single B 1, 0)) s :=
            ((ContinuousLinearMap.apply ℂ (Point × ℂ) (Pi.single B 1, (0 : Fin 3 → ℂ))).continuous.continuousAt.comp
              (f := fun u : ℝ => fderiv ℂ G ((u : ℂ) • lam, z))
              ((hΓAn.fderiv _ ⟨hsm, hz⟩).continuousAt.comp
                (g := fderiv ℂ G) (f := fun u : ℝ => ((u : ℂ) • lam, z))
                ((Complex.continuous_ofReal.smul continuous_const).continuousAt.prodMk continuousAt_const)))
          exact hcDFG.congr heqE.symm
        have hcApp (A B : SpinIndex) : ContinuousAt (fun u : ℝ =>
            fderiv ℂ (R A) (Γa ((u : ℂ) • lam) z) (V B (Γa ((u : ℂ) • lam) z))) s :=
          (hcDF A).clm_apply (hcE B)
        exact ((((continuousAt_const.mul (hcA 0)).add (continuousAt_const.mul (hcA 1))).add
          (Complex.continuous_ofReal.continuousAt.mul
            ((continuousAt_const.mul ((continuousAt_const.mul (hcApp 0 0)).add
                (continuousAt_const.mul (hcApp 0 1)))).add
             (continuousAt_const.mul ((continuousAt_const.mul (hcApp 1 0)).add
                (continuousAt_const.mul (hcApp 1 1)))))))).continuousWithinAt
      exact hContI.intervalIntegrable_of_Icc zero_le_one
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hFTC_deriv s (by rwa [Set.uIcc_of_le zero_le_one] at hs)) hInt
    rw [hval]
    dsimp only [g]
    simp only [Complex.ofReal_one, one_smul, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [← hFderivEq]
  exact hDiffAt.hasFDerivAt

private theorem d_tFactor_diff_and_fderiv
    (hIntFderiv : T_holo_interval_integral_fderiv)
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (hUopen : IsOpen (U a))
    (hFields : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p))
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hΓSpec : ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ a lam z).1 ∈ ball (0 : Point) R₀ ∧ (Γ a lam z).2 ∈ ball (0 : ℂ) 2 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
        ((dProj2 0).smulRight (alphaFieldNorm h E a 0 (Γ a lam z)) +
          (dProj2 1).smulRight (alphaFieldNorm h E a 1 (Γ a lam z)))
        lam) :
    DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => dTFactor h E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
    (∀ z ∈ U a, dTFactor h E Γ a 0 z = 1 ∧
      ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), dTFactor h E Γ a lam z ≠ 0) ∧
    ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt (fun mu : Fin 2 → ℂ => dTFactor h E Γ a mu z)
        ((-dTFactor h E Γ a lam z) •
          (alphaRelConn h E a 0 (Γ a lam z) • dProj2 0 +
           alphaRelConn h E a 1 (Γ a lam z) • dProj2 1))
        lam := by
  obtain ⟨hPdiff, hPfderiv⟩ := d_tPhaseGen_diff_and_fderiv hIntFderiv (alphaRelConn h E a)
    (alphaFieldNorm h E a) R₀ r (U a) (Γ a) hUopen hFields hΓAn hΓSpec
  refine ⟨fun q hq => (Complex.differentiable_exp _).comp_differentiableWithinAt q (hPdiff q hq).neg,
    fun z _ => ⟨?_, fun lam _ => Complex.exp_ne_zero _⟩, ?_⟩
  · unfold dTFactor dTPhase dTPhaseGen
    simp
  · intro z hz lam hlam
    have hd := (Complex.hasDerivAt_exp (-dTPhase h E Γ a lam z)).comp_hasFDerivAt lam
      (hPfderiv z hz lam hlam).neg
    have hfun : (fun mu : Fin 2 → ℂ => dTFactor h E Γ a mu z) =
        Complex.exp ∘ (-(fun mu : Fin 2 → ℂ => dTPhase h E Γ a mu z)) := by
      funext mu; rfl
    have hL : Complex.exp (-dTPhase h E Γ a lam z) •
        -(alphaRelConn h E a 0 (Γ a lam z) • dProj2 0 +
          alphaRelConn h E a 1 (Γ a lam z) • dProj2 1) =
        (-dTFactor h E Γ a lam z) •
          (alphaRelConn h E a 0 (Γ a lam z) • dProj2 0 +
           alphaRelConn h E a 1 (Γ a lam z) • dProj2 1) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [dTFactor, smul_apply, neg_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [hfun, ← hL]
    exact hd

private theorem d_tFactor_differentiableAt
    (r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hUopen : ∀ a, IsOpen (U a))
    (hTFDiff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (a : Bool) (lam₀ : Fin 2 → ℂ) (z : Fin 3 → ℂ)
    (hlam : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (hz : z ∈ U a) :
    DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2) (lam₀, z) :=
  (hTFDiff a (lam₀, z) ⟨hlam, hz⟩).differentiableAt
    ((isOpen_ball.prod (hUopen a)).mem_nhds ⟨hlam, hz⟩)

private theorem d_lam_ratio_const_on_slice
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (z : Fin 3 → ℂ) (hz'U : φ a (!a) z ∈ U (!a))
    (hΓH : ∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
      p.2 ∈ ball (0 : ℂ) 2 → Γ (!a) (alphaFree (!a) p.1) (H (!a) p) = p)
    (hΓSpec : ∀ c : Bool, ∀ w ∈ U c, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ c mu w)
        ((dProj2 0).smulRight (alphaFieldNorm h E c 0 (Γ c lam w)) +
          (dProj2 1).smulRight (alphaFieldNorm h E c 1 (Γ c lam w)))
        lam)
    (hConv : Convex ℝ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
      ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r})
    (hOv : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r →
      (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
      H (!a) (alphaChartSwap (Γ a lam z)) = φ a (!a) z)
    (hTF : ∀ c : Bool, ∀ w ∈ U c, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      dTFactor h E Γ c lam w ≠ 0 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => dTFactor h E Γ c mu w)
        ((-dTFactor h E Γ c lam w) •
          (alphaRelConn h E c 0 (Γ c lam w) • dProj2 0 +
           alphaRelConn h E c 1 (Γ c lam w) • dProj2 1))
        lam)
    (hHoriz : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ A : SpinIndex,
      alphaThetaForm h E a (Γ a lam z) (alphaFieldNorm h E a A (Γ a lam z)) = 0)
    (hUz : z ∈ U a) :
    ∀ lam₁ lam₂ : Fin 2 → ℂ,
      lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r) →
      ‖(WithLp.toLp 2 (Γ a lam₁ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r) →
      ‖(WithLp.toLp 2 (Γ a lam₂ z).1 : EuclideanSpace ℂ Index)‖ < r →
      dTFactor h E Γ (!a) (alphaFree (!a) (Γ a lam₁ z).1) (φ a (!a) z) /
          (dTFactor h E Γ a lam₁ z * (Γ a lam₁ z).2) =
        dTFactor h E Γ (!a) (alphaFree (!a) (Γ a lam₂ z).1) (φ a (!a) z) /
          (dTFactor h E Γ a lam₂ z * (Γ a lam₂ z).2) := by
  let S : Set (Fin 2 → ℂ) := {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
    ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r}
  let F : (Fin 2 → ℂ) → ℂ := fun lam =>
    dTFactor h E Γ (!a) (alphaFree (!a) (Γ a lam z).1) (φ a (!a) z) /
      (dTFactor h E Γ a lam z * (Γ a lam z).2)
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro lam hlam
    have hcont : ContinuousAt (fun mu : Fin 2 → ℂ =>
        ‖(WithLp.toLp 2 (Γ a mu z).1 : EuclideanSpace ℂ Index)‖) lam :=
      (d_continuous_toLp2_norm.comp continuous_fst).continuousAt.comp
        (f := fun mu => Γ a mu z) (hΓSpec a z hUz lam hlam.1).continuousAt
    exact Filter.inter_mem (isOpen_ball.mem_nhds hlam.1) (hcont (isOpen_Iio.mem_nhds hlam.2))
  have hFzero (lam : Fin 2 → ℂ) (hlam : lam ∈ S) : HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) lam := by
    have hlamB : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := hlam.1
    have hnr : ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r := hlam.2
    obtain ⟨hζne, hζinv, hHsw⟩ := hOv lam hlamB hnr
    let p := Γ a lam z
    let mu : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun nu => alphaFree (!a) (Γ a nu z).1
    have hmuB : mu lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h1 := (d_norm_alphaFree_le (!a) p.1).trans (d_norm_le_norm_toLp2 p.1)
      linarith [norm_nonneg (WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)]
    have hΓsw : Γ (!a) (mu lam) (φ a (!a) z) = alphaChartSwap p := by
      rw [← hHsw]
      exact hΓH (alphaChartSwap p) hnr hζinv
    have hΓsw_near : (fun nu => alphaChartSwap (Γ a nu z)) =ᶠ[𝓝 lam]
        (fun nu => Γ (!a) (mu nu) (φ a (!a) z)) := by
      filter_upwards [hSopen.mem_nhds hlam] with nu hnu
      obtain ⟨_, hinv', hH'⟩ := hOv nu hnu.1 hnu.2
      rw [← hH']
      exact (hΓH (alphaChartSwap (Γ a nu z)) hnu.2 hinv').symm
    have hdΓ := hΓSpec a z hUz lam hlamB
    have hdmu : HasFDerivAt mu
        (((dAlphaFreeCLM (!a)).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
          ((dProj2 0).smulRight (alphaFieldNorm h E a 0 p) +
            (dProj2 1).smulRight (alphaFieldNorm h E a 1 p))) lam := by
      have h1 := ((dAlphaFreeCLM (!a)).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp lam hdΓ
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        dAlphaFreeCLM_apply] using h1
    have hdL := (hΓSpec (!a) (φ a (!a) z) hz'U (mu lam) hmuB).comp lam hdmu
    have hdR := (d_hasFDerivAt_alphaChartSwap p hζne).comp lam hdΓ
    have hChainEq := (hdL.congr_of_eventuallyEq hΓsw_near).unique hdR
    have hVecEq (A : SpinIndex) :
        (alphaFieldNorm h E a A p).1 =
          alphaFree (!a) (alphaFieldNorm h E a A p).1 0 •
            (alphaFieldNorm h E (!a) 0 (alphaChartSwap p)).1 +
          alphaFree (!a) (alphaFieldNorm h E a A p).1 1 •
            (alphaFieldNorm h E (!a) 1 (alphaChartSwap p)).1 := by
      have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => (L (Pi.single A 1)).1) hChainEq
      rcases d_fin2_eq A with rfl | rfl <;>
        simpa only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', dAlphaFreeCLM_apply, hΓsw, d_swapDerivCLM_fst,
          Prod.fst_add, Prod.smul_fst, Pi.single_apply, Fin.zero_ne_one, d_one_ne_zero,
          ↓reduceIte, one_smul, zero_smul, add_zero, zero_add] using hv.symm
    have hAlphaSwap (A : SpinIndex) :
        alphaFree (!a) (alphaFieldNorm h E a A p).1 0 *
            alphaRelConn h E (!a) 0 (alphaChartSwap p) +
          alphaFree (!a) (alphaFieldNorm h E a A p).1 1 *
            alphaRelConn h E (!a) 1 (alphaChartSwap p) =
          alphaRelConn h E a A p - (alphaFieldNorm h E a A p).2 / p.2 := by
      have hlin : alphaFree (!a) (alphaFieldNorm h E a A p).1 0 *
            alphaRelConn h E (!a) 0 (alphaChartSwap p) +
          alphaFree (!a) (alphaFieldNorm h E a A p).1 1 *
            alphaRelConn h E (!a) 1 (alphaChartSwap p) =
          alphaLineAlpha (primedSpinConnDir h E p.1 (alphaFieldNorm h E a A p).1) (!a) p.2⁻¹ := by
        unfold alphaRelConn
        have hB : primedSpinConnDir h E p.1
            (alphaFree (!a) (alphaFieldNorm h E a A p).1 0 •
                (alphaFieldNorm h E (!a) 0 (alphaChartSwap p)).1 +
              alphaFree (!a) (alphaFieldNorm h E a A p).1 1 •
                (alphaFieldNorm h E (!a) 1 (alphaChartSwap p)).1) =
            alphaFree (!a) (alphaFieldNorm h E a A p).1 0 •
              primedSpinConnDir h E p.1 (alphaFieldNorm h E (!a) 0 (alphaChartSwap p)).1 +
            alphaFree (!a) (alphaFieldNorm h E a A p).1 1 •
              primedSpinConnDir h E p.1 (alphaFieldNorm h E (!a) 1 (alphaChartSwap p)).1 := by
          simp only [primedSpinConnDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
            mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        conv_rhs => rw [hVecEq A, hB]
        cases a <;> simp only [alphaLineAlpha, alphaChartSwap, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
      have hE2 : (alphaFieldNorm h E a A p).2 =
          (if a then (-1 : ℂ) else 1) *
            alphaSpinQuad (primedSpinConnDir h E p.1 (alphaFieldNorm h E a A p).1) a p.2 := by
        have hz := hHoriz lam hlamB A
        unfold alphaThetaForm at hz
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢; linear_combination -hz
        · simp only [↓reduceIte] at hz ⊢; linear_combination hz
      rw [hlin, hE2, d_alphaLineAlpha_swap _ a p.2 hζne]
      unfold alphaRelConn
      ring
    obtain ⟨_, hNd⟩ := hTF (!a) (φ a (!a) z) hz'U (mu lam) hmuB
    obtain ⟨hD1ne, hD1d⟩ := hTF a z hUz lam hlamB
    have hNumD := hNd.comp lam hdmu
    have hD2d : HasFDerivAt (fun nu : Fin 2 → ℂ => (Γ a nu z).2)
        ((ContinuousLinearMap.snd ℂ Point ℂ).comp
          ((dProj2 0).smulRight (alphaFieldNorm h E a 0 p) +
            (dProj2 1).smulRight (alphaFieldNorm h E a 1 p))) lam :=
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp lam hdΓ
    have hDenD := hD1d.fun_mul hD2d
    have hDenNe : dTFactor h E Γ a lam z * p.2 ≠ 0 := mul_ne_zero hD1ne hζne
    have hFdiff : DifferentiableAt ℂ F lam := by
      have hEq : F = fun nu => ((fun m => dTFactor h E Γ (!a) m (φ a (!a) z)) ∘ mu) nu *
          (dTFactor h E Γ a nu z * (Γ a nu z).2)⁻¹ :=
        funext (fun nu => div_eq_mul_inv _ _)
      rw [hEq]
      exact hNumD.differentiableAt.fun_mul (hDenD.differentiableAt.inv hDenNe)
    have hMulNear : (fun nu => dTFactor h E Γ (!a) (mu nu) (φ a (!a) z)) =ᶠ[𝓝 lam]
        (fun nu => F nu * (dTFactor h E Γ a nu z * (Γ a nu z).2)) := by
      filter_upwards [hSopen.mem_nhds hlam] with nu hnu
      have hne_nu : dTFactor h E Γ a nu z * (Γ a nu z).2 ≠ 0 :=
        mul_ne_zero (hTF a z hUz nu hnu.1).1 (hOv nu hnu.1 hnu.2).1
      exact (div_mul_cancel₀ _ hne_nu).symm
    have hProdEq := ((hFdiff.hasFDerivAt.fun_mul hDenD).congr_of_eventuallyEq hMulNear).unique hNumD
    have hCheck (A : SpinIndex) : fderiv ℂ F lam (Pi.single A 1) = 0 := by
      have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) hProdEq
      have hsw := hAlphaSwap A
      rw [hΓsw] at hv
      rcases d_fin2_eq A with rfl | rfl <;>
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', dAlphaFreeCLM_apply,
          Pi.single_apply, Fin.zero_ne_one, d_one_ne_zero, ↓reduceIte,
          one_smul, zero_smul, add_zero, zero_add, smul_eq_mul, mul_one, mul_zero] at hv
      · have h0 : dTFactor h E Γ a lam z * p.2 ^ 2 * fderiv ℂ F lam (Pi.single 0 1) = 0 := by
          dsimp only [F, p] at hv hsw ⊢
          field_simp [hD1ne, hζne] at hsw hv ⊢
          linear_combination hv - dTFactor h E Γ (!a) (mu lam) (φ a (!a) z) * hsw
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hD1ne (pow_ne_zero 2 hζne))
      · have h0 : dTFactor h E Γ a lam z * p.2 ^ 2 * fderiv ℂ F lam (Pi.single 1 1) = 0 := by
          dsimp only [F, p] at hv hsw ⊢
          field_simp [hD1ne, hζne] at hsw hv ⊢
          linear_combination hv - dTFactor h E Γ (!a) (mu lam) (φ a (!a) z) * hsw
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hD1ne (pow_ne_zero 2 hζne))
    have hfd0 : fderiv ℂ F lam = 0 := by
      apply ContinuousLinearMap.ext; intro v
      have hv_decomp : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
        ext i; rcases d_fin2_eq i with rfl | rfl <;> simp
      rw [hv_decomp, map_add, map_smul, map_smul, hCheck 0, hCheck 1]
      simp
    simpa only [hfd0] using hFdiff.hasFDerivAt
  intro lam₁ lam₂ h1B h1r h2B h2r
  have hDiffS : DifferentiableOn ℂ F S := fun lam hlam => (hFzero lam hlam).differentiableAt.differentiableWithinAt
  exact hConv.is_const_of_fderivWithin_eq_zero (hDiffS.restrictScalars ℝ)
    (fun lam hlam => by
      have hfd := (hFzero lam hlam).restrictScalars ℝ
      rw [hfd.hasFDerivWithinAt.fderivWithin (hSopen.uniqueDiffWithinAt hlam)]; rfl)
    ⟨h1B, h1r⟩ ⟨h2B, h2r⟩

/-! ### Part 3: Variational Schwarz symmetry, 1-form descent `τ`, and 3-form descent `aK` -/

private theorem d_gamma_variational
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (hUopen : IsOpen (U a))
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hΓSpec : ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
        ((dProj2 0).smulRight (alphaFieldNorm h E a 0 (Γ a lam z)) +
          (dProj2 1).smulRight (alphaFieldNorm h E a 1 (Γ a lam z)))
        lam)
    (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (A : SpinIndex) (hEdiff : DifferentiableAt ℂ (alphaFieldNorm h E a A) (Γ a lam z))
    (v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℂ => fderiv ℂ (fun z' => Γ a (lam + t • Pi.single A 1) z') z v)
      (fderiv ℂ (alphaFieldNorm h E a A) (Γ a lam z) (fderiv ℂ (fun z' => Γ a lam z') z v)) 0 := by
  let G : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ a q.1 q.2
  have hWopen : IsOpen (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := isOpen_ball.prod hUopen
  have hGa : AnalyticAt ℂ G (lam, z) := hΓAn (lam, z) ⟨hlam, hz⟩
  have hGD : AnalyticAt ℂ (fderiv ℂ G) (lam, z) := hΓAn.fderiv (lam, z) ⟨hlam, hz⟩
  have hEval (w : (Fin 2 → ℂ) × (Fin 3 → ℂ)) :
      HasFDerivAt (fun q => fderiv ℂ G q w)
        ((ContinuousLinearMap.apply ℂ (Point × ℂ) w).comp (fderiv ℂ (fderiv ℂ G) (lam, z))) (lam, z) :=
    (ContinuousLinearMap.apply ℂ (Point × ℂ) w).hasFDerivAt.comp (lam, z)
      hGD.differentiableAt.hasFDerivAt
  have hEqLam : (fun q => fderiv ℂ G q (Pi.single A 1, 0)) =ᶠ[𝓝 (lam, z)]
      (fun q => alphaFieldNorm h E a A (G q)) := by
    filter_upwards [hWopen.mem_nhds ⟨hlam, hz⟩] with q hq
    have hslice := d_slice_fderiv_fst G q.1 q.2 (hΓAn q hq).differentiableAt
    have hfe := hslice.unique (hΓSpec q.2 hq.2 q.1 hq.1)
    have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single A 1)) hfe
    rcases d_fin2_eq A with rfl | rfl <;>
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.zero_ne_one, d_one_ne_zero,
        ↓reduceIte, one_smul, zero_smul, add_zero, zero_add] using hv
  have hd := (hEqLam.fderiv (𝕜 := ℂ)).self_of_nhds
  change fderiv ℂ (fun q => fderiv ℂ G q (Pi.single A 1, 0)) (lam, z) =
    fderiv ℂ (alphaFieldNorm h E a A ∘ G) (lam, z) at hd
  rw [(hEval (Pi.single A 1, 0)).fderiv,
    (hEdiff.hasFDerivAt.comp (lam, z) hGa.differentiableAt.hasFDerivAt).fderiv] at hd
  have hv := congrArg (fun L : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] Point × ℂ => L (0, v)) hd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hv
  have hSymm := hGa.contDiffAt.isSymmSndFDerivAt le_top
  have hSlope : fderiv ℂ (fderiv ℂ G) (lam, z) (Pi.single A 1, 0) (0, v) =
      fderiv ℂ (alphaFieldNorm h E a A) (G (lam, z)) (fderiv ℂ G (lam, z) (0, v)) :=
    (hSymm.eq (Pi.single A 1, 0) (0, v)).trans hv
  have hSpatial (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
      fderiv ℂ (fun z' => Γ a mu z') z v = fderiv ℂ G (mu, z) (0, v) := by
    have hslice := d_slice_fderiv_snd G mu z (hΓAn (mu, z) ⟨hmu, hz⟩).differentiableAt
    have hfe := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L v) hslice.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] using hfe
  have hCurve : HasDerivAt (fun t : ℂ => (lam + t • Pi.single A 1, z)) (Pi.single A 1, (0 : Fin 3 → ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => lam + t • Pi.single A 1) ((1 : ℂ) • Pi.single A 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single A 1)).const_add lam
    rw [one_smul] at h1
    exact d_hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) z)
  have hEval0 : HasFDerivAt (fun q => fderiv ℂ G q (0, v))
      ((ContinuousLinearMap.apply ℂ (Point × ℂ) (0, v)).comp (fderiv ℂ (fderiv ℂ G) (lam, z)))
      (lam + (0 : ℂ) • Pi.single A 1, z) := by
    simpa only [zero_smul, add_zero] using hEval (0, v)
  have hComp := hEval0.comp_hasDerivAt (0 : ℂ) hCurve
  have hEqT : (fun t : ℂ => fderiv ℂ (fun z' => Γ a (lam + t • Pi.single A 1) z') z v) =ᶠ[𝓝 (0 : ℂ)]
      (fun t : ℂ => fderiv ℂ G (lam + t • Pi.single A 1, z) (0, v)) := by
    have hOpenT : IsOpen {t : ℂ | lam + t • Pi.single A 1 ∈ ball (0 : Fin 2 → ℂ) (2 * r)} :=
      isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0T : (0 : ℂ) ∈ {t : ℂ | lam + t • Pi.single A 1 ∈ ball (0 : Fin 2 → ℂ) (2 * r)} := by
      show lam + (0 : ℂ) • Pi.single A 1 ∈ ball (0 : Fin 2 → ℂ) (2 * r)
      simpa only [zero_smul, add_zero] using hlam
    filter_upwards [hOpenT.mem_nhds h0T] with t ht
    exact hSpatial _ ht
  have hAt0 := hSpatial lam hlam
  rw [hAt0]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    hSlope, G] using hComp.congr_of_eventuallyEq hEqT

private theorem d_theta_deriv_along_E
    (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hCurvQ : ∀ x ∈ ball (0 : Point) ρ, ∀ (ζ : ℂ) (C : SpinIndex) (v : Point),
      alphaSpinQuad (primedCurvature h E x (alphaSpaceVec E a C (x, ζ)) v) a ζ = 0)
    (U : Point × ℂ → Point × ℂ) (p₀ : Point × ℂ) (hp₀ : p₀.1 ∈ ball (0 : Point) ρ)
    (hUan : AnalyticAt ℂ U p₀)
    (hUhoriz : ∀ᶠ q in 𝓝 p₀, alphaThetaForm h E a q (U q) = 0)
    (hUspan : ∃ c₀ c₁ : ℂ, (U p₀).1 = c₀ • alphaSpaceVec E a 0 p₀ + c₁ • alphaSpaceVec E a 1 p₀)
    (γ W : ℂ → Point × ℂ) (hγ0 : γ 0 = p₀)
    (hγD : HasDerivAt γ (U p₀) 0)
    (hWD : HasDerivAt W (fderiv ℂ U p₀ (W 0)) 0) :
    HasDerivAt (fun t : ℂ => alphaThetaForm h E a (γ t) (W t))
      (2 * alphaLineAlpha (primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2 *
        alphaThetaForm h E a p₀ (W 0)) 0 := by
  have hDiffB (n : Index) (i j : SpinIndex) :
      DifferentiableAt ℂ (fun y => primedSpinConn h E y n i j) p₀.1 :=
    d_differentiableAt_primedSpinConn h E p₀.1 n (hFrameAn p₀.1 hp₀ n).1 i j
  have hTrB (n : Index) : TraceFree (primedSpinConn h E p₀.1 n) :=
    trace_beta _ (hFrameAn p₀.1 hp₀ n).2
  have hTrDir (v : Point) : TraceFree (primedSpinConnDir h E p₀.1 v) := by
    unfold TraceFree primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro n _
    rw [← Finset.mul_sum, hTrB n, mul_zero]
  have hQdiff (n : Index) : HasFDerivAt (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2)
      ((∑ m : Index,
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2 •
            ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) +
        ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) •
          ContinuousLinearMap.snd ℂ Point ℂ) p₀ := by
    have hDiffMat (i j : SpinIndex) :
        HasFDerivAt (fun q : Point × ℂ => primedSpinConn h E q.1 n i j)
          (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1 •
            ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) p₀ := by
      have hd := (hDiffB n i j).hasFDerivAt.comp p₀ (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      refine d_hasFDerivAt_congr_deriv hd (by
        apply ContinuousLinearMap.ext; intro w
        have hw : w.1 = ∑ m : Index, w.1 m • Pi.single m 1 := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hw, map_sum]
        simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl; intro m _
        rw [← ActualSpinTaylor.coordPartial_eq_fderiv _ _ (hDiffB n i j) m]; ring)
    have hZ : HasFDerivAt (fun q : Point × ℂ => q.2) (ContinuousLinearMap.snd ℂ Point ℂ) p₀ :=
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have hZ2 : HasFDerivAt (fun q : Point × ℂ => q.2 ^ 2)
        ((2 * p₀.2) • ContinuousLinearMap.snd ℂ Point ℂ) p₀ := by
      have hfun : (fun q : Point × ℂ => q.2 ^ 2) = fun q => q.2 * q.2 := funext (fun q => pow_two q.2)
      rw [hfun]
      exact d_hasFDerivAt_congr_deriv (hZ.fun_mul hZ) (by
        apply ContinuousLinearMap.ext; intro w; simp; ring)
    have htr : primedSpinConn h E p₀.1 n 0 0 + primedSpinConn h E p₀.1 n 1 1 = 0 := by
      simpa only [TraceFree, Fin.sum_univ_two] using hTrB n
    have hfun : (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2) =
        fun q => if a then -primedSpinConn h E q.1 n 1 0 +
            (primedSpinConn h E q.1 n 1 1 - primedSpinConn h E q.1 n 0 0) * q.2 +
            primedSpinConn h E q.1 n 0 1 * q.2 ^ 2
          else primedSpinConn h E q.1 n 0 1 +
            (primedSpinConn h E q.1 n 1 1 - primedSpinConn h E q.1 n 0 0) * q.2 -
            primedSpinConn h E q.1 n 1 0 * q.2 ^ 2 :=
      funext (fun q => d_alphaSpinQuad_eq _ a q.2)
    rw [hfun]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd := ((hDiffMat 0 1).fun_add (((hDiffMat 1 1).fun_sub (hDiffMat 0 0)).fun_mul hZ)).fun_sub
        ((hDiffMat 1 0).fun_mul hZ2)
      refine d_hasFDerivAt_congr_deriv hd (by
        apply ContinuousLinearMap.ext; intro w
        simp only [add_apply, sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          alphaLineAlpha, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
        have hsum :
            (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 0 1) p₀.1 * w.1 m) +
              p₀.2 * ((∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 1 1) p₀.1 * w.1 m) -
                (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 0 0) p₀.1 * w.1 m)) -
              p₀.2 ^ 2 * (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 1 0) p₀.1 * w.1 m) =
            ∑ m : Index, alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) false p₀.2 * w.1 m := by
          simp only [d_alphaSpinQuad_eq, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
            mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        linear_combination hsum - w.2 * htr)
    · simp only [↓reduceIte]
      have hd := (((hDiffMat 1 0).neg).fun_add (((hDiffMat 1 1).fun_sub (hDiffMat 0 0)).fun_mul hZ)).fun_add
        ((hDiffMat 0 1).fun_mul hZ2)
      refine d_hasFDerivAt_congr_deriv hd (by
        apply ContinuousLinearMap.ext; intro w
        simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          alphaLineAlpha, ↓reduceIte, smul_eq_mul]
        have hsum :
            -(∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 1 0) p₀.1 * w.1 m) +
              p₀.2 * ((∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 1 1) p₀.1 * w.1 m) -
                (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 0 0) p₀.1 * w.1 m)) +
              p₀.2 ^ 2 * (∑ m : Index, coordPartial m (fun y => primedSpinConn h E y n 0 1) p₀.1 * w.1 m) =
            ∑ m : Index, alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) true p₀.2 * w.1 m := by
          simp only [d_alphaSpinQuad_eq, Matrix.of_apply, ↓reduceIte,
            mul_sub, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        linear_combination hsum + w.2 * htr)
  have hThetaExpand (q w : Point × ℂ) :
      alphaThetaForm h E a q w =
        (if a then w.2 else -w.2) +
          ∑ n : Index, w.1 n * alphaSpinQuad (primedSpinConn h E q.1 n) a q.2 := by
    unfold alphaThetaForm primedSpinConnDir
    rw [d_alphaSpinQuad_sum]
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [d_alphaSpinQuad_smul]
  have hW1D (n : Index) : HasDerivAt (fun t => (W t).1 n) ((fderiv ℂ U p₀ (W 0)).1 n) 0 :=
    ((dProjIdx n).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hWD
  have hW2D : HasDerivAt (fun t => (W t).2) ((fderiv ℂ U p₀ (W 0)).2) 0 :=
    (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hWD
  have hQγD (n : Index) : HasDerivAt (fun t => alphaSpinQuad (primedSpinConn h E (γ t).1 n) a (γ t).2)
      ((∑ m : Index, (U p₀).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        (U p₀).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2)) 0 := by
    have hQn0 : HasFDerivAt (fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2)
        ((∑ m : Index,
            alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2 •
              ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) +
          ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) •
            ContinuousLinearMap.snd ℂ Point ℂ) (γ 0) := by
      simpa only [hγ0] using hQdiff n
    have hd := hQn0.comp_hasDerivAt (0 : ℂ) hγD
    apply hd.congr_deriv
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro m _; ring
    · ring
  have hTermD (n : Index) : HasDerivAt
      (fun t => (W t).1 n * alphaSpinQuad (primedSpinConn h E (γ t).1 n) a (γ t).2)
      ((fderiv ℂ U p₀ (W 0)).1 n * alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2 +
        (W 0).1 n * ((∑ m : Index, (U p₀).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        (U p₀).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2))) 0 := by
    have hm := (hW1D n).fun_mul (hQγD n)
    rw [hγ0] at hm
    exact hm
  have hSndD : HasDerivAt (fun t => if a then (W t).2 else -(W t).2)
      (if a then (fderiv ℂ U p₀ (W 0)).2 else -(fderiv ℂ U p₀ (W 0)).2) 0 := by
    cases a
    · have h1 : (fun t => -(W t).2) = fun t => (-1 : ℂ) * (W t).2 := funext (fun t => by ring)
      simp only [Bool.false_eq_true, ↓reduceIte, h1]
      exact (hW2D.const_mul (-1 : ℂ)).congr_deriv (by ring)
    · exact hW2D
  have hTotalD : HasDerivAt (fun t => alphaThetaForm h E a (γ t) (W t))
      ((if a then (fderiv ℂ U p₀ (W 0)).2 else -(fderiv ℂ U p₀ (W 0)).2) +
        ∑ n : Index, ((fderiv ℂ U p₀ (W 0)).1 n * alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2 +
          (W 0).1 n * ((∑ m : Index, (U p₀).1 m *
            alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
          (U p₀).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2)))) 0 := by
    have hfun : (fun t => alphaThetaForm h E a (γ t) (W t)) =
        fun t => (if a then (W t).2 else -(W t).2) +
          ∑ n : Index, (W t).1 n * alphaSpinQuad (primedSpinConn h E (γ t).1 n) a (γ t).2 :=
      funext (fun t => hThetaExpand (γ t) (W t))
    rw [hfun]
    exact hSndD.add (HasDerivAt.fun_sum (fun n _ => hTermD n))
  have hUZero :
      alphaThetaForm h E a p₀ (fderiv ℂ U p₀ (W 0)) +
        (∑ n : Index, (U p₀).1 n * ∑ m : Index, (W 0).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        (W 0).2 * ((if a then (-2 : ℂ) else 2) *
          alphaLineAlpha (primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2) = 0 := by
    have hZeq : (fun q => alphaThetaForm h E a q (U q)) =ᶠ[𝓝 p₀] (fun _ => (0 : ℂ)) := hUhoriz
    have hUd := hUan.differentiableAt.hasFDerivAt
    have hU2 := (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp p₀ hUd
    have hU1 (n : Index) : HasFDerivAt (fun q => (U q).1 n)
        (((dProjIdx n).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp (fderiv ℂ U p₀)) p₀ :=
      ((dProjIdx n).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp p₀ hUd
    have hSndU : HasFDerivAt (fun q => if a then (U q).2 else -(U q).2)
        (if a then (ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀)
          else -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀))) p₀ := by
      cases a
      · have h1 : (fun q => -(U q).2) = fun q => (-1 : ℂ) * (U q).2 := funext (fun q => by ring)
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
        exact d_hasFDerivAt_congr_deriv (hU2.const_mul (-1 : ℂ))
          (neg_one_smul ℂ ((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀)))
      · exact hU2
    have hSumU : HasFDerivAt (fun q => alphaThetaForm h E a q (U q))
        ((if a then (ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀)
          else -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀))) +
          ∑ n : Index,
            (alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2 •
                (((dProjIdx n).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp (fderiv ℂ U p₀)) +
              (U p₀).1 n •
                ((∑ m : Index,
                    alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2 •
                      ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) +
                  ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) •
                    ContinuousLinearMap.snd ℂ Point ℂ))) p₀ := by
      have hfun : (fun q => alphaThetaForm h E a q (U q)) =
          fun q => (if a then (U q).2 else -(U q).2) +
            ∑ n : Index, (U q).1 n * alphaSpinQuad (primedSpinConn h E q.1 n) a q.2 :=
        funext (fun q => hThetaExpand q (U q))
      rw [hfun]
      have hTermU (n : Index) := (hU1 n).fun_mul (hQdiff n)
      have hhd := hSndU.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) (fun n _ => hTermU n))
      refine d_hasFDerivAt_congr_deriv hhd (by
        apply ContinuousLinearMap.ext; intro w
        simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        congr 1; apply Finset.sum_congr rfl; intro n _; ring)
    have heq0 : fderiv ℂ (fun q => alphaThetaForm h E a q (U q)) p₀ (W 0) = 0 := by
      have he := (hZeq.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [he, (hasFDerivAt_const (0 : ℂ) p₀).fderiv]; rfl
    rw [hSumU.fderiv] at heq0
    have hLineSum (v : Point) :
        (∑ n : Index, v n * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) =
          alphaLineAlpha (primedSpinConnDir h E p₀.1 v) a p₀.2 := by
      cases a <;> simp only [alphaLineAlpha, primedSpinConnDir, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_mul]
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
    rw [hThetaExpand p₀ (fderiv ℂ U p₀ (W 0)), ← hLineSum (U p₀).1]
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] at heq0
    have hSndVal : (if a then (ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀)
        else -((ContinuousLinearMap.snd ℂ Point ℂ).comp (fderiv ℂ U p₀))) (W 0) =
        (if a then (fderiv ℂ U p₀ (W 0)).2 else -(fderiv ℂ U p₀ (W 0)).2) := by
      cases a <;> simp
    rw [hSndVal] at heq0
    have hre1 : (∑ n : Index, (alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2 * (fderiv ℂ U p₀ (W 0)).1 n +
        (U p₀).1 n * ((∑ m : Index, alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2 * (W 0).1 m) +
          ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) * (W 0).2))) =
        (∑ n : Index, (fderiv ℂ U p₀ (W 0)).1 n * alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2) +
        (∑ n : Index, (U p₀).1 n * ∑ m : Index, (W 0).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        (W 0).2 * ((if a then (-2 : ℂ) else 2) * ∑ n : Index, (U p₀).1 n * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) := by
      simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← add_assoc]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro n _; ring
        · apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro m _; ring
      · apply Finset.sum_congr rfl; intro n _; ring
    rw [hre1] at heq0
    linear_combination heq0
  apply hTotalD.congr_deriv
  have hCurv0 : alphaSpinQuad (primedCurvature h E p₀.1 (U p₀).1 (W 0).1) a p₀.2 = 0 := by
    obtain ⟨c₀, c₁, hUc⟩ := hUspan
    have hsplit : primedCurvature h E p₀.1 (U p₀).1 (W 0).1 =
        c₀ • primedCurvature h E p₀.1 (alphaSpaceVec E a 0 p₀) (W 0).1 +
        c₁ • primedCurvature h E p₀.1 (alphaSpaceVec E a 1 p₀) (W 0).1 := by
      ext i j
      simp only [primedCurvature, hUc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit, d_alphaSpinQuad_add, d_alphaSpinQuad_smul, d_alphaSpinQuad_smul,
      hCurvQ p₀.1 hp₀ p₀.2 0 (W 0).1, hCurvQ p₀.1 hp₀ p₀.2 1 (W 0).1]
    ring
  have hCurvExp :
      alphaSpinQuad (primedCurvature h E p₀.1 (U p₀).1 (W 0).1) a p₀.2 =
        (∑ n : Index, (W 0).1 n * ∑ m : Index, (U p₀).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) -
        (∑ n : Index, (U p₀).1 n * ∑ m : Index, (W 0).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        alphaSpinQuad (primedSpinConnDir h E p₀.1 (U p₀).1 * primedSpinConnDir h E p₀.1 (W 0).1 -
          primedSpinConnDir h E p₀.1 (W 0).1 * primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2 := by
    have hmat : primedCurvature h E p₀.1 (U p₀).1 (W 0).1 =
        (∑ m : Index, ∑ n : Index, ((U p₀).1 m * (W 0).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) -
        (∑ m : Index, ∑ n : Index, ((W 0).1 m * (U p₀).1 n) •
          Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) +
        (primedSpinConnDir h E p₀.1 (U p₀).1 * primedSpinConnDir h E p₀.1 (W 0).1 -
          primedSpinConnDir h E p₀.1 (W 0).1 * primedSpinConnDir h E p₀.1 (U p₀).1) := by
      ext i j
      simp only [primedCurvature, primedCurvCoord, primedSpinConnDir, Matrix.add_apply,
        Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply,
        smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsw1 : (∑ m : Index, ∑ n : Index, (U p₀).1 m * (W 0).1 n *
          coordPartial n (fun y => primedSpinConn h E y m i j) p₀.1) =
          ∑ m : Index, ∑ n : Index, (W 0).1 m * (U p₀).1 n *
            coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n _; ring
      have hmul (u v : Point) :
          (∑ k : SpinIndex, (∑ m : Index, u m * primedSpinConn h E p₀.1 m i k) *
            (∑ n : Index, v n * primedSpinConn h E p₀.1 n k j)) =
          ∑ m : Index, ∑ n : Index, u m * v n *
            ∑ k : SpinIndex, primedSpinConn h E p₀.1 m i k * primedSpinConn h E p₀.1 n k j := by
        calc
          (∑ k : SpinIndex, (∑ m : Index, u m * primedSpinConn h E p₀.1 m i k) *
              (∑ n : Index, v n * primedSpinConn h E p₀.1 n k j))
            = ∑ k : SpinIndex, ∑ m : Index, ∑ n : Index,
                u m * v n * (primedSpinConn h E p₀.1 m i k * primedSpinConn h E p₀.1 n k j) := by
              apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n _; ring
          _ = ∑ m : Index, ∑ k : SpinIndex, ∑ n : Index,
                u m * v n * (primedSpinConn h E p₀.1 m i k * primedSpinConn h E p₀.1 n k j) :=
              Finset.sum_comm
          _ = ∑ m : Index, ∑ n : Index, ∑ k : SpinIndex,
                u m * v n * (primedSpinConn h E p₀.1 m i k * primedSpinConn h E p₀.1 n k j) := by
              apply Finset.sum_congr rfl; intro m _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
      have hmul2 : (∑ k : SpinIndex, (∑ m : Index, (W 0).1 m * primedSpinConn h E p₀.1 m i k) *
          (∑ n : Index, (U p₀).1 n * primedSpinConn h E p₀.1 n k j)) =
          ∑ m : Index, ∑ n : Index, (U p₀).1 m * (W 0).1 n *
            ∑ k : SpinIndex, primedSpinConn h E p₀.1 n i k * primedSpinConn h E p₀.1 m k j := by
        rw [hmul (W 0).1 (U p₀).1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hsw1, hmul (U p₀).1 (W 0).1, hmul2]
    rw [hmat, d_alphaSpinQuad_add, d_alphaSpinQuad_sub]
    congr 1; congr 1
    · simp_rw [d_alphaSpinQuad_sum, d_alphaSpinQuad_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    · simp_rw [d_alphaSpinQuad_sum, d_alphaSpinQuad_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have hLineW :
      (∑ n : Index, (W 0).1 n * ((U p₀).2 * ((if a then (-2 : ℂ) else 2) *
        alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2))) =
      (U p₀).2 * ((if a then (-2 : ℂ) else 2) *
        alphaLineAlpha (primedSpinConnDir h E p₀.1 (W 0).1) a p₀.2) := by
    have hL : (∑ n : Index, (W 0).1 n * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2) =
        alphaLineAlpha (primedSpinConnDir h E p₀.1 (W 0).1) a p₀.2 := by
      cases a <;> simp only [alphaLineAlpha, primedSpinConnDir, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_mul]
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
      · congr 1; apply Finset.sum_congr rfl; intro n _; ring
    rw [← hL, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _; ring
  have hU2 : (U p₀).2 = (if a then (-1 : ℂ) else 1) *
      alphaSpinQuad (primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2 := by
    have hz := hUhoriz.self_of_nhds
    unfold alphaThetaForm at hz
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢; linear_combination -hz
    · simp only [↓reduceIte] at hz ⊢; linear_combination hz
  have hW2 : (W 0).2 = (if a then (1 : ℂ) else -1) *
      (alphaThetaForm h E a p₀ (W 0) - alphaSpinQuad (primedSpinConnDir h E p₀.1 (W 0).1) a p₀.2) := by
    unfold alphaThetaForm
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]; ring
  have hComm := d_alphaSpinQuad_commutator (primedSpinConnDir h E p₀.1 (U p₀).1)
    (primedSpinConnDir h E p₀.1 (W 0).1) (hTrDir (U p₀).1) (hTrDir (W 0).1) a p₀.2
  have hTotalRe :
      ((if a then (fderiv ℂ U p₀ (W 0)).2 else -(fderiv ℂ U p₀ (W 0)).2) +
        ∑ n : Index, ((fderiv ℂ U p₀ (W 0)).1 n * alphaSpinQuad (primedSpinConn h E p₀.1 n) a p₀.2 +
          (W 0).1 n * ((∑ m : Index, (U p₀).1 m *
            alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
          (U p₀).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConn h E p₀.1 n) a p₀.2)))) =
      alphaThetaForm h E a p₀ (fderiv ℂ U p₀ (W 0)) +
        (∑ n : Index, (W 0).1 n * ∑ m : Index, (U p₀).1 m *
          alphaSpinQuad (Matrix.of (fun i j => coordPartial m (fun y => primedSpinConn h E y n i j) p₀.1)) a p₀.2) +
        (U p₀).2 * ((if a then (-2 : ℂ) else 2) *
          alphaLineAlpha (primedSpinConnDir h E p₀.1 (W 0).1) a p₀.2) := by
    rw [hThetaExpand p₀ (fderiv ℂ U p₀ (W 0)), ← hLineW]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hTotalRe]
  rw [hCurv0] at hCurvExp
  have hQuadRel :
      (U p₀).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConnDir h E p₀.1 (W 0).1) a p₀.2) -
      (W 0).2 * ((if a then (-2 : ℂ) else 2) * alphaLineAlpha (primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2) =
      2 * alphaLineAlpha (primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2 * alphaThetaForm h E a p₀ (W 0) +
        alphaSpinQuad (primedSpinConnDir h E p₀.1 (U p₀).1 * primedSpinConnDir h E p₀.1 (W 0).1 -
          primedSpinConnDir h E p₀.1 (W 0).1 * primedSpinConnDir h E p₀.1 (U p₀).1) a p₀.2 := by
    rw [hU2, hW2, ← hComm]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]; ring
  linear_combination hUZero - hCurvExp + hQuadRel

private theorem d_lieBracket_alphaField_exact
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hBrSpan : ∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ),
      ∃ c₀ c₁ : ℂ,
        VectorField.lieBracket ℂ (alphaField h E a 0) (alphaField h E a 1) (x, ζ) =
          c₀ • alphaField h E a 0 (x, ζ) + c₁ • alphaField h E a 1 (x, ζ))
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a : Bool) (ζ : ℂ) :
    VectorField.lieBracket ℂ (alphaField h E a 0) (alphaField h E a 1) (x, ζ) =
      (unprimedSpinConnDir h E x (alphaSpaceVec E a 0 (x, ζ)) 0 1 -
          unprimedSpinConnDir h E x (alphaSpaceVec E a 1 (x, ζ)) 0 0 -
          alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a 1 (x, ζ))) a ζ) •
        alphaField h E a 0 (x, ζ) +
      (unprimedSpinConnDir h E x (alphaSpaceVec E a 0 (x, ζ)) 1 1 +
          alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a 0 (x, ζ))) a ζ -
          unprimedSpinConnDir h E x (alphaSpaceVec E a 1 (x, ζ)) 1 0) •
        alphaField h E a 1 (x, ζ) := by
  let p : Point × ℂ := (x, ζ)
  let X₀ := alphaSpaceVec E a 0 p
  let X₁ := alphaSpaceVec E a 1 p
  let b₀ := unprimedSpinConnDir h E x X₀ 0 1 - unprimedSpinConnDir h E x X₁ 0 0 -
    alphaLineAlpha (primedSpinConnDir h E x X₁) a ζ
  let b₁ := unprimedSpinConnDir h E x X₀ 1 1 +
    alphaLineAlpha (primedSpinConnDir h E x X₀) a ζ - unprimedSpinConnDir h E x X₁ 1 0
  obtain ⟨c₀, c₁, hspan⟩ := hBrSpan x hx a ζ
  have hO : (E x)ᵀ * h x * E x = metric := (hE.2 x hx).2.1
  have hdetE : (E x).det ≠ 0 := d_frame_det_ne_zero h E x hO
  have hEA := (hE.2 x hx).1
  have hCov (m : Index) :
      matrixPartial m E x + coordConnMatrix h x m * E x = E x * frameConnMatrix h E x m := by
    unfold frameConnMatrix
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetE), Matrix.one_mul]
  have hFstDiff (A : SpinIndex) (r : Index) (w : Point × ℂ) :
      (fderiv ℂ (alphaField h E a A) p w).1 r =
        (∑ m : Index, w.1 m * ∑ B' : SpinIndex, coordPartial m (fun y => E y r (A, B')) x * alphaPiUp a ζ B') +
        w.2 * ∑ B' : SpinIndex, E x r (A, B') * dAlphaPiSlope a B' := by
    have hfun : (fun q : Point × ℂ => (alphaField h E a A q).1 r) =
        fun q => ∑ B' : SpinIndex, E q.1 r (A, B') * alphaPiUp a q.2 B' := by
      funext q
      change alphaSpaceVec E a A q r = _
      rw [d_alphaSpaceVec_as_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro B' _; ring
    have hdE (B' : SpinIndex) : HasFDerivAt (fun q : Point × ℂ => E q.1 r (A, B'))
        (∑ m : Index, coordPartial m (fun y => E y r (A, B')) x •
          ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) p := by
      have hd := (hEA r (A, B')).differentiableAt.hasFDerivAt.comp p (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      refine d_hasFDerivAt_congr_deriv hd (by
        apply ContinuousLinearMap.ext; intro u
        have hu : u.1 = ∑ m : Index, u.1 m • Pi.single m 1 := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hu, map_sum]
        simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl; intro m _
        rw [← ActualSpinTaylor.coordPartial_eq_fderiv _ _ (hEA r (A, B')).differentiableAt m]; ring)
    have hdPi (B' : SpinIndex) : HasFDerivAt (fun q : Point × ℂ => alphaPiUp a q.2 B')
        (dAlphaPiSlope a B' • ContinuousLinearMap.snd ℂ Point ℂ) p := by
      have hd := (d_alphaPiUp_deriv_zeta a ζ B').hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
      refine d_hasFDerivAt_congr_deriv hd (by
        apply ContinuousLinearMap.ext; intro u
        change u.2 * dAlphaPiSlope a B' = dAlphaPiSlope a B' * u.2
        ring)
    have hcomp : HasFDerivAt (fun q : Point × ℂ => (alphaField h E a A q).1 r)
        (∑ B' : SpinIndex,
          (alphaPiUp a ζ B' • (∑ m : Index, coordPartial m (fun y => E y r (A, B')) x •
              ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ))) +
            E x r (A, B') • (dAlphaPiSlope a B' • ContinuousLinearMap.snd ℂ Point ℂ))) p := by
      rw [hfun]
      have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun B' _ => (hdE B').mul (hdPi B'))
      refine d_hasFDerivAt_congr_deriv hs (by
        apply ContinuousLinearMap.ext; intro u
        simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        apply Finset.sum_congr rfl; intro B' _; ring)
    have hFieldDiff : DifferentiableAt ℂ (alphaField h E a A) p :=
      d_differentiableAt_alphaField h E a A p hEA (fun n => (hFrameAn x hx n).1)
    have hproj := (((dProjIdx r).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp p
      hFieldDiff.hasFDerivAt).unique hcomp
    have hv := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L w) hproj
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hv
    rw [hv, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro B' _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B' _; ring
  have hStep (A B : SpinIndex) (r : Index) :
      (fderiv ℂ (alphaField h E a B) p (alphaField h E a A p)).1 r +
        (∑ m : Index, ∑ n : Index,
          connection h (ordinaryMetricInverse h) x m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) =
      (∑ C : SpinIndex, unprimedSpinConnDir h E x (alphaSpaceVec E a A p) C B *
          alphaSpaceVec E a C p r) +
        alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a A p)) a ζ *
          alphaSpaceVec E a B p r := by
    rw [hFstDiff B r (alphaField h E a A p)]
    have hcov_apply (m : Index) (B' : SpinIndex) :
        coordPartial m (fun y => E y r (B, B')) x +
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * E x n (B, B')) =
        (∑ C : SpinIndex, E x r (C, B') * unprimedSpinConn h E x m C B) +
          ∑ P' : SpinIndex, E x r (B, P') * primedSpinConn h E x m P' B' := by
      have hm := congrArg (fun M : Matrix Index Index ℂ => M r (B, B')) (hCov m)
      simp only [Matrix.add_apply, Matrix.mul_apply, coordConnMatrix, Matrix.of_apply] at hm
      change matrixPartial m E x r (B, B') +
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * E x n (B, B')) = _
      rw [hm, Fintype.sum_prod_type]
      have hdec := SpinConnectionAlgebra.decomposition (frameConnMatrix h E x m) (hFrameAn x hx m).2
      have hdec_pt (C P' : SpinIndex) :
          frameConnMatrix h E x m (C, P') (B, B') =
            unprimedSpinConn h E x m C B * (if P' = B' then 1 else 0) +
              (if C = B then 1 else 0) * primedSpinConn h E x m P' B' :=
        congrArg (fun M : Matrix Index Index ℂ => M (C, P') (B, B')) hdec
      simp_rw [hdec_pt, mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro C _
        rw [Finset.sum_eq_single B']
        · simp
        · intro P' _ hP'; simp [hP']
        · intro hh; exact False.elim (hh (Finset.mem_univ B'))
      · rw [Finset.sum_eq_single B]
        · apply Finset.sum_congr rfl; intro P' _; simp
        · intro C _ hC; apply Finset.sum_eq_zero; intro P' _; simp [hC]
        · intro hh; exact False.elim (hh (Finset.mem_univ B))
    have hGam : (∑ m : Index, ∑ n : Index,
        connection h (ordinaryMetricInverse h) x m n r *
          alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) =
        ∑ m : Index, alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * E x n (B, B')) *
            alphaPiUp a ζ B' := by
      apply Finset.sum_congr rfl; intro m _
      calc
        (∑ n : Index, connection h (ordinaryMetricInverse h) x m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n)
          = ∑ n : Index, ∑ B' : SpinIndex,
              connection h (ordinaryMetricInverse h) x m n r *
                alphaSpaceVec E a A p m * (alphaPiUp a ζ B' * E x n (B, B')) := by
            apply Finset.sum_congr rfl; intro n _
            rw [d_alphaSpaceVec_as_sum E a B p]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro B' _; ring
        _ = ∑ B' : SpinIndex, ∑ n : Index,
              connection h (ordinaryMetricInverse h) x m n r *
                alphaSpaceVec E a A p m * (alphaPiUp a ζ B' * E x n (B, B')) := Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B' _
            rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    have hComb :
        (∑ m : Index, alphaSpaceVec E a A p m *
          ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) x * alphaPiUp a ζ B') +
        (∑ m : Index, ∑ n : Index,
          connection h (ordinaryMetricInverse h) x m n r *
            alphaSpaceVec E a A p m * alphaSpaceVec E a B p n) =
        (∑ C : SpinIndex, unprimedSpinConnDir h E x (alphaSpaceVec E a A p) C B *
            alphaSpaceVec E a C p r) +
        ∑ P' : SpinIndex, E x r (B, P') *
          ((primedSpinConnDir h E x (alphaSpaceVec E a A p)).mulVec (alphaPiUp a ζ)) P' := by
      rw [hGam, ← Finset.sum_add_distrib]
      have h1 : (∑ m : Index, (alphaSpaceVec E a A p m *
            ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) x * alphaPiUp a ζ B' +
          alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
            (∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * E x n (B, B')) *
              alphaPiUp a ζ B')) =
          ∑ m : Index, alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
            ((∑ C : SpinIndex, E x r (C, B') * unprimedSpinConn h E x m C B) +
              ∑ P' : SpinIndex, E x r (B, P') * primedSpinConn h E x m P' B') * alphaPiUp a ζ B' := by
        apply Finset.sum_congr rfl; intro m _
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        apply Finset.sum_congr rfl; intro B' _; rw [← add_mul, hcov_apply m B']
      rw [h1]
      simp only [add_mul, Finset.sum_add_distrib, mul_add]
      congr 1
      · calc
          (∑ m : Index, alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
              (∑ C : SpinIndex, E x r (C, B') * unprimedSpinConn h E x m C B) * alphaPiUp a ζ B')
            = ∑ m : Index, ∑ B' : SpinIndex, ∑ C : SpinIndex,
                alphaSpaceVec E a A p m * unprimedSpinConn h E x m C B *
                  (alphaPiUp a ζ B' * E x r (C, B')) := by
              apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _; rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro C _; ring
          _ = ∑ m : Index, ∑ C : SpinIndex, ∑ B' : SpinIndex,
                alphaSpaceVec E a A p m * unprimedSpinConn h E x m C B *
                  (alphaPiUp a ζ B' * E x r (C, B')) := by
              apply Finset.sum_congr rfl; intro m _; exact Finset.sum_comm
          _ = ∑ C : SpinIndex, ∑ m : Index, ∑ B' : SpinIndex,
                alphaSpaceVec E a A p m * unprimedSpinConn h E x m C B *
                  (alphaPiUp a ζ B' * E x r (C, B')) := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro C _
              rw [d_alphaSpaceVec_as_sum E a C p]
              simp only [unprimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
      · calc
          (∑ m : Index, alphaSpaceVec E a A p m * ∑ B' : SpinIndex,
              (∑ P' : SpinIndex, E x r (B, P') * primedSpinConn h E x m P' B') * alphaPiUp a ζ B')
            = ∑ m : Index, ∑ B' : SpinIndex, ∑ P' : SpinIndex,
                E x r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn h E x m P' B' * alphaPiUp a ζ B') := by
              apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _; rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro P' _; ring
          _ = ∑ m : Index, ∑ P' : SpinIndex, ∑ B' : SpinIndex,
                E x r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn h E x m P' B' * alphaPiUp a ζ B') := by
              apply Finset.sum_congr rfl; intro m _; exact Finset.sum_comm
          _ = ∑ P' : SpinIndex, ∑ m : Index, ∑ B' : SpinIndex,
                E x r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn h E x m P' B' * alphaPiUp a ζ B') :=
              Finset.sum_comm
          _ = ∑ P' : SpinIndex, ∑ B' : SpinIndex, ∑ m : Index,
                E x r (B, P') * (alphaSpaceVec E a A p m * primedSpinConn h E x m P' B' * alphaPiUp a ζ B') := by
              apply Finset.sum_congr rfl; intro P' _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro P' _
              simp only [primedSpinConnDir, Matrix.mulVec, dotProduct, Matrix.sum_apply,
                Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro B' _; rw [Finset.sum_mul, Finset.mul_sum]
    have hPiSum :
        (alphaField h E a A p).2 * (∑ B' : SpinIndex, E x r (B, B') * dAlphaPiSlope a B') +
        (∑ P' : SpinIndex, E x r (B, P') *
          ((primedSpinConnDir h E x (alphaSpaceVec E a A p)).mulVec (alphaPiUp a ζ)) P') =
        alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a A p)) a ζ *
          alphaSpaceVec E a B p r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_rhs => rw [d_alphaSpaceVec_as_sum E a B p]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro P' _
      have hc := d_alphaPiUp_horiz_cov (primedSpinConnDir h E x (alphaSpaceVec E a A p)) a ζ P'
      change ((if a then -1 else 1) * alphaSpinQuad (primedSpinConnDir h E x (alphaSpaceVec E a A p)) a ζ) *
          (E x r (B, P') * dAlphaPiSlope a P') +
          E x r (B, P') * ((primedSpinConnDir h E x (alphaSpaceVec E a A p)).mulVec (alphaPiUp a ζ)) P' = _
      linear_combination E x r (B, P') * hc
    change (∑ m : Index, alphaSpaceVec E a A p m *
          ∑ B' : SpinIndex, coordPartial m (fun y => E y r (B, B')) x * alphaPiUp a ζ B') +
        (alphaField h E a A p).2 * (∑ B' : SpinIndex, E x r (B, B') * dAlphaPiSlope a B') + _ = _
    linear_combination hComb + hPiSum
  have hSymNear : ∀ᶠ y in 𝓝 x, ∀ i j, h y i j = h y j i :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hg.2.2 y hy).2.2.1)
  have hFstEq : (VectorField.lieBracket ℂ (alphaField h E a 0) (alphaField h E a 1) p).1 =
      b₀ • X₀ + b₁ • X₁ := by
    funext r
    have hTor :
        (∑ m : Index, ∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * X₀ m * X₁ n) =
        ∑ m : Index, ∑ n : Index, connection h (ordinaryMetricInverse h) x m n r * X₁ m * X₀ n := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro m _
      rw [d_connection_symm h (ordinaryMetricInverse h) x hSymNear m n r]; ring
    have h01 := hStep 0 1 r
    have h10 := hStep 1 0 r
    change (fderiv ℂ (alphaField h E a 1) p (alphaField h E a 0 p)).1 r -
        (fderiv ℂ (alphaField h E a 0) p (alphaField h E a 1 p)).1 r = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, b₀, b₁, X₀, X₁] at h01 h10 ⊢
    linear_combination h01 - h10 - hTor
  have hLinEq : (c₀ - b₀) • X₀ + (c₁ - b₁) • X₁ = 0 := by
    have h1 : c₀ • X₀ + c₁ • X₁ = b₀ • X₀ + b₁ • X₁ := by
      have hfst := congrArg Prod.fst hspan
      exact hfst.symm.trans hFstEq
    funext r
    have hr := congrFun h1 r
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
    linear_combination hr
  have hMulV : (E x).mulVec (fun idx =>
      (if idx.1 = 0 then (c₀ - b₀) else (c₁ - b₁)) * alphaPiUp a ζ idx.2) = 0 := by
    funext r
    have hr := congrFun hLinEq r
    simp only [X₀, X₁, alphaSpaceVec, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, d_one_ne_zero, Fin.zero_ne_one] at hr ⊢
    linear_combination hr
  have hZeroV := congrArg (fun v => (E x)⁻¹.mulVec v) hMulV
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetE),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hZeroV
  have hc₀ : c₀ = b₀ := by
    cases a
    · have h := congrFun hZeroV (0, 1)
      simp only [d_alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte, d_one_ne_zero,
        mul_one, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
    · have h := congrFun hZeroV (0, 0)
      simp only [d_alphaPiUp_eq, ↓reduceIte, mul_neg, mul_one, neg_eq_zero, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
  have hc₁ : c₁ = b₁ := by
    cases a
    · have h := congrFun hZeroV (1, 1)
      simp only [d_alphaPiUp_eq, Bool.false_eq_true, ↓reduceIte, d_one_ne_zero,
        mul_one, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
    · have h := congrFun hZeroV (1, 0)
      simp only [d_alphaPiUp_eq, ↓reduceIte, d_one_ne_zero, mul_neg, mul_one,
        neg_eq_zero, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
  rw [hspan, hc₀, hc₁]

private theorem d_alphaField_div_identity
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hg : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (x : Point) (hx : x ∈ ball (0 : Point) ρ) (a : Bool) (ζ : ℂ) (D : SpinIndex) :
    let p : Point × ℂ := (x, ζ);
    let X₀ := alphaSpaceVec E a 0 p;
    let X₁ := alphaSpaceVec E a 1 p;
    let b₀ := unprimedSpinConnDir h E x X₀ 0 1 - unprimedSpinConnDir h E x X₁ 0 0 -
      alphaLineAlpha (primedSpinConnDir h E x X₁) a ζ;
    let b₁ := unprimedSpinConnDir h E x X₀ 1 1 +
      alphaLineAlpha (primedSpinConnDir h E x X₀) a ζ - unprimedSpinConnDir h E x X₁ 1 0;
    let dE_mat : Matrix Index Index ℂ :=
      Matrix.of (fun r c => ∑ m : Index, alphaSpaceVec E a D p m * coordPartial m (fun y => E y r c) x);
    -((E x)⁻¹ * dE_mat).trace + (dVecFieldJac (alphaField h E a D) p).trace +
        (if D = 0 then b₁ else -b₀) =
      4 * alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a D p)) a ζ := by
  intro p X₀ X₁ b₀ b₁ dE_mat
  have hO : (E x)ᵀ * h x * E x = metric := (hE.2 x hx).2.1
  have hdetE : (E x).det ≠ 0 := d_frame_det_ne_zero h E x hO
  have hEA := (hE.2 x hx).1
  have hCov (m : Index) :
      matrixPartial m E x + coordConnMatrix h x m * E x = E x * frameConnMatrix h E x m := by
    unfold frameConnMatrix
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetE), Matrix.one_mul]
  have hTrOmega (m : Index) : (frameConnMatrix h E x m).trace = 0 := by
    have hdec := SpinConnectionAlgebra.decomposition (frameConnMatrix h E x m) (hFrameAn x hx m).2
    have hta := trace_alpha _ (hFrameAn x hx m).2
    have htb := trace_beta _ (hFrameAn x hx m).2
    unfold TraceFree at hta htb
    unfold Matrix.trace Matrix.diag
    rw [hdec, Fintype.sum_prod_type]
    simp only [tensorSum, ↓reduceIte, mul_one, one_mul, Finset.sum_add_distrib, Fin.sum_univ_two] at hta htb ⊢
    linear_combination 2 * hta + 2 * htb
  have hInvTr : -((E x)⁻¹ * dE_mat).trace =
      ∑ m : Index, alphaSpaceVec E a D p m * (coordConnMatrix h x m).trace := by
    have hmat_m (m : Index) :
        (E x)⁻¹ * matrixPartial m E x =
          frameConnMatrix h E x m - (E x)⁻¹ * coordConnMatrix h x m * E x := by
      have hm := congrArg ((E x)⁻¹ * ·) (hCov m)
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetE), Matrix.one_mul] at hm
      exact eq_sub_of_add_eq hm
    have hmat : (E x)⁻¹ * dE_mat =
        ∑ m : Index, alphaSpaceVec E a D p m •
          (frameConnMatrix h E x m - (E x)⁻¹ * coordConnMatrix h x m * E x) := by
      ext r c
      conv_lhs => rw [Matrix.mul_apply]
      simp only [dE_mat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      have h1 (m : Index) :
          (∑ k : Index, (E x)⁻¹ r k * coordPartial m (fun y => E y k c) x) =
          frameConnMatrix h E x m r c - ((E x)⁻¹ * coordConnMatrix h x m * E x) r c := by
        have hm := congrArg (fun M : Matrix Index Index ℂ => M r c) (hmat_m m)
        simpa only [Matrix.mul_apply, Matrix.sub_apply, matrixPartial, Matrix.of_apply] using hm
      calc
        (∑ k : Index, (E x)⁻¹ r k * ∑ m : Index, alphaSpaceVec E a D p m * coordPartial m (fun y => E y k c) x)
          = ∑ m : Index, alphaSpaceVec E a D p m *
              ∑ k : Index, (E x)⁻¹ r k * coordPartial m (fun y => E y k c) x := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
        _ = _ := by apply Finset.sum_congr rfl; intro m _; rw [h1 m]
    rw [hmat, Matrix.trace_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro m _
    rw [Matrix.trace_smul, Matrix.trace_sub, hTrOmega m, zero_sub, smul_eq_mul, mul_neg, neg_neg]
    congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetE), Matrix.one_mul]
  have hTrJac : (dVecFieldJac (alphaField h E a D) p).trace =
      (∑ m : Index, ∑ A' : SpinIndex, coordPartial m (fun y => E y m (D, A')) x * alphaPiUp a ζ A') +
        deriv (fun z => (alphaField h E a D (x, z)).2) ζ := by
    have hFieldDiff : DifferentiableAt ℂ (alphaField h E a D) p :=
      d_differentiableAt_alphaField h E a D p hEA (fun n => (hFrameAn x hx n).1)
    have hSpa (m : Index) :
        (fderiv ℂ (alphaField h E a D) p (Pi.single m 1, 0)).1 m =
          ∑ A' : SpinIndex, coordPartial m (fun y => E y m (D, A')) x * alphaPiUp a ζ A' := by
      have hslice : HasFDerivAt (fun y : Point => (alphaField h E a D (y, ζ)).1 m)
          ((((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
            (fderiv ℂ (alphaField h E a D) p)).comp
              ((ContinuousLinearMap.id ℂ Point).prod 0)) x := by
        have hs := ((dProjIdx m).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp x
          (d_slice_fderiv_fst (alphaField h E a D) x ζ hFieldDiff)
        exact d_hasFDerivAt_congr_deriv hs (by apply ContinuousLinearMap.ext; intro u; rfl)
      have hfun : (fun y : Point => (alphaField h E a D (y, ζ)).1 m) =
          fun y => ∑ A' : SpinIndex, E y m (D, A') * alphaPiUp a ζ A' := by
        funext y; change alphaSpaceVec E a D (y, ζ) m = _; rw [d_alphaSpaceVec_as_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro A' _; ring
      have hfd : HasFDerivAt (fun y : Point => (alphaField h E a D (y, ζ)).1 m)
          (∑ A' : SpinIndex, alphaPiUp a ζ A' • fderiv ℂ (fun y => E y m (D, A')) x) x := by
        rw [hfun]
        have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun A' _ =>
          (hEA m (D, A')).differentiableAt.hasFDerivAt.mul_const (alphaPiUp a ζ A'))
        refine d_hasFDerivAt_congr_deriv hs (by
          apply ContinuousLinearMap.ext; intro u
          simp only [sum_apply, smul_apply, smul_eq_mul])
      have hv := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single m 1)) (hslice.unique hfd)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        zero_apply, sum_apply, smul_apply, smul_eq_mul] at hv
      rw [hv]
      apply Finset.sum_congr rfl; intro A' _
      rw [← ActualSpinTaylor.coordPartial_eq_fderiv _ x (hEA m (D, A')).differentiableAt m]; ring
    have hZeta : (fderiv ℂ (alphaField h E a D) p (0, 1)).2 =
        deriv (fun z => (alphaField h E a D (x, z)).2) ζ := by
      have hslice : HasDerivAt (fun z : ℂ => (alphaField h E a D (x, z)).2)
          ((fderiv ℂ (alphaField h E a D) p (0, 1)).2) ζ :=
        ((ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.comp p hFieldDiff.hasFDerivAt).comp_hasDerivAt ζ
          (d_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
      exact hslice.deriv.symm
    have hE00 : dFin5ToProdCLM (Pi.single (0 : Fin 5) 1) = (Pi.single ((0 : SpinIndex), (0 : SpinIndex)) 1, 0) := by
      apply Prod.ext; · ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [dFin5ToProdCLM]
      · simp [dFin5ToProdCLM]
    have hE01 : dFin5ToProdCLM (Pi.single (1 : Fin 5) 1) = (Pi.single ((0 : SpinIndex), (1 : SpinIndex)) 1, 0) := by
      apply Prod.ext; · ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [dFin5ToProdCLM]
      · simp [dFin5ToProdCLM]
    have hE10 : dFin5ToProdCLM (Pi.single (2 : Fin 5) 1) = (Pi.single ((1 : SpinIndex), (0 : SpinIndex)) 1, 0) := by
      apply Prod.ext; · ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [dFin5ToProdCLM]
      · simp [dFin5ToProdCLM]
    have hE11 : dFin5ToProdCLM (Pi.single (3 : Fin 5) 1) = (Pi.single ((1 : SpinIndex), (1 : SpinIndex)) 1, 0) := by
      apply Prod.ext; · ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [dFin5ToProdCLM]
      · simp [dFin5ToProdCLM]
    have hE4 : dFin5ToProdCLM (Pi.single (4 : Fin 5) 1) = (0, 1) := by
      apply Prod.ext; · ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [dFin5ToProdCLM]
      · simp [dFin5ToProdCLM]
    unfold Matrix.trace Matrix.diag dVecFieldJac
    rw [Fin.sum_univ_five]
    simp only [hE00, hE01, hE10, hE11, hE4]
    change (fderiv ℂ (alphaField h E a D) p (Pi.single (0, 0) 1, 0)).1 (0, 0) +
      (fderiv ℂ (alphaField h E a D) p (Pi.single (0, 1) 1, 0)).1 (0, 1) +
      (fderiv ℂ (alphaField h E a D) p (Pi.single (1, 0) 1, 0)).1 (1, 0) +
      (fderiv ℂ (alphaField h E a D) p (Pi.single (1, 1) 1, 0)).1 (1, 1) +
      (fderiv ℂ (alphaField h E a D) p (0, 1)).2 = _
    rw [hSpa (0, 0), hSpa (0, 1), hSpa (1, 0), hSpa (1, 1), hZeta]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hSymNear : ∀ᶠ y in 𝓝 x, ∀ i j, h y i j = h y j i :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun y hy => (hg.2.2 y hy).2.2.1)
  have hSpatialComb :
      (∑ m : Index, alphaSpaceVec E a D p m * (coordConnMatrix h x m).trace) +
      (∑ m : Index, ∑ A' : SpinIndex, coordPartial m (fun y => E y m (D, A')) x * alphaPiUp a ζ A') =
      (∑ B : SpinIndex, unprimedSpinConnDir h E x (alphaSpaceVec E a B p) B D) +
      (∑ B' : SpinIndex, ∑ A' : SpinIndex,
        primedSpinConnDir h E x (fun m => E x m (D, B')) B' A' * alphaPiUp a ζ A') := by
    have hGamEq :
        (∑ m : Index, alphaSpaceVec E a D p m * (coordConnMatrix h x m).trace) =
        ∑ m : Index, ∑ A' : SpinIndex,
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n m * E x n (D, A')) *
            alphaPiUp a ζ A' := by
      calc
        (∑ m : Index, alphaSpaceVec E a D p m * (coordConnMatrix h x m).trace)
          = ∑ r : Index, ∑ m : Index,
              connection h (ordinaryMetricInverse h) x r m m * alphaSpaceVec E a D p r := by
            apply Finset.sum_congr rfl; intro r _
            unfold Matrix.trace Matrix.diag coordConnMatrix
            simp only [Matrix.of_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
        _ = ∑ m : Index, ∑ r : Index,
              connection h (ordinaryMetricInverse h) x m r m * alphaSpaceVec E a D p r := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro r _
            rw [d_connection_symm h (ordinaryMetricInverse h) x hSymNear r m m]
        _ = _ := by
            apply Finset.sum_congr rfl; intro m _
            simp_rw [d_alphaSpaceVec_as_sum E a D p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro A' _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n _; ring
    rw [hGamEq, ← Finset.sum_add_distrib]
    have hcov_m (m : Index) (A' : SpinIndex) :
        coordPartial m (fun y => E y m (D, A')) x +
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n m * E x n (D, A')) =
        (∑ B : SpinIndex, E x m (B, A') * unprimedSpinConn h E x m B D) +
          ∑ B' : SpinIndex, E x m (D, B') * primedSpinConn h E x m B' A' := by
      have hm := congrArg (fun M : Matrix Index Index ℂ => M m (D, A')) (hCov m)
      simp only [Matrix.add_apply, Matrix.mul_apply, coordConnMatrix, Matrix.of_apply] at hm
      change matrixPartial m E x m (D, A') +
          (∑ n : Index, connection h (ordinaryMetricInverse h) x m n m * E x n (D, A')) = _
      rw [hm, Fintype.sum_prod_type]
      have hdec := SpinConnectionAlgebra.decomposition (frameConnMatrix h E x m) (hFrameAn x hx m).2
      have hdec_pt (B B' : SpinIndex) :
          frameConnMatrix h E x m (B, B') (D, A') =
            unprimedSpinConn h E x m B D * (if B' = A' then 1 else 0) +
              (if B = D then 1 else 0) * primedSpinConn h E x m B' A' :=
        congrArg (fun M : Matrix Index Index ℂ => M (B, B') (D, A')) hdec
      simp_rw [hdec_pt, mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro B _
        rw [Finset.sum_eq_single A']
        · simp
        · intro B' _ hB'; simp [hB']
        · intro hh; exact False.elim (hh (Finset.mem_univ A'))
      · rw [Finset.sum_eq_single D]
        · apply Finset.sum_congr rfl; intro B' _; simp
        · intro B _ hB; apply Finset.sum_eq_zero; intro B' _; simp [hB]
        · intro hh; exact False.elim (hh (Finset.mem_univ D))
    have hStep1 :
        (∑ m : Index, (∑ A' : SpinIndex,
            (∑ n : Index, connection h (ordinaryMetricInverse h) x m n m * E x n (D, A')) * alphaPiUp a ζ A' +
          ∑ A' : SpinIndex, coordPartial m (fun y => E y m (D, A')) x * alphaPiUp a ζ A')) =
        ∑ m : Index, ∑ A' : SpinIndex,
          ((∑ B : SpinIndex, E x m (B, A') * unprimedSpinConn h E x m B D) +
            ∑ B' : SpinIndex, E x m (D, B') * primedSpinConn h E x m B' A') * alphaPiUp a ζ A' := by
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro A' _
      rw [← add_mul, add_comm, hcov_m m A']
    rw [hStep1]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · calc
        (∑ m : Index, ∑ A' : SpinIndex,
            (∑ B : SpinIndex, E x m (B, A') * unprimedSpinConn h E x m B D) * alphaPiUp a ζ A')
          = ∑ m : Index, ∑ B : SpinIndex, ∑ A' : SpinIndex,
              (alphaPiUp a ζ A' * E x m (B, A')) * unprimedSpinConn h E x m B D := by
            apply Finset.sum_congr rfl; intro m _
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro B _
            apply Finset.sum_congr rfl; intro A' _; ring
        _ = ∑ B : SpinIndex, ∑ m : Index,
              alphaSpaceVec E a B p m * unprimedSpinConn h E x m B D := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro B _
            apply Finset.sum_congr rfl; intro m _
            rw [← Finset.sum_mul, d_alphaSpaceVec_as_sum E a B p]
            simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = _ := by
            apply Finset.sum_congr rfl; intro B _
            simp only [unprimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    · calc
        (∑ m : Index, ∑ A' : SpinIndex,
            (∑ B' : SpinIndex, E x m (D, B') * primedSpinConn h E x m B' A') * alphaPiUp a ζ A')
          = ∑ m : Index, ∑ B' : SpinIndex, ∑ A' : SpinIndex,
              E x m (D, B') * primedSpinConn h E x m B' A' * alphaPiUp a ζ A' := by
            apply Finset.sum_congr rfl; intro m _
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ B' : SpinIndex, ∑ m : Index, ∑ A' : SpinIndex,
              E x m (D, B') * primedSpinConn h E x m B' A' * alphaPiUp a ζ A' := Finset.sum_comm
        _ = ∑ B' : SpinIndex, ∑ A' : SpinIndex, ∑ m : Index,
              E x m (D, B') * primedSpinConn h E x m B' A' * alphaPiUp a ζ A' := by
            apply Finset.sum_congr rfl; intro B' _; exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro B' _
            apply Finset.sum_congr rfl; intro A' _
            simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_mul]
  let B₀ := primedSpinConnDir h E x (fun m => E x m (D, 0))
  let B₁ := primedSpinConnDir h E x (fun m => E x m (D, 1))
  have hTrB₀ : TraceFree B₀ := by
    unfold TraceFree B₀ primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro m _
    have htm : ∑ i : SpinIndex, primedSpinConn h E x m i i = 0 := trace_beta _ (hFrameAn x hx m).2
    rw [← Finset.mul_sum, htm, mul_zero]
  have hTrB₁ : TraceFree B₁ := by
    unfold TraceFree B₁ primedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro m _
    have htm : ∑ i : SpinIndex, primedSpinConn h E x m i i = 0 := trace_beta _ (hFrameAn x hx m).2
    rw [← Finset.mul_sum, htm, mul_zero]
  have hBDir (z : ℂ) : primedSpinConnDir h E x (alphaSpaceVec E a D (x, z)) =
      alphaPiUp a z 0 • B₀ + alphaPiUp a z 1 • B₁ := by
    ext i j
    rw [d_alphaSpaceVec_as_sum]
    simp only [B₀, B₁, primedSpinConnDir, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro m _; ring)
  have hZetaDeriv :
      deriv (fun z => (alphaField h E a D (x, z)).2) ζ =
        (if a then (-1 : ℂ) else 1) *
          (dAlphaPiSlope a 0 * alphaSpinQuad B₀ a ζ + dAlphaPiSlope a 1 * alphaSpinQuad B₁ a ζ) +
        2 * (alphaPiUp a ζ 0 * alphaLineAlpha B₀ a ζ + alphaPiUp a ζ 1 * alphaLineAlpha B₁ a ζ) := by
    have hfun : (fun z => (alphaField h E a D (x, z)).2) =
        fun z => (if a then (-1 : ℂ) else 1) *
          (alphaPiUp a z 0 * alphaSpinQuad B₀ a z + alphaPiUp a z 1 * alphaSpinQuad B₁ a z) := by
      funext z
      change (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E x (alphaSpaceVec E a D (x, z))) a z = _
      rw [hBDir z, d_alphaSpinQuad_add, d_alphaSpinQuad_smul, d_alphaSpinQuad_smul]
    rw [hfun]
    have hd0 := (d_alphaPiUp_deriv_zeta a ζ 0).fun_mul (d_alphaSpinQuad_deriv_zeta B₀ hTrB₀ a ζ)
    have hd1 := (d_alphaPiUp_deriv_zeta a ζ 1).fun_mul (d_alphaSpinQuad_deriv_zeta B₁ hTrB₁ a ζ)
    have hd := (hd0.fun_add hd1).const_mul (if a then (-1 : ℂ) else 1)
    rw [hd.deriv]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]; ring
  have hAlphaX : alphaLineAlpha (primedSpinConnDir h E x (alphaSpaceVec E a D p)) a ζ =
      alphaPiUp a ζ 0 * alphaLineAlpha B₀ a ζ + alphaPiUp a ζ 1 * alphaLineAlpha B₁ a ζ := by
    rw [hBDir ζ]
    cases a <;> simp only [alphaLineAlpha, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  have hBComb :
      (∑ B' : SpinIndex, ∑ A' : SpinIndex,
        primedSpinConnDir h E x (fun m => E x m (D, B')) B' A' * alphaPiUp a ζ A') +
      (if a then (-1 : ℂ) else 1) *
        (dAlphaPiSlope a 0 * alphaSpinQuad B₀ a ζ + dAlphaPiSlope a 1 * alphaSpinQuad B₁ a ζ) =
      alphaPiUp a ζ 0 * alphaLineAlpha B₀ a ζ + alphaPiUp a ζ 1 * alphaLineAlpha B₁ a ζ := by
    change (∑ B' : SpinIndex, ∑ A' : SpinIndex,
      (if B' = 0 then B₀ else B₁) B' A' * alphaPiUp a ζ A') + _ = _
    cases a <;> simp only [Fin.sum_univ_two, d_alphaPiUp_eq, dAlphaPiSlope, d_alphaSpinQuad_eq,
      alphaLineAlpha, Bool.false_eq_true, ↓reduceIte, d_one_ne_zero] <;> ring
  have hTrA (v : Point) : unprimedSpinConnDir h E x v 0 0 + unprimedSpinConnDir h E x v 1 1 = 0 := by
    unfold unprimedSpinConnDir
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro m _
    have hta : unprimedSpinConn h E x m 0 0 + unprimedSpinConn h E x m 1 1 = 0 := by
      unfold unprimedSpinConn
      simpa only [TraceFree, Fin.sum_univ_two] using trace_alpha _ (hFrameAn x hx m).2
    linear_combination v m * hta
  rw [hInvTr, hTrJac, hZetaDeriv]
  rcases d_fin2_eq D with rfl | rfl
  · simp only [↓reduceIte]
    conv_rhs at hSpatialComb => arg 1; rw [Fin.sum_univ_two]
    have htr0 := hTrA X₀
    dsimp only [b₁, X₀, X₁] at htr0 ⊢
    linear_combination hSpatialComb + hBComb + htr0 - 3 * hAlphaX
  · simp only [d_one_ne_zero, ↓reduceIte]
    conv_rhs at hSpatialComb => arg 1; rw [Fin.sum_univ_two]
    have htr1 := hTrA X₁
    dsimp only [b₀, X₀, X₁] at htr1 ⊢
    linear_combination hSpatialComb + hBComb + htr1 - 3 * hAlphaX

private theorem d_threeForm_deriv_along_E
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (hUopen : IsOpen (U a)) (hR₀ρ : R₀ ≤ ρ)
    (hg : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hBrSpan : ∀ x ∈ ball (0 : Point) ρ, ∀ (c : Bool) (ζ : ℂ),
      ∃ c₀ c₁ : ℂ,
        VectorField.lieBracket ℂ (alphaField h E c 0) (alphaField h E c 1) (x, ζ) =
          c₀ • alphaField h E c 0 (x, ζ) + c₁ • alphaField h E c 1 (x, ζ))
    (hFields : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p))
    (hΓAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hΓSpec : ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ a lam z).1 ∈ ball (0 : Point) R₀ ∧ (Γ a lam z).2 ∈ ball (0 : ℂ) 2 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
        ((dProj2 0).smulRight (alphaFieldNorm h E a 0 (Γ a lam z)) +
          (dProj2 1).smulRight (alphaFieldNorm h E a 1 (Γ a lam z)))
        lam)
    (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (A : SpinIndex) :
    let γ : ℂ → Point × ℂ := fun t => Γ a (lam + t • Pi.single A 1) z;
    let W : Fin 3 → ℂ → Point × ℂ := fun j t =>
      fderiv ℂ (fun z' => Γ a (lam + t • Pi.single A 1) z') z (Pi.single j 1);
    HasDerivAt (fun t : ℂ => alphaThreeForm h E a (γ t) (W 0 t) (W 1 t) (W 2 t))
      (4 * alphaRelConn h E a A (Γ a lam z) *
        alphaThreeForm h E a (Γ a lam z) (W 0 0) (W 1 0) (W 2 0)) 0 := by
  intro γ W
  let p₀ := Γ a lam z
  have hsp := hΓSpec z hz lam hlam
  have hp₀R : p₀.1 ∈ ball (0 : Point) R₀ := hsp.1
  have hp₀ρ : p₀.1 ∈ ball (0 : Point) ρ := ball_subset_ball hR₀ρ hp₀R
  have hp₀4 : p₀.2 ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hsp.2.1
  have hFl := hFields p₀ hp₀R hp₀4
  have hO : (E p₀.1)ᵀ * h p₀.1 * E p₀.1 = metric := (hE.2 p₀.1 hp₀ρ).2.1
  have hdetE : (E p₀.1).det ≠ 0 := d_frame_det_ne_zero h E p₀.1 hO
  have hγ0 : γ 0 = p₀ := by dsimp only [γ, p₀]; simp
  have hγD : HasDerivAt γ (alphaFieldNorm h E a A p₀) 0 := by
    have hline : HasDerivAt (fun t : ℂ => lam + t • Pi.single A 1) ((1 : ℂ) • Pi.single A 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single A 1)).const_add lam
    rw [one_smul] at hline
    have hsp0 : HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
        ((dProj2 0).smulRight (alphaFieldNorm h E a 0 p₀) +
          (dProj2 1).smulRight (alphaFieldNorm h E a 1 p₀))
        (lam + (0 : ℂ) • Pi.single A 1) := by
      simpa only [zero_smul, add_zero] using hsp.2.2
    have hc := hsp0.comp_hasDerivAt (0 : ℂ) hline
    apply hc.congr_deriv
    rcases d_fin2_eq A with rfl | rfl <;>
      simp [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  let dE_U : Matrix Index Index ℂ :=
    Matrix.of (fun r c => ∑ m : Index, (alphaFieldNorm h E a A p₀).1 m *
      coordPartial m (fun y => E y r c) p₀.1)
  have hDetEInvD : HasDerivAt (fun t => ((E (γ t).1)⁻¹).det)
      (-((E p₀.1)⁻¹ * dE_U).trace * ((E p₀.1)⁻¹).det) 0 := by
    have hEentry (r c : Index) : HasDerivAt (fun t => E (γ t).1 r c) (dE_U r c) 0 := by
      have hdE := ((hE.2 p₀.1 hp₀ρ).1 r c).differentiableAt.hasFDerivAt
      have hdE0 : HasFDerivAt (fun q : Point × ℂ => E q.1 r c)
          ((fderiv ℂ (fun y => E y r c) p₀.1).comp (ContinuousLinearMap.fst ℂ Point ℂ)) (γ 0) := by
        simpa only [hγ0, Function.comp_def, ContinuousLinearMap.coe_fst'] using
          hdE.comp p₀ (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      have hc := hdE0.comp_hasDerivAt (0 : ℂ) hγD
      apply hc.congr_deriv
      have hv : (alphaFieldNorm h E a A p₀).1 =
          ∑ m : Index, (alphaFieldNorm h E a A p₀).1 m • Pi.single m 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hv, map_sum]
      simp only [dE_U, Matrix.of_apply, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl; intro m _
      rw [← ActualSpinTaylor.coordPartial_eq_fderiv _ _ ((hE.2 p₀.1 hp₀ρ).1 r c).differentiableAt m]
    simpa only [hγ0] using d_hasDerivAt_det_inv (fun t => E (γ t).1) dE_U 0 (by rwa [hγ0]) hEentry
  let M : ℂ → Matrix (Fin 5) (Fin 5) ℂ := fun t =>
    Matrix.of ![alphaVec5 (alphaField h E a 0 (γ t)), alphaVec5 (alphaField h E a 1 (γ t)),
      alphaVec5 (W 0 t), alphaVec5 (W 1 t), alphaVec5 (W 2 t)]
  let Uf := alphaFieldNorm h E a A
  have hDiffL (C : SpinIndex) : DifferentiableAt ℂ (alphaField h E a C) p₀ :=
    d_differentiableAt_alphaField h E a C p₀ (hE.2 p₀.1 hp₀ρ).1 (fun n => (hFrameAn p₀.1 hp₀ρ n).1)
  have hDiffC (D : SpinIndex) : DifferentiableAt ℂ (fun q => (alphaFreeMinor E a q)⁻¹ D A) p₀ := by
    have hMdiff (i j : SpinIndex) : DifferentiableAt ℂ (fun q => alphaFreeMinor E a q i j) p₀ := by
      have hfun : (fun q => alphaFreeMinor E a q i j) =
          fun q => ((dProj2 i).comp (dAlphaFreeCLM a)) (alphaField h E a j q).1 := by
        funext q; simp [alphaFreeMinor, dAlphaFreeCLM_apply]; rfl
      rw [hfun]
      exact ((dProj2 i).comp (dAlphaFreeCLM a)).differentiableAt.comp p₀ (hDiffL j).fst
    have hdetD : DifferentiableAt ℂ (fun q => (alphaFreeMinor E a q).det) p₀ :=
      d_differentiableAt_det (fun q => alphaFreeMinor E a q) p₀ hMdiff
    have hInvEntry : (fun q => (alphaFreeMinor E a q)⁻¹ D A) = fun q =>
        ((alphaFreeMinor E a q).det)⁻¹ * (Matrix.adjugate (alphaFreeMinor E a q) D A) := by
      funext q; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [hInvEntry]
    refine (hdetD.inv hFl.1).mul ?_
    rcases d_fin2_eq D with rfl | rfl <;> rcases d_fin2_eq A with rfl | rfl <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · exact hMdiff 1 1
    · exact (hMdiff 0 1).neg
    · exact (hMdiff 1 0).neg
    · exact hMdiff 0 0
  let c : SpinIndex → Point × ℂ → ℂ := fun D q => (alphaFreeMinor E a q)⁻¹ D A
  have hUfEq : Uf = fun q => c 0 q • alphaField h E a 0 q + c 1 q • alphaField h E a 1 q := by
    funext q; simp [Uf, alphaFieldNorm, c, Fin.sum_univ_two]
  have hfderivUf (V : Point × ℂ) :
      fderiv ℂ Uf p₀ V =
        (fderiv ℂ (c 0) p₀ V) • alphaField h E a 0 p₀ + c 0 p₀ • fderiv ℂ (alphaField h E a 0) p₀ V +
        (fderiv ℂ (c 1) p₀ V) • alphaField h E a 1 p₀ + c 1 p₀ • fderiv ℂ (alphaField h E a 1) p₀ V := by
    have hd0 := (hDiffC 0).hasFDerivAt.smul (hDiffL 0).hasFDerivAt
    have hd1 := (hDiffC 1).hasFDerivAt.smul (hDiffL 1).hasFDerivAt
    have hd := hd0.add hd1
    have hUfEq' : Uf = (c 0 • alphaField h E a 0) + (c 1 • alphaField h E a 1) := hUfEq
    rw [hUfEq', hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hTrUf : (dVecFieldJac Uf p₀).trace =
      fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀) + fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀) +
      c 0 p₀ * (dVecFieldJac (alphaField h E a 0) p₀).trace +
      c 1 p₀ * (dVecFieldJac (alphaField h E a 1) p₀).trace := by
    have hRank1 (f : Point × ℂ → ℂ) (V : Point × ℂ) :
        (∑ i : Fin 5, fderiv ℂ f p₀ (dFin5ToProdCLM (Pi.single i 1)) * alphaVec5 V i) =
          fderiv ℂ f p₀ V := by
      conv_rhs => rw [d_vec5_basis_decomp V, map_sum]
      apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul, mul_comm]
    unfold Matrix.trace Matrix.diag dVecFieldJac
    simp_rw [hfderivUf, d_vec5_add, d_vec5_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hRank1 (c 0) (alphaField h E a 0 p₀), hRank1 (c 1) (alphaField h E a 1 p₀)]
    ring
  let X₀ := alphaSpaceVec E a 0 p₀
  let X₁ := alphaSpaceVec E a 1 p₀
  let b₀ := unprimedSpinConnDir h E p₀.1 X₀ 0 1 - unprimedSpinConnDir h E p₀.1 X₁ 0 0 -
    alphaLineAlpha (primedSpinConnDir h E p₀.1 X₁) a p₀.2
  let b₁ := unprimedSpinConnDir h E p₀.1 X₀ 1 1 +
    alphaLineAlpha (primedSpinConnDir h E p₀.1 X₀) a p₀.2 - unprimedSpinConnDir h E p₀.1 X₁ 1 0
  have hBr01 : VectorField.lieBracket ℂ (alphaField h E a 0) (alphaField h E a 1) p₀ =
      b₀ • alphaField h E a 0 p₀ + b₁ • alphaField h E a 1 p₀ :=
    d_lieBracket_alphaField_exact Λ h ρ E hg hE hFrameAn hBrSpan p₀.1 hp₀ρ a p₀.2
  have hBrU0 : VectorField.lieBracket ℂ Uf (alphaField h E a 0) p₀ =
      (-c 1 p₀ * b₀ - fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀)) • alphaField h E a 0 p₀ +
      (-c 1 p₀ * b₁ - fderiv ℂ (c 1) p₀ (alphaField h E a 0 p₀)) • alphaField h E a 1 p₀ := by
    change fderiv ℂ (alphaField h E a 0) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 0 p₀) = _
    rw [hfderivUf (alphaField h E a 0 p₀)]
    have hUval : Uf p₀ = c 0 p₀ • alphaField h E a 0 p₀ + c 1 p₀ • alphaField h E a 1 p₀ :=
      congrFun hUfEq p₀
    rw [hUval, map_add, map_smul, map_smul]
    have hbr : fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀) -
        fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀) =
        -(b₀ • alphaField h E a 0 p₀ + b₁ • alphaField h E a 1 p₀) := by
      rw [← hBr01]; change _ = -(fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀) -
        fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀)); abel
    calc
      c 0 p₀ • fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 0 p₀) +
          c 1 p₀ • fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀) -
        (fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀) • alphaField h E a 0 p₀ +
          c 0 p₀ • fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 0 p₀) +
          fderiv ℂ (c 1) p₀ (alphaField h E a 0 p₀) • alphaField h E a 1 p₀ +
          c 1 p₀ • fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀))
        = c 1 p₀ • (fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀) -
            fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀)) -
          fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀) • alphaField h E a 0 p₀ -
          fderiv ℂ (c 1) p₀ (alphaField h E a 0 p₀) • alphaField h E a 1 p₀ := by
          rw [smul_sub]; abel
      _ = _ := by
          rw [hbr, smul_neg, smul_add, smul_smul, smul_smul]
          apply Prod.ext
          · ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
              Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]; ring
          · simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]; ring
  have hBrU1 : VectorField.lieBracket ℂ Uf (alphaField h E a 1) p₀ =
      (c 0 p₀ * b₀ - fderiv ℂ (c 0) p₀ (alphaField h E a 1 p₀)) • alphaField h E a 0 p₀ +
      (c 0 p₀ * b₁ - fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀)) • alphaField h E a 1 p₀ := by
    change fderiv ℂ (alphaField h E a 1) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 1 p₀) = _
    rw [hfderivUf (alphaField h E a 1 p₀)]
    have hUval : Uf p₀ = c 0 p₀ • alphaField h E a 0 p₀ + c 1 p₀ • alphaField h E a 1 p₀ :=
      congrFun hUfEq p₀
    rw [hUval, map_add, map_smul, map_smul]
    calc
      c 0 p₀ • fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀) +
          c 1 p₀ • fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 1 p₀) -
        (fderiv ℂ (c 0) p₀ (alphaField h E a 1 p₀) • alphaField h E a 0 p₀ +
          c 0 p₀ • fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀) +
          fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀) • alphaField h E a 1 p₀ +
          c 1 p₀ • fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 1 p₀))
        = c 0 p₀ • VectorField.lieBracket ℂ (alphaField h E a 0) (alphaField h E a 1) p₀ -
          fderiv ℂ (c 0) p₀ (alphaField h E a 1 p₀) • alphaField h E a 0 p₀ -
          fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀) • alphaField h E a 1 p₀ := by
          change _ = c 0 p₀ • (fderiv ℂ (alphaField h E a 1) p₀ (alphaField h E a 0 p₀) -
            fderiv ℂ (alphaField h E a 0) p₀ (alphaField h E a 1 p₀)) - _ - _
          rw [smul_sub]; abel
      _ = _ := by
          rw [hBr01, smul_add, smul_smul, smul_smul]
          apply Prod.ext
          · ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
              Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
          · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
  let J := dVecFieldJac Uf p₀
  let Δ : Fin 5 → Fin 5 → ℂ := ![
    alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 0) p₀),
    alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 1) p₀),
    0, 0, 0]
  let M' : Matrix (Fin 5) (Fin 5) ℂ := M 0 * Jᵀ + Matrix.of Δ
  have hRowD (i j : Fin 5) : HasDerivAt (fun t => M t i j) (M' i j) 0 := by
    have hmul_eq (k : Fin 5) (V : Point × ℂ) (heq : (M 0) k = alphaVec5 V) :
        (M 0 * Jᵀ) k j = alphaVec5 (fderiv ℂ Uf p₀ V) j := by
      have h1 : (M 0 * Jᵀ) k = J.mulVec ((M 0) k) := by
        ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [h1, heq, d_vecFieldJac_mulVec]
    have hL_deriv (C : SpinIndex) : HasDerivAt (fun t => alphaVec5 (alphaField h E a C (γ t)) j)
        (alphaVec5 (fderiv ℂ (alphaField h E a C) p₀ (Uf p₀)) j) 0 := by
      have hDL0 : HasFDerivAt (alphaField h E a C) (fderiv ℂ (alphaField h E a C) p₀) (γ 0) := by
        simpa only [hγ0] using (hDiffL C).hasFDerivAt
      have h1 := hDL0.comp_hasDerivAt (0 : ℂ) hγD
      have h2 := ((dProj5 j).comp dAlphaVec5CLM).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        dAlphaVec5CLM_apply] using h2
    have hW_deriv (k : Fin 3) : HasDerivAt (fun t => alphaVec5 (W k t) j)
        (alphaVec5 (fderiv ℂ Uf p₀ (W k 0)) j) 0 := by
      have h1 := d_gamma_variational h E r U Γ a hUopen hΓAn
        (fun w hw nu hnu => (hΓSpec w hw nu hnu).2.2) z hz lam hlam A (hFl.2 A).differentiableAt
        (Pi.single k 1)
      have hW0 : W k 0 = fderiv ℂ (fun z' => Γ a lam z') z (Pi.single k 1) := by
        dsimp only [W]; simp
      have h2 := ((dProj5 j).comp dAlphaVec5CLM).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        dAlphaVec5CLM_apply, ← hW0] using h2
    fin_cases i
    · change HasDerivAt (fun t => alphaVec5 (alphaField h E a 0 (γ t)) j)
        ((M 0 * Jᵀ) 0 j + alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 0) p₀) j) 0
      rw [hmul_eq 0 (alphaField h E a 0 p₀) (by ext k; simp [M, hγ0])]
      apply (hL_deriv 0).congr_deriv
      change _ = alphaVec5 (fderiv ℂ Uf p₀ (alphaField h E a 0 p₀)) j +
        alphaVec5 (fderiv ℂ (alphaField h E a 0) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 0 p₀)) j
      have hadd := congrFun (d_vec5_add (fderiv ℂ Uf p₀ (alphaField h E a 0 p₀))
        (fderiv ℂ (alphaField h E a 0) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 0 p₀))) j
      rw [add_sub_cancel] at hadd; exact hadd
    · change HasDerivAt (fun t => alphaVec5 (alphaField h E a 1 (γ t)) j)
        ((M 0 * Jᵀ) 1 j + alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 1) p₀) j) 0
      rw [hmul_eq 1 (alphaField h E a 1 p₀) (by ext k; simp [M, hγ0])]
      apply (hL_deriv 1).congr_deriv
      change _ = alphaVec5 (fderiv ℂ Uf p₀ (alphaField h E a 1 p₀)) j +
        alphaVec5 (fderiv ℂ (alphaField h E a 1) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 1 p₀)) j
      have hadd := congrFun (d_vec5_add (fderiv ℂ Uf p₀ (alphaField h E a 1 p₀))
        (fderiv ℂ (alphaField h E a 1) p₀ (Uf p₀) - fderiv ℂ Uf p₀ (alphaField h E a 1 p₀))) j
      rw [add_sub_cancel] at hadd; exact hadd
    · change HasDerivAt (fun t => alphaVec5 (W 0 t) j) ((M 0 * Jᵀ) 2 j + 0) 0
      rw [add_zero, hmul_eq 2 (W 0 0) (by ext k; simp [M])]
      exact hW_deriv 0
    · change HasDerivAt (fun t => alphaVec5 (W 1 t) j) ((M 0 * Jᵀ) 3 j + 0) 0
      rw [add_zero, hmul_eq 3 (W 1 0) (by ext k; simp [M])]
      exact hW_deriv 1
    · change HasDerivAt (fun t => alphaVec5 (W 2 t) j) ((M 0 * Jᵀ) 4 j + 0) 0
      rw [add_zero, hmul_eq 4 (W 2 0) (by ext k; simp [M])]
      exact hW_deriv 2
  have hDet5D : HasDerivAt (fun t => (M t).det)
      ((c 0 p₀ * ((dVecFieldJac (alphaField h E a 0) p₀).trace + b₁) +
        c 1 p₀ * ((dVecFieldJac (alphaField h E a 1) p₀).trace - b₀)) * (M 0).det) 0 := by
    have hd := d_hasDerivAt_det M M' 0 hRowD
    apply hd.congr_deriv
    have hsplit : (∑ i : Fin 5, ((M 0).updateRow i (M' i)).det) =
        (∑ i : Fin 5, ((M 0).updateRow i ((M 0 * Jᵀ) i)).det) +
        (∑ i : Fin 5, ((M 0).updateRow i (Δ i)).det) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      exact Matrix.det_updateRow_add (M 0) i ((M 0 * Jᵀ) i) (Δ i)
    rw [hsplit, d_sum_det_updateRow_mul_right (M 0) Jᵀ, Matrix.trace_transpose, hTrUf]
    have hΔsum : (∑ i : Fin 5, ((M 0).updateRow i (Δ i)).det) =
        ((-c 1 p₀ * b₀ - fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀)) +
         (c 0 p₀ * b₁ - fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀))) * (M 0).det := by
      rw [Fin.sum_univ_five]
      have hz2 : ((M 0).updateRow 2 (Δ 2)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (i := 2) (fun j => by simp [Δ])
      have hz3 : ((M 0).updateRow 3 (Δ 3)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (i := 3) (fun j => by simp [Δ])
      have hz4 : ((M 0).updateRow 4 (Δ 4)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (i := 4) (fun j => by simp [Δ])
      have hM0 : M 0 = Matrix.of ![alphaVec5 (alphaField h E a 0 p₀), alphaVec5 (alphaField h E a 1 p₀),
          alphaVec5 (W 0 0), alphaVec5 (W 1 0), alphaVec5 (W 2 0)] := by
        simp [M, hγ0]
      have h0 : ((M 0).updateRow 0 (Δ 0)).det =
          (-c 1 p₀ * b₀ - fderiv ℂ (c 0) p₀ (alphaField h E a 0 p₀)) * (M 0).det := by
        rw [hM0]
        change ((Matrix.of ![alphaVec5 (alphaField h E a 0 p₀), alphaVec5 (alphaField h E a 1 p₀),
          alphaVec5 (W 0 0), alphaVec5 (W 1 0), alphaVec5 (W 2 0)]).updateRow 0
          (alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 0) p₀))).det = _
        rw [hBrU0, d_vec5_add, d_vec5_smul, d_vec5_smul]
        exact d_det5_updateRow_0_span _ _ _ _ _ _ _
      have h1 : ((M 0).updateRow 1 (Δ 1)).det =
          (c 0 p₀ * b₁ - fderiv ℂ (c 1) p₀ (alphaField h E a 1 p₀)) * (M 0).det := by
        rw [hM0]
        change ((Matrix.of ![alphaVec5 (alphaField h E a 0 p₀), alphaVec5 (alphaField h E a 1 p₀),
          alphaVec5 (W 0 0), alphaVec5 (W 1 0), alphaVec5 (W 2 0)]).updateRow 1
          (alphaVec5 (VectorField.lieBracket ℂ Uf (alphaField h E a 1) p₀))).det = _
        rw [hBrU1, d_vec5_add, d_vec5_smul, d_vec5_smul]
        exact d_det5_updateRow_1_span _ _ _ _ _ _ _
      rw [h0, h1, hz2, hz3, hz4]; ring
    rw [hΔsum]; ring
  have hCombD := (hDetEInvD.mul hDet5D).const_mul (if a then (-1 : ℂ) else 1)
  have hfun : (fun t => alphaThreeForm h E a (γ t) (W 0 t) (W 1 t) (W 2 t)) =
      fun t => (if a then (-1 : ℂ) else 1) * (((E (γ t).1)⁻¹).det * (M t).det) := by
    funext t; unfold alphaThreeForm; ring
  rw [hfun]
  apply hCombD.congr_deriv
  have hd0 := d_alphaField_div_identity Λ h ρ E hg hE hFrameAn p₀.1 hp₀ρ a p₀.2 0
  have hd1 := d_alphaField_div_identity Λ h ρ E hg hE hFrameAn p₀.1 hp₀ρ a p₀.2 1
  simp only [↓reduceIte, d_one_ne_zero] at hd0 hd1
  let dE₀ : Matrix Index Index ℂ :=
    Matrix.of (fun r c => ∑ m : Index, X₀ m * coordPartial m (fun y => E y r c) p₀.1)
  let dE₁ : Matrix Index Index ℂ :=
    Matrix.of (fun r c => ∑ m : Index, X₁ m * coordPartial m (fun y => E y r c) p₀.1)
  have hdE_split : dE_U = c 0 p₀ • dE₀ + c 1 p₀ • dE₁ := by
    ext r k
    have hUfst : (alphaFieldNorm h E a A p₀).1 = c 0 p₀ • X₀ + c 1 p₀ • X₁ := by
      simp [alphaFieldNorm, c, X₀, X₁, alphaField, alphaHorizLift, Fin.sum_univ_two]
    simp only [dE_U, dE₀, dE₁, hUfst, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro m _; ring)
  have hTrE_split : -((E p₀.1)⁻¹ * dE_U).trace =
      c 0 p₀ * (-((E p₀.1)⁻¹ * dE₀).trace) + c 1 p₀ * (-((E p₀.1)⁻¹ * dE₁).trace) := by
    rw [hdE_split, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have hAlphaSplit : alphaRelConn h E a A p₀ =
      c 0 p₀ * alphaLineAlpha (primedSpinConnDir h E p₀.1 X₀) a p₀.2 +
      c 1 p₀ * alphaLineAlpha (primedSpinConnDir h E p₀.1 X₁) a p₀.2 := by
    unfold alphaRelConn
    have hUfst : (alphaFieldNorm h E a A p₀).1 = c 0 p₀ • X₀ + c 1 p₀ • X₁ := by
      simp [alphaFieldNorm, c, X₀, X₁, alphaField, alphaHorizLift, Fin.sum_univ_two]
    rw [hUfst]
    have hB : primedSpinConnDir h E p₀.1 (c 0 p₀ • X₀ + c 1 p₀ • X₁) =
        c 0 p₀ • primedSpinConnDir h E p₀.1 X₀ + c 1 p₀ • primedSpinConnDir h E p₀.1 X₁ := by
      simp only [primedSpinConnDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, Finset.smul_sum]
    rw [hB]
    cases a <;> simp only [alphaLineAlpha, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  have hCoeff :
      -((E p₀.1)⁻¹ * dE_U).trace +
        (c 0 p₀ * ((dVecFieldJac (alphaField h E a 0) p₀).trace + b₁) +
         c 1 p₀ * ((dVecFieldJac (alphaField h E a 1) p₀).trace - b₀)) =
      4 * alphaRelConn h E a A p₀ := by
    rw [hTrE_split, hAlphaSplit]
    linear_combination c 0 p₀ * hd0 + c 1 p₀ * hd1
  have h3eq : alphaThreeForm h E a (Γ a lam z) (W 0 0) (W 1 0) (W 2 0) =
      (if a then (-1 : ℂ) else 1) * ((E p₀.1)⁻¹).det * (M 0).det := by
    unfold alphaThreeForm; simp [M, hγ0, p₀]
  rw [h3eq, hγ0]
  linear_combination ((if a then (-1 : ℂ) else 1) * ((E p₀.1)⁻¹).det * (M 0).det) * hCoeff

/-! ### Part 4: Decomposition, descent of `τ` and `aK`, and main theorem `S_7_2_alpha_form_descent_v1` -/

private theorem d_decomp_W
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hFields : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
        alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
        alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
    (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (W : Point × ℂ) :
    let p := Γ a lam₀ z;
    let K := W - fderiv ℂ (fun z' => Γ a lam₀ z') z (fderiv ℂ (H a) p W);
    K = alphaFree a K.1 0 • alphaFieldNorm h E a 0 p +
      alphaFree a K.1 1 • alphaFieldNorm h E a 1 p := by
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, _, _, hHSpec⟩, hΓAll, _, _, _, _, _, _⟩ := hQuot
  intro p K
  let G_a : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ a q.1 q.2
  have hpH : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
    ⟨((hHSpec a).2.2.2.2 z hz lam₀ hlam₀).1, ((hHSpec a).2.2.2.2 z hz lam₀ hlam₀).2.1⟩
  have hdH := ((hHSpec a).1 p hpH).differentiableAt.hasFDerivAt
  have hdΓz : HasFDerivAt (fun z' => Γ a lam₀ z') (fderiv ℂ (fun z' => Γ a lam₀ z') z) z :=
    (((hΓAll a).1 (lam₀, z) ⟨hlam₀, hz⟩).differentiableAt.comp (g := G_a) z
      ((differentiableAt_const lam₀).prodMk (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).differentiableAt)).hasFDerivAt
  have hHΓz : id =ᶠ[𝓝 z] (fun z' => H a (Γ a lam₀ z')) := by
    filter_upwards [(hAtlas.1 a).mem_nhds hz] with z' hz'
    exact ((hHSpec a).2.2.2.2 z' hz' lam₀ hlam₀).2.2.symm
  have hCompId : (fderiv ℂ (H a) p).comp (fderiv ℂ (fun z' => Γ a lam₀ z') z) =
      ContinuousLinearMap.id ℂ (Fin 3 → ℂ) :=
    ((hdH.comp z hdΓz).congr_of_eventuallyEq hHΓz).unique (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).hasFDerivAt
  have hKerK : fderiv ℂ (H a) p K = 0 := by
    dsimp only [K]
    rw [map_sub]
    have hv := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (fderiv ℂ (H a) p W)) hCompId
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
    rw [hv, sub_self]
  let F : Point × ℂ → (Fin 2 → ℂ) × (Fin 3 → ℂ) := fun q => (alphaFree a q.1, H a q)
  have hFG : id =ᶠ[𝓝 (lam₀, z)] (F ∘ G_a) := by
    filter_upwards [(isOpen_ball.prod (hAtlas.1 a)).mem_nhds ⟨hlam₀, hz⟩] with q hq
    apply Prod.ext
    · exact ((hΓAll a).2.2.1 q.2 hq.2 q.1 hq.1).2.2.1.symm
    · exact ((hHSpec a).2.2.2.2 q.2 hq.2 q.1 hq.1).2.2.symm
  have hdF : HasFDerivAt F
      (((dAlphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)).prod (fderiv ℂ (H a) p)) p := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => alphaFree a q.1)
        ((dAlphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)) p :=
      ((dAlphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall (fun q => (dAlphaFreeCLM_apply a q.1).symm))
    exact h1.prodMk hdH
  have hdG := ((hΓAll a).1 (lam₀, z) ⟨hlam₀, hz⟩).differentiableAt.hasFDerivAt
  have hFG_id : (fderiv ℂ F p).comp (fderiv ℂ G_a (lam₀, z)) =
      ContinuousLinearMap.id ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) := by
    have h1 := ((hdF.comp (lam₀, z) hdG).congr_of_eventuallyEq hFG).unique
      (ContinuousLinearMap.id ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ))).hasFDerivAt
    rwa [← hdF.fderiv] at h1
  have hDF_inj : Function.Injective (fderiv ℂ F p).toLinearMap := by
    have hSurj : Function.Surjective (fderiv ℂ F p).toLinearMap := by
      intro y
      refine ⟨fderiv ℂ G_a (lam₀, z) y, ?_⟩
      exact congrArg (fun L : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => L y) hFG_id
    have hfin : Module.finrank ℂ (Point × ℂ) = Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) := by
      simp [Module.finrank_prod, Fintype.card_prod]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hSurj
  have hFK : fderiv ℂ F p K = (alphaFree a K.1, 0) := by
    rw [hdF.fderiv]
    apply Prod.ext
    · change dAlphaFreeCLM a K.1 = alphaFree a K.1; exact dAlphaFreeCLM_apply a K.1
    · exact hKerK
  have hFE : fderiv ℂ F p (alphaFree a K.1 0 • alphaFieldNorm h E a 0 p +
      alphaFree a K.1 1 • alphaFieldNorm h E a 1 p) = (alphaFree a K.1, 0) := by
    have hsp := (hΓAll a).2.2.1 z hz lam₀ hlam₀
    have hFl := hFields a p hsp.1 (ball_subset_ball (by norm_num) hsp.2.1)
    rw [hdF.fderiv]
    apply Prod.ext
    · change dAlphaFreeCLM a (alphaFree a K.1 0 • (alphaFieldNorm h E a 0 p).1 +
        alphaFree a K.1 1 • (alphaFieldNorm h E a 1 p).1) = alphaFree a K.1
      rw [map_add, map_smul, map_smul, dAlphaFreeCLM_apply, dAlphaFreeCLM_apply,
        (hFl.2.1 0).2.1, (hFl.2.1 1).2.1]
      ext i; rcases d_fin2_eq i with rfl | rfl <;> simp
    · change fderiv ℂ (H a) p (alphaFree a K.1 0 • alphaFieldNorm h E a 0 p +
        alphaFree a K.1 1 • alphaFieldNorm h E a 1 p) = 0
      rw [map_add, map_smul, map_smul, (hHSpec a).2.2.1 p hpH 0, (hHSpec a).2.2.1 p hpH 1]
      simp
  exact hDF_inj (hFK.trans hFE.symm)

private def dTauForm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ∑ j : Fin 3, alphaThetaForm h E a (alphaSection a z) (alphaSectionVec a j) • dProj3 j

private def dAKForm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) : ℂ :=
  alphaThreeForm h E a (alphaSection a z)
    (alphaSectionVec a 0) (alphaSectionVec a 1) (alphaSectionVec a 2)

private theorem d_tau_descent
    (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hR₀ρ : R₀ ≤ ρ)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hCurvQ : ∀ x ∈ ball (0 : Point) ρ, ∀ (a : Bool) (ζ : ℂ) (C : SpinIndex) (v : Point),
      alphaSpinQuad (primedCurvature h E x (alphaSpaceVec E a C (x, ζ)) v) a ζ = 0)
    (hFields : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
        alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
        alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTF : ∀ a, (∀ z ∈ U a, dTFactor h E Γ a 0 z = 1 ∧
        ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), dTFactor h E Γ a lam z ≠ 0) ∧
      ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        HasFDerivAt (fun mu : Fin 2 → ℂ => dTFactor h E Γ a mu z)
          ((-dTFactor h E Γ a lam z) •
            (alphaRelConn h E a 0 (Γ a lam z) • dProj2 0 +
             alphaRelConn h E a 1 (Γ a lam z) • dProj2 1)) lam)
    (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
    (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (W : Point × ℂ) :
    dTFactor h E Γ a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
      dTauForm h E a z (fderiv ℂ (H a) (Γ a lam₀ z) W) := by
  have ⟨hr_pos, _, hAtlas, _, _, _, _, hΓAll, _, _, _, _, _, _⟩ := hQuot
  let G_a : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ a q.1 q.2
  have hBasis (j : Fin 3) :
      dTFactor h E Γ a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z)
        (fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single j 1)) =
      alphaThetaForm h E a (alphaSection a z) (alphaSectionVec a j) := by
    let F : (Fin 2 → ℂ) → ℂ := fun mu =>
      dTFactor h E Γ a mu z ^ 2 * alphaThetaForm h E a (Γ a mu z)
        (fderiv ℂ (fun z' => Γ a mu z') z (Pi.single j 1))
    have hF0 : F 0 = alphaThetaForm h E a (alphaSection a z) (alphaSectionVec a j) := by
      dsimp only [F]
      rw [((hTF a).1 z hz).1, one_pow, one_mul, ((hΓAll a).2.1 z hz).1]
      have hEq0 : (fun z' => Γ a 0 z') =ᶠ[𝓝 z] (fun z' => dAlphaSectionCLM a z') := by
        filter_upwards [(hAtlas.1 a).mem_nhds hz] with z' hz'
        rw [((hΓAll a).2.1 z' hz').1, dAlphaSectionCLM_apply]
      have hfd0 : fderiv ℂ (fun z' => Γ a 0 z') z = dAlphaSectionCLM a := by
        simpa only [ContinuousLinearMap.fderiv] using (hEq0.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [hfd0, d_alphaSectionVec_eq]
    have hFdiff_zero (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
        HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) mu := by
      have hsp := (hΓAll a).2.2.1 z hz mu hmu
      have hpρ : (Γ a mu z).1 ∈ ball (0 : Point) ρ := ball_subset_ball hR₀ρ hsp.1
      have hp4 : (Γ a mu z).2 ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hsp.2.1
      have hFl := hFields a (Γ a mu z) hsp.1 hp4
      have hΓD : DifferentiableAt ℂ (fun nu => Γ a nu z) mu :=
        ((hΓAll a).1 (mu, z) ⟨hmu, hz⟩).differentiableAt.comp (g := G_a) mu
          ((ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).differentiableAt.prodMk (differentiableAt_const z))
      have hWdiff : DifferentiableAt ℂ (fun nu => fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)) mu := by
        have hEqW : (fun nu => fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)) =ᶠ[𝓝 mu]
            (fun nu => fderiv ℂ G_a (nu, z) (0, Pi.single j 1)) := by
          filter_upwards [isOpen_ball.mem_nhds hmu] with nu hnu
          have hslice := d_slice_fderiv_snd G_a nu z ((hΓAll a).1 (nu, z) ⟨hnu, hz⟩).differentiableAt
          have hv := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single j 1)) hslice.fderiv
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.id_apply] using hv
        have hDFG : DifferentiableAt ℂ (fun nu => fderiv ℂ G_a (nu, z)) mu :=
          ((hΓAll a).1.fderiv (mu, z) ⟨hmu, hz⟩).differentiableAt.comp (g := fderiv ℂ G_a) mu
            ((ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).differentiableAt.prodMk (differentiableAt_const z))
        have hDG : DifferentiableAt ℂ (fun nu => fderiv ℂ G_a (nu, z) (0, Pi.single j 1)) mu :=
          hDFG.clm_apply (differentiableAt_const ((0 : Fin 2 → ℂ), Pi.single j 1))
        exact hDG.congr_of_eventuallyEq hEqW
      have hTFdiff : DifferentiableAt ℂ (fun nu => dTFactor h E Γ a nu z ^ 2) mu := by
        have hd1 := ((hTF a).2 z hz mu hmu).differentiableAt
        simpa only [pow_two] using hd1.fun_mul hd1
      have hThetaDiff : DifferentiableAt ℂ (fun nu => alphaThetaForm h E a (Γ a nu z)
          (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1))) mu := by
        have hf : (fun nu => alphaThetaForm h E a (Γ a nu z)
            (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1))) =
            fun nu => (if a then (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)).2
                else -(fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)).2) +
              ∑ n : Index, (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)).1 n *
                alphaSpinQuad (primedSpinConn h E (Γ a nu z).1 n) a (Γ a nu z).2 := by
          funext nu; unfold alphaThetaForm primedSpinConnDir
          rw [d_alphaSpinQuad_sum]; congr 1; apply Finset.sum_congr rfl; intro n _; rw [d_alphaSpinQuad_smul]
        rw [hf]
        have hSnd : DifferentiableAt ℂ (fun nu => if a then (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)).2
            else -(fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)).2) mu := by
          cases a
          · exact hWdiff.snd.neg
          · exact hWdiff.snd
        refine hSnd.add (DifferentiableAt.fun_sum (fun n _ => ?_))
        have hQn : DifferentiableAt ℂ (fun nu => alphaSpinQuad (primedSpinConn h E (Γ a nu z).1 n) a (Γ a nu z).2) mu :=
          (d_differentiableAt_alphaSpinQuad_primed h E a (Γ a mu z) n (hFrameAn _ hpρ n).1).comp
            (g := fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2) mu hΓD
        exact (differentiableAt_pi.mp hWdiff.fst n).fun_mul hQn
      have hFdiff : DifferentiableAt ℂ F mu := hTFdiff.fun_mul hThetaDiff
      have hDir0 (A : SpinIndex) : fderiv ℂ F mu (Pi.single A 1) = 0 := by
        have hline : HasDerivAt (fun t : ℂ => mu + t • Pi.single A 1) ((1 : ℂ) • Pi.single A 1) 0 :=
          ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single A 1)).const_add mu
        rw [one_smul] at hline
        have hFD0 : HasFDerivAt F (fderiv ℂ F mu) (mu + (0 : ℂ) • Pi.single A 1) := by
          simpa only [zero_smul, add_zero] using hFdiff.hasFDerivAt
        have hFD1 := hFD0.comp_hasDerivAt (0 : ℂ) hline
        have hTFd : HasDerivAt (fun t : ℂ => dTFactor h E Γ a (mu + t • Pi.single A 1) z ^ 2)
            (-2 * alphaRelConn h E a A (Γ a mu z) * dTFactor h E Γ a mu z ^ 2) 0 := by
          have hT0 : HasFDerivAt (fun nu : Fin 2 → ℂ => dTFactor h E Γ a nu z)
              ((-dTFactor h E Γ a mu z) •
                (alphaRelConn h E a 0 (Γ a mu z) • dProj2 0 +
                 alphaRelConn h E a 1 (Γ a mu z) • dProj2 1))
              (mu + (0 : ℂ) • Pi.single A 1) := by
            simpa only [zero_smul, add_zero] using (hTF a).2 z hz mu hmu
          have h1 := hT0.comp_hasDerivAt (0 : ℂ) hline
          have h2 := h1.pow 2
          apply h2.congr_deriv
          rcases d_fin2_eq A with rfl | rfl <;>
            simp [smul_apply, add_apply, ContinuousLinearMap.proj_apply] <;> ring
        have hγD : HasDerivAt (fun t : ℂ => Γ a (mu + t • Pi.single A 1) z)
            (alphaFieldNorm h E a A (Γ a mu z)) 0 := by
          have hG0 : HasFDerivAt (fun nu : Fin 2 → ℂ => Γ a nu z)
              ((dProj2 0).smulRight (alphaFieldNorm h E a 0 (Γ a mu z)) +
                (dProj2 1).smulRight (alphaFieldNorm h E a 1 (Γ a mu z)))
              (mu + (0 : ℂ) • Pi.single A 1) := by
            simpa only [zero_smul, add_zero] using hsp.2.2.2
          have hc := hG0.comp_hasDerivAt (0 : ℂ) hline
          apply hc.congr_deriv
          rcases d_fin2_eq A with rfl | rfl <;>
            simp [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
        have hWD := d_gamma_variational h E r U Γ a (hAtlas.1 a) (hΓAll a).1
          (fun w hw nu hnu => ((hΓAll a).2.2.1 w hw nu hnu).2.2.2) z hz mu hmu A
          (hFl.2.1 A).1.differentiableAt (Pi.single j 1)
        have hHorizNear : ∀ᶠ q in 𝓝 (Γ a mu z), alphaThetaForm h E a q (alphaFieldNorm h E a A q) = 0 := by
          filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hsp.1, hp4⟩] with q hq
          exact ((hFields a q hq.1 hq.2).2.1 A).2.2
        have hUspan : ∃ c₀ c₁ : ℂ, (alphaFieldNorm h E a A (Γ a mu z)).1 =
            c₀ • alphaSpaceVec E a 0 (Γ a mu z) + c₁ • alphaSpaceVec E a 1 (Γ a mu z) :=
          ⟨(alphaFreeMinor E a (Γ a mu z))⁻¹ 0 A, (alphaFreeMinor E a (Γ a mu z))⁻¹ 1 A, by
            simp [alphaFieldNorm, alphaField, alphaHorizLift, Fin.sum_univ_two]⟩
        have hThD := d_theta_deriv_along_E h ρ E a hFrameAn
          (fun x hx ζ C v => hCurvQ x hx a ζ C v) (alphaFieldNorm h E a A)
          (Γ a mu z) hpρ (hFl.2.1 A).1 hHorizNear hUspan
          (fun t => Γ a (mu + t • Pi.single A 1) z)
          (fun t => fderiv ℂ (fun z' => Γ a (mu + t • Pi.single A 1) z') z (Pi.single j 1))
          (by simp) hγD (by simpa only [zero_smul, add_zero] using hWD)
        have hFD2 := hTFd.fun_mul hThD
        have heq := hFD1.unique hFD2
        simp only [zero_smul, add_zero] at heq
        change fderiv ℂ F mu (Pi.single A 1) = _ at heq
        rw [heq]; unfold alphaRelConn; ring
      have hfd0 : fderiv ℂ F mu = 0 := by
        apply ContinuousLinearMap.ext; intro v
        have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
          ext i; rcases d_fin2_eq i with rfl | rfl <;> simp
        rw [hv, map_add, map_smul, map_smul, hDir0 0, hDir0 1]; simp
      simpa only [hfd0] using hFdiff.hasFDerivAt
    have hConst := (convex_ball (0 : Fin 2 → ℂ) (2 * r)).is_const_of_fderivWithin_eq_zero
      (fun mu hmu => ((hFdiff_zero mu hmu).differentiableAt.differentiableWithinAt).restrictScalars ℝ)
      (fun mu hmu => by
        have hfd := (hFdiff_zero mu hmu).restrictScalars ℝ
        rw [hfd.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hmu)]; rfl)
      hlam₀ (mem_ball_self (by linarith))
    exact hConst.trans hF0
  let p := Γ a lam₀ z
  let v := fderiv ℂ (H a) p W
  let K := W - fderiv ℂ (fun z' => Γ a lam₀ z') z v
  have hK := d_decomp_W h E R₀ r U O φ Ψ H Γ ℓ hFields hQuot a z hz lam₀ hlam₀ W
  have hsp := (hΓAll a).2.2.1 z hz lam₀ hlam₀
  have hFl := hFields a p hsp.1 (ball_subset_ball (by norm_num) hsp.2.1)
  have hThetaK : alphaThetaForm h E a p K = 0 := by
    dsimp only [K, v]
    rw [hK, d_alphaThetaForm_add, d_alphaThetaForm_smul, d_alphaThetaForm_smul,
      (hFl.2.1 0).2.2, (hFl.2.1 1).2.2]; ring
  have hW_eq : W = fderiv ℂ (fun z' => Γ a lam₀ z') z v + K := by dsimp only [K, v]; abel
  have hv_eq : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hThetaW : alphaThetaForm h E a p W =
      ∑ j : Fin 3, v j * alphaThetaForm h E a p (fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single j 1)) := by
    rw [hW_eq, d_alphaThetaForm_add, hThetaK, add_zero]
    conv_lhs => rw [hv_eq, map_sum, Fin.sum_univ_three]
    rw [Fin.sum_univ_three, d_alphaThetaForm_add, d_alphaThetaForm_add]
    simp only [map_smul, d_alphaThetaForm_smul]
  rw [hThetaW, Finset.mul_sum]
  simp only [dTauForm, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [← hBasis j]; ring

private theorem d_ak_descent
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) (hRad : IsRadialFrameOn h ρ E)
    (hR₀ρ : R₀ ≤ ρ)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hBrSpan : ∀ x ∈ ball (0 : Point) ρ, ∀ (c : Bool) (ζ : ℂ),
      ∃ c₀ c₁ : ℂ,
        VectorField.lieBracket ℂ (alphaField h E c 0) (alphaField h E c 1) (x, ζ) =
          c₀ • alphaField h E c 0 (x, ζ) + c₁ • alphaField h E c 1 (x, ζ))
    (hFields : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
        alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
        alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTF : ∀ a, (∀ z ∈ U a, dTFactor h E Γ a 0 z = 1 ∧
        ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), dTFactor h E Γ a lam z ≠ 0) ∧
      ∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        HasFDerivAt (fun mu : Fin 2 → ℂ => dTFactor h E Γ a mu z)
          ((-dTFactor h E Γ a lam z) •
            (alphaRelConn h E a 0 (Γ a lam z) • dProj2 0 +
             alphaRelConn h E a 1 (Γ a lam z) • dProj2 1)) lam)
    (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
    (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (W₀ W₁ W₂ : Point × ℂ) :
    dTFactor h E Γ a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
      dAKForm h E a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
        fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det := by
  have ⟨hr_pos, _, hAtlas, _, _, _, _, hΓAll, _, _, _, _, _, _⟩ := hQuot
  let G_a : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ a q.1 q.2
  have hBasis :
      dTFactor h E Γ a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z)
        (fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single 0 1))
        (fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single 1 1))
        (fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single 2 1)) = dAKForm h E a z := by
    let F : (Fin 2 → ℂ) → ℂ := fun mu =>
      dTFactor h E Γ a mu z ^ 4 * alphaThreeForm h E a (Γ a mu z)
        (fderiv ℂ (fun z' => Γ a mu z') z (Pi.single 0 1))
        (fderiv ℂ (fun z' => Γ a mu z') z (Pi.single 1 1))
        (fderiv ℂ (fun z' => Γ a mu z') z (Pi.single 2 1))
    have hF0 : F 0 = dAKForm h E a z := by
      dsimp only [F, dAKForm]
      rw [((hTF a).1 z hz).1, one_pow, one_mul, ((hΓAll a).2.1 z hz).1]
      have hEq0 : (fun z' => Γ a 0 z') =ᶠ[𝓝 z] (fun z' => dAlphaSectionCLM a z') := by
        filter_upwards [(hAtlas.1 a).mem_nhds hz] with z' hz'
        rw [((hΓAll a).2.1 z' hz').1, dAlphaSectionCLM_apply]
      have hfd0 : fderiv ℂ (fun z' => Γ a 0 z') z = dAlphaSectionCLM a := by
        simpa only [ContinuousLinearMap.fderiv] using (hEq0.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [hfd0, d_alphaSectionVec_eq, d_alphaSectionVec_eq, d_alphaSectionVec_eq]
    have hFdiff_zero (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) (2 * r)) :
        HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) mu := by
      have hsp := (hΓAll a).2.2.1 z hz mu hmu
      have hpρ : (Γ a mu z).1 ∈ ball (0 : Point) ρ := ball_subset_ball hR₀ρ hsp.1
      have hΓD : DifferentiableAt ℂ (fun nu => Γ a nu z) mu :=
        ((hΓAll a).1 (mu, z) ⟨hmu, hz⟩).differentiableAt.comp (g := G_a) mu
          ((ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).differentiableAt.prodMk (differentiableAt_const z))
      have hWdiff (j : Fin 3) : DifferentiableAt ℂ (fun nu => fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)) mu := by
        have hEqW : (fun nu => fderiv ℂ (fun z' => Γ a nu z') z (Pi.single j 1)) =ᶠ[𝓝 mu]
            (fun nu => fderiv ℂ G_a (nu, z) (0, Pi.single j 1)) := by
          filter_upwards [isOpen_ball.mem_nhds hmu] with nu hnu
          have hslice := d_slice_fderiv_snd G_a nu z ((hΓAll a).1 (nu, z) ⟨hnu, hz⟩).differentiableAt
          have hv := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ => L (Pi.single j 1)) hslice.fderiv
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.id_apply] using hv
        have hDFG : DifferentiableAt ℂ (fun nu => fderiv ℂ G_a (nu, z)) mu :=
          ((hΓAll a).1.fderiv (mu, z) ⟨hmu, hz⟩).differentiableAt.comp (g := fderiv ℂ G_a) mu
            ((ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).differentiableAt.prodMk (differentiableAt_const z))
        have hDG : DifferentiableAt ℂ (fun nu => fderiv ℂ G_a (nu, z) (0, Pi.single j 1)) mu :=
          hDFG.clm_apply (differentiableAt_const ((0 : Fin 2 → ℂ), Pi.single j 1))
        exact hDG.congr_of_eventuallyEq hEqW
      have hEdiff (i j : Index) : DifferentiableAt ℂ (fun nu => E (Γ a nu z).1 i j) mu :=
        ((hRad.2 (Γ a mu z).1 hpρ).1 i j).differentiableAt.comp (g := fun y => E y i j) mu hΓD.fst
      have hdetE : (E (Γ a mu z).1).det ≠ 0 :=
        d_frame_det_ne_zero h E _ (hRad.2 (Γ a mu z).1 hpρ).2.1
      have hDetEInvDiff : DifferentiableAt ℂ (fun nu => ((E (Γ a nu z).1)⁻¹).det) mu :=
        d_differentiableAt_det_inv (fun nu => E (Γ a nu z).1) mu hdetE hEdiff
      have hLdiff (C : SpinIndex) : DifferentiableAt ℂ (fun nu => alphaField h E a C (Γ a nu z)) mu :=
        (d_differentiableAt_alphaField h E a C (Γ a mu z) (hRad.2 _ hpρ).1
          (fun n => (hFrameAn _ hpρ n).1)).comp (g := alphaField h E a C) mu hΓD
      have hDet5Diff : DifferentiableAt ℂ (fun nu =>
          (Matrix.of ![alphaVec5 (alphaField h E a 0 (Γ a nu z)),
            alphaVec5 (alphaField h E a 1 (Γ a nu z)),
            alphaVec5 (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single 0 1)),
            alphaVec5 (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single 1 1)),
            alphaVec5 (fderiv ℂ (fun z' => Γ a nu z') z (Pi.single 2 1))]).det) mu := by
        refine d_differentiableAt_det _ mu (fun i j => ?_)
        have hcomp (f : (Fin 2 → ℂ) → Point × ℂ) (hf : DifferentiableAt ℂ f mu) :
            DifferentiableAt ℂ (fun nu => alphaVec5 (f nu) j) mu :=
          ((((dProj5 j).comp dAlphaVec5CLM).differentiableAt).comp mu hf).congr_of_eventuallyEq
            (Eventually.of_forall (fun nu => by simp [dAlphaVec5CLM_apply]))
        fin_cases i
        · exact hcomp _ (hLdiff 0)
        · exact hcomp _ (hLdiff 1)
        · exact hcomp _ (hWdiff 0)
        · exact hcomp _ (hWdiff 1)
        · exact hcomp _ (hWdiff 2)
      have hTF4 : DifferentiableAt ℂ (fun nu => dTFactor h E Γ a nu z ^ 4) mu := by
        have hd1 := ((hTF a).2 z hz mu hmu).differentiableAt
        have hd2 : DifferentiableAt ℂ (fun nu => dTFactor h E Γ a nu z * dTFactor h E Γ a nu z) mu :=
          hd1.fun_mul hd1
        simpa only [show ∀ c : ℂ, c ^ 4 = (c * c) * (c * c) from fun c => by ring] using
          hd2.fun_mul hd2
      have hFdiff : DifferentiableAt ℂ F mu :=
        hTF4.fun_mul ((hDetEInvDiff.const_mul _).fun_mul hDet5Diff)
      have hDir0 (A : SpinIndex) : fderiv ℂ F mu (Pi.single A 1) = 0 := by
        have hline : HasDerivAt (fun t : ℂ => mu + t • Pi.single A 1) ((1 : ℂ) • Pi.single A 1) 0 :=
          ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single A 1)).const_add mu
        rw [one_smul] at hline
        have hFD0 : HasFDerivAt F (fderiv ℂ F mu) (mu + (0 : ℂ) • Pi.single A 1) := by
          simpa only [zero_smul, add_zero] using hFdiff.hasFDerivAt
        have hFD1 := hFD0.comp_hasDerivAt (0 : ℂ) hline
        have hTFd : HasDerivAt (fun t : ℂ => dTFactor h E Γ a (mu + t • Pi.single A 1) z ^ 4)
            (-4 * alphaRelConn h E a A (Γ a mu z) * dTFactor h E Γ a mu z ^ 4) 0 := by
          have hT0 : HasFDerivAt (fun nu : Fin 2 → ℂ => dTFactor h E Γ a nu z)
              ((-dTFactor h E Γ a mu z) •
                (alphaRelConn h E a 0 (Γ a mu z) • dProj2 0 +
                 alphaRelConn h E a 1 (Γ a mu z) • dProj2 1))
              (mu + (0 : ℂ) • Pi.single A 1) := by
            simpa only [zero_smul, add_zero] using (hTF a).2 z hz mu hmu
          have h1 := hT0.comp_hasDerivAt (0 : ℂ) hline
          have h2 := h1.pow 4
          apply h2.congr_deriv
          rcases d_fin2_eq A with rfl | rfl <;>
            simp [smul_apply, add_apply, ContinuousLinearMap.proj_apply] <;> ring
        have h3D := d_threeForm_deriv_along_E Λ h ρ E R₀ r U Γ a (hAtlas.1 a) hR₀ρ hNorm hRad
          hFrameAn hBrSpan
          (fun q hq1 hq2 => ⟨(hFields a q hq1 hq2).1, fun B => ((hFields a q hq1 hq2).2.1 B).1⟩)
          (hΓAll a).1
          (fun w hw nu hnu => ⟨((hΓAll a).2.2.1 w hw nu hnu).1,
            ((hΓAll a).2.2.1 w hw nu hnu).2.1, ((hΓAll a).2.2.1 w hw nu hnu).2.2.2⟩)
          z hz mu hmu A
        have hFD2 := hTFd.fun_mul h3D
        have heq := hFD1.unique hFD2
        simp only [zero_smul, add_zero] at heq
        change fderiv ℂ F mu (Pi.single A 1) = _ at heq
        rw [heq]; ring
      have hfd0 : fderiv ℂ F mu = 0 := by
        apply ContinuousLinearMap.ext; intro v
        have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
          ext i; rcases d_fin2_eq i with rfl | rfl <;> simp
        rw [hv, map_add, map_smul, map_smul, hDir0 0, hDir0 1]; simp
      simpa only [hfd0] using hFdiff.hasFDerivAt
    have hConst := (convex_ball (0 : Fin 2 → ℂ) (2 * r)).is_const_of_fderivWithin_eq_zero
      (fun mu hmu => ((hFdiff_zero mu hmu).differentiableAt.differentiableWithinAt).restrictScalars ℝ)
      (fun mu hmu => by
        have hfd := (hFdiff_zero mu hmu).restrictScalars ℝ
        rw [hfd.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hmu)]; rfl)
      hlam₀ (mem_ball_self (by linarith))
    exact hConst.trans hF0
  let p := Γ a lam₀ z
  let v₀ := fderiv ℂ (H a) p W₀
  let v₁ := fderiv ℂ (H a) p W₁
  let v₂ := fderiv ℂ (H a) p W₂
  let B : Fin 3 → Point × ℂ := fun j => fderiv ℂ (fun z' => Γ a lam₀ z') z (Pi.single j 1)
  have hWspan (W : Point × ℂ) :
      ∃ c₀ c₁ : ℂ,
        alphaVec5 W = (∑ j : Fin 3, (fderiv ℂ (H a) p W j) • alphaVec5 (B j)) +
          c₀ • alphaVec5 (alphaField h E a 0 p) + c₁ • alphaVec5 (alphaField h E a 1 p) := by
    have hK := d_decomp_W h E R₀ r U O φ Ψ H Γ ℓ hFields hQuot a z hz lam₀ hlam₀ W
    let K := W - fderiv ℂ (fun z' => Γ a lam₀ z') z (fderiv ℂ (H a) p W)
    have hEspan (A : SpinIndex) : alphaFieldNorm h E a A p =
        ((alphaFreeMinor E a p)⁻¹ 0 A) • alphaField h E a 0 p +
        ((alphaFreeMinor E a p)⁻¹ 1 A) • alphaField h E a 1 p := by
      simp [alphaFieldNorm, Fin.sum_univ_two]
    let c₀ := alphaFree a K.1 0 * (alphaFreeMinor E a p)⁻¹ 0 0 +
      alphaFree a K.1 1 * (alphaFreeMinor E a p)⁻¹ 0 1
    let c₁ := alphaFree a K.1 0 * (alphaFreeMinor E a p)⁻¹ 1 0 +
      alphaFree a K.1 1 * (alphaFreeMinor E a p)⁻¹ 1 1
    refine ⟨c₀, c₁, ?_⟩
    have hK' : K = c₀ • alphaField h E a 0 p + c₁ • alphaField h E a 1 p := by
      refine hK.trans ?_
      rw [hEspan 0, hEspan 1]
      apply Prod.ext
      · ext m; simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, c₀, c₁]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c₀, c₁]; ring
    have hv_sum : fderiv ℂ (fun z' => Γ a lam₀ z') z (fderiv ℂ (H a) p W) =
        ∑ j : Fin 3, (fderiv ℂ (H a) p W j) • B j := by
      have hv : fderiv ℂ (H a) p W = ∑ j : Fin 3, (fderiv ℂ (H a) p W j) • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul]
    have hW_eq : W = (∑ j : Fin 3, (fderiv ℂ (H a) p W j) • B j) +
        c₀ • alphaField h E a 0 p + c₁ • alphaField h E a 1 p := by
      calc W = fderiv ℂ (fun z' => Γ a lam₀ z') z (fderiv ℂ (H a) p W) + K := by dsimp only [K]; abel
        _ = (∑ j : Fin 3, (fderiv ℂ (H a) p W j) • B j) +
              (c₀ • alphaField h E a 0 p + c₁ • alphaField h E a 1 p) := by rw [hv_sum, hK']
        _ = _ := by abel
    conv_lhs => rw [hW_eq, d_vec5_add, d_vec5_add, d_vec5_smul, d_vec5_smul]
    congr 2
    simpa only [dAlphaVec5CLM_apply, map_smul] using
      map_sum dAlphaVec5CLM (fun j : Fin 3 => (fderiv ℂ (H a) p W j) • B j) Finset.univ
  obtain ⟨c₀, c₁, hW₀⟩ := hWspan W₀
  obtain ⟨d₀, d₁, hW₁⟩ := hWspan W₁
  obtain ⟨e₀, e₁, hW₂⟩ := hWspan W₂
  have hdet :
      alphaThreeForm h E a p W₀ W₁ W₂ =
        (Matrix.of ![v₀, v₁, v₂]).det * alphaThreeForm h E a p (B 0) (B 1) (B 2) := by
    unfold alphaThreeForm
    rw [hW₀, hW₁, hW₂, d_det5_add_span_rows, d_det5_linear_rows_3]
    ring
  rw [hdet]
  calc
    dTFactor h E Γ a lam₀ z ^ 4 * ((Matrix.of ![v₀, v₁, v₂]).det * alphaThreeForm h E a p (B 0) (B 1) (B 2))
      = (dTFactor h E Γ a lam₀ z ^ 4 * alphaThreeForm h E a p (B 0) (B 1) (B 2)) * (Matrix.of ![v₀, v₁, v₂]).det := by ring
    _ = dAKForm h E a z * (Matrix.of ![v₀, v₁, v₂]).det := by rw [hBasis]

private theorem d_lam_bundle
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFDiff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hTFNe : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamDiag : ∀ a z, lam a a z = 1)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2)) :
    IsHoloLineBundle U O φ lam := by
  obtain ⟨_, _, hAtlas, _, _, _, ⟨_, _, _, hHSpec⟩, hΓAll, hOverlap, _, _, _, _, _⟩ := hQuot
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    by_cases hab : a = b
    · subst b
      have heq : lam a a = fun _ => (1 : ℂ) := funext (hLamDiag a)
      rw [heq]; exact differentiableOn_const 1
    · have hb : b = !a := d_bool_eq_not_of_ne hab
      subst b
      intro z₀ hz₀O
      obtain ⟨p₀, hp₀r, hp₀2, hp₀ne, _, hp₀H, _⟩ := (hOverlap a z₀ hz₀O).2
      let lam₀ := alphaFree a p₀.1
      have hlam₀B : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
        rw [mem_ball_zero_iff]
        have h1 := (d_norm_alphaFree_le a p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
        linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
      have hΓp₀ : Γ a lam₀ z₀ = p₀ := by rw [← hp₀H]; exact (hHSpec a).2.2.2.1 p₀ hp₀r hp₀2
      have hz₀U : z₀ ∈ U a := (hAtlas.2.1 a (!a)).2 hz₀O
      let G_a : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ a q.1 q.2
      have hcΓ : ContinuousAt (fun z => Γ a lam₀ z) z₀ :=
        ((hΓAll a).1 (lam₀, z₀) ⟨hlam₀B, hz₀U⟩).continuousAt.comp
          (g := G_a) (f := fun z => (lam₀, z)) (continuousAt_const.prodMk continuousAt_id)
      have hNearR : ∀ᶠ z in 𝓝 z₀, ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r :=
        ((d_continuous_toLp2_norm.comp continuous_fst).continuousAt.comp
          (f := fun z => Γ a lam₀ z) hcΓ)
          (isOpen_Iio.mem_nhds (by show ‖(WithLp.toLp 2 (Γ a lam₀ z₀).1 : EuclideanSpace ℂ Index)‖ < r; rw [hΓp₀]; exact hp₀r))
      have hNearEq : lam a (!a) =ᶠ[𝓝 z₀]
          (fun z => tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
            (tFactor a lam₀ z * (Γ a lam₀ z).2)) := by
        filter_upwards [(hAtlas.2.1 a (!a)).1.mem_nhds hz₀O, hNearR] with z hzO hzr
        exact hLamSlice a z hzO lam₀ hlam₀B hzr
      have hdΓ : DifferentiableAt ℂ (fun z => Γ a lam₀ z) z₀ :=
        ((hΓAll a).1 (lam₀, z₀) ⟨hlam₀B, hz₀U⟩).differentiableAt.comp (g := G_a) z₀
          ((differentiableAt_const lam₀).prodMk (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).differentiableAt)
      have hdφ : DifferentiableAt ℂ (φ a (!a)) z₀ :=
        (hAtlas.2.2.2.1 a (!a)).differentiableAt ((hAtlas.2.1 a (!a)).1.mem_nhds hz₀O)
      have hz₀'U : φ a (!a) z₀ ∈ U (!a) := (hAtlas.2.1 (!a) a).2 (hAtlas.2.2.2.2.1 a (!a) hz₀O)
      have hmu₀B : alphaFree (!a) (Γ a lam₀ z₀).1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
        rw [hΓp₀, mem_ball_zero_iff]
        have h1 := (d_norm_alphaFree_le (!a) p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
        linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
      have hdNum : DifferentiableAt ℂ (fun z => tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z)) z₀ := by
        have hdT := d_tFactor_differentiableAt r U tFactor hAtlas.1 hTFDiff (!a)
          (alphaFree (!a) (Γ a lam₀ z₀).1) (φ a (!a) z₀) hmu₀B hz₀'U
        have hdArg : DifferentiableAt ℂ (fun z => (alphaFree (!a) (Γ a lam₀ z).1, φ a (!a) z)) z₀ :=
          ((((dAlphaFreeCLM (!a)).comp (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt.comp z₀
            hdΓ) |>.congr_of_eventuallyEq (Eventually.of_forall (fun z => (dAlphaFreeCLM_apply (!a) (Γ a lam₀ z).1).symm))).prodMk hdφ
        exact hdT.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor (!a) q.1 q.2) z₀ hdArg
      have hdDen : DifferentiableAt ℂ (fun z => tFactor a lam₀ z * (Γ a lam₀ z).2) z₀ := by
        have hdT := d_tFactor_differentiableAt r U tFactor hAtlas.1 hTFDiff a lam₀ z₀ hlam₀B hz₀U
        have hdT1 : DifferentiableAt ℂ (fun z => tFactor a lam₀ z) z₀ :=
          hdT.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2) z₀
            ((differentiableAt_const lam₀).prodMk (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).differentiableAt)
        have hdSnd : DifferentiableAt ℂ (fun z => (Γ a lam₀ z).2) z₀ :=
          (ContinuousLinearMap.snd ℂ Point ℂ).differentiableAt.comp z₀ hdΓ
        exact hdT1.fun_mul hdSnd
      have hDenNe : tFactor a lam₀ z₀ * (Γ a lam₀ z₀).2 ≠ 0 := by
        rw [hΓp₀]; exact mul_ne_zero (hTFNe a z₀ hz₀U lam₀ hlam₀B) hp₀ne
      have hNearEq' : lam a (!a) =ᶠ[𝓝 z₀]
          (fun z => tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) *
            (tFactor a lam₀ z * (Γ a lam₀ z).2)⁻¹) :=
        hNearEq.mono (fun _ hz => hz.trans (div_eq_mul_inv _ _))
      exact ((hdNum.fun_mul (hdDen.inv hDenNe)).congr_of_eventuallyEq hNearEq').differentiableWithinAt
  · intro a z _; exact hLamDiag a z
  · intro i j l z hzij hφjl
    have hzU : z ∈ U i := (hAtlas.2.1 i j).2 hzij
    by_cases hij : i = j
    · subst j
      rw [(hAtlas.2.2.1 i).2 z hzU, hLamDiag i z, mul_one]
    · have hj : j = !i := d_bool_eq_not_of_ne hij
      subst j
      by_cases hjl : (!i) = l
      · subst l
        rw [hLamDiag (!i) (φ i (!i) z), one_mul]
      · have hl : l = i := by simpa only [Bool.not_not] using d_bool_eq_not_of_ne hjl
        subst l
        rw [hLamDiag i z]
        obtain ⟨p₀, hp₀r, hp₀2, hp₀ne, hp₀inv, hp₀H, hp₀H'⟩ := (hOverlap i z hzij).2
        let lam₀ := alphaFree i p₀.1
        let mu₀ := alphaFree (!i) p₀.1
        have hlam₀B : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff]
          have h' := (d_norm_alphaFree_le i p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
          linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
        have hmu₀B : mu₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff]
          have h' := (d_norm_alphaFree_le (!i) p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
          linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
        have hΓ1 : Γ i lam₀ z = p₀ := by rw [← hp₀H]; exact (hHSpec i).2.2.2.1 p₀ hp₀r hp₀2
        have hΓ2 : Γ (!i) mu₀ (φ i (!i) z) = alphaChartSwap p₀ := by
          rw [← hp₀H']; exact (hHSpec (!i)).2.2.2.1 (alphaChartSwap p₀) hp₀r hp₀inv
        have hL1 := hLamSlice i z hzij lam₀ hlam₀B (by rw [hΓ1]; exact hp₀r)
        have hL2 := hLamSlice (!i) (φ i (!i) z) (by simpa only [Bool.not_not] using hφjl) mu₀ hmu₀B
          (by rw [hΓ2]; exact hp₀r)
        have hφinv : φ (!i) i (φ i (!i) z) = z := hAtlas.2.2.2.2.2.1 i (!i) z hzij
        rw [hΓ1] at hL1
        simp only [Bool.not_not, hΓ2, alphaChartSwap, hφinv] at hL2
        have htf1 : tFactor i lam₀ z ≠ 0 := hTFNe i z hzU lam₀ hlam₀B
        have htf2 : tFactor (!i) mu₀ (φ i (!i) z) ≠ 0 :=
          hTFNe (!i) (φ i (!i) z) ((hAtlas.2.1 (!i) i).2 (hAtlas.2.2.2.2.1 i (!i) hzij)) mu₀ hmu₀B
        dsimp only [lam₀, mu₀] at htf1 htf2 hL1 hL2
        rw [hL1, hL2]
        field_simp [htf1, htf2, hp₀ne]

private theorem d_tau_diff
    (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hR₀ρ : R₀ ≤ ρ)
    (hFrameAn : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      EtaSkew (frameConnMatrix h E x m))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (a : Bool) : DifferentiableOn ℂ (dTauForm h E a) (U a) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, hrH_R₀, hHSpec⟩, _, _, _, _, _, _, _⟩ := hQuot
  intro z hz
  have hcoeff (j : Fin 3) : DifferentiableAt ℂ
      (fun z' => alphaThetaForm h E a (alphaSection a z') (alphaSectionVec a j)) z := by
    have hsec := (hHSpec a).2.1 z hz
    have hsecρ : (alphaSection a z).1 ∈ ball (0 : Point) ρ :=
      ball_subset_ball (hrH_R₀.trans hR₀ρ) hsec.1
    have hsecDiff : DifferentiableAt ℂ (alphaSection a) z := by
      have h' : alphaSection a = fun z' => dAlphaSectionCLM a z' := funext (fun z' => (dAlphaSectionCLM_apply a z').symm)
      rw [h']; exact (dAlphaSectionCLM a).differentiableAt
    have hf : (fun z' => alphaThetaForm h E a (alphaSection a z') (alphaSectionVec a j)) =
        fun z' => (if a then (alphaSectionVec a j).2 else -(alphaSectionVec a j).2) +
          ∑ n : Index, (alphaSectionVec a j).1 n *
            alphaSpinQuad (primedSpinConn h E (alphaSection a z').1 n) a (alphaSection a z').2 := by
      funext z'; unfold alphaThetaForm primedSpinConnDir
      rw [d_alphaSpinQuad_sum]; congr 1; apply Finset.sum_congr rfl; intro n _; rw [d_alphaSpinQuad_smul]
    rw [hf]
    refine (differentiableAt_const _).add (DifferentiableAt.fun_sum (fun n _ => ?_))
    have hQn : DifferentiableAt ℂ
        (fun z' => alphaSpinQuad (primedSpinConn h E (alphaSection a z').1 n) a (alphaSection a z').2) z :=
      (d_differentiableAt_alphaSpinQuad_primed h E a (alphaSection a z) n (hFrameAn _ hsecρ n).1).comp
        (g := fun q : Point × ℂ => alphaSpinQuad (primedSpinConn h E q.1 n) a q.2) z hsecDiff
    exact hQn.const_mul _
  exact (DifferentiableAt.fun_sum (fun j _ => (hcoeff j).smul_const (dProj3 j))).differentiableWithinAt

private theorem d_tau_trans
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFNe : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamDiag : ∀ a z, lam a a z = 1)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (hTauDescent : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
        τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W))
    (i j : Bool) (y : Fin 3 → ℂ) (hy : y ∈ O i j) (w : Fin 3 → ℂ) :
    τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w := by
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, hΓAll, hOverlap, _, _, _, _, _⟩ := hQuot
  by_cases hij : i = j
  · subst j
    have hyU : y ∈ U i := (hAtlas.2.1 i i).2 hy
    have hφid : φ i i =ᶠ[𝓝 y] id := by
      filter_upwards [(hAtlas.1 i).mem_nhds hyU] with y' hy'
      exact (hAtlas.2.2.1 i).2 y' hy'
    have hfd : fderiv ℂ (φ i i) y = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      simpa only [fderiv_id] using (hφid.fderiv (𝕜 := ℂ)).self_of_nhds
    rw [(hAtlas.2.2.1 i).2 y hyU, hfd, ContinuousLinearMap.id_apply, hLamDiag i y]
    ring
  · have hj : j = !i := d_bool_eq_not_of_ne hij
    subst j
    obtain ⟨p₀, hp₀r, hp₀2, hp₀ne, hp₀inv, hp₀H, hp₀H'⟩ := (hOverlap i y hy).2
    let lam₀ := alphaFree i p₀.1
    let mu₀ := alphaFree (!i) p₀.1
    let G_i : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ i q.1 q.2
    have hlam₀B : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h' := (d_norm_alphaFree_le i p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
      linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
    have hmu₀B : mu₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h' := (d_norm_alphaFree_le (!i) p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
      linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
    have hyU : y ∈ U i := (hAtlas.2.1 i (!i)).2 hy
    have hy'U : φ i (!i) y ∈ U (!i) := (hAtlas.2.1 (!i) i).2 (hAtlas.2.2.2.2.1 i (!i) hy)
    have hΓ1 : Γ i lam₀ y = p₀ := by rw [← hp₀H]; exact (hHSpec i).2.2.2.1 p₀ hp₀r hp₀2
    have hΓ2 : Γ (!i) mu₀ (φ i (!i) y) = alphaChartSwap p₀ := by
      rw [← hp₀H']; exact (hHSpec (!i)).2.2.2.1 (alphaChartSwap p₀) hp₀r hp₀inv
    let W : Point × ℂ := fderiv ℂ (fun z' => Γ i lam₀ z') y w
    have hdΓy : HasFDerivAt (fun z' => Γ i lam₀ z') (fderiv ℂ (fun z' => Γ i lam₀ z') y) y :=
      (((hΓAll i).1 (lam₀, y) ⟨hlam₀B, hyU⟩).differentiableAt.comp (g := G_i) y
        ((differentiableAt_const lam₀).prodMk (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).differentiableAt)).hasFDerivAt
    have hp₀Hdom : p₀ ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr ((d_norm_le_norm_toLp2 p₀.1).trans_lt (hp₀r.trans hr_rH)), hp₀2⟩
    have hp₀swDom : alphaChartSwap p₀ ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr ((d_norm_le_norm_toLp2 p₀.1).trans_lt (hp₀r.trans hr_rH)), hp₀inv⟩
    have hH1W : fderiv ℂ (H i) p₀ W = w := by
      have hEq : id =ᶠ[𝓝 y] (fun z' => H i (Γ i lam₀ z')) := by
        filter_upwards [(hAtlas.1 i).mem_nhds hyU] with z' hz'
        exact ((hHSpec i).2.2.2.2 z' hz' lam₀ hlam₀B).2.2.symm
      have hdH0 : HasFDerivAt (H i) (fderiv ℂ (H i) p₀) (Γ i lam₀ y) := by
        simpa only [hΓ1] using ((hHSpec i).1 p₀ hp₀Hdom).differentiableAt.hasFDerivAt
      have hd := ((hdH0.comp y hdΓy).congr_of_eventuallyEq hEq).unique
        (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).hasFDerivAt
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L w) hd
    have hH2W : fderiv ℂ (H (!i)) (alphaChartSwap p₀) (dSwapDerivCLM p₀.2 W) =
        fderiv ℂ (φ i (!i)) y w := by
      have hNearR : ∀ᶠ z' in 𝓝 y, ‖(WithLp.toLp 2 (Γ i lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r :=
        ((d_continuous_toLp2_norm.comp continuous_fst).continuousAt.comp
          (f := fun z' => Γ i lam₀ z') hdΓy.continuousAt)
          (isOpen_Iio.mem_nhds (by show ‖(WithLp.toLp 2 (Γ i lam₀ y).1 : EuclideanSpace ℂ Index)‖ < r; rw [hΓ1]; exact hp₀r))
      have hEq : (φ i (!i)) =ᶠ[𝓝 y] (fun z' => H (!i) (alphaChartSwap (Γ i lam₀ z'))) := by
        filter_upwards [(hAtlas.2.1 i (!i)).1.mem_nhds hy, hNearR] with z' hz' hzr
        exact ((hOverlap i z' hz').1 lam₀ hlam₀B hzr).2.2.symm
      have hdSw0 : HasFDerivAt alphaChartSwap (dSwapDerivCLM p₀.2) (Γ i lam₀ y) := by
        simpa only [hΓ1] using d_hasFDerivAt_alphaChartSwap p₀ hp₀ne
      have hdH20 : HasFDerivAt (H (!i)) (fderiv ℂ (H (!i)) (alphaChartSwap p₀)) (alphaChartSwap (Γ i lam₀ y)) := by
        simpa only [hΓ1] using ((hHSpec (!i)).1 (alphaChartSwap p₀) hp₀swDom).differentiableAt.hasFDerivAt
      have hdL := hdH20.comp y (hdSw0.comp y hdΓy)
      have hdR := ((hAtlas.2.2.2.1 i (!i)).differentiableAt ((hAtlas.2.1 i (!i)).1.mem_nhds hy)).hasFDerivAt
      have heq := (hdL.congr_of_eventuallyEq hEq).unique hdR
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L w) heq
    have hD1 := hTauDescent i y hyU lam₀ hlam₀B W
    have hD2 := hTauDescent (!i) (φ i (!i) y) hy'U mu₀ hmu₀B (dSwapDerivCLM p₀.2 W)
    rw [hΓ1, hH1W] at hD1
    rw [hΓ2, hH2W, d_alphaThetaForm_swap h E i p₀ W hp₀ne] at hD2
    have hL := hLamSlice i y hy lam₀ hlam₀B (by rw [hΓ1]; exact hp₀r)
    rw [hΓ1] at hL
    have htf1 : tFactor i lam₀ y ≠ 0 := hTFNe i y hyU lam₀ hlam₀B
    dsimp only [lam₀, mu₀] at htf1 hD1 hD2 hL
    rw [← hD2, ← hD1, hL]
    field_simp [htf1, hp₀ne]

private theorem d_ak_formula (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) :
    dAKForm h E a z = (if a then (1 : ℂ) else -1) * ((E (alphaSection a z).1)⁻¹).det *
      (alphaFreeMinor E a (alphaSection a z)).det := by
  unfold dAKForm alphaThreeForm
  cases a
  · have h0 : alphaVec5 (alphaSectionVec false 0) = ![1, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec false 1) = ![0, 0, 1, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec false 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv1 (w : Point × ℂ) : alphaVec5 w 1 = w.1 (0, 1) := rfl
    have hv3 (w : Point × ℂ) : alphaVec5 w 3 = w.1 (1, 1) := rfl
    rw [h0, h1, h2, d_det5_section_false, Matrix.det_fin_two]
    simp only [hv1, hv3, alphaFreeMinor, alphaFree, alphaV, alphaField, alphaHorizLift,
      Bool.false_eq_true, ↓reduceIte]
    ring
  · have h0 : alphaVec5 (alphaSectionVec true 0) = ![0, 1, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec true 1) = ![0, 0, 0, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec true 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv0 (w : Point × ℂ) : alphaVec5 w 0 = w.1 (0, 0) := rfl
    have hv2 (w : Point × ℂ) : alphaVec5 w 2 = w.1 (1, 0) := rfl
    rw [h0, h1, h2, d_det5_section_true, Matrix.det_fin_two]
    simp only [hv0, hv2, alphaFreeMinor, alphaFree, alphaU, alphaField, alphaHorizLift,
      ↓reduceIte]
    ring

private theorem d_ak_diff_ne
    (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hRad : IsRadialFrameOn h ρ E) (hR₀ρ : R₀ ≤ ρ)
    (hFields : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
        alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
        alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (a : Bool) : DifferentiableOn ℂ (dAKForm h E a) (U a) ∧ ∀ y ∈ U a, dAKForm h E a y ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, hrH_R₀, hHSpec⟩, _, _, _, _, _, _, _⟩ := hQuot
  constructor
  · intro z hz
    have hsec := (hHSpec a).2.1 z hz
    have hsecρ : (alphaSection a z).1 ∈ ball (0 : Point) ρ :=
      ball_subset_ball (hrH_R₀.trans hR₀ρ) hsec.1
    have hO : (E (alphaSection a z).1)ᵀ * h (alphaSection a z).1 * E (alphaSection a z).1 = metric :=
      (hRad.2 (alphaSection a z).1 hsecρ).2.1
    have hdetE : (E (alphaSection a z).1).det ≠ 0 := d_frame_det_ne_zero h E _ hO
    have hsecDiff : DifferentiableAt ℂ (alphaSection a) z := by
      have h' : alphaSection a = fun z' => dAlphaSectionCLM a z' := funext (fun z' => (dAlphaSectionCLM_apply a z').symm)
      rw [h']; exact (dAlphaSectionCLM a).differentiableAt
    have hEdiff (i j : Index) : DifferentiableAt ℂ (fun z' => E (alphaSection a z').1 i j) z :=
      ((hRad.2 (alphaSection a z).1 hsecρ).1 i j).differentiableAt.comp
        (g := fun y => E y i j) z hsecDiff.fst
    have hDetEInvDiff : DifferentiableAt ℂ (fun z' => ((E (alphaSection a z').1)⁻¹).det) z :=
      d_differentiableAt_det_inv (fun z' => E (alphaSection a z').1) z hdetE hEdiff
    have hMinDiff (B C : SpinIndex) : DifferentiableAt ℂ
        (fun z' => alphaFreeMinor E a (alphaSection a z') B C) z := by
      have hf : (fun z' => alphaFreeMinor E a (alphaSection a z') B C) = fun z' =>
          ∑ A' : SpinIndex, alphaPiUp a (alphaSection a z').2 A' *
            E (alphaSection a z').1 (if a then (B, 0) else (B, 1)) (C, A') := by
        funext z'; unfold alphaFreeMinor alphaFree alphaU alphaV
        rw [d_alphaSpaceVec_as_sum]
        cases a
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      rw [hf]
      exact DifferentiableAt.fun_sum (fun A' _ =>
        ((d_alphaPiUp_deriv_zeta a (alphaSection a z).2 A').differentiableAt.comp
          (g := fun ζ => alphaPiUp a ζ A') z hsecDiff.snd).fun_mul (hEdiff _ _))
    have hDetMinDiff : DifferentiableAt ℂ (fun z' => (alphaFreeMinor E a (alphaSection a z')).det) z :=
      d_differentiableAt_det (fun z' => alphaFreeMinor E a (alphaSection a z')) z hMinDiff
    have hEq : dAKForm h E a = fun z' => (if a then (1 : ℂ) else -1) *
        ((E (alphaSection a z').1)⁻¹).det * (alphaFreeMinor E a (alphaSection a z')).det :=
      funext (d_ak_formula h E a)
    rw [hEq]
    exact ((hDetEInvDiff.const_mul _).fun_mul hDetMinDiff).differentiableWithinAt
  · intro z hz
    rw [d_ak_formula h E a z]
    have hsec := (hHSpec a).2.1 z hz
    have hsecR : (alphaSection a z).1 ∈ ball (0 : Point) R₀ := ball_subset_ball hrH_R₀ hsec.1
    have hsecρ : (alphaSection a z).1 ∈ ball (0 : Point) ρ := ball_subset_ball hR₀ρ hsecR
    have hdetE : (E (alphaSection a z).1).det ≠ 0 :=
      d_frame_det_ne_zero h E _ (hRad.2 (alphaSection a z).1 hsecρ).2.1
    have hdetInv : ((E (alphaSection a z).1)⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hdetE
    have hdetMin : (alphaFreeMinor E a (alphaSection a z)).det ≠ 0 :=
      (hFields a (alphaSection a z) hsecR (ball_subset_ball (by norm_num) hsec.2)).1
    have hsgn : (if a then (1 : ℂ) else -1) ≠ 0 := by cases a <;> norm_num
    exact mul_ne_zero (mul_ne_zero hsgn hdetInv) hdetMin

private theorem d_ak_trans
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK : Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFNe : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamDiag : ∀ a z, lam a a z = 1)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (hAKDescent : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
      tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
        aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
          fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det)
    (i j : Bool) (y : Fin 3 → ℂ) (hy : y ∈ O i j) :
    aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y := by
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, hΓAll, hOverlap, _, _, _, _, _⟩ := hQuot
  by_cases hij : i = j
  · subst j
    have hyU : y ∈ U i := (hAtlas.2.1 i i).2 hy
    have hφid : φ i i =ᶠ[𝓝 y] id := by
      filter_upwards [(hAtlas.1 i).mem_nhds hyU] with y' hy'
      exact (hAtlas.2.2.1 i).2 y' hy'
    have hfd : fderiv ℂ (φ i i) y = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      simpa only [fderiv_id] using (hφid.fderiv (𝕜 := ℂ)).self_of_nhds
    have hJ : transJac (φ i i) y = 1 := by
      ext r c; unfold transJac; rw [hfd]
      simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    rw [(hAtlas.2.2.1 i).2 y hyU, hJ, Matrix.det_one, hLamDiag i y]
    ring
  · have hj : j = !i := d_bool_eq_not_of_ne hij
    subst j
    obtain ⟨p₀, hp₀r, hp₀2, hp₀ne, hp₀inv, hp₀H, hp₀H'⟩ := (hOverlap i y hy).2
    let lam₀ := alphaFree i p₀.1
    let mu₀ := alphaFree (!i) p₀.1
    let G_i : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ i q.1 q.2
    have hlam₀B : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h' := (d_norm_alphaFree_le i p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
      linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
    have hmu₀B : mu₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h' := (d_norm_alphaFree_le (!i) p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
      linarith [hp₀r, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
    have hyU : y ∈ U i := (hAtlas.2.1 i (!i)).2 hy
    have hy'U : φ i (!i) y ∈ U (!i) := (hAtlas.2.1 (!i) i).2 (hAtlas.2.2.2.2.1 i (!i) hy)
    have hΓ1 : Γ i lam₀ y = p₀ := by rw [← hp₀H]; exact (hHSpec i).2.2.2.1 p₀ hp₀r hp₀2
    have hΓ2 : Γ (!i) mu₀ (φ i (!i) y) = alphaChartSwap p₀ := by
      rw [← hp₀H']; exact (hHSpec (!i)).2.2.2.1 (alphaChartSwap p₀) hp₀r hp₀inv
    have hdΓy : HasFDerivAt (fun z' => Γ i lam₀ z') (fderiv ℂ (fun z' => Γ i lam₀ z') y) y :=
      (((hΓAll i).1 (lam₀, y) ⟨hlam₀B, hyU⟩).differentiableAt.comp (g := G_i) y
        ((differentiableAt_const lam₀).prodMk (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).differentiableAt)).hasFDerivAt
    have hp₀Hdom : p₀ ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr ((d_norm_le_norm_toLp2 p₀.1).trans_lt (hp₀r.trans hr_rH)), hp₀2⟩
    have hp₀swDom : alphaChartSwap p₀ ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr ((d_norm_le_norm_toLp2 p₀.1).trans_lt (hp₀r.trans hr_rH)), hp₀inv⟩
    let W : Fin 3 → Point × ℂ := fun k => fderiv ℂ (fun z' => Γ i lam₀ z') y (Pi.single k 1)
    have hH1W (k : Fin 3) : fderiv ℂ (H i) p₀ (W k) = Pi.single k 1 := by
      have hEq : id =ᶠ[𝓝 y] (fun z' => H i (Γ i lam₀ z')) := by
        filter_upwards [(hAtlas.1 i).mem_nhds hyU] with z' hz'
        exact ((hHSpec i).2.2.2.2 z' hz' lam₀ hlam₀B).2.2.symm
      have hdH0 : HasFDerivAt (H i) (fderiv ℂ (H i) p₀) (Γ i lam₀ y) := by
        simpa only [hΓ1] using ((hHSpec i).1 p₀ hp₀Hdom).differentiableAt.hasFDerivAt
      have hd := ((hdH0.comp y hdΓy).congr_of_eventuallyEq hEq).unique
        (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).hasFDerivAt
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single k 1)) hd
    have hH2W (k : Fin 3) : fderiv ℂ (H (!i)) (alphaChartSwap p₀) (dSwapDerivCLM p₀.2 (W k)) =
        fderiv ℂ (φ i (!i)) y (Pi.single k 1) := by
      have hNearR : ∀ᶠ z' in 𝓝 y, ‖(WithLp.toLp 2 (Γ i lam₀ z').1 : EuclideanSpace ℂ Index)‖ < r :=
        ((d_continuous_toLp2_norm.comp continuous_fst).continuousAt.comp
          (f := fun z' => Γ i lam₀ z') hdΓy.continuousAt)
          (isOpen_Iio.mem_nhds (by show ‖(WithLp.toLp 2 (Γ i lam₀ y).1 : EuclideanSpace ℂ Index)‖ < r; rw [hΓ1]; exact hp₀r))
      have hEq : (φ i (!i)) =ᶠ[𝓝 y] (fun z' => H (!i) (alphaChartSwap (Γ i lam₀ z'))) := by
        filter_upwards [(hAtlas.2.1 i (!i)).1.mem_nhds hy, hNearR] with z' hz' hzr
        exact ((hOverlap i z' hz').1 lam₀ hlam₀B hzr).2.2.symm
      have hdSw0 : HasFDerivAt alphaChartSwap (dSwapDerivCLM p₀.2) (Γ i lam₀ y) := by
        simpa only [hΓ1] using d_hasFDerivAt_alphaChartSwap p₀ hp₀ne
      have hdH20 : HasFDerivAt (H (!i)) (fderiv ℂ (H (!i)) (alphaChartSwap p₀)) (alphaChartSwap (Γ i lam₀ y)) := by
        simpa only [hΓ1] using ((hHSpec (!i)).1 (alphaChartSwap p₀) hp₀swDom).differentiableAt.hasFDerivAt
      have hdL := hdH20.comp y (hdSw0.comp y hdΓy)
      have hdR := ((hAtlas.2.2.2.1 i (!i)).differentiableAt ((hAtlas.2.1 i (!i)).1.mem_nhds hy)).hasFDerivAt
      have heq := (hdL.congr_of_eventuallyEq hEq).unique hdR
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single k 1)) heq
    have hDet1 : (Matrix.of ![fderiv ℂ (H i) p₀ (W 0), fderiv ℂ (H i) p₀ (W 1),
        fderiv ℂ (H i) p₀ (W 2)]).det = 1 := by
      rw [hH1W 0, hH1W 1, hH1W 2]
      have h1 : Matrix.of ![(Pi.single (0 : Fin 3) (1 : ℂ)), Pi.single 1 1, Pi.single 2 1] = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;> simp
      rw [h1, Matrix.det_one]
    have hDet2 : (Matrix.of ![fderiv ℂ (H (!i)) (alphaChartSwap p₀) (dSwapDerivCLM p₀.2 (W 0)),
        fderiv ℂ (H (!i)) (alphaChartSwap p₀) (dSwapDerivCLM p₀.2 (W 1)),
        fderiv ℂ (H (!i)) (alphaChartSwap p₀) (dSwapDerivCLM p₀.2 (W 2))]).det =
        (transJac (φ i (!i)) y).det := by
      rw [hH2W 0, hH2W 1, hH2W 2, ← Matrix.det_transpose]
      congr 1
      ext r c
      fin_cases c <;> simp [transJac, LinearMap.toMatrix'_apply, Matrix.transpose_apply]
    have hD1 := hAKDescent i y hyU lam₀ hlam₀B (W 0) (W 1) (W 2)
    have hD2 := hAKDescent (!i) (φ i (!i) y) hy'U mu₀ hmu₀B
      (dSwapDerivCLM p₀.2 (W 0)) (dSwapDerivCLM p₀.2 (W 1)) (dSwapDerivCLM p₀.2 (W 2))
    rw [hΓ1, hDet1, mul_one] at hD1
    rw [hΓ2, hDet2, d_alphaThreeForm_swap h E i p₀ (W 0) (W 1) (W 2) hp₀ne] at hD2
    have hL := hLamSlice i y hy lam₀ hlam₀B (by rw [hΓ1]; exact hp₀r)
    rw [hΓ1] at hL
    have htf1 : tFactor i lam₀ y ≠ 0 := hTFNe i y hyU lam₀ hlam₀B
    dsimp only [lam₀, mu₀] at htf1 hD1 hD2 hL
    rw [← hD2, ← hD1, hL]
    field_simp [htf1, hp₀ne]

/-- Proof of `T_7_2_alpha_form_descent` (Block PB-1a): constructs `tFactor`, `lam`, `τ`, `aK`
with exact descent and transition equations on any separated short alpha-leaf quotient. -/
theorem S_7_2_alpha_form_descent_v1
    (hInt : T_7_2_alpha_integrable)
    (hIntFderiv : T_holo_interval_integral_fderiv) :
    T_7_2_alpha_form_descent := by
  classical
  intro Λ h ρ E R₀ r U O φ Ψ H Γ ℓ hNorm hRad hWeyl _hR₀pos hR₀ρ hFields hQuot
  obtain ⟨hFrameAn, _, hCurvQ, _, hBrSpan, _⟩ := hInt Λ h ρ E hNorm hRad hWeyl
  have ⟨_, _, hAtlas, _, _, _, ⟨_, _, _, hHSpec⟩, hΓAll, hOverlap, _, _, _, _, _⟩ := hQuot
  let tFactor := dTFactor h E Γ
  have hTF (a : Bool) := d_tFactor_diff_and_fderiv hIntFderiv h E R₀ r U Γ a (hAtlas.1 a)
    (fun p hp1 hp2 => ⟨(hFields a p hp1 hp2).2.2.1, (hFields a p hp1 hp2).2.2.2⟩)
    (hΓAll a).1
    (fun z hz lam hlam => ⟨((hΓAll a).2.2.1 z hz lam hlam).1,
      ((hΓAll a).2.2.1 z hz lam hlam).2.1, ((hΓAll a).2.2.1 z hz lam hlam).2.2.2⟩)
  let lam : Bool → Bool → (Fin 3 → ℂ) → ℂ := fun a b z =>
    if a = b then 1
    else if hO : z ∈ O a (!a) then
      let p₀ := (hOverlap a z hO).2.choose
      tFactor (!a) (alphaFree (!a) p₀.1) (φ a (!a) z) /
        (tFactor a (alphaFree a p₀.1) z * p₀.2)
    else 1
  have hLamDiag (a : Bool) (z : Fin 3 → ℂ) : lam a a z = 1 := by simp [lam]
  have hLamSlice (a : Bool) (z : Fin 3 → ℂ) (hzO : z ∈ O a (!a)) :
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam a (!a) z =
          tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
            (tFactor a lam₀ z * (Γ a lam₀ z).2) := by
    intro lam₀ hlam₀B hlam₀r
    have hne : a ≠ !a := by cases a <;> exact Bool.noConfusion
    have hzU : z ∈ U a := (hAtlas.2.1 a (!a)).2 hzO
    have hz'U : φ a (!a) z ∈ U (!a) := (hAtlas.2.1 (!a) a).2 (hAtlas.2.2.2.2.1 a (!a) hzO)
    dsimp only [lam]
    simp only [hne, ↓reduceIte, hzO, ↓reduceDIte]
    let p₀ := (hOverlap a z hzO).2.choose
    have hp₀ := (hOverlap a z hzO).2.choose_spec
    have hflam₀ : alphaFree a p₀.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      have h1 := (d_norm_alphaFree_le a p₀.1).trans (d_norm_le_norm_toLp2 p₀.1)
      linarith [hp₀.1, norm_nonneg (WithLp.toLp 2 p₀.1 : EuclideanSpace ℂ Index)]
    have hΓp₀ : Γ a (alphaFree a p₀.1) z = p₀ := by
      rw [← hp₀.2.2.2.2.1]
      exact (hHSpec a).2.2.2.1 p₀ hp₀.1 hp₀.2.1
    have hconst := d_lam_ratio_const_on_slice h E r U φ H Γ a z hz'U
      (hHSpec (!a)).2.2.2.1
      (fun c w hw nu hnu => ((hΓAll c).2.2.1 w hw nu hnu).2.2.2)
      ((hΓAll a).2.2.2 z hzU).1
      (hOverlap a z hzO).1
      (fun c w hw nu hnu => ⟨((hTF c).2.1 w hw).2 nu hnu, (hTF c).2.2 w hw nu hnu⟩)
      (fun nu hnu C =>
        let hsp := (hΓAll a).2.2.1 z hzU nu hnu
        ((hFields a (Γ a nu z) hsp.1 (ball_subset_ball (by norm_num) hsp.2.1)).2.1 C).2.2)
      hzU (alphaFree a p₀.1) lam₀ hflam₀ (by rw [hΓp₀]; exact hp₀.1) hlam₀B hlam₀r
    simpa only [hΓp₀] using hconst
  have hTFNe (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
      (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) : tFactor a lam₀ z ≠ 0 :=
    ((hTF a).2.1 z hz).2 lam₀ hlam₀
  have hLamBundle : IsHoloLineBundle U O φ lam :=
    d_lam_bundle h E R₀ r U O φ Ψ H Γ ℓ tFactor lam hQuot (fun a => (hTF a).1) hTFNe hLamDiag hLamSlice
  let τ := dTauForm h E
  have hTauDiff (a : Bool) : DifferentiableOn ℂ (τ a) (U a) :=
    d_tau_diff h ρ E R₀ r U O φ Ψ H Γ ℓ hR₀ρ hFrameAn hQuot a
  have hTauDescent (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
      (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (W : Point × ℂ) :
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
        τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W) :=
    d_tau_descent h ρ E R₀ r U O φ Ψ H Γ ℓ hR₀ρ hFrameAn hCurvQ hFields hQuot
      (fun c => (hTF c).2) a z hz lam₀ hlam₀ W
  have hTauTrans (i j : Bool) (y : Fin 3 → ℂ) (hy : y ∈ O i j) (w : Fin 3 → ℂ) :
      τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w :=
    d_tau_trans h E R₀ r U O φ Ψ H Γ ℓ tFactor lam τ hQuot hTFNe hLamDiag hLamSlice hTauDescent i j y hy w
  let aK := dAKForm h E
  have hAK_diff_ne (a : Bool) : DifferentiableOn ℂ (aK a) (U a) ∧ ∀ y ∈ U a, aK a y ≠ 0 :=
    d_ak_diff_ne h ρ E R₀ r U O φ Ψ H Γ ℓ hRad hR₀ρ hFields hQuot a
  have hAKDescent (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U a) (lam₀ : Fin 2 → ℂ)
      (hlam₀ : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (W₀ W₁ W₂ : Point × ℂ) :
      tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
        aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
          fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det :=
    d_ak_descent Λ h ρ E R₀ r U O φ Ψ H Γ ℓ hNorm hRad hR₀ρ hFrameAn hBrSpan hFields hQuot
      (fun c => (hTF c).2) a z hz lam₀ hlam₀ W₀ W₁ W₂
  have hAKTrans (i j : Bool) (y : Fin 3 → ℂ) (hy : y ∈ O i j) :
      aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y :=
    d_ak_trans h E R₀ r U O φ Ψ H Γ ℓ tFactor lam aK hQuot hTFNe hLamDiag hLamSlice hAKDescent i j y hy
  exact ⟨tFactor, lam, aK, τ, fun a => (hTF a).1, fun a => (hTF a).2.1,
    hLamBundle, hLamSlice, hTauDiff, hTauTrans, hTauDescent, hAK_diff_ne, hAKTrans, hAKDescent⟩

end ProjectiveTwistorEinsteinGerms.Cards
