module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinCovariantAction
public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteHilbertTensorPower
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedInput

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalHilbert

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorHermitianNorm
open FiniteSpinCovariantAction FiniteHilbertTensorPower FullTensorSlotHilbertBound
open NormalizedQGroupedInput
open scoped BigOperators

theorem matrix_basis_expansion (A : SpinMatrix) (a : SpinIndex) :
    Matrix.toLin' A (basisVector ℂ a) = ∑ b : SpinIndex, A b a • basisVector ℂ b := by
  ext c
  change (∑ b : SpinIndex, A c b * basisVector ℂ a b) = _
  simp [basisVector, Pi.single_apply]

/-- Exact multilinear expansion in ALL independent original basis slots. -/
theorem multilinear_matrix_basis (A : SpinMatrix) (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ) (u : Fin n → SpinIndex) :
    f (fun i => Matrix.toLin' A (basisVector ℂ (u i))) =
      ∑ v : Fin n → SpinIndex, (∏ i : Fin n, A (v i) (u i)) *
        f (fun i => basisVector ℂ (v i)) := by
  simp_rw [matrix_basis_expansion]
  rw [f.map_sum]
  simp_rw [f.map_smul_univ, smul_eq_mul]

def kernelEvaluation (A B : SpinMatrix) (n m : ℕ)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) : MixedInput ℂ n m →ₗ[ℂ] ℂ :=
  ∑ v : Fin n → SpinIndex, ∑ w : Fin m → SpinIndex,
    ((∏ i : Fin n, A (v i) (s i)) * (∏ j : Fin m, B (w j) (t j))) •
      mixedComponent ℂ n m (onesCount v) (onesCount w)

theorem component_pullback_kernel (A B : SpinMatrix) (n m : ℕ)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    (orderedEvaluation n m (fun i => basisVector ℂ (s i)) (fun j => basisVector ℂ (t j))).comp
      (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m) = kernelEvaluation A B n m s t := by
  apply TensorProduct.ext'
  intro ψ φ
  change ψ.val (fun i => Matrix.toLin' A (basisVector ℂ (s i))) *
    φ.val (fun j => Matrix.toLin' B (basisVector ℂ (t j))) = _
  rw [multilinear_matrix_basis, multilinear_matrix_basis, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [kernelEvaluation, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mixedComponent_tmul]
  apply Finset.sum_congr rfl
  intro v _hv
  apply Finset.sum_congr rfl
  intro w _hw
  rw [← component_eq_generalRecord ℂ ψ v, ← component_eq_generalRecord ℂ φ w]
  ring

theorem fullTensor_matrixPullback_components (A B : SpinMatrix) (n m : ℕ)
    (U : MixedInput ℂ n m) (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    fullTensor n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) (s,t) =
      ∑ v : Fin n → SpinIndex, ∑ w : Fin m → SpinIndex,
        ((∏ i : Fin n, A (v i) (s i)) * (∏ j : Fin m, B (w j) (t j))) * fullTensor n m U (v,w) := by
  rw [fullTensor_orderedEvaluation]
  change ((orderedEvaluation n m (fun i => basisVector ℂ (s i))
    (fun j => basisVector ℂ (t j))).comp
      (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m)) U = _
  rw [component_pullback_kernel]
  simp only [kernelEvaluation, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

def splitIndex (n m : ℕ) : (Fin (n+m) → SpinIndex) ≃ FullIndex n m where
  toFun u := ((fun i => u (Fin.castAdd m i)), fun j => u (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv u := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  right_inv p := by
    apply Prod.ext
    · funext i; exact Fin.append_left p.1 p.2 i
    · funext j; exact Fin.append_right p.1 p.2 j

theorem sum_split {E : Type*} [AddCommMonoid E] (n m : ℕ)
    (f : (Fin (n+m) → SpinIndex) → E) :
    (∑ u, f u) = ∑ s : Fin n → SpinIndex, ∑ t : Fin m → SpinIndex, f (Fin.append s t) := by
  calc
    _ = ∑ p : FullIndex n m, f ((splitIndex n m).symm p) :=
      Fintype.sum_equiv (splitIndex n m) _ _ (fun u => by simp)
    _ = _ := Fintype.sum_prod_type _

/-- Isometric flattening of both ORIGINAL ordered spin factors, with all multiplicities. -/
def flatTensor (n m : ℕ) (U : MixedInput ℂ n m) : Array (n+m) :=
  WithLp.toLp 2 (fun u => fullTensor n m U ((splitIndex n m) u))

theorem flatTensor_norm (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖flatTensor n m U‖ = fullNorm n m U := by
  apply (sq_eq_sq₀ (norm_nonneg _) (fullNorm_nonneg n m U)).mp
  rw [EuclideanSpace.norm_sq_eq, fullNorm, EuclideanSpace.norm_sq_eq]
  change (∑ u, ‖fullTensor n m U ((splitIndex n m) u)‖ ^ 2) =
    ∑ p : FullIndex n m, ‖fullTensor n m U p‖ ^ 2
  exact (splitIndex n m).sum_comp (fun p : FullIndex n m => ‖fullTensor n m U p‖ ^ 2)

def matrices (A B : SpinMatrix) (n m : ℕ) : Fin (n+m) → SpinMatrix :=
  Fin.addCases (fun _ => A) (fun _ => B)

theorem flatTensor_pullback (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    flatTensor n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) =
      applyPower (n+m) (matrices A B n m) (flatTensor n m U) := by
  ext u
  change fullTensor n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U)
    ((fun i => u (Fin.castAdd m i)),fun j => u (Fin.natAdd n j)) = _
  rw [fullTensor_matrixPullback_components, applyPower_components, sum_split]
  simp only [Fin.prod_univ_add, matrices, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, flatTensor, splitIndex, Equiv.coe_fn_mk, PiLp.toLp_apply]

/-- The SAME original tensor norm of the actual pullback, not a coordinate proxy. -/
theorem fullNorm_matrixPullback_bound (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m)
    (K : ℝ) (hA : ‖positiveOperator A‖ ≤ K) (hB : ‖positiveOperator B‖ ≤ K) :
    fullNorm n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) ≤
      K ^ (n+m) * fullNorm n m U := by
  have hmat (k : Fin (n+m)) : ‖positiveOperator (matrices A B n m k)‖ ≤ K := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [matrices, Fin.addCases_left] using hA
    · simpa only [matrices, Fin.addCases_right] using hB
  have h := applyPower_uniform_bound (n+m) (matrices A B n m) (flatTensor n m U) K hmat
  rw [← flatTensor_pullback, flatTensor_norm, flatTensor_norm] at h
  exact h

theorem active_fullNorm_bound (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) (K : ℝ)
    (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) :
    fullNorm n m (active g n m U) ≤ K ^ (n+m) * fullNorm n m U := by
  simpa only [active, changedFrame, Prod.fst_inv, Prod.snd_inv, spinorAction,
    Matrix.SpecialLinearGroup.toLin'_to_linearMap] using
      fullNorm_matrixPullback_bound ((g.1⁻¹ : Factor) : SpinMatrix)
        ((g.2⁻¹ : Factor) : SpinMatrix) n m U K hA hB

/-- Finite full-spin action on the original two chiral blocks, FIXING prescribed Lambda. -/
def groupedAction (g : Spin) (r : ℕ) (X : GroupedInput r) : GroupedInput r :=
  ((active g (r+4) r X.1.1, active g r (r+4) X.1.2),X.2)

theorem groupedAction_one (r : ℕ) (X : GroupedInput r) : groupedAction 1 r X = X := by
  simp only [groupedAction, active_one, LinearMap.id_apply, Prod.mk.eta]

theorem groupedAction_mul (g h : Spin) (r : ℕ) (X : GroupedInput r) :
    groupedAction (g*h) r X = groupedAction g r (groupedAction h r X) := by
  simp only [groupedAction, active_mul, LinearMap.comp_apply]

/-- BOTH original spin sectors and Lambda in the SAME orthogonal Hermitian norm.
K>=1 preserves the fixed scalar block without adding any block-count prefactor. -/
theorem original_grouped_spin_bound (g : Spin) (r : ℕ) (X : GroupedInput r) (K : ℝ)
    (hK : 1 ≤ K) (hA : ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖ ≤ K)
    (hB : ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖ ≤ K) :
    groupedNorm r (groupedAction g r X) ≤ K ^ (2*r+4) * groupedNorm r X := by
  let D := K ^ (2*r+4)
  have hD : 1 ≤ D := one_le_pow₀ hK
  have hD0 : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 1).trans hD
  have hp := active_fullNorm_bound g (r+4) r X.1.1 K hA hB
  have hm := active_fullNorm_bound g r (r+4) X.1.2 K hA hB
  have hplus : r+4+r = 2*r+4 := by omega
  have hminus : r+(r+4) = 2*r+4 := by omega
  rw [hplus] at hp
  rw [hminus] at hm
  have hp2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg hD0 (fullNorm_nonneg _ _ _))).mpr hp
  have hm2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg hD0 (fullNorm_nonneg _ _ _))).mpr hm
  have hs0 : 0 ≤ ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : (∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2) ≤ D ^ 2 * ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 := by
    calc
      _ = 1 * ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hD) hs0
  apply (sq_le_sq₀ (groupedNorm_nonneg _ _)
    (mul_nonneg hD0 (groupedNorm_nonneg _ _))).mp
  calc
    _ = fullNorm (r+4) r (active g (r+4) r X.1.1) ^ 2 +
        fullNorm r (r+4) (active g r (r+4) X.1.2) ^ 2 + ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 := by
      rw [groupedNorm_sq]
      rfl
    _ ≤ (D * fullNorm (r+4) r X.1.1) ^ 2 + (D * fullNorm r (r+4) X.1.2) ^ 2 +
        D ^ 2 * ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 := add_le_add (add_le_add hp2 hm2) hs
    _ = D ^ 2 * (fullNorm (r+4) r X.1.1 ^ 2 + fullNorm r (r+4) X.1.2 ^ 2 +
        ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2) := by ring
    _ = _ := by rw [mul_pow, groupedNorm_sq]

/-- For each ACTUAL full-spin element, choose one finite K BEFORE ALL ranks and inputs. -/
theorem uniform_full_spin_bound (g : Spin) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ n m : ℕ, ∀ U : MixedInput ℂ n m,
        fullNorm n m (active g n m U) ≤ K ^ (n+m) * fullNorm n m U) ∧
      (∀ r : ℕ, ∀ X : GroupedInput r,
        groupedNorm r (groupedAction g r X) ≤ K ^ (2*r+4) * groupedNorm r X) := by
  let a := ‖positiveOperator ((g.1⁻¹ : Factor) : SpinMatrix)‖
  let b := ‖positiveOperator ((g.2⁻¹ : Factor) : SpinMatrix)‖
  let K : ℝ := max 1 (max a b)
  have hK : 1 ≤ K := le_max_left _ _
  have hA : a ≤ K := (le_max_left a b).trans (le_max_right 1 (max a b))
  have hB : b ≤ K := (le_max_right a b).trans (le_max_right 1 (max a b))
  refine ⟨K,hK,?_,?_⟩
  · intro n m U
    exact active_fullNorm_bound g n m U K hA hB
  · intro r X
    exact original_grouped_spin_bound g r X K hK hA hB

end ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalHilbert
