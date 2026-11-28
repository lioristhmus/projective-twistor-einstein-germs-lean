module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLeadingHermitianBound

open FixedTangent Spinor PlaneWaves FullTensorHermitianNorm OriginalHorizontalHighestInsertion
open OriginalRecordPointHorizontal
open scoped BigOperators

theorem onesCount_cons {n : ℕ} (a : SpinIndex) (u : Fin n → SpinIndex) :
    onesCount (Fin.cons a u) = insertCount a (onesCount u) := by
  apply Fin.ext
  simp only [onesCount, insertCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  omega

def prepend (h : Index) (n m : ℕ) (s : FullIndex n m) : FullIndex (n + 1) (m + 1) :=
  (Fin.cons h.1 s.1, Fin.cons h.2 s.2)

theorem prepend_injective (h : Index) (n m : ℕ) : Function.Injective (prepend h n m) := by
  intro s t hst
  apply Prod.ext
  · funext i
    exact congrFun (congrArg Prod.fst hst) i.succ
  · funext i
    exact congrFun (congrArg Prod.snd hst) i.succ

theorem norm_reindex_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → κ) (he : Function.Injective e) (U : EuclideanSpace ℂ κ) :
    ‖(WithLp.toLp 2 (fun i => U (e i)) : EuclideanSpace ℂ ι)‖ ≤ ‖U‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ i : ι, ‖U (e i)‖ ^ 2) ≤ ∑ j : κ, ‖U j‖ ^ 2
  calc
    _ = ∑ j ∈ Finset.univ.image e, ‖U j‖ ^ 2 := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ j : κ, ‖U j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _hj _hnot => sq_nonneg ‖U j‖)

def basisInsertion (h : Index) (n m : ℕ) :
    MixedInput ℂ (n + 1) (m + 1) →ₗ[ℂ] MixedInput ℂ n m :=
  (mixedRecordLinearEquiv ℂ n m).symm.toLinearMap.comp
    (LinearMap.pi fun k : Fin (n + 1) × Fin (m + 1) =>
      mixedComponent ℂ (n + 1) (m + 1) (insertCount h.1 k.1) (insertCount h.2 k.2))

theorem fullTensor_basisInsertion_apply (h : Index) (n m : ℕ)
    (U : MixedInput ℂ (n + 1) (m + 1)) (s : FullIndex n m) :
    fullTensor n m (basisInsertion h n m U) s =
      fullTensor (n + 1) (m + 1) U (prepend h n m s) := by
  rw [fullTensor_apply, fullTensor_apply]
  change mixedComponent ℂ n m (onesCount s.1) (onesCount s.2)
    ((mixedRecordLinearEquiv ℂ n m).symm
      (fun k => mixedComponent ℂ (n + 1) (m + 1)
        (insertCount h.1 k.1) (insertCount h.2 k.2) U)) = _
  rw [mixedComponent_inverse]
  simp only [prepend, onesCount_cons]

theorem fullTensor_basisInsertion (h : Index) (n m : ℕ)
    (U : MixedInput ℂ (n + 1) (m + 1)) :
    fullTensor n m (basisInsertion h n m U) =
      WithLp.toLp 2 (fun s => fullTensor (n + 1) (m + 1) U (prepend h n m s)) := by
  ext s
  exact fullTensor_basisInsertion_apply h n m U s

theorem basisInsertion_norm_le (h : Index) (n m : ℕ)
    (U : MixedInput ℂ (n + 1) (m + 1)) :
    fullNorm n m (basisInsertion h n m U) ≤ fullNorm (n + 1) (m + 1) U := by
  unfold fullNorm
  rw [fullTensor_basisInsertion]
  exact norm_reindex_le (prepend h n m) (prepend_injective h n m) _

theorem basisInsertion_eq_insertPlus (h : Index) (r : ℕ) :
    basisInsertion h (r + 4) r = insertPlus h r := rfl

theorem basisInsertion_eq_insertMinus (h : Index) (r : ℕ) :
    basisInsertion h r (r + 4) = insertMinus h r := rfl

theorem insertPlus_norm_le (h : Index) (r : ℕ) (U : FreePlus ℂ (r + 1)) :
    fullNorm (r + 4) r (insertPlus h r U) ≤ fullNorm ((r + 1) + 4) (r + 1) U := by
  simpa only [basisInsertion_eq_insertPlus] using basisInsertion_norm_le h (r + 4) r U

theorem insertMinus_norm_le (h : Index) (r : ℕ) (U : FreeMinus ℂ (r + 1)) :
    fullNorm r (r + 4) (insertMinus h r U) ≤ fullNorm (r + 1) ((r + 1) + 4) U := by
  simpa only [basisInsertion_eq_insertMinus] using basisInsertion_norm_le h r (r + 4) U

def prefixEquiv (n m : ℕ) : Index × FullIndex n m ≃ FullIndex (n + 1) (m + 1) where
  toFun hs := prepend hs.1 n m hs.2
  invFun s := ((s.1 0, s.2 0), (Fin.tail s.1, Fin.tail s.2))
  left_inv := by
    rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩
    simp [prepend]
  right_inv := by
    intro s
    change (Fin.cons (s.1 0) (Fin.tail s.1), Fin.cons (s.2 0) (Fin.tail s.2)) = s
    rw [Fin.cons_self_tail, Fin.cons_self_tail]

theorem sum_basisInsertion_norm_sq (n m : ℕ) (U : MixedInput ℂ (n + 1) (m + 1)) :
    (∑ h : Index, fullNorm n m (basisInsertion h n m U) ^ 2) =
      fullNorm (n + 1) (m + 1) U ^ 2 := by
  let T := fullTensor (n + 1) (m + 1) U
  calc
    _ = ∑ h : Index, ∑ s : FullIndex n m, ‖T (prepend h n m s)‖ ^ 2 := by
      simp only [fullNorm, EuclideanSpace.norm_sq_eq, fullTensor_basisInsertion_apply, T]
    _ = ∑ hs : Index × FullIndex n m, ‖T (prepend hs.1 n m hs.2)‖ ^ 2 := by
      conv_rhs => rw [Fintype.sum_prod_type]
    _ = ∑ t : FullIndex (n + 1) (m + 1), ‖T t‖ ^ 2 :=
      Fintype.sum_bijective (prefixEquiv n m) (prefixEquiv n m).bijective _ _ (fun _ => rfl)
    _ = _ := (EuclideanSpace.norm_sq_eq T).symm

theorem sum_insertPlus_norm_sq (r : ℕ) (U : FreePlus ℂ (r + 1)) :
    (∑ h : Index, fullNorm (r + 4) r (insertPlus h r U) ^ 2) =
      fullNorm ((r + 1) + 4) (r + 1) U ^ 2 := by
  simpa only [basisInsertion_eq_insertPlus] using sum_basisInsertion_norm_sq (r + 4) r U

theorem sum_insertMinus_norm_sq (r : ℕ) (U : FreeMinus ℂ (r + 1)) :
    (∑ h : Index, fullNorm r (r + 4) (insertMinus h r U) ^ 2) =
      fullNorm (r + 1) ((r + 1) + 4) U ^ 2 := by
  simpa only [basisInsertion_eq_insertMinus] using sum_basisInsertion_norm_sq r (r + 4) U

/-- The fixed auxiliary Hermitian norm on V, rather than its Pi sup norm. -/
def pointNorm (a : Point) : ℝ := ‖(WithLp.toLp 2 a : EuclideanSpace ℂ Index)‖

def pointInsertion (a : Point) (n m : ℕ) :
    MixedInput ℂ (n + 1) (m + 1) →ₗ[ℂ] MixedInput ℂ n m :=
  ∑ h : Index, a h • basisInsertion h n m

theorem fullTensor_pointInsertion_apply (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n + 1) (m + 1)) (s : FullIndex n m) :
    fullTensor n m (pointInsertion a n m U) s =
      ∑ h : Index, a h * fullTensor (n + 1) (m + 1) U (prepend h n m s) := by
  change mixedComponent ℂ n m (onesCount s.1) (onesCount s.2) (pointInsertion a n m U) = _
  simp only [pointInsertion, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro h _hh
  exact congrArg (fun z : ℂ => a h * z) (fullTensor_basisInsertion_apply h n m U s)

theorem pointInsertion_norm_le (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n + 1) (m + 1)) :
    fullNorm n m (pointInsertion a n m U) ≤ pointNorm a * fullNorm (n + 1) (m + 1) U := by
  classical
  let T := fullTensor (n + 1) (m + 1) U
  have hC (s : FullIndex n m) :
      ‖fullTensor n m (pointInsertion a n m U) s‖ ^ 2 ≤
        (∑ h : Index, ‖a h‖ ^ 2) * ∑ h : Index, ‖T (prepend h n m s)‖ ^ 2 := by
    rw [fullTensor_pointInsertion_apply]
    have ht : ‖∑ h : Index, a h * T (prepend h n m s)‖ ≤
        ∑ h : Index, ‖a h‖ * ‖T (prepend h n m s)‖ := by
      calc
        _ ≤ ∑ h : Index, ‖a h * T (prepend h n m s)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_mul]
    exact ((sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun h _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hsum : (∑ s : FullIndex n m, ∑ h : Index, ‖T (prepend h n m s)‖ ^ 2) =
      ∑ t : FullIndex (n + 1) (m + 1), ‖T t‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ hs : Index × FullIndex n m, ‖T (prepend hs.1 n m hs.2)‖ ^ 2 := by
        conv_rhs => rw [Fintype.sum_prod_type]
      _ = _ := Fintype.sum_bijective (prefixEquiv n m) (prefixEquiv n m).bijective _ _
        (fun _ => rfl)
  unfold fullNorm pointNorm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ s : FullIndex n m, ‖fullTensor n m (pointInsertion a n m U) s‖ ^ 2) ≤
    (∑ h : Index, ‖a h‖ ^ 2) * ∑ t : FullIndex (n + 1) (m + 1), ‖T t‖ ^ 2
  calc
    _ ≤ ∑ s : FullIndex n m,
        (∑ h : Index, ‖a h‖ ^ 2) * ∑ h : Index, ‖T (prepend h n m s)‖ ^ 2 :=
      Finset.sum_le_sum (fun s _hs => hC s)
    _ = (∑ h : Index, ‖a h‖ ^ 2) *
        (∑ s : FullIndex n m, ∑ h : Index, ‖T (prepend h n m s)‖ ^ 2) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [hsum]

theorem pointInsertion_eq_insertPlusPoint (a : Point) (r : ℕ) :
    pointInsertion a (r + 4) r = insertPlusPoint a r := by
  simp only [pointInsertion, insertPlusPoint, basisInsertion_eq_insertPlus]

theorem pointInsertion_eq_insertMinusPoint (a : Point) (r : ℕ) :
    pointInsertion a r (r + 4) = insertMinusPoint a r := by
  simp only [pointInsertion, insertMinusPoint, basisInsertion_eq_insertMinus]

theorem insertPlusPoint_norm_le (a : Point) (r : ℕ) (U : FreePlus ℂ (r + 1)) :
    fullNorm (r + 4) r (insertPlusPoint a r U) ≤
      pointNorm a * fullNorm ((r + 1) + 4) (r + 1) U := by
  simpa only [pointInsertion_eq_insertPlusPoint] using pointInsertion_norm_le a (r + 4) r U

theorem insertMinusPoint_norm_le (a : Point) (r : ℕ) (U : FreeMinus ℂ (r + 1)) :
    fullNorm r (r + 4) (insertMinusPoint a r U) ≤
      pointNorm a * fullNorm (r + 1) ((r + 1) + 4) U := by
  simpa only [pointInsertion_eq_insertMinusPoint] using pointInsertion_norm_le a r (r + 4) U

end ProjectiveTwistorEinsteinGerms.OriginalLeadingHermitianBound
end
