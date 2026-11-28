module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinOriginalHilbert
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingHermitianBound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpinPointInsertionCovariance

open FixedTangent Spinor PlaneWaves SpinConnectionAlgebra FullSpinGroup FullTensorHermitianNorm
open FiniteSpinCovariantAction FiniteSpinOriginalHilbert FiniteHilbertTensorPower
open OriginalLeadingHermitianBound OriginalRecordPointHorizontal
open scoped BigOperators

/-- The actual tensor-product matrix action on the inserted direction. -/
def matrixPoint (A B : SpinMatrix) (a : Point) : Point :=
  fun k => ∑ h : Index, (A k.1 h.1 * B k.2 h.2) * a h

/-- Expansion at the original first ordered slot in each spin factor. -/
theorem inserted_matrix_component (A B : SpinMatrix) (h : Index) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) (s : FullIndex n m) :
    fullTensor (n+1) (m+1)
        (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (n+1) (m+1) U)
        (prepend h n m s) =
      ∑ k : Index, (A k.1 h.1 * B k.2 h.2) *
        fullTensor n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m
          (basisInsertion k n m U)) s := by
  classical
  rcases s with ⟨s,t⟩
  rw [show prepend h n m (s,t) = (Fin.cons h.1 s,Fin.cons h.2 t) from rfl,
    fullTensor_matrixPullback_components]
  simp_rw [fullTensor_matrixPullback_components, fullTensor_basisInsertion_apply]
  rw [sum_cons n]
  simp_rw [sum_cons m]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _hc
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _hv
  apply Finset.sum_congr rfl
  intro w _hw
  simp only [prepend]
  ring

theorem basisInsertion_matrixPullback (A B : SpinMatrix) (h : Index) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) :
    basisInsertion h n m
        (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (n+1) (m+1) U) =
      ∑ k : Index, (A k.1 h.1 * B k.2 h.2) •
        mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m
          (basisInsertion k n m U) := by
  classical
  apply fullTensor_injective n m
  ext s
  let ev : MixedInput ℂ n m →ₗ[ℂ] ℂ :=
    (EuclideanSpace.projₗ s).comp (fullTensor n m)
  change ev (basisInsertion h n m _) = ev (∑ k : Index, _)
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  exact (fullTensor_basisInsertion_apply h n m _ s).trans
    (inserted_matrix_component A B h n m U s)

/-- Naturality of the SAME original complex-bilinear insertion,for ALL inputs. -/
theorem pointInsertion_matrixPullback (A B : SpinMatrix) (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) :
    pointInsertion a n m
        (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (n+1) (m+1) U) =
      mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m
        (pointInsertion (matrixPoint A B a) n m U) := by
  classical
  simp only [pointInsertion, LinearMap.sum_apply, LinearMap.smul_apply,
    basisInsertion_matrixPullback, map_sum, map_smul]
  simp_rw [Finset.smul_sum, smul_smul, matrixPoint, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _hk
  apply Finset.sum_congr rfl
  intro h _hh
  congr 1
  ring

theorem matrixPoint_spin (g : Spin) (a : Point) :
    matrixPoint (g.1 : SpinMatrix) (g.2 : SpinMatrix) a = vectorAction g a := rfl

/-- Changed-frame pullback: the inserted original direction is acted on by g. -/
theorem pointInsertion_changedFrame (g : Spin) (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) :
    pointInsertion a n m (changedFrame g (n+1) (m+1) U) =
      changedFrame g n m (pointInsertion (vectorAction g a) n m U) := by
  simpa only [changedFrame, spinorAction, Matrix.SpecialLinearGroup.toLin'_to_linearMap,
    matrixPoint_spin] using
    pointInsertion_matrixPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) a n m U

/-- Active covariance uses g on the direction and g inverse on every tensor slot. -/
theorem pointInsertion_active (g : Spin) (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) :
    pointInsertion (vectorAction g a) n m (active g (n+1) (m+1) U) =
      active g n m (pointInsertion a n m U) := by
  have hi : vectorAction g⁻¹ (vectorAction g a) = a := by
    rw [map_inv]
    exact (vectorAction g).symm_apply_apply a
  simpa only [active, hi] using
    pointInsertion_changedFrame g⁻¹ (vectorAction g a) n m U

theorem pointInsertion_changedFrame_inverse (g : Spin) (a : Point) (n m : ℕ)
    (U : MixedInput ℂ (n+1) (m+1)) :
    pointInsertion (vectorAction g⁻¹ a) n m (changedFrame g (n+1) (m+1) U) =
      changedFrame g n m (pointInsertion a n m U) := by
  have hi : vectorAction g (vectorAction g⁻¹ a) = a := by
    rw [map_inv]
    exact (vectorAction g).apply_symm_apply a
  simpa only [hi] using pointInsertion_changedFrame g (vectorAction g⁻¹ a) n m U

theorem insertPlusPoint_active (g : Spin) (a : Point) (r : ℕ)
    (U : FreePlus ℂ (r+1)) :
    insertPlusPoint (vectorAction g a) r (active g ((r+1)+4) (r+1) U) =
      active g (r+4) r (insertPlusPoint a r U) := by
  simpa only [pointInsertion_eq_insertPlusPoint] using pointInsertion_active g a (r+4) r U

theorem insertMinusPoint_active (g : Spin) (a : Point) (r : ℕ)
    (U : FreeMinus ℂ (r+1)) :
    insertMinusPoint (vectorAction g a) r (active g (r+1) ((r+1)+4) U) =
      active g r (r+4) (insertMinusPoint a r U) := by
  simpa only [pointInsertion_eq_insertMinusPoint] using pointInsertion_active g a r (r+4) U

end ProjectiveTwistorEinsteinGerms.SpinPointInsertionCovariance
