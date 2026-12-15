module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra

/-!
# The actual product derivative of two existing spinor transports

The two factors use the original spin indices and their original vector
tensor product. These are entrywise derivative identities for existing
solutions. Existence, common analytic domains, and identification of the
coefficient with the actual metric-frame LC connection are separate bridges.
The covariant action is explicitly the negative transpose.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SpinTransportProduct

open FixedTangent PlaneWaves SpinConnectionAlgebra
open scoped BigOperators

theorem tensorSum_product_apply (A B : SpinMatrix) (u v : SpinIndex → ℂ) (i : Index) :
    (∑ j, tensorSum A B i j * (u j.1 * v j.2)) =
      upperAction A u i.1 * v i.2 + u i.1 * upperAction B v i.2 := by
  rcases i with ⟨a, a'⟩
  fin_cases a <;> fin_cases a' <;>
    norm_num [tensorSum, upperAction, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem tensorSum_lower_product_apply (A B : SpinMatrix) (ξ χ : SpinIndex → ℂ) (i : Index) :
    (∑ j, (-(tensorSum A B).transpose) i j * (ξ j.1 * χ j.2)) =
      lowerAction A ξ i.1 * χ i.2 + ξ i.1 * lowerAction B χ i.2 := by
  rw [tensorSum_lowerMatrix]
  exact tensorSum_product_apply (lowerMatrix A) (lowerMatrix B) ξ χ i

theorem hasDerivAt_product_of_parallel (u v : ℂ → SpinIndex → ℂ)
    (A B : ℂ → SpinMatrix) (z : ℂ)
    (hu : ∀ a, HasDerivAt (fun t => u t a) (-(upperAction (A z) (u z) a)) z)
    (hv : ∀ a, HasDerivAt (fun t => v t a) (-(upperAction (B z) (v z) a)) z)
    (i : Index) :
    HasDerivAt (fun t => u t i.1 * v t i.2)
      (-(∑ j, tensorSum (A z) (B z) i j * (u z j.1 * v z j.2))) z := by
  have hd := (hu i.1).fun_mul (hv i.2)
  apply hd.congr_deriv
  rw [tensorSum_product_apply]
  ring

def productMatrix (U V : SpinMatrix) : Matrix Index Index ℂ :=
  fun i j => U i.1 j.1 * V i.2 j.2

theorem productMatrix_factor (g : FullSpinGroup.Spin) :
    productMatrix g.1.val g.2.val = FullSpinGroup.vectorMatrix g := rfl

theorem productMatrix_one : productMatrix (1 : SpinMatrix) 1 = 1 := by
  change FullSpinGroup.vectorMatrix (1 : FullSpinGroup.Spin) = 1
  exact FullSpinGroup.vectorMatrix_one

theorem tensorSum_mul_productMatrix (A B U V : SpinMatrix) (i j : Index) :
    (tensorSum A B * productMatrix U V) i j =
      (A * U) i.1 j.1 * V i.2 j.2 + U i.1 j.1 * (B * V) i.2 j.2 := by
  simpa only [Matrix.mul_apply, upperAction, productMatrix] using
    tensorSum_product_apply A B (fun a => U a j.1) (fun a => V a j.2) i

theorem hasDerivAt_productMatrix_of_parallel (U V A B : ℂ → SpinMatrix) (z : ℂ)
    (hU : ∀ a b, HasDerivAt (fun t => U t a b) (-((A z * U z) a b)) z)
    (hV : ∀ a b, HasDerivAt (fun t => V t a b) (-((B z * V z) a b)) z)
    (i j : Index) :
    HasDerivAt (fun t => productMatrix (U t) (V t) i j)
      (-((tensorSum (A z) (B z) * productMatrix (U z) (V z)) i j)) z := by
  have hd := (hU i.1 j.1).fun_mul (hV i.2 j.2)
  apply hd.congr_deriv
  rw [tensorSum_mul_productMatrix]
  ring

end ProjectiveTwistorEinsteinGerms.SpinTransportProduct
