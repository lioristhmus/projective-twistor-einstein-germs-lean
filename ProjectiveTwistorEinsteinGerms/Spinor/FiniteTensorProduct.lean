module

public import ProjectiveTwistorEinsteinGerms.Spinor.SymmetricTensorProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteTensorProduct

open FixedTangent Spinor MvPolynomial
open BiTensorDiagonal AveragedTensorDiagonal SymmetricTensorProduct
open scoped BigOperators

def rankSum {ι : Type*} (n : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i :: is => n i + rankSum n is

/-- Ordered tensor concatenation, with no symmetrization of the selected
contracted slots. Only the remaining output slots occur in this array. -/
def rawProduct {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) :
    (is : List ι) → TensorArray (rankSum n is) (rankSum m is)
  | [] => fun _ _ => 1
  | i :: is => rawConcat (n i) (m i) (rankSum n is) (rankSum m is)
      (tensorArray (n i) (m i) (U i)) (rawProduct n m U is)

theorem arrayDiagonal_scalar (c : ℂ) :
    arrayDiagonal 0 0 (fun _ _ => c) = C (C c) := by
  simp [arrayDiagonal, slotExponent]

theorem rawProduct_cons_components {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (i : ι) (is : List ι)
    (s : Fin (n i) → SpinIndex) (r : Fin (rankSum n is) → SpinIndex)
    (t : Fin (m i) → SpinIndex) (q : Fin (rankSum m is) → SpinIndex) :
    rawProduct n m U (i :: is) (Fin.append s r) (Fin.append t q) =
      tensorArray (n i) (m i) (U i) s t * rawProduct n m U is r q :=
  rawConcat_apply _ _ _ _ _ _ s r t q

theorem arrayDiagonal_rawProduct {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι) :
    arrayDiagonal (rankSum n is) (rankSum m is) (rawProduct n m U is) =
      (is.map (fun i => jointDiagonal (n i) (m i) (U i))).prod := by
  induction is with
  | nil => simpa only [rankSum, rawProduct, List.map_nil, List.prod_nil, map_one] using
      arrayDiagonal_scalar 1
  | cons i is ih =>
    change arrayDiagonal (n i + rankSum n is) (m i + rankSum m is)
      (rawConcat _ _ _ _ (tensorArray (n i) (m i) (U i)) (rawProduct n m U is)) = _
    rw [arrayDiagonal_concat, arrayDiagonal_actual, ih]
    rfl

def product {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι) :
    MixedInput ℂ (rankSum n is) (rankSum m is) :=
  averagedTensor _ _ (rawProduct n m U is)

theorem product_components {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι)
    (s : Fin (rankSum n is) → SpinIndex) (t : Fin (rankSum m is) → SpinIndex) :
    tensorArray _ _ (product n m U is) s t =
      NestedFreeProjection.average (rawProduct n m U is) s t :=
  averagedTensor_components _ _ _ s t

theorem joint_product {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι) :
    jointDiagonal _ _ (product n m U is) =
      (is.map (fun i => jointDiagonal (n i) (m i) (U i))).prod := by
  rw [product, joint_averagedTensor, arrayDiagonal_rawProduct]

end ProjectiveTwistorEinsteinGerms.FiniteTensorProduct
end
