module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerSpectralComponents

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TwoSpinHermitianDecomposition

open FixedTangent Spinor NestedFreeProjection TwoSpinProjectionAlgebra
open ActualSpencerSpectralComponents ActualSpencerFullTensor ActualSpencerCompression
open TwoSpinExchangeCompression
open scoped BigOperators

abbrev BiIndex (ι κ : Type*) := (ι → SpinIndex) × (κ → SpinIndex)

/-- Every ordered component, with all multiplicities retained. -/
def biTensor {ι κ : Type*} (T : BiArray ι κ) : EuclideanSpace ℂ (BiIndex ι κ) :=
  WithLp.toLp 2 (fun q => T q.1 q.2)

theorem biTensor_add {ι κ : Type*} (T S : BiArray ι κ) :
    biTensor (T + S) = biTensor T + biTensor S := rfl

theorem biTensor_sub {ι κ : Type*} (T S : BiArray ι κ) :
    biTensor (T - S) = biTensor T - biTensor S := rfl

theorem biTensor_smul {ι κ : Type*} (c : ℂ) (T : BiArray ι κ) :
    biTensor (c • T) = c • biTensor T := rfl

theorem biTensor_zero {ι κ : Type*} : biTensor (0 : BiArray ι κ) = 0 := rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem leftUpper_selfadjoint (T S : BiArray ι κ) :
    inner ℂ (biTensor (leftUpper T)) (biTensor S) =
      inner ℂ (biTensor T) (biTensor (leftUpper S)) := by
  change (∑ q : BiIndex ι κ, inner ℂ (leftUpper T q.1 q.2) (S q.1 q.2)) =
    ∑ q : BiIndex ι κ, inner ℂ (T q.1 q.2) (leftUpper S q.1 q.2)
  simp only [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact FullTensorSymmetrization.average_selfadjoint (fun u => T u p) (fun u => S u p)

theorem rightUpper_selfadjoint (T S : BiArray ι κ) :
    inner ℂ (biTensor (rightUpper T)) (biTensor S) =
      inner ℂ (biTensor T) (biTensor (rightUpper S)) := by
  change (∑ q : BiIndex ι κ, inner ℂ (rightUpper T q.1 q.2) (S q.1 q.2)) =
    ∑ q : BiIndex ι κ, inner ℂ (T q.1 q.2) (rightUpper S q.1 q.2)
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact FullTensorSymmetrization.average_selfadjoint (T u) (S u)

theorem component_selfadjoint (l r : Bool) (T S : BiArray ι κ) :
    inner ℂ (biTensor (component l r T)) (biTensor S) =
      inner ℂ (biTensor T) (biTensor (component l r S)) := by
  have hc (A : BiArray ι κ) : rightUpper (leftUpper A) = leftUpper (rightUpper A) :=
    (upper_commute A).symm
  cases l <;> cases r <;>
    simp [TwoSpinProjectionAlgebra.component, map_sub, biTensor_sub, inner_sub_left, inner_sub_right,
      leftUpper_selfadjoint, rightUpper_selfadjoint, hc]

theorem component_orthogonal (l r l' r' : Bool) (T S : BiArray ι κ)
    (h : ¬(l = l' ∧ r = r')) :
    inner ℂ (biTensor (component l r T)) (biTensor (component l' r' S)) = 0 := by
  rw [component_selfadjoint, component_action, ite_eq_right h, biTensor_zero, inner_zero_right]

theorem norm_decomposition (T : BiArray ι κ) :
    ‖biTensor T‖ ^ 2 = ‖biTensor (component true true T)‖ ^ 2 +
      ‖biTensor (component false true T)‖ ^ 2 + ‖biTensor (component true false T)‖ ^ 2 +
      ‖biTensor (component false false T)‖ ^ 2 := by
  have hAB := component_orthogonal true true false true T T (by decide)
  have hAC := component_orthogonal true true true false T T (by decide)
  have hAD := component_orthogonal true true false false T T (by decide)
  have hBC := component_orthogonal false true true false T T (by decide)
  have hBD := component_orthogonal false true false false T T (by decide)
  have hCD := component_orthogonal true false false false T T (by decide)
  have hs := congrArg (fun A : BiArray ι κ => biTensor A) (component_sum T)
  rw [biTensor_add, biTensor_add, biTensor_add] at hs
  rw [← hs]
  simp [norm_add_sq (𝕜 := ℂ), inner_add_left, hAB, hAC, hAD, hBC, hBD, hCD]

def readoutEquiv (n m : ℕ) : BiIndex (Option (Fin n)) (Option (Fin m)) ≃ OuterIndex n m where
  toFun q := ((q.1 none, q.2 none), (q.1 ∘ some, q.2 ∘ some))
  invFun x := (pack x.1.1 x.2.1, pack x.1.2 x.2.2)
  left_inv q := by
    apply Prod.ext
    · funext z
      cases z <;> rfl
    · funext z
      cases z <;> rfl
  right_inv _ := rfl

def readoutIsometry (n m : ℕ) :
    EuclideanSpace ℂ (BiIndex (Option (Fin n)) (Option (Fin m))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (OuterIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (readoutEquiv n m)

theorem readoutIsometry_biTensor (n m : ℕ) (T : SpinArray n m) :
    readoutIsometry n m (biTensor T) = arrayReadout n m T := rfl

theorem biTensor_arrayReadout_norm (n m : ℕ) (T : SpinArray n m) :
    ‖biTensor T‖ = ‖arrayReadout n m T‖ := by
  rw [← readoutIsometry_biTensor]
  exact ((readoutIsometry n m).norm_map _).symm

theorem biTensor_arrayReadout_inner (n m : ℕ) (T S : SpinArray n m) :
    inner ℂ (biTensor T) (biTensor S) = inner ℂ (arrayReadout n m T) (arrayReadout n m S) := by
  rw [← readoutIsometry_biTensor, ← readoutIsometry_biTensor]
  exact ((readoutIsometry n m).inner_map_map _ _).symm

theorem original_component_norm (n m : ℕ) (l r : Bool) (D : Index → MixedInput ℂ n m) :
    ‖outerReadout n m (projectComponent n m l r D)‖ =
      ‖biTensor (component l r (originalArray n m D))‖ := by
  rw [← arrayReadout_original, originalArray_projectComponent]
  exact (biTensor_arrayReadout_norm _ _ _).symm

theorem original_component_selfadjoint (n m : ℕ) (l r : Bool)
    (D E : Index → MixedInput ℂ n m) :
    inner ℂ (outerReadout n m (projectComponent n m l r D)) (outerReadout n m E) =
      inner ℂ (outerReadout n m D) (outerReadout n m (projectComponent n m l r E)) := by
  have h := component_selfadjoint l r (originalArray n m D) (originalArray n m E)
  simpa only [← originalArray_projectComponent, biTensor_arrayReadout_inner, arrayReadout_original] using h

theorem original_component_orthogonal (n m : ℕ) (l r l' r' : Bool)
    (D E : Index → MixedInput ℂ n m) (h : ¬(l = l' ∧ r = r')) :
    inner ℂ (outerReadout n m (projectComponent n m l r D))
      (outerReadout n m (projectComponent n m l' r' E)) = 0 := by
  have he := component_orthogonal l r l' r' (originalArray n m D) (originalArray n m E) h
  simpa only [← originalArray_projectComponent, biTensor_arrayReadout_inner, arrayReadout_original] using he

/-- Exact Pythagoras in the source's original full-tensor Hermitian norm. -/
theorem original_norm_decomposition (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    ‖outerReadout n m D‖ ^ 2 =
      ‖outerReadout n m (projectComponent n m true true D)‖ ^ 2 +
      ‖outerReadout n m (projectComponent n m false true D)‖ ^ 2 +
      ‖outerReadout n m (projectComponent n m true false D)‖ ^ 2 +
      ‖outerReadout n m (projectComponent n m false false D)‖ ^ 2 := by
  have h := norm_decomposition (originalArray n m D)
  rw [biTensor_arrayReadout_norm, arrayReadout_original] at h
  simpa only [← original_component_norm] using h

end ProjectiveTwistorEinsteinGerms.TwoSpinHermitianDecomposition
end
