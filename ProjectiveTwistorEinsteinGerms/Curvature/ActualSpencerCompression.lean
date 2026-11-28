module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinExchangeCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerCompression

open FixedTangent Spinor Equiv FullTensorHermitianNorm FullTensorSymmetrization
open ActualSpencerFullTensor TwoSpinExchangeCompression NestedFreeProjection
open scoped BigOperators

def pack {n : ℕ} (a : SpinIndex) (u : Fin n → SpinIndex) : Option (Fin n) → SpinIndex :=
  fun z => z.elim a u

def arrayReadout (n m : ℕ) (T : BiArray (Option (Fin n)) (Option (Fin m))) :
    EuclideanSpace ℂ (OuterIndex n m) :=
  WithLp.toLp 2 (fun x => T (pack x.1.1 x.2.1) (pack x.1.2 x.2.2))

theorem arrayReadout_original (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    arrayReadout n m (originalArray n m D) = outerReadout n m D := rfl

def blockReindex {n m : ℕ} (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    OuterIndex n m ≃ OuterIndex n m :=
  Equiv.prodCongr (Equiv.refl Index) (Equiv.prodCongr (precompose π) (precompose τ))

def blockIsometry {n m : ℕ} (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    EuclideanSpace ℂ (OuterIndex n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (OuterIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (blockReindex π τ).symm

theorem blockIsometry_original (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    blockIsometry π τ (outerReadout n m D) = outerReadout n m D := by
  ext x
  change mixedComponent ℂ n m (onesCount (x.2.1 ∘ π)) (onesCount (x.2.2 ∘ τ)) (D x.1) = _
  rw [onesCount_comp, onesCount_comp]
  rfl

theorem blockIsometry_pairing (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (T : EuclideanSpace ℂ (OuterIndex n m)) (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    inner ℂ (outerReadout n m D) (blockIsometry π τ T) = inner ℂ (outerReadout n m D) T := by
  calc
    _ = inner ℂ (blockIsometry π τ (outerReadout n m D)) (blockIsometry π τ T) := by
      rw [blockIsometry_original]
    _ = _ := (blockIsometry π τ).inner_map_map _ _

def blockMean (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    EuclideanSpace ℂ (OuterIndex n m) :=
  ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ))⁻¹ •
    ∑ π : Perm (Fin n), ∑ τ : Perm (Fin m), blockIsometry π τ T

/-- Projecting onto the old inner-symmetric factors does not change pairing
with an ORIGINAL tensor input. This uses actual permutation isometries. -/
theorem blockMean_pairing (n m : ℕ) (D : Index → MixedInput ℂ n m)
    (T : EuclideanSpace ℂ (OuterIndex n m)) :
    inner ℂ (outerReadout n m D) T = inner ℂ (outerReadout n m D) (blockMean n m T) := by
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [blockMean, inner_smul_right, inner_sum, blockIsometry_pairing,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc (Fintype.card (Perm (Fin n)) : ℂ)
    (Fintype.card (Perm (Fin m)) : ℂ), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem blockIsometry_arrayReadout (n m : ℕ)
    (T : BiArray (Option (Fin n)) (Option (Fin m)))
    (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    blockIsometry π τ (arrayReadout n m T) =
      arrayReadout n m (fun u p => T (u ∘ optionCongr π) (p ∘ optionCongr τ)) := by
  ext x
  change T (pack x.1.1 (x.2.1 ∘ π)) (pack x.1.2 (x.2.2 ∘ τ)) =
    T (pack x.1.1 x.2.1 ∘ optionCongr π) (pack x.1.2 x.2.2 ∘ optionCongr τ)
  apply congrArg₂ T
  · funext z
    cases z <;> rfl
  · funext z
    cases z <;> rfl

def exchangeReadout (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex (n + 1) (m + 1))) :
    EuclideanSpace ℂ (OuterIndex (n + 1) (m + 1)) :=
  (regroupIsometry n m).symm (tau n m (regroupIsometry n m T))

theorem pack_swap (n : ℕ) (a : SpinIndex) (u : Fin (n + 1) → SpinIndex) :
    pack a u ∘ swap none (some (0 : Fin (n + 1))) = pack (u 0) (Fin.cons a (Fin.tail u)) := by
  funext z
  cases z with
  | none => simp [pack]
  | some i =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [pack]
    · simp [pack, swap_apply_def, Fin.tail]

/-- The tau in the original regrouped J-space is exactly the simultaneous
swap of the outer spin slots with the first old spin slots. -/
theorem exchangeReadout_original_array (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    exchangeReadout n m (outerReadout (n + 1) (m + 1) D) =
      arrayReadout (n + 1) (m + 1) (fun u p => originalArray (n + 1) (m + 1) D
        (u ∘ swap none (some (0 : Fin (n + 1)))) (p ∘ swap none (some (0 : Fin (m + 1))))) := by
  unfold exchangeReadout regroupIsometry
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  ext x
  change fullTensor (n + 1) (m + 1) (D (x.2.1 0, x.2.2 0))
      (Fin.cons x.1.1 (Fin.tail x.2.1), Fin.cons x.1.2 (Fin.tail x.2.2)) =
    originalArray (n + 1) (m + 1) D
      (pack x.1.1 x.2.1 ∘ swap none (some (0 : Fin (n + 1))))
      (pack x.1.2 x.2.2 ∘ swap none (some (0 : Fin (m + 1))))
  rw [pack_swap, pack_swap]
  rfl

theorem blockMean_exchange_fixed (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    blockMean (n + 1) (m + 1) (exchangeReadout n m (outerReadout (n + 1) (m + 1) D)) =
      arrayReadout (n + 1) (m + 1)
        (pairCompression (0 : Fin (n + 1)) (0 : Fin (m + 1)) (originalArray (n + 1) (m + 1) D)) := by
  rw [exchangeReadout_original_array]
  ext x
  simp only [blockMean, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, blockIsometry_arrayReadout]
  exact (pairCompression_expansion (0 : Fin (n + 1)) (0 : Fin (m + 1))
    (originalArray (n + 1) (m + 1) D) (pack x.1.1 x.2.1) (pack x.1.2 x.2.2)).symm

/-- C_n tensor C_m, computed on the original full-component readout. -/
def compressedPairReadout (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    EuclideanSpace ℂ (OuterIndex (n + 1) (m + 1)) :=
  arrayReadout (n + 1) (m + 1) (leftExchange (rightExchange (originalArray (n + 1) (m + 1) D)))

theorem blockMean_exchange_product (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    blockMean (n + 1) (m + 1) (exchangeReadout n m (outerReadout (n + 1) (m + 1) D)) =
      compressedPairReadout n m D := by
  rw [blockMean_exchange_fixed, original_pair_compression_eq]
  rfl

theorem Jtau_pairing_eq_product (n m : ℕ)
    (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inner ℂ (JReadout n m D) (tau n m (JReadout n m E)) =
      inner ℂ (outerReadout (n + 1) (m + 1) D) (compressedPairReadout n m E) := by
  calc
    _ = inner ℂ (outerReadout (n + 1) (m + 1) D)
        (exchangeReadout n m (outerReadout (n + 1) (m + 1) E)) := by
      rw [← regroup_outerReadout n m D, ← regroup_outerReadout n m E]
      exact (regroupIsometry n m).inner_map_eq_flip _ _
    _ = inner ℂ (outerReadout (n + 1) (m + 1) D)
        (blockMean (n + 1) (m + 1) (exchangeReadout n m (outerReadout (n + 1) (m + 1) E))) :=
      blockMean_pairing _ _ D _
    _ = _ := by rw [blockMean_exchange_product]

/-- The all-original-input Hermitian pairing form of
delta*delta = 2(1 - C_n tensor C_m), with the source's unhalved delta. -/
theorem delta_adjoint_pairing (n m : ℕ)
    (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inner ℂ (deltaReadout n m D) (deltaReadout n m E) =
      inner ℂ (outerReadout (n + 1) (m + 1) D)
        ((2 : ℂ) • (outerReadout (n + 1) (m + 1) E - compressedPairReadout n m E)) := by
  rw [deltaReadout_pairing, Jtau_pairing_eq_product, inner_smul_right, inner_sub_right]

end ProjectiveTwistorEinsteinGerms.ActualSpencerCompression
end
