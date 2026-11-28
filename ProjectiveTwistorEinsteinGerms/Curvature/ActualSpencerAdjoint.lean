module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerLaplacian

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerAdjoint

open FixedTangent Spinor Equiv FullTensorHermitianNorm NestedFreeProjection
open ActualSpencerFullTensor ActualSpencerCompression ActualSpencerLaplacian
open TwoSpinExchangeCompression
open scoped BigOperators

theorem average_left_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray ι κ) (π : Perm ι) (u : ι → SpinIndex) (p : κ → SpinIndex) :
    average T (u ∘ π) p = average T u p := by
  classical
  unfold average
  congr 1
  apply Fintype.sum_bijective (π * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨π⁻¹ * σ, by simp⟩⟩
  intro σ
  apply Finset.sum_congr rfl
  intro τ _
  rfl

theorem average_right_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : BiArray ι κ) (τ : Perm κ) (u : ι → SpinIndex) (p : κ → SpinIndex) :
    average T u (p ∘ τ) = average T u p := by
  classical
  unfold average
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact Fintype.sum_bijective (τ * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨τ⁻¹ * σ, by simp⟩⟩ _ _ (fun _ => rfl)

theorem prefix_left_invariant (n m : ℕ)
    (T : BiArray (Option (Fin n)) (Option (Fin m))) (π : Perm (Fin n))
    (u : Option (Fin n) → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    prefixInnerAverage T (u ∘ optionCongr π) p = prefixInnerAverage T u p := by
  rw [prefixInnerAverage_apply, prefixInnerAverage_apply]
  change average (fun v w => T (pack (u none) v) (pack (p none) w))
    ((u ∘ some) ∘ π) (p ∘ some) = _
  exact average_left_invariant _ π _ _

theorem prefix_right_invariant (n m : ℕ)
    (T : BiArray (Option (Fin n)) (Option (Fin m))) (τ : Perm (Fin m))
    (u : Option (Fin n) → SpinIndex) (p : Option (Fin m) → SpinIndex) :
    prefixInnerAverage T u (p ∘ optionCongr τ) = prefixInnerAverage T u p := by
  rw [prefixInnerAverage_apply, prefixInnerAverage_apply]
  change average (fun v w => T (pack (u none) v) (pack (p none) w))
    (u ∘ some) ((p ∘ some) ∘ τ) = _
  exact average_right_invariant _ τ _ _

def ambientArray (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    BiArray (Option (Fin n)) (Option (Fin m)) := fun u p =>
  T ((u none, p none), (u ∘ some, p ∘ some))

theorem arrayReadout_ambientArray (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    arrayReadout n m (ambientArray n m T) = T := rfl

theorem blockMean_as_prefix (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    blockMean n m T = arrayReadout n m (prefixInnerAverage (ambientArray n m T)) := by
  calc
    _ = blockMean n m (arrayReadout n m (ambientArray n m T)) := by rw [arrayReadout_ambientArray]
    _ = _ := by
      ext x
      simp only [blockMean, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, blockIsometry_arrayReadout]
      change ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ))⁻¹ *
        (∑ π : Perm (Fin n), ∑ τ : Perm (Fin m), ambientArray n m T
          (pack x.1.1 x.2.1 ∘ optionCongr π) (pack x.1.2 x.2.2 ∘ optionCongr τ)) =
        prefixInnerAverage (ambientArray n m T) (pack x.1.1 x.2.1) (pack x.1.2 x.2.2)
      unfold prefixInnerAverage finiteReindexAverage
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, reindex]
      congr 1
      · simp only [Fintype.card_perm]
      · apply Finset.sum_congr (by ext; simp)
        intro π _
        apply Finset.sum_congr (by ext; simp)
        intro τ _
        rfl

/-- The original inner-symmetric input represented by its actual averaged
full-component matrix, without assuming a projection-range witness. -/
def blockInput (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    Index → MixedInput ℂ n m := fromArray n m (prefixInnerAverage (ambientArray n m T))

theorem blockInput_readout (n m : ℕ) (T : EuclideanSpace ℂ (OuterIndex n m)) :
    outerReadout n m (blockInput n m T) = blockMean n m T := by
  unfold blockInput
  rw [← arrayReadout_original]
  rw [originalArray_fromArray _ _ _ (prefix_left_invariant _ _ _) (prefix_right_invariant _ _ _)]
  exact (blockMean_as_prefix n m T).symm

/-- J* is the source's concrete regrouping inverse, original factorial inner
projection and actual mixed-record reconstruction. -/
def JAdjointInput (n m : ℕ) (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  blockInput (n + 1) (m + 1) ((regroupIsometry n m).symm A)

theorem JAdjoint_pairing (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1))
    (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    inner ℂ (JReadout n m D) A =
      inner ℂ (outerReadout (n + 1) (m + 1) D)
        (outerReadout (n + 1) (m + 1) (JAdjointInput n m A)) := by
  calc
    _ = inner ℂ (outerReadout (n + 1) (m + 1) D) ((regroupIsometry n m).symm A) := by
      rw [← regroup_outerReadout]
      exact (regroupIsometry n m).inner_map_eq_flip _ _
    _ = inner ℂ (outerReadout (n + 1) (m + 1) D)
        (blockMean (n + 1) (m + 1) ((regroupIsometry n m).symm A)) := blockMean_pairing _ _ D _
    _ = _ := by rw [← blockInput_readout]; rfl

theorem outer_pairing_ext (n m : ℕ) (F G : Index → MixedInput ℂ n m)
    (h : ∀ D : Index → MixedInput ℂ n m,
      inner ℂ (outerReadout n m D) (outerReadout n m F) =
        inner ℂ (outerReadout n m D) (outerReadout n m G)) : F = G := by
  apply outerReadout_injective n m
  have he := h (F - G)
  rw [outerReadout_sub] at he
  have hz : inner ℂ (outerReadout n m F - outerReadout n m G)
      (outerReadout n m F - outerReadout n m G) = 0 := by
    rw [inner_sub_right, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem outerReadout_add (n m : ℕ) (D E : Index → MixedInput ℂ n m) :
    outerReadout n m (D + E) = outerReadout n m D + outerReadout n m E := by
  ext x
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T x.2)
    ((fullTensor n m).map_add (D x.1) (E x.1))

theorem JAdjoint_add (n m : ℕ) (A B : EuclideanSpace ℂ (DoubleIndex n m)) :
    JAdjointInput n m (A + B) = JAdjointInput n m A + JAdjointInput n m B := by
  apply outer_pairing_ext (n + 1) (m + 1)
  intro D
  rw [outerReadout_add]
  simp only [← JAdjoint_pairing, inner_add_right]

theorem JAdjoint_smul (n m : ℕ) (c : ℂ) (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    JAdjointInput n m (c • A) = c • JAdjointInput n m A := by
  apply outer_pairing_ext (n + 1) (m + 1)
  intro D
  rw [outerReadout_smul]
  simp only [← JAdjoint_pairing, inner_smul_right]

theorem JAdjoint_J (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    JAdjointInput n m (JReadout n m D) = D := by
  apply outer_pairing_ext (n + 1) (m + 1)
  intro E
  rw [← JAdjoint_pairing, JReadout_inner]

theorem JAdjoint_delta (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    (2 : ℂ) • JAdjointInput n m (deltaReadout n m D) = spencerLaplacian n m D := by
  apply spencerLaplacian_unique n m D
  intro E
  rw [outerReadout_smul, inner_smul_right, ← JAdjoint_pairing]
  change inner ℂ (JReadout n m E - tau n m (JReadout n m E)) (deltaReadout n m D) =
    2 * inner ℂ (JReadout n m E) (deltaReadout n m D)
  rw [inner_sub_left, tau_selfadjoint, deltaReadout_antisymmetric, inner_neg_right]
  ring

theorem JAdjoint_norm_le (n m : ℕ) (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    ‖outerReadout (n + 1) (m + 1) (JAdjointInput n m A)‖ ≤ ‖A‖ := by
  have hp := JAdjoint_pairing n m (JAdjointInput n m A) A
  have hs : ‖outerReadout (n + 1) (m + 1) (JAdjointInput n m A)‖ ^ 2 ≤
      ‖outerReadout (n + 1) (m + 1) (JAdjointInput n m A)‖ * ‖A‖ := by
    calc
      _ = RCLike.re (inner ℂ (outerReadout (n + 1) (m + 1) (JAdjointInput n m A))
          (outerReadout (n + 1) (m + 1) (JAdjointInput n m A))) := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = RCLike.re (inner ℂ (JReadout n m (JAdjointInput n m A)) A) :=
        congrArg (fun z : ℂ => RCLike.re z) hp.symm
      _ ≤ ‖JReadout n m (JAdjointInput n m A)‖ * ‖A‖ := re_inner_le_norm _ _
      _ = _ := by rw [JReadout_norm]
  by_cases hz : ‖outerReadout (n + 1) (m + 1) (JAdjointInput n m A)‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hpos : 0 < ‖outerReadout (n + 1) (m + 1) (JAdjointInput n m A)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact le_of_mul_le_mul_left (by simpa only [pow_two] using hs) hpos

end ProjectiveTwistorEinsteinGerms.ActualSpencerAdjoint
end
