module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerLaplacian

open FixedTangent Spinor Equiv FullTensorHermitianNorm NestedFreeProjection
open OuterExchangeCompression TwoSpinExchangeCompression ActualSpencerFullTensor ActualSpencerCompression

/-- Reconstruct the ORIGINAL tensor product from its independent symmetric
count records, holding both outer spin slots fixed. -/
def fromArray (n m : ℕ) (T : BiArray (Option (Fin n)) (Option (Fin m)))
    (a : Index) : MixedInput ℂ n m :=
  (mixedRecordLinearEquiv ℂ n m).symm (fun k =>
    T (pack a.1 (canonicalSlots k.1)) (pack a.2 (canonicalSlots k.2)))

theorem originalArray_fromArray (n m : ℕ)
    (T : BiArray (Option (Fin n)) (Option (Fin m)))
    (hl : ∀ (π : Perm (Fin n)) u p, T (u ∘ optionCongr π) p = T u p)
    (hr : ∀ (τ : Perm (Fin m)) u p, T u (p ∘ optionCongr τ) = T u p) :
    originalArray n m (fromArray n m T) = T := by
  funext u p
  unfold originalArray fromArray
  rw [mixedComponent_inverse]
  obtain ⟨π, hπ⟩ := exists_perm_of_onesCount_eq (u ∘ some)
    (canonicalSlots (onesCount (u ∘ some))) (by rw [onesCount_canonicalSlots])
  obtain ⟨τ, hτ⟩ := exists_perm_of_onesCount_eq (p ∘ some)
    (canonicalSlots (onesCount (p ∘ some))) (by rw [onesCount_canonicalSlots])
  have hu : pack (u none) (canonicalSlots (onesCount (u ∘ some))) = u ∘ optionCongr π := by
    funext z
    cases z with
    | none => rfl
    | some k => exact (congrFun hπ k).symm
  have hp : pack (p none) (canonicalSlots (onesCount (p ∘ some))) = p ∘ optionCongr τ := by
    funext z
    cases z with
    | none => rfl
    | some k => exact (congrFun hτ k).symm
  rw [hu, hp, hl, hr]

theorem innerAverage_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : OuterSpinSymmetrization.SlotArray (Option ι)) (π : Perm ι)
    (u : Option ι → SpinIndex) :
    innerAverage T (u ∘ optionCongr π) = innerAverage T u := by
  unfold innerAverage
  congr 1
  apply Fintype.sum_bijective (π * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun σ => ⟨π⁻¹ * σ, by simp⟩⟩
  intro σ
  apply congrArg T
  funext z
  cases z <;> rfl

theorem pairCompression_left_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ)
    (T : BiArray (Option ι) (Option κ)) (π : Perm ι)
    (u : Option ι → SpinIndex) (p : Option κ → SpinIndex) :
    pairCompression i j T (u ∘ optionCongr π) p = pairCompression i j T u p :=
  innerAverage_invariant (fun v => rightCompression j T (v ∘ swap none (some i)) p) π u

theorem pairCompression_right_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ)
    (T : BiArray (Option ι) (Option κ)) (τ : Perm κ)
    (u : Option ι → SpinIndex) (p : Option κ → SpinIndex) :
    pairCompression i j T u (p ∘ optionCongr τ) = pairCompression i j T u p := by
  unfold pairCompression leftCompression compressedExchange innerAverage
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact innerAverage_invariant
    (fun q => T ((u ∘ optionCongr π) ∘ swap none (some i)) (q ∘ swap none (some j))) τ p

def compressedPairInput (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  fromArray (n + 1) (m + 1)
    (pairCompression (0 : Fin (n + 1)) (0 : Fin (m + 1)) (originalArray (n + 1) (m + 1) D))

/-- The compressed C_n tensor C_m readout is in the ORIGINAL tensor space;
this range assertion is proved by explicit coordinate reconstruction. -/
theorem compressedPairInput_readout (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    outerReadout (n + 1) (m + 1) (compressedPairInput n m D) = compressedPairReadout n m D := by
  unfold compressedPairInput
  rw [← arrayReadout_original]
  rw [originalArray_fromArray _ _ _
    (pairCompression_left_invariant _ _ _) (pairCompression_right_invariant _ _ _)]
  rw [original_pair_compression_eq]
  rfl

theorem outerReadout_sub (n m : ℕ) (D E : Index → MixedInput ℂ n m) :
    outerReadout n m (D - E) = outerReadout n m D - outerReadout n m E := by
  ext x
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T x.2)
    ((fullTensor n m).map_sub (D x.1) (E x.1))

theorem outerReadout_smul (n m : ℕ) (c : ℂ) (D : Index → MixedInput ℂ n m) :
    outerReadout n m (c • D) = c • outerReadout n m D := by
  ext x
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T x.2)
    ((fullTensor n m).map_smul c (D x.1))

def spencerLaplacian (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    Index → MixedInput ℂ (n + 1) (m + 1) := (2 : ℂ) • (D - compressedPairInput n m D)

theorem spencerLaplacian_readout (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    outerReadout (n + 1) (m + 1) (spencerLaplacian n m D) =
      (2 : ℂ) • (outerReadout (n + 1) (m + 1) D - compressedPairReadout n m D) := by
  unfold spencerLaplacian
  rw [outerReadout_smul, outerReadout_sub, compressedPairInput_readout]

/-- The actual Spencer Laplacian on the ORIGINAL input family, identified
by its Hermitian pairing with EVERY original input. -/
theorem delta_adjoint_original (n m : ℕ)
    (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inner ℂ (deltaReadout n m D) (deltaReadout n m E) =
      inner ℂ (outerReadout (n + 1) (m + 1) D)
        (outerReadout (n + 1) (m + 1) (spencerLaplacian n m E)) := by
  rw [spencerLaplacian_readout]
  exact delta_adjoint_pairing n m D E

theorem spencerLaplacian_unique (n m : ℕ)
    (E F : Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ D : Index → MixedInput ℂ (n + 1) (m + 1),
      inner ℂ (deltaReadout n m D) (deltaReadout n m E) =
        inner ℂ (outerReadout (n + 1) (m + 1) D) (outerReadout (n + 1) (m + 1) F)) :
    F = spencerLaplacian n m E := by
  apply outerReadout_injective (n + 1) (m + 1)
  have hx (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
      inner ℂ (outerReadout (n + 1) (m + 1) D)
        (outerReadout (n + 1) (m + 1) F - outerReadout (n + 1) (m + 1) (spencerLaplacian n m E)) = 0 := by
    rw [inner_sub_right, ← h D, ← delta_adjoint_original]
    exact sub_self _
  have hz := hx (F - spencerLaplacian n m E)
  rw [outerReadout_sub] at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end ProjectiveTwistorEinsteinGerms.ActualSpencerLaplacian
end
