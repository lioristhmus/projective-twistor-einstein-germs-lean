module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorSlotHilbertBound
public import ProjectiveTwistorEinsteinGerms.Spinor.HighestSpinPolynomialAction
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedInput

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinGeneratorHilbert

open FixedTangent Spinor SpinConnectionAlgebra NestedFreeProjection TwoSpinSlotAction
open FullTensorHermitianNorm FullTensorSlotHilbertBound AveragedTensorDiagonal
open HighestSpinPolynomialAction JetSpinProjection NormalizedQGroupedInput
open scoped BigOperators

theorem average_original_tensor (n m : ℕ) (U : MixedInput ℂ n m) :
    average (tensorArray n m U) = tensorArray n m U := by
  rw [TwoSpinSlotAction.average_as_sum]
  funext s t
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, reindex,
    tensorArray, onesCount_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
      (Fintype.card (Equiv.Perm (Fin m)) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← mul_assoc (Fintype.card (Equiv.Perm (Fin n)) : ℂ)
    (Fintype.card (Equiv.Perm (Fin m)) : ℂ), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The SAME original normalized average and actual mixed tensor, on every input. -/
def mixedAction (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) : MixedInput ℂ n m :=
  averagedTensor n m (action A B (tensorArray n m U))

/-- The original symmetric image is preserved exactly; averaging introduces no norm cost. -/
theorem fullTensor_mixedAction (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    fullTensor n m (mixedAction A B n m U) = tensorAction A B (fullTensor n m U) := by
  ext k
  rcases k with ⟨s,t⟩
  change tensorArray n m (averagedTensor n m (action A B (tensorArray n m U))) s t = _
  rw [averagedTensor_components, ← action_average, average_original_tensor, tensorAction_apply]
  rfl

theorem fullNorm_mixedAction_le (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    fullNorm n m (mixedAction A B n m U) ≤
      ((n : ℝ) * ‖positiveOperator A‖ + (m : ℝ) * ‖positiveOperator B‖) * fullNorm n m U := by
  simpa only [fullNorm, fullTensor_mixedAction, Fintype.card_fin] using!
    tensorAction_norm_le A B (fullTensor n m U)

theorem original_plus_action_bound (A B : SpinMatrix) (r : ℕ) (U : FreePlus ℂ r) :
    fullNorm (r+4) r (plusInputAction A B r U) ≤
      (((r+4 : ℕ) : ℝ) * ‖positiveOperator A‖ + (r : ℝ) * ‖positiveOperator B‖) *
        fullNorm (r+4) r U := by
  rw [plusInputAction_averaged]
  exact fullNorm_mixedAction_le A B (r+4) r U

theorem original_minus_action_bound (A B : SpinMatrix) (r : ℕ) (U : FreeMinus ℂ r) :
    fullNorm r (r+4) (minusInputAction A B r U) ≤
      ((r : ℝ) * ‖positiveOperator A‖ + ((r+4 : ℕ) : ℝ) * ‖positiveOperator B‖) *
        fullNorm r (r+4) U := by
  rw [minusInputAction_averaged]
  exact fullNorm_mixedAction_le A B r (r+4) U

/-- The genuine two chiral generators; the prescribed Lambda has zero infinitesimal action. -/
def groupedGenerator (A B : SpinMatrix) (r : ℕ) (X : GroupedInput r) : GroupedInput r :=
  ((plusInputAction A B r X.1.1, minusInputAction A B r X.1.2),0)

def rankBound (A B : SpinMatrix) (r : ℕ) : ℝ :=
  (2*(r : ℝ)+4) * max ‖positiveOperator A‖ ‖positiveOperator B‖

theorem rankBound_nonneg (A B : SpinMatrix) (r : ℕ) : 0 ≤ rankBound A B r := by
  unfold rankBound
  positivity

/-- ALL ranks, BOTH original spin blocks and Lambda, in the original ORTHOGONAL norm.
No block-count prefactor and no coordinate-supremum replacement are introduced. -/
theorem original_grouped_generator_bound (A B : SpinMatrix) (r : ℕ) (X : GroupedInput r) :
    groupedNorm r (groupedGenerator A B r X) ≤ rankBound A B r * groupedNorm r X := by
  let a := ‖positiveOperator A‖
  let b := ‖positiveOperator B‖
  let c := max a b
  have ha : a ≤ c := le_max_left _ _
  have hb : b ≤ c := le_max_right _ _
  have hpcoeff : (((r+4 : ℕ) : ℝ) * a + (r : ℝ) * b) ≤ rankBound A B r := by
    calc
      _ ≤ ((r+4 : ℕ) : ℝ) * c + (r : ℝ) * c :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ (r+4 : ℕ)))
          (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r))
      _ = _ := by dsimp [rankBound, c, a, b]; push_cast; ring
  have hmcoeff : ((r : ℝ) * a + ((r+4 : ℕ) : ℝ) * b) ≤ rankBound A B r := by
    calc
      _ ≤ (r : ℝ) * c + ((r+4 : ℕ) : ℝ) * c :=
        add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r))
          (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (r+4 : ℕ)))
      _ = _ := by dsimp [rankBound, c, a, b]; push_cast; ring
  have hp := (original_plus_action_bound A B r X.1.1).trans
    (mul_le_mul_of_nonneg_right hpcoeff (fullNorm_nonneg (r+4) r X.1.1))
  have hm := (original_minus_action_bound A B r X.1.2).trans
    (mul_le_mul_of_nonneg_right hmcoeff (fullNorm_nonneg r (r+4) X.1.2))
  have hp2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg (rankBound_nonneg A B r) (fullNorm_nonneg _ _ _))).mpr hp
  have hm2 := (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg (rankBound_nonneg A B r) (fullNorm_nonneg _ _ _))).mpr hm
  have hs : 0 ≤ ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hout : groupedNorm r (groupedGenerator A B r X) ^ 2 =
      fullNorm (r+4) r (plusInputAction A B r X.1.1) ^ 2 +
        fullNorm r (r+4) (minusInputAction A B r X.1.2) ^ 2 := by
    rw [groupedNorm_sq]
    simp [groupedGenerator]
  apply (sq_le_sq₀ (groupedNorm_nonneg _ _)
    (mul_nonneg (rankBound_nonneg A B r) (groupedNorm_nonneg _ _))).mp
  calc
    _ = _ := hout
    _ ≤ (rankBound A B r * fullNorm (r+4) r X.1.1) ^ 2 +
        (rankBound A B r * fullNorm r (r+4) X.1.2) ^ 2 := add_le_add hp2 hm2
    _ = rankBound A B r ^ 2 * (fullNorm (r+4) r X.1.1 ^ 2 + fullNorm r (r+4) X.1.2 ^ 2) := by ring
    _ ≤ rankBound A B r ^ 2 * (fullNorm (r+4) r X.1.1 ^ 2 + fullNorm r (r+4) X.1.2 ^ 2 +
        ∑ k : ScalarIndex r, ‖X.2 k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (sq_nonneg _)
    _ = _ := by rw [mul_pow, groupedNorm_sq]

end ProjectiveTwistorEinsteinGerms.OriginalSpinGeneratorHilbert
