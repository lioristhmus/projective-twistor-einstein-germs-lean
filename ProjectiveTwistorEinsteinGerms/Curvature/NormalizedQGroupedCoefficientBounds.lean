module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedInput
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPaperOperatorNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQGroupedCoefficientBounds

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs NormalizedQDegreeWeight
open NormalizedQGroupedInput NormalizedQPaperOperatorNorm
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQQuantitativeAllRanks FullTensorHermitianNorm
open scoped BigOperators

def choiceWord {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3) : Fin d → RecordVariable :=
  fun i => typedVariable (j i) (c i)

def Available {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3) : Prop :=
  ∀ i, c i ≠ 2 ∨ j i = 0

def typedInputs {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3)
    (X : ∀ i, GroupedInput (j i)) :
    ∀ i, MixedInput ℂ (leftValence (choiceWord j c i)) (rightValence (choiceWord j c i)) :=
  fun i => typedProjection (j i) (c i) (X i)

def orderFactorial {d : ℕ} (j : Fin d → ℕ) : ℝ := ∏ i, ((j i).factorial : ℝ)

theorem orderFactorial_pos {d : ℕ} (j : Fin d → ℕ) : 0 < orderFactorial j :=
  Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (j i)))

def typedBudget {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : ℝ :=
  baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
    ((r + 1).factorial : ℝ) / orderFactorial j

theorem typedBudget_nonneg {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : 0 ≤ typedBudget j r := by
  have ha := baseConstant_pos
  have hb := geometricBase_pos
  have hf := orderFactorial_pos j
  unfold typedBudget
  positivity

theorem choice_budget {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3) (r : ℕ)
    (hc : Available j c) : coefficientConstant (choiceWord j c) r = typedBudget j r := by
  have hf : factorialWeight (choiceWord j c) = orderFactorial j := by
    unfold factorialWeight orderFactorial
    apply Finset.prod_congr rfl
    intro i _
    rw [show recordOrder (choiceWord j c i) = j i from typedVariable_order (j i) (c i) (hc i)]
  unfold coefficientConstant typedBudget
  rw [hf]

theorem choice_order_sum {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3)
    (hc : Available j c) : (∑ i, recordOrder (choiceWord j c i)) = ∑ i, j i := by
  apply Finset.sum_congr rfl
  intro i _
  exact typedVariable_order (j i) (c i) (hc i)

/-- An unavailable positive-order scalar choice annihilates the ACTUAL
multilinear coefficient on all independent grouped inputs. -/
theorem typed_map_zero_of_inactive {d : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (j : Fin d → ℕ) (c : Fin d → Fin 3) (hc : ¬ Available j c)
    (B : MultilinearMap ℂ (fun i => MixedInput ℂ
      (leftValence (choiceWord j c i)) (rightValence (choiceWord j c i))) M)
    (X : ∀ i, GroupedInput (j i)) : B (typedInputs j c X) = 0 := by
  classical
  simp only [Available,not_forall,not_or,not_not] at hc
  obtain ⟨i, hi, hj⟩ := hc
  apply B.map_coord_zero i
  change typedProjection (j i) (c i) (X i) = 0
  have hz (k : Fin 3) (hk : k = 2) : typedProjection (j i) k (X i) = 0 := by
    subst k
    exact typedProjection_inactive (j i) hj (X i)
  exact hz (c i) hi

theorem projected_product_le {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3)
    (X : ∀ i, GroupedInput (j i)) :
    (∏ i, fullNorm (leftValence (choiceWord j c i)) (rightValence (choiceWord j c i))
      (typedInputs j c X i)) ≤ ∏ i, groupedNorm (j i) (X i) :=
  Finset.prod_le_prod₀ (fun _i _ => fullNorm_nonneg _ _ _) (fun i _ =>
    typedProjection_norm_le (j i) (c i) (X i))

theorem fullNorm_sum_le {ι : Type*} [Fintype ι] (n m : ℕ)
    (F : ι → MixedInput ℂ n m) :
    fullNorm n m (∑ i, F i) ≤ ∑ i, fullNorm n m (F i) := by
  unfold fullNorm
  rw [map_sum]
  exact norm_sum_le _ _


/-- Actual positive typed contribution after the original grouped projections.
Available choices use the original mass-derived estimate;unavailable ones vanish. -/
theorem positive_choice_bound {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3) (r : ℕ)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) :
    fullNorm (r + 5) (r + 1)
      (∑ h, a h • positiveMap (choiceWord j c) (r + 1) (typedInputs j c X) h) ≤
      typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) := by
  classical
  by_cases hc : Available j c
  · have ht := positive_direction_bound (choiceWord j c) r (by
      rw [choice_order_sum j c hc]
      exact hw) a (typedInputs j c X)
    rw [choice_budget j c r hc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (projected_product_le j c X)
      (mul_nonneg (typedBudget_nonneg j r) (norm_nonneg a)))
  · have hz := typed_map_zero_of_inactive j c hc (positiveMap (choiceWord j c) (r + 1)) X
    rw [hz]
    simp only [Pi.zero_apply,smul_zero,Finset.sum_const_zero]
    have hn : 0 ≤ typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) :=
      mul_nonneg (mul_nonneg (typedBudget_nonneg j r) (norm_nonneg a))
      (Finset.prod_nonneg (fun i _ => groupedNorm_nonneg (j i) (X i)))
    simpa only [fullNorm,map_zero,norm_zero] using hn

/-- Sum the actual typed multilinear coefficients over the three choices
at each ORIGINAL ordered occurrence. Unavailable scalar choices are zero. -/
def positiveGroupedMap {d : ℕ} (j : Fin d → ℕ) (r : ℕ) :
    MultilinearMap ℂ (fun i => GroupedInput (j i))
      (Index → MixedInput ℂ (r + 4) r) :=
  ∑ c : Fin d → Fin 3, (positiveMap (choiceWord j c) r).compLinearMap
    (fun i => typedProjection (j i) (c i))

theorem positiveGroupedMap_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (X : ∀ i, GroupedInput (j i)) :
    positiveGroupedMap j r X =
      ∑ c : Fin d → Fin 3, positiveMap (choiceWord j c) r (typedInputs j c X) := by
  simp only [positiveGroupedMap,sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rfl

theorem positive_grouped_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) :
    fullNorm (r + 5) (r + 1) (∑ h, a h • positiveGroupedMap j (r + 1) X h) ≤
      (3 : ℝ) ^ d * typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) := by
  classical
  rw [positiveGroupedMap_apply]
  simp only [Finset.sum_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ c : Fin d → Fin 3, fullNorm (r + 5) (r + 1)
        (∑ h, a h • positiveMap (choiceWord j c) (r + 1) (typedInputs j c X) h) :=
      fullNorm_sum_le _ _ _
    _ ≤ ∑ _c : Fin d → Fin 3, typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) :=
      Finset.sum_le_sum (fun c _ => positive_choice_bound j c r hw a X)
    _ = _ := by simp [mul_assoc]


/-- Actual negative typed contribution after the original grouped projections.
Available choices use the original mass-derived estimate;unavailable ones vanish. -/
theorem negative_choice_bound {d : ℕ} (j : Fin d → ℕ) (c : Fin d → Fin 3) (r : ℕ)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) :
    fullNorm (r + 1) (r + 5)
      (∑ h, a h • negativeMap (choiceWord j c) (r + 1) (typedInputs j c X) h) ≤
      typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) := by
  classical
  by_cases hc : Available j c
  · have ht := negative_direction_bound (choiceWord j c) r (by
      rw [choice_order_sum j c hc]
      exact hw) a (typedInputs j c X)
    rw [choice_budget j c r hc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (projected_product_le j c X)
      (mul_nonneg (typedBudget_nonneg j r) (norm_nonneg a)))
  · have hz := typed_map_zero_of_inactive j c hc (negativeMap (choiceWord j c) (r + 1)) X
    rw [hz]
    simp only [Pi.zero_apply,smul_zero,Finset.sum_const_zero]
    have hn : 0 ≤ typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) :=
      mul_nonneg (mul_nonneg (typedBudget_nonneg j r) (norm_nonneg a))
      (Finset.prod_nonneg (fun i _ => groupedNorm_nonneg (j i) (X i)))
    simpa only [fullNorm,map_zero,norm_zero] using hn

/-- Sum the actual typed multilinear coefficients over the three choices
at each ORIGINAL ordered occurrence. Unavailable scalar choices are zero. -/
def negativeGroupedMap {d : ℕ} (j : Fin d → ℕ) (r : ℕ) :
    MultilinearMap ℂ (fun i => GroupedInput (j i))
      (Index → MixedInput ℂ r (r + 4)) :=
  ∑ c : Fin d → Fin 3, (negativeMap (choiceWord j c) r).compLinearMap
    (fun i => typedProjection (j i) (c i))

theorem negativeGroupedMap_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (X : ∀ i, GroupedInput (j i)) :
    negativeGroupedMap j r X =
      ∑ c : Fin d → Fin 3, negativeMap (choiceWord j c) r (typedInputs j c X) := by
  simp only [negativeGroupedMap,sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rfl

theorem negative_grouped_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) :
    fullNorm (r + 1) (r + 5) (∑ h, a h • negativeGroupedMap j (r + 1) X h) ≤
      (3 : ℝ) ^ d * typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) := by
  classical
  rw [negativeGroupedMap_apply]
  simp only [Finset.sum_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ c : Fin d → Fin 3, fullNorm (r + 1) (r + 5)
        (∑ h, a h • negativeMap (choiceWord j c) (r + 1) (typedInputs j c X) h) :=
      fullNorm_sum_le _ _ _
    _ ≤ ∑ _c : Fin d → Fin 3, typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) :=
      Finset.sum_le_sum (fun c _ => negative_choice_bound j c r hw a X)
    _ = _ := by simp [mul_assoc]


/-- One conversion only:both output chiralities and at most3^d inputs. -/
def groupedA : ℝ := 18 * baseConstant
def groupedB : ℝ := 3 * geometricBase

theorem groupedA_pos : 0 < groupedA := mul_pos (by norm_num) baseConstant_pos
theorem groupedB_pos : 0 < groupedB := mul_pos (by norm_num) geometricBase_pos

theorem absorb_type_choices (d : ℕ) (hd : 2 ≤ d) :
    2 * (3 : ℝ) ^ d * baseConstant * geometricBase ^ (d - 2) =
      groupedA * groupedB ^ (d - 2) := by
  have hp : (3 : ℝ) ^ d = 9 * (3 : ℝ) ^ (d - 2) := by
    calc
      _ = (3 : ℝ) ^ ((d - 2) + 2) := congrArg (fun n : ℕ => (3 : ℝ) ^ n) (by omega)
      _ = _ := by rw [pow_add]; ring
  rw [hp]
  unfold groupedA groupedB
  rw [mul_pow]
  ring

def groupedBudget {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : ℝ :=
  groupedA * groupedB ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
    ((r + 1).factorial : ℝ) / orderFactorial j

theorem groupedBudget_nonneg {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : 0 ≤ groupedBudget j r := by
  have ha := groupedA_pos
  have hb := groupedB_pos
  have hf := orderFactorial_pos j
  unfold groupedBudget
  positivity

theorem grouped_budget_conversion {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d) :
    2 * (3 : ℝ) ^ d * typedBudget j r = groupedBudget j r := by
  unfold typedBudget groupedBudget
  calc
    _ = (2 * (3 : ℝ) ^ d * baseConstant * geometricBase ^ (d - 2)) *
        ((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ) / orderFactorial j := by ring
    _ = _ := by rw [absorb_type_choices d hd]

def pairLinear (r : ℕ) :
    (MixedInput ℂ (r + 4) r × MixedInput ℂ r (r + 4)) →ₗ[ℂ] GroupedInput r :=
  (LinearMap.id).prod (0 : _ →ₗ[ℂ] (ScalarIndex r → ℂ))

def directionLinear (n m : ℕ) (a : EuclideanSpace ℂ Index) :
    (Index → MixedInput ℂ n m) →ₗ[ℂ] MixedInput ℂ n m :=
  ∑ h, a h • LinearMap.proj h

/-- The grouped ordered multilinear coefficient of the constructed actual
typed expansion;its scalar output derivative is zero. Original-Q polynomial
reconstruction of this grouped presentation is audited separately. -/
def groupedCoefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : EuclideanSpace ℂ Index) :
    MultilinearMap ℂ (fun i => GroupedInput (j i)) (GroupedInput r) :=
  (pairLinear r).compMultilinearMap
    (((directionLinear (r + 4) r a).compMultilinearMap (positiveGroupedMap j r)).prod
      ((directionLinear r (r + 4) a).compMultilinearMap (negativeGroupedMap j r)))

theorem groupedCoefficient_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (a : EuclideanSpace ℂ Index) (X : ∀ i, GroupedInput (j i)) :
    groupedCoefficient j r a X = pairInput r
      (∑ h, a h • positiveGroupedMap j r X h)
      (∑ h, a h • negativeGroupedMap j r X h) := by
  simp [groupedCoefficient,directionLinear,pairLinear,pairInput]

/-- Actual grouped multilinear map on ALL independent grouped inputs,
with the original direct-sum Hermitian norms and arbitrary tangent direction.
Exactly one conversion a0=18a,b0=3b;no 1/d! or input-order quotient. -/
theorem grouped_full_input_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) :
    groupedNorm (r + 1) (groupedCoefficient j (r + 1) a X) ≤
      groupedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) := by
  rw [groupedCoefficient_apply]
  calc
    _ ≤ fullNorm (r + 5) (r + 1) (∑ h, a h • positiveGroupedMap j (r + 1) X h) +
        fullNorm (r + 1) (r + 5) (∑ h, a h • negativeGroupedMap j (r + 1) X h) :=
      pair_norm_le _ _ _
    _ ≤ ((3 : ℝ) ^ d * typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i)) +
        ((3 : ℝ) ^ d * typedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i)) :=
      add_le_add (positive_grouped_bound j r hw a X) (negative_grouped_bound j r hw a X)
    _ = (2 * (3 : ℝ) ^ d * typedBudget j r) * ‖a‖ *
        ∏ i, groupedNorm (j i) (X i) := by ring
    _ = _ := by rw [grouped_budget_conversion j r hd]

theorem grouped_unit_ball_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) (a : EuclideanSpace ℂ Index)
    (X : ∀ i, GroupedInput (j i)) (ha : ‖a‖ ≤ 1)
    (hX : ∀ i, groupedNorm (j i) (X i) ≤ 1) :
    groupedNorm (r + 1) (groupedCoefficient j (r + 1) a X) ≤ groupedBudget j r := by
  have hp : (∏ i, groupedNorm (j i) (X i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => groupedNorm_nonneg (j i) (X i)) (fun i _ => hX i)
  calc
    _ ≤ groupedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (X i) :=
      grouped_full_input_bound j r hd hw a X
    _ ≤ (groupedBudget j r * 1) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (groupedBudget_nonneg j r)) hp
        (Finset.prod_nonneg (fun i _ => groupedNorm_nonneg (j i) (X i)))
        (by simpa only [mul_one] using groupedBudget_nonneg j r)
    _ = _ := by ring

def groupedOperatorValues {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : Set ℝ :=
  {v | ∃ (a : EuclideanSpace ℂ Index) (X : ∀ i, GroupedInput (j i)),
    ‖a‖ ≤ 1 ∧ (∀ i, groupedNorm (j i) (X i) ≤ 1) ∧
      v = groupedNorm r (groupedCoefficient j r a X)}

def groupedOperatorNorm {d : ℕ} (j : Fin d → ℕ) (r : ℕ) : ℝ :=
  sSup (groupedOperatorValues j r)

theorem groupedOperatorValues_nonempty {d : ℕ} (j : Fin d → ℕ) (r : ℕ) :
    (groupedOperatorValues j r).Nonempty := by
  refine ⟨groupedNorm r (groupedCoefficient j r 0 (fun _ => 0)),0,(fun _ => 0),by simp,?_,rfl⟩
  intro i
  simp [groupedNorm]

theorem groupedOperatorNorm_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i) + 2 * d = (r + 1) + 3) :
    groupedOperatorNorm j (r + 1) ≤ groupedBudget j r := by
  apply csSup_le (groupedOperatorValues_nonempty j (r + 1))
  rintro v ⟨a,X,ha,hX,rfl⟩
  exact grouped_unit_ball_bound j r hd hw a X ha hX

end ProjectiveTwistorEinsteinGerms.NormalizedQGroupedCoefficientBounds
end

