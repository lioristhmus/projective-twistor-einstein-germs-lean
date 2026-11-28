module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQFullInputGeometricBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQPaperOperatorNorm

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open NormalizedSpencerCoefficientRecurrence NormalizedQDegreeWeight
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQQuantitativeAllRanks NormalizedQFullInputGeometricBounds
open FullTensorHermitianNorm ABCRawRestoration
open scoped BigOperators

/-- Contract the original outer derivative direction. Its auxiliary
Hermitian norm is the Euclidean norm in the four fixed spin-pair bases.
No tensor norm instance or original full-slot multiplicity is changed. -/
theorem norm_direction_contract (n m : ℕ) (a : EuclideanSpace ℂ Index)
    (D : Index → MixedInput ℂ n m) :
    fullNorm n m (∑ i, a i • D i) ≤ ‖a‖ * ‖outerTensor n m D‖ := by
  let x : EuclideanSpace ℝ Index := WithLp.toLp 2 (fun i => ‖a i‖)
  let y : EuclideanSpace ℝ Index := WithLp.toLp 2 (fun i => fullNorm n m (D i))
  have hx : ‖x‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, x]
  have hy : ‖y‖ = ‖outerTensor n m D‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, outerTensor_norm_sq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖fullNorm n m (D i)‖ ^ 2 = fullNorm n m (D i) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (fullNorm_nonneg n m (D i))]
  have hxy := real_inner_le_norm x y
  simp only [PiLp.inner_apply, Real.inner_apply] at hxy
  change (∑ i, ‖a i‖ * fullNorm n m (D i)) ≤ ‖x‖ * ‖y‖ at hxy
  rw [hx, hy] at hxy
  change ‖fullTensor n m (∑ i, a i • D i)‖ ≤ _
  rw [map_sum]
  simp_rw [map_smul]
  exact (norm_sum_le _ _).trans (by simpa only [norm_smul, fullNorm] using hxy)

/-- The standard unit-ball supremum for the ORIGINAL full Hermitian
input/output norms, including a norm-at-most-one derivative direction.
The supplied B is multilinear on ALL original independent full tensors. -/
def operatorValues {d : ℕ} (p q : Fin d → ℕ) (n m : ℕ)
    (B : MultilinearMap ℂ (fun i => MixedInput ℂ (p i) (q i))
      (Index → MixedInput ℂ n m)) : Set ℝ :=
  {v | ∃ (a : EuclideanSpace ℂ Index) (V : ∀ i, MixedInput ℂ (p i) (q i)),
    ‖a‖ ≤ 1 ∧ (∀ i, fullNorm (p i) (q i) (V i) ≤ 1) ∧
      v = fullNorm n m (∑ j, a j • B V j)}

def operatorNorm {d : ℕ} (p q : Fin d → ℕ) (n m : ℕ)
    (B : MultilinearMap ℂ (fun i => MixedInput ℂ (p i) (q i))
      (Index → MixedInput ℂ n m)) : ℝ := sSup (operatorValues p q n m B)

theorem operatorValues_nonempty {d : ℕ} (p q : Fin d → ℕ) (n m : ℕ)
    (B : MultilinearMap ℂ (fun i => MixedInput ℂ (p i) (q i))
      (Index → MixedInput ℂ n m)) : (operatorValues p q n m B).Nonempty := by
  refine ⟨0, 0, (fun _ => 0), by simp, ?_, ?_⟩
  · intro i
    simp [fullNorm]
  · simp [fullNorm]

/-- Unit-ball operator bound from an ALL-input estimate, with the same
norms and constant; no pure/diagonal-input characterization is used. -/
theorem operatorNorm_le {d : ℕ} (p q : Fin d → ℕ) (n m : ℕ)
    (B : MultilinearMap ℂ (fun i => MixedInput ℂ (p i) (q i))
      (Index → MixedInput ℂ n m)) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ (a : EuclideanSpace ℂ Index) (V : ∀ i, MixedInput ℂ (p i) (q i)),
      fullNorm n m (∑ j, a j • B V j) ≤
        C * ‖a‖ * ∏ i, fullNorm (p i) (q i) (V i)) :
    operatorNorm p q n m B ≤ C := by
  apply csSup_le (operatorValues_nonempty p q n m B)
  rintro v ⟨a, V, ha, hV, rfl⟩
  have hp : (∏ i, fullNorm (p i) (q i) (V i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => fullNorm_nonneg (p i) (q i) (V i)) (fun i _ => hV i)
  calc
    _ ≤ C * ‖a‖ * ∏ i, fullNorm (p i) (q i) (V i) := hB a V
    _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hp
      (Finset.prod_nonneg (fun i _ => fullNorm_nonneg (p i) (q i) (V i))) (by positivity)
    _ = C := by ring

/-- The actual ordered positive coefficient, retaining all four outer
derivative components. This adds no representation or mass premise. -/
def positiveMap {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    MultilinearMap ℂ (fun i => MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
      (Index → MixedInput ℂ (r + 4) r) :=
  MultilinearMap.pi (fun a => orderedCoefficient z (r + 4) r
    (fun k => NormalizedSpencerCore.recursiveWord a r (0, k)))

def negativeMap {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    MultilinearMap ℂ (fun i => MixedInput ℂ (leftValence (z i)) (rightValence (z i)))
      (Index → MixedInput ℂ r (r + 4)) :=
  MultilinearMap.pi (fun a => orderedCoefficient z r (r + 4)
    (fun k => NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))))

def coefficientConstant {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) : ℝ :=
  baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
    ((r + 1).factorial : ℝ) / factorialWeight z

theorem coefficientConstant_nonneg {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    0 ≤ coefficientConstant z r := by
  have ha := baseConstant_pos
  have hb := geometricBase_pos
  have hf := factorialWeight_pos z
  unfold coefficientConstant
  positivity

/-- Original positive coefficient at every independent full input and
every derivative direction, in the ORIGINAL full Hermitian norms. -/
theorem positive_direction_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3)
    (a : EuclideanSpace ℂ Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    fullNorm (r + 5) (r + 1) (∑ j, a j • positiveMap z (r + 1) V j) ≤
      coefficientConstant z r * ‖a‖ *
        ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i) := by
  calc
    _ ≤ ‖a‖ * ‖outerTensor (r + 5) (r + 1)
        (fun j => positiveCoefficient z (r + 1) V j)‖ := norm_direction_contract _ _ a _
    _ ≤ ‖a‖ * (coefficientConstant z r *
        ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i)) :=
      mul_le_mul_of_nonneg_left (positive_full_input_bound z r hw V) (norm_nonneg a)
    _ = _ := by ring

theorem negative_direction_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3)
    (a : EuclideanSpace ℂ Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    fullNorm (r + 1) (r + 5) (∑ j, a j • negativeMap z (r + 1) V j) ≤
      coefficientConstant z r * ‖a‖ *
        ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i) := by
  calc
    _ ≤ ‖a‖ * ‖outerTensor (r + 1) (r + 5)
        (fun j => negativeCoefficient z (r + 1) V j)‖ := norm_direction_contract _ _ a _
    _ ≤ ‖a‖ * (coefficientConstant z r *
        ∏ i, fullNorm (leftValence (z i)) (rightValence (z i)) (V i)) :=
      mul_le_mul_of_nonneg_left (negative_full_input_bound z r hw V) (norm_nonneg a)
    _ = _ := by ring

/-- B.4's typed positive operator bound,including the unit derivative
direction and ALL independent original full input tensors. -/
theorem positive_operatorNorm_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3) :
    operatorNorm (fun i => leftValence (z i)) (fun i => rightValence (z i))
      (r + 5) (r + 1) (positiveMap z (r + 1)) ≤ coefficientConstant z r :=
  operatorNorm_le _ _ _ _ _ _ (coefficientConstant_nonneg z r) (positive_direction_bound z r hw)

theorem negative_operatorNorm_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3) :
    operatorNorm (fun i => leftValence (z i)) (fun i => rightValence (z i))
      (r + 1) (r + 5) (negativeMap z (r + 1)) ≤ coefficientConstant z r :=
  operatorNorm_le _ _ _ _ _ _ (coefficientConstant_nonneg z r) (negative_direction_bound z r hw)

end ProjectiveTwistorEinsteinGerms.NormalizedQPaperOperatorNorm
end
