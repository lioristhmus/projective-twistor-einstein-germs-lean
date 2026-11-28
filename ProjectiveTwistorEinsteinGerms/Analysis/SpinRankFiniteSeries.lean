module

public import ProjectiveTwistorEinsteinGerms.Analysis.GroupedSpinTensorCML
public import ProjectiveTwistorEinsteinGerms.Analysis.WeightedRecordRankMaps
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalFiniteSeriesNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpinRankFiniteSeries

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open HilbertTensorSlotMultilinear GroupedSpinTensorCML WeightedRecordRankMaps
open FiniteSeriesNormCalculus DirectionalFiniteSeriesNorm
open scoped BigOperators ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem const_hasBound (c : F) : HasBound (𝕜 := ℂ) (fun _ : E => c) ‖c‖ := by
  refine ⟨constFormalMultilinearSeries ℂ E c,1,⟨hasFPowerSeriesOnBall_const,?_⟩,?_⟩
  · intro n hn
    exact constFormalMultilinearSeries_apply_of_nonzero (by omega)
  · rw [tsum_eq_single 0 (fun n hn => by
      rw [constFormalMultilinearSeries_apply_of_nonzero hn,norm_zero])]
    rw [constFormalMultilinearSeries_apply_zero,ContinuousMultilinearMap.uncurry0_norm]

theorem affine_hasBound (c : F) (L : E →L[ℂ] F) :
    HasBound (𝕜 := ℂ) (fun y => c+L y) (‖c‖+‖L‖) :=
  hasBound_add (const_hasBound c) (hasBound_linear L)

abbrev OperatorPair := Operator × Operator
abbrev Parameter (R : ℝ) := OperatorPair × Record R

def swapPair : OperatorPair →L[ℂ] OperatorPair :=
  (ContinuousLinearMap.snd ℂ Operator Operator).prod (ContinuousLinearMap.fst ℂ Operator Operator)

theorem swapPair_norm_le : ‖swapPair‖ ≤ 1 := by
  apply swapPair.opNorm_le_bound zero_le_one
  intro p
  change max ‖p.2‖ ‖p.1‖ ≤ 1*max ‖p.1‖ ‖p.2‖
  rw [one_mul,max_comm]

def operatorSlope (R delta : ℝ) : Parameter R →L[ℂ] OperatorPair :=
  (delta : ℂ) • ContinuousLinearMap.fst ℂ OperatorPair (Record R)

theorem operatorSlope_norm_le (R delta : ℝ) (hd : 0 ≤ delta) : ‖operatorSlope R delta‖ ≤ delta := by
  apply (operatorSlope R delta).opNorm_le_bound hd
  intro y
  change ‖(delta : ℂ) • y.1‖ ≤ delta*‖y‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (norm_fst_le y) hd

def rankSlope (R mu : ℝ) (r : ℕ) : Parameter R →L[ℂ] Fiber r :=
  (mu : ℂ) • (rankRead R r).comp (ContinuousLinearMap.snd ℂ OperatorPair (Record R))

theorem rankSlope_norm_le (R mu : ℝ) (hm : 0 ≤ mu) (r : ℕ) : ‖rankSlope R mu r‖ ≤ mu := by
  apply (rankSlope R mu r).opNorm_le_bound hm
  intro y
  change ‖(mu : ℂ) • rankRead R r y.2‖ ≤ mu*‖y‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left ((rankRead_bound R r y.2).trans (norm_snd_le y)) hm

/-- The ACTUAL independent slots of the matrix/Record parameter,without physical-rank decoding. -/
def parameterSlots (R : ℝ) (r : ℕ) (p : Parameter R) : ∀ s, GroupSlot r s
  | .inl (.inl _) => p.1
  | .inl (.inr _) => swapPair p.1
  | .inr _ => rankRead R r p.2

def affineParameter (R : ℝ) (p0 : OperatorPair) (X0 : Record R) (delta mu : ℝ)
    (y : Parameter R) : Parameter R := (p0+(delta : ℂ) • y.1,X0+(mu : ℂ) • y.2)

def slotBudget (r : ℕ) (K M delta mu : ℝ) : Position r ⊕ Unit → ℝ
  | .inl _ => K+delta
  | .inr _ => M+mu

theorem pair_affine_hasBound (R : ℝ) (p0 : OperatorPair) (K delta : ℝ)
    (hp : ‖p0‖ ≤ K) (hd : 0 ≤ delta) :
    HasBound (𝕜 := ℂ) (fun y : Parameter R => p0+(delta : ℂ) • y.1) (K+delta) :=
  hasBound_mono (affine_hasBound p0 (operatorSlope R delta))
    (add_le_add hp (operatorSlope_norm_le R delta hd))

theorem rank_affine_hasBound (R : ℝ) (X0 : Record R) (M mu : ℝ)
    (hX : ‖X0‖ ≤ M) (hm : 0 ≤ mu) (r : ℕ) :
    HasBound (𝕜 := ℂ) (fun y : Parameter R => rankRead R r (X0+(mu : ℂ) • y.2)) (M+mu) := by
  have h := hasBound_mono (affine_hasBound (rankRead R r X0) (rankSlope R mu r))
    (add_le_add ((rankRead_bound R r X0).trans hX) (rankSlope_norm_le R mu hm r))
  have he : (fun y : Parameter R => rankRead R r (X0+(mu : ℂ) • y.2)) =
      (fun y => rankRead R r X0+rankSlope R mu r y) := by
    funext y
    rw [map_add,map_smul]
    rfl
  rw [he]
  exact h

theorem slots_affine_hasBound (R : ℝ) (p0 : OperatorPair) (X0 : Record R)
    (K M delta mu : ℝ) (hp : ‖p0‖ ≤ K) (hX : ‖X0‖ ≤ M)
    (hd : 0 ≤ delta) (hm : 0 ≤ mu) (r : ℕ) (s : Position r ⊕ Unit) :
    HasBound (𝕜 := ℂ)
      (fun y => parameterSlots R r (affineParameter R p0 X0 delta mu y) s)
      (slotBudget r K M delta mu s) := by
  cases s with
  | inl i =>
    cases i with
    | inl _ => exact pair_affine_hasBound R p0 K delta hp hd
    | inr _ =>
      exact hasBound_nonexpansive (pair_affine_hasBound R p0 K delta hp hd) swapPair swapPair_norm_le
  | inr _ => exact rank_affine_hasBound R X0 M mu hX hm r

theorem slotBudget_product (r : ℕ) (K M delta mu : ℝ) :
    (∏ s, slotBudget r K M delta mu s) = (K+delta)^(2*r+4)*(M+mu) := by
  calc
    _ = (K+delta)^(r+4)*(K+delta)^r*(M+mu) := by
      simp [slotBudget,Fintype.prod_sum_type,pow_add]
    _ = _ := by
      have hn : (r+4)+r = 2*r+4 := by omega
      rw [← pow_add,hn]

/-- The true weighted rank of the original BOTH-spin tensor action. -/
def tensorRank (R t : ℝ) (r : ℕ) (p : Parameter R) : Record t :=
  radiusInsert R t r (groupedCML r (parameterSlots R r p))

/-- Constructed actual finite Taylor witness and TOTAL coefficient norm budget,ALL degrees. -/
theorem tensorRank_affine_hasBound (R t : ℝ) (hR : 0 < R) (ht : 0 ≤ t)
    (p0 : OperatorPair) (X0 : Record R) (K M delta mu : ℝ)
    (hp : ‖p0‖ ≤ K) (hX : ‖X0‖ ≤ M) (hd : 0 ≤ delta) (hm : 0 ≤ mu) (r : ℕ) :
    HasBound (𝕜 := ℂ) (fun y => tensorRank R t r (affineParameter R p0 X0 delta mu y))
      ((t/R)^r*((K+delta)^(2*r+4)*(M+mu))) := by
  have h := hasBound_multilinear_of_norm_le (groupedCML r)
    (fun s y => parameterSlots R r (affineParameter R p0 X0 delta mu y) s)
    (slotBudget r K M delta mu) 1 (groupedCML_norm_le r)
    (slots_affine_hasBound R p0 X0 K M delta mu hp hX hd hm r)
  rw [slotBudget_product,one_mul] at h
  exact hasBound_mono (hasBound_postcompose h (radiusInsert R t r))
    (mul_le_mul_of_nonneg_right (radiusInsert_norm_le R t hR ht r) (hasBound_nonneg h))

/-- The only fixed-scalar rank contribution,LINEAR and independent of matrix parameters. -/
def lambdaRecord (R t : ℝ) : Record R →L[ℂ] Record t :=
  (rankInsert t 0).comp ((lambdaCLM 0).comp (rankRead R 0))

theorem lambdaRecord_norm_le (R t : ℝ) : ‖lambdaRecord R t‖ ≤ 1 := by
  apply (lambdaRecord R t).opNorm_le_bound zero_le_one
  intro X
  change ‖rankInsert t 0 (lambdaCLM 0 (rankRead R 0 X))‖ ≤ 1*‖X‖
  rw [rankInsert_norm_apply,one_mul]
  exact ((lambdaCLM 0).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (lambdaCLM_norm_le 0) (norm_nonneg _)).trans
      (by simpa only [one_mul] using rankRead_bound R 0 X))

theorem lambdaRecord_affine_hasBound (R t : ℝ) (X0 : Record R) (M mu : ℝ)
    (hX : ‖X0‖ ≤ M) (hm : 0 ≤ mu) :
    HasBound (𝕜 := ℂ) (fun y : Parameter R => lambdaRecord R t (X0+(mu : ℂ) • y.2)) (M+mu) := by
  have h := hasBound_nonexpansive (rank_affine_hasBound R X0 M mu hX hm 0)
    (lambdaCLM 0) (lambdaCLM_norm_le 0)
  exact hasBound_nonexpansive h (rankInsert t 0) (rankInsert_norm_le t 0)

/-- Positive ranks contain NO scalar coordinate;no extra independent Lambda is introduced. -/
theorem lambdaCLM_positive_rank (r : ℕ) (hr : 0 < r) (X : Fiber r) : lambdaCLM r X = 0 := by
  rcases (fiberEquiv r).surjective X with ⟨Y,rfl⟩
  rw [lambdaCLM_fiberEquiv]
  have hs : Y.2 = 0 := by
    funext k
    have he : r ≠ 0 := Nat.ne_of_gt hr
    have hk := k.isLt
    simp only [ite_eq_right he] at hk
    omega
  rw [hs]
  exact map_zero (fiberEquiv r)

end ProjectiveTwistorEinsteinGerms.SpinRankFiniteSeries
