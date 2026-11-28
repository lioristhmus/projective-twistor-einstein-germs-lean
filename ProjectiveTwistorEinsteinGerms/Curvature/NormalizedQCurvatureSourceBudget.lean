module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQQuantitativeRankBases
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQCurvatureSourceBudget

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition ActualABCAssembly ABCAtomicMass
open NormalizedQDegreeWeight NormalizedQQuantitativePositionTransfers
open NormalizedQQuantitativeRankBases OrderedTransferProduct RescaledAtomicMass
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open NormalizedNativePositionTransfer NormalizedNonlinearFinalTypeTransfer
open ContributingOrderedTypeSplices OrderedTypeSpliceAccounting
open scoped BigOperators

theorem prod_factorial_le_factorial_sum {d : ℕ} (w : Fin d → ℕ) :
    (∏ i, (w i).factorial) ≤ (∑ i, w i).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      calc
        _ ≤ (w 0).factorial * (∑ i : Fin d, w i.succ).factorial :=
          Nat.mul_le_mul_left _ (ih (fun i => w i.succ))
        _ ≤ (w 0 + ∑ i : Fin d, w i.succ).factorial :=
          Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem factorialWeight_le_factorial_order_sum {d : ℕ} (z : Fin d → RecordVariable) :
    factorialWeight z ≤ ((∑ i, recordOrder (z i)).factorial : ℝ) := by
  unfold factorialWeight
  exact_mod_cast prod_factorial_le_factorial_sum (fun i => recordOrder (z i))

theorem factorialWeight_le_order_bound {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ)
    (h : (∑ i, recordOrder (z i)) ≤ R) : factorialWeight z ≤ (R.factorial : ℝ) :=
  (factorialWeight_le_factorial_order_sum z).trans (Nat.cast_le.mpr (Nat.factorial_le h))

theorem gamma_le_four_PInfinity_mass {d n m : ℕ} {p q : Fin d → ℕ}
    (r : ℕ) (E : Blocks p q n m) : gamma r E ≤ 4 * PInfinity * mass E := by
  unfold gamma rescale
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self PInfinity_pos.le (P_one_le r)) (by norm_num))
    (mass_nonneg E)

/-- Direct one-step source budget,using the SAME original atomic mass
and paper gamma. Together with the proved linear budget A2*(r-1),this
avoids recomputing the complete quadratic linear-transfer history. -/
theorem normalized_curvature_gamma_le {d n m : ℕ} (z : Fin d → RecordVariable)
    (R : ℕ) (E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (horder : (∑ i, recordOrder (z i)) ≤ R) (hm : mass E ≤ 8 * ((R + 2 : ℕ) : ℝ)) :
    gamma (R + 1) E * factorialWeight z / ((R + 1).factorial : ℝ) ≤ baseConstant := by
  have hI := PInfinity_pos
  have hgamma : gamma (R + 1) E ≤ 32 * PInfinity * ((R + 2 : ℕ) : ℝ) := by
    calc
      _ ≤ 4 * PInfinity * mass E := gamma_le_four_PInfinity_mass (R + 1) E
      _ ≤ 4 * PInfinity * (8 * ((R + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have hprod := mul_le_mul hgamma (factorialWeight_le_order_bound z R horder)
    (factorialWeight_pos z).le (by positivity : 0 ≤ 32 * PInfinity * ((R + 2 : ℕ) : ℝ))
  have hf : (R.factorial : ℝ) ≠ 0 := by positivity
  have hp : ((R + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hratio : ((R + 2 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < ((R + 1 : ℕ) : ℝ))).mpr
    push_cast
    have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    linarith
  calc
    _ ≤ (32 * PInfinity * ((R + 2 : ℕ) : ℝ)) * (R.factorial : ℝ) /
        ((R + 1).factorial : ℝ) := div_le_div_of_nonneg_right hprod (by positivity)
    _ = 32 * PInfinity * (((R + 2 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hf, hp]
    _ ≤ 32 * PInfinity * 2 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = baseConstant := by unfold baseConstant; ring

private theorem signed_image_zero (n m : ℕ) :
    MInput n m (JAdjointInput n m (doubleReadout n m
      (0 : Index → Index → MixedInput ℂ n m))) = 0 := by
  have hd : doubleReadout n m (0 : Index → Index → MixedInput ℂ n m) = 0 :=
    (OrderedSpencerLinear.doubleReadoutLinear n m).map_zero
  have hJ : JAdjointInput n m (0 : EuclideanSpace ℂ (DoubleIndex n m)) = 0 :=
    (OrderedSpencerLinear.adjointLinear n m).map_zero
  have hM : MInput n m (0 : Index → MixedInput ℂ (n + 1) (m + 1)) = 0 := by
    simpa only [OrderedSpencerLinear.inverseLinear_actual] using
      (OrderedSpencerLinear.inverseLinear n m).map_zero
  rw [hd, hJ, hM]

theorem positive_curvature_nonbinary_zero {d : ℕ} (z : Fin d → RecordVariable)
    (R : ℕ) (hd : d ≠ 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    OrderedSpencerFullCoefficients.outputCoefficient z (R + 4) R
      (OrderedSpencerFullCoefficients.positiveCurvatureWords R) V = 0 := by
  have hz : (fun a b => -NormalizedKFullCoefficient.plusCoefficient z a b R V) = 0 := by
    funext a b
    rw [NormalizedKFullCoefficient.plus_nonbinary_zero z a b R hd V]
    convert! (@neg_zero (MixedInput ℂ (R + 4) R) inferInstance) using 1
  funext a
  rw [OrderedSpencerFullCoefficients.positive_curvature_output, hz]
  exact congrFun (signed_image_zero (R + 4) R) a

theorem negative_curvature_nonbinary_zero {d : ℕ} (z : Fin d → RecordVariable)
    (R : ℕ) (hd : d ≠ 2)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    OrderedSpencerFullCoefficients.outputCoefficient z R (R + 4)
      (OrderedSpencerFullCoefficients.negativeCurvatureWords R) V = 0 := by
  have hz : (fun a b => -NormalizedKFullCoefficient.minusCoefficient z a b R V) = 0 := by
    funext a b
    rw [NormalizedKFullCoefficient.minus_nonbinary_zero z a b R hd V]
    convert! (@neg_zero (MixedInput ℂ R (R + 4)) inferInstance) using 1
  funext a
  rw [OrderedSpencerFullCoefficients.negative_curvature_output, hz]
  exact congrFun (signed_image_zero R (R + 4)) a

/-- Actual positive curvature Spencer WORD coefficient,with normalized
gamma<=64*PInfinity and EXACT zero witness at every nonbinary arity. -/
theorem exists_positive_curvature_budget {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ)
    (horder : (∑ i, recordOrder (z i)) ≤ R) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (R + 4) R,
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z (R + 4) R
        (OrderedSpencerFullCoefficients.positiveCurvatureWords R) V) ∧
      gamma (R + 1) E * factorialWeight z / ((R + 1).factorial : ℝ) ≤ baseConstant ∧
      (d ≠ 2 → E = 0) := by
  classical
  by_cases hd : d = 2
  · obtain ⟨E, he, hm⟩ := NormalizedKCoefficientMass.exists_positive_Spencer_ABC_linear_bound z R
    exact ⟨E, he, normalized_curvature_gamma_le z R E horder hm, fun hn => (hn hd).elim⟩
  · refine ⟨0, ?_, ?_, fun _ => rfl⟩
    · intro V
      have hz : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (R + 4) R) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      exact hz.trans (positive_curvature_nonbinary_zero z R hd V).symm
    · rw [gamma_zero, zero_mul, zero_div]
      exact baseConstant_pos.le

theorem exists_negative_curvature_budget {d : ℕ} (z : Fin d → RecordVariable) (R : ℕ)
    (horder : (∑ i, recordOrder (z i)) ≤ R) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) R (R + 4),
      (∀ V, assemble E V = OrderedSpencerFullCoefficients.outputCoefficient z R (R + 4)
        (OrderedSpencerFullCoefficients.negativeCurvatureWords R) V) ∧
      gamma (R + 1) E * factorialWeight z / ((R + 1).factorial : ℝ) ≤ baseConstant ∧
      (d ≠ 2 → E = 0) := by
  classical
  by_cases hd : d = 2
  · obtain ⟨E, he, hm⟩ := NormalizedKCoefficientMass.exists_negative_Spencer_ABC_linear_bound z R
    exact ⟨E, he, normalized_curvature_gamma_le z R E horder hm, fun hn => (hn hd).elim⟩
  · refine ⟨0, ?_, ?_, fun _ => rfl⟩
    · intro V
      have hz : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) R (R + 4)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      exact hz.trans (negative_curvature_nonbinary_zero z R hd V).symm
    · rw [gamma_zero, zero_mul, zero_div]
      exact baseConstant_pos.le

/-- Actual nonlinear insertion has degree>=3. This includes scalar/Q0
and cancellation branches;no nonzero pair is independently assumed. -/
theorem nonlinear_source_low_degree_zero {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (hd : d < 3) (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    normalizedPositionSource outer inner v z r N n m row V = 0 := by
  funext cd ab
  change normalizedPositionSource outer inner v z r N n m row V cd ab = 0
  by_contra hn
  obtain ⟨t, c, _ht, _hpos, _hr, ha, hb, hc⟩ :=
    source_nonzero_contributes outer inner v z r N n m hN row V cd ab hn
  obtain ⟨outer', inner', _he, t', q, ab', s, hm, _ht', _hi⟩ := hc
  have hdeg := matched_degree outer' inner' v z hm
  omega

theorem nonlinear_image_low_degree_zero {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r N n m : ℕ)
    (hN : r - 1 ≤ N) (row : (Fin (n + 2) × Fin (m + 2)) → ProjectionRow (r - 1))
    (hd : d < 3) (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    normalizedImage outer inner v z r N n m row V = 0 :=
  normalizedImage_from_zero outer inner v z r N n m row V
    (nonlinear_source_low_degree_zero outer inner v z r N n m hN row hd V)

end ProjectiveTwistorEinsteinGerms.NormalizedQCurvatureSourceBudget
end
