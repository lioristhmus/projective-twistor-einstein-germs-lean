module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQActualNonlinearBudget
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQCurvatureSourceBudget
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedDegreeMajorant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativeAllRanks

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open ActualABCAssembly ABCAtomicMass RescaledAtomicMass
open NormalizedSpencerCoefficientRecurrence NormalizedQDegreeWeight
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQActualLeadingBudget NormalizedQNonlinearQuantitativePositions
open NormalizedQActualNonlinearBudget NormalizedQCurvatureSourceBudget
open NormalizedQPositionTensorReassembly OrderedNonlinearSupportGrouping OrderedDegreeMajorant
open scoped BigOperators

def coefficientBudget (d : ℕ) : ℝ := degreeBudget baseConstant K0 d

theorem coefficientBudget_nonneg (d : ℕ) : 0 ≤ coefficientBudget d :=
  degreeMajorant_nonneg baseConstant K0 baseConstant_pos.le K0_pos.le (d - 2)

theorem coefficientBudget_two : coefficientBudget 2 = baseConstant :=
  degreeBudget_two baseConstant K0

theorem degreeCost_nonneg (d : ℕ) : 0 ≤ degreeCost coefficientBudget d := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coefficientBudget_nonneg _))
    (coefficientBudget_nonneg _)

/-- Apply the EXISTING degree recursion to the actual grouped source
cost,with the original f-position factor and no averaging. -/
theorem budget_reserve (d : ℕ) (hd : 3 ≤ d) :
    (K0 / 2) * degreeCost coefficientBudget d ≤
      coefficientBudget d * ((2 * d - 3 : ℕ) : ℝ) := by
  have hrec : coefficientBudget d = K0 / ((2 * d - 3 : ℕ) : ℝ) * degreeCost coefficientBudget d := by
    simpa only [coefficientBudget, degreeCost] using degreeBudget_recursion baseConstant K0 d hd
  have hden : ((2 * d - 3 : ℕ) : ℝ) ≠ 0 := by
    have hn : 0 < 2 * d - 3 := by omega
    exact_mod_cast hn.ne'
  have he : K0 * degreeCost coefficientBudget d =
      coefficientBudget d * ((2 * d - 3 : ℕ) : ℝ) := by
    rw [hrec]
    field_simp [hden]
  calc
    _ ≤ K0 * degreeCost coefficientBudget d :=
      mul_le_mul_of_nonneg_right (by linarith [K0_pos]) (degreeCost_nonneg d)
    _ = _ := he

/-- The three ORIGINAL coefficient witnesses satisfy the exact active
degree/weight reserve. This lemma never changes their mass or assembly. -/
theorem three_source_gamma_bound {d n m : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (L R C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (hd : 2 ≤ d) (hw : (∑ i, recordOrder (z i)) + 2 * d = r + 3)
    (hL : gamma r L * factorialWeight z / (r.factorial : ℝ) ≤
      coefficientBudget d * ∑ i, (recordOrder (z i) : ℝ))
    (hR : gamma r R * factorialWeight z / (r.factorial : ℝ) ≤
      (K0 / 2) * degreeCost coefficientBudget d)
    (hC : gamma r C * factorialWeight z / (r.factorial : ℝ) ≤ baseConstant)
    (hCzero : d ≠ 2 → C = 0) :
    gamma r (L + R + C) * factorialWeight z / (r.factorial : ℝ) ≤
      coefficientBudget d * (r : ℝ) := by
  have hfactor := (factorialWeight_pos z).le
  have htriangle : gamma r (L + R + C) ≤ gamma r L + gamma r R + gamma r C :=
    (gamma_add_le r (L + R) C).trans (add_le_add (gamma_add_le r L R) (le_refl _))
  have hsum : gamma r (L + R + C) * factorialWeight z / (r.factorial : ℝ) ≤
      (gamma r L * factorialWeight z / (r.factorial : ℝ) +
        gamma r R * factorialWeight z / (r.factorial : ℝ)) +
        gamma r C * factorialWeight z / (r.factorial : ℝ) := by
    calc
      _ = gamma r (L + R + C) * (factorialWeight z / (r.factorial : ℝ)) := by ring
      _ ≤ (gamma r L + gamma r R + gamma r C) *
          (factorialWeight z / (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right htriangle (by positivity)
      _ = _ := by ring
  by_cases htwo : d = 2
  · subst d
    have hRzero : gamma r R * factorialWeight z / (r.factorial : ℝ) ≤ 0 := by
      simpa [degreeCost] using hR
    have hsN : (∑ i, recordOrder (z i)) + 1 = r := by omega
    have hs : (∑ i, (recordOrder (z i) : ℝ)) + 1 = (r : ℝ) := by exact_mod_cast hsN
    calc
      _ ≤ (coefficientBudget 2 * (∑ i, (recordOrder (z i) : ℝ)) + 0) + baseConstant :=
        hsum.trans (add_le_add (add_le_add hL hRzero) hC)
      _ = coefficientBudget 2 * ((∑ i, (recordOrder (z i) : ℝ)) + 1) := by
        rw [coefficientBudget_two]
        ring
      _ = _ := by rw [hs]
  · have hd3 : 3 ≤ d := by omega
    have hC0 : gamma r C * factorialWeight z / (r.factorial : ℝ) = 0 := by
      rw [hCzero htwo, gamma_zero, zero_mul, zero_div]
    have hsN : (∑ i, recordOrder (z i)) + (2 * d - 3) = r := by omega
    have hs : (∑ i, (recordOrder (z i) : ℝ)) + ((2 * d - 3 : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast hsN
    calc
      _ ≤ (coefficientBudget d * (∑ i, (recordOrder (z i) : ℝ)) +
          coefficientBudget d * ((2 * d - 3 : ℕ) : ℝ)) + 0 :=
        hsum.trans (add_le_add (add_le_add hL (hR.trans (budget_reserve d hd3))) hC0.le)
      _ = coefficientBudget d *
          ((∑ i, (recordOrder (z i) : ℝ)) + ((2 * d - 3 : ℕ) : ℝ)) := by ring
      _ = _ := by rw [hs]

theorem positive_step {d : ℕ} (z : Fin d → RecordVariable) (j : ℕ)
    (IH : ∀ s < j + 2, Bounded coefficientBudget s) :
    PositiveBound z (j + 1) (coefficientBudget d * ((j + 2 : ℕ) : ℝ)) := by
  classical
  by_cases hactive : 2 ≤ d ∧ (∑ i, recordOrder (z i)) + 2 * d = (j + 2) + 3
  · obtain ⟨L, hL, hmL⟩ := exists_positive_actual_leading z coefficientBudget j
      coefficientBudget_nonneg (IH (j + 1) (by omega))
    obtain ⟨R, hR, hmR⟩ := exists_positive_actual_nonlinear z coefficientBudget j
      coefficientBudget_nonneg IH
    have horder : (∑ i, recordOrder (z i)) ≤ j + 1 := by omega
    obtain ⟨C, hC, hmC, hCzero⟩ := exists_positive_curvature_budget z (j + 1) horder
    refine ⟨L + R + C, ?_, ?_⟩
    · intro V
      change (ABCAssemblyLinear.assembleLinear V) ((L + R) + C) = _
      rw [map_add, map_add]
      change (assemble L V + assemble R V) + assemble C V = _
      rw [hL V, hR V, hC V]
      convert! (positive_coefficient_position_sum z (j + 1) V).symm using 1
    · convert! three_source_gamma_bound z (j + 2) L R C hactive.1 hactive.2
        hmL hmR hmC hCzero using 1
  · have hi : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ ((j + 1) + 1) + 3 := by
      by_cases hd : d < 2
      · exact Or.inl hd
      · exact Or.inr (by intro hw; apply hactive; exact ⟨by omega, by omega⟩)
    exact positive_bound_mono (mul_nonneg (coefficientBudget_nonneg d) (Nat.cast_nonneg _))
      (positive_inactive_bound z (j + 1) hi)

theorem negative_step {d : ℕ} (z : Fin d → RecordVariable) (j : ℕ)
    (IH : ∀ s < j + 2, Bounded coefficientBudget s) :
    NegativeBound z (j + 1) (coefficientBudget d * ((j + 2 : ℕ) : ℝ)) := by
  classical
  by_cases hactive : 2 ≤ d ∧ (∑ i, recordOrder (z i)) + 2 * d = (j + 2) + 3
  · obtain ⟨L, hL, hmL⟩ := exists_negative_actual_leading z coefficientBudget j
      coefficientBudget_nonneg (IH (j + 1) (by omega))
    obtain ⟨R, hR, hmR⟩ := exists_negative_actual_nonlinear z coefficientBudget j
      coefficientBudget_nonneg IH
    have horder : (∑ i, recordOrder (z i)) ≤ j + 1 := by omega
    obtain ⟨C, hC, hmC, hCzero⟩ := exists_negative_curvature_budget z (j + 1) horder
    refine ⟨L + R + C, ?_, ?_⟩
    · intro V
      change (ABCAssemblyLinear.assembleLinear V) ((L + R) + C) = _
      rw [map_add, map_add]
      change (assemble L V + assemble R V) + assemble C V = _
      rw [hL V, hR V, hC V]
      convert! (negative_coefficient_position_sum z (j + 1) V).symm using 1
    · convert! three_source_gamma_bound z (j + 2) L R C hactive.1 hactive.2
        hmL hmR hmC hCzero using 1
  · have hi : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ ((j + 1) + 1) + 3 := by
      by_cases hd : d < 2
      · exact Or.inl hd
      · exact Or.inr (by intro hw; apply hactive; exact ⟨by omega, by omega⟩)
    exact negative_bound_mono (mul_nonneg (coefficientBudget_nonneg d) (Nat.cast_nonneg _))
      (negative_inactive_bound z (j + 1) hi)

/-- The ACTUAL normalized ordered coefficient quantitative bound at
EVERY rank,both physical chiralities and ALL independent full inputs.
No representation,prior-rank or per-source bound premise remains. -/
theorem bounded_all (r : ℕ) : Bounded coefficientBudget r := by
  induction r using Nat.strong_induction_on with
  | h r IH =>
      cases r with
      | zero => exact bounded_zero coefficientBudget
      | succ r =>
          cases r with
          | zero =>
              apply bounded_one coefficientBudget coefficientBudget_nonneg
              rw [coefficientBudget_two]
          | succ j =>
              intro d z
              exact ⟨positive_step z j IH, negative_step z j IH⟩

def geometricBase : ℝ := 8 * K0 * baseConstant / 3

theorem geometricBase_pos : 0 < geometricBase := by
  unfold geometricBase
  exact div_pos (mul_pos (mul_pos (by norm_num) K0_pos) baseConstant_pos) (by norm_num)

theorem coefficientBudget_geometric (d : ℕ) :
    coefficientBudget d ≤ baseConstant * geometricBase ^ (d - 2) := by
  simpa only [coefficientBudget, geometricBase] using
    degreeBudget_geometric baseConstant K0 baseConstant_pos.le K0_pos.le d

theorem gamma_geometric_of_normalized_bound {d n m : ℕ} (z : Fin d → RecordVariable)
    (r : ℕ) (E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m)
    (h : gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ coefficientBudget d * (r : ℝ)) :
    gamma r E ≤ baseConstant * geometricBase ^ (d - 2) * (r : ℝ) *
      (r.factorial : ℝ) / factorialWeight z := by
  have hraw := normalized_bound_to_mass_bound z r E (coefficientBudget d * (r : ℝ)) h
  calc
    _ ≤ (coefficientBudget d * (r : ℝ)) * ((r.factorial : ℝ) / factorialWeight z) := hraw
    _ ≤ (baseConstant * geometricBase ^ (d - 2) * (r : ℝ)) *
        ((r.factorial : ℝ) / factorialWeight z) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coefficientBudget_geometric d) (Nat.cast_nonneg r))
        (div_nonneg (Nat.cast_nonneg _) (factorialWeight_pos z).le)
    _ = _ := by ring

theorem positive_all_ranks {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
      (∀ V, assemble E V = fun ab => positiveCoefficient z (r + 1) V ab) ∧
      gamma (r + 1) E ≤ baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
        ((r + 1).factorial : ℝ) / factorialWeight z := by
  obtain ⟨⟨E, he, hm⟩, _⟩ := bounded_all (r + 1) d z
  exact ⟨E, he, gamma_geometric_of_normalized_bound z (r + 1) E hm⟩

theorem negative_all_ranks {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
      (∀ V, assemble E V = fun ab => negativeCoefficient z (r + 1) V ab) ∧
      gamma (r + 1) E ≤ baseConstant * geometricBase ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
        ((r + 1).factorial : ℝ) / factorialWeight z := by
  obtain ⟨_, ⟨E, he, hm⟩⟩ := bounded_all (r + 1) d z
  exact ⟨E, he, gamma_geometric_of_normalized_bound z (r + 1) E hm⟩

end ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativeAllRanks
end
