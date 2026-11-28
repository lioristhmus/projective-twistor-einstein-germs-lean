module

public import ProjectiveTwistorEinsteinGerms.Curvature.ContributingOrderedTypeSplices
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingFinalTypeTransfer
public import ProjectiveTwistorEinsteinGerms.Curvature.RescaledAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativePositionTransfers

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient
open OriginalPositionSpencerTransfer NormalizedNativePositionTransfer
open NormalizedNonlinearFinalTypeTransfer OrderedTypeSpliceAccounting
open ContributingOrderedTypeSplices NormalizedQDegreeWeight
open NativeABCInsertionBound ActualABCAssembly ABCAtomicMass ActualContractionTensor
open RescaledAtomicMass
open scoped BigOperators

/-- Finite sums use exactly the paper gamma of the ORIGINAL atomic mass. -/
theorem gamma_sum_le {ι : Type*} {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (r : ℕ) (S : Finset ι) (B : ι → Blocks p q n m) :
    gamma r (∑ i ∈ S, B i) ≤ ∑ i ∈ S, gamma r (B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, gamma_zero, le_refl]
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (gamma_add_le r _ _).trans (add_le_add (le_refl _) ih)

/-- ACTUAL leading image on every final type,with nonexpanding paper
gamma. Wrong final types receive the exact zero coefficient witness. -/
theorem exists_leading_gamma {a d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (v : Fin (a + 1))
    (hz : outer v ≠ .inl ()) (z : Fin d → RecordVariable) (r n m : ℕ)
    (hshape : (n + 2 = r + 4 ∧ m + 2 = r) ∨ (n + 2 = r ∧ m + 2 = r + 4))
    (P : Index → (Fin (n + 2) × Fin (m + 2)) → Expansion RecordVariable)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i)) n m)
    (hB : ∀ ab W, orderedCoefficient outer (n + 1) (m + 1) (P ab) W = assemble B W ab) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (n + 1) (m + 1),
      (∀ V, assemble E V = OriginalLeadingFinalTypeTransfer.positionImage outer
        (fun _ : Fin 1 => OriginalLeadingPositionInput.raiseRecord (outer v)) v z
        (fun cd => OriginalGeneratorCoefficientSplit.leadingGenerator cd) n m P V) ∧
      gamma r E ≤ gamma (r - 1) B ∧
      (¬ Matched outer (fun _ : Fin 1 => OriginalLeadingPositionInput.raiseRecord (outer v))
        v z → E = 0) := by
  classical
  by_cases hm : Matched outer
      (fun _ : Fin 1 => OriginalLeadingPositionInput.raiseRecord (outer v)) v z
  · obtain ⟨E, hE, hmass⟩ := OriginalLeadingFinalTypeTransfer.exists_leading_all_types
      outer v hz z r n m hshape P B hB
    have he : r - 1 + 1 = r := by rcases hshape with h | h <;> omega
    refine ⟨E, hE, ?_, fun hn => (hn hm).elim⟩
    have hraw : mass E ≤ OrderedLinearBudget.c (r - 1 + 1) * mass B := by
      simpa only [he] using hmass
    simpa only [he] using gamma_linear_of_raw (r - 1) B E hraw
  · refine ⟨0, ?_, ?_, fun _ => rfl⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (n + 1) (m + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero]
      exact (OriginalLeadingFinalTypeTransfer.positionImage_mismatched_zero outer
        (fun _ : Fin 1 => OriginalLeadingPositionInput.raiseRecord (outer v)) v z
        (fun cd => OriginalGeneratorCoefficientSplit.leadingGenerator cd) n m P hm V).symm
    · rw [gamma_zero]
      exact gamma_nonneg (r - 1) B

/-- Apply the proved original nonlinear transfer and original P-product
normalization to ACTUAL Q positional sources. All inputs are independent and
the witness precedes them. Inactive typed pairs use E=0 before support sums. -/
theorem exists_nonlinear_gamma_activity {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r t N : ℕ) (hr : 0 < r) (outerNegative innerNegative : Bool) (hN : r - 1 ≤ N)
    (row : (Fin (outerLeft r outerNegative + 2) ×
      Fin (outerRight r outerNegative + 2)) → ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (hp : leftValence (outer v) = innerLeft t innerNegative + 1)
    (hq : rightValence (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (C : Blocks (fun i => leftValence (inner i)) (fun i => rightValence (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab)
    (hC : ∀ cd W, orderedCoefficient inner (leftValence (outer v)) (rightValence (outer v))
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (outer v) s)) W = castTensor hp.symm hq.symm (assemble C W cd)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V = normalizedImage outer inner v z r N
        (outerLeft r outerNegative) (outerRight r outerNegative) row V) ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      gamma r E ≤ ((2 : ℝ) ^ 24 / (4 * ((t + 1 : ℕ) : ℝ))) *
        gamma (r - 1) B * gamma t C ∧
      (¬ Contributes z v c (typePair outer inner) → E = 0) := by
  classical
  by_cases ha : Contributes z v c (typePair outer inner)
  · obtain ⟨E, hE, _h15, hmass⟩ := exists_nonlinear_all_final_types outer inner v z r t N
      outerNegative innerNegative hN row c htype hp hq B C hB hC
    have he : r - 1 + 1 = r := by omega
    refine ⟨E, hE, hmass, ?_, fun hn => (hn ha).elim⟩
    simpa only [he] using gamma_nonlinear_of_raw (r - 1) t ((2 : ℝ) ^ 24)
      (by positivity) B C E hmass
  · refine ⟨0, ?_, ?_, ?_, fun _ => rfl⟩
    · intro V
      have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
          (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
          (outerRight r outerNegative + 1)) V = 0 :=
        (ABCAssemblyLinear.assembleLinear V).map_zero
      rw [hzero]
      exact (image_zero_of_inactive outer inner v z r t N
        (outerLeft r outerNegative) (outerRight r outerNegative) hN row c htype ha V).symm
    · rw [mass_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (mass_nonneg B)) (mass_nonneg C)
    · rw [gamma_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (gamma_nonneg (r - 1) B)) (gamma_nonneg t C)

def factorialWeight {d : ℕ} (z : Fin d → RecordVariable) : ℝ :=
  ∏ i, ((recordOrder (z i)).factorial : ℝ)

theorem factorialWeight_pos {d : ℕ} (z : Fin d → RecordVariable) : 0 < factorialWeight z := by
  apply Finset.prod_pos
  intro i _
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem matched_factorialWeight_balance {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (t : ℕ) (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (hm : Matched outer inner v z) :
    factorialWeight z * (t.factorial : ℝ) = factorialWeight outer * factorialWeight inner := by
  unfold factorialWeight
  exact_mod_cast matched_factorial_balance outer inner v z t c htype hm

/-- The exact B.4 factorial cancellation now follows from the ACTUAL
matched ordered type word,including independent scalar0!=1 factors. -/
theorem matched_factorial_normalization {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r t : ℕ) (hr : 0 < r) (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (hm : Matched outer inner v z) :
    (((r - 1).factorial : ℝ) / factorialWeight outer) *
      ((t.factorial : ℝ) / factorialWeight inner) *
      (factorialWeight z / (r.factorial : ℝ)) = 1 / (r : ℝ) := by
  have hb := matched_factorialWeight_balance outer inner v z t c htype hm
  have ho := (factorialWeight_pos outer).ne'
  have hi := (factorialWeight_pos inner).ne'
  have hf0 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : r - 1 + 1 = r := by omega
  have hf := congrArg (fun n : ℕ => (n : ℝ)) (Nat.factorial_succ (r - 1))
  rw [he] at hf
  push_cast at hf
  have hratio : (t.factorial : ℝ) * factorialWeight z /
      (factorialWeight outer * factorialWeight inner) = 1 := by
    apply (div_eq_one_iff_eq (mul_ne_zero ho hi)).mpr
    nlinarith only [hb]
  calc
    _ = (((r - 1).factorial : ℝ) / (r.factorial : ℝ)) *
        ((t.factorial : ℝ) * factorialWeight z /
          (factorialWeight outer * factorialWeight inner)) := by
      field_simp
    _ = ((r - 1).factorial : ℝ) / (r.factorial : ℝ) := by rw [hratio, mul_one]
    _ = 1 / (r : ℝ) := by rw [hf]; field_simp [hf0, hr0]

/-- One original typed insertion,after paper gamma normalization and
actual matched factorial cancellation. Prior quantitative bounds remain
explicit induction premises;this does not claim the full rank induction. -/
theorem normalized_nonlinear_term_le {a b d n m k l i j : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r t : ℕ) (hr : 0 < r) (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (hm : Matched outer inner v z)
    (B : Blocks (fun x => leftValence (outer x)) (fun x => rightValence (outer x)) n m)
    (C : Blocks (fun x => leftValence (inner x)) (fun x => rightValence (inner x)) k l)
    (E : Blocks (fun x => leftValence (z x)) (fun x => rightValence (z x)) i j)
    (K Af Ae : ℝ) (hK : 0 ≤ K) (hAf : 0 ≤ Af) (hAe : 0 ≤ Ae)
    (htransfer : gamma r E ≤ K / (4 * ((t + 1 : ℕ) : ℝ)) * gamma (r - 1) B * gamma t C)
    (hB : gamma (r - 1) B ≤ Af * ((r - 1 : ℕ) : ℝ) *
      (((r - 1).factorial : ℝ) / factorialWeight outer))
    (hC : gamma t C ≤ Ae * (t : ℝ) * ((t.factorial : ℝ) / factorialWeight inner)) :
    gamma r E * factorialWeight z / (r.factorial : ℝ) ≤ (K / 4) * Af * Ae := by
  have ho := (factorialWeight_pos outer).le
  have hi := (factorialWeight_pos inner).le
  have hz := (factorialWeight_pos z).le
  have hprod := mul_le_mul hB hC (gamma_nonneg t C)
    (show 0 ≤ Af * ((r - 1 : ℕ) : ℝ) *
      (((r - 1).factorial : ℝ) / factorialWeight outer) by positivity)
  have hgain : 0 ≤ K / (4 * ((t + 1 : ℕ) : ℝ)) := by positivity
  have hbound : gamma r E ≤ (K / (4 * ((t + 1 : ℕ) : ℝ))) *
      (Af * ((r - 1 : ℕ) : ℝ) * (((r - 1).factorial : ℝ) / factorialWeight outer)) *
      (Ae * (t : ℝ) * ((t.factorial : ℝ) / factorialWeight inner)) := by
    apply htransfer.trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hgain
  have hratio : ((r - 1 : ℕ) : ℝ) * (t : ℝ) /
      ((r : ℝ) * ((t + 1 : ℕ) : ℝ)) ≤ 1 := by
    apply (div_le_one (mul_pos (by exact_mod_cast hr) (by positivity))).mpr
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le r 1))
      (Nat.cast_le.mpr (Nat.le_succ t)) (Nat.cast_nonneg t) (Nat.cast_nonneg r)
  calc
    _ = gamma r E * (factorialWeight z / (r.factorial : ℝ)) := by ring
    _ ≤ (K / (4 * ((t + 1 : ℕ) : ℝ)) *
        (Af * ((r - 1 : ℕ) : ℝ) * (((r - 1).factorial : ℝ) / factorialWeight outer)) *
        (Ae * (t : ℝ) * ((t.factorial : ℝ) / factorialWeight inner))) *
        (factorialWeight z / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (K / 4) * Af * Ae * (((r - 1 : ℕ) : ℝ) * (t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
        ((((r - 1).factorial : ℝ) / factorialWeight outer) *
          ((t.factorial : ℝ) / factorialWeight inner) *
          (factorialWeight z / (r.factorial : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (K / 4) * Af * Ae * (((r - 1 : ℕ) : ℝ) * (t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
        (1 / (r : ℝ)) := by
      rw [matched_factorial_normalization outer inner v z r t hr c htype hm]
    _ = (K / 4) * Af * Ae * (((r - 1 : ℕ) : ℝ) * (t : ℝ) /
        ((r : ℝ) * ((t + 1 : ℕ) : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (K / 4) * Af * Ae := mul_le_of_le_one_right (by positivity) hratio

end ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativePositionTransfers
end
