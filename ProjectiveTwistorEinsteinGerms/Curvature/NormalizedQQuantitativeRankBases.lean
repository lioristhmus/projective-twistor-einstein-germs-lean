module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedLeadingWeightAccounting
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQABCInductionBase

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativeRankBases

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition ActualABCAssembly ABCAtomicMass ActualContractionTensor
open NormalizedSpencerCoefficientRecurrence NormalizedQDegreeWeight
open NormalizedQABCInductionBase NormalizedQQuantitativePositionTransfers
open OrderedTransferProduct RescaledAtomicMass
open scoped BigOperators

/-- A quantitative statement ABOUT the actual full coefficient,never a
field of its definition. The original ABC witness is chosen before ALL inputs. -/
def PositiveBound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (C : ℝ) : Prop :=
  ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
    (∀ V, assemble E V = fun ab => positiveCoefficient z (r + 1) V ab) ∧
    gamma (r + 1) E * factorialWeight z / ((r + 1).factorial : ℝ) ≤ C

def NegativeBound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) (C : ℝ) : Prop :=
  ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
    (∀ V, assemble E V = fun ab => negativeCoefficient z (r + 1) V ab) ∧
    gamma (r + 1) E * factorialWeight z / ((r + 1).factorial : ℝ) ≤ C

/-- Rank zero is actual coefficient zero,without invalid negative-spin
ABC ranks. Positive ranks retain both physical chiralities and all input types. -/
def Bounded (A : ℕ → ℝ) : ℕ → Prop
  | 0 => Represented 0
  | r + 1 => ∀ (d : ℕ) (z : Fin d → RecordVariable),
      PositiveBound z r (A d * ((r + 1 : ℕ) : ℝ)) ∧
      NegativeBound z r (A d * ((r + 1 : ℕ) : ℝ))

theorem positive_bound_mono {d r : ℕ} {z : Fin d → RecordVariable} {C D : ℝ}
    (hCD : C ≤ D) (h : PositiveBound z r C) : PositiveBound z r D := by
  obtain ⟨E, he, hm⟩ := h
  exact ⟨E, he, hm.trans hCD⟩

theorem negative_bound_mono {d r : ℕ} {z : Fin d → RecordVariable} {C D : ℝ}
    (hCD : C ≤ D) (h : NegativeBound z r C) : NegativeBound z r D := by
  obtain ⟨E, he, hm⟩ := h
  exact ⟨E, he, hm.trans hCD⟩

theorem bounded_forget (A : ℕ → ℝ) (r : ℕ) (h : Bounded A r) : Represented r := by
  cases r with
  | zero => exact h
  | succ r =>
      intro d z
      obtain ⟨⟨E, he, _⟩, ⟨F, hf, _⟩⟩ := h d z
      exact ⟨⟨E, he⟩, ⟨F, hf⟩⟩

theorem bounded_zero (A : ℕ → ℝ) : Bounded A 0 := represented_zero

theorem positive_inactive_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hi : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ (r + 1) + 3) :
    PositiveBound z r 0 := by
  obtain ⟨E, he, hm⟩ := positive_inactive_ABC z r hi
  refine ⟨E, he, ?_⟩
  have hz : E = 0 := (mass_eq_zero_iff E).mp hm
  rw [hz, gamma_zero, zero_mul, zero_div]

theorem negative_inactive_bound {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hi : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ (r + 1) + 3) :
    NegativeBound z r 0 := by
  obtain ⟨E, he, hm⟩ := negative_inactive_ABC z r hi
  refine ⟨E, he, ?_⟩
  have hz : E = 0 := (mass_eq_zero_iff E).mp hm
  rw [hz, gamma_zero, zero_mul, zero_div]

theorem factorialWeight_of_order_sum_zero {d : ℕ} (z : Fin d → RecordVariable)
    (h : (∑ i, recordOrder (z i)) = 0) : factorialWeight z = 1 := by
  have hi : ∀ i, recordOrder (z i) = 0 := by
    intro i
    have hle : recordOrder (z i) ≤ ∑ j, recordOrder (z j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (recordOrder (z j))) (Finset.mem_univ i)
    omega
  simp [factorialWeight, hi]

/-- A structural lower requirement for A_2 from the ACTUAL rank-one
curvature witness mass<=16. Higher degree-two ranks still require induction. -/
def baseConstant : ℝ := 64 * PInfinity

theorem baseConstant_pos : 0 < baseConstant := mul_pos (by norm_num) PInfinity_pos

theorem gamma_le_base_of_mass_le_sixteen {d n m : ℕ} {p q : Fin d → ℕ}
    (r : ℕ) (E : Blocks p q n m) (hm : mass E ≤ 16) : gamma r E ≤ baseConstant := by
  have hratio := div_le_self PInfinity_pos.le (P_one_le r)
  have hratio0 := div_nonneg PInfinity_pos.le (P_pos r).le
  unfold gamma rescale baseConstant
  calc
    _ ≤ 4 * (PInfinity / P r) * 16 :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hratio0)
    _ = (PInfinity / P r) * 64 := by ring
    _ ≤ PInfinity * 64 := mul_le_mul_of_nonneg_right hratio (by norm_num)
    _ = 64 * PInfinity := by ring

/-- Both ACTUAL rank-one coefficients have the quantitative witness.
Only d=2/order-sum0 can be active;all other types use a zero-mass witness. -/
theorem bounded_one (A : ℕ → ℝ) (hA : ∀ d, 0 ≤ A d) (ha : baseConstant ≤ A 2) :
    Bounded A 1 := by
  intro d z
  by_cases hactive : 2 ≤ d ∧ (∑ i, recordOrder (z i)) + 2 * d = 4
  · have hd : d = 2 := by omega
    have hsum : (∑ i, recordOrder (z i)) = 0 := by omega
    have hf := factorialWeight_of_order_sum_zero z hsum
    obtain ⟨E, he, hm⟩ := positive_one_witness z
    obtain ⟨F, heF, hmF⟩ := negative_one_witness z
    have hbase : baseConstant ≤ A d := by simpa only [hd] using ha
    refine ⟨⟨E, he, ?_⟩, ⟨F, heF, ?_⟩⟩
    · simpa only [hf, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, div_one] using
        (gamma_le_base_of_mass_le_sixteen 1 E hm).trans hbase
    · simpa only [hf, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, div_one] using
        (gamma_le_base_of_mass_le_sixteen 1 F hmF).trans hbase
  · have hi : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ (0 + 1) + 3 := by
      by_cases hd : d < 2
      · exact Or.inl hd
      · exact Or.inr (by intro hw; apply hactive; exact ⟨by omega, by omega⟩)
    exact ⟨positive_bound_mono (by simpa using hA d) (positive_inactive_bound z 0 hi),
      negative_bound_mono (by simpa using hA d) (negative_inactive_bound z 0 hi)⟩

theorem exists_positive_stage_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (N j : ℕ) (hN : j + 1 ≤ N) (hR : Bounded A (j + 1))
    (q : Fin (j + 1 + 4 + 1) × Fin (j + 1 + 1)) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 4) j,
      (∀ cd V, orderedCoefficient z (j + 1 + 4) (j + 1)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable (.inr ⟨j + 1, (0, q)⟩) s)) V = assemble C V cd) ∧
      gamma (j + 1) C * factorialWeight z / ((j + 1).factorial : ℝ) ≤
        A d * ((j + 1 : ℕ) : ℝ) := by
  obtain ⟨⟨C, he, hm⟩, _⟩ := hR d z
  refine ⟨C, ?_, hm⟩
  intro cd V
  exact (positive_stage_coefficient z N (j + 1) hN q V cd).trans (congrFun (he V) cd).symm

theorem exists_negative_stage_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (N j : ℕ) (hN : j + 1 ≤ N) (hR : Bounded A (j + 1))
    (q : Fin (j + 1 + 4 + 1) × Fin (j + 1 + 1)) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) j (j + 4),
      (∀ cd V, orderedCoefficient z (j + 1) (j + 1 + 4)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable (.inr ⟨j + 1, (1, q)⟩) s)) V = assemble C V cd) ∧
      gamma (j + 1) C * factorialWeight z / ((j + 1).factorial : ℝ) ≤
        A d * ((j + 1 : ℕ) : ℝ) := by
  obtain ⟨_, ⟨C, he, hm⟩⟩ := hR d z
  refine ⟨C, ?_, hm⟩
  intro cd V
  exact (negative_stage_coefficient z N (j + 1) hN q V cd).trans (congrFun (he V) cd).symm

/-- A genuine selected native record inherits BOTH the full stage input
evaluation and quantitative mass from ordinary rank IH. No extra inner
evaluation/representation/mass field is assumed. -/
theorem exists_selected_record_stage_bound {d : ℕ} (z : Fin d → RecordVariable) (A : ℕ → ℝ)
    (x : RecordVariable) (t N n m : ℕ) (c : Fin 2)
    (htype : recordType x = .inr (t, c)) (ht : 0 < t) (hN : t ≤ N)
    (hR : Bounded A t) (hp : leftValence x = n + 1) (hq : rightValence x = m + 1) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m,
      (∀ cd V, orderedCoefficient z (leftValence x) (rightValence x)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable x s)) V = castTensor hp.symm hq.symm (assemble C V cd)) ∧
      gamma t C * factorialWeight z / (t.factorial : ℝ) ≤ A d * (t : ℝ) := by
  rcases x with u | ⟨s, c', q⟩
  · cases htype
  · change Sum.inr (s, c') = Sum.inr (t, c) at htype
    have hs : s = t := congrArg Prod.fst (Sum.inr.inj htype)
    subst s
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    fin_cases c'
    · have hn : n = j + 4 := by
        change (j + 1) + 4 = n + 1 at hp
        omega
      have hm : m = j := by
        change j + 1 = m + 1 at hq
        omega
      subst n
      subst m
      obtain ⟨C, he, hmass⟩ := exists_positive_stage_bound z A N j hN hR q
      refine ⟨C, ?_, hmass⟩
      intro cd V
      convert! he cd V using 1
    · have hn : n = j := by
        change j + 1 = n + 1 at hp
        omega
      have hm : m = j + 4 := by
        change (j + 1) + 4 = m + 1 at hq
        omega
      subst n
      subst m
      obtain ⟨C, he, hmass⟩ := exists_negative_stage_bound z A N j hN hR q
      refine ⟨C, ?_, hmass⟩
      intro cd V
      convert! he cd V using 1

end ProjectiveTwistorEinsteinGerms.NormalizedQQuantitativeRankBases
end
