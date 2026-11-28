module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQCoefficientRankGates
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAssemblyLinear

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQDegreeWeight

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalCandidateWeightedHomogeneity
open ActualABCAssembly ABCAtomicMass NormalizedSpencerCoefficientRecurrence
open scoped BigOperators

/-- The paper derivative order; the independent scalar has order zero. -/
def typeOrder : RecordType → ℕ
  | .inl _ => 0
  | .inr (j, _) => j

def recordOrder (z : RecordVariable) : ℕ := typeOrder (recordType z)

theorem recordOrder_component (z : RecordVariable)
    (s : Fin (leftValence z + 1) × Fin (rightValence z + 1)) :
    recordOrder (componentVariable z s) = recordOrder z :=
  congrArg typeOrder (recordType_componentVariable z s)

theorem recordWeight_as_order (z : RecordVariable) :
    recordWeight z = recordOrder z + 2 := by
  rcases z with u | ⟨j, c, q⟩ <;> rfl

/-- Scalar correction retains the independent Lambda input; both spin
chiralities have the SAME derivative-order bookkeeping. -/
theorem input_valence_orders {d : ℕ} (z : Fin d → RecordVariable) :
    (∑ i, leftValence (z i)) + (∑ i, rightValence (z i)) +
      4 * (∑ i, scalarWeight (z i)) = 2 * (∑ i, recordOrder (z i)) + 4 * d := by
  calc
    _ = ∑ i : Fin d, (leftValence (z i) + rightValence (z i) + 4 * scalarWeight (z i)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i : Fin d, 2 * (recordOrder (z i) + 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← recordWeight_as_order]
      exact variable_valence (z i)
    _ = 2 * (∑ i, recordOrder (z i)) + 4 * d := by
      simp [Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

/-- The ACTUAL nonzero full coefficient satisfies the exact B.4
degree/order equation, not an assumed homogeneous source contract. -/
theorem positive_degree_weight {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index)
    (h : positiveCoefficient z r V ab ≠ 0) :
    2 ≤ d ∧ (∑ i, recordOrder (z i)) + 2 * d = r + 3 := by
  have hg := NormalizedQCoefficientRankGates.positive_full_gates z r ab V h
  have hv := input_valence_orders z
  exact ⟨hg.2.1, by omega⟩

theorem negative_degree_weight {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index)
    (h : negativeCoefficient z r V ab ≠ 0) :
    2 ≤ d ∧ (∑ i, recordOrder (z i)) + 2 * d = r + 3 := by
  have hg := NormalizedQCoefficientRankGates.negative_full_gates z r ab V h
  have hv := input_valence_orders z
  exact ⟨hg.2.1, by omega⟩

theorem positive_wrong_weight_zero {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d ≠ r + 3)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    positiveCoefficient z r V ab = 0 := by
  by_contra hn
  exact hw (positive_degree_weight z r V ab hn).2

theorem negative_wrong_weight_zero {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hw : (∑ i, recordOrder (z i)) + 2 * d ≠ r + 3)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    negativeCoefficient z r V ab = 0 := by
  by_contra hn
  exact hw (negative_degree_weight z r V ab hn).2

/-- Wrong degree/weight receives a uniform ORIGINAL ABC witness of mass
ZERO, before the quantitative finite sums in the paper induction. -/
theorem positive_inactive_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hinactive : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ (r + 1) + 3) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
      (∀ V, assemble E V = fun ab => positiveCoefficient z (r + 1) V ab) ∧ mass E = 0 := by
  refine ⟨0, ?_, mass_zero⟩
  intro V
  have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
      (fun i => rightValence (z i)) (r + 4) r) V = 0 := (ABCAssemblyLinear.assembleLinear V).map_zero
  rw [hzero]
  funext ab
  apply Eq.symm
  by_contra hn
  obtain ⟨hd, hw⟩ := positive_degree_weight z (r + 1) V ab hn
  rcases hinactive with ha | ha
  · omega
  · exact ha hw

theorem negative_inactive_ABC {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ)
    (hinactive : d < 2 ∨ (∑ i, recordOrder (z i)) + 2 * d ≠ (r + 1) + 3) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
      (∀ V, assemble E V = fun ab => negativeCoefficient z (r + 1) V ab) ∧ mass E = 0 := by
  refine ⟨0, ?_, mass_zero⟩
  intro V
  have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
      (fun i => rightValence (z i)) r (r + 4)) V = 0 := (ABCAssemblyLinear.assembleLinear V).map_zero
  rw [hzero]
  funext ab
  apply Eq.symm
  by_contra hn
  obtain ⟨hd, hw⟩ := negative_degree_weight z (r + 1) V ab hn
  rcases hinactive with ha | ha
  · omega
  · exact ha hw

end ProjectiveTwistorEinsteinGerms.NormalizedQDegreeWeight
end
