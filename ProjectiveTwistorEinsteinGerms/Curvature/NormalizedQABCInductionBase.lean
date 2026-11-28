module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKCoefficientMass
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpencerPositionRank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQABCInductionBase

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient ActualABCAssembly ABCAtomicMass
open NormalizedSpencerCoefficientRecurrence

/-- An explicit rank-induction proposition about the ACTUAL full coefficients.
Rank zero is zero, not an ABC output with an invalid negative spin degree.
At positive rank the witness is chosen BEFORE all independent full inputs. -/
def Represented : ℕ → Prop
  | 0 => ∀ (d : ℕ) (z : Fin d → RecordVariable) V ab,
      positiveCoefficient z 0 V ab = 0 ∧ negativeCoefficient z 0 V ab = 0
  | r + 1 => ∀ (d : ℕ) (z : Fin d → RecordVariable),
      (∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (r + 4) r,
        ∀ V, assemble E V = fun ab => positiveCoefficient z (r + 1) V ab) ∧
      (∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) r (r + 4),
        ∀ V, assemble E V = fun ab => negativeCoefficient z (r + 1) V ab)

theorem represented_zero : Represented 0 := by
  intro d z V ab
  exact ⟨positive_zero z V ab, negative_zero z V ab⟩

/-- The rank-one base uses the ORIGINAL ABC weighted infimum mass. -/
theorem positive_one_witness {d : ℕ} (z : Fin d → RecordVariable) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) 4 0,
      (∀ V, assemble E V = fun ab => positiveCoefficient z 1 V ab) ∧ mass E ≤ 16 := by
  obtain ⟨E, he, hm⟩ := NormalizedKCoefficientMass.exists_positive_Spencer_ABC_linear_bound z 0
  refine ⟨E, ?_, ?_⟩
  · intro V
    funext ab
    exact (congrFun (he V) ab).trans (positive_one z V ab).symm
  · norm_num at hm
    exact hm

theorem negative_one_witness {d : ℕ} (z : Fin d → RecordVariable) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) 0 4,
      (∀ V, assemble E V = fun ab => negativeCoefficient z 1 V ab) ∧ mass E ≤ 16 := by
  obtain ⟨E, he, hm⟩ := NormalizedKCoefficientMass.exists_negative_Spencer_ABC_linear_bound z 0
  refine ⟨E, ?_, ?_⟩
  · intro V
    funext ab
    exact (congrFun (he V) ab).trans (negative_one z V ab).symm
  · norm_num at hm
    exact hm

theorem represented_one : Represented 1 := by
  intro d z
  obtain ⟨E, he, _⟩ := positive_one_witness z
  obtain ⟨F, hf, _⟩ := negative_one_witness z
  exact ⟨⟨E, he⟩, ⟨F, hf⟩⟩

/-- Every active stage row is the actual recursive coefficient, uniformly
on the input tensors and on the dummy component of the source record. -/
theorem positive_stage_coefficient {d : ℕ} (z : Fin d → RecordVariable)
    (N r : ℕ) (hr : r ≤ N) (q : Fin (r + 4 + 1) × Fin (r + 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd : Index) :
    orderedCoefficient z (r + 4) r
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (.inr ⟨r, (0, q)⟩) s)) V = positiveCoefficient z r V cd := by
  unfold positiveCoefficient
  apply congrArg (fun P => orderedCoefficient z (r + 4) r P V)
  funext s
  change NormalizedSpencerCore.stage N cd r (0, s) =
    NormalizedSpencerCore.recursiveWord cd r (0, s)
  exact NormalizedSpencerCore.stage_diagonal N r cd (0, s) hr

/-- Negative chirality retains the physical exchange of the two spin slots. -/
theorem negative_stage_coefficient {d : ℕ} (z : Fin d → RecordVariable)
    (N r : ℕ) (hr : r ≤ N) (q : Fin (r + 4 + 1) × Fin (r + 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (cd : Index) :
    orderedCoefficient z r (r + 4)
      (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
        (componentVariable (.inr ⟨r, (1, q)⟩) s)) V = negativeCoefficient z r V cd := by
  unfold negativeCoefficient
  apply congrArg (fun P => orderedCoefficient z r (r + 4) P V)
  funext s
  change NormalizedSpencerCore.stage N cd r (1, (s.2, s.1)) =
    NormalizedSpencerCore.recursiveWord cd r (1, (s.2, s.1))
  exact NormalizedSpencerCore.stage_diagonal N r cd (1, (s.2, s.1)) hr

/-- The ordinary rank IH supplies the inner-stage C evaluation; it is not
an additional field or assumed representation of the original recursion. -/
theorem exists_positive_stage_ABC {d : ℕ} (z : Fin d → RecordVariable)
    (N j : ℕ) (hN : j + 1 ≤ N) (hR : Represented (j + 1))
    (q : Fin (j + 1 + 4 + 1) × Fin (j + 1 + 1)) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 4) j,
      ∀ cd V, orderedCoefficient z (j + 1 + 4) (j + 1)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable (.inr ⟨j + 1, (0, q)⟩) s)) V = assemble C V cd := by
  obtain ⟨⟨C, he⟩, _⟩ := hR d z
  refine ⟨C, ?_⟩
  intro cd V
  exact (positive_stage_coefficient z N (j + 1) hN q V cd).trans (congrFun (he V) cd).symm

theorem exists_negative_stage_ABC {d : ℕ} (z : Fin d → RecordVariable)
    (N j : ℕ) (hN : j + 1 ≤ N) (hR : Represented (j + 1))
    (q : Fin (j + 1 + 4 + 1) × Fin (j + 1 + 1)) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) j (j + 4),
      ∀ cd V, orderedCoefficient z (j + 1) (j + 1 + 4)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable (.inr ⟨j + 1, (1, q)⟩) s)) V = assemble C V cd := by
  obtain ⟨_, ⟨C, he⟩⟩ := hR d z
  refine ⟨C, ?_⟩
  intro cd V
  exact (negative_stage_coefficient z N (j + 1) hN q V cd).trans (congrFun (he V) cd).symm

end ProjectiveTwistorEinsteinGerms.NormalizedQABCInductionBase
end
