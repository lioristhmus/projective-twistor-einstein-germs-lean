module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQABCInductionBase

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQSelectedRecordABCInput

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OriginalOrderedTypePartition
open ActualABCAssembly ABCAtomicMass ActualContractionTensor BiTensorDiagonal
open NormalizedQABCInductionBase

/-- Supply the EXACT inner evaluation required by the actual insertion
theorem, from an ordinary rank IH alone. The selected source record may have
any component; its proved valences determine the original stripped ABC ranks.
No representation field, pure-input restriction, or polynomial bridge. -/
theorem exists_selected_record_stage_ABC {d : ℕ} (z : Fin d → RecordVariable)
    (x : RecordVariable) (t N n m : ℕ) (c : Fin 2)
    (htype : recordType x = .inr (t, c)) (ht : 0 < t) (hN : t ≤ N)
    (hR : Represented t) (hp : leftValence x = n + 1) (hq : rightValence x = m + 1) :
    ∃ C : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) n m,
      ∀ cd V, orderedCoefficient z (leftValence x) (rightValence x)
        (fun s => FiniteSpencerPositionRank.recursiveGenerator (NormalizedSpencerCore.stage N) cd
          (componentVariable x s)) V = castTensor hp.symm hq.symm (assemble C V cd) := by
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
      obtain ⟨C, he⟩ := exists_positive_stage_ABC z N j hN hR q
      refine ⟨C, ?_⟩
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
      obtain ⟨C, he⟩ := exists_negative_stage_ABC z N j hN hR q
      refine ⟨C, ?_⟩
      intro cd V
      convert! he cd V using 1

end ProjectiveTwistorEinsteinGerms.NormalizedQSelectedRecordABCInput
end
