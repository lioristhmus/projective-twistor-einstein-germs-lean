module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTheorem33

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ActualGroupedAnalyticRecordSpace OriginalRecordFlowPacket OriginalTheorem33

def T_3_3_record_flow_convergence : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ S : Set (Record R), Bornology.IsBounded S →
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X ∈ S, ‖X‖ ≤ M) ∧
      ∀ (B A : ℝ), 0 ≤ B → 0 ≤ A → ∀ n : ℕ,
        ∃ D : Domains B A M R n, Conclusion.{0} D

end ProjectiveTwistorEinsteinGerms.Cards
