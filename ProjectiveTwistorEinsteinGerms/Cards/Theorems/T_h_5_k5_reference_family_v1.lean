module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual fixed table supplies each F.4 local reference on all admissible
open conic windows. Its analytic composition law is pointwise on each prescribed
overlap and uses the same operators in both directions. -/
def T_h_5_k5_reference_family_v1 : Prop :=
  (∀ i : K5Chart, h5K5RefOp i i = id) ∧
  (∀ i j : K5Chart, ∀ U V : Set F1PhasePt, IsOpen U → IsOpen V → f1IsConic U → f1IsConic V →
    U ⊆ f1ConicSector → Set.MapsTo (h5TrialRefPhase i j) V U →
    (∀ q ∈ V, i.1 ≠ j.1 → q.1 2 ≠ 0) →
      f4IsAnalyticLocalOpMap U V (h5K5RefOp i j) (fun f q => f (h5TrialRefPhase i j q))) ∧
  (∀ i j k : K5Chart, ∀ U : Set F1PhasePt, ∀ m P, f1ZIsFormalAnalytic m U P →
    f1ZEqOn {q | h5TrialRefPhase i k q ∈ U ∧ (i.1 ≠ j.1 ∨ j.1 ≠ k.1 → q.1 2 ≠ 0)}
      (h5K5RefOp i j (h5K5RefOp j k P)) (h5K5RefOp i k P))

end ProjectiveTwistorEinsteinGerms.Cards
end
