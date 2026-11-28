module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set FixedTangent
open scoped Topology

/-- Statement card for the all-chart five-coordinate graph law of a normalized
finite trial scalar family on a contact stage with oriented independent
logarithms (Section 5, `NormalizedTrialAllGraphLaws`). -/
def T_5_moser_normalized_trial_all_graph_laws_v1 : Prop :=
  ∀ {N : ℕ} (C : GenerationStage N) (_st : IsFiniteContactStage C)
    (P : GenerationPresentation)
    (_oriented : ∀ i j : K5Chart, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (_body : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (_logs : ∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (_points : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, C.point i j z =
      generationPointFromLog N (C.logCoeff i j) i j z)
    (f : FiniteScalarFamily N) (x : MPt) (r : ℝ) (_hr : 1 < r) (_s : IsNormalizedFiniteScalarFamilyOn C f x r),
    let F := finiteTrialScalarOfLower f
    ∀ σ τ q, (q 0, q 1) ∈ p1p1Overlap r σ τ →
      jetTruncVec N (fun t => finiteTrialScalarImage C F σ.swap τ.swap (t, q)) =
      jetTruncVec N (fun t => finiteTrialScalarTarget C F σ.swap τ.swap (t, q))

end ProjectiveTwistorEinsteinGerms.Cards
