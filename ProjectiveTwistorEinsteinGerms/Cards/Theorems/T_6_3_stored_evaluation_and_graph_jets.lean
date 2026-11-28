module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Read the actual E4 and its inverse before composing the stored scalar
graphs. The input comparison uses only fixed physical launch points prior
to evaluation. It does not assume any jet equality of evaluation inverses
or agreement of inverse branches away from the mark. -/
def T_6_3_stored_evaluation_and_graph_jets : Prop :=
  ∀ (N : ℕ), ∀ (Yf : ℂ → StoredRayTuple ℂ), ∀ (Yc : ℂ → StoredRayTuple ℂ), (StoredFourEvaluationLaws Yf) → (StoredFourEvaluationLaws Yc) → (∀ j, ∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => preEvalGraph Yf (false,false) (fourPointDirection j) (s,x)) =
      jetTrunc N (fun s => preEvalGraph Yc (false,false) (fourPointDirection j) (s,x))) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → (∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => preEvalGraph Yf i q (s,x)) =
      jetTrunc N (fun s => preEvalGraph Yc i q (s,x))) → (∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) false x) =
      jetTruncVec N (fun s => storedEval (Yc s) false x)) ∧
    (∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) true x) =
      jetTruncVec N (fun s => storedEval (Yc s) true x)) ∧
    ∀ᶠ x in 𝓝 (0:MPt), jetTrunc N (fun s => Yf s (.graph i) (x,q)) =
      jetTrunc N (fun s => Yc s (.graph i) (x,q))

end ProjectiveTwistorEinsteinGerms.Cards
