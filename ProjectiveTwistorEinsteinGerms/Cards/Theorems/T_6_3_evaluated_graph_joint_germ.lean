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

/-- Composition at a moving physical launch preserves the position/angle
germ at every retained direction, including the edge of the bidisc. -/
def T_6_3_evaluated_graph_joint_germ : Prop :=
  ∀ (N : ℕ), ∀ (Yf : ℂ → StoredRayTuple ℂ), ∀ (Yc : ℂ → StoredRayTuple ℂ), ∀ (i : K5Chart), ∀ (q : K5Dir), (AnalyticAt ℂ (storedEvalFamily Yf true) (0,0)) → (AnalyticAt ℂ (storedEvalFamily Yc true) (0,0)) → (storedEval (Yf 0) true 0 = 0) → (∀ᶠ x in 𝓝 (0:MPt), jetTruncVec N (fun s => storedEval (Yf s) true x) =
      jetTruncVec N (fun s => storedEval (Yc s) true x)) → (AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => Yf z.1 (.graphBeforeEvaluation i) z.2) (0,0,q)) → (AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => Yc z.1 (.graphBeforeEvaluation i) z.2) (0,0,q)) → (∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), jetTrunc N (fun s => Yf s (.graphBeforeEvaluation i) z) =
      jetTrunc N (fun s => Yc s (.graphBeforeEvaluation i) z)) → (∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      Yf s (.graph i) z = Yf s (.graphBeforeEvaluation i) (storedEval (Yf s) true z.1,z.2)) → (∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      Yc s (.graph i) z = Yc s (.graphBeforeEvaluation i) (storedEval (Yc s) true z.1,z.2)) → ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), jetTrunc N (fun s => Yf s (.graph i) z) =
      jetTrunc N (fun s => Yc s (.graph i) z)

end ProjectiveTwistorEinsteinGerms.Cards
