module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Group 3 (evaluation and evaluated graph) of the slice hypothesis of Theorem 6.3, on
the successor normalizations, from the pre-evaluation graph germs. -/
def T_6_3_launch_evaluated_graph_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {W : CartanGenerationWitness k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) → (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) ∧
    ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)

end ProjectiveTwistorEinsteinGerms.Cards
