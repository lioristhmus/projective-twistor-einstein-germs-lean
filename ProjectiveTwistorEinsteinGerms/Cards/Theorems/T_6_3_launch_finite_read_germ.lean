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

/-- The finite readout `F.X = jetTrunc Y` as a germ at every core point. -/
def T_6_3_launch_finite_read_germ : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ F.nearby) → (HasCommonSkyBuffer (F.domain N p)) → ∀ (Y : ℂ → StoredRayTuple ℂ), (∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)) → ∀ (s : StoredRayComponent), ∀ (x : StoredRayArgument s), (x ∈ StoredSkyCore s) → F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => Y ε s y)

end ProjectiveTwistorEinsteinGerms.Cards
