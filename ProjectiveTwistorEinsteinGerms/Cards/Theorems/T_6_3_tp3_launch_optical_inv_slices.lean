module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **Group 5, component `.optical i j true m n`.** For the successor normalizations, the germ
comparison of the four entries of `.optical i j false` gives that of the inverse entries. -/
def T_6_3_tp3_launch_optical_inv_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j true m n)) → (∀ a b, F.X N p (.optical i j false a b) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false a b) y)) → F.X N p (.optical i j true m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j true m n) y)

end ProjectiveTwistorEinsteinGerms.Cards
