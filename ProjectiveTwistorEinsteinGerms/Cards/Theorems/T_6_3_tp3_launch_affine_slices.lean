module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **Group 5, component `.affine i j s`.** For the successor normalizations, the germ comparisons
of the contact maps and the multiplier (group 2), of the entry `(0, 1)` of `.optical i j false`
(block TP3), and of the Cauchy values `.cauchy i 0`, `.cauchy j 0` (block TO) give the germ
comparison of the stored affine components at every point of their core. -/
def T_6_3_tp3_launch_affine_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (s : Fin 6), ∀ (x : P9Pt), (((x, (0 : ℂ)) : P9Pt × ℂ) ∈ StoredSkyCore (.affine i j s)) → (∀ q : Fin 5, F.X N p (.contact i j q) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.optical i j false 0 1) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false 0 1) y)) → (F.X N p (.cauchy i 0) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y)) → (F.X N p (.cauchy j 0) =ᶠ[𝓝 (k5Transition i j x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy j 0) y)) → F.X N p (.affine i j s) =ᶠ[𝓝 (x, (0 : ℂ))]
      fun w => jetTrunc N (fun ε => B.Y p ε (.affine i j s) w)

end ProjectiveTwistorEinsteinGerms.Cards
