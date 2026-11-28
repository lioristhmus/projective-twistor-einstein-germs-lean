module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Group 5, component `.hit`: for the successor normalizations, the germ comparison of the
stored contact transitions gives that of the stored hit maps. -/
def T_6_3_launch_hit_slices_of_contact : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i j : K5Chart) (q : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j q) →
      F.X N p (.contact i j q) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y)) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (q : Fin 5), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.hit i j q)) → F.X N p (.hit i j q) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hit i j q) y)

end ProjectiveTwistorEinsteinGerms.Cards
