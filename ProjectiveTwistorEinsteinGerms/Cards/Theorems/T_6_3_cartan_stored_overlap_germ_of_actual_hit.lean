module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric Set
open scoped Topology

/-- No further normalized overlap field is needed on the Cartan side.
The given actual physical hit germ is read from the same Cartan witness. -/
def T_6_3_cartan_stored_overlap_germ_of_actual_hit : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsLaunchAnalyticNormalization P a W B) → ∀ (p : GenerationParam k), (p ∈ B.nearby) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → (let target := fun u : ℂ × P9Pt => (W.ray p u.1).2.2.1 i j (storedMoser (B.Y p u.1) i false u.2)
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), storedMoser (B.Y p u.1) i false u.2 ∈ (W.ray p u.1).2.1 i j) →
    target (0,z) = generationFlatToPhysical (k5Transition i j z) → AnalyticAt ℂ target (0,z) →
    ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      u.2 ∈ (B.ray p u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap B.D (B.Y p u.1) (W.ray p u.1) i j)

end ProjectiveTwistorEinsteinGerms.Cards
