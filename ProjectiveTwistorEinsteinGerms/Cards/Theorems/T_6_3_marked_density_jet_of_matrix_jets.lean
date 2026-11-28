module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology

/-- Group 4, slice form: the density jets from the jets of `M = E^* g_phys` and the
fixed trace of the inverse auxiliary metric `σ² • M`, on both sides. -/
def T_6_3_marked_density_jet_of_matrix_jets : Prop :=
  ∀ (N : ℕ), ∀ (σf : ℂ → ℂ), ∀ (σc : ℂ → ℂ), ∀ (Mf : ℂ → Matrix Index Index ℂ), ∀ (Mc : ℂ → Matrix Index Index ℂ), (AnalyticAt ℂ σf 0) → (AnalyticAt ℂ σc 0) → (∀ a b, AnalyticAt ℂ (fun ε => Mf ε a b) 0) → (∀ a b, AnalyticAt ℂ (fun ε => Mc ε a b) 0) → (∀ a b, jetTrunc N (fun ε => Mf ε a b) = jetTrunc N (fun ε => Mc ε a b)) → (∀ᶠ ε in 𝓝 (0:ℂ), (σf ε ^ 2 • Mf ε).det ≠ 0 ∧
      (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σf ε ^ 2 • Mf ε)⁻¹) i j) = 4) → (∀ᶠ ε in 𝓝 (0:ℂ), (σc ε ^ 2 • Mc ε).det ≠ 0 ∧
      (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σc ε ^ 2 • Mc ε)⁻¹) i j) = 4) → (‖σf 0 - 1‖ < 1) → (‖σc 0 - 1‖ < 1) → jetTrunc N σf = jetTrunc N σc

end ProjectiveTwistorEinsteinGerms.Cards
