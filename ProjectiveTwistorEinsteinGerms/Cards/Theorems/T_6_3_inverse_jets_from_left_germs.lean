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

/-- Compare the actual inverse branches at fixed target points. Only
forward-map jets and the two actual left-inverse equations are inputs. -/
def T_6_3_inverse_jets_from_left_germs : Prop :=
  ∀ (ι : Type), ∀ [Fintype ι], ∀ (N : ℕ), ∀ (F : ℂ × (ι → ℂ) → ι → ℂ), ∀ (C : ℂ × (ι → ℂ) → ι → ℂ), ∀ (J : ℂ × (ι → ℂ) → ι → ℂ), ∀ (I : ℂ × (ι → ℂ) → ι → ℂ), ∀ (a : ι → ℂ), ∀ (w : ι → ℂ), (F (0,a) = w) → (C (0,a) = w) → (AnalyticAt ℂ F (0,a)) → (AnalyticAt ℂ C (0,a)) → (AnalyticAt ℂ J (0,w)) → (AnalyticAt ℂ I (0,w)) → (∀ᶠ z in 𝓝 ((0:ℂ),a), J (z.1,F z) = z.2) → (∀ᶠ z in 𝓝 ((0:ℂ),a), I (z.1,C z) = z.2) → (∀ᶠ u in 𝓝 a, jetTruncVec N (fun s => F (s,u)) = jetTruncVec N (fun s => C (s,u))) → ∀ᶠ y in 𝓝 w, jetTruncVec N (fun s => J (s,y)) = jetTruncVec N (fun s => I (s,y))

end ProjectiveTwistorEinsteinGerms.Cards
