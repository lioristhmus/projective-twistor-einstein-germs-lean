module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Two actual angular selections of joint material readouts have the same
jets if their fixed-argument readouts agree and their central old direction
agrees. This compares every component of the readout at the moving angles. -/
def T_6_3_joint_direction_jets_from_fixed_readouts : Prop :=
  ∀ {X : Type}, ∀ {ι : Type}, ∀ {κ : Type}, ∀ [NormedAddCommGroup X], ∀ [NormedSpace ℂ X], ∀ [FiniteDimensional ℂ X], ∀ [CompleteSpace X], ∀ [Fintype ι], ∀ [Fintype κ], ∀ (N : ℕ), ∀ (zF : ℂ × (X × (ι → ℂ)) → κ → ℂ), ∀ (zC : ℂ × (X × (ι → ℂ)) → κ → ℂ), ∀ (uF : ℂ × (X × (ι → ℂ)) → ι → ℂ), ∀ (uC : ℂ × (X × (ι → ℂ)) → ι → ℂ), ∀ (angle : ι → κ), ∀ (x₀ : X), ∀ (q₀ : ι → ℂ), ∀ (u₀ : ι → ℂ), (AnalyticAt ℂ zF (0,x₀,u₀)) → (AnalyticAt ℂ zC (0,x₀,u₀)) → (AnalyticAt ℂ uF (0,x₀,q₀)) → (AnalyticAt ℂ uC (0,x₀,q₀)) → (uF (0,x₀,q₀) = u₀) → (uC (0,x₀,q₀) = u₀) → (∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zF (z.1,z.2.1,uF z) (angle j)) = z.2.2) → (∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zC (z.1,z.2.1,uC z) (angle j)) = z.2.2) → (∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,u₀),
      jetTruncVec N (fun ε => zF (ε,p)) = jetTruncVec N (fun ε => zC (ε,p))) → ∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,q₀),
      jetTruncVec N (fun ε => uF (ε,p)) = jetTruncVec N (fun ε => uC (ε,p)) ∧
      jetTruncVec N (fun ε => zF (ε,p.1,uF (ε,p))) =
        jetTruncVec N (fun ε => zC (ε,p.1,uC (ε,p)))

end ProjectiveTwistorEinsteinGerms.Cards
