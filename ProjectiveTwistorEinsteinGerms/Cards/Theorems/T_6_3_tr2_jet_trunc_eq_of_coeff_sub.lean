module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Statement of `tr2_jetTrunc_eq_of_coeff_sub`. -/
def T_6_3_tr2_jet_trunc_eq_of_coeff_sub : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ (N : ℕ), ∀ {f : ℂ → ι → ℂ}, ∀ {g : ℂ → ι → ℂ}, (AnalyticAt ℂ f 0) → (AnalyticAt ℂ g 0) → (∀ k ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) k = 0) → ∀ (c : ι), jetTrunc N (fun ε => f ε c) = jetTrunc N (fun ε => g ε c)

end ProjectiveTwistorEinsteinGerms.Cards
