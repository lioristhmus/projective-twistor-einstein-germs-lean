module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Statement of `tr3_coeff_sub_of_jetTruncVec`. -/
def T_6_3_tr3_coeff_sub_of_jet_trunc_vec : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ (N : ℕ), ∀ {f : ℂ → ι → ℂ}, ∀ {g : ℂ → ι → ℂ}, (AnalyticAt ℂ f 0) → (AnalyticAt ℂ g 0) → (jetTruncVec N f = jetTruncVec N g) → ∀ k ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) k = 0

end ProjectiveTwistorEinsteinGerms.Cards
