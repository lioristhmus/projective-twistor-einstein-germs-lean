module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- A vector `v` with `g(v, e_k) = ∇_k` for every coordinate vector `e_k`, `g` invertible, is
`(gᵀ)⁻¹ ∇`. -/
def T_6_3_to5_velocity_eq_field : Prop :=
  ∀ {A : Matrix Index Index ℂ}, (A.det ≠ 0) → ∀ {v : MPt}, ∀ {grad : MPt}, (∀ k : Index, metricPair A v (Pi.single k 1) = grad k) → v = (Matrix.transpose A)⁻¹.mulVec grad

end ProjectiveTwistorEinsteinGerms.Cards
