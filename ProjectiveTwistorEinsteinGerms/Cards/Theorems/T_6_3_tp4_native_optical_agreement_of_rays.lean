module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_clocked_optical_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- **The native optical agreement from the ray jet agreement.** -/
def T_6_3_tp4_native_optical_agreement_of_rays : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {DF : GenerationDomains}, ∀ {DB : GenerationDomains}, ∀ (N : ℕ), ∀ {YF : ℂ → StoredRayTuple ℂ}, ∀ {YB : ℂ → StoredRayTuple ℂ}, ∀ {physF : ℂ → RayTuple K5Chart}, ∀ {physB : ℂ → RayTuple K5Chart}, ∀ {SF : ℂ → RayTuple K5Chart}, ∀ {SB : ℂ → RayTuple K5Chart}, ∀ {gF : ℂ → MetricField}, ∀ {gB : ℂ → MetricField}, ∀ (i : K5Chart), ∀ {z₀ : P9Pt}, (TP4SideInputs P DF YF physF SF gF i z₀) → (TP4SideInputs P DB YB physB SB gB i z₀) → (∀ᶠ w in 𝓝 ((0 : MPt), launchRayAngle z₀),
      jetTrunc N (fun ε => YF ε (.graph i) w) = jetTrunc N (fun ε => YB ε (.graph i) w)) → (LaunchRayJetAgreement P N YF YB SF SB gF gB i z₀) → TP4NativeOpticalAgreement P N YF YB SF SB gF gB i z₀

end ProjectiveTwistorEinsteinGerms.Cards
