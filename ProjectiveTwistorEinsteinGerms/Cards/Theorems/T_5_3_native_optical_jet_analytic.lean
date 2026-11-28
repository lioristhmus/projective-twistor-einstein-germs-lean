module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

def T_5_3_native_optical_jet_analytic : Prop :=
  ∀ (f : K5Dir → ℂ) (q : K5Dir),
    (AnalyticAt ℂ f q) →
    (AnalyticAt ℂ (k5Jet1 f) q)

end ProjectiveTwistorEinsteinGerms.Cards
