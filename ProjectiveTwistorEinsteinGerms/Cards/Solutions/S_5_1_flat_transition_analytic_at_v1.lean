module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_1_flat_transition_analytic_at_v1.main (osgood : T_holo_osgood) (flat : T_5_flat_charts_contact)
    (i j : K5Chart) {U : Set P9Pt} (op : IsOpen U) (reg : U ⊆ k5Overlap i j)
    (x : P9Pt) (hx : x ∈ U) : AnalyticAt ℂ (k5Transition i j) x := by
  apply analyticAt_pi_iff.mpr
  intro d
  apply osgood P9Pt U _ op _ x hx
  intro z hz
  exact ((hasFDerivAt_apply (𝕜 := ℂ) d (k5Transition i j z)).comp z
    (flat.1 i j z (reg hz)).1.hasFDerivAt).differentiableAt.differentiableWithinAt

theorem S_5_1_flat_transition_analytic_at_v1 (h1 : T_holo_osgood) (h2 : T_5_flat_charts_contact) : T_5_1_flat_transition_analytic_at :=
  @S_5_1_flat_transition_analytic_at_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
