module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Metric

/-- Unfold the read; the reverse transition returns to the source point. -/
theorem S_c_1_cech_read_at_overlap_v1 (cocycle : T_5_flat_charts_cocycle) :
    T_c_1_cech_read_at_overlap := by
  intro P a i j z common w cut
  have back : k5Transition j i w = z := (cocycle.2.1 i j z common).2
  simp only [appendixCReadFixedLift, back, cut, appendixCCechCut]

end ProjectiveTwistorEinsteinGerms.Cards
