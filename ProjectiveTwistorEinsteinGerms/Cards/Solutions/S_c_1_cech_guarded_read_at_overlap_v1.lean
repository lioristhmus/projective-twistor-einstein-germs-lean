module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_guarded_read_at_overlap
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

theorem S_c_1_cech_guarded_read_at_overlap_v1.c1CechBidisc (R : ℝ) :
    p1p1ChartDomain R = ball (0 : ℂ) R ×ˢ ball 0 R := by
  ext q
  simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]

theorem S_c_1_cech_guarded_read_at_overlap_v1.c1CechTubeAngle {δ r R : ℝ} (nested : r ≤ R) {w : P9Pt}
    (hw : w ∈ k5Tube δ r) :
    (w 2, w 4) ∈ p1p1ChartDomain R := by
  rw [c1CechBidisc]
  simpa only [mem_prod, mem_ball, dist_zero_right] using
    And.intro (hw.2.2.2.1.trans_le nested) (hw.2.2.2.2.trans_le nested)

/-- Both angular points lie in the guard, so the guarded read is the plain read. -/
theorem S_c_1_cech_guarded_read_at_overlap_v1 (cocycle : T_5_flat_charts_cocycle)
    (readAt : T_c_1_cech_read_at_overlap) : T_c_1_cech_guarded_read_at_overlap := by
  intro P R r δ nested a i j z hz common w cut hw
  have reverse := cocycle.2.1 i j z common
  have hwBack : k5Transition j i w ∈ k5Tube δ r := by
    change k5Transition j i (k5Transition i j z) ∈ k5Tube δ r
    rw [reverse.2]
    exact hz
  have inGuard : w ∈ appendixCAngularLiftOverlap R i j :=
    ⟨reverse.1, S_c_1_cech_guarded_read_at_overlap_v1.c1CechTubeAngle nested hw,
      S_c_1_cech_guarded_read_at_overlap_v1.c1CechTubeAngle nested hwBack⟩
  rw [appendixCGuardedReadFixedLift, ite_eq_left inGuard]
  exact readAt P a i j z common

end ProjectiveTwistorEinsteinGerms.Cards
