module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_null_terms
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private theorem sumSkew (f : Index → Index → ℂ) (h : ∀ a b, f a b = -f b a) :
    ∑ a, ∑ b, f a b = 0 := by
  have e : (∑ a, ∑ b, f a b) = -(∑ a, ∑ b, f a b) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b
  linear_combination (1/2 : ℂ) * e

theorem S_5_3_metric_null_terms_v1 : T_5_3_metric_null_terms := by
  intro g x k n hg hd hs
  have alg := ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g x hg hd hs
  constructor
  · unfold opticalMetricRiemann
    apply sumSkew
    intro a b
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [alg.first_swap a b c d]
    ring
  · unfold opticalMetricRiemann
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    apply sumSkew
    intro c d
    rw [alg.last_swap a b c d]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
