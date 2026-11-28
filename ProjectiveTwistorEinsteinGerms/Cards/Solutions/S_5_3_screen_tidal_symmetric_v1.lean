module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private theorem reverseSum (f : Index → Index → Index → Index → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem S_5_3_screen_tidal_symmetric_v1 : T_5_3_screen_tidal_symmetric := by
  intro g x k E hg hdet hs
  have h := ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g x hg hdet hs
  ext i j
  simp only [opticalScreenCurvature,Matrix.transpose_apply,Matrix.of_apply,opticalMetricRiemann]
  conv_lhs => rw [reverseSum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hrev : curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x d c b a =
      curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c d := by
    rw [h.pair_swap b a d c,h.first_swap a b d c,h.last_swap a b c d,neg_neg]
  rw [hrev]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
