module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_raised_curvature_contract

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_raised_curvature_contract_v1.perm3 (f : Index → Index → Index → ℂ) :
    ∑ b, ∑ c, ∑ n, f b c n = ∑ n, ∑ b, ∑ c, f b c n := by
  calc ∑ b, ∑ c, ∑ n, f b c n = ∑ b, ∑ n, ∑ c, f b c n :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ n, ∑ b, ∑ c, f b c n := Finset.sum_comm

theorem S_4_raised_curvature_contract_v1 : T_4_raised_curvature_contract := by
  intro g x v w u m
  have t1 : (∑ a, ∑ b, ∑ c, v a * w b * u c * coordPartial a (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x) =
      ∑ a, v a * ∑ b, ∑ c, w b * u c * coordPartial a (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  have t2 : (∑ a, ∑ b, ∑ c, v a * w b * u c * coordPartial b (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a c m) x) =
      ∑ a, w a * ∑ b, ∑ c, v b * u c * coordPartial a (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  have t3 : (∑ a, ∑ b, ∑ c, v a * w b * u c * ∑ n,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a n m *
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x b c n) =
      christoffelAction g x v (christoffelAction g x w u) m := by
    unfold christoffelAction
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [S_4_raised_curvature_contract_v1.perm3]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  have t4 : (∑ a, ∑ b, ∑ c, v a * w b * u c * ∑ n,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x b n m *
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a c n) =
      christoffelAction g x w (christoffelAction g x v u) m := by
    unfold christoffelAction
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [S_4_raised_curvature_contract_v1.perm3]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  unfold raisedCurvature
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [t1, t2, t3, t4]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
