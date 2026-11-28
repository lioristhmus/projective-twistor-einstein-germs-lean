module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_ricci_trace

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_ricci_trace_v1 : T_4_ricci_trace := by
  intro g inv x hgi b c
  have hig : inv x * g x = 1 := mul_eq_one_comm.mp hgi
  unfold WaveMetricGeometry.ricci CoordinateFields.curvature
  apply Finset.sum_congr rfl
  intro a _
  have h1 : ∀ m, ∑ d, inv x a d * g x d m = if a = m then 1 else 0 := by
    intro m
    have h := congrFun (congrFun hig a) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc ∑ d, inv x a d * ∑ m, g x d m * raisedCurvature g inv x a b c m
      = ∑ m, (∑ d, inv x a d * g x d m) * raisedCurvature g inv x a b c m := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun d _ => ?_))
        ring
    _ = raisedCurvature g inv x a b c a := by
        simp [h1]

end ProjectiveTwistorEinsteinGerms.Cards
