module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Bilinearity of `bundleForm` on two linear combinations of the same family. -/
theorem S_4_3_metric_pair_theta_v1.bf_sum {ι : Type} [Fintype ι] (H : Matrix (Fin 6) (Fin 6) ℂ)
    (p : ι → (Fin 6 → ℂ)) (c d : ι → ℂ) :
    bundleForm H (∑ a, c a • p a) (∑ b, d b • p b) =
      ∑ a, c a * ∑ b, d b * bundleForm H (p a) (p b) := by
  unfold bundleForm
  rw [Matrix.mulVec_sum, sum_dotProduct]
  simp only [smul_dotProduct, dotProduct_sum, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Expand `θ(w)` and `θ(u)` on the coordinate basis (`T_4_3_ray_theta_linear`). -/
theorem S_4_3_metric_pair_theta_v1 (hL : T_4_3_ray_theta_linear) : T_4_3_metric_pair_theta := by
  intro A ξ Hm y w u
  rw [(hL A ξ y w w 1).2.2, (hL A ξ y u u 1).2.2, S_4_3_metric_pair_theta_v1.bf_sum]
  simp only [metricPair, Matrix.mulVec, dotProduct, rayMetric, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg _ (Finset.sum_congr rfl fun b _ => mul_comm _ _)

end ProjectiveTwistorEinsteinGerms.Cards
