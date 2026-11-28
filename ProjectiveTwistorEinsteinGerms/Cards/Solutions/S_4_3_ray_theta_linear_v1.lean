module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_ray_theta_linear_v1 : T_4_3_ray_theta_linear := by
  intro A ξ x v w c
  refine ⟨?_, ?_, ?_⟩
  · funext l
    simp only [rayTheta, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp only [rayTheta, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · funext l
    have hv : v = ∑ b, v b • (Pi.single b 1 : MPt) := by
      funext c'
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [rayTheta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ => by ring))

end ProjectiveTwistorEinsteinGerms.Cards
