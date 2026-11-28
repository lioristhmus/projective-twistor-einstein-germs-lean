module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_span

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_frame_parallel_span_v1 : T_4_3_frame_parallel_span := by
  intro A ιI Hm x S hS hP v
  have hv : v ∈ Submodule.span ℂ S := by
    rw [hS]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv => exact hP v hv
  | zero =>
    refine ⟨fun k l => ?_, fun l => ?_⟩ <;> simp
  | add v w _ _ hv hw =>
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨fun k l => ?_, fun l => ?_⟩
    · rw [(fderiv ℂ (fun y => Hm y k l) x).map_add, hv1, hw1]
      simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    · rw [(fderiv ℂ ιI x).map_add, Pi.add_apply]
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      linear_combination hv2 l + hw2 l
  | smul c v _ hv =>
    obtain ⟨hv1, hv2⟩ := hv
    refine ⟨fun k l => ?_, fun l => ?_⟩
    · rw [(fderiv ℂ (fun y => Hm y k l) x).map_smul, hv1]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    · rw [(fderiv ℂ ιI x).map_smul, Pi.smul_apply, smul_eq_mul]
      simp only [map_smul, smul_eq_mul]
      have e : ∑ k, c * A x l k v * ιI x k = c * ∑ k, A x l k v * ιI x k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [e]
      linear_combination c * hv2 l

end ProjectiveTwistorEinsteinGerms.Cards
