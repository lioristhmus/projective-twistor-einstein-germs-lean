module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_retained_quadric_image_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

theorem S_h_4c2d_compact_retained_quadric_image_v1_v1 :
    T_h_4c2d_compact_retained_quadric_image_v1 := by
  intro P X _ _ K Q hK hQ hSame
  have hUniv : IsCompact (Set.univ : Set ↥K) := isCompact_iff_isCompact_univ.mp hK
  let W := (Set.univ : Set ↥K) ×ˢ
    (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hW : IsCompact W :=
    hUniv.prod ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
  let C := ⋃ a : Bool × Bool, Q a.1 a.2 '' W
  have hC : IsCompact C := isCompact_iUnion fun a => hW.image_of_continuousOn (hQ a.1 a.2)
  have hDisk (a : Bool) (z : ℂ) :
      ∃ b w, P1Same a z b w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
    by_cases h : ‖z‖ ≤ 1
    · exact ⟨a,z,Or.inl ⟨rfl,rfl⟩,by simpa [Metric.mem_closedBall] using h⟩
    · have hh : 1 < ‖z‖ := lt_of_not_ge h
      have hz : z ≠ 0 := by
        intro e
        rw [e,norm_zero] at hh
        exact (not_lt_of_ge zero_le_one hh)
      refine ⟨!a,z⁻¹,Or.inr ⟨by cases a <;> decide,hz,rfl⟩,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_inv]
      exact inv_le_one_of_one_le₀ hh.le
  have hEq : C = {x | ∃ (p : ↥K) (a b : Bool) (z : ℂ × ℂ), Q a b (p,z) = x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a,b⟩,⟨⟨p,z⟩,_,he⟩⟩ := Set.mem_iUnion.mp hx
      exact ⟨p,a,b,z,he⟩
    · rintro ⟨p,a,b,z,he⟩
      obtain ⟨c,u,hu,huB⟩ := hDisk a z.1
      obtain ⟨d,v,hv,hvB⟩ := hDisk b z.2
      exact Set.mem_iUnion.mpr ⟨(c,d),⟨(p,(u,v)),⟨Set.mem_univ _,huB,hvB⟩,
        (hSame p a b c d z (u,v) ⟨hu,hv⟩).symm.trans he⟩⟩
  rwa [← hEq]

end ProjectiveTwistorEinsteinGerms.Cards

end
