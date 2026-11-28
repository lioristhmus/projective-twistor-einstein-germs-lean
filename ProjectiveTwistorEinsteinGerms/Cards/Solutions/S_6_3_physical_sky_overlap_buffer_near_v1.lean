module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_sky_overlap_buffer_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_rechart_hit_angle_analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem physicalSkyOverlapBuffer_near (rechartHitAngleAnalytic : T_6_3_rechart_hit_angle_analytic) {r : ℝ} {c d : Bool × Bool} {w : P9Pt}
    (hw : physicalSkyOverlapBuffer r c d w) : ∀ᶠ v in 𝓝 w, physicalSkyOverlapBuffer r c d v := by
  obtain ⟨hx,h3,h4,u3,u4,d3,d4⟩ := hw
  have hb : Continuous (hitBase c) := by
    apply continuous_pi
    intro p
    simp only [hitBase]
    split_ifs <;> first | exact continuous_const | exact continuous_apply _
  have coord (j : Fin 5) : ContinuousAt (fun v : P9Pt => v j) w := (continuous_apply j).continuousAt
  have units (j : Fin 5) (a b : Bool) (h : a ≠ b → w j ≠ 0) :
      ∀ᶠ v : P9Pt in 𝓝 w, a ≠ b → v j ≠ 0 := by
    by_cases eq : a = b
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    · exact ((coord j).eventually_ne (h eq)).mono fun _ nonzero _ => nonzero
  have a := (rechartHitAngleAnalytic c.1 d.1 (w 3) u3).continuousAt.comp (f := fun v : P9Pt => v 3) (coord 3)
  have b := (rechartHitAngleAnalytic c.2 d.2 (w 4) u4).continuousAt.comp (f := fun v : P9Pt => v 4) (coord 4)
  filter_upwards [hb.continuousAt.norm.eventually_lt continuousAt_const hx,
    (coord 3).norm.eventually_lt continuousAt_const h3,(coord 4).norm.eventually_lt continuousAt_const h4,
    units 3 _ _ u3,units 4 _ _ u4,a.norm.eventually_lt continuousAt_const d3,
    b.norm.eventually_lt continuousAt_const d4] with v x h k u v' l m
  exact ⟨x,h,k,u,v',l,m⟩

/-- The card `T_6_3_physical_sky_overlap_buffer_near`. -/
theorem S_6_3_physical_sky_overlap_buffer_near_v1
    (h1 : T_6_3_rechart_hit_angle_analytic) :
    T_6_3_physical_sky_overlap_buffer_near := by
  unfold T_6_3_physical_sky_overlap_buffer_near
  intro r c d w hw
  exact @physicalSkyOverlapBuffer_near h1 r c d w hw

end ProjectiveTwistorEinsteinGerms.Cards
