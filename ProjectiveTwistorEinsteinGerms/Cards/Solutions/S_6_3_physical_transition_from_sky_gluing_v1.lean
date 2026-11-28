module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transition_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem sameRechartedHitAngle (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    P1Same a s b (rechartHitAngle a b s) := by
  by_cases h : a = b
  · exact Or.inl ⟨h,by simp [rechartHitAngle,h]⟩
  · exact Or.inr ⟨h,unit h,by simp [rechartHitAngle,h]⟩

private theorem physicalTransitionFromSkyGluing (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (e : K5Chart ≃ Bool × Bool) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (data : IsHitFlowData g F γ ρ R K T) (choice : IsHitTransition F γ T R e φ)
    (i j : K5Chart) (w : P9Pt) (inside : physicalSkyOverlapBuffer R (e i) (e j) w) :
    w ∈ hitOverlap F γ T R (e i) (e j) ∧
      φ i j w = (skyBranch F γ T R (hitBase (e i) w) (e j) (rechartHitDirection (e i) (e j) w)).1 := by
  obtain ⟨hx,h3,h4,u3,u4,d3,d4⟩ := inside
  have r := data.1
  have hr : ‖hitBase (e i) w‖ < R := by linarith
  have ht : 0 < T := by linarith [data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 (e i) _ (hitDir w) hr
    (show ‖w 3‖ < 2 by linarith) (show ‖w 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase (e i) w) (e i) (hitDir w) w 1 0 := by
    refine ⟨⟨hr,by linarith,by linarith⟩,one_ne_zero,by simpa using ht,init.1,?_⟩
    simpa only [one_smul,canonDir] using init.2.1
  have src := ((branch g F γ ρ R K T R T data r le_rfl data.2.1 le_rfl).1
    _ _ (hitDir w) hx h3 h4).2 w 1 0 hits
  have eqang : P1P1Same (e i).1 (e i).2 (hitDir w) (e j).1 (e j).2 (rechartHitDirection (e i) (e j) w) :=
    ⟨sameRechartedHitAngle _ _ _ u3,sameRechartedHitAngle _ _ _ u4⟩
  have both := glue g F γ ρ R K T R T K5Chart e φ data r le_rfl data.2.1 le_rfl choice
    _ _ _ _ _ hx h3 h4 d3 d4 eqang
  simpa only [AtlasSame,Equiv.symm_apply_apply,← src.1] using both

/-- The card `T_6_3_physical_transition_from_sky_gluing`. -/
theorem S_6_3_physical_transition_from_sky_gluing_v1
    (h1 : T_4_2_sky_branch)
    (h2 : T_4_2_sky_glue) :
    T_6_3_physical_transition_from_sky_gluing := by
  unfold T_6_3_physical_transition_from_sky_gluing
  intro g F γ ρ R K T e φ data choice i j w inside
  exact @physicalTransitionFromSkyGluing h1 h2 g F γ ρ R K T e φ data choice i j w inside

end ProjectiveTwistorEinsteinGerms.Cards
