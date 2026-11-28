module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_physical_transition_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_models_in_physical_buffer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transition_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

/-- The two affine spin coordinates in the physical target chart at a model
sky point. The signs come from the fixed contact-to-Hilbert identification. -/
private theorem compactPhysicalHitAngles (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) :
    rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z) =
      (-(k5Transition i j z 2), -(k5Transition i j z 4)) := by
  rw [present.2.2.2.1 i,present.2.2.2.1 j]
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [rechartHitDirection,rechartHitAngle,generationFlatToPhysical,k5Transition,k5FlipPi,k5FlipKappa]

private theorem markedPhysicalOrigin (c : Bool × Bool) (z : P9Pt) (hz : CompactModelSky z) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  funext t
  obtain ⟨h₀,h₁,h₃⟩ := hz.1
  simp [hitBase,generationFlatToPhysical,h₀,h₁,h₃]

/-- On the marked sky the physical hit time is zero. Its target is the
actual physical core point of the adjoining normalized chart. -/
private theorem compactPhysicalTransitionMark (compactModelsInPhysicalBuffer : T_6_3_compact_models_in_physical_buffer) (physicalTransitionFromSkyGluing : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_physical_transition_from_sky_gluing) (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (data : IsHitFlowData g F γ ρ R K T)
    (choice : IsHitTransition F γ T R P.physicalChart φ) (i j : K5Chart) (z : P9Pt)
    (hz : CompactModelSkyOverlap i j z) :
    φ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z) := by
  let w := generationFlatToPhysical z
  let v := generationFlatToPhysical (k5Transition i j z)
  let d := P.physicalChart j
  have f := (physicalTransitionFromSkyGluing branch glue P.physicalChart φ data choice i j w
    (compactModelsInPhysicalBuffer P present i j z hz data.1)).2
  have ang : rechartHitDirection (P.physicalChart i) d w = hitDir v := by
    simpa [hitDir,v,w,d,generationFlatToPhysical] using compactPhysicalHitAngles P present i j z
  have x0 := markedPhysicalOrigin (P.physicalChart i) z hz.1
  have y0 := markedPhysicalOrigin d (k5Transition i j z) hz.2.2
  have xeq : hitBase (P.physicalChart i) w = hitBase d v := x0.trans y0.symm
  rw [ang,xeq] at f
  have h3 : ‖v 3‖ < 5/4 := by
    simpa [v,generationFlatToPhysical] using hz.2.2.2.1.trans_lt (by norm_num : (1:ℝ) < 5/4)
  have h4 : ‖v 4‖ < 5/4 := by
    simpa [v,generationFlatToPhysical] using hz.2.2.2.2.trans_lt (by norm_num : (1:ℝ) < 5/4)
  have hx : ‖hitBase d v‖ < R/5 := by rw [y0,norm_zero]; exact div_pos data.1 (by norm_num)
  have hr : ‖hitBase d v‖ < R := by rw [y0,norm_zero]; exact data.1
  have ht : 0 < T := by linarith [data.1,data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 d _ (hitDir v) hr
    (show ‖v 3‖ < 2 by linarith) (show ‖v 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase d v) d (hitDir v) v 1 0 := by
    refine ⟨⟨hr,by linarith,by linarith⟩,one_ne_zero,by simpa using ht,init.1,?_⟩
    simpa only [one_smul,canonDir] using init.2.1
  have uniq := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    _ _ (hitDir v) hx h3 h4).2 v 1 0 hits
  exact f.trans uniq.1.symm

/-- The card `T_6_3_compact_physical_transition_mark`. -/
theorem S_6_3_compact_physical_transition_mark_v1
    (h1 : T_6_3_compact_models_in_physical_buffer)
    (h2 : T_6_3_physical_transition_from_sky_gluing)
    (h3 : T_4_2_sky_branch)
    (h4 : T_4_2_sky_glue) :
    T_6_3_compact_physical_transition_mark := by
  unfold T_6_3_compact_physical_transition_mark
  intro g F γ ρ R K T P present φ data choice i j z hz
  exact @compactPhysicalTransitionMark h1 (fun _ _ => h2) h3 h4 g F γ ρ R K T P present φ data choice i j z hz

end ProjectiveTwistorEinsteinGerms.Cards
