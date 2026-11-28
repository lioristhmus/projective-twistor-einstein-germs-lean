module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_models_in_physical_buffer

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

private theorem compactModelsInPhysicalBuffer (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (h : CompactModelSkyOverlap i j z)
    {r : ℝ} (hr : 0 < r) : physicalSkyOverlapBuffer r (P.physicalChart i) (P.physicalChart j)
      (generationFlatToPhysical z) := by
  obtain ⟨⟨flat,h₂,h₄⟩,over,⟨_,k₂,k₄⟩⟩ := h
  obtain ⟨f₀,f₁,f₃⟩ := flat
  have origin : hitBase (P.physicalChart i) (generationFlatToPhysical z) = 0 := by
    funext p
    simp [hitBase,generationFlatToPhysical,f₀,f₁,f₃]
  have unit₃ : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → z 2 ≠ 0 := by
    intro ne
    apply over.2
    intro eq
    apply ne
    rw [present.2.2.2.1 i,present.2.2.2.1 j]
    exact congrArg Bool.not eq
  have unit₄ : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → z 4 ≠ 0 := by
    intro ne
    apply over.1
    intro eq
    apply ne
    rw [present.2.2.2.1 i,present.2.2.2.1 j]
    exact congrArg Bool.not eq
  unfold physicalSkyOverlapBuffer
  rw [origin,compactPhysicalHitAngles P present i j z]
  refine ⟨by simpa using (div_pos hr (by norm_num : (0:ℝ) < 5)),
    ?_,?_,?_,?_,?_,?_⟩
  · simpa [generationFlatToPhysical] using h₂.trans_lt (by norm_num : (1:ℝ) < 5/4)
  · simpa [generationFlatToPhysical] using h₄.trans_lt (by norm_num : (1:ℝ) < 5/4)
  · simpa [generationFlatToPhysical] using unit₃
  · simpa [generationFlatToPhysical] using unit₄
  · simpa using k₂.trans_lt (by norm_num : (1:ℝ) < 5/4)
  · simpa using k₄.trans_lt (by norm_num : (1:ℝ) < 5/4)

/-- The card `T_6_3_compact_models_in_physical_buffer`. -/
theorem S_6_3_compact_models_in_physical_buffer_v1 :
    T_6_3_compact_models_in_physical_buffer := by
  unfold T_6_3_compact_models_in_physical_buffer
  intro P present i j z h r hr
  exact @compactModelsInPhysicalBuffer P present i j z h r hr

end ProjectiveTwistorEinsteinGerms.Cards
