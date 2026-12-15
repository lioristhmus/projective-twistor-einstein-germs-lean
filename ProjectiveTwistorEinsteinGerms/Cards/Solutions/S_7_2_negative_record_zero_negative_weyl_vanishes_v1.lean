module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_negative_record_zero_negative_weyl_vanishes
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_normal_negative_weyl_vanishes

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Marked normality on a ball restricts to every smaller positive ball. -/
theorem S_7_2_negative_record_zero_negative_weyl_vanishes_v1.normal_mono (Λ : ℂ) (h : MetricField)
    (ρ s : ℝ) (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hs : 0 < s) (hsρ : s ≤ ρ) :
    IsMarkedNormalEinsteinOn Λ h s :=
  ⟨hs, hh.2.1, fun x hx => hh.2.2 x (Metric.ball_subset_ball hsρ hx)⟩

theorem S_7_2_negative_record_zero_negative_weyl_vanishes_v1 (h₁ : T_4_1_exists_normal_isometric)
    (h₂ : T_4_1_radial_frame_exists) (h₃ : T_4_1_record_fixed_mark_invariant)
    (h₄ : T_7_2_normal_negative_weyl_vanishes) : T_7_2_negative_record_zero_negative_weyl_vanishes := by
  have hN := h₁
  unfold T_4_1_exists_normal_isometric at hN
  have hF := h₂
  unfold T_4_1_radial_frame_exists at hF
  have hI := h₃
  unfold T_4_1_record_fixed_mark_invariant at hI
  have hW := h₄
  unfold T_7_2_normal_negative_weyl_vanishes at hW
  unfold T_7_2_negative_record_zero_negative_weyl_vanishes
  intro Λ g hg hU
  obtain ⟨h, ρ, hh, hn, hgh, hhg⟩ := hN Λ g hg
  obtain ⟨s, hs, hsρ, E, hE⟩ := hF Λ h ρ hn
  have hns := S_7_2_negative_record_zero_negative_weyl_vanishes_v1.normal_mono Λ h ρ s hn hs hsρ
  have hUh : ∀ r, germMinusRecord Λ h r = 0 := by
    intro r
    rw [← (hI Λ g h hg hh hgh).2]
    exact hU r
  exact ⟨h, s, E, hh, hns, hE, hgh, hhg, hW Λ h s E hns hE hUh⟩

end ProjectiveTwistorEinsteinGerms.Cards
