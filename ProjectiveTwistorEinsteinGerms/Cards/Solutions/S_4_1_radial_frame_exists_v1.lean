module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators

/-- The radial frame of one marked normal Einstein metric, from the uniform family version
applied to the constant family over `ℂ`, after bounding `g` and `g⁻¹` on a closed ball. -/
theorem S_4_1_radial_frame_exists_v1 (hfam : T_4_1_family_radial_frame) :
    T_4_1_radial_frame_exists := by
  unfold T_4_1_family_radial_frame at hfam
  unfold T_4_1_radial_frame_exists
  intro Λ g ρ hg
  have hρ : 0 < ρ := hg.1
  have hsub : Metric.closedBall (0 : Point) (ρ / 2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hc1 : ContinuousOn (fun x (a b : Index) => g x a b)
      (Metric.closedBall (0 : Point) (ρ / 2)) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    intro x hx
    exact ((hg.2.2 x (hsub hx)).1 a b).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun x (a b : Index) => (g x)⁻¹ a b)
      (Metric.closedBall (0 : Point) (ρ / 2)) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    intro x hx
    obtain ⟨hga, hdet, -⟩ := hg.2.2 x (hsub hx)
    exact (AnalyticMatrixInverse.analyticAt_inverse_component g hga hdet a b).continuousAt.continuousWithinAt
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : Point) (ρ / 2)).exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : Point) (ρ / 2)).exists_bound_of_continuousOn hc2
  obtain ⟨ρ', hρ'pos, hρ'le, hF⟩ := hfam (ρ / 2) (max C1 C2) (half_pos hρ)
  have hball : ∀ p : ℂ × Point, p ∈ (univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ / 2) →
      p.2 ∈ Metric.ball (0 : Point) ρ ∧ p.2 ∈ Metric.closedBall (0 : Point) (ρ / 2) :=
    fun p hp => ⟨Metric.ball_subset_ball (half_le_self hρ.le) hp.2,
      Metric.ball_subset_closedBall hp.2⟩
  have han : ∀ a b, AnalyticOnNhd ℂ (fun p : ℂ × Point => g p.2 a b)
      ((univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ / 2)) := by
    intro a b p hp
    exact ((hg.2.2 p.2 (hball p hp).1).1 a b).comp analyticAt_snd
  have hbd : ∀ p ∈ (univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ / 2),
      (∀ a b, g p.2 a b = g p.2 b a) ∧ (g p.2).det ≠ 0 ∧
        ∀ a b, ‖g p.2 a b‖ ≤ max C1 C2 ∧ ‖(g p.2)⁻¹ a b‖ ≤ max C1 C2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hball p hp
    obtain ⟨-, hdet, hsym, -, -⟩ := hg.2.2 p.2 hp1
    refine ⟨hsym, hdet, fun a b => ⟨?_, ?_⟩⟩
    · exact ((norm_le_pi_norm (g p.2 a) b).trans
        ((norm_le_pi_norm (fun a b => g p.2 a b) a).trans (hC1 p.2 hp2))).trans
          (le_max_left _ _)
    · exact ((norm_le_pi_norm ((g p.2)⁻¹ a) b).trans
        ((norm_le_pi_norm (fun a b => (g p.2)⁻¹ a b) a).trans (hC2 p.2 hp2))).trans
          (le_max_right _ _)
  obtain ⟨F, -, hFr⟩ := hF ℂ univ (fun p => g p.2) isOpen_univ han hbd
  exact ⟨ρ', hρ'pos, hρ'le.trans (half_le_self hρ.le), fun x => F (0, x),
    hFr 0 (mem_univ _) hg.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
