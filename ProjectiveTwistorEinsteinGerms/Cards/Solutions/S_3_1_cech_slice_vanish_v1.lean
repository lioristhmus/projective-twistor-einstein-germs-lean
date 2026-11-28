module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_slice_vanish
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_slice_vanish_v1 : T_3_1_cech_slice_vanish := by
  unfold T_3_1_cech_slice_vanish
  intro δ ρ G v0 v1 k hρ h0 h1 hG hk
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) h0
  have hmaps : Set.MapsTo (fun z : ℂ => ((![v0, v1] : CechFiber), z)) (Metric.ball 0 ρ)
      (cechChartDomain δ ρ) := by
    intro z hz
    show ‖(![v0, v1] : CechFiber)‖ < δ ∧ ‖z‖ < ρ
    exact ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨h0, h1⟩), mem_ball_zero_iff.1 hz⟩
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z ^ k * G (![v0, v1], z)) (Metric.ball 0 ρ) :=
    (differentiableOn_zpow k _ (Or.inr hk)).mul
      (hG.comp ((differentiable_const (![v0, v1] : CechFiber)).prodMk
        differentiable_id).differentiableOn hmaps)
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 ρ := Metric.closedBall_subset_ball hρ
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
    Set.countable_empty (hdiff.continuousOn.mono hsub)
    (fun z hz => hdiff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub (Metric.ball_subset_closedBall hz.1))))

end ProjectiveTwistorEinsteinGerms.Cards
