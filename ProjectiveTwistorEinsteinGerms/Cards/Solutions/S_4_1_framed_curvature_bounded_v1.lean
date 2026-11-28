module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_framed_curvature_bounded

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The framed curvature is analytic on the ball (existing `analyticAt_riemannJet`). -/
theorem S_4_1_framed_curvature_bounded_v1.analytic (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (F : Point → Matrix Index Index ℂ) (hg : IsMarkedNormalEinsteinOn Λ g ρ)
    (hF : IsRadialFrameOn g ρ F) (a b c d : Index) :
    AnalyticOnNhd ℂ (fun x =>
        ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
          ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
            F x a' a * F x b' b * F x c' c * F x d' d) (Metric.ball (0 : Point) ρ) := by
  intro x hx
  obtain ⟨hga, hdet, -, -, -⟩ := hg.2.2 x hx
  obtain ⟨hFa, -, -⟩ := hF.2 x hx
  apply Finset.analyticAt_fun_sum
  intro a' _
  apply Finset.analyticAt_fun_sum
  intro b' _
  apply Finset.analyticAt_fun_sum
  intro c' _
  apply Finset.analyticAt_fun_sum
  intro d' _
  exact ((((ActualFullRiemannJets.analyticAt_riemannJet g x hga hdet 0 _).fun_mul
    (hFa a' a)).fun_mul (hFa b' b)).fun_mul (hFa c' c)).fun_mul (hFa d' d)

theorem S_4_1_framed_curvature_bounded_v1.norm4 (T : Index → Index → Index → Index → ℂ)
    (a b c d : Index) : ‖T a b c d‖ ≤ ‖T‖ :=
  (norm_le_pi_norm (T a b c) d).trans ((norm_le_pi_norm (T a b) c).trans
    ((norm_le_pi_norm (T a) b).trans (norm_le_pi_norm T a)))

theorem S_4_1_framed_curvature_bounded_v1 : T_4_1_framed_curvature_bounded := by
  unfold T_4_1_framed_curvature_bounded
  intro Λ g ρ F hg hF
  have hA := S_4_1_framed_curvature_bounded_v1.analytic Λ g ρ F hg hF
  refine ⟨hA, ?_⟩
  have hρ : 0 < ρ := hg.1
  have hsub : Metric.closedBall (0 : Point) (ρ / 2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hcont : ContinuousOn (fun x (a b c d : Index) =>
      ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
          F x a' a * F x b' b * F x c' c * F x d' d) (Metric.closedBall (0 : Point) (ρ / 2)) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => continuousOn_pi.2 fun c =>
      continuousOn_pi.2 fun d => ?_
    exact (hA a b c d).continuousOn.mono hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) (ρ / 2)).exists_bound_of_continuousOn hcont
  refine ⟨ρ / 2, C, half_pos hρ, half_lt_self hρ, fun x hx a b c d => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : Point) (ρ / 2) := mem_closedBall_zero_iff.2 hx
  refine le_trans ?_ (hC x hx')
  exact S_4_1_framed_curvature_bounded_v1.norm4 (fun a b c d : Index =>
    ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
        F x a' a * F x b' b * F x c' c * F x d' d) a b c d

end ProjectiveTwistorEinsteinGerms.Cards
