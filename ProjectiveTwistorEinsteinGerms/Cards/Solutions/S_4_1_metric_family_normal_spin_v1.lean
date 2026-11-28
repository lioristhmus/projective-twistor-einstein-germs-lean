module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_metric_family_normal_spin
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualNonlinearMetricPullback (pullback)
open scoped Topology BigOperators

theorem S_4_1_metric_family_normal_spin_v1.refl_id :
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext
  intro v
  change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
  rw [LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

/-- A chart fixing the mark with identity derivative pulls a marked metric back to `η`. -/
theorem S_4_1_metric_family_normal_spin_v1.mark (χ : Point → Point) (g : MetricField)
    (hχ0 : χ 0 = 0) (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hg : g 0 = metric) : pullback χ g 0 = metric := by
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      g 0 * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hg]
  have hD' : HasFDerivAt χ
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [S_4_1_metric_family_normal_spin_v1.refl_id]
    exact hD
  exact ActualNonlinearMetricPullback.pullback_origin χ g 0 (LinearEquiv.refl ℂ Point) hχ0 hD'
    hGram

/-- Exponential charts first (radius `ρ₁`, pulled-back bounds `K₁`), then radial frames for the
pulled-back family on the radius `ρ'` chosen from `(ρ₁, K₁)`. -/
theorem S_4_1_metric_family_normal_spin_v1 (h₁ : T_4_1_family_exponential_chart)
    (h₂ : T_4_1_family_radial_frame) : T_4_1_metric_family_normal_spin := by
  unfold T_4_1_metric_family_normal_spin
  intro ρ₀ K hρ₀
  have hE := h₁
  unfold T_4_1_family_exponential_chart at hE
  have hR := h₂
  unfold T_4_1_family_radial_frame at hR
  obtain ⟨ρ₁, K₁, hρ₁, hρ₁₀, hexp⟩ := hE ρ₀ K hρ₀
  obtain ⟨ρ', hρ', hρ'₁, hfr⟩ := hR ρ₁ K₁ hρ₁
  refine ⟨ρ', hρ', hρ'₁.trans hρ₁₀, ?_⟩
  intro Q _ _ _ U g hU hA hB
  obtain ⟨χ, hPA, hpt⟩ := hexp Q U g hU hA hB
  have hhB : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₁,
      (∀ a b, pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 a b =
        pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 b a) ∧
      (pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2).det ≠ 0 ∧
      ∀ a b, ‖pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2 a b‖ ≤ K₁ ∧
        ‖(pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2)⁻¹ a b‖ ≤ K₁ := by
    intro p hp
    obtain ⟨_, hmem, hdet, hbd, _⟩ := (hpt p.1 hp.1).2.2 p.2 hp.2
    exact ⟨ActualNonlinearMetricPullback.pullback_symmetric_at (fun z => χ (p.1, z))
      (fun z => g (p.1, z)) p.2 (hB (p.1, χ (p.1, p.2)) ⟨hp.1, hmem⟩).1, hdet, hbd⟩
  obtain ⟨F, hFA, hFr⟩ := hfr Q U
    (fun p => pullback (fun z => χ (p.1, z)) (fun z => g (p.1, z)) p.2) hU hPA hhB
  refine ⟨χ, F, fun i j => (hPA i j).mono
    (Set.prod_mono subset_rfl (Metric.ball_subset_ball hρ'₁)), hFA, ?_⟩
  intro q hq
  obtain ⟨h0, hD, hx⟩ := hpt q hq
  refine ⟨h0, hD, fun x hx' => ?_, fun hmark => hFr q hq
    (S_4_1_metric_family_normal_spin_v1.mark (fun z => χ (q, z)) (fun z => g (q, z)) h0 hD
      hmark)⟩
  obtain ⟨ha, hm, hd, _, hr⟩ := hx x (Metric.ball_subset_ball hρ'₁ hx')
  exact ⟨ha, hm, hd, hr⟩

end ProjectiveTwistorEinsteinGerms.Cards
