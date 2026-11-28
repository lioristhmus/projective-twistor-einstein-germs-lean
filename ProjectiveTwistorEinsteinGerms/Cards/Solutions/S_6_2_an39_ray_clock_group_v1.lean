module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_ray_clock_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import Mathlib.Tactic.Linarith

/-!
# Proof solution for `T_6_2_an39_ray_clock_group` (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem s_rc_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem s_rc_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R) :
    ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

private theorem s_rc_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
    (htube : w ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    (hsub : launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) :
    w ∈ canonChart R c ∧ ‖hitBase c w‖ < δ₁ ∧ ‖w 3‖ ≤ 65 / 64 ∧ ‖w 4‖ ≤ 65 / 64 := by
  have ht : ‖w 0‖ < δ₁ ∧ ‖w 1‖ < δ₁ ∧ ‖w 2‖ < δ₁ ∧ ‖w 3‖ < R₁ ∧ ‖w 4‖ < R₁ := htube
  obtain ⟨h0, h1, h2, h3, h4⟩ := ht
  have hδ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) h0
  refine ⟨hsub htube, ?_, h3.le.trans hR₁, h4.le.trans hR₁⟩
  rw [pi_norm_lt_iff hδ]
  intro q
  simp only [hitBase]
  split_ifs
  · rw [norm_zero]
    exact hδ
  · exact h0
  · exact h1
  · exact h2

private theorem s_rc_physRay (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ ρX : ℝ} (hb : ‖hitBase c w‖ < δ₁) (hρT : ρX ≤ T) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ (γ (hitBase c w) (canonDir F c w)) t ∧
      ‖γ (hitBase c w) (canonDir F c w) t‖ ≤ δ₁ + 417 / 100 * ρX := by
  intro t ht
  have ht' : ‖t‖ < ρX := mem_ball_zero_iff.mp ht
  have htT : ‖t‖ < T := lt_of_lt_of_le ht' hρT
  have hest := est g F γ ρ₀ R K T hflow
  have hk3 := hest.1 c w hw.1 hw.2.1 hw.2.2
  have hmem : (hitBase c w, canonDir F c w, t) ∈ flowDom R K T := ⟨hw.1, hk3.2.2, htT⟩
  have hA := hflow.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hin : AnalyticAt ℂ (fun s : ℂ => (hitBase c w, canonDir F c w, s)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  refine ⟨AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
    (f := fun s : ℂ => (hitBase c w, canonDir F c w, s)) hA hin, ?_⟩
  have hpos := hest.2.1 (hitBase c w) (canonDir F c w) t hw.1 hk3.2.2 htT
  have e : γ (hitBase c w) (canonDir F c w) t = hitBase c w + t • canonDir F c w +
      (γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w) := by abel
  have h1 : ‖γ (hitBase c w) (canonDir F c w) t‖ ≤
      ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by
    rw [e]
    calc _ ≤ ‖hitBase c w + t • canonDir F c w‖ +
          ‖γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w‖ :=
          norm_add_le _ _
      _ ≤ ‖hitBase c w‖ + ‖t • canonDir F c w‖ + ‖t‖ / 100 :=
          add_le_add (norm_add_le _ _) hpos
      _ = ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by rw [norm_smul]
  have hρ0 : 0 ≤ ρX := le_trans (norm_nonneg _) ht'.le
  have h2 : ‖t‖ * ‖canonDir F c w‖ ≤ ρX * (104 / 25) :=
    mul_le_mul ht'.le hk3.1 (norm_nonneg _) hρ0
  linarith

/-- Proof of `T_6_2_an39_ray_clock_group` from `T_4_2_hit_estimates` and
`T_6_2_an32_time_clock`. -/
theorem S_6_2_an39_ray_clock_group_v1 (est : T_4_2_hit_estimates)
    (hclock : T_6_2_an32_time_clock) : T_6_2_an39_ray_clock_group := by
  intro k P a W hW p hp ε hε Y δ₁ R₁ ρX ρE hδ h4 hcanon hδR hR₁ hρT h2E hEd i z htube hμ hΦ hb
    hIEi
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have ha : an20ChartUnit Y i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (s_rc_sign_ne i) hμ
  obtain ⟨hwc, hb1, -, -⟩ :=
    s_rc_tube_conditions htube hR₁ (s_rc_hsub hcanon hδR (P.physicalChart i))
  have hray : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      AnalyticAt ℂ (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) t ∧
      ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t‖ ≤
        δ₁ + 417 / 100 * ρX :=
    s_rc_physRay est hflow (P.physicalChart i) hwc hb1 hρT
  unfold T_6_2_an32_time_clock at hclock
  obtain ⟨-, -, -, -, -, hmap, hdiff, -, -, -⟩ :=
    hclock (Φ := fun t => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t)))
      ha hδ h4 hΦ (fun t ht => hb t ht)
  refine ⟨?_, fun u hu => hIEi _ (hmap hu)⟩
  intro u hu
  have htu := hmap hu
  have htX : an32Time (fun t => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t))) ρX
      (an20ChartUnit Y i z) u ∈ Metric.ball (0 : ℂ) ρX :=
    Metric.ball_subset_ball h4 htu
  obtain ⟨hΓa, hΓn⟩ := hray _ htX
  have hEΓ : DifferentiableAt ℂ (storedEval Y false)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
        (an32Time (fun t => Y (.density false) (storedEval Y false
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t))) ρX
          (an20ChartUnit Y i z) u)) := hEd _ (by linarith)
  have h1 : DifferentiableWithinAt ℂ (an32Time (fun t => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t))) ρX
      (an20ChartUnit Y i z)) (Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁)) u :=
    hdiff u hu
  have h2 := DifferentiableAt.comp_differentiableWithinAt
    (g := an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) u
    hΓa.differentiableAt h1
  exact DifferentiableAt.comp_differentiableWithinAt (g := storedEval Y false) u hEΓ h2

end ProjectiveTwistorEinsteinGerms.Cards
