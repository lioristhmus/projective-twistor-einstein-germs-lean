module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an49_density_group` (Section 6.2, Supplier #14)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields

private theorem an49dg_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R) :
    ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

private theorem an49dg_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
    (htube : w ∈ launchPhysicalTube δ₁ R₁) (hsub : launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) :
    w ∈ canonChart R c ∧ ‖hitBase c w‖ < δ₁ := by
  have ht : ‖w 0‖ < δ₁ ∧ ‖w 1‖ < δ₁ ∧ ‖w 2‖ < δ₁ ∧ ‖w 3‖ < R₁ ∧ ‖w 4‖ < R₁ := htube
  obtain ⟨h0, h1, h2, -, -⟩ := ht
  have hδ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) h0
  refine ⟨hsub htube, ?_⟩
  rw [pi_norm_lt_iff hδ]
  intro q
  simp only [hitBase]
  split_ifs
  · rw [norm_zero]
    exact hδ
  · exact h0
  · exact h1
  · exact h2

private theorem an49dg_physRay (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ ρX : ℝ} (hb : ‖hitBase c w‖ < δ₁) (hρT : ρX ≤ T) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ (γ (hitBase c w) (canonDir F c w)) t ∧
      ‖γ (hitBase c w) (canonDir F c w) t‖ ≤ δ₁ + 417 / 100 * ρX := by
  unfold T_4_2_hit_estimates at est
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

private theorem an49dg_density (Y : StoredRayTuple ℂ) {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (q : Q) (E4 : Q × MPt → MPt) (dens tr : Q × MPt → ℂ) {S : Set (Q × MPt)}
    {ρE ρX : ℝ} (Γ : ℂ → Point) (hev : ∀ x, storedEval Y false x = E4 (q, x))
    (hY : ∀ x, Y (.density false) x = dens (q, x)) (hda : AnalyticOnNhd ℂ dens S)
    (hσS : ∀ w ∈ S, 4 * dens w ^ 2 = tr w) (htb : ∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2)
    (hSN : ∀ x ∈ Metric.ball (0 : MPt) ρE, (q, x) ∈ S)
    (hEa : ∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ E4 (q, y))
    (hE2 : ∀ y : MPt, ‖y‖ < ρE → ‖E4 (q, y)‖ ≤ 2 * ‖y‖)
    (hΓa : ∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ Γ t)
    (hΓb : ∀ t ∈ Metric.ball (0 : ℂ) ρX, 2 * ‖Γ t‖ < ρE) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false (Γ s))) t ∧
      ‖Y (.density false) (storedEval Y false (Γ t)) ^ 2 - 1‖ ≤ 1 / 2 := by
  intro t ht
  have hb0 := hΓb t ht
  have hn : 0 ≤ ‖Γ t‖ := norm_nonneg _
  have hΓE : Γ t ∈ Metric.ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
  have hEΓ : ‖E4 (q, Γ t)‖ < ρE := lt_of_le_of_lt (hE2 _ (mem_ball_zero_iff.mp hΓE)) hb0
  have hmemS : (q, E4 (q, Γ t)) ∈ S := hSN _ (mem_ball_zero_iff.mpr hEΓ)
  refine ⟨?_, ?_⟩
  · have hfun : (fun s => Y (.density false) (storedEval Y false (Γ s))) =
        fun s => dens (q, E4 (q, Γ s)) := by
      funext s
      rw [← hev]
      exact hY _
    rw [hfun]
    have h1 : AnalyticAt ℂ (fun s => (q, Γ s)) t := analyticAt_const.prod (hΓa t ht)
    have h2 : AnalyticAt ℂ (fun s => E4 (q, Γ s)) t :=
      AnalyticAt.comp (g := E4) (f := fun s => (q, Γ s)) (hEa _ hΓE) h1
    have h3 : AnalyticAt ℂ (fun s => (q, E4 (q, Γ s))) t := analyticAt_const.prod h2
    exact AnalyticAt.comp (g := dens) (f := fun s => (q, E4 (q, Γ s))) (hda _ hmemS) h3
  · have hds : Y (.density false) (storedEval Y false (Γ t)) = dens (q, E4 (q, Γ t)) := by
      rw [← hev]
      exact hY _
    rw [hds]
    have e := hσS _ hmemS
    have hsq : dens (q, E4 (q, Γ t)) ^ 2 = tr (q, E4 (q, Γ t)) / 4 := by
      rw [← e]
      ring
    rw [hsq]
    exact (htb _ hmemS).le

/-- Proof of `T_6_2_an49_density_group` from `T_4_2_hit_estimates`. -/
theorem S_6_2_an49_density_group_v1 (est : T_4_2_hit_estimates) :
    T_6_2_an49_density_group := by
  unfold T_6_2_an49_density_group
  intro k P a W hW p hp ε hε Y δ₁ R₁ ρX ρE hcanon hδR _hR₁ hρT h2E Q _ _ q E4 dens tr S
    hev hY hda hσS htb hSN hEa hE2 l z htube
  have hflow := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  obtain ⟨hwc, hb⟩ :=
    an49dg_tube_conditions htube (an49dg_hsub hcanon hδR (P.physicalChart l))
  have hray := an49dg_physRay est hflow (P.physicalChart l) hwc hb hρT
  exact an49dg_density Y q E4 dens tr
    (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y l z)
    hev hY hda hσS htb hSN hEa hE2
    (fun t ht => (hray t ht).1)
    (fun t ht => by
      have hnorm :
          ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y l z t‖ ≤
            δ₁ + 417 / 100 * ρX :=
        (hray t ht).2
      linarith)

end ProjectiveTwistorEinsteinGerms.Cards
