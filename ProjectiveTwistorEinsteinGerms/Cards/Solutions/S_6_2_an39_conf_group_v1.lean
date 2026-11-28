module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_conf_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof solution for `T_6_2_an39_conf_group` (Section 6.2)

Self-contained proof of `an39_confGroup` (`T_6_2_an39_conf_group`, registered in Tier 2A-1).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Filter Pointwise
open scoped Topology

private theorem s_cf_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem s_cf_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R) :
    ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

private theorem s_cf_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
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

private theorem s_cf_physRay (est : T_4_2_hit_estimates) {g : MetricField}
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

private theorem s_cf_chord_inputs (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (h : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hx : ‖hitBase c w‖ < R) (h3 : ‖w 3‖ < 2) (h4 : ‖w 4‖ < 2) :
    21 / 25 ≤ ‖canonDir F c w‖ ∧ ‖canonDir F c w‖ ≤ 104 / 25 ∧
      ∀ t : ℂ, ‖t‖ < T →
        ‖γ (hitBase c w) (canonDir F c w) t - γ (hitBase c w) (canonDir F c w) 0 -
          t • canonDir F c w‖ ≤ ‖t‖ / 100 := by
  have e := est g F γ ρ₀ R K T h
  obtain ⟨hk1, hkp, hkK⟩ := e.1 c w hx h3 h4
  have hstart : γ (hitBase c w) (canonDir F c w) 0 = hitBase c w :=
    (h.2.2.2.2.2.2.1.2 (hitBase c w) (canonDir F c w) hx hkK).1
  refine ⟨?_, hk1, fun t ht => ?_⟩
  · have h1 : ‖(1 : ℂ)‖ - ‖canonDir F c w (p1Hat c.1, p1Hat c.2)‖ ≤
        ‖(1 : ℂ) - canonDir F c w (p1Hat c.1, p1Hat c.2)‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, norm_one] at h1
    have h2 := norm_le_pi_norm (canonDir F c w) (p1Hat c.1, p1Hat c.2)
    linarith
  · rw [hstart]
    exact e.2.1 _ _ t hx hkK ht

private theorem s_cf_chordConf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : ℂ → E) (y₀ k : E) (T ρ : ℝ) (hk : 21 / 25 ≤ ‖k‖)
    (hrem : ∀ t : ℂ, ‖t‖ < T → ‖γ t - y₀ - t • k‖ ≤ ‖t‖ / 100)
    (τ : ℂ) (hτ : ‖τ‖ < T) (h0 : ‖y₀‖ < ρ) (h1 : ‖γ τ‖ < ρ) :
    ‖τ‖ < 200 / 83 * ρ ∧
      ∀ (s : ℝ) (t : ℂ), 0 ≤ s → s ≤ 1 → ‖t‖ < T →
        ‖γ t‖ ≤ ρ + ‖τ‖ / 50 + ‖t - (s : ℂ) * τ‖ * (‖k‖ + 1 / 100) := by
  have eτ := hrem τ hτ
  have hyτ : ‖y₀ + τ • k‖ ≤ ‖γ τ‖ + ‖τ‖ / 100 := by
    have e : y₀ + τ • k = γ τ - (γ τ - y₀ - τ • k) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨?_, ?_⟩
  · have hτk : ‖τ‖ * ‖k‖ ≤ ‖y₀ + τ • k‖ + ‖y₀‖ := by
      have h2 := norm_sub_le (y₀ + τ • k) y₀
      rw [show y₀ + τ • k - y₀ = τ • k by abel, norm_smul] at h2
      exact h2
    have hmul : ‖τ‖ * (21 / 25) ≤ ‖τ‖ * ‖k‖ := mul_le_mul_of_nonneg_left hk (norm_nonneg τ)
    linarith
  · intro s t hs0 hs1 ht
    have et := hrem t ht
    have n1 : ‖(1 - (s : ℂ))‖ = 1 - s := by
      have e : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by simp
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have n2 : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
    have hdecomp : y₀ + t • k =
        ((1 - (s : ℂ)) • y₀ + (s : ℂ) • (y₀ + τ • k)) + (t - (s : ℂ) * τ) • k := by
      simp only [smul_add, sub_smul, mul_smul, one_smul]
      abel
    have hlin : ‖y₀ + t • k‖ ≤
        (1 - s) * ‖y₀‖ + s * ‖y₀ + τ • k‖ + ‖t - (s : ℂ) * τ‖ * ‖k‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul (t - (s : ℂ) * τ) k]
      have h2 := norm_add_le ((1 - (s : ℂ)) • y₀) ((s : ℂ) • (y₀ + τ • k))
      rw [norm_smul, norm_smul, n1, n2] at h2
      linarith
    have ht' : ‖t‖ ≤ ‖τ‖ + ‖t - (s : ℂ) * τ‖ := by
      have h3 := norm_add_le ((s : ℂ) * τ) (t - (s : ℂ) * τ)
      rw [show (s : ℂ) * τ + (t - (s : ℂ) * τ) = t by ring, norm_mul, n2] at h3
      have h4 : s * ‖τ‖ ≤ ‖τ‖ := mul_le_of_le_one_left (norm_nonneg τ) hs1
      linarith
    have hγ : ‖γ t‖ ≤ ‖y₀ + t • k‖ + ‖t‖ / 100 := by
      have e : γ t = (y₀ + t • k) + (γ t - y₀ - t • k) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have hA : (1 - s) * ‖y₀‖ ≤ (1 - s) * ρ := mul_le_mul_of_nonneg_left h0.le (by linarith)
    have hB : s * ‖y₀ + τ • k‖ ≤ s * (ρ + ‖τ‖ / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have hC : s * ‖τ‖ ≤ ‖τ‖ := mul_le_of_le_one_left (norm_nonneg τ) hs1
    linarith

private theorem s_cf_near {E : Type} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have e : a = b + (a - b) := by abel
  calc ‖a‖ = ‖b + (a - b)‖ := by rw [← e]
    _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _

private theorem s_cf_chordNormalized {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℂ → E) (k : E) (Tt ρ : ℝ) (hk : 21 / 25 ≤ ‖k‖) (hk' : ‖k‖ ≤ 104 / 25)
    (hrem : ∀ t : ℂ, ‖t‖ < Tt → ‖Γ t - Γ 0 - t • k‖ ≤ ‖t‖ / 100)
    (Ev Iv : E → E) (hEv : ∀ y : E, ‖y‖ < ρ → ‖Ev y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : E, ‖y‖ < ρ → ‖Iv y - y‖ ≤ ‖y‖ / 100)
    (τ₀ : ℂ) (hτ₀ : ‖τ₀‖ < Tt)
    (hIE0 : Iv (Ev (Γ 0)) = Γ 0) (hIE1 : Iv (Ev (Γ τ₀)) = Γ τ₀)
    (h0 : ‖Ev (Γ 0)‖ < ρ / 2) (h1 : ‖Ev (Γ τ₀)‖ < ρ / 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℂ) (ht : ‖t‖ < Tt)
    (hclock : ‖t - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100) :
    ‖Ev (Γ t)‖ < ρ := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (Ev (Γ 0))]
  have hphys : ∀ y : E, Iv (Ev y) = y → ‖Ev y‖ < ρ / 2 → ‖y‖ < 101 / 200 * ρ := by
    intro y hy hlt
    have hb := hIv (Ev y) (by linarith)
    rw [hy] at hb
    have h := s_cf_near y (Ev y)
    have hb' : ‖y - Ev y‖ ≤ ‖Ev y‖ / 100 := hb
    linarith
  obtain ⟨hτb, hconf⟩ := s_cf_chordConf Γ (Γ 0) k Tt (101 / 200 * ρ) hk hrem τ₀ hτ₀
    (hphys _ hIE0 h0) (hphys _ hIE1 h1)
  have hg := hconf s t hs0 hs1 ht
  have hprod : ‖t - (s : ℂ) * τ₀‖ * (‖k‖ + 1 / 100) ≤ ‖τ₀‖ / 100 * (104 / 25 + 1 / 100) :=
    mul_le_mul hclock (by linarith) (by positivity) (by positivity)
  have hΓ : ‖Γ t‖ < 3 / 5 * ρ := by linarith [norm_nonneg τ₀]
  have hEb := hEv (Γ t) (by linarith)
  have h := s_cf_near (Ev (Γ t)) (Γ t)
  linarith [norm_nonneg (Γ t)]

private theorem s_cf_clockNearId {u f : ℂ → ℂ} {ρ ε : ℝ} (hu0 : u 0 = 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt u (f t) t)
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ ε) :
    ∀ t ∈ ball (0 : ℂ) ρ, ‖u t - t‖ ≤ ε * ‖t‖ := by
  intro t ht
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (lt_of_le_of_lt (norm_nonneg t)
    (mem_ball_zero_iff.mp ht))
  have hg : ∀ x ∈ ball (0 : ℂ) ρ,
      HasDerivWithinAt (fun x => u x - x) (f x - 1) (ball (0 : ℂ) ρ) x :=
    fun x hx => ((hd x hx).sub (hasDerivAt_id x)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb (convex_ball 0 ρ) h0 ht
  simpa [hu0] using h

private theorem s_cf_timeDeviation {u T : ℂ → ℂ} {ε : ℝ} (hε : ε ≤ 1 / 300) (τ₀ : ℂ) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : ‖u τ₀ - τ₀‖ ≤ ε * ‖τ₀‖)
    (hT : u (T ((s : ℂ) * u τ₀)) = (s : ℂ) * u τ₀)
    (huT : ‖u (T ((s : ℂ) * u τ₀)) - T ((s : ℂ) * u τ₀)‖ ≤ ε * ‖T ((s : ℂ) * u τ₀)‖) :
    ‖T ((s : ℂ) * u τ₀) - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100 := by
  have n2 : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  rw [hT] at huT
  have pw : ε * ‖T ((s : ℂ) * u τ₀)‖ ≤ 1 / 300 * ‖T ((s : ℂ) * u τ₀)‖ :=
    mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  have pt : ε * ‖τ₀‖ ≤ 1 / 300 * ‖τ₀‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  have hv : ‖(s : ℂ) * u τ₀‖ ≤ ‖u τ₀‖ := by
    rw [norm_mul, n2]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have huτ := s_cf_near (u τ₀) τ₀
  have hw := s_cf_near (T ((s : ℂ) * u τ₀)) ((s : ℂ) * u τ₀)
  have hwv : ‖T ((s : ℂ) * u τ₀) - (s : ℂ) * u τ₀‖ ≤ ε * ‖T ((s : ℂ) * u τ₀)‖ := by
    rw [norm_sub_rev]
    exact huT
  have hvs : ‖(s : ℂ) * u τ₀ - (s : ℂ) * τ₀‖ ≤ ε * ‖τ₀‖ := by
    rw [← mul_sub, norm_mul, n2]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hu
  have htri : ‖T ((s : ℂ) * u τ₀) - (s : ℂ) * τ₀‖ ≤
      ‖T ((s : ℂ) * u τ₀) - (s : ℂ) * u τ₀‖ + ‖(s : ℂ) * u τ₀ - (s : ℂ) * τ₀‖ := by
    have e : T ((s : ℂ) * u τ₀) - (s : ℂ) * τ₀ =
        (T ((s : ℂ) * u τ₀) - (s : ℂ) * u τ₀) + ((s : ℂ) * u τ₀ - (s : ℂ) * τ₀) := by ring
    rw [e]
    exact norm_add_le _ _
  linarith [norm_nonneg τ₀]

private theorem s_cf_thinConvex {E : Type} [NormedAddCommGroup E] (X : ℂ → E) {V : Set ℂ}
    (hV : IsOpen V) (hX : ContinuousOn X V) (τ : ℂ) (hseg : segment ℝ (0 : ℂ) τ ⊆ V)
    {ρ : ℝ} (himg : ∀ u ∈ segment ℝ (0 : ℂ) τ, X u ∈ Metric.ball (0 : E) ρ) :
    ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧ U ⊆ V ∧ (0 : ℂ) ∈ U ∧ τ ∈ U ∧
      ∀ u ∈ U, X u ∈ Metric.ball (0 : E) ρ := by
  have hK : IsCompact (segment ℝ (0 : ℂ) τ) := by
    rw [segment_eq_image ℝ]
    exact isCompact_Icc.image (by fun_prop)
  have hW : IsOpen (V ∩ X ⁻¹' Metric.ball (0 : E) ρ) :=
    hX.isOpen_inter_preimage hV Metric.isOpen_ball
  obtain ⟨δ, hδ, hsub⟩ :=
    hK.exists_thickening_subset_open hW (fun u hu => ⟨hseg hu, himg u hu⟩)
  have hin : ∀ u ∈ segment ℝ (0 : ℂ) τ + Metric.ball (0 : ℂ) δ,
      u ∈ V ∩ X ⁻¹' Metric.ball (0 : E) ρ := by
    intro u hu
    obtain ⟨p, hp, b, hb, rfl⟩ := Set.mem_add.mp hu
    apply hsub
    rw [Metric.mem_thickening_iff]
    refine ⟨p, hp, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa using hb
  refine ⟨segment ℝ (0 : ℂ) τ + Metric.ball (0 : ℂ) δ, Metric.isOpen_ball.add_left,
    (convex_segment _ _).add (convex_ball _ _), fun u hu => (hin u hu).1, ?_, ?_,
    fun u hu => (hin u hu).2⟩
  · exact Set.mem_add.mpr ⟨0, left_mem_segment ℝ 0 τ, 0, Metric.mem_ball_self hδ, add_zero 0⟩
  · exact Set.mem_add.mpr ⟨τ, right_mem_segment ℝ 0 τ, 0, Metric.mem_ball_self hδ, add_zero τ⟩

private theorem s_cf_confinement {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℂ → E) (k : E) (Tt ρc ρ : ℝ) (hρc : 0 < ρc) (hρT : ρc ≤ Tt)
    (hk : 21 / 25 ≤ ‖k‖) (hk' : ‖k‖ ≤ 104 / 25)
    (hrem : ∀ t : ℂ, ‖t‖ < Tt → ‖Γ t - Γ 0 - t • k‖ ≤ ‖t‖ / 100)
    (Ev Iv : E → E) (hEv : ∀ y : E, ‖y‖ < ρ → ‖Ev y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : E, ‖y‖ < ρ → ‖Iv y - y‖ ≤ ‖y‖ / 100)
    (u f Tinv : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (hu0 : u 0 = 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρc, HasDerivAt u (f t) t)
    (hb : ∀ t ∈ ball (0 : ℂ) ρc, ‖f t - 1‖ ≤ 1 / 300)
    (hT : ∀ v ∈ ball (0 : ℂ) (ρc / 2), Tinv v ∈ ball (0 : ℂ) ρc ∧ u (Tinv v) = v)
    (hXc : ContinuousOn (an18Ray Ev Γ Tinv a) (ball (0 : ℂ) (‖a‖ * ρc / 2)))
    (τ₀ : ℂ) (hτ₀ : τ₀ ∈ ball (0 : ℂ) (ρc / 3))
    (hIE0 : Iv (Ev (Γ 0)) = Γ 0) (hIE1 : Iv (Ev (Γ τ₀)) = Γ τ₀)
    (h0 : ‖Ev (Γ 0)‖ < ρ / 2) (h1 : ‖Ev (Γ τ₀)‖ < ρ / 2) :
    ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧ U ⊆ ball (0 : ℂ) (‖a‖ * ρc / 2) ∧ (0 : ℂ) ∈ U ∧
      a * u τ₀ ∈ U ∧ ∀ s ∈ U, an18Ray Ev Γ Tinv a s ∈ ball (0 : E) ρ := by
  have hcl := s_cf_clockNearId hu0 hd hb
  have hτ₀' : ‖τ₀‖ < ρc / 3 := mem_ball_zero_iff.mp hτ₀
  have hτ₀c : τ₀ ∈ ball (0 : ℂ) ρc := mem_ball_zero_iff.mpr (by linarith)
  have hu1 := hcl τ₀ hτ₀c
  have hunorm : ‖u τ₀‖ < ρc / 2 := by
    have := s_cf_near (u τ₀) τ₀
    linarith [norm_nonneg τ₀]
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hτU : a * u τ₀ ∈ ball (0 : ℂ) (‖a‖ * ρc / 2) := by
    rw [mem_ball_zero_iff, norm_mul, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hunorm ha0
  have hseg : segment ℝ (0 : ℂ) (a * u τ₀) ⊆ ball (0 : ℂ) (‖a‖ * ρc / 2) :=
    (convex_ball _ _).segment_subset (mem_ball_self (div_pos (mul_pos ha0 hρc) two_pos)) hτU
  have himg : ∀ w ∈ segment ℝ (0 : ℂ) (a * u τ₀), an18Ray Ev Γ Tinv a w ∈ ball (0 : E) ρ := by
    intro w hw
    obtain ⟨c, b, _, hb0, hcb, rfl⟩ := hw
    have hb1 : b ≤ 1 := by linarith
    have hv : (c • (0 : ℂ) + b • (a * u τ₀)) / a = (b : ℂ) * u τ₀ := by
      rw [smul_zero, zero_add, Complex.real_smul, mul_left_comm, mul_div_cancel_left₀ _ ha]
    have hvb : (b : ℂ) * u τ₀ ∈ ball (0 : ℂ) (ρc / 2) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
      have := mul_le_of_le_one_left (norm_nonneg (u τ₀)) hb1
      linarith
    obtain ⟨htb, hut⟩ := hT _ hvb
    have hdev := s_cf_timeDeviation (le_refl (1 / 300 : ℝ)) τ₀ b hb0 hb1 hu1 hut (hcl _ htb)
    show Ev (Γ (Tinv ((c • (0 : ℂ) + b • (a * u τ₀)) / a))) ∈ ball (0 : E) ρ
    rw [hv, mem_ball_zero_iff]
    have htT : ‖Tinv ((b : ℂ) * u τ₀)‖ < Tt := by
      have := mem_ball_zero_iff.mp htb
      linarith
    exact s_cf_chordNormalized Γ k Tt ρ hk hk' hrem Ev Iv hEv hIv τ₀ (by linarith) hIE0 hIE1
      h0 h1 b hb0 hb1 _ htT hdev
  exact s_cf_thinConvex (an18Ray Ev Γ Tinv a) isOpen_ball hXc (a * u τ₀) hseg himg

/-- Proof of `T_6_2_an39_conf_group` from `T_4_2_hit_estimates` and `T_6_2_an20_clock1`. -/
theorem S_6_2_an39_conf_group_v1 (est : T_4_2_hit_estimates) (hclock : T_6_2_an20_clock1) :
    T_6_2_an39_conf_group := by
  intro k P a W hW p hp ε hε Y δ₁ R₁ ρX ρE ρ rP hδ h4 hcanon hδR hR₁ hρT h600 hEd hconf hEv
    hIv i j z htube hμ hΦ hb hΓ0 hIE0 ht₀ y₁ hΓ1 hIE1 h0 h1
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have ha : an20ChartUnit Y i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (s_cf_sign_ne i) hμ
  have ha0 : 0 < ‖an20ChartUnit Y i z‖ := norm_pos_iff.mpr ha
  have hρX : 0 < ρX := by linarith
  obtain ⟨hwc, hb1, hw3, hw4⟩ :=
    s_cf_tube_conditions htube hR₁ (s_cf_hsub hcanon hδR (P.physicalChart i))
  obtain ⟨hk, hk', hrem⟩ := s_cf_chord_inputs est hflow (P.physicalChart i)
    (storedMoser Y i false z) (lt_of_lt_of_le hb1 hδR) (by linarith) (by linarith)
  have hray : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      AnalyticAt ℂ (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) t ∧
      ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t‖ ≤
        δ₁ + 417 / 100 * ρX :=
    s_cf_physRay est hflow (P.physicalChart i) hwc hb1 hρT
  have hf : DifferentiableOn ℂ (an20Rate Y
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  obtain ⟨hu0, hd, -, hTan, hT, -⟩ := hclock hρX hf hb
  have hb300 : ∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖an20Rate Y
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) t - 1‖ ≤ 1 / 300 :=
    hconf (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) ρX
      (fun t ht => by linarith [(hray t ht).2])
  have hXc : ContinuousOn (an18Ray (storedEval Y false)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
      (an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX)
      (an20ChartUnit Y i z))
      (Metric.ball (0 : ℂ) (‖an20ChartUnit Y i z‖ * ρX / 2)) := by
    intro s hs
    have hs' : s / an20ChartUnit Y i z ∈ Metric.ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_div, div_lt_iff₀ ha0]
      have e : ρX / 2 * ‖an20ChartUnit Y i z‖ = ‖an20ChartUnit Y i z‖ * ρX / 2 := by ring
      rw [e]
      exact hs
    have hTb := (hT _ hs').1
    obtain ⟨hΓa, hΓn⟩ := hray _ hTb
    have hEc : ContinuousAt (storedEval Y false)
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
          (an20ClockInv1 (an20Rate Y
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX
            (s / an20ChartUnit Y i z))) :=
      (hEd _ (by linarith)).continuousAt
    have hc1 : ContinuousAt (fun s : ℂ => s / an20ChartUnit Y i z) s :=
      continuousAt_id.div_const _
    have hc2 : ContinuousAt (an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX)
        (s / an20ChartUnit Y i z) := (hTan _ hs').continuousAt
    have hc3 : ContinuousAt (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
        (an20ClockInv1 (an20Rate Y
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX
          (s / an20ChartUnit Y i z)) := hΓa.continuousAt
    have hc12 : ContinuousAt (fun s : ℂ => an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX
        (s / an20ChartUnit Y i z)) s :=
      ContinuousAt.comp (g := an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX)
        (f := fun s : ℂ => s / an20ChartUnit Y i z) hc2 hc1
    have hc123 : ContinuousAt (fun s : ℂ => an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
        (an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX (s / an20ChartUnit Y i z))) s :=
      ContinuousAt.comp (g := an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
        (f := fun s : ℂ => an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX
          (s / an20ChartUnit Y i z)) hc3 hc12
    exact (ContinuousAt.comp (g := storedEval Y false)
      (f := fun s : ℂ => an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
        (an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX (s / an20ChartUnit Y i z))) hEc hc123).continuousWithinAt
  have hτ₀ : (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      Metric.ball (0 : ℂ) (ρX / 3) := by
    rw [Metric.mem_ball, dist_zero_right] at ht₀ ⊢
    linarith
  have h0' : ‖storedEval Y false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z 0)‖ < rP / 2 := by
    rw [hΓ0]
    exact h0
  have h1' : ‖storedEval Y false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0))‖ < rP / 2 := by
    rw [hΓ1]
    exact h1
  obtain ⟨U, hUo, hUc, -, h0U, hτU, hU⟩ :=
    s_cf_confinement (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
      (canonDir (W.frame p ε) (P.physicalChart i) (storedMoser Y i false z)) W.timeRadius ρX rP
      hρX hρT hk hk' hrem (storedEval Y false) (storedEval Y true) hEv hIv
      (an20Clock1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)))
      (an20Rate Y (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
      (an20ClockInv1 (an20Rate Y
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX)
      ha hu0 hd hb300 hT hXc _ hτ₀ hIE0 hIE1 h0' h1'
  exact ⟨U, hUo, hUc, h0U, hτU, hU⟩

end ProjectiveTwistorEinsteinGerms.Cards
