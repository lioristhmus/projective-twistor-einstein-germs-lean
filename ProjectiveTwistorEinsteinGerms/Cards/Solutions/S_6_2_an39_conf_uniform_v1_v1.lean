module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_conf_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof solution for `T_6_2_an39_conf_uniform_v1` (Section 6.2, Track 6.2-N3)

Quantitative replacement of `S_6_2_an39_conf_group_v1`: eliminates the non-uniform compactness
step `IsCompact.exists_thickening_subset_open` by proving directly via the Mean Value Theorem on
the inverse clock `an20ClockInv1` that the explicit open convex tube
`U' := segment ℝ 0 τ + Metric.ball 0 ℓ` stays inside `Metric.ball 0 (2 * ‖a‖ * δ₁)` and maps into
`Metric.ball 0 rP` whenever `ℓ ≤ min (‖a‖ * δ₁ / 2) (‖a‖ * rP / 50)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Filter Pointwise
open scoped Topology

private theorem u_cf_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem u_cf_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R) :
    ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

private theorem u_cf_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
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

private theorem u_cf_physRay (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ ρX : ℝ} (hb : ‖hitBase c w‖ < δ₁) (hρT : ρX ≤ T) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      ‖γ (hitBase c w) (canonDir F c w) t‖ ≤ δ₁ + 417 / 100 * ρX := by
  intro t ht
  have ht' : ‖t‖ < ρX := mem_ball_zero_iff.mp ht
  have htT : ‖t‖ < T := lt_of_lt_of_le ht' hρT
  have hest := est g F γ ρ₀ R K T hflow
  have hk3 := hest.1 c w hw.1 hw.2.1 hw.2.2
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

private theorem u_cf_chord_inputs (est : T_4_2_hit_estimates) {g : MetricField}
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

private theorem u_cf_chordConf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem u_cf_near {E : Type} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have e : a = b + (a - b) := by abel
  calc ‖a‖ = ‖b + (a - b)‖ := by rw [← e]
    _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _

private theorem u_cf_clockNearId {u f : ℂ → ℂ} {ρ ε : ℝ} (hu0 : u 0 = 0)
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

private theorem u_cf_timeDeviation {u T : ℂ → ℂ} {ε : ℝ} (hε : ε ≤ 1 / 300) (τ₀ : ℂ) (s : ℝ)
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
  have huτ := u_cf_near (u τ₀) τ₀
  have hw := u_cf_near (T ((s : ℂ) * u τ₀)) ((s : ℂ) * u τ₀)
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

private theorem u_cf_clockInv_lipschitz {u f Tinv : ℂ → ℂ} {ρX : ℝ}
    (hd : ∀ t ∈ ball (0 : ℂ) ρX, HasDerivAt u (f t) t)
    (hb300 : ∀ t ∈ ball (0 : ℂ) ρX, ‖f t - 1‖ ≤ 1 / 300)
    (hTan : AnalyticOnNhd ℂ Tinv (ball (0 : ℂ) (ρX / 2)))
    (hT : ∀ v ∈ ball (0 : ℂ) (ρX / 2), Tinv v ∈ ball (0 : ℂ) ρX ∧ u (Tinv v) = v)
    {v₀ v : ℂ} (hv₀ : v₀ ∈ ball (0 : ℂ) (ρX / 2)) (hv : v ∈ ball (0 : ℂ) (ρX / 2)) :
    ‖Tinv v - Tinv v₀‖ ≤ 300 / 299 * ‖v - v₀‖ := by
  have hder : ∀ w ∈ ball (0 : ℂ) (ρX / 2),
      HasDerivWithinAt Tinv (f (Tinv w))⁻¹ (ball (0 : ℂ) (ρX / 2)) w := by
    intro w hw
    have hinvd : HasDerivAt Tinv (deriv Tinv w) w := (hTan w hw).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun x => u (Tinv x)) (f (Tinv w) * deriv Tinv w) w :=
      (hd _ (hT w hw).1).comp w hinvd
    have hid : HasDerivAt (fun x => u (Tinv x)) 1 w := by
      have hev : (fun x => u (Tinv x)) =ᶠ[𝓝 w] fun x => x := by
        filter_upwards [isOpen_ball.mem_nhds hw] with x hx
        exact (hT x hx).2
      exact (hasDerivAt_id' w).congr_of_eventuallyEq hev
    have hone : f (Tinv w) * deriv Tinv w = 1 := hcomp.unique hid
    rw [eq_inv_of_mul_eq_one_right hone] at hinvd
    exact hinvd.hasDerivWithinAt
  have hbd : ∀ w ∈ ball (0 : ℂ) (ρX / 2), ‖(f (Tinv w))⁻¹‖ ≤ 300 / 299 := by
    intro w hw
    have h1 := hb300 _ (hT w hw).1
    have h2 : ‖(1 : ℂ)‖ - ‖f (Tinv w)‖ ≤ ‖(1 : ℂ) - f (Tinv w)‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at h2
    have hlow : (299 / 300 : ℝ) ≤ ‖f (Tinv w)‖ := by linarith
    rw [norm_inv]
    have hpos : (0 : ℝ) < 299 / 300 := by norm_num
    calc ‖f (Tinv w)‖⁻¹ ≤ (299 / 300 : ℝ)⁻¹ := inv_anti₀ hpos hlow
      _ = 300 / 299 := by norm_num
  exact (convex_ball (0 : ℂ) (ρX / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hv₀ hv

private theorem u_cf_chordNormalized_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℂ → E) (k : E) (Tt ρ : ℝ) (hk : 21 / 25 ≤ ‖k‖) (hk' : ‖k‖ ≤ 104 / 25)
    (hrem : ∀ t : ℂ, ‖t‖ < Tt → ‖Γ t - Γ 0 - t • k‖ ≤ ‖t‖ / 100)
    (Ev Iv : E → E) (hEv : ∀ y : E, ‖y‖ < ρ → ‖Ev y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : E, ‖y‖ < ρ → ‖Iv y - y‖ ≤ ‖y‖ / 100)
    (τ₀ : ℂ) (hτ₀ : ‖τ₀‖ < Tt)
    (hIE0 : Iv (Ev (Γ 0)) = Γ 0) (hIE1 : Iv (Ev (Γ τ₀)) = Γ τ₀)
    (h0 : ‖Ev (Γ 0)‖ < ρ / 2) (h1 : ‖Ev (Γ τ₀)‖ < ρ / 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℂ) (ht : ‖t‖ < Tt)
    (hclock : ‖t - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100 + 300 / 299 * (ρ / 50)) :
    ‖Ev (Γ t)‖ < ρ := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (Ev (Γ 0))]
  have hphys : ∀ y : E, Iv (Ev y) = y → ‖Ev y‖ < ρ / 2 → ‖y‖ < 101 / 200 * ρ := by
    intro y hy hlt
    have hb := hIv (Ev y) (by linarith)
    rw [hy] at hb
    have h := u_cf_near y (Ev y)
    have hb' : ‖y - Ev y‖ ≤ ‖Ev y‖ / 100 := hb
    linarith
  obtain ⟨hτb, hconf⟩ := u_cf_chordConf Γ (Γ 0) k Tt (101 / 200 * ρ) hk hrem τ₀ hτ₀
    (hphys _ hIE0 h0) (hphys _ hIE1 h1)
  have hg := hconf s t hs0 hs1 ht
  have hprod : ‖t - (s : ℂ) * τ₀‖ * (‖k‖ + 1 / 100) ≤
      (‖τ₀‖ / 100 + 300 / 299 * (ρ / 50)) * (104 / 25 + 1 / 100) :=
    mul_le_mul hclock (by linarith) (by positivity) (by positivity)
  have hΓ : ‖Γ t‖ < 4 / 5 * ρ := by linarith [norm_nonneg τ₀]
  have hEb := hEv (Γ t) (by linarith)
  have h := u_cf_near (Ev (Γ t)) (Γ t)
  linarith [norm_nonneg (Γ t)]

private theorem u_cf_seg_ball_sub {τ : ℂ} {ℓ : ℝ} (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Metric.ball ((s : ℂ) * τ) ℓ ⊆ segment ℝ (0 : ℂ) τ + Metric.ball (0 : ℂ) ℓ := by
  intro w hw
  have hseg : (s : ℂ) * τ ∈ segment ℝ (0 : ℂ) τ := by
    refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
    rw [smul_zero, zero_add, Complex.real_smul]
  have hb : w - (s : ℂ) * τ ∈ Metric.ball (0 : ℂ) ℓ := by
    rw [mem_ball_zero_iff]
    rwa [Metric.mem_ball, dist_eq_norm] at hw
  exact Set.mem_add.mpr ⟨(s : ℂ) * τ, hseg, w - (s : ℂ) * τ, hb, add_sub_cancel _ _⟩

private theorem u_cf_unconfined_ball {a uτ₀ : ℂ} {δ₁ ℓ : ℝ}
    (ha0 : 0 < ‖a‖) (huτ₀ : ‖uτ₀‖ < 4 / 3 * δ₁) (hℓδ : ℓ ≤ ‖a‖ * δ₁ / 2) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((s : ℂ) * (a * uτ₀)) ℓ ⊆ Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁) := by
  intro s hs w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [mem_ball_zero_iff]
  have h1 : ‖w‖ ≤ ‖(s : ℂ) * (a * uτ₀)‖ + ‖w - (s : ℂ) * (a * uτ₀)‖ :=
    u_cf_near w ((s : ℂ) * (a * uτ₀))
  have h2 : ‖(s : ℂ) * (a * uτ₀)‖ = s * (‖a‖ * ‖uτ₀‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have h3 : s * (‖a‖ * ‖uτ₀‖) ≤ ‖a‖ * ‖uτ₀‖ :=
    mul_le_of_le_one_left (mul_nonneg (norm_nonneg a) (norm_nonneg uτ₀)) hs.2
  have h4 : ‖a‖ * ‖uτ₀‖ < 4 / 3 * (‖a‖ * δ₁) := by
    have h4' := mul_lt_mul_of_pos_left huτ₀ ha0
    linarith [show ‖a‖ * (4 / 3 * δ₁) = 4 / 3 * (‖a‖ * δ₁) by ring]
  have h2eq : 2 * ‖a‖ * δ₁ = 2 * (‖a‖ * δ₁) := by ring
  linarith [mul_nonneg (norm_nonneg a) (norm_nonneg uτ₀)]

private theorem u_cf_uniform_confinement {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℂ → E) (k : E) (Tt ρX δ₁ ρ ℓ : ℝ) (hδ₁ : 0 < δ₁) (h4 : 4 * δ₁ ≤ ρX) (hρT : ρX ≤ Tt)
    (hk : 21 / 25 ≤ ‖k‖) (hk' : ‖k‖ ≤ 104 / 25)
    (hrem : ∀ t : ℂ, ‖t‖ < Tt → ‖Γ t - Γ 0 - t • k‖ ≤ ‖t‖ / 100)
    (Ev Iv : E → E) (hEv : ∀ y : E, ‖y‖ < ρ → ‖Ev y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : E, ‖y‖ < ρ → ‖Iv y - y‖ ≤ ‖y‖ / 100)
    (u f Tinv : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (hu0 : u 0 = 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρX, HasDerivAt u (f t) t)
    (hb300 : ∀ t ∈ ball (0 : ℂ) ρX, ‖f t - 1‖ ≤ 1 / 300)
    (hTan : AnalyticOnNhd ℂ Tinv (ball (0 : ℂ) (ρX / 2)))
    (hT : ∀ v ∈ ball (0 : ℂ) (ρX / 2), Tinv v ∈ ball (0 : ℂ) ρX ∧ u (Tinv v) = v)
    (τ₀ : ℂ) (hτ₀ : τ₀ ∈ ball (0 : ℂ) (5 / 4 * δ₁))
    (hIE0 : Iv (Ev (Γ 0)) = Γ 0) (hIE1 : Iv (Ev (Γ τ₀)) = Γ τ₀)
    (hℓ : 0 < ℓ) (hℓδ : ℓ ≤ ‖a‖ * δ₁ / 2) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((s : ℂ) * (a * u τ₀)) ℓ ⊆ Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁)) ∧
    (ℓ ≤ ‖a‖ * ρ / 50 → ‖Ev (Γ 0)‖ < ρ / 2 → ‖Ev (Γ τ₀)‖ < ρ / 2 →
      ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧
        U' ⊆ Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁) ∧ (0 : ℂ) ∈ U' ∧ a * u τ₀ ∈ U' ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Metric.ball ((s : ℂ) * (a * u τ₀)) ℓ ⊆ U') ∧
        ∀ w ∈ U', an18Ray Ev Γ Tinv a w ∈ ball (0 : E) ρ) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcl := u_cf_clockNearId hu0 hd hb300
  have hτ₀' : ‖τ₀‖ < 5 / 4 * δ₁ := mem_ball_zero_iff.mp hτ₀
  have hτ₀c : τ₀ ∈ ball (0 : ℂ) ρX := mem_ball_zero_iff.mpr (by linarith)
  have hu1 := hcl τ₀ hτ₀c
  have huτ₀ : ‖u τ₀‖ < 4 / 3 * δ₁ := by
    have := u_cf_near (u τ₀) τ₀
    linarith [norm_nonneg τ₀]
  have hunconf := u_cf_unconfined_ball ha0 huτ₀ hℓδ
  refine ⟨hunconf, fun hℓρ h0 h1 => ?_⟩
  let τ : ℂ := a * u τ₀
  let U' : Set ℂ := segment ℝ (0 : ℂ) τ + Metric.ball (0 : ℂ) ℓ
  refine ⟨U', Metric.isOpen_ball.add_left, (convex_segment _ _).add (convex_ball _ _),
    ?_,
    Set.mem_add.mpr ⟨0, left_mem_segment ℝ 0 τ, 0, Metric.mem_ball_self hℓ, add_zero 0⟩,
    Set.mem_add.mpr ⟨τ, right_mem_segment ℝ 0 τ, 0, Metric.mem_ball_self hℓ, add_zero τ⟩,
    fun s hs => u_cf_seg_ball_sub s hs, ?_⟩
  · intro w hw
    obtain ⟨p, hp, h, hh, rfl⟩ := Set.mem_add.mp hw
    obtain ⟨c, s, hc0, hs0, hcs, rfl⟩ := hp
    have hs1 : s ≤ 1 := by linarith
    have hpeq : c • (0 : ℂ) + s • τ = (s : ℂ) * τ := by
      rw [smul_zero, zero_add, Complex.real_smul]
    rw [hpeq]
    have hmem : (s : ℂ) * τ + h ∈ Metric.ball ((s : ℂ) * τ) ℓ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hh
    exact hunconf s ⟨hs0, hs1⟩ hmem
  · intro w hw
    obtain ⟨p, hp, h, hh, rfl⟩ := Set.mem_add.mp hw
    obtain ⟨c, s, hc0, hs0, hcs, rfl⟩ := hp
    have hs1 : s ≤ 1 := by linarith
    have hpeq : c • (0 : ℂ) + s • τ = (s : ℂ) * τ := by
      rw [smul_zero, zero_add, Complex.real_smul]
    rw [hpeq]
    have hhℓ : ‖h‖ < ℓ := mem_ball_zero_iff.mp hh
    have hmem : (s : ℂ) * τ + h ∈ Metric.ball ((s : ℂ) * τ) ℓ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hhℓ
    have hwball : ‖(s : ℂ) * τ + h‖ < 2 * ‖a‖ * δ₁ :=
      mem_ball_zero_iff.mp (hunconf s ⟨hs0, hs1⟩ hmem)
    let v : ℂ := ((s : ℂ) * τ + h) / a
    let v₀ : ℂ := (s : ℂ) * u τ₀
    have hv : v ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ ha0]
      have : ‖(s : ℂ) * τ + h‖ < 2 * δ₁ * ‖a‖ := by linarith
      have : 2 * δ₁ * ‖a‖ ≤ ρX / 2 * ‖a‖ := by nlinarith
      linarith
    have hv₀ : v₀ ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      have := mul_le_of_le_one_left (norm_nonneg (u τ₀)) hs1
      linarith
    have hvdiff : v - v₀ = h / a := by
      dsimp only [v, v₀, τ]
      field_simp [ha]
      ring
    have hvdist : ‖v - v₀‖ ≤ ρ / 50 := by
      rw [hvdiff, norm_div, div_le_iff₀ ha0]
      have h50 : ρ / 50 * ‖a‖ = ‖a‖ * ρ / 50 := by ring
      linarith
    have hlip : ‖Tinv v - Tinv v₀‖ ≤ 300 / 299 * (ρ / 50) :=
      (u_cf_clockInv_lipschitz hd hb300 hTan hT hv₀ hv).trans
        (mul_le_mul_of_nonneg_left hvdist (by norm_num))
    obtain ⟨htb₀, hut₀⟩ := hT v₀ hv₀
    have hdev₀ : ‖Tinv v₀ - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100 :=
      u_cf_timeDeviation (le_refl (1 / 300 : ℝ)) τ₀ s hs0 hs1 hu1 hut₀ (hcl _ htb₀)
    have hdev : ‖Tinv v - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100 + 300 / 299 * (ρ / 50) := by
      have e : Tinv v - (s : ℂ) * τ₀ = (Tinv v - Tinv v₀) + (Tinv v₀ - (s : ℂ) * τ₀) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have htT : ‖Tinv v‖ < Tt := lt_of_lt_of_le (mem_ball_zero_iff.mp (hT v hv).1) hρT
    show Ev (Γ (Tinv v)) ∈ ball (0 : E) ρ
    rw [mem_ball_zero_iff]
    exact u_cf_chordNormalized_tube Γ k Tt ρ hk hk' hrem Ev Iv hEv hIv τ₀ (by linarith) hIE0 hIE1
      h0 h1 s hs0 hs1 (Tinv v) htT hdev

/-- Proof of `T_6_2_an39_conf_uniform_v1` from `T_4_2_hit_estimates` and `T_6_2_an20_clock1`. -/
theorem S_6_2_an39_conf_uniform_v1_v1 (est : T_4_2_hit_estimates) (hclock : T_6_2_an20_clock1) :
    T_6_2_an39_conf_uniform_v1 := by
  intro k P a W hW p hp ε hε Y δ₁ R₁ ρX ρE ρ rP hδ h4 hcanon hδR hR₁ hρT h600 hconf hEv
    hIv i j z htube hμ hΦ hb hΓ0 hIE0 ht₀ y₁ hΓ1 hIE1 ℓ hℓ hℓδ
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have ha : an20ChartUnit Y i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (u_cf_sign_ne i) hμ
  have hρX : 0 < ρX := by linarith
  obtain ⟨hwc, hb1, hw3, hw4⟩ :=
    u_cf_tube_conditions htube hR₁ (u_cf_hsub hcanon hδR (P.physicalChart i))
  obtain ⟨hk, hk', hrem⟩ := u_cf_chord_inputs est hflow (P.physicalChart i)
    (storedMoser Y i false z) (lt_of_lt_of_le hb1 hδR) (by linarith) (by linarith)
  have hray : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t‖ ≤
        δ₁ + 417 / 100 * ρX :=
    u_cf_physRay est hflow (P.physicalChart i) hwc hb1 hρT
  have hf : DifferentiableOn ℂ (an20Rate Y
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  obtain ⟨hu0, hd, -, hTan, hT, -⟩ := hclock hρX hf hb
  have hb300 : ∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖an20Rate Y
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) t - 1‖ ≤ 1 / 300 :=
    hconf (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z) ρX
      (fun t ht => by linarith [hray t ht])
  have hmain := u_cf_uniform_confinement
    (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
    (canonDir (W.frame p ε) (P.physicalChart i) (storedMoser Y i false z))
    W.timeRadius ρX δ₁ rP ℓ hδ h4 hρT hk hk' hrem (storedEval Y false) (storedEval Y true)
    hEv hIv
    (an20Clock1 (an20Rate Y (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)))
    (an20Rate Y (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
    (an20ClockInv1 (an20Rate Y
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)) ρX)
    ha hu0 hd hb300 hTan hT _ ht₀ hIE0 hIE1 hℓ hℓδ
  refine ⟨hmain.1, fun hℓρ h0 h1 => ?_⟩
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
  exact hmain.2 hℓρ h0' h1'

end ProjectiveTwistorEinsteinGerms.Cards

end
