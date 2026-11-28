module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hit_speed_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

/-- The composed hit time `τ₃ = τ₁ + s⁻¹ τ₂` read in the distinguished component of the first
chart (as in `S_4_2_hit_cocycle_v1`). -/
theorem S_4_2_hit_speed_v1.fwd_eq (x0p x1p x2p k0p k1p s τ₁ τ₂ A B C : ℂ) (hs : s ≠ 0)
    (hA : A = x2p - x1p - τ₂ * k1p) (hB : B = x1p - x0p - τ₁ * k0p) (hC : C = s * k1p - k0p)
    (hx0 : x0p = 0) : (τ₁ + s⁻¹ * τ₂) * k0p = x2p - A - B - s⁻¹ * τ₂ * C := by
  rw [hA, hB, hC, hx0]
  have h : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  linear_combination (τ₂ * k1p) * h

/-- Two consecutive hits compose to a hit with velocity factor `s₁ s₂` (the argument of
`S_4_2_hit_cocycle_v1`). -/
theorem S_4_2_hit_speed_v1.comp_hit (hE : T_4_2_hit_estimates) (hFR : T_4_2_flow_reparam)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (hD : IsHitFlowData g F γ ρ₀ R K T) (hr : 0 < r) (hrR : r ≤ R)
    (h3r : 3 * r ≤ Tm) (hTm : Tm ≤ T) (c d l : Bool × Bool) (w w1 w2 : Fin 5 → ℂ)
    (s₁ s₂ τ₁ τ₂ : ℂ) (hwU : w ∈ canonChart r c) (hw1U : w1 ∈ canonChart r d)
    (hw2U : w2 ∈ canonChart r l)
    (hhit₁ : canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w1 s₁ τ₁)
    (hhit₂ : canonHitAt F γ Tm (hitBase d w1) (canonDir F d w1) l w2 s₂ τ₂) :
    canonHitAt F γ Tm (hitBase c w) (canonDir F c w) l w2 (s₁ * s₂) (τ₁ + s₁⁻¹ * τ₂) := by
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, hE2, hE3⟩ := hE' g F γ ρ₀ R K T hD
  have hFR' := hFR
  unfold T_4_2_flow_reparam at hFR'
  obtain ⟨-, -, -, -, hg, -, hflow, -, hρ, -, -, hvel, -⟩ := hD
  have hg2 : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 := fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩
  obtain ⟨hτ₁r, hs₁, -, -⟩ := hE3 r Tm hrR hTm c d w w1 s₁ τ₁ hwU hw1U hhit₁
  obtain ⟨hτ₂r, -, -, -⟩ := hE3 r Tm hrR hTm d l w1 w2 s₂ τ₂ hw1U hw2U hhit₂
  have hwU' := hwU
  obtain ⟨hwx, hw3, hw4⟩ := hwU'
  have hw1U' := hw1U
  obtain ⟨hw1x, hw13, hw14⟩ := hw1U'
  have hw2U' := hw2U
  obtain ⟨hw2x, -, -⟩ := hw2U'
  have hx₀R : ‖hitBase c w‖ < R := lt_of_lt_of_le hwx hrR
  have hx₁R : ‖hitBase d w1‖ < R := lt_of_lt_of_le hw1x hrR
  obtain ⟨-, hk₀p, hk₀K⟩ := hE1 _ w hx₀R hw3 hw4
  obtain ⟨-, -, hk₁K⟩ := hE1 _ w1 hx₁R hw13 hw14
  obtain ⟨hτ₁, hpos₁, hv₁⟩ := hhit₁
  obtain ⟨hτ₂, hpos₂, hv₂⟩ := hhit₂
  have hτ₁T : ‖τ₁‖ < T := lt_of_lt_of_le hτ₁ hTm
  have hτ₂T : ‖τ₂‖ < T := lt_of_lt_of_le hτ₂ hTm
  have hs0 : s₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs₁
    norm_num at hs₁
  have hk1eq : s₁⁻¹ • deriv (γ (hitBase c w) (canonDir F c w)) τ₁ = canonDir F d w1 := by
    rw [hv₁, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hL1 := hE2 _ _ τ₁ hx₀R hk₀K hτ₁T
  rw [hpos₁] at hL1
  have hL2 := hE2 _ _ τ₂ hx₁R hk₁K hτ₂T
  rw [hpos₂] at hL2
  have hV1 := (hvel _ _ τ₁ hx₀R hk₀K hτ₁T).1
  rw [hv₁] at hV1
  set p : Index := (p1Hat c.1, p1Hat c.2) with hp
  have hA : ‖(hitBase l w2 - hitBase d w1 - τ₂ • canonDir F d w1) p‖ ≤ ‖τ₂‖ / 100 :=
    (norm_le_pi_norm _ p).trans hL2
  have hB : ‖(hitBase d w1 - hitBase c w - τ₁ • canonDir F c w) p‖ ≤ ‖τ₁‖ / 100 :=
    (norm_le_pi_norm _ p).trans hL1
  have hC : ‖(s₁ • canonDir F d w1 - canonDir F c w) p‖ ≤ 1 / 100 :=
    (norm_le_pi_norm _ p).trans hV1
  have hfwd := S_4_2_hit_speed_v1.fwd_eq (hitBase c w p) (hitBase d w1 p) (hitBase l w2 p)
    (canonDir F c w p) (canonDir F d w1 p) s₁ τ₁ τ₂
    ((hitBase l w2 - hitBase d w1 - τ₂ • canonDir F d w1) p)
    ((hitBase d w1 - hitBase c w - τ₁ • canonDir F c w) p)
    ((s₁ • canonDir F d w1 - canonDir F c w) p) hs0
    (by rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [hp, S_4_2_hit_speed_v1.hitBase_hat])
  have hnorm := congrArg norm hfwd
  rw [norm_mul] at hnorm
  have htri : ‖hitBase l w2 p - (hitBase l w2 - hitBase d w1 - τ₂ • canonDir F d w1) p -
      (hitBase d w1 - hitBase c w - τ₁ • canonDir F c w) p -
      s₁⁻¹ * τ₂ * (s₁ • canonDir F d w1 - canonDir F c w) p‖ ≤
      ‖hitBase l w2 p‖ + ‖(hitBase l w2 - hitBase d w1 - τ₂ • canonDir F d w1) p‖ +
      ‖(hitBase d w1 - hitBase c w - τ₁ • canonDir F c w) p‖ +
      ‖s₁⁻¹‖ * ‖τ₂‖ * ‖(s₁ • canonDir F d w1 - canonDir F c w) p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  have hx2p : ‖hitBase l w2 p‖ < r := lt_of_le_of_lt (norm_le_pi_norm _ p) hw2x
  have hsinv : ‖s₁⁻¹‖ ≤ 6 := by
    rw [norm_inv]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 6) hs₁
    norm_num at h
    exact h
  have hprod : ‖s₁⁻¹‖ * ‖τ₂‖ * ‖(s₁ • canonDir F d w1 - canonDir F c w) p‖ ≤
      6 * ‖τ₂‖ * (1 / 100) :=
    mul_le_mul (mul_le_mul hsinv le_rfl (norm_nonneg _) (by norm_num)) hC (norm_nonneg _)
      (by positivity)
  have hk0p : 21 / 25 ≤ ‖canonDir F c w p‖ := by
    have := norm_sub_le (canonDir F c w p) (canonDir F c w p - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  have hτ3k : ‖τ₁ + s₁⁻¹ * τ₂‖ * (21 / 25) ≤ ‖τ₁ + s₁⁻¹ * τ₂‖ * ‖canonDir F c w p‖ :=
    mul_le_mul_of_nonneg_left hk0p (norm_nonneg _)
  have hτ3 : ‖τ₁ + s₁⁻¹ * τ₂‖ < Tm := by
    linarith [hnorm, htri, hx2p, hA, hB, hprod, hτ3k, hτ₁r, hτ₂r, h3r, hr]
  have hR := hFR' g γ ρ₀ R K T hg2 hflow hρ _ _ τ₁ s₁⁻¹ hx₀R hk₀K hτ₁T
    (by rw [hpos₁]; exact hx₁R) (by rw [hk1eq]; exact hk₁K) τ₂ hτ₂T (lt_of_lt_of_le hτ3 hTm)
  rw [hk1eq, hpos₁] at hR
  obtain ⟨hR1, hR2⟩ := hR
  have hdv : deriv (γ (hitBase c w) (canonDir F c w)) (τ₁ + s₁⁻¹ * τ₂) =
      (s₁ * s₂) • canonDir F l w2 := by
    have h := congrArg (fun v => s₁ • v) (hR2.symm.trans hv₂)
    simp only [smul_smul, mul_inv_cancel₀ hs0, one_smul] at h
    exact h
  exact ⟨hτ3, hR1.symm.trans hpos₂, hdv⟩

theorem S_4_2_hit_speed_v1 (hE : T_4_2_hit_estimates) (hU : T_4_2_hit_unique)
    (hFR : T_4_2_flow_reparam) (hI : T_4_2_hit_inverse) : T_4_2_hit_speed := by
  unfold T_4_2_hit_speed
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, -, hE3⟩ := hE' g F γ ρ₀ R K T hD
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  have hI' := hI
  unfold T_4_2_hit_inverse at hI'
  obtain ⟨hII, -, -⟩ := hI' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  -- the chosen velocity factor is a velocity factor of the hit
  have hspec : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), ∃ τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) τ := by
    intro i j w hw
    obtain ⟨-, s, τ, hhit, -⟩ := hφ i j w hw
    exact Classical.epsilon_spec (p := fun s : ℂ => ∃ τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ) ⟨s, τ, hhit⟩
  have part1 : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), hitSpeed F γ Tm e φ i j w ≠ 0 ∧
      ∃ τ : ℂ, canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) τ := by
    intro i j w hw
    have hw' := hw
    obtain ⟨hwU, -⟩ := hw'
    obtain ⟨hw1U, -⟩ := hφ i j w hw
    obtain ⟨τ, hhit⟩ := hspec i j w hw
    obtain ⟨-, hs, -, -⟩ := hE3 r Tm hrR hTm (e i) (e j) w (φ i j w) _ τ hwU hw1U hhit
    refine ⟨?_, τ, hhit⟩
    intro h
    rw [h, norm_zero] at hs
    norm_num at hs
  refine ⟨part1, ?_, ?_⟩
  · intro i w hw
    have hwO : w ∈ hitOverlap F γ Tm r (e i) (e i) := by
      rw [(hII i).1]
      exact hw
    obtain ⟨τ, hhit⟩ := hspec i i w hwO
    rw [(hII i).2 w hw] at hhit
    have hw' := hw
    obtain ⟨hwx, hw3, hw4⟩ := hw'
    have hy : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwx hrR
    obtain ⟨-, -, hk⟩ := hE1 (e i) w hy hw3 hw4
    have hD' := hD
    obtain ⟨-, -, -, -, -, -, hflow, -⟩ := hD'
    obtain ⟨-, hgeo⟩ := hflow
    obtain ⟨h0, hd0, -⟩ := hgeo _ _ hy hk
    have hhit1 : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e i) w 1 0 :=
      ⟨by rw [norm_zero]; linarith, h0, by rw [hd0, one_smul]⟩
    exact (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e i) w w w _ 1 τ 0 hw hw hw
      hhit hhit1).2.1
  · intro i j l w hw hw1
    have hw' := hw
    obtain ⟨hwU, -⟩ := hw'
    obtain ⟨hw1U, -⟩ := hφ i j w hw
    obtain ⟨hw2U, -⟩ := hφ j l (φ i j w) hw1
    obtain ⟨-, τ₁, hhit₁⟩ := part1 i j w hw
    obtain ⟨-, τ₂, hhit₂⟩ := part1 j l (φ i j w) hw1
    have hhit₃ := S_4_2_hit_speed_v1.comp_hit hE hFR g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
      (e i) (e j) (e l) w (φ i j w) (φ j l (φ i j w)) _ _ τ₁ τ₂ hwU hw1U hw2U hhit₁ hhit₂
    have hwO : w ∈ hitOverlap F γ Tm r (e i) (e l) := ⟨hwU, _, hw2U, _, _, hhit₃⟩
    obtain ⟨-, τ₃, hhit₄⟩ := part1 i l w hwO
    obtain ⟨hw3U, -⟩ := hφ i l w hwO
    exact (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e l) w (φ i l w) (φ j l (φ i j w)) _ _ τ₃ _
      hwU hw3U hw2U hhit₄ hhit₃).2.1

end ProjectiveTwistorEinsteinGerms.Cards
