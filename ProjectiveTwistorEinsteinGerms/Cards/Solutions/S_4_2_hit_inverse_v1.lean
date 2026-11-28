module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hit_inverse_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

/-- The time of the return hit: `‖s τ‖ ‖k₁^p‖ ≤ ‖x₀^p‖ + ‖τ‖ ‖v‖ + ‖u‖` from the componentwise
linear approximation `u = x₁^p - x₀^p - τ k₀^p` (`x₁^p = 0`) and the velocity error
`v = s k₁^p - k₀^p`. -/
theorem S_4_2_hit_inverse_v1.back_bound (x0p k0p k1p s τ u v : ℂ) (hu : u = 0 - x0p - τ * k0p)
    (hv : v = s * k1p - k0p) : ‖s * τ‖ * ‖k1p‖ ≤ ‖x0p‖ + ‖τ‖ * ‖v‖ + ‖u‖ := by
  have he : s * τ * k1p = τ * v - u - x0p := by
    rw [hu, hv]
    ring
  rw [← norm_mul, he]
  calc ‖τ * v - u - x0p‖ ≤ ‖τ * v - u‖ + ‖x0p‖ := norm_sub_le _ _
    _ ≤ ‖τ * v‖ + ‖u‖ + ‖x0p‖ := by gcongr; exact norm_sub_le _ _
    _ = ‖x0p‖ + ‖τ‖ * ‖v‖ + ‖u‖ := by rw [norm_mul]; ring

theorem S_4_2_hit_inverse_v1 (hE : T_4_2_hit_estimates) (hFR : T_4_2_flow_reparam) :
    T_4_2_hit_inverse := by
  unfold T_4_2_hit_inverse
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, hE2, hE3⟩ := hE' g F γ ρ₀ R K T hD
  have hFR' := hFR
  unfold T_4_2_flow_reparam at hFR'
  obtain ⟨-, -, -, -, hg, -, hflow, -, hρ, -, -, hvel, -⟩ := hD
  have hg2 : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 := fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩
  have hTmpos : 0 < Tm := by linarith
  -- the hit of a chart point on its own chart at time `0`
  have hself : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) c w 1 0 := by
    intro c w hw
    obtain ⟨hwx, hw3, hw4⟩ := hw
    have hxR : ‖hitBase c w‖ < R := lt_of_lt_of_le hwx hrR
    have hkK := (hE1 c w hxR hw3 hw4).2.2
    obtain ⟨h0, h1, -⟩ := hflow.2 _ _ hxR hkK
    refine ⟨?_, h0, ?_⟩
    · rw [norm_zero]
      exact hTmpos
    · rw [h1, one_smul]
  -- the return hit from the transition image
  have hback : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      φ i j w ∈ hitOverlap F γ Tm r (e j) (e i) ∧ φ j i (φ i j w) = w := by
    intro i j w hwO
    have hwO' := hwO
    obtain ⟨hwU, -⟩ := hwO'
    obtain ⟨hw1U, s₁, τ₁, hhit, -⟩ := hφ i j w hwO
    obtain ⟨hτ₁r, hs₁, -, -⟩ := hE3 r Tm hrR hTm (e i) (e j) w (φ i j w) s₁ τ₁ hwU hw1U hhit
    have hwU' := hwU
    obtain ⟨hwx, hw3, hw4⟩ := hwU'
    have hw1U' := hw1U
    obtain ⟨hw1x, hw13, hw14⟩ := hw1U'
    have hx₀R : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwx hrR
    have hx₁R : ‖hitBase (e j) (φ i j w)‖ < R := lt_of_lt_of_le hw1x hrR
    obtain ⟨-, -, hk₀K⟩ := hE1 _ w hx₀R hw3 hw4
    obtain ⟨-, hk₁p, hk₁K⟩ := hE1 _ (φ i j w) hx₁R hw13 hw14
    obtain ⟨hτ₁, hpos, hv1⟩ := hhit
    have hτ₁T : ‖τ₁‖ < T := lt_of_lt_of_le hτ₁ hTm
    have hs0 : s₁ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs₁
      norm_num at hs₁
    have hk1eq : s₁⁻¹ • deriv (γ (hitBase (e i) w) (canonDir F (e i) w)) τ₁ =
        canonDir F (e j) (φ i j w) := by
      rw [hv1, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    -- the return time
    have hlin := hE2 _ _ τ₁ hx₀R hk₀K hτ₁T
    rw [hpos] at hlin
    have hvel1 := (hvel _ _ τ₁ hx₀R hk₀K hτ₁T).1
    rw [hv1] at hvel1
    set p : Index := (p1Hat (e j).1, p1Hat (e j).2) with hp
    have hu : ‖(hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p‖ ≤
        ‖τ₁‖ / 100 := (norm_le_pi_norm _ p).trans hlin
    have hv : ‖(s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ ≤ 1 / 100 :=
      (norm_le_pi_norm _ p).trans hvel1
    have hbb := S_4_2_hit_inverse_v1.back_bound (hitBase (e i) w p) (canonDir F (e i) w p)
      (canonDir F (e j) (φ i j w) p) s₁ τ₁
      ((hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p)
      ((s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p)
      (by
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp,
          S_4_2_hit_inverse_v1.hitBase_hat])
      (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    have hx0p : ‖hitBase (e i) w p‖ < r := lt_of_le_of_lt (norm_le_pi_norm _ p) hwx
    have hk1p : 21 / 25 ≤ ‖canonDir F (e j) (φ i j w) p‖ := by
      have := norm_sub_le (canonDir F (e j) (φ i j w) p) (canonDir F (e j) (φ i j w) p - 1)
      rw [sub_sub_cancel, norm_one] at this
      linarith
    have htv : ‖τ₁‖ * ‖(s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ ≤
        ‖τ₁‖ * (1 / 100) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    have hst : ‖s₁ * τ₁‖ * (21 / 25) ≤ ‖s₁ * τ₁‖ * ‖canonDir F (e j) (φ i j w) p‖ :=
      mul_le_mul_of_nonneg_left hk1p (norm_nonneg _)
    have hsτ : ‖s₁ * τ₁‖ < Tm := by
      linarith [hbb, hx0p, htv, hu, hst, hτ₁r, h3r, norm_nonneg τ₁]
    have hsτ' : ‖-(s₁ * τ₁)‖ < Tm := by rwa [norm_neg]
    have ht0 : τ₁ + s₁⁻¹ * -(s₁ * τ₁) = 0 := by
      rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul, add_neg_cancel]
    have hR := hFR' g γ ρ₀ R K T hg2 hflow hρ _ _ τ₁ s₁⁻¹ hx₀R hk₀K hτ₁T
      (by rw [hpos]; exact hx₁R) (by rw [hk1eq]; exact hk₁K) (-(s₁ * τ₁))
      (lt_of_lt_of_le hsτ' hTm) (by rw [ht0, norm_zero]; linarith)
    rw [hk1eq, hpos, ht0] at hR
    obtain ⟨hR1, hR2⟩ := hR
    obtain ⟨hγ0, hγ0', -⟩ := hflow.2 _ _ hx₀R hk₀K
    have hret : canonHitAt F γ Tm (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w)) (e i)
        w s₁⁻¹ (-(s₁ * τ₁)) := by
      refine ⟨hsτ', ?_, ?_⟩
      · rw [hR1, hγ0]
      · rw [hR2, hγ0']
    have hmem : φ i j w ∈ hitOverlap F γ Tm r (e j) (e i) :=
      ⟨hw1U, w, hwU, s₁⁻¹, -(s₁ * τ₁), hret⟩
    obtain ⟨-, _, _, -, huniq⟩ := hφ j i (φ i j w) hmem
    exact ⟨hmem, ((huniq w s₁⁻¹ (-(s₁ * τ₁)) hwU hret).1).symm⟩
  refine ⟨?_, fun i j w hw => (hback i j w hw).1, fun i j w hw => (hback i j w hw).2⟩
  intro i
  have hO : hitOverlap F γ Tm r (e i) (e i) = canonChart r (e i) := by
    ext w
    constructor
    · intro hw
      exact hw.1
    · intro hw
      exact ⟨hw, w, hw, 1, 0, hself (e i) w hw⟩
  refine ⟨hO, fun w hw => ?_⟩
  have hwO : w ∈ hitOverlap F γ Tm r (e i) (e i) := by rw [hO]; exact hw
  obtain ⟨-, _, _, -, huniq⟩ := hφ i i w hwO
  exact ((huniq w 1 0 hw (hself (e i) w hw)).1).symm

end ProjectiveTwistorEinsteinGerms.Cards
