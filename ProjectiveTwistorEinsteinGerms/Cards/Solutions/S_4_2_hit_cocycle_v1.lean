module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hit_cocycle_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

/-- The composed hit time `τ₃ = τ₁ + s⁻¹ τ₂` read in the distinguished component of the first
chart (`x₀^p = 0`): `τ₃ k₀^p = x₂^p - A - B - s⁻¹ τ₂ C`, with the linear approximation errors
`A`, `B` of the two segments and the velocity error `C`. -/
theorem S_4_2_hit_cocycle_v1.fwd_eq (x0p x1p x2p k0p k1p s τ₁ τ₂ A B C : ℂ) (hs : s ≠ 0)
    (hA : A = x2p - x1p - τ₂ * k1p) (hB : B = x1p - x0p - τ₁ * k0p) (hC : C = s * k1p - k0p)
    (hx0 : x0p = 0) : (τ₁ + s⁻¹ * τ₂) * k0p = x2p - A - B - s⁻¹ * τ₂ * C := by
  rw [hA, hB, hC, hx0]
  have h : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  linear_combination (τ₂ * k1p) * h

theorem S_4_2_hit_cocycle_v1 (hE : T_4_2_hit_estimates) (hFR : T_4_2_flow_reparam) :
    T_4_2_hit_cocycle := by
  unfold T_4_2_hit_cocycle
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j l w hwO hw1O
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, hE2, hE3⟩ := hE' g F γ ρ₀ R K T hD
  have hFR' := hFR
  unfold T_4_2_flow_reparam at hFR'
  obtain ⟨-, -, -, -, hg, -, hflow, -, hρ, -, -, hvel, -⟩ := hD
  have hg2 : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0 := fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩
  have hwO' := hwO
  obtain ⟨hwU, -⟩ := hwO'
  obtain ⟨hw1U, s₁, τ₁, hhit₁, -⟩ := hφ i j w hwO
  obtain ⟨hw2U, s₂, τ₂, hhit₂, -⟩ := hφ j l (φ i j w) hw1O
  obtain ⟨hτ₁r, hs₁, -, -⟩ := hE3 r Tm hrR hTm (e i) (e j) w (φ i j w) s₁ τ₁ hwU hw1U hhit₁
  obtain ⟨hτ₂r, -, -, -⟩ :=
    hE3 r Tm hrR hTm (e j) (e l) (φ i j w) (φ j l (φ i j w)) s₂ τ₂ hw1U hw2U hhit₂
  have hwU' := hwU
  obtain ⟨hwx, hw3, hw4⟩ := hwU'
  have hw1U' := hw1U
  obtain ⟨hw1x, hw13, hw14⟩ := hw1U'
  have hw2U' := hw2U
  obtain ⟨hw2x, -, -⟩ := hw2U'
  have hx₀R : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwx hrR
  have hx₁R : ‖hitBase (e j) (φ i j w)‖ < R := lt_of_lt_of_le hw1x hrR
  obtain ⟨-, hk₀p, hk₀K⟩ := hE1 _ w hx₀R hw3 hw4
  obtain ⟨-, -, hk₁K⟩ := hE1 _ (φ i j w) hx₁R hw13 hw14
  obtain ⟨hτ₁, hpos₁, hv₁⟩ := hhit₁
  obtain ⟨hτ₂, hpos₂, hv₂⟩ := hhit₂
  have hτ₁T : ‖τ₁‖ < T := lt_of_lt_of_le hτ₁ hTm
  have hτ₂T : ‖τ₂‖ < T := lt_of_lt_of_le hτ₂ hTm
  have hs0 : s₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs₁
    norm_num at hs₁
  have hk1eq : s₁⁻¹ • deriv (γ (hitBase (e i) w) (canonDir F (e i) w)) τ₁ =
      canonDir F (e j) (φ i j w) := by
    rw [hv₁, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  -- the composed time
  have hL1 := hE2 _ _ τ₁ hx₀R hk₀K hτ₁T
  rw [hpos₁] at hL1
  have hL2 := hE2 _ _ τ₂ hx₁R hk₁K hτ₂T
  rw [hpos₂] at hL2
  have hV1 := (hvel _ _ τ₁ hx₀R hk₀K hτ₁T).1
  rw [hv₁] at hV1
  set p : Index := (p1Hat (e i).1, p1Hat (e i).2) with hp
  have hA : ‖(hitBase (e l) (φ j l (φ i j w)) - hitBase (e j) (φ i j w) -
      τ₂ • canonDir F (e j) (φ i j w)) p‖ ≤ ‖τ₂‖ / 100 := (norm_le_pi_norm _ p).trans hL2
  have hB : ‖(hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p‖ ≤
      ‖τ₁‖ / 100 := (norm_le_pi_norm _ p).trans hL1
  have hC : ‖(s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ ≤ 1 / 100 :=
    (norm_le_pi_norm _ p).trans hV1
  have hfwd := S_4_2_hit_cocycle_v1.fwd_eq (hitBase (e i) w p) (hitBase (e j) (φ i j w) p)
    (hitBase (e l) (φ j l (φ i j w)) p) (canonDir F (e i) w p) (canonDir F (e j) (φ i j w) p)
    s₁ τ₁ τ₂
    ((hitBase (e l) (φ j l (φ i j w)) - hitBase (e j) (φ i j w) -
      τ₂ • canonDir F (e j) (φ i j w)) p)
    ((hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p)
    ((s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p) hs0
    (by rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by rw [hp, S_4_2_hit_cocycle_v1.hitBase_hat])
  have hnorm := congrArg norm hfwd
  rw [norm_mul] at hnorm
  have htri : ‖hitBase (e l) (φ j l (φ i j w)) p -
      (hitBase (e l) (φ j l (φ i j w)) - hitBase (e j) (φ i j w) -
        τ₂ • canonDir F (e j) (φ i j w)) p -
      (hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p -
      s₁⁻¹ * τ₂ * (s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ ≤
      ‖hitBase (e l) (φ j l (φ i j w)) p‖ +
      ‖(hitBase (e l) (φ j l (φ i j w)) - hitBase (e j) (φ i j w) -
        τ₂ • canonDir F (e j) (φ i j w)) p‖ +
      ‖(hitBase (e j) (φ i j w) - hitBase (e i) w - τ₁ • canonDir F (e i) w) p‖ +
      ‖s₁⁻¹‖ * ‖τ₂‖ * ‖(s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  have hx2p : ‖hitBase (e l) (φ j l (φ i j w)) p‖ < r :=
    lt_of_le_of_lt (norm_le_pi_norm _ p) hw2x
  have hsinv : ‖s₁⁻¹‖ ≤ 6 := by
    rw [norm_inv]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 6) hs₁
    norm_num at h
    exact h
  have hprod : ‖s₁⁻¹‖ * ‖τ₂‖ * ‖(s₁ • canonDir F (e j) (φ i j w) - canonDir F (e i) w) p‖ ≤
      6 * ‖τ₂‖ * (1 / 100) :=
    mul_le_mul (mul_le_mul hsinv le_rfl (norm_nonneg _) (by norm_num)) hC (norm_nonneg _)
      (by positivity)
  have hk0p : 21 / 25 ≤ ‖canonDir F (e i) w p‖ := by
    have := norm_sub_le (canonDir F (e i) w p) (canonDir F (e i) w p - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  have hτ3k : ‖τ₁ + s₁⁻¹ * τ₂‖ * (21 / 25) ≤ ‖τ₁ + s₁⁻¹ * τ₂‖ * ‖canonDir F (e i) w p‖ :=
    mul_le_mul_of_nonneg_left hk0p (norm_nonneg _)
  have hτ3 : ‖τ₁ + s₁⁻¹ * τ₂‖ < Tm := by
    linarith [hnorm, htri, hx2p, hA, hB, hprod, hτ3k, hτ₁r, hτ₂r, h3r, hr]
  -- the same geodesic
  have hR := hFR' g γ ρ₀ R K T hg2 hflow hρ _ _ τ₁ s₁⁻¹ hx₀R hk₀K hτ₁T
    (by rw [hpos₁]; exact hx₁R) (by rw [hk1eq]; exact hk₁K) τ₂ hτ₂T (lt_of_lt_of_le hτ3 hTm)
  rw [hk1eq, hpos₁] at hR
  obtain ⟨hR1, hR2⟩ := hR
  have hdv : deriv (γ (hitBase (e i) w) (canonDir F (e i) w)) (τ₁ + s₁⁻¹ * τ₂) =
      (s₁ * s₂) • canonDir F (e l) (φ j l (φ i j w)) := by
    have h := congrArg (fun v => s₁ • v) (hR2.symm.trans hv₂)
    simp only [smul_smul, mul_inv_cancel₀ hs0, one_smul] at h
    exact h
  have hhit₃ : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e l)
      (φ j l (φ i j w)) (s₁ * s₂) (τ₁ + s₁⁻¹ * τ₂) :=
    ⟨hτ3, hR1.symm.trans hpos₂, hdv⟩
  have hwO3 : w ∈ hitOverlap F γ Tm r (e i) (e l) :=
    ⟨hwU, φ j l (φ i j w), hw2U, s₁ * s₂, τ₁ + s₁⁻¹ * τ₂, hhit₃⟩
  obtain ⟨-, _, _, -, huniq⟩ := hφ i l w hwO3
  exact ⟨hwO3, (huniq _ _ _ hw2U hhit₃).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
