module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

theorem S_4_2_hit_estimates_v1.spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

/-- A matrix entrywise `ε`-close to the identity moves vectors by at most `4 ε ‖v‖`. -/
theorem S_4_2_hit_estimates_v1.matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε) :
    ‖M.mulVec v - v‖ ≤ 4 * ε * ‖v‖ := by
  have he : M.mulVec v - v = (M - 1).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  calc ‖(M - 1).mulVec v m‖ = ‖∑ b, (M - 1) m b * v b‖ := rfl
    _ ≤ ∑ b, ‖(M - 1) m b * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, ε * ‖v‖ := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul]
        exact mul_le_mul (h m b) (norm_le_pi_norm v b) (norm_nonneg _) hε
    _ = 4 * ε * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem S_4_2_hit_estimates_v1.spin_norm (a : Bool) (ζ : ℂ) (s : SpinIndex) (B : ℝ)
    (hB : 1 ≤ B) (hζ : ‖ζ‖ ≤ B) : ‖p1Spinor a ζ s‖ ≤ B := by
  unfold p1Spinor
  split_ifs
  · rw [norm_one]
    exact hB
  · exact hζ

theorem S_4_2_hit_estimates_v1.nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ)
    (hB : 1 ≤ B) (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (S_4_2_hit_estimates_v1.spin_norm _ _ _ B hB h1)
    (S_4_2_hit_estimates_v1.spin_norm _ _ _ B hB h2) (norm_nonneg _) (by linarith)

theorem S_4_2_hit_estimates_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  rw [show nullDir c z (p1Hat c.1, p1Hat c.2) =
    p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
    S_4_2_hit_estimates_v1.spin_hat, S_4_2_hit_estimates_v1.spin_hat, mul_one]

/-- `‖a‖ ≥ 1 - ‖a - 1‖`. -/
theorem S_4_2_hit_estimates_v1.norm_ge (a : ℂ) (ε : ℝ) (h : ‖a - 1‖ ≤ ε) : 1 - ε ≤ ‖a‖ := by
  have := norm_sub_le a (a - 1)
  rw [sub_sub_cancel, norm_one] at this
  linarith

theorem S_4_2_hit_estimates_v1 : T_4_2_hit_estimates := by
  unfold T_4_2_hit_estimates
  intro g F γ ρ₀ R K T hD
  obtain ⟨hR, hRT, -, -, -, -, hflow, hKd, -, hγa, hFc, hvel, -⟩ := hD
  have hT : 0 < T := by linarith
  -- (i) chart directions
  have part1 : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < R → ‖w 3‖ < 2 →
      ‖w 4‖ < 2 →
      ‖canonDir F c w‖ ≤ 104 / 25 ∧ ‖canonDir F c w (p1Hat c.1, p1Hat c.2) - 1‖ ≤ 4 / 25 ∧
      ‖canonDir F c w‖ < K := by
    intro c w hx h3 h4
    have hcd : canonDir F c w = (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
    have hn : ‖nullDir c (w 3, w 4)‖ ≤ 2 * 2 :=
      S_4_2_hit_estimates_v1.nullDir_norm c (w 3, w 4) 2 (by norm_num) h3.le h4.le
    have hkn : ‖canonDir F c w - nullDir c (w 3, w 4)‖ ≤ 4 / 25 := by
      rw [hcd]
      calc ‖(F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) - nullDir c (w 3, w 4)‖
          ≤ 4 * (1 / 100) * ‖nullDir c (w 3, w 4)‖ :=
            S_4_2_hit_estimates_v1.matvec_close _ _ _ (by norm_num)
              (fun a b => (hFc _ hx a b).1)
        _ ≤ 4 * (1 / 100) * (2 * 2) := by gcongr
        _ = 4 / 25 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · calc ‖canonDir F c w‖ = ‖(canonDir F c w - nullDir c (w 3, w 4)) + nullDir c (w 3, w 4)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖canonDir F c w - nullDir c (w 3, w 4)‖ + ‖nullDir c (w 3, w 4)‖ := norm_add_le _ _
        _ ≤ 4 / 25 + 2 * 2 := add_le_add hkn hn
        _ = 104 / 25 := by norm_num
    · have h1 := (norm_le_pi_norm (canonDir F c w - nullDir c (w 3, w 4))
        (p1Hat c.1, p1Hat c.2)).trans hkn
      rwa [Pi.sub_apply, S_4_2_hit_estimates_v1.nullDir_hat] at h1
    · rw [hcd]
      exact hKd c (hitBase c w) (w 3, w 4) hx h3 h4
  -- (ii) linear approximation
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      HasDerivAt (γ x k) (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x, k, t)
        ((0 : Point), (0 : Point), (1 : ℂ))) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, ht⟩
    exact (hγa _ hm).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t)))
  have part2 : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖γ x k t - x - t • k‖ ≤ ‖t‖ / 100 := by
    intro x k t hx hk ht
    have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; exact hT
    have hγ0 : γ x k 0 = x := (hflow.2 x k hx hk).1
    have hd : ∀ s ∈ ball (0 : ℂ) T,
        HasDerivAt (fun u => γ x k u - x - u • k) (deriv (γ x k) s - k) s := by
      intro s hs
      have h1 : HasDerivAt (γ x k) (deriv (γ x k) s) s :=
        (hflowd x k s hx hk (mem_ball_zero_iff.mp hs)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun u => γ x k u - x - u • k)
          (deriv (γ x k) s - 0 - (1 : ℂ) • k) s :=
        (h1.sub (hasDerivAt_const s x)).sub ((hasDerivAt_id' s).smul_const k)
      rwa [sub_zero, one_smul] at h2
    have hb : ∀ s ∈ ball (0 : ℂ) T, ‖deriv (fun u => γ x k u - x - u • k) s‖ ≤ 1 / 100 := by
      intro s hs
      rw [(hd s hs).deriv]
      exact (hvel x k s hx hk (mem_ball_zero_iff.mp hs)).1
    have hmv := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hd s hs).differentiableAt) hb (mem_ball_zero_iff.mpr hT0)
      (mem_ball_zero_iff.mpr ht)
    simp only [hγ0, sub_self, zero_smul, sub_zero] at hmv
    linarith
  refine ⟨part1, part2, ?_⟩
  -- (iii) hits
  intro r Tm hrR hTm c d w w' s τ hw hw' hhit
  obtain ⟨hτ, hpos, hvelo⟩ := hhit
  obtain ⟨hx, h3, h4⟩ := hw
  obtain ⟨hx', h3', h4'⟩ := hw'
  have hxR : ‖hitBase c w‖ < R := lt_of_lt_of_le hx hrR
  have hxR' : ‖hitBase d w'‖ < R := lt_of_lt_of_le hx' hrR
  obtain ⟨-, hk2, hkK⟩ := part1 c w hxR h3 h4
  obtain ⟨hk1', hk2', -⟩ := part1 d w' hxR' h3' h4'
  have hτT : ‖τ‖ < T := lt_of_lt_of_le hτ hTm
  -- the time
  have hlin := part2 _ _ τ hxR hkK hτT
  rw [hpos] at hlin
  have hkp : 21 / 25 ≤ ‖canonDir F c w (p1Hat c.1, p1Hat c.2)‖ := by
    have := S_4_2_hit_estimates_v1.norm_ge _ _ hk2
    linarith
  have hx0 : hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by simp [hitBase]
  have hlinp : ‖hitBase d w' (p1Hat c.1, p1Hat c.2) -
      τ * canonDir F c w (p1Hat c.1, p1Hat c.2)‖ ≤ ‖τ‖ / 100 := by
    have h1 := (norm_le_pi_norm (hitBase d w' - hitBase c w - τ • canonDir F c w)
      (p1Hat c.1, p1Hat c.2)).trans hlin
    rwa [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0, sub_zero] at h1
  have hyp : ‖hitBase d w' (p1Hat c.1, p1Hat c.2)‖ < r :=
    lt_of_le_of_lt (norm_le_pi_norm _ _) hx'
  have hτk : ‖τ‖ * (21 / 25) ≤ ‖τ * canonDir F c w (p1Hat c.1, p1Hat c.2)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hkp (norm_nonneg _)
  have htri : ‖τ * canonDir F c w (p1Hat c.1, p1Hat c.2)‖ ≤
      ‖hitBase d w' (p1Hat c.1, p1Hat c.2)‖ + ‖hitBase d w' (p1Hat c.1, p1Hat c.2) -
        τ * canonDir F c w (p1Hat c.1, p1Hat c.2)‖ := by
    have := norm_sub_le (hitBase d w' (p1Hat c.1, p1Hat c.2))
      (hitBase d w' (p1Hat c.1, p1Hat c.2) - τ * canonDir F c w (p1Hat c.1, p1Hat c.2))
    rwa [sub_sub_cancel] at this
  have hτr : ‖τ‖ < 5 / 4 * r := by linarith [norm_nonneg τ, hτk, htri, hyp, hlinp]
  -- the velocity factor
  have hdv := (hvel _ _ τ hxR hkK hτT).1
  rw [hvelo] at hdv
  have hkn : 21 / 25 ≤ ‖canonDir F c w‖ := hkp.trans (norm_le_pi_norm _ _)
  have hlow : ‖canonDir F c w‖ ≤ ‖s • canonDir F d w'‖ + 1 / 100 := by
    have := norm_sub_le (s • canonDir F d w') (s • canonDir F d w' - canonDir F c w)
    rw [sub_sub_cancel] at this
    linarith
  have hup : ‖s • canonDir F d w'‖ ≤ 104 / 25 + 1 / 100 := by
    have := norm_add_le (s • canonDir F d w' - canonDir F c w) (canonDir F c w)
    rw [sub_add_cancel] at this
    have hk1 := (part1 c w hxR h3 h4).1
    linarith
  rw [norm_smul] at hlow hup
  have hkp' : 21 / 25 ≤ ‖canonDir F d w' (p1Hat d.1, p1Hat d.2)‖ := by
    have := S_4_2_hit_estimates_v1.norm_ge _ _ hk2'
    linarith
  have hkn' : 21 / 25 ≤ ‖canonDir F d w'‖ := hkp'.trans (norm_le_pi_norm _ _)
  have hs1 : ‖s‖ * ‖canonDir F d w'‖ ≤ ‖s‖ * (104 / 25) :=
    mul_le_mul_of_nonneg_left hk1' (norm_nonneg s)
  have hs2 : ‖s‖ * (21 / 25) ≤ ‖s‖ * ‖canonDir F d w'‖ :=
    mul_le_mul_of_nonneg_left hkn' (norm_nonneg s)
  have hs6 : 1 / 6 ≤ ‖s‖ := by linarith [hlow, hkn, hs1]
  have hs5 : ‖s‖ ≤ 5 := by linarith [hup, hs2]
  -- the distinguished component of the target chart
  have hdp : ‖s * canonDir F d w' (p1Hat d.1, p1Hat d.2) -
      canonDir F c w (p1Hat d.1, p1Hat d.2)‖ ≤ 1 / 100 := by
    have h1 := (norm_le_pi_norm (s • canonDir F d w' - canonDir F c w)
      (p1Hat d.1, p1Hat d.2)).trans hdv
    rwa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hsp : 1 / 6 * (21 / 25) ≤ ‖s * canonDir F d w' (p1Hat d.1, p1Hat d.2)‖ := by
    rw [norm_mul]
    exact mul_le_mul hs6 hkp' (by norm_num) (norm_nonneg _)
  have htri2 := norm_add_le (s * canonDir F d w' (p1Hat d.1, p1Hat d.2) -
    canonDir F c w (p1Hat d.1, p1Hat d.2)) (canonDir F c w (p1Hat d.1, p1Hat d.2))
  rw [sub_add_cancel] at htri2
  refine ⟨hτr, hs6, hs5, ?_⟩
  linarith [hdp, hsp, htri2]

end ProjectiveTwistorEinsteinGerms.Cards
