module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

theorem S_4_2_sky_branch_estimates_v1.matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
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

theorem S_4_2_sky_branch_estimates_v1.nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ)
    (hB : 1 ≤ B) (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  have hs : ∀ (a : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ B → ‖p1Spinor a ζ s‖ ≤ B := by
    intro a ζ s hζ
    unfold p1Spinor
    split_ifs
    · rw [norm_one]
      exact hB
    · exact hζ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (hs _ _ _ h1) (hs _ _ _ h2) (norm_nonneg _) (by linarith)

theorem S_4_2_sky_branch_estimates_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

theorem S_4_2_sky_branch_estimates_v1.det_ne (A M : Matrix Index Index ℂ)
    (h : Aᵀ * M * A = metric) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_sky_branch_estimates_v1 (hE : T_4_2_hit_estimates) :
    T_4_2_sky_branch_estimates := by
  unfold T_4_2_sky_branch_estimates
  intro g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c z hx hz1 hz2
  have hE2 := (hE g F γ ρ₀ R K T hD).2.1
  have hD' := hD
  obtain ⟨-, -, -, -, -, hF, -, hdirK, -, -, hFc, hvel, -⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  set k := (F x).mulVec (nullDir c z) with hkdef
  have hn : ‖nullDir c z‖ ≤ 5 / 4 * (5 / 4) :=
    S_4_2_sky_branch_estimates_v1.nullDir_norm c z (5 / 4) (by norm_num) hz1.le hz2.le
  have hkn : ‖k - nullDir c z‖ ≤ 1 / 16 := by
    calc ‖k - nullDir c z‖ ≤ 4 * (1 / 100) * ‖nullDir c z‖ :=
          S_4_2_sky_branch_estimates_v1.matvec_close _ _ _ (by norm_num)
            (fun a b => (hFc x hxR a b).1)
      _ ≤ 4 * (1 / 100) * (5 / 4 * (5 / 4)) := by gcongr
      _ = 1 / 16 := by norm_num
  have hk : ‖k‖ ≤ 13 / 8 := by
    calc ‖k‖ = ‖(k - nullDir c z) + nullDir c z‖ := by rw [sub_add_cancel]
      _ ≤ ‖k - nullDir c z‖ + ‖nullDir c z‖ := norm_add_le _ _
      _ ≤ 1 / 16 + 5 / 4 * (5 / 4) := add_le_add hkn hn
      _ = 13 / 8 := by norm_num
  have hkp1 : ‖k (p1Hat c.1, p1Hat c.2) - 1‖ ≤ 1 / 16 := by
    have h1 : ‖(k - nullDir c z) (p1Hat c.1, p1Hat c.2)‖ ≤ 1 / 16 :=
      (norm_le_pi_norm _ _).trans hkn
    rwa [Pi.sub_apply, S_4_2_sky_branch_estimates_v1.nullDir_hat] at h1
  have hkp : 15 / 16 ≤ ‖k (p1Hat c.1, p1Hat c.2)‖ := by
    have h2 := norm_sub_le (k (p1Hat c.1, p1Hat c.2)) (k (p1Hat c.1, p1Hat c.2) - 1)
    rw [sub_sub_cancel, norm_one] at h2
    linarith
  have hKk : ‖k‖ < K := hdirK c x z hxR (by linarith) (by linarith)
  refine ⟨hk, hKk, hkp, fun w s τ hws => ?_⟩
  obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hws
  obtain ⟨hwx, hw3, hw4⟩ := hwC
  have hτT' : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
  have he := hE2 x k τ hxR hKk hτT'
  -- the hit time
  have hτb : ‖τ‖ ≤ 32 / 15 * ‖x‖ := by
    have h1 : ‖(γ x k τ - x - τ • k) (p1Hat c.1, p1Hat c.2)‖ ≤ ‖τ‖ / 100 :=
      (norm_le_pi_norm _ _).trans he
    have h0 : γ x k τ (p1Hat c.1, p1Hat c.2) = 0 := by
      rw [hγτ]
      simp [hitBase]
    rw [Pi.sub_apply, Pi.sub_apply, h0, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ‖τ * k (p1Hat c.1, p1Hat c.2)‖ ≤ ‖τ‖ / 100 + ‖x‖ := by
      have h3 : τ * k (p1Hat c.1, p1Hat c.2) =
          -(0 - x (p1Hat c.1, p1Hat c.2) - τ * k (p1Hat c.1, p1Hat c.2)) -
            x (p1Hat c.1, p1Hat c.2) := by ring
      rw [h3]
      calc _ ≤ ‖-(0 - x (p1Hat c.1, p1Hat c.2) - τ * k (p1Hat c.1, p1Hat c.2))‖ +
            ‖x (p1Hat c.1, p1Hat c.2)‖ := norm_sub_le _ _
        _ ≤ ‖τ‖ / 100 + ‖x‖ := by
            rw [norm_neg]
            exact add_le_add h1 (norm_le_pi_norm x _)
    rw [norm_mul] at h2
    have h4 : ‖τ‖ * (15 / 16) ≤ ‖τ‖ * ‖k (p1Hat c.1, p1Hat c.2)‖ :=
      mul_le_mul_of_nonneg_left hkp (norm_nonneg _)
    nlinarith [norm_nonneg τ, norm_nonneg x]
  -- the hit point
  have hyb : ‖hitBase c w‖ ≤ 9 / 2 * ‖x‖ := by
    rw [← hγτ]
    have h1 : ‖τ • k‖ ≤ 32 / 15 * ‖x‖ * (13 / 8) := by
      rw [norm_smul]
      exact mul_le_mul hτb hk (norm_nonneg _) (by positivity)
    calc ‖γ x k τ‖ = ‖(γ x k τ - x - τ • k) + x + τ • k‖ := by abel_nf
      _ ≤ ‖γ x k τ - x - τ • k‖ + ‖x‖ + ‖τ • k‖ := norm_add₃_le
      _ ≤ ‖τ‖ / 100 + ‖x‖ + 32 / 15 * ‖x‖ * (13 / 8) := by gcongr
      _ ≤ 9 / 2 * ‖x‖ := by nlinarith [norm_nonneg x]
  -- the velocity factor
  have hyR : ‖hitBase c w‖ < R := by linarith
  have hFy := hF.2 (hitBase c w) (mem_ball_zero_iff.mpr hyR)
  have hdetF : (F (hitBase c w)).det ≠ 0 :=
    S_4_2_sky_branch_estimates_v1.det_ne _ _ hFy.2.1
  have hvel1 := (hvel x k τ hxR hKk hτT').1
  have hV : ‖deriv (γ x k) τ‖ ≤ 13 / 8 + 1 / 100 := by
    calc ‖deriv (γ x k) τ‖ = ‖(deriv (γ x k) τ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖deriv (γ x k) τ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 1 / 100 + 13 / 8 := add_le_add hvel1 hk
      _ = 13 / 8 + 1 / 100 := by ring
  set vv := ((F (hitBase c w))⁻¹).mulVec (deriv (γ x k) τ) with hvvdef
  have hvvs : vv = s • nullDir c (hitDir w) := by
    rw [hvvdef, hdτ]
    unfold canonDir
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetF), Matrix.one_mulVec]
  have hvp : vv (p1Hat c.1, p1Hat c.2) = s := by
    rw [hvvs, Pi.smul_apply, S_4_2_sky_branch_estimates_v1.nullDir_hat, smul_eq_mul, mul_one]
  have hvc : ‖vv - deriv (γ x k) τ‖ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by
    calc ‖vv - deriv (γ x k) τ‖ ≤ 4 * (1 / 100) * ‖deriv (γ x k) τ‖ :=
          S_4_2_sky_branch_estimates_v1.matvec_close _ _ _ (by norm_num)
            (fun a b => (hFc _ hyR a b).2)
      _ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by gcongr
  have hs1 : ‖s - 1‖ ≤ 3 / 20 := by
    have h1 : ‖(vv - deriv (γ x k) τ) (p1Hat c.1, p1Hat c.2)‖ ≤
        4 * (1 / 100) * (13 / 8 + 1 / 100) := (norm_le_pi_norm _ _).trans hvc
    have h2 : ‖(deriv (γ x k) τ - k) (p1Hat c.1, p1Hat c.2)‖ ≤ 1 / 100 :=
      (norm_le_pi_norm _ _).trans hvel1
    rw [Pi.sub_apply, hvp] at h1
    rw [Pi.sub_apply] at h2
    have h3 : s - 1 = (s - deriv (γ x k) τ (p1Hat c.1, p1Hat c.2)) +
        (deriv (γ x k) τ (p1Hat c.1, p1Hat c.2) - k (p1Hat c.1, p1Hat c.2)) +
        (k (p1Hat c.1, p1Hat c.2) - 1) := by ring
    rw [h3]
    calc _ ≤ ‖s - deriv (γ x k) τ (p1Hat c.1, p1Hat c.2)‖ +
          ‖deriv (γ x k) τ (p1Hat c.1, p1Hat c.2) - k (p1Hat c.1, p1Hat c.2)‖ +
          ‖k (p1Hat c.1, p1Hat c.2) - 1‖ := norm_add₃_le
      _ ≤ 3 / 20 := by linarith
  have hsl : 17 / 20 ≤ ‖s‖ := by
    have h2 := norm_sub_le s (s - 1)
    rw [sub_sub_cancel, norm_one] at h2
    linarith
  have hsu : ‖s‖ ≤ 23 / 20 := by
    have h2 := norm_add_le (s - 1) 1
    rw [sub_add_cancel, norm_one] at h2
    linarith
  refine ⟨hτb, hyb, hsl, hsu, ?_⟩
  have hspos : 0 < ‖s‖ := by linarith
  have hcd : canonDir F c w = s⁻¹ • deriv (γ x k) τ := by
    rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  rw [hcd, norm_smul, norm_inv, inv_mul_le_iff₀ hspos]
  nlinarith

end ProjectiveTwistorEinsteinGerms.Cards
