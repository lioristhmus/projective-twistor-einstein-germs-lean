module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_chart_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

theorem S_4_2_chart_hit_v1.hat_or_other (a : Bool) (s : SpinIndex) :
    s = p1Hat a ∨ s = p1Other a := by
  cases a <;> fin_cases s <;> simp [p1Hat, p1Other]

theorem S_4_2_chart_hit_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

theorem S_4_2_chart_hit_v1.spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

theorem S_4_2_chart_hit_v1.spin_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  simp [p1Spinor, S_4_2_chart_hit_v1.other_ne_hat a]

/-- A matrix entrywise `ε`-close to the identity moves vectors by at most `4 ε ‖v‖`. -/
theorem S_4_2_chart_hit_v1.matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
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

theorem S_4_2_chart_hit_v1.spin_norm (a : Bool) (ζ : ℂ) (s : SpinIndex) (B : ℝ) (hB : 1 ≤ B)
    (hζ : ‖ζ‖ ≤ B) : ‖p1Spinor a ζ s‖ ≤ B := by
  unfold p1Spinor
  split_ifs
  · rw [norm_one]
    exact hB
  · exact hζ

theorem S_4_2_chart_hit_v1.nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ) (hB : 1 ≤ B)
    (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (S_4_2_chart_hit_v1.spin_norm _ _ _ B hB h1)
    (S_4_2_chart_hit_v1.spin_norm _ _ _ B hB h2) (norm_nonneg _) (by linarith)

theorem S_4_2_chart_hit_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_chart_hit_v1.det_ne (A M : Matrix Index Index ℂ) (h : Aᵀ * M * A = metric) :
    A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_chart_hit_v1.hitBase_eq (a b : Bool) (y : Point) (w : Fin 5 → ℂ)
    (hy : y (p1Hat a, p1Hat b) = 0) (h0 : w 0 = y (p1Other a, p1Hat b))
    (h1 : w 1 = y (p1Hat a, p1Other b)) (h2 : w 2 = y (p1Other a, p1Other b)) :
    hitBase (a, b) w = y := by
  have hna := S_4_2_chart_hit_v1.other_ne_hat a
  have hnb := S_4_2_chart_hit_v1.other_ne_hat b
  funext p
  obtain ⟨p₁, p₂⟩ := p
  rcases S_4_2_chart_hit_v1.hat_or_other a p₁ with e1 | e1 <;>
    rcases S_4_2_chart_hit_v1.hat_or_other b p₂ with e2 | e2 <;>
    subst e1 e2 <;> simp [hitBase, hna, hnb, Ne.symm hna, hy, h0, h1, h2]

theorem S_4_2_chart_hit_v1.nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun z : ℂ × ℂ => nullDir c z) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  intro z
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 z.1).comp z differentiableAt_fst).mul
    ((hs c.2 p.2 z.2).comp z differentiableAt_snd)

theorem S_4_2_chart_hit_v1 (hN : T_4_2_null_readout) : T_4_2_chart_hit := by
  unfold T_4_2_chart_hit
  intro g F γ R K T τ hR hRT hK hF hγa hFc hγ hτ
  have hN' := hN
  unfold T_4_2_null_readout at hN'
  obtain ⟨hnull, hread⟩ := hN'
  have hT : 0 < T := by linarith
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      HasDerivAt (γ x k) (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x, k, t)
        ((0 : Point), (0 : Point), (1 : ℂ))) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, ht⟩
    exact (hγa _ hm).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t)))
  obtain ⟨kk, hkk⟩ : ∃ kk : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, kk c x z = (F x).mulVec (nullDir c z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Bool × Bool → Point → ℂ × ℂ → ℂ,
      ∀ c x z, tt c x z = τ (p1Hat c.1, p1Hat c.2) x (kk c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, yy c x z = γ x (kk c x z) (tt c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨ve, hve⟩ : ∃ ve : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, ve c x z = deriv (γ x (kk c x z)) (tt c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨vv, hvv⟩ : ∃ vv : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, vv c x z = ((F (yy c x z))⁻¹).mulVec (ve c x z) := ⟨_, fun _ _ _ => rfl⟩
  have key : ∀ (c : Bool × Bool) (x : Point) (z : ℂ × ℂ), ‖x‖ < R / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 →
      ‖kk c x z‖ < K ∧ 1 / 50 < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ ∧
      2 * ‖x (p1Hat c.1, p1Hat c.2)‖ < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ * T ∧
      ‖tt c x z‖ ≤ 32 / 15 * ‖x‖ ∧ yy c x z (p1Hat c.1, p1Hat c.2) = 0 ∧
      ‖yy c x z‖ ≤ 9 / 2 * ‖x‖ ∧ ‖vv c x z - nullDir c z‖ ≤ 3 / 20 ∧
      (F (yy c x z)).mulVec (vv c x z) = ve c x z ∧
      metricPair metric (vv c x z) (vv c x z) = 0 := by
    intro c x z hx hz1 hz2
    have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
    have hn : ‖nullDir c z‖ ≤ 5 / 4 * (5 / 4) :=
      S_4_2_chart_hit_v1.nullDir_norm c z (5 / 4) (by norm_num) hz1.le hz2.le
    have hnp : nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
      rw [show nullDir c z (p1Hat c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_chart_hit_v1.spin_hat, S_4_2_chart_hit_v1.spin_hat, mul_one]
    have hkn : ‖kk c x z - nullDir c z‖ ≤ 1 / 16 := by
      rw [hkk]
      calc ‖(F x).mulVec (nullDir c z) - nullDir c z‖ ≤ 4 * (1 / 100) * ‖nullDir c z‖ :=
            S_4_2_chart_hit_v1.matvec_close _ _ _ (by norm_num) (fun a b => (hFc x hxR a b).1)
        _ ≤ 4 * (1 / 100) * (5 / 4 * (5 / 4)) := by gcongr
        _ = 1 / 16 := by norm_num
    have hk : ‖kk c x z‖ ≤ 13 / 8 := by
      calc ‖kk c x z‖ = ‖(kk c x z - nullDir c z) + nullDir c z‖ := by rw [sub_add_cancel]
        _ ≤ ‖kk c x z - nullDir c z‖ + ‖nullDir c z‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 5 / 4 * (5 / 4) := add_le_add hkn hn
        _ = 13 / 8 := by norm_num
    have hkp : 15 / 16 ≤ ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := by
      have h1 : ‖(kk c x z - nullDir c z) (p1Hat c.1, p1Hat c.2)‖ ≤ 1 / 16 :=
        (norm_le_pi_norm _ _).trans hkn
      rw [Pi.sub_apply, hnp] at h1
      have h2 : ‖(1 : ℂ)‖ ≤ ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ +
          ‖kk c x z (p1Hat c.1, p1Hat c.2) - 1‖ := by
        have := norm_sub_le (kk c x z (p1Hat c.1, p1Hat c.2))
          (kk c x z (p1Hat c.1, p1Hat c.2) - 1)
        rwa [sub_sub_cancel] at this
      rw [norm_one] at h2
      linarith
    have hKk : ‖kk c x z‖ < K := by linarith
    have hk50 : 1 / 50 < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := by linarith
    have hxp : ‖x (p1Hat c.1, p1Hat c.2)‖ ≤ ‖x‖ := norm_le_pi_norm x _
    have hW : 2 * ‖x (p1Hat c.1, p1Hat c.2)‖ < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ * T := by
      have := mul_le_mul_of_nonneg_right hkp hT.le
      linarith
    obtain ⟨hτb, hτ0⟩ := (hτ (p1Hat c.1, p1Hat c.2)).2 x (kk c x z) hxR hKk hk50 hW
    have htb : ‖tt c x z‖ ≤ 32 / 15 * ‖x‖ := by
      rw [htt]
      calc ‖τ (p1Hat c.1, p1Hat c.2) x (kk c x z)‖
          ≤ 2 * ‖x (p1Hat c.1, p1Hat c.2)‖ / ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := hτb
        _ ≤ 2 * ‖x‖ / (15 / 16) := by gcongr
        _ = 32 / 15 * ‖x‖ := by ring
    have htT : ‖tt c x z‖ < T := by linarith [norm_nonneg x]
    have hy0 : yy c x z (p1Hat c.1, p1Hat c.2) = 0 := by
      rw [hyy, htt]
      exact hτ0
    have hvb : ∀ s : ℂ, ‖s‖ < T → ‖deriv (γ x (kk c x z)) s‖ ≤ 13 / 8 + 1 / 100 := by
      intro s hs
      have h1 := (hγ x _ s hxR hKk hs).2.1
      calc ‖deriv (γ x (kk c x z)) s‖ =
            ‖(deriv (γ x (kk c x z)) s - kk c x z) + kk c x z‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ x (kk c x z)) s - kk c x z‖ + ‖kk c x z‖ := norm_add_le _ _
        _ ≤ 1 / 100 + 13 / 8 := add_le_add h1 hk
        _ = 13 / 8 + 1 / 100 := by ring
    have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; exact hT
    have hγ0 : γ x (kk c x z) 0 = x := (hγ x _ 0 hxR hKk hT0).1
    have hyb : ‖yy c x z - x‖ ≤ (13 / 8 + 1 / 100) * ‖tt c x z‖ := by
      have := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
        (f := γ x (kk c x z))
        (fun s hs => (hflowd x _ s hxR hKk (mem_ball_zero_iff.mp hs)).differentiableAt)
        (fun s hs => hvb s (mem_ball_zero_iff.mp hs))
        (mem_ball_zero_iff.mpr hT0) (mem_ball_zero_iff.mpr htT)
      rw [hγ0, sub_zero] at this
      rw [hyy]
      exact this
    have hyn : ‖yy c x z‖ ≤ 9 / 2 * ‖x‖ := by
      have h1 : ‖yy c x z - x‖ ≤ (13 / 8 + 1 / 100) * (32 / 15 * ‖x‖) :=
        hyb.trans (mul_le_mul_of_nonneg_left htb (by norm_num))
      calc ‖yy c x z‖ = ‖(yy c x z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖yy c x z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 9 / 2 * ‖x‖ := by linarith [norm_nonneg x]
    have hyR : ‖yy c x z‖ < R := by linarith [norm_nonneg x]
    have hvel : ‖ve c x z - kk c x z‖ ≤ 1 / 100 := by
      rw [hve]
      exact (hγ x _ _ hxR hKk htT).2.1
    have hveln : ‖ve c x z‖ ≤ 13 / 8 + 1 / 100 := by
      rw [hve]
      exact hvb _ htT
    have hFy := hF.2 (yy c x z) (mem_ball_zero_iff.mpr hyR)
    have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
    have hdetF : (F (yy c x z)).det ≠ 0 := S_4_2_chart_hit_v1.det_ne _ _ hFy.2.1
    have hFv : (F (yy c x z)).mulVec (vv c x z) = ve c x z := by
      rw [hvv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF),
        Matrix.one_mulVec]
    have hvve : ‖vv c x z - ve c x z‖ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by
      rw [hvv]
      calc ‖((F (yy c x z))⁻¹).mulVec (ve c x z) - ve c x z‖
          ≤ 4 * (1 / 100) * ‖ve c x z‖ :=
            S_4_2_chart_hit_v1.matvec_close _ _ _ (by norm_num) (fun a b => (hFc _ hyR a b).2)
        _ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by gcongr
    have hvn : ‖vv c x z - nullDir c z‖ ≤ 3 / 20 := by
      calc ‖vv c x z - nullDir c z‖ =
            ‖(vv c x z - ve c x z) + (ve c x z - kk c x z) + (kk c x z - nullDir c z)‖ := by
            congr 1
            abel
        _ ≤ ‖vv c x z - ve c x z‖ + ‖ve c x z - kk c x z‖ + ‖kk c x z - nullDir c z‖ :=
            norm_add₃_le
        _ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) + 1 / 100 + 1 / 16 :=
            add_le_add (add_le_add hvve hvel) hkn
        _ ≤ 3 / 20 := by norm_num
    have hnl : metricPair metric (vv c x z) (vv c x z) = 0 := by
      rw [← hFy.2.1, S_4_2_chart_hit_v1.pair_frame, hFv, hve, hyy,
        (hγ x _ _ hxR hKk htT).2.2, hkk, ← S_4_2_chart_hit_v1.pair_frame, hFx.2.1]
      exact hnull c z
    exact ⟨hKk, hk50, hW, htb, hy0, hyn, hvn, hFv, hnl⟩
  -- consequences on the velocity factor and the direction coordinates
  have key2 : ∀ (c : Bool × Bool) (x : Point) (z : ℂ × ℂ), ‖x‖ < R / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 →
      17 / 20 ≤ ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ ∧
      ‖vv c x z (p1Other c.1, p1Hat c.2) / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 ∧
      ‖vv c x z (p1Hat c.1, p1Other c.2) / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 := by
    intro c x z hx hz1 hz2
    obtain ⟨-, -, -, -, -, -, hvn, -, -⟩ := key c x z hx hz1 hz2
    have hcomp : ∀ p : Index, ‖vv c x z p - nullDir c z p‖ ≤ 3 / 20 := fun p =>
      (norm_le_pi_norm (vv c x z - nullDir c z) p).trans hvn
    have hhat : nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
      rw [show nullDir c z (p1Hat c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_chart_hit_v1.spin_hat, S_4_2_chart_hit_v1.spin_hat, mul_one]
    have hoh : nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
      rw [show nullDir c z (p1Other c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Other c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_chart_hit_v1.spin_other, S_4_2_chart_hit_v1.spin_hat, mul_one]
    have hho : nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
      rw [show nullDir c z (p1Hat c.1, p1Other c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Other c.2) from rfl,
        S_4_2_chart_hit_v1.spin_other, S_4_2_chart_hit_v1.spin_hat, one_mul]
    have hs : 17 / 20 ≤ ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ := by
      have h1 := hcomp (p1Hat c.1, p1Hat c.2)
      rw [hhat] at h1
      have h2 := norm_sub_le (vv c x z (p1Hat c.1, p1Hat c.2))
        (vv c x z (p1Hat c.1, p1Hat c.2) - 1)
      rw [sub_sub_cancel, norm_one] at h2
      linarith
    have hspos : 0 < ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ := by linarith
    have hb : ∀ (p : Index) (ζ : ℂ), nullDir c z p = ζ → ‖ζ‖ < 5 / 4 →
        ‖vv c x z p / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 := by
      intro p ζ hp hζ
      have h1 := hcomp p
      rw [hp] at h1
      have h2 : ‖vv c x z p‖ ≤ ‖ζ‖ + 3 / 20 := by
        have := norm_add_le (vv c x z p - ζ) ζ
        rw [sub_add_cancel] at this
        linarith
      rw [norm_div, div_lt_iff₀ hspos]
      linarith
    exact ⟨hs, hb _ _ hoh hz1, hb _ _ hho hz2⟩
  have hDopen : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  refine ⟨fun c x z => ![yy c x z (p1Other c.1, p1Hat c.2), yy c x z (p1Hat c.1, p1Other c.2),
      yy c x z (p1Other c.1, p1Other c.2),
      vv c x z (p1Other c.1, p1Hat c.2) / vv c x z (p1Hat c.1, p1Hat c.2),
      vv c x z (p1Hat c.1, p1Other c.2) / vv c x z (p1Hat c.1, p1Hat c.2)],
    fun c x z => vv c x z (p1Hat c.1, p1Hat c.2), tt, fun c => ?_, ?_⟩
  · -- holomorphic dependence
    intro q hq
    have hqD := hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨hKk, hk50, hW, htb, -, hyn, -, -, -⟩ := key c q.1 q.2 hq1 hq2 hq3
    obtain ⟨hs, -, -⟩ := key2 c q.1 q.2 hq1 hq2 hq3
    have hxR : ‖q.1‖ < R := by linarith [norm_nonneg q.1]
    -- the direction
    have dk : ∀ q' : Point × (ℂ × ℂ), ‖q'.1‖ < R →
        DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => kk c q.1 q.2) q' := by
      intro q' hq'
      have hfun : (fun q : Point × (ℂ × ℂ) => kk c q.1 q.2) =
          fun q => (F q.1).mulVec (nullDir c q.2) := funext fun q => hkk c q.1 q.2
      rw [hfun, differentiableAt_pi]
      intro m
      simp only [Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      have h1 := (((hF.2 q'.1 (mem_ball_zero_iff.mpr hq')).1 m b).differentiableAt).comp q'
        differentiableAt_fst
      have h2 := (differentiableAt_pi.mp (S_4_2_chart_hit_v1.nullDir_diff c q'.2) b).comp q'
        differentiableAt_snd
      have h3 := h1.mul h2
      exact h3
    have dkq := dk q hxR
    -- the hit time
    have hWopen : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
        1 / 50 < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ ∧
        2 * ‖q.1 (p1Hat c.1, p1Hat c.2)‖ < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ * T} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply _).comp continuous_snd))).inter
            (isOpen_lt (continuous_const.mul
              (continuous_norm.comp ((continuous_apply _).comp continuous_fst)))
              ((continuous_norm.comp ((continuous_apply _).comp continuous_snd)).mul
                continuous_const))))
    have hWmem : (q.1, kk c q.1 q.2) ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
        1 / 50 < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ ∧
        2 * ‖q.1 (p1Hat c.1, p1Hat c.2)‖ < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ * T} :=
      ⟨hxR, hKk, hk50, hW⟩
    have dt : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => tt c q.1 q.2) q := by
      have h1 := ((hτ (p1Hat c.1, p1Hat c.2)).1 _ hWmem).differentiableAt
        (hWopen.mem_nhds hWmem)
      have hfun : (fun q : Point × (ℂ × ℂ) => tt c q.1 q.2) =
          (fun q : Point × Point => τ (p1Hat c.1, p1Hat c.2) q.1 q.2) ∘
            (fun q : Point × (ℂ × ℂ) => (q.1, kk c q.1 q.2)) :=
        funext fun q => htt c q.1 q.2
      rw [hfun]
      exact h1.comp q (differentiableAt_fst.prodMk dkq)
    have htT : ‖tt c q.1 q.2‖ < T := by linarith [norm_nonneg q.1]
    have hmemF : ((q.1, kk c q.1 q.2, tt c q.1 q.2) : Point × Point × ℂ) ∈ flowDom R K T :=
      ⟨hxR, hKk, htT⟩
    have dinner : DifferentiableAt ℂ
        (fun q : Point × (ℂ × ℂ) => ((q.1, kk c q.1 q.2, tt c q.1 q.2) : Point × Point × ℂ)) q :=
      differentiableAt_fst.prodMk (dkq.prodMk dt)
    have dy : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => yy c q.1 q.2) q := by
      have hfun : (fun q : Point × (ℂ × ℂ) => yy c q.1 q.2) =
          (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘
            (fun q : Point × (ℂ × ℂ) => ((q.1, kk c q.1 q.2, tt c q.1 q.2) :
              Point × Point × ℂ)) :=
        funext fun q => hyy c q.1 q.2
      rw [hfun]
      exact (hγa _ hmemF).differentiableAt.comp q dinner
    -- the velocity at the hit
    have dve : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => ve c q.1 q.2) q := by
      have h0 := (hγa.fderiv _ hmemF).differentiableAt.comp q dinner
      have h1 := (ContinuousLinearMap.apply ℂ Point
          ((0 : Point), (0 : Point), (1 : ℂ))).differentiableAt.comp q h0
      apply h1.congr_of_eventuallyEq
      filter_upwards [hDopen.mem_nhds hqD] with q' hq'
      obtain ⟨h1', h2', h3'⟩ := hq'
      obtain ⟨hKk', -, -, htb', -, -, -, -, -⟩ := key c q'.1 q'.2 h1' h2' h3'
      have hxR' : ‖q'.1‖ < R := by linarith [norm_nonneg q'.1]
      have htT' : ‖tt c q'.1 q'.2‖ < T := by linarith [norm_nonneg q'.1]
      rw [hve]
      exact (hflowd _ _ _ hxR' hKk' htT').deriv
    -- the frame components
    have hyR : ‖yy c q.1 q.2‖ < R := by linarith [norm_nonneg q.1]
    have hFy := hF.2 (yy c q.1 q.2) (mem_ball_zero_iff.mpr hyR)
    have hdetF : (F (yy c q.1 q.2)).det ≠ 0 := S_4_2_chart_hit_v1.det_ne _ _ hFy.2.1
    have dv : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2) q := by
      have hfun : (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2) =
          fun q => ((F (yy c q.1 q.2))⁻¹).mulVec (ve c q.1 q.2) :=
        funext fun q => hvv c q.1 q.2
      rw [hfun, differentiableAt_pi]
      intro m
      simp only [Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      have h1 := (AnalyticMatrixInverse.analyticAt_inverse_component F hFy.1 hdetF m b
        ).differentiableAt.comp q dy
      have h2 := h1.mul (differentiableAt_pi.mp dve b)
      exact h2
    have dvc := differentiableAt_pi.mp dv
    have hsne : vv c q.1 q.2 (p1Hat c.1, p1Hat c.2) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs
      linarith
    have ddiv : ∀ p : Index, DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
        vv c q.1 q.2 p / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)) q := by
      intro p
      have := (dvc p).mul ((dvc (p1Hat c.1, p1Hat c.2)).inv hsne)
      have heq : (fun q : Point × (ℂ × ℂ) =>
          vv c q.1 q.2 p / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)) =
          (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2 p) *
            (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2 (p1Hat c.1, p1Hat c.2))⁻¹ := by
        funext q
        simp [div_eq_mul_inv]
      rw [heq]
      exact this
    have dw : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
        ![yy c q.1 q.2 (p1Other c.1, p1Hat c.2), yy c q.1 q.2 (p1Hat c.1, p1Other c.2),
          yy c q.1 q.2 (p1Other c.1, p1Other c.2),
          vv c q.1 q.2 (p1Other c.1, p1Hat c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2),
          vv c q.1 q.2 (p1Hat c.1, p1Other c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)]) q := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_pi.mp dy (p1Other c.1, p1Hat c.2)
      · exact differentiableAt_pi.mp dy (p1Hat c.1, p1Other c.2)
      · exact differentiableAt_pi.mp dy (p1Other c.1, p1Other c.2)
      · exact ddiv (p1Other c.1, p1Hat c.2)
      · exact ddiv (p1Hat c.1, p1Other c.2)
    exact (dw.prodMk ((dvc _).prodMk dt)).differentiableWithinAt
  · -- the hit
    intro r Tm hr hrR hrT hTm x c z hx hz1 hz2
    have hx5 : ‖x‖ < R / 5 := by linarith
    obtain ⟨-, -, -, htb, hy0, hyn, -, hFv, hnl⟩ := key c x z hx5 hz1 hz2
    obtain ⟨hs, hw3, hw4⟩ := key2 c x z hx5 hz1 hz2
    have hsne : vv c x z (p1Hat c.1, p1Hat c.2) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs
      linarith
    obtain ⟨a, b⟩ := c
    have hbase : hitBase (a, b)
        ![yy (a, b) x z (p1Other a, p1Hat b), yy (a, b) x z (p1Hat a, p1Other b),
          yy (a, b) x z (p1Other a, p1Other b),
          vv (a, b) x z (p1Other a, p1Hat b) / vv (a, b) x z (p1Hat a, p1Hat b),
          vv (a, b) x z (p1Hat a, p1Other b) / vv (a, b) x z (p1Hat a, p1Hat b)] =
          yy (a, b) x z :=
      S_4_2_chart_hit_v1.hitBase_eq a b _ _ hy0 rfl rfl rfl
    have hread' := hread (a, b) (vv (a, b) x z) hnl hsne
    refine ⟨⟨?_, hw3, hw4⟩, hsne, ?_, ?_, ?_⟩
    · show ‖hitBase (a, b) ![yy (a, b) x z (p1Other a, p1Hat b), yy (a, b) x z (p1Hat a, p1Other b),
          yy (a, b) x z (p1Other a, p1Other b),
          vv (a, b) x z (p1Other a, p1Hat b) / vv (a, b) x z (p1Hat a, p1Hat b),
          vv (a, b) x z (p1Hat a, p1Other b) / vv (a, b) x z (p1Hat a, p1Hat b)]‖ < r
      rw [hbase]
      linarith [norm_nonneg x]
    · linarith [norm_nonneg x]
    · show γ x ((F x).mulVec (nullDir (a, b) z)) (tt (a, b) x z) = hitBase (a, b)
        ![yy (a, b) x z (p1Other a, p1Hat b), yy (a, b) x z (p1Hat a, p1Other b),
          yy (a, b) x z (p1Other a, p1Other b),
          vv (a, b) x z (p1Other a, p1Hat b) / vv (a, b) x z (p1Hat a, p1Hat b),
          vv (a, b) x z (p1Hat a, p1Other b) / vv (a, b) x z (p1Hat a, p1Hat b)]
      rw [hbase, hyy, hkk]
    · show deriv (γ x ((F x).mulVec (nullDir (a, b) z))) (tt (a, b) x z) =
        vv (a, b) x z (p1Hat a, p1Hat b) • canonDir F (a, b)
          ![yy (a, b) x z (p1Other a, p1Hat b), yy (a, b) x z (p1Hat a, p1Other b),
            yy (a, b) x z (p1Other a, p1Other b),
            vv (a, b) x z (p1Other a, p1Hat b) / vv (a, b) x z (p1Hat a, p1Hat b),
            vv (a, b) x z (p1Hat a, p1Other b) / vv (a, b) x z (p1Hat a, p1Hat b)]
      unfold canonDir
      rw [hbase, ← hkk, ← hve, ← hFv, ← Matrix.mulVec_smul]
      congr 1

end ProjectiveTwistorEinsteinGerms.Cards
