module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Asymptotics Metric Function Set
open scoped Topology NNReal

/-- Mean value estimate: `t ↦ f t - A t` is `‖A‖/2`-Lipschitz on the disc. -/
theorem S_4_2_hit_implicit_v1.mv (f : ℂ → ℂ) (A : ℂ) (T : ℝ)
    (hf : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ f t)
    (hd : ∀ t : ℂ, ‖t‖ < T → ‖deriv f t - A‖ ≤ ‖A‖ / 2) (t t' : ℂ) (ht : ‖t‖ < T)
    (ht' : ‖t'‖ < T) : ‖f t' - f t - A * (t' - t)‖ ≤ ‖A‖ / 2 * ‖t' - t‖ := by
  have hg : ∀ s ∈ ball (0 : ℂ) T, DifferentiableAt ℂ (fun s => f s - A * s) s := fun s hs =>
    (hf s (mem_ball_zero_iff.mp hs)).sub (differentiableAt_id.const_mul A)
  have hb : ∀ s ∈ ball (0 : ℂ) T, ‖deriv (fun s => f s - A * s) s‖ ≤ ‖A‖ / 2 := by
    intro s hs
    have h2 : HasDerivAt (fun s => f s - A * s) (deriv f s - A * 1) s :=
      (hf s (mem_ball_zero_iff.mp hs)).hasDerivAt.sub ((hasDerivAt_id s).const_mul A)
    rw [h2.deriv, mul_one]
    exact hd s (mem_ball_zero_iff.mp hs)
  have h := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le hg hb
    (mem_ball_zero_iff.mpr ht) (mem_ball_zero_iff.mpr ht')
  have he : f t' - A * t' - (f t - A * t) = f t' - f t - A * (t' - t) := by ring
  rwa [he] at h

/-- Lower bound: `‖A‖/2 ‖t' - t‖ ≤ ‖f t' - f t‖`. -/
theorem S_4_2_hit_implicit_v1.lower (f : ℂ → ℂ) (A : ℂ) (T : ℝ)
    (hf : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ f t)
    (hd : ∀ t : ℂ, ‖t‖ < T → ‖deriv f t - A‖ ≤ ‖A‖ / 2) (t t' : ℂ) (ht : ‖t‖ < T)
    (ht' : ‖t'‖ < T) : ‖A‖ / 2 * ‖t' - t‖ ≤ ‖f t' - f t‖ := by
  have h := S_4_2_hit_implicit_v1.mv f A T hf hd t t' ht ht'
  have h2 : ‖A * (t' - t)‖ ≤ ‖f t' - f t‖ + ‖f t' - f t - A * (t' - t)‖ := by
    have := norm_sub_le (f t' - f t) (f t' - f t - A * (t' - t))
    rwa [sub_sub_cancel] at this
  rw [norm_mul] at h2
  linarith

/-- A zero in the disc of radius `2‖f 0‖/‖A‖` (Banach fixed point). -/
theorem S_4_2_hit_implicit_v1.exists_zero (f : ℂ → ℂ) (A : ℂ) (T : ℝ)
    (hf : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ f t)
    (hd : ∀ t : ℂ, ‖t‖ < T → ‖deriv f t - A‖ ≤ ‖A‖ / 2) (hA : A ≠ 0)
    (h0 : 2 * ‖f 0‖ < ‖A‖ * T) : ∃ t : ℂ, ‖t‖ ≤ 2 * ‖f 0‖ / ‖A‖ ∧ f t = 0 := by
  have hAp : 0 < ‖A‖ := norm_pos_iff.mpr hA
  set ρ := 2 * ‖f 0‖ / ‖A‖ with hρ
  have hρT : ρ < T := by
    rw [hρ, div_lt_iff₀ hAp]
    linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  let h : ℂ → ℂ := fun t => t - A⁻¹ * f t
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 T := closedBall_subset_ball hρT
  have hlip : ∀ t ∈ closedBall (0 : ℂ) ρ, ∀ t' ∈ closedBall (0 : ℂ) ρ,
      ‖h t' - h t‖ ≤ 1 / 2 * ‖t' - t‖ := by
    intro t ht t' ht'
    have hm := S_4_2_hit_implicit_v1.mv f A T hf hd t t'
      (mem_ball_zero_iff.mp (hsub ht)) (mem_ball_zero_iff.mp (hsub ht'))
    have he : h t' - h t = -(A⁻¹ * (f t' - f t - A * (t' - t))) := by
      calc h t' - h t = -(A⁻¹ * (f t' - f t - A * (t' - t))) + (t' - t) * (1 - A⁻¹ * A) := by
            simp only [h]
            ring
        _ = -(A⁻¹ * (f t' - f t - A * (t' - t))) := by
            rw [inv_mul_cancel₀ hA]
            ring
    rw [he, norm_neg, norm_mul, norm_inv]
    calc ‖A‖⁻¹ * ‖f t' - f t - A * (t' - t)‖ ≤ ‖A‖⁻¹ * (‖A‖ / 2 * ‖t' - t‖) := by gcongr
      _ = (‖A‖⁻¹ * ‖A‖) / 2 * ‖t' - t‖ := by ring
      _ = 1 / 2 * ‖t' - t‖ := by rw [inv_mul_cancel₀ hAp.ne']
  have hmaps : MapsTo h (closedBall (0 : ℂ) ρ) (closedBall (0 : ℂ) ρ) := by
    intro t ht
    have h1 := hlip 0 (mem_closedBall_self hρ0) t ht
    have h2 : ‖h 0‖ = ρ / 2 := by
      simp only [h, zero_sub, norm_neg, norm_mul, norm_inv, hρ]
      ring
    rw [mem_closedBall_zero_iff] at ht ⊢
    have h3 : ‖h t‖ ≤ ‖h t - h 0‖ + ‖h 0‖ := by
      have := norm_add_le (h t - h 0) (h 0)
      rwa [sub_add_cancel] at this
    rw [sub_zero] at h1
    linarith
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict h _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm]
    have := hlip y y.2 x x.2
    push_cast
    exact this
  obtain ⟨y, hy, hfix, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hρ0) (edist_ne_top _ _)
  refine ⟨y, mem_closedBall_zero_iff.mp hy, ?_⟩
  have hfy : y - A⁻¹ * f y = y := hfix
  have : A⁻¹ * f y = 0 := by
    have := congrArg (fun z => y - z) hfy
    simp only [sub_sub_cancel, sub_self] at this
    exact this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (inv_ne_zero hA)
  · exact h

/-- Differentiability of the implicit zero at a point. -/
theorem S_4_2_hit_implicit_v1.diffAt {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (W : Set Q) (Φ : Q × ℂ → ℂ) (a : Q → ℂ) (T μ : ℝ) (τ : Q → ℂ)
    (hW : IsOpen W) (hμ : 0 < μ)
    (hΦ : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ Φ (q, t))
    (ha : ∀ q ∈ W, μ ≤ ‖a q‖)
    (hd : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → ‖deriv (fun s => Φ (q, s)) t - a q‖ ≤ ‖a q‖ / 2)
    (hτT : ∀ q ∈ W, ‖τ q‖ < T) (hτ0 : ∀ q ∈ W, Φ (q, τ q) = 0)
    (q0 : Q) (hq0 : q0 ∈ W) : DifferentiableAt ℂ τ q0 := by
  have hdq : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ (fun s => Φ (q, s)) t :=
    fun q hq t ht => by
      have h := (hΦ q hq t ht).comp t ((differentiableAt_const q).prodMk differentiableAt_id)
      exact h
  set t0 := τ q0 with ht0def
  have ht0 : ‖t0‖ < T := hτT q0 hq0
  have hz0 : Φ (q0, t0) = 0 := hτ0 q0 hq0
  have hW0 : ∀ᶠ q in 𝓝 q0, q ∈ W := hW.mem_nhds hq0
  set L := fderiv ℂ Φ (q0, t0)
  have hL : HasFDerivAt Φ L (q0, t0) := (hΦ q0 hq0 t0 ht0).hasFDerivAt
  have hlow : ∀ q ∈ W, ‖τ q - t0‖ ≤ 2 / μ * ‖Φ (q, t0) - Φ (q0, t0)‖ := by
    intro q hq
    have hl := S_4_2_hit_implicit_v1.lower (fun s => Φ (q, s)) (a q) T (hdq q hq) (hd q hq)
      (τ q) t0 (hτT q hq) ht0
    simp only [hτ0 q hq, sub_zero] at hl
    rw [hz0, sub_zero, norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ hμ]
    have hm := mul_le_mul_of_nonneg_left (ha q hq) (norm_nonneg (t0 - τ q))
    linarith
  have hq_diff : HasFDerivAt (fun q => Φ (q, t0)) (L.comp (ContinuousLinearMap.inl ℂ Q ℂ)) q0 :=
    HasFDerivAt.comp q0 hL (hasFDerivAt_prodMk_left q0 t0)
  have hO : (fun q => τ q - t0) =O[𝓝 q0] (fun q => q - q0) := by
    have h1 : (fun q => τ q - t0) =O[𝓝 q0] (fun q => Φ (q, t0) - Φ (q0, t0)) := by
      refine IsBigO.of_bound (2 / μ) ?_
      filter_upwards [hW0] with q hq
      exact hlow q hq
    exact h1.trans hq_diff.isBigO_sub
  have hτt : Tendsto τ (𝓝 q0) (𝓝 t0) := by
    have := hO.trans_tendsto (tendsto_sub_nhds_zero_iff.mpr tendsto_id)
    exact tendsto_sub_nhds_zero_iff.mp this
  have hψ : Tendsto (fun q => (q, τ q)) (𝓝 q0) (𝓝 (q0, t0)) := tendsto_id.prodMk_nhds hτt
  have hlo := (HasFDerivAt.isLittleO hL).comp_tendsto hψ
  have hpair : (fun q => ((q, τ q) : Q × ℂ) - (q0, t0)) =O[𝓝 q0] (fun q => q - q0) := by
    have he : (fun q => ((q, τ q) : Q × ℂ) - (q0, t0)) = fun q => (q - q0, τ q - t0) := by
      funext q
      rfl
    rw [he]
    exact (isBigO_refl _ _).prod_left hO
  have hlo2 := hlo.trans_isBigO hpair
  set c := L ((0 : Q), (1 : ℂ))
  have hLdec : ∀ (u : Q) (s : ℂ), L (u, s) = L (u, 0) + s * c := by
    intro u s
    have he : ((u, s) : Q × ℂ) = (u, 0) + s • ((0 : Q), (1 : ℂ)) := by
      ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]
  have hc : c ≠ 0 := by
    have hder : HasDerivAt (fun s => Φ (q0, s)) c t0 :=
      HasFDerivAt.comp_hasDerivAt t0 hL ((hasDerivAt_const t0 q0).prodMk (hasDerivAt_id t0))
    have h1 := hd q0 hq0 t0 ht0
    rw [hder.deriv] at h1
    intro h
    rw [h, zero_sub, norm_neg] at h1
    have := ha q0 hq0
    linarith
  refine ⟨-(c⁻¹) • L.comp (ContinuousLinearMap.inl ℂ Q ℂ), ?_⟩
  apply HasFDerivAt.of_isLittleO
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  refine (hlo2.const_mul_left (-(c⁻¹))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hW0] with q hq
  simp only [comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul]
  rw [hτ0 q hq, hz0, show ((q, τ q) : Q × ℂ) - (q0, t0) = (q - q0, τ q - t0) from rfl, hLdec]
  linear_combination (τ q - t0) * hcc

theorem S_4_2_hit_implicit_v1 : T_4_2_hit_implicit := by
  unfold T_4_2_hit_implicit
  intro Q _ _ W Φ a T μ hW hμ hΦ ha hd
  have hdq : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ (fun s => Φ (q, s)) t :=
    fun q hq t ht => by
      have h := (hΦ q hq t ht).comp t ((differentiableAt_const q).prodMk differentiableAt_id)
      exact h
  have hA : ∀ q ∈ W, a q ≠ 0 := by
    intro q hq h
    have := ha q hq
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun q hq t t' ht ht' heq => ?_, fun h0 => ?_⟩
  · have hl := S_4_2_hit_implicit_v1.lower (fun s => Φ (q, s)) (a q) T (hdq q hq) (hd q hq)
      t t' ht ht'
    simp only [heq, sub_self, norm_zero] at hl
    have hpos : 0 < ‖a q‖ / 2 := by
      have := ha q hq
      linarith
    have hn : ‖t' - t‖ ≤ 0 := by
      by_contra hcon
      have := mul_pos hpos (not_le.mp hcon)
      linarith
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn)).symm
  · have hex : ∀ q, ∃ t : ℂ, q ∈ W → ‖t‖ ≤ 2 * ‖Φ (q, 0)‖ / ‖a q‖ ∧ Φ (q, t) = 0 := by
      intro q
      by_cases hq : q ∈ W
      · obtain ⟨t, ht⟩ := S_4_2_hit_implicit_v1.exists_zero (fun s => Φ (q, s)) (a q) T
          (hdq q hq) (hd q hq) (hA q hq) (h0 q hq)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose τ hτ using hex
    have hτT : ∀ q ∈ W, ‖τ q‖ < T := by
      intro q hq
      have h1 := (hτ q hq).1
      have hAp : 0 < ‖a q‖ := norm_pos_iff.mpr (hA q hq)
      have h2 : 2 * ‖Φ (q, 0)‖ / ‖a q‖ < T := by
        rw [div_lt_iff₀ hAp]
        linarith [h0 q hq]
      linarith
    refine ⟨τ, fun q hq => ?_, fun q hq => hτ q hq⟩
    exact (S_4_2_hit_implicit_v1.diffAt W Φ a T μ τ hW hμ hΦ ha hd hτT
      (fun q hq => (hτ q hq).2) q hq).differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
