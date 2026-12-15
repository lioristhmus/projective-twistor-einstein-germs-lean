module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# Solution for `T_7_1_holo_root_near_one`

Applies `HasStrictFDerivAt.toOpenPartialHomeomorph` to `u ↦ u ^ n` at `1`, differentiates the
inverse algebraically via the finite power-difference factorization, and upgrades differentiability
to `AnalyticOnNhd` via `T_holo_osgood`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

private lemma pow_sub_pow_factor (a b : ℂ) : ∀ n : ℕ,
    (a - b) * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) = a ^ n - b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ k ∈ Finset.range n, a ^ k * b ^ (n - k) =
        b * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit, mul_add]
    have ih := pow_sub_pow_factor a b n
    calc (a - b) * (b * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) + (a - b) * a ^ n
        = b * ((a - b) * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) + (a - b) * a ^ n := by
            ring
      _ = b * (a ^ n - b ^ n) + (a - b) * a ^ n := by rw [ih]
      _ = a ^ (n + 1) - b ^ (n + 1) := by rw [pow_succ, pow_succ]; ring

private lemma hasStrictDerivAt_pow_one : ∀ n : ℕ,
    HasStrictDerivAt (fun u : ℂ => u ^ n) (n : ℂ) 1
  | 0 => by
    simpa only [pow_zero, Nat.cast_zero] using hasStrictDerivAt_const (1 : ℂ) (1 : ℂ)
  | n + 1 => by
    have hmul := (hasStrictDerivAt_pow_one n).mul (hasStrictDerivAt_id (1 : ℂ))
    have hfun : ((fun u : ℂ => u ^ n) * id) = (fun u : ℂ => u ^ (n + 1)) :=
      funext fun u => (pow_succ u n).symm
    rw [hfun] at hmul
    simpa only [id_eq, one_pow, mul_one, Nat.cast_succ] using hmul

/-- Proof of `T_7_1_holo_root_near_one`. -/
theorem S_7_1_holo_root_near_one_v1 (hOsg : T_holo_osgood) : T_7_1_holo_root_near_one := by
  intro n hn ε hε
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => (n : ℂ) * z
      invFun := fun z => (n : ℂ)⁻¹ * z
      map_add' := fun x y => by ring
      map_smul' := fun c x => by simp [smul_eq_mul]; ring
      left_inv := fun z => by field_simp [hnC]
      right_inv := fun z => by field_simp [hnC]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hpow_fd := (hasStrictDerivAt_pow_one n).hasStrictFDerivAt
  have heq_clm : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (n : ℂ) = (e : ℂ →L[ℂ] ℂ) := by
    refine ContinuousLinearMap.ext fun z => ?_
    change z * (n : ℂ) = (n : ℂ) * z
    ring
  have hf1 : HasStrictFDerivAt (fun u : ℂ => u ^ n) (e : ℂ →L[ℂ] ℂ) 1 := by
    rwa [← heq_clm]
  let φ_loc := hf1.toOpenPartialHomeomorph (fun u : ℂ => u ^ n)
  let rt : ℂ → ℂ := φ_loc.symm
  have h1_src : (1 : ℂ) ∈ φ_loc.source := hf1.mem_toOpenPartialHomeomorph_source
  have h1_tgt : (1 : ℂ) ∈ φ_loc.target := by
    have h := φ_loc.map_source h1_src
    have hval : φ_loc 1 = (1 : ℂ) ^ n := rfl
    simpa only [hval, one_pow] using h
  have hrt1 : rt 1 = 1 := by
    have h := φ_loc.left_inv h1_src
    have hval : φ_loc 1 = (1 : ℂ) ^ n := rfl
    simpa only [rt, hval, one_pow] using h
  let P : ℂ × ℂ → ℂ := fun p => ∑ k ∈ Finset.range n, p.1 ^ k * p.2 ^ (n - 1 - k)
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun k _ => (continuous_fst.pow k).mul (continuous_snd.pow (n - 1 - k))
  have hP11 : P (1, 1) = (n : ℂ) := by
    simp only [P, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hP_ne : ∀ᶠ p : ℂ × ℂ in 𝓝 ((1 : ℂ), (1 : ℂ)), P p ≠ 0 :=
    hP_cont.continuousAt.eventually_ne (by rw [hP11]; exact hnC)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hP_ne
  set ε' : ℝ := min ε η
  have hε'_pos : 0 < ε' := lt_min hε hη_pos
  have hrt_cont_1 : ContinuousAt rt 1 :=
    φ_loc.continuousOn_symm.continuousAt (φ_loc.open_target.mem_nhds h1_tgt)
  have hnear : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ φ_loc.target ∧ ‖rt w - 1‖ < ε' := by
    have h1_ev : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ φ_loc.target := φ_loc.open_target.mem_nhds h1_tgt
    have hlim : Tendsto (fun w => ‖rt w - 1‖) (𝓝 (1 : ℂ)) (𝓝 (‖rt 1 - 1‖)) :=
      (hrt_cont_1.sub continuousAt_const).norm
    rw [hrt1, sub_self, norm_zero] at hlim
    exact h1_ev.and (hlim.eventually (Iio_mem_nhds hε'_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnear
  set δ : ℝ := min δ₀ ε
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hε
  have hδ_le : δ ≤ ε := min_le_right _ _
  have hball_sub : Metric.ball (1 : ℂ) δ ⊆ Metric.ball (1 : ℂ) δ₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hrt_prop' : ∀ w ∈ Metric.ball (1 : ℂ) δ,
      w ∈ φ_loc.target ∧ rt w ^ n = w ∧ ‖rt w - 1‖ < ε' := by
    intro w hw
    have ⟨htgt, hnorm⟩ := hδ₀_sub (hball_sub hw)
    exact ⟨htgt, φ_loc.right_inv htgt, hnorm⟩
  have hP_ball_ne : ∀ z ∈ Metric.ball (1 : ℂ) δ, ∀ w ∈ Metric.ball (1 : ℂ) δ,
      P (rt z, rt w) ≠ 0 := by
    intro z hz w hw
    apply hη_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (lt_of_lt_of_le (hrt_prop' z hz).2.2 (min_le_right _ _))
      (lt_of_lt_of_le (hrt_prop' w hw).2.2 (min_le_right _ _))
  have hrt_diff : DifferentiableOn ℂ rt (Metric.ball (1 : ℂ) δ) := by
    intro w hw
    have hcont_w : ContinuousAt rt w :=
      φ_loc.continuousOn_symm.continuousAt (φ_loc.open_target.mem_nhds (hrt_prop' w hw).1)
    have hPww_ne : P (rt w, rt w) ≠ 0 := hP_ball_ne w hw w hw
    have hslope_eq : slope rt w =ᶠ[𝓝[≠] w] fun z => (P (rt z, rt w))⁻¹ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hw),
        self_mem_nhdsWithin] with z hz hzw
      have hzw_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
      have hPzw_ne : P (rt z, rt w) ≠ 0 := hP_ball_ne z hz w hw
      have hfac : (rt z - rt w) * P (rt z, rt w) = z - w := by
        simpa only [(hrt_prop' z hz).2.1, (hrt_prop' w hw).2.1] using
          pow_sub_pow_factor (rt z) (rt w) n
      rw [slope_def_field]
      field_simp [hzw_ne, hPzw_ne]
      exact hfac
    have htend : Tendsto (fun z => (P (rt z, rt w))⁻¹) (𝓝[≠] w) (𝓝 (P (rt w, rt w))⁻¹) := by
      have h1 : ContinuousAt (fun z => (P (rt z, rt w))⁻¹) w :=
        ((hP_cont.continuousAt.comp (hcont_w.prodMk continuousAt_const)).inv₀ hPww_ne)
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hd : HasDerivAt rt (P (rt w, rt w))⁻¹ w :=
      hasDerivAt_iff_tendsto_slope.mpr (htend.congr' hslope_eq.symm)
    exact hd.differentiableAt.differentiableWithinAt
  exact ⟨δ, rt, hδ_pos, hδ_le, hrt1,
    hOsg ℂ (Metric.ball 1 δ) rt Metric.isOpen_ball hrt_diff,
    fun w hw => ⟨(hrt_prop' w hw).2.1, lt_of_lt_of_le (hrt_prop' w hw).2.2 (min_le_left _ _)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
