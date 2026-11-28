module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_vanish_of_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_coeff_vanish_of_bound_v1.pow_bound (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (C : ℝ) (N n : ℕ) (hn : n ≤ N) :
    C * s ^ (N + 1) / s ^ n ≤ |C| * s := by
  have hpow : s ^ (N + 1) / s ^ n = s ^ (N + 1 - n) := by
    rw [pow_sub₀ s hs.ne' (by omega : n ≤ N + 1), div_eq_mul_inv]
  have hle : s ^ (N + 1 - n) ≤ s := by
    calc s ^ (N + 1 - n) ≤ s ^ 1 := pow_le_pow_of_le_one hs.le hs1 (by omega)
      _ = s := pow_one s
  have hnn : 0 ≤ s ^ (N + 1 - n) := pow_nonneg hs.le _
  rw [mul_div_assoc, hpow]
  calc C * s ^ (N + 1 - n) ≤ |C| * s ^ (N + 1 - n) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hnn
    _ ≤ |C| * s := mul_le_mul_of_nonneg_left hle (abs_nonneg C)

theorem S_6_jet_coeff_vanish_of_bound_v1 (h₁ : T_6_3_taylor_coeff_bound) :
    T_6_jet_coeff_vanish_of_bound := by
  unfold T_6_3_taylor_coeff_bound at h₁
  unfold T_6_jet_coeff_vanish_of_bound
  intro E _ _ _ f N r C hr hd hb n hn
  have key : ∀ s : ℝ, s ∈ Set.Ioo 0 (min r 1) → ‖ampTaylorCoeff f n‖ ≤ |C| * s := by
    intro s hs
    have hsr : s < r := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs1 : s ≤ 1 := (lt_of_lt_of_le hs.2 (min_le_right _ _)).le
    have hsub : Metric.closedBall (0 : ℂ) s ⊆ Metric.ball 0 r :=
      Metric.closedBall_subset_ball hsr
    have hbd := h₁ E f s (C * s ^ (N + 1)) hs.1 (hd.mono (Metric.ball_subset_ball hsr.le))
      (hd.continuousOn.mono hsub) (fun z hz => by
        have hzr : z ∈ Metric.ball (0 : ℂ) r := hsub (mem_closedBall_zero_iff.mpr hz.le)
        have hfz := hb z hzr
        rwa [hz] at hfz) n
    exact hbd.trans (S_6_jet_coeff_vanish_of_bound_v1.pow_bound s hs.1 hs1 C N n hn)
  have hlim : Filter.Tendsto (fun s : ℝ => |C| * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun s : ℝ => |C| * s) (nhds 0) (nhds (|C| * 0)) :=
      tendsto_const_nhds.mul Filter.tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hle : ‖ampTaylorCoeff f n‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min hr one_pos)) key)
  exact norm_le_zero_iff.mp hle

end ProjectiveTwistorEinsteinGerms.Cards
