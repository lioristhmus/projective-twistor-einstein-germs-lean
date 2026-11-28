module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_stage_ray_wire_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_hit_landing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_ray_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft10_fund_ray_clauses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_time_zero_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Proof of `T_5_ft14_stage_ray_wire_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section FT14RWDisc

open Finset Metric
open scoped Topology NNReal ENNReal

private def ft14rwSer (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' n, a n * t ^ n

private def ft14rwShift (a : ℕ → ℂ) : ℕ → ℂ := fun n => ((n : ℂ) + 1) * a (n + 1)

private def FT14RWDiscSummable (a : ℕ → ℂ) (ρ : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < ρ → Summable fun n => ‖a n‖ * s ^ n

private def ft14rwOdeCoeff (k : ℕ → ℂ) (a0 a1 : ℂ) : ℕ → ℂ
  | 0 => a0
  | 1 => a1
  | n + 2 => -(∑ i ∈ range (n + 1), k i * ft14rwOdeCoeff k a0 a1 (n - i)) *
      ((((n + 2) * (n + 1) : ℕ) : ℂ))⁻¹

private theorem ft14rw_ode_rec (k : ℕ → ℂ) (a0 a1 : ℂ) (n : ℕ) :
    ((((n + 2) * (n + 1) : ℕ) : ℂ)) * ft14rwOdeCoeff k a0 a1 (n + 2) =
      -(∑ i ∈ range (n + 1), k i * ft14rwOdeCoeff k a0 a1 (n - i)) := by
  have hc : ((((n + 2) * (n + 1) : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (n + 2) * (n + 1) ≠ 0)
  rw [ft14rwOdeCoeff.eq_3, mul_comm (-(∑ i ∈ range (n + 1), k i * ft14rwOdeCoeff k a0 a1 (n - i))),
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem ft14rw_summable_ser {a : ℕ → ℂ} {ρ : ℝ} (h : FT14RWDiscSummable a ρ) {t : ℂ}
    (ht : ‖t‖ < ρ) : Summable fun n => ‖a n * t ^ n‖ := by
  refine (h ‖t‖ (norm_nonneg t) ht).congr fun n => ?_
  rw [norm_mul, norm_pow]

private theorem ft14rw_disc_shift {a : ℕ → ℂ} {ρ : ℝ} (h : FT14RWDiscSummable a ρ) :
    FT14RWDiscSummable (ft14rwShift a) ρ := by
  intro s hs hsρ
  obtain ⟨s₂, hs₂, hs₂ρ⟩ := exists_between hsρ
  have hs₂0 : 0 < s₂ := lt_of_le_of_lt hs hs₂
  have hA := h s₂ hs₂0.le hs₂ρ
  have hle : ∀ n, ‖a n‖ * s₂ ^ n ≤ ∑' n, ‖a n‖ * s₂ ^ n := fun n =>
    hA.le_tsum n fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs₂0.le _)
  have hq0 : 0 ≤ s / s₂ := div_nonneg hs hs₂0.le
  have hq1 : s / s₂ < 1 := (div_lt_one hs₂0).2 hs₂
  have hqn : ‖s / s₂‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact hq1
  have hg : Summable fun n : ℕ => (∑' n, ‖a n‖ * s₂ ^ n) / s₂ *
      ((n : ℝ) ^ 1 * (s / s₂) ^ n + (s / s₂) ^ n) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hqn).add
      (summable_geometric_of_lt_one hq0 hq1)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs _))
    (fun n => ?_) hg
  have e1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    have h1 := Complex.norm_natCast (n + 1)
    push_cast at h1
    exact h1
  have hp : 0 < s₂ ^ (n + 1) := pow_pos hs₂0 _
  have hA' : ‖a (n + 1)‖ ≤ (∑' n, ‖a n‖ * s₂ ^ n) / s₂ ^ (n + 1) := by
    rw [le_div_iff₀ hp]
    exact hle (n + 1)
  calc ‖ft14rwShift a n‖ * s ^ n = ((n : ℝ) + 1) * s ^ n * ‖a (n + 1)‖ := by
        show ‖((n : ℂ) + 1) * a (n + 1)‖ * s ^ n = _
        rw [norm_mul, e1]
        ring
    _ ≤ ((n : ℝ) + 1) * s ^ n * ((∑' n, ‖a n‖ * s₂ ^ n) / s₂ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hA' (mul_nonneg (by positivity) (pow_nonneg hs n))
    _ = (∑' n, ‖a n‖ * s₂ ^ n) / s₂ * ((n : ℝ) ^ 1 * (s / s₂) ^ n + (s / s₂) ^ n) := by
        ring

private theorem ft14rw_hasDerivAt_ser {a : ℕ → ℂ} {ρ : ℝ} (h : FT14RWDiscSummable a ρ) {t : ℂ}
    (ht : ‖t‖ < ρ) : HasDerivAt (ft14rwSer a) (ft14rwSer (ft14rwShift a) t) t := by
  obtain ⟨s, hts, hsρ⟩ := exists_between ht
  have hs0 : 0 < s := lt_of_le_of_lt (norm_nonneg t) hts
  have hu := ft14rw_disc_shift h s hs0.le hsρ
  have hD : HasDerivAt (fun z => ∑' n, a (n + 1) * z ^ (n + 1))
      (∑' n, a (n + 1) * (((n + 1 : ℕ) : ℂ) * t ^ n)) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n z => a (n + 1) * z ^ (n + 1))
      (g' := fun n z => a (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ n)) hu isOpen_ball
      (convex_ball (0 : ℂ) s).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
      (mem_ball_self hs0) ?_ (mem_ball_zero_iff.2 hts)
    · have hp := (hasDerivAt_pow (n + 1) y).const_mul (a (n + 1))
      simpa only [Nat.add_sub_cancel] using hp
    · have hy' : ‖y‖ ≤ s := (mem_ball_zero_iff.1 hy).le
      have e : a (n + 1) * (((n + 1 : ℕ) : ℂ) * y ^ n) = ft14rwShift a n * y ^ n := by
        show _ = ((n : ℂ) + 1) * a (n + 1) * y ^ n
        push_cast
        ring
      show ‖a (n + 1) * (((n + 1 : ℕ) : ℂ) * y ^ n)‖ ≤ ‖ft14rwShift a n‖ * s ^ n
      rw [e, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy' n) (norm_nonneg _)
    · simp
  have hE : ft14rwSer a =ᶠ[𝓝 t] fun z => a 0 + ∑' n, a (n + 1) * z ^ (n + 1) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)] with z hz
    rw [ft14rwSer, (ft14rw_summable_ser h (mem_ball_zero_iff.1 hz)).of_norm.tsum_eq_zero_add,
      pow_zero, mul_one]
  refine (((hasDerivAt_const t (a 0)).add hD).congr_of_eventuallyEq hE).congr_deriv ?_
  rw [zero_add, ft14rwSer]
  refine tsum_congr fun n => ?_
  show _ = ((n : ℂ) + 1) * a (n + 1) * t ^ n
  push_cast
  ring

private theorem ft14rw_mul_ser {k a : ℕ → ℂ} {ρ : ℝ} (hk : FT14RWDiscSummable k ρ)
    (ha : FT14RWDiscSummable a ρ) {t : ℂ} (ht : ‖t‖ < ρ) :
    ft14rwSer k t * ft14rwSer a t = ∑' n, (∑ i ∈ range (n + 1), k i * a (n - i)) * t ^ n := by
  rw [ft14rwSer, ft14rwSer, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (ft14rw_summable_ser hk ht) (ft14rw_summable_ser ha ht)]
  refine tsum_congr fun n => ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by
    have := mem_range.1 hi
    omega
  show k i * t ^ i * (a (n - i) * t ^ (n - i)) = k i * a (n - i) * t ^ n
  rw [show t ^ n = t ^ i * t ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hi']]
  ring

private theorem ft14rw_rec_bound (k a : ℕ → ℂ)
    (hrec : ∀ m, ((((m + 2) * (m + 1) : ℕ) : ℂ)) * a (m + 2) =
      -(∑ i ∈ range (m + 1), k i * a (m - i)))
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hk : ∀ n, ‖k n‖ * s ^ n ≤ M) :
    ∃ B, ∀ n, ‖a n‖ * s ^ n ≤ B := by
  have hb0 : ∀ j, 0 ≤ ‖a j‖ * s ^ j := fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hs _)
  refine ⟨∑ j ∈ range (⌈s ^ 2 * M⌉₊ + 2), ‖a j‖ * s ^ j, fun n => ?_⟩
  have hB0 : 0 ≤ ∑ j ∈ range (⌈s ^ 2 * M⌉₊ + 2), ‖a j‖ * s ^ j :=
    sum_nonneg fun j _ => hb0 j
  generalize hB : (∑ j ∈ range (⌈s ^ 2 * M⌉₊ + 2), ‖a j‖ * s ^ j) = B at hB0 ⊢
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < ⌈s ^ 2 * M⌉₊ + 2
    · rw [← hB]
      exact single_le_sum (fun j _ => hb0 j) (mem_range.2 hn)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hsM : s ^ 2 * M ≤ (m : ℝ) + 2 := by
        have h1 := Nat.le_ceil (s ^ 2 * M)
        have h2 : ((⌈s ^ 2 * M⌉₊ : ℕ) : ℝ) ≤ m := by
          exact_mod_cast (by omega : ⌈s ^ 2 * M⌉₊ ≤ m)
        linarith
      have hc : (0 : ℝ) < (((m + 2) * (m + 1) : ℕ) : ℝ) := by positivity
      have e : ‖a (m + 2)‖ * s ^ (m + 2) * (((m + 2) * (m + 1) : ℕ) : ℝ) =
          ‖∑ i ∈ range (m + 1), k i * a (m - i)‖ * s ^ (m + 2) := by
        rw [← norm_neg (∑ i ∈ range (m + 1), k i * a (m - i)), ← hrec m, norm_mul,
          Complex.norm_natCast]
        ring
      have hterm : ∀ i ∈ range (m + 1), ‖k i * a (m - i)‖ * s ^ (m + 2) ≤ M * B * s ^ 2 := by
        intro i hi
        have hi' : i < m + 1 := mem_range.1 hi
        have hp : s ^ (m + 2) = s ^ i * s ^ (m - i) * s ^ 2 := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [norm_mul, hp]
        have h1 := hk i
        have h2 := ih (m - i) (by omega)
        calc ‖k i‖ * ‖a (m - i)‖ * (s ^ i * s ^ (m - i) * s ^ 2)
            = (‖k i‖ * s ^ i) * (‖a (m - i)‖ * s ^ (m - i)) * s ^ 2 := by ring
          _ ≤ M * B * s ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (hb0 _) hM) (pow_nonneg hs 2)
      have key : ‖a (m + 2)‖ * s ^ (m + 2) * (((m + 2) * (m + 1) : ℕ) : ℝ) ≤
          ((m : ℝ) + 1) * (s ^ 2 * M) * B := by
        rw [e]
        calc ‖∑ i ∈ range (m + 1), k i * a (m - i)‖ * s ^ (m + 2)
            ≤ (∑ i ∈ range (m + 1), ‖k i * a (m - i)‖) * s ^ (m + 2) :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hs _)
          _ = ∑ i ∈ range (m + 1), ‖k i * a (m - i)‖ * s ^ (m + 2) := by rw [sum_mul]
          _ ≤ ∑ _i ∈ range (m + 1), M * B * s ^ 2 := sum_le_sum hterm
          _ = ((m : ℝ) + 1) * (s ^ 2 * M) * B := by
              rw [sum_const, card_range, nsmul_eq_mul]
              push_cast
              ring
      refine le_of_mul_le_mul_right ?_ hc
      calc ‖a (m + 2)‖ * s ^ (m + 2) * (((m + 2) * (m + 1) : ℕ) : ℝ)
          ≤ ((m : ℝ) + 1) * (s ^ 2 * M) * B := key
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsM (by positivity)) hB0
        _ = B * (((m + 2) * (m + 1) : ℕ) : ℝ) := by
            push_cast
            ring

private theorem ft14rw_ode_disc {k : ℕ → ℂ} {ρ : ℝ} (hk : FT14RWDiscSummable k ρ) (a0 a1 : ℂ) :
    FT14RWDiscSummable (ft14rwOdeCoeff k a0 a1) ρ := by
  intro s hs hsρ
  obtain ⟨s₂, hs₂, hs₂ρ⟩ := exists_between hsρ
  have hs₂0 : 0 < s₂ := lt_of_le_of_lt hs hs₂
  have hK := hk s₂ hs₂0.le hs₂ρ
  obtain ⟨B, hB⟩ := ft14rw_rec_bound k (ft14rwOdeCoeff k a0 a1) (ft14rw_ode_rec k a0 a1) hs₂0.le
    (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs₂0.le _))
    (fun n => hK.le_tsum n fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs₂0.le _))
  have hq0 : 0 ≤ s / s₂ := div_nonneg hs hs₂0.le
  have hq1 : s / s₂ < 1 := (div_lt_one hs₂0).2 hs₂
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs _))
    (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
  calc ‖ft14rwOdeCoeff k a0 a1 n‖ * s ^ n
      = (‖ft14rwOdeCoeff k a0 a1 n‖ * s₂ ^ n) * (s / s₂) ^ n := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero n hs₂0.ne')]
    _ ≤ B * (s / s₂) ^ n := mul_le_mul_of_nonneg_right (hB n) (pow_nonneg hq0 n)

private theorem ft14rw_ode_second {k : ℕ → ℂ} {ρ : ℝ} (hk : FT14RWDiscSummable k ρ) (a0 a1 : ℂ)
    {t : ℂ} (ht : ‖t‖ < ρ) :
    ft14rwSer (ft14rwShift (ft14rwShift (ft14rwOdeCoeff k a0 a1))) t =
      -(ft14rwSer k t * ft14rwSer (ft14rwOdeCoeff k a0 a1) t) := by
  rw [ft14rw_mul_ser hk (ft14rw_ode_disc hk a0 a1) ht, ← tsum_neg, ft14rwSer]
  refine tsum_congr fun n => ?_
  have e : ft14rwShift (ft14rwShift (ft14rwOdeCoeff k a0 a1)) n =
      (((n + 2) * (n + 1) : ℕ) : ℂ) * ft14rwOdeCoeff k a0 a1 (n + 2) := by
    show ((n : ℂ) + 1) * ((((n + 1 : ℕ) : ℂ) + 1) * ft14rwOdeCoeff k a0 a1 (n + 2)) = _
    push_cast
    ring
  rw [e, ft14rw_ode_rec, neg_mul]

private theorem ft14rw_ser_zero (b : ℕ → ℂ) : ft14rwSer b 0 = b 0 := by
  have h : ∀ n, n ≠ 0 → b n * (0 : ℂ) ^ n = 0 := fun n hn => by rw [zero_pow hn, mul_zero]
  rw [ft14rwSer, tsum_eq_single 0 h, pow_zero, mul_one]

private theorem ft14rw_optical_fundamental_of_series {ρ : ℝ} (hρ : 0 < ρ) (κ : ℂ → ℂ)
    (k : ℕ → ℂ)
    (hk : ∀ s : ℝ, 0 ≤ s → s < ρ → Summable fun n => ‖k n‖ * s ^ n)
    (hκ : ∀ t ∈ ball (0 : ℂ) ρ, HasSum (fun n => k n * t ^ n) (κ t)) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ F := by
  have hk' : FT14RWDiscSummable k ρ := hk
  have h10 : ft14rwOdeCoeff k 1 0 0 = 1 := by simp only [ft14rwOdeCoeff]
  have h11 : ft14rwOdeCoeff k 1 0 1 = 0 := by simp only [ft14rwOdeCoeff]
  have h20 : ft14rwOdeCoeff k 0 1 0 = 0 := by simp only [ft14rwOdeCoeff]
  have h21 : ft14rwOdeCoeff k 0 1 1 = 1 := by simp only [ft14rwOdeCoeff]
  refine ⟨fun t => !![ft14rwSer (ft14rwOdeCoeff k 1 0) t, ft14rwSer (ft14rwOdeCoeff k 0 1) t;
    ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 1 0)) t,
    ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 0 1)) t],
    isOpen_ball, mem_ball_self hρ, ?_, ?_⟩
  · rw [Matrix.one_fin_two]
    ext r c
    fin_cases r <;> fin_cases c
    · simp [ft14rw_ser_zero, h10]
    · simp [ft14rw_ser_zero, h20]
    · simp [ft14rw_ser_zero, ft14rwShift, h11]
    · simp [ft14rw_ser_zero, ft14rwShift, h21]
  · intro t ht j
    have ht' : ‖t‖ < ρ := mem_ball_zero_iff.1 ht
    have hκt : κ t = ft14rwSer k t := ((hκ t ht).tsum_eq).symm
    fin_cases j
    · refine ⟨?_, ?_⟩
      · show HasDerivAt (ft14rwSer (ft14rwOdeCoeff k 1 0))
          (ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 1 0)) t) t
        exact ft14rw_hasDerivAt_ser (ft14rw_ode_disc hk' 1 0) ht'
      · show HasDerivAt (ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 1 0)))
          (-(κ t * ft14rwSer (ft14rwOdeCoeff k 1 0) t)) t
        rw [hκt, ← ft14rw_ode_second hk' 1 0 ht']
        exact ft14rw_hasDerivAt_ser (ft14rw_disc_shift (ft14rw_ode_disc hk' 1 0)) ht'
    · refine ⟨?_, ?_⟩
      · show HasDerivAt (ft14rwSer (ft14rwOdeCoeff k 0 1))
          (ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 0 1)) t) t
        exact ft14rw_hasDerivAt_ser (ft14rw_ode_disc hk' 0 1) ht'
      · show HasDerivAt (ft14rwSer (ft14rwShift (ft14rwOdeCoeff k 0 1)))
          (-(κ t * ft14rwSer (ft14rwOdeCoeff k 0 1) t)) t
        rw [hκt, ← ft14rw_ode_second hk' 0 1 ht']
        exact ft14rw_hasDerivAt_ser (ft14rw_disc_shift (ft14rw_ode_disc hk' 0 1)) ht'

private theorem ft14rw_optical_fundamental_ball {ρ : ℝ} (hρ : 0 < ρ) (κ : ℂ → ℂ)
    (hκ : DifferentiableOn ℂ κ (ball (0 : ℂ) ρ)) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ F := by
  have hP : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < ρ →
      HasFPowerSeriesOnBall κ (cauchyPowerSeries κ 0 R) 0 R := fun R hR hRρ =>
    (hκ.mono (closedBall_subset_ball hRρ)).hasFPowerSeriesOnBall hR
  let R₀ : ℝ≥0 := ⟨ρ / 2, by linarith⟩
  have hR₀ : (0 : ℝ≥0) < R₀ := by
    rw [← NNReal.coe_pos]
    show (0 : ℝ) < ρ / 2
    linarith
  have hR₀ρ : (R₀ : ℝ) < ρ := by
    show ρ / 2 < ρ
    linarith
  have hEq : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < ρ →
      cauchyPowerSeries κ 0 R = cauchyPowerSeries κ 0 R₀ := fun R hR hRρ =>
    (hP R hR hRρ).hasFPowerSeriesAt.eq_formalMultilinearSeries (hP R₀ hR₀ hR₀ρ).hasFPowerSeriesAt
  refine ft14rw_optical_fundamental_of_series hρ κ (cauchyPowerSeries κ 0 R₀).coeff ?_ ?_
  · intro s hs hsρ
    obtain ⟨s', hss', hs'ρ⟩ := exists_between hsρ
    have hs'0 : 0 < s' := lt_of_le_of_lt hs hss'
    let R' : ℝ≥0 := ⟨s', hs'0.le⟩
    have hR' : (0 : ℝ≥0) < R' := by
      rw [← NNReal.coe_pos]
      exact hs'0
    have heq := hEq R' hR' hs'ρ
    have hq0 : 0 ≤ s / s' := div_nonneg hs hs'0.le
    have hq1 : s / s' < 1 := (div_lt_one hs'0).2 hss'
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs _))
      (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left
        ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖κ (circleMap 0 s' θ)‖))
    have h1 := norm_cauchyPowerSeries_le κ 0 s' n
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef, ← heq]
    calc ‖cauchyPowerSeries κ 0 (R' : ℝ) n‖ * s ^ n
        ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖κ (circleMap 0 s' θ)‖) *
            |s'|⁻¹ ^ n * s ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hs n)
      _ = ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖κ (circleMap 0 s' θ)‖) *
            (s / s') ^ n := by
          rw [abs_of_pos hs'0, div_pow, inv_pow]
          ring
  · intro t ht
    obtain ⟨s, hts, hsρ⟩ := exists_between (mem_ball_zero_iff.1 ht)
    have hs0 : 0 < s := lt_of_le_of_lt (norm_nonneg t) hts
    let R : ℝ≥0 := ⟨s, hs0.le⟩
    have hR : (0 : ℝ≥0) < R := by
      rw [← NNReal.coe_pos]
      exact hs0
    have hmem : t ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      exact mem_ball_zero_iff.2 hts
    have h := (hP R hR hsρ).hasSum hmem
    rw [hEq R hR hsρ, zero_add] at h
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using h

private theorem ft14rw_fund_exists (ρ : ℝ) (κ : ℂ → ℂ) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ, 0 < ρ → DifferentiableOn ℂ κ (ball (0 : ℂ) ρ) →
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ F := by
  by_cases hρ : 0 < ρ
  · by_cases hκ : DifferentiableOn ℂ κ (ball (0 : ℂ) ρ)
    · obtain ⟨F, hF⟩ := ft14rw_optical_fundamental_ball hρ κ hκ
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨fun _ => 0, fun _ h => absurd h hκ⟩
  · exact ⟨fun _ => 0, fun h => absurd h hρ⟩

private def ft14rwChosenFund (ρ : ℝ) (κ : ℂ → ℂ) : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  Classical.choose (ft14rw_fund_exists ρ κ)

private theorem ft14rw_chosenFund_spec {ρ : ℝ} {κ : ℂ → ℂ} (hρ : 0 < ρ)
    (hκ : DifferentiableOn ℂ κ (ball (0 : ℂ) ρ)) :
    IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ (ft14rwChosenFund ρ κ) :=
  Classical.choose_spec (ft14rw_fund_exists ρ κ) hρ hκ

end FT14RWDisc

open FixedTangent CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology

private theorem ft14rw_jetLift_zero (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  show (coefficientPolynomial M a).eval 0 = residue M a
  conv_rhs => rw [← coefficientPolynomial_represents M a]
  rw [residue_mk]

private theorem ft14rw_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem ft14rw_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft14rw_jetTrunc_zero (h_hom : T_6_jet_trunc_ring_hom) (M : ℕ) :
    jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [(h_hom M (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const
    analyticAt_const).2.2 0, map_zero]

private theorem ft14rw_residue_logAction (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M)
    (w : P9Pt) : residue M (generationLogAction M h f w) = 0 := by
  unfold generationLogAction
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]

private theorem ft14rw_residue_pointFromLog (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart)
    (z : P9Pt) (q : Fin 5) :
    residue M (generationPointFromLog M h i j z q) = k5Transition i j z q := by
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      residue M (algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) *
        ((generationLogAction M h)^[k + 1]) (fun w => algebraMap ℂ _ (w q))
          (k5Transition i j z)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, Function.iterate_succ_apply', ft14rw_residue_logAction, mul_zero]
  rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one, one_mul]
  simpa using (residue M).commutes (k5Transition i j z q)

private theorem ft14rw_stage_point_residue (h_coc : T_5_flat_charts_cocycle)
    {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r) (hann : FT4OverlapInAnnulus C r) :
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z := by
  have hov : ∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j := by
    intro i j z hz
    obtain ⟨a2, a4⟩ := hann i j z hz
    have hr0 : (0 : ℝ) < r⁻¹ := inv_pos.2 (by linarith)
    exact ⟨fun hne1 => norm_pos_iff.1 (hr0.trans (a4 hne1)),
      fun hne2 => norm_pos_iff.1 (hr0.trans (a2 hne2))⟩
  refine ⟨hov, fun i j z hz => ?_⟩
  obtain ⟨-, hopen, hdiag, -, -, hinv, -⟩ := hfin
  have hres_eq : ∀ u : P9Pt, ft4PolyTransition C.point 0 i j u =
      fun q => residue (N + 1) (C.point i j u q) :=
    fun u => funext fun q => ft14rw_jetLift_zero (N + 1) _
  rw [hres_eq z]
  by_cases hij : i = j
  · subst hij
    funext q
    have hzq : z ∈ C.chart i := (hopen i i).2 hz
    rw [(hdiag i).2 z hzq q]
    have htr : k5Transition i i z = z := by
      unfold k5Transition
      simp
    rw [htr]
    simpa using (residue (N + 1)).commutes (z q)
  · by_cases hpi : P.independent i j
    · funext q
      rw [hind i j hpi z hz q]
      exact ft14rw_residue_pointFromLog (N + 1) (C.logCoeff i j) i j z q
    · have hpji : P.independent j i := (hP.2.2.1 j i (Ne.symm hij)).2 hpi
      let w : P9Pt := fun q => residue (N + 1) (C.point i j z q)
      obtain ⟨hw_ov, hcomp⟩ := hinv i j z hz
      have hji : k5Transition j i w = z := by
        funext q
        have hcq := congrArg (residue (N + 1)) (hcomp q)
        have hL : residue (N + 1) (generationPointComp (N + 1) (C.point j i)
            (C.point i j) z q) = k5Transition j i w q := by
          unfold generationPointComp
          rw [ft14rw_residue_jetTrunc]
          have hw' : (fun s => jetLift (N + 1) (C.point i j z s) 0) = w :=
            funext fun s => ft14rw_jetLift_zero (N + 1) _
          rw [hw', ft14rw_jetLift_zero, hind j i hpji w hw_ov q]
          exact ft14rw_residue_pointFromLog (N + 1) (C.logCoeff j i) j i w q
        have hR : residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) = z q := by
          simpa using (residue (N + 1)).commutes (z q)
        exact hL.symm.trans (hcq.trans hR)
      have hcoc := (h_coc.2.1 j i w (hov j i w hw_ov)).2
      rw [hji] at hcoc
      exact hcoc.symm

private theorem ft14rw_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem ft14rw_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem ft14rw_dirProj_in_ball (h_coc : T_5_flat_charts_cocycle)
    {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_dir : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r_dir) (hann : FT4OverlapInAnnulus C r_dir)
    (i j : K5Chart) (f : K5Dir → ℂ) (q : K5Dir) (hq : ‖q‖ < r_dir)
    (hz : k5Jet1 f q ∈ C.overlap i j) :
    k5DirProj (ft4PolyTransition C.point 0 i j) f q ∈ ball (0 : K5Dir) r_dir := by
  have hr0 : 0 < r_dir := by linarith
  have hφ0 := (ft14rw_stage_point_residue h_coc C hP hfin hind hdir hann).2 i j _ hz
  obtain ⟨a2, a4⟩ := hann i j _ hz
  rw [mem_ball_zero_iff]
  refine (pi_norm_lt_iff hr0).2 fun m => ?_
  have h0 : ‖k5Transition i j (k5Jet1 f q) 2‖ < r_dir := by
    rw [ft14rw_k5Transition_2]
    split_ifs with h2
    · exact (norm_le_pi_norm q 0).trans_lt hq
    · have hpos : 0 < ‖(k5Jet1 f q) 2‖ := (inv_pos.2 hr0).trans (a2 h2)
      rw [norm_inv]
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h1 := mul_lt_mul_of_pos_right (a2 h2) hr0
      rwa [inv_mul_cancel₀ hr0.ne'] at h1
  have h1 : ‖k5Transition i j (k5Jet1 f q) 4‖ < r_dir := by
    rw [ft14rw_k5Transition_4]
    split_ifs with h4
    · exact (norm_le_pi_norm q 1).trans_lt hq
    · have hpos : 0 < ‖(k5Jet1 f q) 4‖ := (inv_pos.2 hr0).trans (a4 h4)
      rw [norm_inv]
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h2 := mul_lt_mul_of_pos_right (a4 h4) hr0
      rwa [inv_mul_cancel₀ hr0.ne'] at h2
  have hdp : k5DirProj (ft4PolyTransition C.point 0 i j) f q =
      ![k5Transition i j (k5Jet1 f q) 2, k5Transition i j (k5Jet1 f q) 4] := by
    unfold k5DirProj
    rw [hφ0]
  rw [hdp]
  fin_cases m
  · exact h0
  · exact h1

private theorem ft14rw_jetLift_eq_sum (h_jcb : T_5_jet_coeff_basic)
    (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (h_jcb M).2.2.1 a k hk

private theorem ft14rw_polyLift_analyticAt_any
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) (ε₀ : ℂ) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (ε₀, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => ft14rw_jetLift_eq_sum h_jcb M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    h_osg E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (ε₀, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := fun p : ℂ × E => p.2) hc
      analyticAt_snd
  have h2 : AnalyticAt ℂ (fun p : ℂ × E => p.1 ^ l) (ε₀, z) := analyticAt_fst.pow l
  exact h1.mul h2

private theorem ft14rw_polyLift_diffOn
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) :
    DifferentiableOn ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (Set.univ ×ˢ U) :=
  fun p hp =>
    (ft14rw_polyLift_analyticAt_any h_osg h_jcb hU f hf p.1 hp.2).differentiableAt.differentiableWithinAt

private theorem ft14rw_fderiv_flat (i : K5Chart) (q : K5Dir) (x : MPt) :
    fderiv ℂ (fun y => ft2FlatScalar i y q) x = ft2ScalarCLM i q := by
  have e : (fun y => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  rw [e]
  exact (ft2ScalarCLM i q).fderiv

private theorem ft14rw_metric_mulVec_ft2RayDir (i : K5Chart) (z : P9Pt) :
    FixedTangent.metric *ᵥ ft2RayDir i z =
      fun j => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4] := by
  funext ⟨a, b⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      FixedTangent.metric, epsilonLower, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar,
      p1Hat, p1Other]

private theorem ft14rw_vel_eq_ft2RayDir (i : K5Chart) (z : P9Pt) :
    (FixedTangent.metric)⁻¹ *ᵥ (fun j => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4]) =
      ft2RayDir i z := by
  rw [← ft14rw_metric_mulVec_ft2RayDir i z, Matrix.mulVec_mulVec,
    Matrix.inv_eq_right_inv metric_mul_self, metric_mul_self, Matrix.one_mulVec]

private theorem ft14rw_readoutRayBase_subset_chart {N : ℕ} (C : GenerationStage (N + 1))
    (T : SourceStageReadout) (hfin : IsFiniteContactStage C)
    (hraw : ∀ i j z, (match T.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point 0 i j z)
    (i : K5Chart) : readoutRayBase C T i ⊆ C.chart i := by
  intro w hw
  rcases hw with (hch | hov) | him
  · exact hch
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hov
    exact (hfin.2.1 i j).2 hj
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 him
    obtain ⟨z, hz, hw_eq⟩ := hj
    rcases hT0 : T.lift.raw 0 with ⟨_, _, φ, _, _, _, _, _, _, _, _⟩
    have hraw' : φ j i z = ft4PolyTransition C.point 0 j i z := by
      have h0 := hraw j i z
      rw [hT0] at h0
      exact h0
    rw [hT0] at hw_eq
    have hw' : w = fun q => residue (N + 1) (C.point j i z q) :=
      hw_eq.trans (hraw'.trans (funext fun q => ft14rw_jetLift_zero (N + 1) _))
    rw [hw']
    exact (hfin.2.1 i j).2 (hfin.2.2.2.2.2.1 j i z hz).1

private theorem ft14rw_rayBuildHyp_of_clean
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic) (h_hom : T_6_jet_trunc_ring_hom)
    {N : ℕ} (C : GenerationStage (N + 1))
    (auxMetric : ℂ → MetricField) {r_pt r_dir ρ₀ : ℝ} (hdir : 1 < r_dir) (hρ0 : 0 < ρ₀)
    (hhol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => C.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat : ∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q)
    (heik : ∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε =>
        ∑ a : Index, fderiv ℂ (fun y' => ft4GraphLift C.graph ε i y' q) y (Pi.single a 1) *
          ∑ b : Index, (auxMetric ε y)⁻¹ a b *
            fderiv ℂ (fun y' => ft4GraphLift C.graph ε i y' q) y (Pi.single b 1)) = 0)
    (hAuxBall : ∀ r0 : ℝ, 0 < r0 → r0 < r_pt →
      ∃ R0 : ℝ, 0 < R0 ∧
        (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
          (ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0)) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2).det ≠ 0) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2)ᵀ = auxMetric q.1 q.2) ∧
        ∀ y ∈ ball (0 : MPt) r0, auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (z : P9Pt)
    (hz2 : ‖z 2‖ < r_dir) (hz4 : ‖z 4‖ < r_dir)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < r_pt) :
    FT14RayBuildHyp (N + 1) i auxMetric (fun e => ft4GraphLift C.graph e i) z (2 * ρ₀) := by
  let B : ℝ := ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  let r : ℝ := (B + r_pt) / 2
  let r0 : ℝ := (r + r_pt) / 2
  have hBr : B < r := by dsimp only [r, B]; linarith
  have hrr0 : r < r0 := by dsimp only [r0, r, B]; linarith
  have hr0_pos : 0 < r0 := by linarith
  have hr0_lt : r0 < r_pt := by dsimp only [r0, r, B]; linarith
  have hq_lt : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
    (pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption
  let sθ : ℝ := r_dir - ‖(![z 2, z 4] : K5Dir)‖
  have hsθ : 0 < sθ := by linarith
  have hsθ_sub : ball (![z 2, z 4] : K5Dir) sθ ⊆ ball (0 : K5Dir) r_dir := by
    intro q hq
    rw [mem_ball_zero_iff]
    have h1 : ‖q - ![z 2, z 4]‖ < sθ := by simpa only [mem_ball, dist_eq_norm] using hq
    calc ‖q‖ = ‖(q - ![z 2, z 4]) + ![z 2, z 4]‖ := by congr 1; abel
      _ ≤ ‖q - ![z 2, z 4]‖ + ‖(![z 2, z 4] : K5Dir)‖ := norm_add_le _ _
      _ < r_dir := by linarith
  obtain ⟨R0, hR0, ha_diff, ha_det, ha_sym, ha_flat⟩ := hAuxBall r0 hr0_pos hr0_lt
  refine ⟨0, R0, r0, r, sθ, hR0, hrr0, by linarith, hsθ, ?_, ha_diff, ha_det, ha_sym, ha_flat,
    ?_, ?_, ?_⟩
  · exact (ft14rw_polyLift_diffOn h_osg h_jcb (isOpen_ball.prod isOpen_ball)
      (fun p : MPt × K5Dir => C.graph i p.1 p.2) (hhol i)).mono
      (Set.prod_mono (Set.subset_univ _) (Set.prod_mono (ball_subset_ball hr0_lt.le) hsθ_sub))
  · intro y hy q
    show jetLift (N + 1) (C.graph i y q) 0 = ft2FlatScalar i y q
    rw [ft14rw_jetLift_zero, hflat i y (ball_subset_ball hr0_lt.le hy) q]
  · rw [h_tz.2.2.2.1, sub_zero]
    exact hBr
  · intro y hy q hq
    rw [ft14rw_jetTrunc_zero h_hom]
    exact heik i y (ball_subset_ball hr0_lt.le hy) q (hsθ_sub hq)

private theorem ft14rw_rayStartHyp_of_clean
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {N : ℕ} (C : GenerationStage (N + 1))
    (L : RawSourceOpticalLift) (auxMetric : ℂ → MetricField) {r_pt r_dir ρ₀ : ℝ}
    (hdir : 1 < r_dir) (hρ0 : 0 < ρ₀)
    (hLgraph : L.graph = ft4GraphLift C.graph) (hLaux : L.auxMetric = auxMetric)
    (hhol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => C.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat : ∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q)
    (hAuxBall : ∀ r0 : ℝ, 0 < r0 → r0 < r_pt →
      ∃ R0 : ℝ, 0 < R0 ∧
        (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
          (ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0)) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2).det ≠ 0) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2)ᵀ = auxMetric q.1 q.2) ∧
        ∀ y ∈ ball (0 : MPt) r0, auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (z : P9Pt)
    (hz2 : ‖z 2‖ < r_dir) (hz4 : ‖z 4‖ < r_dir)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < r_pt) :
    FT14RayStartHyp L i (fun _ => 2 * ρ₀) z := by
  let B : ℝ := ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  let r : ℝ := (B + r_pt) / 2
  let r0 : ℝ := (r + r_pt) / 2
  have hBr : B < r := by dsimp only [r, B]; linarith
  have hrr0 : r < r0 := by dsimp only [r0, r, B]; linarith
  have hr0_pos : 0 < r0 := by linarith
  have hr0_lt : r0 < r_pt := by dsimp only [r0, r, B]; linarith
  have hq_lt : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
    (pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption
  obtain ⟨R0_aux, hR0_aux, ha_diff, ha_det, -, ha_flat⟩ := hAuxBall r0 hr0_pos hr0_lt
  let R0 : ℝ := min R0_aux (r_dir - ‖(![z 2, z 4] : K5Dir)‖)
  have hR0 : 0 < R0 := lt_min hR0_aux (by linarith)
  have hR0_le : R0 ≤ R0_aux := min_le_left _ _
  have hvel0 : ft11RayField L i (0, z) 0 = ft2RayDir i z := by
    unfold ft11RayField ft9RayFieldOf
    dsimp only
    rw [hLaux, hLgraph]
    have haux0 : auxMetric 0 0 = FixedTangent.metric := ha_flat 0 (mem_ball_self hr0_pos)
    rw [haux0]
    have hxq : (fun y' => ft4GraphLift C.graph 0 i y' ![z 2, z 4]) =ᶠ[𝓝 (0 : MPt)]
        fun y' => ft2FlatScalar i y' ![z 2, z 4] := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < r_pt))] with y' hy'
      show jetLift (N + 1) (C.graph i y' ![z 2, z 4]) 0 = _
      rw [ft14rw_jetLift_zero, hflat i y' hy']
    have hfd : (fun j : Index =>
        fderiv ℂ (fun y' => ft4GraphLift C.graph 0 i y' ![z 2, z 4]) 0 (Pi.single j 1)) =
        fun j : Index => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4] := by
      funext j
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq, ft14rw_fderiv_flat]
      simp [ft2ScalarCLM, ft2FlatScalar]
    rw [hfd]
    exact ft14rw_vel_eq_ft2RayDir i z
  refine ⟨0, FixedTangent.metric, R0, r0, r, 2 * ρ₀, 2 * ρ₀, hR0, hrr0, by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  · rw [hLgraph]
    have hmap : DifferentiableOn ℂ
        (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) :
          ℂ × MPt × K5Dir)) ((ball (0 : ℂ) R0 ×ˢ ball z R0) ×ˢ ball (0 : MPt) r0) := by
      have hd0 : Differentiable ℂ (fun p : (ℂ × P9Pt) × MPt => p.1.2 2) :=
        Differentiable.comp (g := fun w : P9Pt => w 2) (f := fun p : (ℂ × P9Pt) × MPt => p.1.2)
          (differentiable_apply (2 : Fin 5)) (differentiable_snd.comp differentiable_fst)
      have hd1 : Differentiable ℂ (fun p : (ℂ × P9Pt) × MPt => p.1.2 4) :=
        Differentiable.comp (g := fun w : P9Pt => w 4) (f := fun p : (ℂ × P9Pt) × MPt => p.1.2)
          (differentiable_apply (4 : Fin 5)) (differentiable_snd.comp differentiable_fst)
      have hdir_diff : Differentiable ℂ (fun p : (ℂ × P9Pt) × MPt =>
          (![p.1.2 2, p.1.2 4] : K5Dir)) := by
        refine differentiable_pi.2 fun m => ?_
        fin_cases m
        · exact hd0
        · exact hd1
      exact ((differentiable_fst.comp differentiable_fst).prodMk
        (differentiable_snd.prodMk hdir_diff)).differentiableOn
    have hmaps : Set.MapsTo
        (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) :
          ℂ × MPt × K5Dir))
        ((ball (0 : ℂ) R0 ×ˢ ball z R0) ×ˢ ball (0 : MPt) r0)
        (Set.univ ×ˢ (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) := by
      intro p hp
      refine Set.mk_mem_prod (Set.mem_univ _) (Set.mk_mem_prod (ball_subset_ball hr0_lt.le hp.2) ?_)
      rw [mem_ball_zero_iff]
      have hw : ‖p.1.2 - z‖ < R0 := by simpa only [mem_ball, dist_eq_norm] using hp.1.2
      have hdiff_le : ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]‖ ≤ ‖p.1.2 - z‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_
        fin_cases m
        · exact norm_le_pi_norm (p.1.2 - z) 2
        · exact norm_le_pi_norm (p.1.2 - z) 4
      have hR0_dir : R0 ≤ r_dir - ‖(![z 2, z 4] : K5Dir)‖ := min_le_right _ _
      calc ‖(![p.1.2 2, p.1.2 4] : K5Dir)‖
          = ‖((![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]) + ![z 2, z 4]‖ := by congr 1; abel
        _ ≤ ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]‖ + ‖(![z 2, z 4] : K5Dir)‖ :=
            norm_add_le _ _
        _ < r_dir := by linarith
    exact (ft14rw_polyLift_diffOn h_osg h_jcb (isOpen_ball.prod isOpen_ball)
      (fun p : MPt × K5Dir => C.graph i p.1 p.2) (hhol i)).comp hmap hmaps
  · intro a b
    rw [hLaux]
    exact (ha_diff a b).mono (Set.prod_mono (ball_subset_ball hR0_le) subset_rfl)
  · intro q hq
    rw [hLaux]
    exact ha_det q (Set.prod_mono (ball_subset_ball hR0_le) subset_rfl hq)
  · intro y hy
    rw [hLaux]
    exact ha_flat y hy
  · intro y hy q
    rw [hLgraph]
    show jetLift (N + 1) (C.graph i y q) 0 = ft2FlatScalar i y q
    rw [ft14rw_jetLift_zero, hflat i y (ball_subset_ball hr0_lt.le hy) q]
  · rw [h_tz.2.2.2.1, hvel0, sub_zero]
    exact hBr

private theorem ft14rw_transition_clause {M : ℕ} (C : GenerationStage M)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ℂ → K5Chart → P9Pt → Fin 6 → ℂ)
    {r_pt r_dir : ℝ}
    (hlaw : FT4FiveCoordinateLaw C C.graph (ball (0 : MPt) r_pt) r_dir)
    (hann : FT4OverlapInAnnulus C r_dir) :
    ∀ i j, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir, ‖q‖ < r_dir →
      k5Jet1 (ft4GraphLift C.graph 0 i x) q ∈ C.overlap i j → ∀ m : Fin 5,
      jetTrunc M (fun ε => match ft14CoreRaw c G H I Y T (ft4PolyTransition C.point) ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j (k5Jet1 (ft4GraphLift C.graph ε i x) q) m) =
      jetTrunc M (fun ε => match ft14CoreRaw c G H I Y T (ft4PolyTransition C.point) ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          k5Jet1 (ft4GraphLift C.graph ε j x) (k5DirProj (φ i j) (ft4GraphLift C.graph ε i x) q) m) := by
  intro i j x hx q hq hz m
  have hq' : (![q 0, q 1] : K5Dir) = q := by
    funext k
    fin_cases k <;> rfl
  have hz2 : (k5Jet1 (ft4GraphLift C.graph 0 i x) q) 2 = q 0 := rfl
  have hz4 : (k5Jet1 (ft4GraphLift C.graph 0 i x) q) 4 = q 1 := rfl
  obtain ⟨a2, a4⟩ := hann i j _ hz
  have n0 : ‖q 0‖ < r_dir := (norm_le_pi_norm q 0).trans_lt hq
  have n1 : ‖q 1‖ < r_dir := (norm_le_pi_norm q 1).trans_lt hq
  have hp : (q 0, q 1) ∈ p1p1Overlap r_dir i.swap j.swap :=
    ⟨⟨n0, fun h => lt_of_lt_of_eq (a2 h) (congrArg (fun w : ℂ => ‖w‖) hz2)⟩,
      ⟨n1, fun h => lt_of_lt_of_eq (a4 h) (congrArg (fun w : ℂ => ‖w‖) hz4)⟩⟩
  have h := hlaw x hx i.swap j.swap (q 0, q 1) hp m
  simp only [Prod.swap_swap] at h
  rw [hq'] at h
  exact h

private theorem ft14rw_abstractRayFn_def (L : RawSourceOpticalLift) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    ft14AbstractRayFn L ρ ε i z =
      ft11Sel (ft11RayField L i (ε, z)) (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z) := rfl

private theorem ft14rw_abstractRayFn_eq_ft9 (L : RawSourceOpticalLift) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    ft14AbstractRayFn L ρ ε i z =
      ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4])
        (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z) := rfl

theorem S_5_ft14_stage_ray_wire_v1_v1
    (h_hit : T_5_ft14_hit_landing_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_fund : T_5_ft10_fund_ray_clauses_v1)
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_osg : T_holo_osgood)
    (h_jcb : T_5_jet_coeff_basic)
    (h_coc : T_5_flat_charts_cocycle)
    (h_jtl : T_6_jet_trunc_lift)
    (h_hom : T_6_jet_trunc_ring_hom) :
    T_5_ft14_stage_ray_wire_v1 := by
  intro N P C r_pt r_dir ρ₀ auxMetric rawMetric d c G H I Y T
    hP hfin hind hr_pt hdir hlaw hann hhol hflat heik hfit hDen hBun hAuxBall hAuxPt
    hRawSym hRawFlat
  obtain ⟨hρ0, hfit_ch, hfit_hit⟩ := hfit
  obtain ⟨hBuildTo11, hStartTo11, hStageRes, hRayClauses, hHitLand⟩ := h_hit
  obtain ⟨hov_k5, hφ0_eq⟩ := hStageRes C hP hfin hind hdir hann
  obtain ⟨-, hopen, -, -, hhol_pt, -, -⟩ := id hfin
  let ρ : K5Chart → P9Pt → ℝ := fun _ _ => ρ₀
  let L0 : RawSourceOpticalLift :=
    { raw := ft14CoreRaw c G H I Y T (ft4PolyTransition C.point)
      graph := ft4GraphLift C.graph
      density := d
      auxMetric := auxMetric
      rawMetric := rawMetric
      rayPoint := fun _ _ _ _ => 0
      rayDir := fun _ _ z _ => (z 2, z 4)
      hitTime := fun _ _ _ _ => 0
      fundamental := fun _ _ _ _ => 1 }
  let rayPoint : ℂ → K5Chart → P9Pt → ℂ → MPt := ft14AbstractRayFn L0 ρ
  let hitTime : ℂ → K5Chart → K5Chart → P9Pt → ℂ := ft14AbstractHitTime L0 C.point ρ
  let L1 : RawSourceOpticalLift := { L0 with rayPoint := rayPoint, hitTime := hitTime }
  let optPot : ℂ → K5Chart → P9Pt → ℂ → ℂ := fun ε i z t =>
    (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
      generationRicci (L1.auxMetric ε) (L1.rayPoint ε i z t) a b *
        deriv (L1.rayPoint ε i z) t a * deriv (L1.rayPoint ε i z) t b
  let Fch : ℂ → K5Chart → ℂ → P9Pt → P57Matrix ℂ :=
    fun ε i t z => ft14rwChosenFund ρ₀ (optPot ε i z) t
  let Lfin : RawSourceOpticalLift := { L1 with fundamental := Fch }
  let R : SourceStageReadout :=
    { pointRadius := r_pt
      directionRadius := r_dir
      lift := Lfin
      rayDomain := fun _ _ => ball (0 : ℂ) ρ₀ }
  have hBuild_chart : ∀ i, ∀ z ∈ C.chart i,
      FT14RayBuildHyp (N + 1) i L0.auxMetric (fun e => L0.graph e i) z (2 * ρ₀) := by
    intro i z hz
    obtain ⟨hz2, hz4, htube⟩ := hfit_ch i z hz
    exact ft14rw_rayBuildHyp_of_clean h_tz h_osg h_jcb h_hom C auxMetric hdir hρ0 hhol hflat heik
      hAuxBall i z hz2 hz4 htube
  have hStart_chart : ∀ i, ∀ z ∈ C.chart i,
      FT14RayStartHyp L0 i (fun _ => 2 * ρ₀) z := by
    intro i z hz
    obtain ⟨hz2, hz4, htube⟩ := hfit_ch i z hz
    exact ft14rw_rayStartHyp_of_clean h_tz h_osg h_jcb C L0 auxMetric hdir hρ0 rfl rfl hhol hflat
      hAuxBall i z hz2 hz4 htube
  have hRay_chart : ∀ i, ∀ z ∈ C.chart i,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
        metricPair (L1.auxMetric ε (L1.rayPoint ε i z t)) (deriv (L1.rayPoint ε i z) t) v =
        fderiv ℂ (fun y => L1.graph ε i y ![z 2, z 4]) (L1.rayPoint ε i z t) v) ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ m : Fin 5,
        jetTrunc (N + 1) (fun ε => k5Jet1 (L1.graph ε i (L1.rayPoint ε i z t)) ![z 2, z 4] m) =
          jetTrunc (N + 1) (fun _ => z m)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableOn ℂ (optPot ε i z) (ball (0 : ℂ) ρ₀)) := by
    intro i z hz
    obtain ⟨hB11, -, hinc0⟩ := hBuildTo11 (hBuild_chart i z hz)
    obtain ⟨-, hvel, hinc, hpot⟩ := hRayClauses (N + 1) L1 i z
      (fun ε => ft14InitPoint (L0.graph ε i) i z) ρ₀ hB11
      (fun ε => ft14rw_abstractRayFn_eq_ft9 L0 ρ ε i z) hinc0
    exact ⟨hvel, hinc, hpot⟩
  have hland_all : ∀ i j, ∀ z ∈ C.overlap i j,
      hitTime 0 i j z = ft2HitTime i j z ∧
      AnalyticAt ℂ (fun ε => hitTime ε i j z) 0 ∧
      ∀ b : Index,
        jetTrunc (N + 1) (fun ε => rayPoint ε i z (hitTime ε i j z) b) =
        jetTrunc (N + 1) (fun ε => rayPoint ε j (ft4PolyTransition C.point ε i j z) 0 b) := by
    intro i j z hz
    have hzc : z ∈ C.chart i := (hfin.2.1 i j).2 hz
    obtain ⟨hz2, hz4, -⟩ := hfit_ch i z hzc
    have hw_ov : ft4PolyTransition C.point 0 i j z ∈ C.overlap j i := by
      have hres : ft4PolyTransition C.point 0 i j z =
          fun q => residue (N + 1) (C.point i j z q) :=
        funext fun q => ft14rw_jetLift_zero (N + 1) _
      rw [hres]
      exact (hfin.2.2.2.2.2.1 i j z hz).1
    have hwc : ft4PolyTransition C.point 0 i j z ∈ C.chart j := (hfin.2.1 j i).2 hw_ov
    obtain ⟨-, -, hw_tube⟩ := hfit_ch j _ hwc
    have hball_w : ft14FlatBase j (ft4PolyTransition C.point 0 i j z) ∈ ball (0 : MPt) r_pt := by
      rw [h_tz.2.2.2.1, mem_ball_zero_iff]
      have hnn : 0 ≤ (2 * ρ₀) * ‖ft2RayDir j (ft4PolyTransition C.point 0 i j z)‖ :=
        mul_nonneg (by positivity) (norm_nonneg _)
      linarith
    exact hHitLand C L0 r_pt r_dir ρ i j z rfl hz (fun a b => (hopen a b).1) hhol_pt
      (hov_k5 i j z hz) (hφ0_eq i j z hz) hlaw hann (hBuild_chart i z hzc)
      (hfit_hit i j z hz) hz2 hz4 (hStart_chart j _ hwc) hball_w
  have hFund_chart : ∀ i, ∀ z ∈ C.chart i, ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (optPot ε i z)
        (fun t => Lfin.fundamental ε i t z) := by
    intro i z hz
    have hpot := (hRay_chart i z hz).2.2
    exact hpot.mono fun ε hε => ft14rw_chosenFund_spec hρ0 hε
  refine ⟨R, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hRawSym, hRawFlat, ?_, ?_,
    hFund_chart⟩
  · refine ⟨hr_pt, hdir, ?_, ?_, ?_⟩
    · refine ⟨fun i x _ q _ => (h_jtl (N + 1) (C.graph i x q)).symm,
        fun x hx => ⟨(hAuxPt x hx).1, (hAuxPt x hx).2.2.2.1, (hAuxPt x hx).2.2.2.2.1⟩,
        ft14rw_transition_clause C c G H I Y T hlaw hann,
        fun x hx => ⟨(hDen x hx).2.2, (hAuxPt x hx).2.2.2.2.2⟩,
        fun _ _ _ _ => rfl,
        fun i j z hz => ?_⟩
      have hzc : z ∈ C.chart i := (hfin.2.1 i j).2 hz
      obtain ⟨hvel, hinc, -⟩ := hRay_chart i z hzc
      obtain ⟨hτ0, -, hτland⟩ := hland_all i j z hz
      refine ⟨?_, (convex_ball (0 : ℂ) ρ₀).isPreconnected, hinc, fun t ht v => ?_, hτland,
        hFund_chart i z hzc⟩
      · show hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀
        rw [hτ0, mem_ball_zero_iff]
        exact hfit_hit i j z hz
      · exact ft14rw_jetTrunc_congr (N + 1) (hvel.mono fun ε hε => hε t ht v)
    · intro x hx
      exact ⟨(hDen x hx).1, (hAuxPt x hx).2.2.1⟩
    · intro i j z hz q
      show AnalyticAt ℂ (fun p : ℂ × P9Pt => jetLift (N + 1) (C.point i j p.2 q) p.1) (0, z) ∧
        C.point i j z q = jetTrunc (N + 1) (fun ε => jetLift (N + 1) (C.point i j z q) ε)
      exact ⟨ft14rw_polyLift_analyticAt_any h_osg h_jcb (hopen i j).1 (fun w => C.point i j w q)
        (hhol_pt i j q) 0 hz, (h_jtl (N + 1) (C.point i j z q)).symm⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x hx q hq
      exact ft14rw_polyLift_analyticAt_any h_osg h_jcb (isOpen_ball.prod isOpen_ball)
        (fun p : MPt × K5Dir => C.graph i p.1 p.2) (hhol i) 0
        (Set.mk_mem_prod hx (mem_ball_zero_iff.2 hq))
    · intro i j x hx q hq hov'
      exact ft14rw_polyLift_analyticAt_any h_osg h_jcb (isOpen_ball.prod isOpen_ball)
        (fun p : MPt × K5Dir => C.graph j p.1 p.2) (hhol j) 0
        (Set.mk_mem_prod hx
          (ft14rw_dirProj_in_ball h_coc C hP hfin hind hdir hann i j _ q hq hov'))
    · intro x hx a b
      exact (hAuxPt x hx).2.1 a b
    · intro i z hz t ht
      have hzc : z ∈ C.chart i :=
        ft14rw_readoutRayBase_subset_chart C R hfin (fun _ _ _ => rfl) i (Set.mem_union_left _ hz)
      obtain ⟨hst11, -⟩ := hStartTo11 (hStart_chart i z hzc)
      obtain ⟨-, -, -, htime⟩ := h_core.2.2.2.1 L0 i
        (fun q => ft14InitPoint (L0.graph q.1 i) i q.2) (fun _ => 2 * ρ₀) z hst11
      have hρ2 : ρ₀ < 2 * ρ₀ := by linarith
      have ht1 : t ∈ ball (0 : ℂ) ρ₀ := ht
      have ht2 : t ∈ ball (0 : ℂ) (2 * ρ₀) := ball_subset_ball hρ2.le ht1
      have hκ : ∀ ε t', optPot ε i z t' =
          (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            generationRicci (L0.auxMetric ε)
              (ft11Sel (ft11RayField L0 i (ε, z))
                (ft14InitPoint (L0.graph ε i) i z) (2 * ρ₀) t') a b *
              deriv (ft11Sel (ft11RayField L0 i (ε, z))
                (ft14InitPoint (L0.graph ε i) i z) (2 * ρ₀)) t' a *
              deriv (ft11Sel (ft11RayField L0 i (ε, z))
                (ft14InitPoint (L0.graph ε i) i z) (2 * ρ₀)) t' b := by
        intro ε t'
        show (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            generationRicci (L0.auxMetric ε) (ft14AbstractRayFn L0 ρ ε i z t') a b *
              deriv (ft14AbstractRayFn L0 ρ ε i z) t' a *
              deriv (ft14AbstractRayFn L0 ρ ε i z) t' b = _
        rw [ft14rw_abstractRayFn_def]
      obtain ⟨hgx, hfund⟩ := h_fund.2.2.1 L0 i
        (fun q => ft14InitPoint (L0.graph q.1 i) i q.2) (fun _ => 2 * ρ₀) z hst11
        (fun ε t' => optPot ε i z t') hκ hρ0 hρ2
        (fun κ0 hκ0 => ft14rw_optical_fundamental_ball (by linarith) κ0 hκ0)
        (fun ε t' => Fch ε i t' z)
        (fun ε hd => ft14rw_chosenFund_spec hρ0 hd)
      obtain ⟨hg, hax⟩ := hgx t ht2
      refine ⟨fun b => ?_, analyticAt_const, fun q r => hfund t ht1 q r, ?_, ?_⟩
      · have hf : (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b) =
            fun v : ℂ × ℂ => ft11Sel (ft11RayField L0 i (v.1, z))
              (ft14InitPoint (L0.graph v.1 i) i z) (2 * ρ₀) v.2 b :=
          funext fun v => congrFun (congrFun (ft14rw_abstractRayFn_def L0 ρ v.1 i z) v.2) b
        rw [hf]
        exact htime t ht2 b
      · show AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => L0.graph v.1 i v.2.1 v.2.2)
          (0, ft14AbstractRayFn L0 ρ 0 i z t, ![z 2, z 4])
        rw [ft14rw_abstractRayFn_def]
        exact hg
      · intro a b
        show AnalyticAt ℂ (fun v : ℂ × MPt => L0.auxMetric v.1 v.2 a b)
          (0, ft14AbstractRayFn L0 ρ 0 i z t)
        rw [ft14rw_abstractRayFn_def]
        exact hax a b
    · intro i z hz
      have hzc : z ∈ C.chart i :=
        ft14rw_readoutRayBase_subset_chart C R hfin (fun _ _ _ => rfl) i hz
      obtain ⟨-, -, htube⟩ := hfit_ch i z hzc
      obtain ⟨hst11, hinit0⟩ := hStartTo11 (hStart_chart i z hzc)
      obtain ⟨-, hsel0, hstartA, -⟩ := h_core.2.2.2.1 L0 i
        (fun q => ft14InitPoint (L0.graph q.1 i) i q.2) (fun _ => 2 * ρ₀) z hst11
      refine ⟨fun b => ?_, ?_⟩
      · have hf : (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) =
            fun v : ℂ × P9Pt × ℂ => ft11Sel (ft11RayField L0 i (v.1, v.2.1))
              (ft14InitPoint (L0.graph v.1 i) i v.2.1) (2 * ρ₀) v.2.2 b :=
          funext fun v => congrFun (congrFun (ft14rw_abstractRayFn_def L0 ρ v.1 i v.2.1) v.2.2) b
        rw [hf]
        exact hstartA b
      · have h0 : R.lift.rayPoint 0 i z 0 = ft2RayBase i z := by
          show ft14AbstractRayFn L0 ρ 0 i z 0 = ft2RayBase i z
          rw [ft14rw_abstractRayFn_def, hsel0, hinit0, h_tz.2.2.2.1]
        rw [h0]
        have hball0 : ft2RayBase i z ∈ ball (0 : MPt) r_pt := by
          rw [mem_ball_zero_iff]
          have hnn : 0 ≤ (2 * ρ₀) * ‖ft2RayDir i z‖ := mul_nonneg (by positivity) (norm_nonneg _)
          linarith
        exact (hDen _ hball0).1
    · intro i j z hz
      exact ⟨(hland_all i j z hz).2.1, (hBun.1 i j z hz).1, (hBun.1 i j z hz).2⟩
    · intro i z hz q
      exact hBun.2 i z hz q
  · intro i j z hz
    exact (hland_all i j z hz).1
  · intro i z hz
    obtain ⟨hst11, hinit0⟩ := hStartTo11 (hStart_chart i z hz)
    obtain ⟨-, hsel0, -, -⟩ := h_core.2.2.2.1 L0 i
      (fun q => ft14InitPoint (L0.graph q.1 i) i q.2) (fun _ => 2 * ρ₀) z hst11
    show ft14AbstractRayFn L0 ρ 0 i z 0 = ft2RayBase i z
    rw [ft14rw_abstractRayFn_def, hsel0, hinit0, h_tz.2.2.2.1]

end ProjectiveTwistorEinsteinGerms.Cards
