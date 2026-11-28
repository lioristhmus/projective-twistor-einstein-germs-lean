module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_to_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_eikonal_linearize_v1
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

private class FT13CtmCtx : Prop where
  u1 : T_5_flat_charts_cocycle
  u2 : T_5_flat_charts_contact
  u3 : T_5_ideal_calculus
  u4 : T_5_jet_coeff_basic
  u5 : T_5_poly_pderiv_hom
  u6 : T_5_symbol_correction
  u7 : T_6_3_taylor_coeff_bound
  u8 : T_6_amp_coeff_spatial_deriv
  u9 : T_6_jet_amp_coeff_circle
  u10 : T_6_jet_coeff_trunc_formula
  u11 : T_6_jet_trunc_lift
  u12 : T_6_jet_trunc_ring_hom
  u13 : T_c_1_fixed_lift
  u14 : T_holo_osgood
  u15 : T_5_ft13_contact_coboundary_v1
  u16 : T_5_ft13_eikonal_linearize_v1

private abbrev C_5_flat_charts_cocycle [h : FT13CtmCtx] : T_5_flat_charts_cocycle := h.u1
private abbrev C_5_flat_charts_contact [h : FT13CtmCtx] : T_5_flat_charts_contact := h.u2
private abbrev C_5_ideal_calculus [h : FT13CtmCtx] : T_5_ideal_calculus := h.u3
private abbrev C_5_jet_coeff_basic [h : FT13CtmCtx] : T_5_jet_coeff_basic := h.u4
private abbrev C_5_poly_pderiv_hom [h : FT13CtmCtx] : T_5_poly_pderiv_hom := h.u5
private abbrev C_5_symbol_correction [h : FT13CtmCtx] : T_5_symbol_correction := h.u6
private abbrev C_6_3_taylor_coeff_bound [h : FT13CtmCtx] : T_6_3_taylor_coeff_bound := h.u7
private abbrev C_6_amp_coeff_spatial_deriv [h : FT13CtmCtx] : T_6_amp_coeff_spatial_deriv := h.u8
private abbrev C_6_jet_amp_coeff_circle [h : FT13CtmCtx] : T_6_jet_amp_coeff_circle := h.u9
private abbrev C_6_jet_coeff_trunc_formula [h : FT13CtmCtx] : T_6_jet_coeff_trunc_formula := h.u10
private abbrev C_6_jet_trunc_lift [h : FT13CtmCtx] : T_6_jet_trunc_lift := h.u11
private abbrev C_6_jet_trunc_ring_hom [h : FT13CtmCtx] : T_6_jet_trunc_ring_hom := h.u12
private abbrev C_c_1_fixed_lift [h : FT13CtmCtx] : T_c_1_fixed_lift := h.u13
private abbrev C_holo_osgood [h : FT13CtmCtx] : T_holo_osgood := h.u14
private abbrev ft13_contact_shift_coboundary [h : FT13CtmCtx] : T_5_ft13_contact_coboundary_v1 := h.u15
private abbrev ft13_sym_tf_zero_of_null_quad [h : FT13CtmCtx] := (h.u16).1
private abbrev ft13_eikonal_linearize [h : FT13CtmCtx] {N : ℕ} := (h.u16).2 (N := N)


/-! ## Part 1: Power-series coefficient uniqueness and `ampTaylorCoeff` linearity -/

private theorem ctm_eventually_smul {P : MPt → Prop} (hP : ∀ᶠ y in 𝓝 (0 : MPt), P y) (x : MPt) :
    ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), P (t • x) := by
  have hc : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
  exact hc.continuousAt.eventually (by change ∀ᶠ y in 𝓝 ((0 : ℂ) • x), P y; rw [zero_smul]; exact hP)

private theorem ctm_ampTaylorCoeff_zero_fun [FT13CtmCtx] (d : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) d = 0 := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun _ : ℂ => (0 : ℂ)) d
  have h0 : jetTrunc d (fun _ : ℂ => (0 : ℂ)) = algebraMap ℂ (JetAlgebra d) 0 :=
    (C_6_jet_trunc_ring_hom d (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  rw [h0, (C_5_jet_coeff_basic d).2.2.2.1 0 d] at h1
  simp only [le_rfl, ↓reduceIte, ite_self] at h1
  exact h1.symm

private theorem ctm_ampTaylorCoeff_add [FT13CtmCtx] {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (d : ℕ) :
    ampTaylorCoeff (fun t => f t + g t) d = ampTaylorCoeff f d + ampTaylorCoeff g d := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun t => f t + g t) d
  rw [(C_6_jet_trunc_ring_hom d f g hf hg).1, (C_5_jet_coeff_basic d).1,
    C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_rfl, ↓reduceIte] at h1
  exact h1.symm

private theorem ctm_ampTaylorCoeff_const_mul [FT13CtmCtx] (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ampTaylorCoeff (fun t => c * f t) d = c * ampTaylorCoeff f d := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun t => c * f t) d
  rw [(C_6_jet_trunc_ring_hom d (fun _ => c) f analyticAt_const hf).2.1,
    (C_6_jet_trunc_ring_hom d (fun _ => c) f analyticAt_const hf).2.2 c,
    ← Algebra.smul_def, (C_5_jet_coeff_basic d).2.1, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_rfl, ↓reduceIte] at h1
  exact h1.symm

private theorem ctm_ampTaylorCoeff_sub [FT13CtmCtx] {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (d : ℕ) :
    ampTaylorCoeff (fun t => f t - g t) d = ampTaylorCoeff f d - ampTaylorCoeff g d := by
  have hneg : ampTaylorCoeff (fun t => -g t) d = -ampTaylorCoeff g d := by
    have e : (fun t => -g t) = fun t => (-1 : ℂ) * g t := funext fun _ => by ring
    rw [e, ctm_ampTaylorCoeff_const_mul (-1 : ℂ) hg d]; ring
  have e : (fun t => f t - g t) = fun t => f t + -g t := funext fun _ => sub_eq_add_neg _ _
  rw [e, ctm_ampTaylorCoeff_add hf hg.fun_neg d, hneg, sub_eq_add_neg]

private theorem ctm_ampTaylorCoeff_sum [FT13CtmCtx] {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) (d : ℕ) :
    ampTaylorCoeff (fun t => ∑ i ∈ s, g i t) d = ∑ i ∈ s, ampTaylorCoeff (g i) d := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact ctm_ampTaylorCoeff_zero_fun d
  | insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs := Finset.analyticAt_fun_sum s fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have e : (fun t => ∑ b ∈ insert a s, g b t) = fun t => g a t + ∑ b ∈ s, g b t :=
      funext fun t => Finset.sum_insert ha
    rw [e, Finset.sum_insert ha, ctm_ampTaylorCoeff_add hga hgs d,
      ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]

private theorem ctm_taylorCoeff_of_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun n : ℕ => b n * t ^ n) (f t)) :
    ∀ k : ℕ, ampTaylorCoeff f k = b k := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hdiff₀ : DifferentiableOn ℂ f (ball (0 : ℂ) r₀) := fun z hz =>
    (hball₀ hz).differentiableAt.differentiableWithinAt
  let ρ : ℝ := min r r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hr₀)
  have hρ_r : ρ < r := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_left _ _)
  have hρ_r0 : ρ < r₀ := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_right _ _)
  let c : ℕ → ℂ := fun n => b n - ampTaylorCoeff f n
  have hc_sum : ∀ t ∈ ball (0 : ℂ) (min r r₀), HasSum (fun n : ℕ => c n * t ^ n) 0 := by
    intro t ht
    have ht_r : t ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _) ht
    have ht_r0 : t ∈ ball (0 : ℂ) r₀ := ball_subset_ball (min_le_right _ _) ht
    have hT := Complex.hasSum_taylorSeries_on_ball hdiff₀ ht_r0
    have hT' : HasSum (fun n : ℕ => ampTaylorCoeff f n * t ^ n) (f t) :=
      hT.congr_fun fun n => by simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]; ring
    have hsub := (hsum t ht_r).sub hT'
    rw [sub_self] at hsub
    exact hsub.congr_fun fun n => by dsimp only [c]; ring
  have hρ_in : (ρ : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ.le]
    exact half_lt_self (lt_min hr hr₀)
  have hbd_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ * ρ ^ n ≤ M := by
    have htend : Tendsto (fun n : ℕ => ‖c n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ((hc_sum (ρ : ℂ) hρ_in).summable.tendsto_atTop_zero).norm
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    let M : ℝ := max 1 (∑ n ∈ Finset.range N₀, ‖c n‖ * ρ ^ n)
    refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < N₀
    · exact (Finset.single_le_sum (f := fun m => ‖c m‖ * ρ ^ m)
        (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · have h1 := hN₀ n (Nat.not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_of_nonneg hρ.le] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨M, hM0, hMbd⟩ := hbd_ex
  have hc_zero : ∀ k : ℕ, c k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hle_t : ∀ s : ℝ, 0 < s → s < ρ / 2 →
          ‖c k‖ ≤ s * (2 * M / ρ ^ (k + 1)) := by
        intro s hs0 hs_lt
        have hs_in : (s : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg hs0.le]
          exact hs_lt.trans ((half_lt_self hρ).trans (half_lt_self (lt_min hr hr₀)))
        have htail : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ (m + k)) 0 := by
          have h := hc_sum (s : ℂ) hs_in
          rw [← hasSum_nat_add_iff' k] at h
          have hfin : ∑ i ∈ Finset.range k, c i * (s : ℂ) ^ i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
          rwa [hfin, sub_zero] at h
        have hsC0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
        have hdiv : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ m) 0 := by
          have h := htail.div_const ((s : ℂ) ^ k)
          rw [zero_div] at h
          exact h.congr_fun fun m => by
            rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hsC0)]
        rw [← hasSum_nat_add_iff' 1] at hdiv
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hdiv
        have hmaj_sum : Summable (fun m : ℕ => (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        have hterm_le : ∀ m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ ≤
            (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := fun m => by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg hs0.le]
          have hcn : ‖c (m + 1 + k)‖ ≤ M / ρ ^ (m + 1 + k) :=
            (le_div_iff₀ (pow_pos hρ _)).mpr (hMbd (m + 1 + k))
          have hsm : s ^ (m + 1) ≤ s * (ρ / 2) ^ m := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs_lt.le m) hs0.le
          calc ‖c (m + 1 + k)‖ * s ^ (m + 1)
              ≤ (M / ρ ^ (m + 1 + k)) * (s * (ρ / 2) ^ m) :=
                mul_le_mul hcn hsm (pow_nonneg hs0.le _) (div_nonneg hM0 (pow_nonneg hρ.le _))
            _ = (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := by
                have hpow : ρ ^ (m + 1 + k) = ρ ^ m * ρ ^ (k + 1) := by
                  rw [← pow_add]; congr 1; omega
                have hρm : ρ ^ m ≠ 0 := pow_ne_zero m hρ.ne'
                have h1 : (ρ / 2) ^ m = ρ ^ m / 2 ^ m := div_pow ρ 2 m
                have h2 : (1 / 2 : ℝ) ^ m = 1 / 2 ^ m := by rw [div_pow, one_pow]
                rw [hpow, h1, h2]
                calc (M / (ρ ^ m * ρ ^ (k + 1))) * (s * (ρ ^ m / 2 ^ m))
                    = (s * M / ρ ^ (k + 1)) * (1 / 2 ^ m) * (ρ ^ m / ρ ^ m) := by ring
                  _ = (s * M / ρ ^ (k + 1)) * (1 / 2 ^ m) := by rw [div_self hρm, mul_one]
        have hnorm_eq : ‖c k‖ = ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ := by
          rw [hdiv.tsum_eq, norm_neg]
        rw [hnorm_eq]
        have hnorm_sum : Summable (fun m : ℕ => ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖) :=
          hmaj_sum.of_norm_bounded fun m => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le m
        calc ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' m : ℕ, (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m :=
              Summable.tsum_le_tsum hterm_le hnorm_sum hmaj_sum
          _ = (s * M / ρ ^ (k + 1)) * (1 - 1 / 2 : ℝ)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          _ = s * (2 * M / ρ ^ (k + 1)) := by ring
      have hle0 : ‖c k‖ ≤ 0 := by
        by_contra hpos
        have hpos : 0 < ‖c k‖ := lt_of_not_ge hpos
        let K : ℝ := 2 * M / ρ ^ (k + 1)
        have hK0 : 0 ≤ K := by positivity
        let s : ℝ := min (ρ / 4) (‖c k‖ / (2 * (K + 1)))
        have hs0 : 0 < s := lt_min (by positivity) (by positivity)
        have hs_lt : s < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
        have h1 := hle_t s hs0 hs_lt
        have h2 : s ≤ ‖c k‖ / (2 * (K + 1)) := min_le_right _ _
        have h3 : s * K ≤ (‖c k‖ / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right h2 hK0
        have h4 : (‖c k‖ / (2 * (K + 1))) * K < ‖c k‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  intro k
  exact (sub_eq_zero.mp (hc_zero k)).symm

private theorem ctm_taylorCoeff_of_hom3_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun m : ℕ => a m * t ^ (m + 3)) (f t)) :
    ∀ m : ℕ, ampTaylorCoeff f (m + 3) = a m := by
  let b : ℕ → ℂ := fun n => if 3 ≤ n then a (n - 3) else 0
  have hsum_b : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun n : ℕ => b n * t ^ n) (f t) := by
    intro t ht
    rw [← hasSum_nat_add_iff' 3]
    have hfin : ∑ i ∈ Finset.range 3, b i * t ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt : i < 3 := Finset.mem_range.mp hi
        simp [b, show ¬ 3 ≤ i by omega]
    rw [hfin, sub_zero]
    exact (hsum t ht).congr_fun fun m => by simp [b]
  intro m
  simpa [b] using ctm_taylorCoeff_of_series hf hr hsum_b (m + 3)

/-! ## Part 2: Homogeneous spatial Taylor polynomials `ctmHomTaylorPoly` -/

private theorem ctm_multilinear_expand {d : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin d => MPt) ℂ) (x : MPt) :
    M (fun _ => x) =
      ∑ v : Fin d → Index, (∏ i : Fin d, x (v i)) * M (fun i => Pi.single (v i) (1 : ℂ)) := by
  induction d with
  | zero =>
    rw [Fintype.sum_unique]; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg M (funext fun i => Fin.elim0 i)
  | succ d ih =>
    have hx_sum : x = ∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hupd : (fun _ : Fin (d + 1) => x) =
        Function.update (fun _ : Fin (d + 1) => x) 0 (∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt)) := by
      funext i; by_cases hi : i = 0 <;> simp [hi, ← hx_sum]
    conv_lhs => rw [hupd]
    rw [show M (Function.update (fun _ : Fin (d + 1) => x) 0 (∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt))) =
      M.toMultilinearMap (Function.update (fun _ : Fin (d + 1) => x) 0 (∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt))) from rfl,
      M.toMultilinearMap.map_update_sum]
    have hstep : ∀ a : Index,
        M.toMultilinearMap (Function.update (fun _ : Fin (d + 1) => x) 0 (x a • (Pi.single a (1 : ℂ) : MPt))) =
          x a * ∑ w : Fin d → Index,
            (∏ i : Fin d, x (w i)) * M (Fin.cons (Pi.single a (1 : ℂ)) (fun i => Pi.single (w i) (1 : ℂ))) := by
      intro a
      rw [M.toMultilinearMap.map_update_smul, smul_eq_mul]
      congr 1
      have hcons : Function.update (fun _ : Fin (d + 1) => x) 0 (Pi.single a (1 : ℂ)) =
          Fin.cons (Pi.single a (1 : ℂ)) (fun _ : Fin d => x) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons]
      exact ih (M.curryLeft (Pi.single a (1 : ℂ)))
    simp_rw [hstep, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Index)) _ _ fun p => ?_
    simp only [Fin.consEquiv_apply]
    have hprod : ∏ i : Fin (d + 1), x (Fin.cons (α := fun _ => Index) p.1 p.2 i) =
        x p.1 * ∏ i : Fin d, x (p.2 i) := by
      rw [Fin.prod_univ_succ]; rfl
    have harg : (fun i : Fin (d + 1) => Pi.single (Fin.cons (α := fun _ => Index) p.1 p.2 i) (1 : ℂ)) =
        Fin.cons (α := fun _ => MPt) (Pi.single p.1 (1 : ℂ)) (fun i => Pi.single (p.2 i) (1 : ℂ)) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hprod, harg]
    ring

private theorem ctm_exists_homTaylorPoly {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ∃ P : D5Poly, P ∈ d5Hom d ∧
      ∀ x : MPt, MvPolynomial.eval x P = ampTaylorCoeff (fun t : ℂ => f (t • x)) d := by
  have hf0 : AnalyticAt ℂ f 0 := hf
  obtain ⟨p, r, hp⟩ := hf
  let P : D5Poly := ∑ v : Fin d → Index,
    (p d (fun i => Pi.single (v i) (1 : ℂ))) • ∏ i : Fin d, (MvPolynomial.X (v i) : D5Poly)
  have hP_hom : P ∈ d5Hom d := by
    refine Submodule.sum_mem (d5Hom d) fun v _ => Submodule.smul_mem _ _ ?_
    change (∏ i : Fin d, (MvPolynomial.X (v i) : D5Poly)).IsHomogeneous d
    convert MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin d => (MvPolynomial.X (v i) : D5Poly))
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ (v i)
    simp
  refine ⟨P, hP_hom, fun x => ?_⟩
  have hP_eval : MvPolynomial.eval x P = p d (fun _ => x) := by
    rw [ctm_multilinear_expand (p d) x]
    simp only [P, map_sum, MvPolynomial.smul_eval, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hP_eval]
  have hf_slice : AnalyticAt ℂ (fun t : ℂ => f (t • x)) 0 :=
    AnalyticAt.comp (g := f) (f := fun t : ℂ => t • x) (by simpa using hf0)
      (analyticAt_id.fun_smul analyticAt_const)
  have hr_pos : (0 : ENNReal) < r := hp.r_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr_pos with ⟨ρ, h0, hlt⟩
    exact ⟨ρ, ENNReal.ofReal_pos.mp hlt.1, hlt.2⟩
  let r_t : ℝ := ρ / (‖x‖ + 1)
  have hr_t : 0 < r_t := div_pos hρ_pos (by positivity)
  have hsum_t : ∀ t ∈ ball (0 : ℂ) r_t, HasSum (fun n : ℕ => p n (fun _ => x) * t ^ n) (f (t • x)) := by
    intro t ht
    have htx : (t • x) ∈ Metric.eball (0 : MPt) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      have hn : ‖t • x‖ < ρ := by
        rw [norm_smul]
        have h1 : ‖t‖ < ρ / (‖x‖ + 1) := mem_ball_zero_iff.mp ht
        have h2 : ‖t‖ * ‖x‖ ≤ (ρ / (‖x‖ + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
        have h3 : (ρ / (‖x‖ + 1)) * ‖x‖ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
        exact h2.trans_lt h3
      exact ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hn).trans hρ_lt
    have hs := hp.hasSum htx
    rw [zero_add] at hs
    refine hs.congr_fun fun n => ?_
    have hsm : p n (fun _ => t • x) = t ^ n * p n (fun _ => x) := by
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsm]; ring
  exact (ctm_taylorCoeff_of_series hf_slice hr_t hsum_t d).symm

/-- The degree-`d` homogeneous spatial Taylor polynomial of `f : MPt → ℂ` at `0`. -/

private theorem ctm_eval_hasDerivAt_line (P : D5Poly) (x k : MPt) (t : ℂ) :
    HasDerivAt (fun s : ℂ => MvPolynomial.eval (x + s • k) P)
      (MvPolynomial.eval (x + t • k) (wRayD k P)) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : wRayD k (MvPolynomial.C c) = 0 := by
      unfold wRayD
      change (∑ i : Index, k i • MvPolynomial.pderiv i (MvPolynomial.C c)) = 0
      simp
    rw [h0, map_zero]
    simpa only [MvPolynomial.eval_C] using hasDerivAt_const t c
  | add p q hp hq =>
    have heq : (fun s : ℂ => MvPolynomial.eval (x + s • k) (p + q)) =
        fun s => MvPolynomial.eval (x + s • k) p + MvPolynomial.eval (x + s • k) q :=
      funext fun s => MvPolynomial.eval_add
    rw [heq, map_add, map_add]
    exact hp.fun_add hq
  | mul_X p a hp =>
    have hXa : HasDerivAt (fun s : ℂ => MvPolynomial.eval (x + s • k) (MvPolynomial.X a)) (k a) t := by
      have heq : (fun s : ℂ => MvPolynomial.eval (x + s • k) (MvPolynomial.X a)) =
          fun s => x a + s * k a := funext fun s => by simp [MvPolynomial.eval_X]
      rw [heq]
      have hid : HasDerivAt (fun s : ℂ => s) 1 t := hasDerivAt_id t
      simpa only [zero_add, one_mul] using (hasDerivAt_const t (x a)).fun_add (hid.mul_const (k a))
    have hmul := hp.fun_mul hXa
    have hder : MvPolynomial.eval (x + t • k) (wRayD k (p * MvPolynomial.X a)) =
        MvPolynomial.eval (x + t • k) (wRayD k p) * MvPolynomial.eval (x + t • k) (MvPolynomial.X a) +
          MvPolynomial.eval (x + t • k) p * k a := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      have hwkX : wRayD k (MvPolynomial.X a) = MvPolynomial.C (k a) := by
        unfold wRayD
        change (∑ i : Index, k i • MvPolynomial.pderiv i (MvPolynomial.X a : D5Poly)) = MvPolynomial.C (k a)
        have hterm : ∀ i : Index, k i • MvPolynomial.pderiv i (MvPolynomial.X a : D5Poly) =
            if i = a then MvPolynomial.C (k a) else 0 := fun i => by
          rw [MvPolynomial.X, MvPolynomial.pderiv_monomial, Finsupp.single_apply]
          by_cases hi : a = i
          · subst hi; simp [Algebra.smul_def]
          · simp [hi, Ne.symm hi]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hwkX, MvPolynomial.eval_C]; ring
    rw [hder]
    have heq : (fun s : ℂ => MvPolynomial.eval (x + s • k) (p * MvPolynomial.X a)) =
        fun s => MvPolynomial.eval (x + s • k) p * MvPolynomial.eval (x + s • k) (MvPolynomial.X a) :=
      funext fun s => MvPolynomial.eval_mul
    rw [heq]
    exact hmul

private theorem ctm_eval_const_of_wRayD_zero {P : D5Poly} {k : MPt}
    (h0 : wRayD k P = 0) (x : MPt) (t : ℂ) :
    MvPolynomial.eval (x + t • k) P = MvPolynomial.eval x P := by
  have hconst := is_const_of_deriv_eq_zero
    (f := fun s : ℂ => MvPolynomial.eval (x + s • k) P)
    (fun s => (ctm_eval_hasDerivAt_line P x k s).differentiableAt)
    (fun s => by rw [(ctm_eval_hasDerivAt_line P x k s).deriv, h0, map_zero])
    t 0
  simpa using hconst

/-- Specification of `ctmHomTaylorPoly`: homogeneous degree `d`, radial Taylor evaluation,
directional derivative law under `wRayD`, and `d5SymTF` membership for symmetric trace-free fields. -/
private theorem ft13_homTaylorPoly_spec [FT13CtmCtx] {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ctmHomTaylorPoly f d ∈ d5Hom d ∧
    (∀ x : MPt, MvPolynomial.eval x (ctmHomTaylorPoly f d) =
      ampTaylorCoeff (fun t : ℂ => f (t • x)) d) ∧
    (∀ x k : MPt, MvPolynomial.eval x (wRayD k (ctmHomTaylorPoly f (d + 1))) =
      ampTaylorCoeff (fun t : ℂ => fderiv ℂ f (t • x) k) d) := by
  have hex := Classical.epsilon_spec (ctm_exists_homTaylorPoly hf d)
  have hex1 := Classical.epsilon_spec (ctm_exists_homTaylorPoly hf (d + 1))
  refine ⟨hex.1, hex.2, fun x k => ?_⟩
  have hL : MvPolynomial.eval x (wRayD k (ctmHomTaylorPoly f (d + 1))) =
      deriv (fun s : ℂ => ampTaylorCoeff (fun t : ℂ => f (t • (x + s • k))) (d + 1)) 0 := by
    have heq : (fun s : ℂ => ampTaylorCoeff (fun t : ℂ => f (t • (x + s • k))) (d + 1)) =
        fun s => MvPolynomial.eval (x + s • k) (ctmHomTaylorPoly f (d + 1)) :=
      funext fun s => (hex1.2 (x + s • k)).symm
    rw [heq]
    simpa using (ctm_eval_hasDerivAt_line (ctmHomTaylorPoly f (d + 1)) x k 0).deriv.symm
  rw [hL]
  let G : ℂ × ℂ → ℂ := fun p => f (p.1 • (x + p.2 • k))
  have hG_ana : AnalyticAt ℂ G (0, 0) :=
    AnalyticAt.comp (g := f) (f := fun p : ℂ × ℂ => p.1 • (x + p.2 • k)) (by simpa using hf)
      (analyticAt_fst.fun_smul (analyticAt_const.fun_add (analyticAt_snd.fun_smul analyticAt_const)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hG_ana.eventually_analyticAt
  have hG_on : AnalyticOnNhd ℂ G (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) := fun p hp => by
    rw [ball_prod_same] at hp; exact hball hp
  have hswap := (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) ρ) ρ G isOpen_ball hρ hG_on).2
    (d + 1) 1 0 (mem_ball_self hρ) (fun _ => 1)
  have hswap' : deriv (fun s => ampTaylorCoeff (fun t => G (t, s)) (d + 1)) 0 =
      ampTaylorCoeff (fun t => deriv (fun s => G (t, s)) 0) (d + 1) := by
    simpa [ampTaylorCoeff, iteratedDeriv_one] using hswap
  rw [hswap']
  have hder_ev : (fun t : ℂ => deriv (fun s => G (t, s)) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => t * fderiv ℂ f (t • x) k := by
    have hf_ev : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), AnalyticAt ℂ f (t • x) :=
      ctm_eventually_smul hf.eventually_analyticAt x
    filter_upwards [hf_ev] with t ht
    have hlin : HasDerivAt (fun s : ℂ => t • (x + s • k)) (t • k) 0 := by
      have heq : (fun s : ℂ => t • (x + s • k)) = fun s => t • x + s • (t • k) :=
        funext fun s => by rw [smul_add, smul_comm t s k]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (t • k)).const_add (t • x)
    have hfat : HasFDerivAt f (fderiv ℂ f (t • x)) (t • (x + (0 : ℂ) • k)) := by
      simpa using ht.differentiableAt.hasFDerivAt
    have hc := hfat.comp_hasDerivAt 0 hlin
    change deriv (f ∘ fun s : ℂ => t • (x + s • k)) 0 = _
    rw [hc.deriv, map_smul, smul_eq_mul]
  have hcongr : ampTaylorCoeff (fun t : ℂ => deriv (fun s => G (t, s)) 0) (d + 1) =
      ampTaylorCoeff (fun t : ℂ => t * fderiv ℂ f (t • x) k) (d + 1) := by
    show (((d + 1).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (d + 1) _ 0 (fun _ => 1) = _
    rw [(hder_ev.iteratedFDeriv ℂ (d + 1)).eq_of_nhds]; rfl
  rw [hcongr]
  have hfd_ana : AnalyticAt ℂ (fun t : ℂ => fderiv ℂ f (t • x) k) 0 :=
    AnalyticAt.comp (g := fun y : MPt => fderiv ℂ f y k) (f := fun t : ℂ => t • x)
      (by rw [zero_smul]
          exact AnalyticAt.comp (g := ContinuousLinearMap.apply ℂ ℂ k) (f := fderiv ℂ f)
            ((ContinuousLinearMap.apply ℂ ℂ k).analyticAt _) hf.fderiv)
      (analyticAt_id.fun_smul analyticAt_const)
  have hmul_jt := (C_6_jet_trunc_ring_hom (d + 1) (fun t : ℂ => t)
    (fun t : ℂ => fderiv ℂ f (t • x) k) analyticAt_id hfd_ana).2.1
  have hjt_id : jetTrunc (d + 1) (fun t : ℂ => t) = parameter (d + 1) := by
    have hlift : jetLift (d + 1) (parameter (d + 1)) = fun t : ℂ => t := funext fun t => by
      have hsum : jetLift (d + 1) (parameter (d + 1)) t =
          ∑ l ∈ Finset.range (d + 2), jetCoeff (d + 1) (parameter (d + 1)) l * t ^ l := by
        refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial (d + 1) _) (n := d + 2)
          (Nat.lt_add_one_iff.mpr ?_) t
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        exact fun k hk => (C_5_jet_coeff_basic (d + 1)).2.2.1 _ k hk
      rw [hsum, Finset.sum_eq_single 1]
      · have h1 := (C_5_jet_coeff_basic (d + 1)).2.2.2.2.1 1 1 (Nat.succ_le_succ (Nat.zero_le d))
        simp [pow_one] at h1 ⊢; rw [h1, one_mul]
      · intro l _ hl
        have h1 := (C_5_jet_coeff_basic (d + 1)).2.2.2.2.1 1 l (Nat.succ_le_succ (Nat.zero_le d))
        rw [pow_one] at h1; simp only [hl, ↓reduceIte] at h1; rw [h1, zero_mul]
      · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
    rw [← hlift, C_6_jet_trunc_lift]
  have hmul_coeff := congrArg (fun a => jetCoeff (d + 1) a (d + 1)) hmul_jt
  rw [C_6_jet_coeff_trunc_formula, hjt_id] at hmul_coeff
  simp only [le_rfl, ↓reduceIte] at hmul_coeff
  rw [hmul_coeff]
  have hg_exp : jetTrunc (d + 1) (fun t : ℂ => fderiv ℂ f (t • x) k) =
      ∑ l ∈ Finset.range (d + 2),
        algebraMap ℂ _ (ampTaylorCoeff (fun t : ℂ => fderiv ℂ f (t • x) k) l) *
          parameter (d + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  rw [hg_exp, Finset.mul_sum]
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
  change (∑ l ∈ Finset.range (d + 2), jetCoeff (d + 1)
      (parameter (d + 1) * (algebraMap ℂ _ (ampTaylorCoeff (fun t => fderiv ℂ f (t • x) k) l) *
        parameter (d + 1) ^ l)) (d + 1)) = _
  rw [Finset.sum_eq_single d]
  · have heq_m : parameter (d + 1) *
        (algebraMap ℂ _ (ampTaylorCoeff (fun t => fderiv ℂ f (t • x) k) d) * parameter (d + 1) ^ d) =
        ampTaylorCoeff (fun t => fderiv ℂ f (t • x) k) d • parameter (d + 1) ^ (d + 1) := by
      rw [Algebra.smul_def, pow_succ']; ring
    rw [heq_m, (C_5_jet_coeff_basic (d + 1)).2.1,
      (C_5_jet_coeff_basic (d + 1)).2.2.2.2.1 (d + 1) (d + 1) le_rfl]
    simp
  · intro l hl hld
    have heq_m : parameter (d + 1) *
        (algebraMap ℂ _ (ampTaylorCoeff (fun t => fderiv ℂ f (t • x) k) l) * parameter (d + 1) ^ l) =
        ampTaylorCoeff (fun t => fderiv ℂ f (t • x) k) l • parameter (d + 1) ^ (l + 1) := by
      rw [Algebra.smul_def, pow_succ']; ring
    rw [heq_m, (C_5_jet_coeff_basic (d + 1)).2.1]
    by_cases hle : l + 1 ≤ d + 1
    · rw [(C_5_jet_coeff_basic (d + 1)).2.2.2.2.1 (l + 1) (d + 1) hle]; simp only [show ¬(d + 1 = l + 1) by omega, ↓reduceIte, mul_zero]
    · have hl_eq : l = d + 1 := by have := Finset.mem_range.mp hl; omega
      rw [hl_eq, parameter_pow_succ, show jetCoeff (d + 1) 0 (d + 1) = 0 from by simp [jetCoeff], mul_zero]
  · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm

/-! ## Part 3: Core Theorem 1 — 2-edge contact-to-metric identification -/

private theorem ctm_symTF_mem [FT13CtmCtx] {A : MPt → Matrix Index Index ℂ}
    (hAna : ∀ a b : Index, AnalyticAt ℂ (fun x => A x a b) 0)
    (hSym : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, A x a b = A x b a)
    (hTF : ∀ᶠ x in 𝓝 (0 : MPt), (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * A x a b) = 0)
    (d : ℕ) :
    (fun a b : Index => ctmHomTaylorPoly (fun x => A x a b) d) ∈ d5SymTF d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    exact (ft13_homTaylorPoly_spec (hAna a b) d).1
  · refine (Submodule.mem_iInf _).mpr fun a => (Submodule.mem_iInf _).mpr fun b => ?_
    change ctmHomTaylorPoly (fun x => A x a b) d - ctmHomTaylorPoly (fun x => A x b a) d = 0
    rw [sub_eq_zero]
    apply MvPolynomial.funext; intro x
    rw [(ft13_homTaylorPoly_spec (hAna a b) d).2.1 x, (ft13_homTaylorPoly_spec (hAna b a) d).2.1 x]
    have hev : (fun t : ℂ => A (t • x) a b) =ᶠ[𝓝 (0 : ℂ)] fun t => A (t • x) b a :=
      (ctm_eventually_smul hSym x).mono fun t ht => ht a b
    show ((d.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ d _ 0 (fun _ => 1) = _
    rw [(hev.iteratedFDeriv ℂ d).eq_of_nhds]; rfl
  · change (∑ a : Index, ∑ b : Index,
        FixedTangent.metricInverse a b • ctmHomTaylorPoly (fun x => A x a b) d) = 0
    apply MvPolynomial.funext; intro x
    simp only [map_sum, MvPolynomial.smul_eval, map_zero]
    have hev : (fun t : ℂ => ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b * A (t • x) a b) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => (0 : ℂ) :=
      (ctm_eventually_smul hTF x).mono fun t ht => by
        simp_rw [FixedTangent.metricInverse_eq_metric]; exact ht
    have h0 : ampTaylorCoeff (fun t : ℂ => ∑ a : Index, ∑ b : Index,
        FixedTangent.metricInverse a b * A (t • x) a b) d = 0 := by
      show ((d.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ d _ 0 (fun _ => 1) = 0
      rw [(hev.iteratedFDeriv ℂ d).eq_of_nhds]
      simp
    rw [← h0]
    have hslice : ∀ a b : Index, AnalyticAt ℂ (fun t : ℂ => A (t • x) a b) 0 := fun a b =>
      AnalyticAt.comp (g := fun y => A y a b) (f := fun t : ℂ => t • x) (by simpa using hAna a b)
        (analyticAt_id.fun_smul analyticAt_const)
    rw [ctm_ampTaylorCoeff_sum Finset.univ (fun a t => ∑ b : Index, FixedTangent.metricInverse a b * A (t • x) a b)
      (fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        analyticAt_const.fun_mul (hslice a b)) d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ctm_ampTaylorCoeff_sum Finset.univ (fun b t => FixedTangent.metricInverse a b * A (t • x) a b)
      (fun b _ => analyticAt_const.fun_mul (hslice a b)) d]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ctm_ampTaylorCoeff_const_mul _ (hslice a b) d, (ft13_homTaylorPoly_spec (hAna a b) d).2.1 x]

/-- **Master 2-edge contact-to-metric class identification**: if `trial` and `next` agree through
order `N` on graphs and satisfy the eikonal equations, and if `h : d5SymTF (m + 2)` admits
holomorphic local null-ray primitives `(u00, u10, u01)` whose differences along the two independent
edges `(true, false) → (false, false)` and `(false, true) → (false, false)` match the
degree-`(m + 3)` radial Taylor parts of `δG`, then `[δA_poly] = [h]` in `D5C (m + 2)`. -/
private theorem ctm_circleIntegral_inv_pow_zero (m : ℕ) (hm : 1 ≤ m) :
    circleIntegral (fun w : ℂ => (w ^ (m + 1))⁻¹) 0 1 = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℂ := fun θ => -((m : ℂ)⁻¹) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)
  have hF : ∀ θ : ℝ, HasDerivAt F
      (deriv (circleMap 0 1) θ • ((circleMap 0 1 θ) ^ (m + 1))⁻¹) θ := by
    intro θ
    have harg : HasDerivAt (fun t : ℝ => -(m : ℂ) * (t : ℂ) * Complex.I) (-(m : ℂ) * Complex.I) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul (-(m : ℂ))).mul_const Complex.I
      simpa using h2
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I))
        (Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) * (-(m : ℂ) * Complex.I)) θ :=
      harg.cexp
    have hmul := hexp.const_mul (-((m : ℂ)⁻¹))
    convert hmul using 1
    rw [deriv_circleMap, circleMap]
    simp only [zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, mul_right_comm, ← Complex.exp_add]
    have hexp_eq : (θ : ℂ) * Complex.I + -(((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        -(m : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
    rw [hexp_eq]
    field_simp [hm0]
  have hcont : Continuous (fun θ : ℝ => deriv (circleMap 0 1) θ • ((circleMap 0 1 θ) ^ (m + 1))⁻¹) := by
    have heq : (fun θ : ℝ => deriv (circleMap 0 1) θ • ((circleMap 0 1 θ) ^ (m + 1))⁻¹) =
        fun θ : ℝ => Complex.I * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := funext fun θ => by
      rw [deriv_circleMap, circleMap]
      simp only [zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, mul_right_comm, ← Complex.exp_add]
      have hexp_eq : (θ : ℂ) * Complex.I + -(((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
          -(m : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
      rw [hexp_eq, mul_comm]
    rw [heq]
    fun_prop
  change ∫ θ in (0 : ℝ)..(2 * Real.pi),
    deriv (circleMap 0 1) θ • ((circleMap 0 1 θ) ^ (m + 1))⁻¹ = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ)
    (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have h2pi : Complex.exp (-(m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have he : -(m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  simp only [F]
  rw [h2pi]
  simp

private theorem ctm_circleIntegral_sum_range (K : ℕ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ m ∈ Finset.range K, CircleIntegrable (f m) 0 1) :
    circleIntegral (fun w => ∑ m ∈ Finset.range K, f m w) 0 1 =
      ∑ m ∈ Finset.range K, circleIntegral (f m) 0 1 := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ • (0 : ℂ) = 0
    simp
  | succ k ih =>
    have heq : (fun w => ∑ m ∈ Finset.range (k + 1), f m w) =
        fun w => (∑ m ∈ Finset.range k, f m w) + f k w :=
      funext fun w => Finset.sum_range_succ (fun m => f m w) k
    have hsum_ci : CircleIntegrable (fun w => ∑ m ∈ Finset.range k, f m w) 0 1 := by
      clear ih heq
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact continuousOn_const.circleIntegrable zero_le_one
      | succ j ihj =>
        have hstep : (fun w => ∑ m ∈ Finset.range (j + 1), f m w) =
            fun w => (∑ m ∈ Finset.range j, f m w) + f j w :=
          funext fun w => Finset.sum_range_succ (fun m => f m w) j
        rw [hstep]
        exact (ihj fun m hm => hf m (Finset.mem_range.2 (by have := Finset.mem_range.1 hm; omega))).add
          (hf j (Finset.mem_range.2 (by omega)))
    rw [heq, Finset.sum_range_succ,
      circleIntegral.integral_add hsum_ci (hf k (Finset.mem_range.2 (Nat.lt_succ_self k))),
      ih fun m hm => hf m (Finset.mem_range.2 (by have := Finset.mem_range.1 hm; omega))]

private theorem ctm_o1_linear [FT13CtmCtx] {r : ℝ} (hr : 1 < r) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) r))
    (hglue : ∀ z : ℂ, r⁻¹ < ‖z‖ → ‖z‖ < r → z⁻¹ * f z = g z⁻¹) :
    ∀ z ∈ ball (0 : ℂ) r, f z = f 0 + deriv f 0 * z := by
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let s : ℝ := (1 + r) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsinv0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  have hsinv1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hg_cb : DifferentiableOn ℂ g (closedBall (0 : ℂ) s) := hg.mono (closedBall_subset_ball hsr)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn hg_cb.continuousOn
  let M : ℝ := max 0 Mg
  have hb_bound : ∀ m : ℕ, ‖ampTaylorCoeff g m‖ ≤ M / s ^ m := fun m =>
    C_6_3_taylor_coeff_bound ℂ g s M hs0 (hg_cb.mono ball_subset_closedBall) hg_cb.continuousOn
      (fun w hw => (hMg w (mem_closedBall_zero_iff.mpr hw.le)).trans (le_max_right 0 Mg)) m
  have ha_zero : ∀ n : ℕ, 2 ≤ n → ampTaylorCoeff f n = 0 := by
    intro n hn
    have hf_cb : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1) := hf.mono (closedBall_subset_ball hr)
    have hci := C_6_jet_amp_coeff_circle f 1 one_pos hf_cb n
    have hnorm_le : ∀ K : ℕ, ‖ampTaylorCoeff f n‖ ≤ M * (s⁻¹) ^ K / (1 - s⁻¹) := by
      intro K
      let P : ℂ → ℂ := fun w => ∑ m ∈ Finset.range K, ampTaylorCoeff g m * (w⁻¹) ^ m
      let rem : ℂ → ℂ := fun w => g w⁻¹ - P w
      have hrem_bd : ∀ w ∈ sphere (0 : ℂ) 1, ‖rem w‖ ≤ M * (s⁻¹) ^ K / (1 - s⁻¹) := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hwinv : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw1, inv_one]
        have hT := Complex.hasSum_taylorSeries_on_ball hg (mem_ball_zero_iff.mpr (hwinv.symm ▸ hr))
        have hT' : HasSum (fun m : ℕ => ampTaylorCoeff g m * (w⁻¹) ^ m) (g w⁻¹) :=
          hT.congr_fun fun m => by simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]; ring
        rw [← hasSum_nat_add_iff' K] at hT'
        have hsum_maj : Summable (fun k : ℕ => M * (s⁻¹) ^ (k + K)) := by
          have e : (fun k : ℕ => M * (s⁻¹) ^ (k + K)) = fun k => (M * (s⁻¹) ^ K) * (s⁻¹) ^ k :=
            funext fun k => by rw [pow_add]; ring
          rw [e]
          exact (summable_geometric_of_lt_one hsinv0 hsinv1).mul_left _
        have hnorm_sum : Summable (fun k : ℕ => ‖ampTaylorCoeff g (k + K) * (w⁻¹) ^ (k + K)‖) :=
          hsum_maj.of_norm_bounded fun k => by
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, hwinv, one_pow, mul_one]
            exact (hb_bound (k + K)).trans_eq (by rw [div_eq_mul_inv, ← inv_pow])
        have hle : ‖rem w‖ ≤ ∑' k : ℕ, M * (s⁻¹) ^ (k + K) := by
          dsimp only [rem, P]
          rw [← hT'.tsum_eq]
          refine (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum ?_ hnorm_sum hsum_maj)
          intro k
          rw [norm_mul, norm_pow, hwinv, one_pow, mul_one]
          exact (hb_bound (k + K)).trans_eq (by rw [div_eq_mul_inv, ← inv_pow])
        have hgeom : (∑' k : ℕ, M * (s⁻¹) ^ (k + K)) = M * (s⁻¹) ^ K / (1 - s⁻¹) := by
          have e : (fun k : ℕ => M * (s⁻¹) ^ (k + K)) = fun k => (M * (s⁻¹) ^ K) * (s⁻¹) ^ k :=
            funext fun k => by rw [pow_add]; ring
          rw [e, tsum_mul_left, tsum_geometric_of_lt_one hsinv0 hsinv1, div_eq_mul_inv]
        exact hle.trans_eq hgeom
      have hP_zero : circleIntegral (fun w => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
          (w * P w)) 0 1 = 0 := by
        have hterm : ∀ m ∈ Finset.range K,
            circleIntegral (fun w => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
              (w * (ampTaylorCoeff g m * (w⁻¹) ^ m))) 0 1 = 0 := by
          intro m _
          have hcongr : Set.EqOn
              (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
                (w * (ampTaylorCoeff g m * (w⁻¹) ^ m)))
              (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ampTaylorCoeff g m) *
                (w ^ (n + m))⁻¹) (sphere (0 : ℂ) 1) := by
            intro w hw
            have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
            dsimp only
            rw [inv_pow, pow_succ, pow_add]
            field_simp [hw0]
          rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_const_mul]
          have hnm : n + m = (n + m - 1) + 1 := by omega
          rw [hnm, ctm_circleIntegral_inv_pow_zero (n + m - 1) (by omega), mul_zero]
        have hsum_eq : (fun w => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * (w * P w)) =
            fun w => ∑ m ∈ Finset.range K, ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
              (w * (ampTaylorCoeff g m * (w⁻¹) ^ m)) := funext fun w => by
          simp only [P, Finset.mul_sum]
        rw [hsum_eq, ctm_circleIntegral_sum_range]
        · exact Finset.sum_eq_zero hterm
        · intro m _
          refine ContinuousOn.circleIntegrable zero_le_one ?_
          intro w hw
          have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
          have hc1 : ContinuousAt (fun u : ℂ => (u ^ (n + 1))⁻¹) w :=
            (continuousAt_id.pow (n + 1)).inv₀ (pow_ne_zero _ hw0)
          have hc2 : ContinuousAt (fun u : ℂ => (u⁻¹) ^ m) w :=
            (continuousAt_inv₀ hw0).pow m
          exact ((continuousAt_const.mul hc1).mul
            (continuousAt_id.mul (continuousAt_const.mul hc2))).continuousWithinAt
      have hsplit : Set.EqOn
          (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * f w)
          (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * (w * P w) +
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * (w * rem w))
          (sphere (0 : ℂ) 1) := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)
        have hfw : f w = w * g w⁻¹ := by
          have hg1 := hglue w (hw1.symm ▸ hrinv1) (hw1.symm ▸ hr)
          have := congrArg (w * ·) hg1
          rwa [← mul_assoc, mul_inv_cancel₀ hw0, one_mul] at this
        simp only [rem, hfw]
        ring
      have hcontAt_P : ∀ w ∈ sphere (0 : ℂ) 1, ContinuousAt P w := by
        intro w hw
        have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
        dsimp only [P]
        clear hrem_bd hP_zero hsplit
        induction K with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact continuousAt_const
        | succ j ihj =>
          have hstep : (fun u : ℂ => ∑ m ∈ Finset.range (j + 1), ampTaylorCoeff g m * (u⁻¹) ^ m) =
              fun u => (∑ m ∈ Finset.range j, ampTaylorCoeff g m * (u⁻¹) ^ m) +
                ampTaylorCoeff g j * (u⁻¹) ^ j :=
            funext fun u => Finset.sum_range_succ (fun m => ampTaylorCoeff g m * (u⁻¹) ^ m) j
          rw [hstep]
          exact ihj.add (continuousAt_const.mul ((continuousAt_inv₀ hw0).pow j))
      have hcont_P : ContinuousOn (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
          (w * P w)) (sphere (0 : ℂ) 1) := by
        intro w hw
        have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw
        exact ((continuousAt_const.mul ((continuousAt_id.pow (n + 1)).inv₀ (pow_ne_zero _ hw0))).mul
          (continuousAt_id.mul (hcontAt_P w hw))).continuousWithinAt
      have hcont_rem : ContinuousOn (fun w : ℂ => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
          (w * rem w)) (sphere (0 : ℂ) 1) := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)
        have hcg : ContinuousAt (fun u : ℂ => g u⁻¹) w :=
          ((hg.differentiableAt (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr (by rw [norm_inv, hw1, inv_one]; exact hr)))).continuousAt).comp
            (continuousAt_inv₀ hw0)
        exact ((continuousAt_const.mul ((continuousAt_id.pow (n + 1)).inv₀ (pow_ne_zero _ hw0))).mul
          (continuousAt_id.mul (hcg.sub (hcontAt_P w hw)))).continuousWithinAt
      rw [hci, circleIntegral.integral_congr zero_le_one hsplit,
        circleIntegral.integral_add (hcont_P.circleIntegrable zero_le_one)
          (hcont_rem.circleIntegrable zero_le_one),
        hP_zero, zero_add]
      have hnorm_int : ∀ w ∈ sphere (0 : ℂ) 1,
          ‖((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * (w * rem w)‖ ≤
            (2 * Real.pi)⁻¹ * (M * (s⁻¹) ^ K / (1 - s⁻¹)) := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have h2pi : ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
          rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
            Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
        rw [norm_mul, norm_mul, h2pi, norm_inv, norm_pow, norm_mul, hw1, one_pow, inv_one,
          mul_one, one_mul]
        exact mul_le_mul_of_nonneg_left (hrem_bd w hw) (by positivity)
      have hle := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hnorm_int
      have hpi_cancel : 2 * Real.pi * 1 * ((2 * Real.pi)⁻¹ * (M * (s⁻¹) ^ K / (1 - s⁻¹))) =
          M * (s⁻¹) ^ K / (1 - s⁻¹) := by
        have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi0]
      exact hle.trans_eq hpi_cancel
    have htend : Tendsto (fun K : ℕ => M * (s⁻¹) ^ K / (1 - s⁻¹)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hsinv0 hsinv1
      simpa using (h0.const_mul M).div_const (1 - s⁻¹)
    have hle0 : ‖ampTaylorCoeff f n‖ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_le)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  intro z hz
  have hT := Complex.hasSum_taylorSeries_on_ball hf hz
  have hT' : HasSum (fun n : ℕ => ampTaylorCoeff f n * z ^ n) (f z) :=
    hT.congr_fun fun n => by simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]; ring
  have hsum_eq : f z = ∑ n ∈ Finset.range 2, ampTaylorCoeff f n * z ^ n := by
    rw [← hT'.tsum_eq, tsum_eq_sum (s := Finset.range 2)]
    intro n hn
    have h2 : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; exact hn
    rw [ha_zero n h2, zero_mul]
  rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp [ampTaylorCoeff, mul_comm]

private theorem ctm_o11_bilinear_of_two_edges [FT13CtmCtx] {r : ℝ} (hr : 1 < r)
    {f00 f10 f01 : K5Dir → ℂ}
    (h00 : AnalyticOnNhd ℂ f00 (ball (0 : K5Dir) r))
    (h10 : AnalyticOnNhd ℂ f10 (ball (0 : K5Dir) r))
    (h01 : AnalyticOnNhd ℂ f01 (ball (0 : K5Dir) r))
    (h_pi : ∀ ϱ ζ : ℂ, ‖ϱ‖ < r → r⁻¹ < ‖ζ‖ → ‖ζ‖ < r → ζ * f10 ![ϱ, ζ⁻¹] = f00 ![ϱ, ζ])
    (h_kap : ∀ ϱ ζ : ℂ, r⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r → ‖ζ‖ < r → ϱ * f01 ![ϱ⁻¹, ζ] = f00 ![ϱ, ζ]) :
    ∀ q ∈ ball (0 : K5Dir) r,
      f00 q = ft2FlatScalar (false, false) (generationEvaluation f00) q := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hslice_in : ∀ (a b : ℂ), ‖a‖ < r → ‖b‖ < r → (![a, b] : K5Dir) ∈ ball (0 : K5Dir) r := by
    intro a b ha hb
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> simpa using ‹_›
  have hmk_ana : ∀ (a ζ : ℂ), AnalyticAt ℂ (fun w : ℂ => (![a, w] : K5Dir)) ζ := fun a ζ =>
    AnalyticAt.pi fun m => by fin_cases m <;> [exact analyticAt_const; exact analyticAt_id]
  have hmk_ana' : ∀ (b ϱ : ℂ), AnalyticAt ℂ (fun w : ℂ => (![w, b] : K5Dir)) ϱ := fun b ϱ =>
    AnalyticAt.pi fun m => by fin_cases m <;> [exact analyticAt_id; exact analyticAt_const]
  have hlin_zeta : ∀ (ϱ ζ : ℂ), ‖ϱ‖ < r → ‖ζ‖ < r →
      f00 ![ϱ, ζ] = f00 ![ϱ, 0] + (f00 ![ϱ, 1] - f00 ![ϱ, 0]) * ζ := by
    intro ϱ ζ hϱ hζ
    have hf : DifferentiableOn ℂ (fun w : ℂ => f00 ![ϱ, w]) (ball (0 : ℂ) r) := fun w hw =>
      (AnalyticAt.comp (g := f00) (f := fun u : ℂ => (![ϱ, u] : K5Dir))
        (h00 ![ϱ, w] (hslice_in ϱ w hϱ (mem_ball_zero_iff.mp hw)))
        (hmk_ana ϱ w)).differentiableAt.differentiableWithinAt
    have hg : DifferentiableOn ℂ (fun w : ℂ => f10 ![ϱ, w]) (ball (0 : ℂ) r) := fun w hw =>
      (AnalyticAt.comp (g := f10) (f := fun u : ℂ => (![ϱ, u] : K5Dir))
        (h10 ![ϱ, w] (hslice_in ϱ w hϱ (mem_ball_zero_iff.mp hw)))
        (hmk_ana ϱ w)).differentiableAt.differentiableWithinAt
    have hgl : ∀ w : ℂ, r⁻¹ < ‖w‖ → ‖w‖ < r → w⁻¹ * f00 ![ϱ, w] = f10 ![ϱ, w⁻¹] := by
      intro w hw1 hw2
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans hw1).ne'
      rw [← h_pi ϱ w hϱ hw1 hw2, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    have h1 := ctm_o1_linear hr hf hg hgl 1 (mem_ball_zero_iff.mpr (by simpa using hr))
    have hz := ctm_o1_linear hr hf hg hgl ζ (mem_ball_zero_iff.mpr hζ)
    have hder : deriv (fun w : ℂ => f00 ![ϱ, w]) 0 = f00 ![ϱ, 1] - f00 ![ϱ, 0] := by
      linear_combination -h1
    rw [hz, hder]
  have hlin_rho : ∀ (ϱ ζ : ℂ), ‖ϱ‖ < r → ‖ζ‖ < r →
      f00 ![ϱ, ζ] = f00 ![0, ζ] + (f00 ![1, ζ] - f00 ![0, ζ]) * ϱ := by
    intro ϱ ζ hϱ hζ
    have hf : DifferentiableOn ℂ (fun w : ℂ => f00 ![w, ζ]) (ball (0 : ℂ) r) := fun w hw =>
      (AnalyticAt.comp (g := f00) (f := fun u : ℂ => (![u, ζ] : K5Dir))
        (h00 ![w, ζ] (hslice_in w ζ (mem_ball_zero_iff.mp hw) hζ))
        (hmk_ana' ζ w)).differentiableAt.differentiableWithinAt
    have hg : DifferentiableOn ℂ (fun w : ℂ => f01 ![w, ζ]) (ball (0 : ℂ) r) := fun w hw =>
      (AnalyticAt.comp (g := f01) (f := fun u : ℂ => (![u, ζ] : K5Dir))
        (h01 ![w, ζ] (hslice_in w ζ (mem_ball_zero_iff.mp hw) hζ))
        (hmk_ana' ζ w)).differentiableAt.differentiableWithinAt
    have hgl : ∀ w : ℂ, r⁻¹ < ‖w‖ → ‖w‖ < r → w⁻¹ * f00 ![w, ζ] = f01 ![w⁻¹, ζ] := by
      intro w hw1 hw2
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans hw1).ne'
      rw [← h_kap w ζ hw1 hw2 hζ, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    have h1 := ctm_o1_linear hr hf hg hgl 1 (mem_ball_zero_iff.mpr (by simpa using hr))
    have hz := ctm_o1_linear hr hf hg hgl ϱ (mem_ball_zero_iff.mpr hϱ)
    have hder : deriv (fun w : ℂ => f00 ![w, ζ]) 0 = f00 ![1, ζ] - f00 ![0, ζ] := by
      linear_combination -h1
    rw [hz, hder]
  intro q hq
  have hq0 : ‖q 0‖ < r := (pi_norm_lt_iff hr0).1 (mem_ball_zero_iff.mp hq) 0
  have hq1 : ‖q 1‖ < r := (pi_norm_lt_iff hr0).1 (mem_ball_zero_iff.mp hq) 1
  have hq_eq : q = ![q 0, q 1] := funext fun m => by fin_cases m <;> rfl
  have h0r : ‖(0 : ℂ)‖ < r := by simpa using hr0
  have h1r : ‖(1 : ℂ)‖ < r := by simpa using hr
  conv_lhs => rw [hq_eq]
  rw [hlin_zeta (q 0) (q 1) hq0 hq1,
    hlin_rho (q 0) 0 hq0 h0r, hlin_rho (q 0) 1 hq0 h1r]
  simp [ft2FlatScalar, generationEvaluation, p1Hat, p1Other]
  ring

private theorem ctm_trace_killing_zero (ξ : D5Vec) : d5Trace (d5Killing ξ) = 0 := by
  have htr_m : ∑ c : Index, ∑ d : Index, FixedTangent.metricInverse c d * FixedTangent.metric c d = (4 : ℂ) := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
      FixedTangent.metric, epsilonUpper, epsilonLower]
  have hdiv : d5DivVec ξ = ∑ c : Index, ∑ d : Index, FixedTangent.metricInverse c d • d5PD d (ξ c) := by
    simp only [d5DivVec, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, d5Ev1, LinearMap.proj_apply]
  have htr : d5Trace (d5Killing ξ) = ∑ c : Index, ∑ d : Index, FixedTangent.metricInverse c d •
      (d5PD c (ξ d) + d5PD d (ξ c) - ((1 / 2 : ℂ) * FixedTangent.metric c d) • d5DivVec ξ) := by
    simp only [d5Trace, d5Killing, LinearMap.sum_apply, LinearMap.smul_apply, d5Ev2, d5Ev1,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.add_apply]
  rw [htr]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
  have h1 : (∑ c : Index, ∑ d : Index, FixedTangent.metricInverse c d • d5PD c (ξ d)) = d5DivVec ξ := by
    rw [hdiv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_symmetric c d]
  have h2 : (∑ c : Index, ∑ d : Index, FixedTangent.metricInverse c d • d5PD d (ξ c)) = d5DivVec ξ := hdiv.symm
  have h3 : (∑ c : Index, ∑ d : Index,
      (FixedTangent.metricInverse c d * ((1 / 2 : ℂ) * FixedTangent.metric c d)) • d5DivVec ξ) =
      (2 : ℂ) • d5DivVec ξ := by
    have hrew : ∀ c d : Index,
        FixedTangent.metricInverse c d * ((1 / 2 : ℂ) * FixedTangent.metric c d) =
        (1 / 2 : ℂ) * (FixedTangent.metricInverse c d * FixedTangent.metric c d) := fun _ _ => by ring
    simp only [hrew, ← Finset.sum_smul, ← Finset.mul_sum, htr_m]
    norm_num
  rw [h1, h2, h3, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, sub_self]

private theorem ctm_wRayD_apply (k : MPt) (P : D5Poly) :
    wRayD k P = ∑ i : Index, k i • MvPolynomial.pderiv i P := by
  have h : ∀ s : Finset Index, (∑ i ∈ s, k i • MvPolynomial.pderiv i) P =
      ∑ i ∈ s, k i • MvPolynomial.pderiv i P := by
    intro s; classical
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (k a • MvPolynomial.pderiv a P + ·) ih
  exact h Finset.univ

private theorem ctm_wTensorValue_killing (ξ : D5Vec) (k : MPt)
    (hk_null : (∑ c : Index, ∑ d : Index, k c * k d * FixedTangent.metric c d) = 0) :
    wTensorValue (d5Killing ξ) k = (2 : ℂ) • wRayD k (∑ c : Index, k c • ξ c) := by
  have hL : wTensorValue (d5Killing ξ) k =
      (∑ c : Index, ∑ d : Index, (k c * k d) • d5PD c (ξ d)) +
      (∑ c : Index, ∑ d : Index, (k c * k d) • d5PD d (ξ c)) -
      (∑ c : Index, ∑ d : Index, (k c * k d * ((1 / 2 : ℂ) * FixedTangent.metric c d)) • d5DivVec ξ) := by
    unfold wTensorValue
    simp only [d5Killing, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, d5Ev1, LinearMap.proj_apply,
      smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
  have hR : wRayD k (∑ c : Index, k c • ξ c) =
      ∑ c : Index, ∑ d : Index, (k c * k d) • MvPolynomial.pderiv c (ξ d) := by
    rw [ctm_wRayD_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.map_smul, smul_smul]
  have h3 : (∑ c : Index, ∑ d : Index,
      (k c * k d * ((1 / 2 : ℂ) * FixedTangent.metric c d)) • d5DivVec ξ) = 0 := by
    have hrew : ∀ c d : Index, k c * k d * ((1 / 2 : ℂ) * FixedTangent.metric c d) =
        (1 / 2 : ℂ) * (k c * k d * FixedTangent.metric c d) := fun _ _ => by ring
    simp only [hrew, ← Finset.sum_smul, ← Finset.mul_sum, hk_null, mul_zero, zero_smul]
  have h1 : (∑ c : Index, ∑ d : Index, (k c * k d) • d5PD c (ξ d)) =
      ∑ c : Index, ∑ d : Index, (k c * k d) • d5PD d (ξ c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
  have h2 : (∑ c : Index, ∑ d : Index, (k c * k d) • d5PD c (ξ d)) =
      ∑ c : Index, ∑ d : Index, (k c * k d) • MvPolynomial.pderiv c (ξ d) := rfl
  rw [hL, hR, h3, sub_zero, ← h1, h2, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]

private theorem ft13_contact_to_metric_of_primitives [FT13CtmCtx] {N m : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir r₁ : ℝ} (hrpt : 0 < r_pt) (hrdir : 1 < r_dir) (hr₁ : 1 < r₁) (hr₁_le : r₁ ≤ r_dir)
    (hG_t_hol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hG_n_hol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hRes_t : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hRes_n : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hRestr_G : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph (false, false) x q) = restriction N (trial.graph (false, false) x q))
    (hEik_t : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε y)⁻¹ y q) = 0)
    (hEik_n : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε y)⁻¹ y q) = 0)
    (h : d5SymTF (m + 2))
    (u00 u10 u01 : K5Dir → D5Poly)
    (hu_hom : ∀ q ∈ ball (0 : K5Dir) r₁,
      u00 q ∈ d5Hom (m + 3) ∧ u10 q ∈ d5Hom (m + 3) ∧ u01 q ∈ d5Hom (m + 3))
    (hu_hol : ∀ e : Index →₀ ℕ,
      AnalyticOnNhd ℂ (fun q => (u00 q).coeff e) (ball (0 : K5Dir) r₁) ∧
      AnalyticOnNhd ℂ (fun q => (u10 q).coeff e) (ball (0 : K5Dir) r₁) ∧
      AnalyticOnNhd ℂ (fun q => (u01 q).coeff e) (ball (0 : K5Dir) r₁))
    (hu_ray : ∀ q ∈ ball (0 : K5Dir) r₁,
      let k := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
      wRayD k (u00 q) = (1 / 2 : ℂ) • wTensorValue h.1 k)
    (hglue_pi : ∀ x : MPt, ∀ ϱ ζ : ℂ, ‖ϱ‖ < r₁ → r₁⁻¹ < ‖ζ‖ → ‖ζ‖ < r₁ →
      ζ * (ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (true, false) (t • x) ![ϱ, ζ⁻¹]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (true, false) (t • x) ![ϱ, ζ⁻¹]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u10 ![ϱ, ζ⁻¹])) =
        ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u00 ![ϱ, ζ]))
    (hglue_kap : ∀ x : MPt, ∀ ϱ ζ : ℂ, r₁⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r₁ → ‖ζ‖ < r₁ →
      ϱ * (ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, true) (t • x) ![ϱ⁻¹, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, true) (t • x) ![ϱ⁻¹, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u01 ![ϱ⁻¹, ζ])) =
        ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u00 ![ϱ, ζ])) :
    let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
    let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
    let δA : MPt → Matrix Index Index ℂ := fun x a b =>
      ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
    let δA_poly : D5Tensor := fun a b => ctmHomTaylorPoly (fun x => δA x a b) (m + 2)
    ∃ hmem : δA_poly ∈ d5SymTF (m + 2),
      (Submodule.Quotient.mk ⟨δA_poly, hmem⟩ : D5C (m + 2)) = Submodule.Quotient.mk h := by
  intro A_t A_n δA δA_poly
  obtain ⟨_, hδA_ana, hδA_sym, hδA_tf, hEik_lin⟩ :=
    ft13_eikonal_linearize trial next hrpt hrdir hG_t_hol hG_n_hol hRes_t hRes_n hRestr_G hEik_t hEik_n
  have hmem : δA_poly ∈ d5SymTF (m + 2) := ctm_symTF_mem
    (fun a b => hδA_ana a b 0 (mem_ball_self hrpt))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx => hδA_sym x hx)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx => hδA_tf x hx)
    (m + 2)
  refine ⟨hmem, ?_⟩
  let δG : K5Chart → MPt → K5Dir → ℂ := fun ch x q =>
    jetCoeff (N + 1) (next.graph ch x q) (N + 1) - jetCoeff (N + 1) (trial.graph ch x q) (N + 1)
  have hδG_ana : ∀ ch, AnalyticOnNhd ℂ (fun p : MPt × K5Dir => δG ch p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun ch p hp =>
    (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_n_hol ch (N + 1)) p hp).fun_sub
      (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_t_hol ch (N + 1)) p hp)
  have hδG_rad_ana : ∀ ch (x : MPt), AnalyticOnNhd ℂ
      (fun q => ampTaylorCoeff (fun t : ℂ => δG ch (t • x) q) (m + 3)) (ball (0 : K5Dir) r₁) := by
    intro ch x q hq
    let r_t : ℝ := r_pt / (‖x‖ + 1)
    have hr_t : 0 < r_t := div_pos hrpt (by positivity)
    have hF_on : AnalyticOnNhd ℂ (fun p : ℂ × K5Dir => δG ch (p.1 • x) p.2)
        (ball (0 : ℂ) r_t ×ˢ ball (0 : K5Dir) r₁) := by
      intro p hp
      have htx : p.1 • x ∈ ball (0 : MPt) r_pt := by
        rw [mem_ball_zero_iff, norm_smul]
        have h1 : ‖p.1‖ < r_pt / (‖x‖ + 1) := mem_ball_zero_iff.mp hp.1
        have h2 : ‖p.1‖ * ‖x‖ ≤ (r_pt / (‖x‖ + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
        have h3 : (r_pt / (‖x‖ + 1)) * ‖x‖ < r_pt := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
        exact h2.trans_lt h3
      exact AnalyticAt.comp (g := fun p' : MPt × K5Dir => δG ch p'.1 p'.2)
        (f := fun p' : ℂ × K5Dir => (p'.1 • x, p'.2))
        (hδG_ana ch (p.1 • x, p.2) ⟨htx, ball_subset_ball hr₁_le hp.2⟩)
        ((analyticAt_fst.fun_smul analyticAt_const).prod analyticAt_snd)
    exact (C_6_amp_coeff_spatial_deriv K5Dir (ball (0 : K5Dir) r₁) r_t _ isOpen_ball hr_t hF_on).1
      (m + 3) q hq
  have hu_eval_ana : ∀ (u : K5Dir → D5Poly),
      (∀ q ∈ ball (0 : K5Dir) r₁, u q ∈ d5Hom (m + 3)) →
      (∀ e : Index →₀ ℕ, AnalyticOnNhd ℂ (fun q => (u q).coeff e) (ball (0 : K5Dir) r₁)) →
      ∀ x : MPt, AnalyticOnNhd ℂ (fun q => MvPolynomial.eval x (u q)) (ball (0 : K5Dir) r₁) := by
    intro u huh hua x q hq
    let S := (Finsupp.finite_of_degree_eq (σ := Index) (m + 3)).toFinset
    have hev : (fun w => MvPolynomial.eval x (u w)) =ᶠ[𝓝 q]
        fun w => ∑ e ∈ S, (u w).coeff e * ∏ a : Index, x a ^ e a := by
      filter_upwards [isOpen_ball.mem_nhds hq] with w hw
      have hsup : (u w).support ⊆ S := fun e he => by
        rw [Set.Finite.mem_toFinset]
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp he) ((show (u w).IsHomogeneous (m + 3) from huh w hw).coeff_eq_zero hne)
      rw [MvPolynomial.eval_eq']
      exact Finset.sum_subset hsup fun e _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    refine AnalyticAt.congr (Finset.analyticAt_fun_sum S fun e _ =>
      (hua e q hq).fun_mul analyticAt_const) hev.symm
  -- Global `O(1, 1)` section on `ℙ¹ × ℙ¹`
  let ψ00 : MPt → K5Dir → ℂ := fun x q =>
    ampTaylorCoeff (fun t : ℂ => δG (false, false) (t • x) q) (m + 3) - MvPolynomial.eval x (u00 q)
  have hψ00_bilin : ∀ x : MPt, ∀ q ∈ ball (0 : K5Dir) r₁,
      ψ00 x q = ft2FlatScalar (false, false) (generationEvaluation (ψ00 x)) q := fun x =>
    ctm_o11_bilinear_of_two_edges hr₁
      (fun q hq => (hδG_rad_ana (false, false) x q hq).fun_sub
        (hu_eval_ana u00 (fun w hw => (hu_hom w hw).1) (fun e => (hu_hol e).1) x q hq))
      (fun q hq => (hδG_rad_ana (true, false) x q hq).fun_sub
        (hu_eval_ana u10 (fun w hw => (hu_hom w hw).2.1) (fun e => (hu_hol e).2.1) x q hq))
      (fun q hq => (hδG_rad_ana (false, true) x q hq).fun_sub
        (hu_eval_ana u01 (fun w hw => (hu_hom w hw).2.2) (fun e => (hu_hol e).2.2) x q hq))
      (hglue_pi x) (hglue_kap x)
  have hcorner_in : ∀ a b : Bool, (![if a then (1 : ℂ) else 0, if b then 1 else 0] : K5Dir) ∈
      ball (0 : K5Dir) r₁ := fun a b => by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff (zero_lt_one.trans hr₁)).2 fun s => lt_of_le_of_lt ?_ hr₁
    cases a <;> cases b <;> fin_cases s <;> norm_num
  let P_ψ : K5Dir → D5Poly := fun q =>
    ctmHomTaylorPoly (fun x => δG (false, false) x q) (m + 3) - u00 q
  have hP_ψ_spec : ∀ q ∈ ball (0 : K5Dir) r₁, P_ψ q ∈ d5Hom (m + 3) ∧
      ∀ x : MPt, MvPolynomial.eval x (P_ψ q) = ψ00 x q := fun q hq => by
    have hana_q : AnalyticAt ℂ (fun x => δG (false, false) x q) 0 :=
      AnalyticAt.comp (g := fun p' : MPt × K5Dir => δG (false, false) p'.1 p'.2)
        (f := fun x : MPt => (x, q))
        (hδG_ana (false, false) (0, q) ⟨mem_ball_self hrpt, ball_subset_ball hr₁_le hq⟩)
        (analyticAt_id.prod analyticAt_const)
    have hs := ft13_homTaylorPoly_spec hana_q (m + 3)
    exact ⟨Submodule.sub_mem _ hs.1 (hu_hom q hq).1, fun x => by
      simp only [P_ψ, map_sub, hs.2.1 x, ψ00]⟩
  let V_poly : Index → D5Poly := fun a =>
    match a with
    | (0, 0) => P_ψ ![0, 0]
    | (1, 0) => P_ψ ![1, 0] - P_ψ ![0, 0]
    | (0, 1) => P_ψ ![0, 1] - P_ψ ![0, 0]
    | (1, 1) => P_ψ ![1, 1] - P_ψ ![1, 0] - P_ψ ![0, 1] + P_ψ ![0, 0]
  have hV_hom : ∀ a : Index, V_poly a ∈ d5Hom (m + 3) := fun ⟨a1, a2⟩ => by
    fin_cases a1 <;> fin_cases a2
    · exact (hP_ψ_spec ![0, 0] (by simpa using hcorner_in false false)).1
    · exact Submodule.sub_mem _
        (hP_ψ_spec ![0, 1] (by simpa using hcorner_in false true)).1
        (hP_ψ_spec ![0, 0] (by simpa using hcorner_in false false)).1
    · exact Submodule.sub_mem _
        (hP_ψ_spec ![1, 0] (by simpa using hcorner_in true false)).1
        (hP_ψ_spec ![0, 0] (by simpa using hcorner_in false false)).1
    · exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (hP_ψ_spec ![1, 1] (by simpa using hcorner_in true true)).1
        (hP_ψ_spec ![1, 0] (by simpa using hcorner_in true false)).1)
        (hP_ψ_spec ![0, 1] (by simpa using hcorner_in false true)).1)
        (hP_ψ_spec ![0, 0] (by simpa using hcorner_in false false)).1
  have hV_eval : ∀ x : MPt, ∀ a : Index,
      MvPolynomial.eval x (V_poly a) = generationEvaluation (ψ00 x) a := fun x ⟨a1, a2⟩ => by
    have h00 := (hP_ψ_spec ![0, 0] (by simpa using hcorner_in false false)).2 x
    have h10 := (hP_ψ_spec ![1, 0] (by simpa using hcorner_in true false)).2 x
    have h01 := (hP_ψ_spec ![0, 1] (by simpa using hcorner_in false true)).2 x
    have h11 := (hP_ψ_spec ![1, 1] (by simpa using hcorner_in true true)).2 x
    fin_cases a1 <;> fin_cases a2 <;> simp [V_poly, generationEvaluation, h00, h10, h01, h11]
  let ξ : D5Vec := fun b => ∑ a : Index, FixedTangent.metric b a • V_poly a
  have hξ_hom : ξ ∈ d5HomVec (m + 3) := by
    refine (Submodule.mem_iInf _).mpr fun b => Submodule.mem_comap.mpr ?_
    change (∑ a : Index, FixedTangent.metric b a • V_poly a) ∈ d5Hom (m + 3)
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hV_hom a)
  -- Show `δA_poly - h.1 = d5Killing ξ` using `ft13_sym_tf_zero_of_null_quad`!
  have hdiff_eq : δA_poly = h.1 + d5Killing ξ := by
    funext a b
    apply MvPolynomial.funext; intro x
    let M : Matrix Index Index ℂ := fun c d => MvPolynomial.eval x (δA_poly c d - (h.1 c d + d5Killing ξ c d))
    have hM_sym : ∀ c d : Index, M c d = M d c := fun c d => by
      have hs1 : δA_poly c d = δA_poly d c := sub_eq_zero.mp (LinearMap.mem_ker.mp
        ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hmem.1.2 c) d))
      have hs2 : h.1 c d = h.1 d c := sub_eq_zero.mp (LinearMap.mem_ker.mp
        ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h.2.1.2 c) d))
      have hs3 : d5Killing ξ c d = d5Killing ξ d c := by
        simp only [d5Killing, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, d5Ev1, LinearMap.proj_apply,
          FixedTangent.metric_symmetric c d]
        abel
      dsimp only [M]; rw [hs1, hs2, hs3]
    have hM_tf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d) = 0 := by
      have ht1 : d5Trace δA_poly = 0 := hmem.2
      have ht2 : d5Trace h.1 = 0 := h.2.2
      have ht3 : d5Trace (d5Killing ξ) = 0 := ctm_trace_killing_zero ξ
      have htot : d5Trace (fun c d => δA_poly c d - (h.1 c d + d5Killing ξ c d)) = 0 := by
        have heq : (fun c d => δA_poly c d - (h.1 c d + d5Killing ξ c d)) = δA_poly - (h.1 + d5Killing ξ) := rfl
        rw [heq, map_sub, map_add, ht1, ht2, ht3, add_zero, sub_self]
      have hev := congrArg (MvPolynomial.eval x) htot
      simp only [d5Trace, LinearMap.sum_apply, LinearMap.smul_apply, d5Ev2, d5Ev1,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sum, MvPolynomial.smul_eval, map_zero,
        FixedTangent.metricInverse_eq_metric] at hev
      exact hev
    have hM_null : ∀ j : Fin 9,
        let u := nineDirectionGrid (K := ℂ) j
        let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
        metricPair M k k = 0 := by
      intro j u k
      let q : K5Dir := ![u.1, u.2]
      have hq_in : q ∈ ball (0 : K5Dir) r₁ := by
        rw [mem_ball_zero_iff]
        refine (pi_norm_lt_iff (zero_lt_one.trans hr₁)).2 fun s => lt_of_le_of_lt ?_ hr₁
        fin_cases j <;> fin_cases s <;> norm_num [q, u, nineDirectionGrid]
      have hP_eq : P_ψ q = ∑ c : Index, k c • ξ c := by
        apply MvPolynomial.funext; intro y
        rw [(hP_ψ_spec q hq_in).2 y, hψ00_bilin y q hq_in]
        simp only [map_sum, MvPolynomial.smul_eval, ξ, hV_eval y]
        have hpair : (∑ c : Index, k c * ∑ d : Index, FixedTangent.metric c d * generationEvaluation (ψ00 y) d) =
            metricPair FixedTangent.metric k (generationEvaluation (ψ00 y)) := by
          simp [metricPair, dotProduct, Matrix.mulVec]
        rw [hpair]
        simp [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          FixedTangent.metric, epsilonLower, k, ft2RayDir, ft2Sign, ft2Coord, ft2FlatScalar,
          p1Hat, p1Other, q]
        ring
      have hray_eq := congrArg (fun P => MvPolynomial.eval x (wRayD k P)) hP_eq
      have hana_q : AnalyticAt ℂ (fun y => δG (false, false) y q) 0 :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => δG (false, false) p'.1 p'.2)
          (f := fun y : MPt => (y, q))
          (hδG_ana (false, false) (0, q) ⟨mem_ball_self hrpt, ball_subset_ball hr₁_le hq_in⟩)
          (analyticAt_id.prod analyticAt_const)
      have hL1 : MvPolynomial.eval x (wRayD k (ctmHomTaylorPoly (fun y => δG (false, false) y q) (m + 3))) =
          (1 / 2 : ℂ) * MvPolynomial.eval x (wTensorValue δA_poly k) := by
        rw [(ft13_homTaylorPoly_spec hana_q (m + 2)).2.2 x k]
        have hev_t : (fun t : ℂ => fderiv ℂ (fun y => δG (false, false) y q) (t • x) k) =ᶠ[𝓝 (0 : ℂ)]
            fun t : ℂ => (1 / 2 : ℂ) * ∑ c : Index, ∑ d : Index, k c * k d * δA (t • x) c d := by
          have ht_in : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t • x ∈ ball (0 : MPt) r_pt :=
            ctm_eventually_smul (isOpen_ball.mem_nhds (mem_ball_self hrpt)) x
          filter_upwards [ht_in] with t ht
          have he : 2 * fderiv ℂ (fun y => δG (false, false) y q) (t • x) k = metricPair (δA (t • x)) k k :=
            hEik_lin (t • x) ht q (ball_subset_ball hr₁_le hq_in)
          have hpair : metricPair (δA (t • x)) k k =
              ∑ c : Index, ∑ d : Index, k c * k d * δA (t • x) c d := by
            simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
          rw [hpair] at he
          linear_combination he / 2
        have hcongr : ampTaylorCoeff (fun t : ℂ => fderiv ℂ (fun y => δG (false, false) y q) (t • x) k) (m + 2) =
            ampTaylorCoeff (fun t : ℂ => (1 / 2 : ℂ) * ∑ c : Index, ∑ d : Index, k c * k d * δA (t • x) c d) (m + 2) := by
          show (((m + 2).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 2) _ 0 (fun _ => 1) = _
          rw [(hev_t.iteratedFDeriv ℂ (m + 2)).eq_of_nhds]; rfl
        rw [hcongr]
        have hδA_sl : ∀ c d : Index, AnalyticAt ℂ (fun t : ℂ => δA (t • x) c d) 0 := fun c d =>
          AnalyticAt.comp (g := fun y => δA y c d) (f := fun t : ℂ => t • x)
            (by simpa using hδA_ana c d 0 (mem_ball_self hrpt)) (analyticAt_id.fun_smul analyticAt_const)
        rw [ctm_ampTaylorCoeff_const_mul (1 / 2 : ℂ)
            (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
              Finset.analyticAt_fun_sum Finset.univ fun d _ =>
                analyticAt_const.fun_mul (hδA_sl c d)) (m + 2),
          ctm_ampTaylorCoeff_sum Finset.univ (fun c t => ∑ d : Index, k c * k d * δA (t • x) c d)
            (fun c _ => Finset.analyticAt_fun_sum Finset.univ fun d _ =>
              analyticAt_const.fun_mul (hδA_sl c d)) (m + 2)]
        simp only [wTensorValue, map_sum, MvPolynomial.smul_eval]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ctm_ampTaylorCoeff_sum Finset.univ (fun d t => k c * k d * δA (t • x) c d)
          (fun d _ => analyticAt_const.fun_mul (hδA_sl c d)) (m + 2)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ctm_ampTaylorCoeff_const_mul _ (hδA_sl c d) (m + 2),
          (ft13_homTaylorPoly_spec (hδA_ana c d 0 (mem_ball_self hrpt)) (m + 2)).2.1 x]
      have hL2 : MvPolynomial.eval x (wRayD k (u00 q)) = (1 / 2 : ℂ) * MvPolynomial.eval x (wTensorValue h.1 k) := by
        have hray : wRayD k (u00 q) = (1 / 2 : ℂ) • wTensorValue h.1 k := hu_ray q hq_in
        rw [hray, MvPolynomial.smul_eval]
      have hR : MvPolynomial.eval x (wRayD k (∑ c : Index, k c • ξ c)) =
          (1 / 2 : ℂ) * MvPolynomial.eval x (wTensorValue (d5Killing ξ) k) := by
        have hk_null : (∑ c : Index, ∑ d : Index, k c * k d * FixedTangent.metric c d) = 0 := by
          simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower,
            k, ft2RayDir, ft2Sign, ft2Coord, p1Hat, p1Other]
          ring
        have hKill_w : wTensorValue (d5Killing ξ) k = (2 : ℂ) • wRayD k (∑ c : Index, k c • ξ c) :=
          ctm_wTensorValue_killing ξ k hk_null
        rw [hKill_w, MvPolynomial.smul_eval]; ring
      rw [show P_ψ q = ctmHomTaylorPoly (fun y => δG (false, false) y q) (m + 3) - u00 q from rfl,
        map_sub, map_sub, hL1, hL2, hR] at hray_eq
      have hpair_M : metricPair M k k =
          MvPolynomial.eval x (wTensorValue δA_poly k) - MvPolynomial.eval x (wTensorValue h.1 k) -
            MvPolynomial.eval x (wTensorValue (d5Killing ξ) k) := by
        simp only [M, metricPair, dotProduct, Matrix.mulVec, wTensorValue, map_sum,
          MvPolynomial.smul_eval, map_sub, map_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hpair_M]
      linear_combination 2 * hray_eq
    have hM0 := ft13_sym_tf_zero_of_null_quad M hM_sym hM_tf hM_null
    have h0 := congrFun (congrFun hM0 a) b
    dsimp only [M] at h0
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  rw [Submodule.Quotient.eq]
  change (⟨δA_poly, hmem⟩ - h : d5SymTF (m + 2)).1 ∈ d5KillingImage (m + 3)
  refine ⟨ξ, hξ_hom, ?_⟩
  change d5Killing ξ = δA_poly - h.1
  rw [hdiff_eq]; abel

/-! ## Part 4: Core Theorem 2 (M2) — C.1 lift series gives `[δA_poly m] = Δc m` -/

private theorem ctm_generationFlatNull_eq_ft2RayDir {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) (i : K5Chart) (z : P9Pt) :
    generationFlatNull P i z = ft2RayDir i z := by
  have hpc : P.physicalChart i = (!i.2, !i.1) := hP.2.2.2.1 i
  funext ⟨a, b⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [generationFlatNull, generationHilbertFrameSign, hpc, nullDir, p1Spinor,
      ft2RayDir, ft2Sign, ft2Coord, p1Hat, p1Other]

private theorem ctm_hitBase_eq_ft2RayBase {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) (i : K5Chart) (z : P9Pt) :
    hitBase (P.physicalChart i) (generationFlatToPhysical z) = ft2RayBase i z := by
  have hpc : P.physicalChart i = (!i.2, !i.1) := hP.2.2.2.1 i
  funext ⟨a, b⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, generationFlatToPhysical, hpc, ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem ctm_ft2_line (i : K5Chart) (x : MPt) (q : K5Dir) :
    let z₀ := k5Jet1 (ft2FlatScalar i x) q
    x = ft2RayBase i z₀ + (ft2Sign i * x (p1Other i.2, p1Other i.1)) • ft2RayDir i z₀ := by
  intro z₀
  have hjet : z₀ = ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
      x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
      -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] := by
    let π₀ := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ)
    let π₁ := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ)
    have hda := (((hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat i.2, p1Hat i.1)) q).fun_add
      (π₀.hasFDerivAt.mul_const (x (p1Other i.2, p1Hat i.1)))).fun_add
      (π₁.hasFDerivAt.mul_const (x (p1Hat i.2, p1Other i.1)))).fun_add
      ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const (x (p1Other i.2, p1Other i.1)))
    have heq : fderiv ℂ (ft2FlatScalar i x) q = _ := hda.fderiv
    funext d; unfold z₀ k5Jet1; rw [heq]; fin_cases d <;> simp [ft2FlatScalar, π₀, π₁] <;> ring
  funext ⟨a, b⟩
  rw [hjet]
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [ft2RayBase, ft2RayDir, ft2Sign, ft2Coord, p1Hat, p1Other] <;> ring

private theorem ctm_rayDir_mul (i j : K5Chart) {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z := by
  funext ⟨a, b⟩
  by_cases hc1 : i.1 = j.1 <;> by_cases hc2 : i.2 = j.2
  · rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    dsimp only at hc1 hc2; subst hc1; subst hc2
    cases i1 <;> cases i2 <;> fin_cases a <;> fin_cases b <;>
      simp [ft2RayDir, ft2Sign, ft2Coord, k5Transition, k5Multiplier, p1Hat, p1Other]
  · have h2 : z 2 ≠ 0 := hz.2 hc2
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    dsimp only at hc1 hc2; subst hc1
    have hj2 : j2 = !i2 := by cases i2 <;> cases j2 <;> first | rfl | exact absurd rfl hc2
    subst hj2
    cases i1 <;> cases i2 <;> fin_cases a <;> fin_cases b <;>
      simp [ft2RayDir, ft2Sign, ft2Coord, k5Transition, k5FlipKappa, k5Multiplier, p1Hat, p1Other] <;>
      field_simp
  · have h4 : z 4 ≠ 0 := hz.1 hc1
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    dsimp only at hc1 hc2; subst hc2
    have hj1 : j1 = !i1 := by cases i1 <;> cases j1 <;> first | rfl | exact absurd rfl hc1
    subst hj1
    cases i1 <;> cases i2 <;> fin_cases a <;> fin_cases b <;>
      simp [ft2RayDir, ft2Sign, ft2Coord, k5Transition, k5FlipPi, k5Multiplier, p1Hat, p1Other] <;>
      field_simp
  · have h4 : z 4 ≠ 0 := hz.1 hc1
    have h2 : z 2 ≠ 0 := hz.2 hc2
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    dsimp only at hc1 hc2
    have hj1 : j1 = !i1 := by cases i1 <;> cases j1 <;> first | rfl | exact absurd rfl hc1
    have hj2 : j2 = !i2 := by cases i2 <;> cases j2 <;> first | rfl | exact absurd rfl hc2
    subst hj1; subst hj2
    cases i1 <;> cases i2 <;> fin_cases a <;> fin_cases b <;>
      simp [ft2RayDir, ft2Sign, ft2Coord, k5Transition, k5FlipPi, k5FlipKappa, k5Multiplier, p1Hat, p1Other] <;>
      field_simp

/-- **M2 (C.1 series contact-to-metric class identification)**: for any guarded C.1 presentation
`P` and any two stages `trial, next` whose point maps differ by `-X_H • highestGenerator N` where
`H` is the `HasSum` series of `P.liftCorrection (m + 2) (Δc m)` on the two independent edges into
`(false, false)`, the degree-`(m + 2)` spatial Taylor polynomial `δA_poly m` of the top-order
auxiliary-metric shift `δA` represents `Δc m` in `D5C (m + 2)` for every `m : ℕ`. -/
private theorem ft13_contact_to_metric_of_c1_series [FT13CtmCtx] {N : ℕ}
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (R_guard : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R_guard).liftCorrection)
    (trial next : GenerationStage (N + 1))
    (H : K5Chart → K5Chart → P9Pt → ℂ)
    (Δc : (m : ℕ) → D5C (m + 2))
    {e r r_pt r_dir : ℝ} (he : 0 < e) (hr1 : 1 < r) (hrG : r < R_guard)
    (hrpt : 0 < r_pt) (hrdir : 1 < r_dir)
    (hNextOv : ∀ i j, next.overlap i j =
      {x | x ∈ k5Tube e r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube e r})
    (hFin_t : IsFiniteContactStage trial)
    (hFin_n : IsFiniteContactStage next)
    (hLaw_t : FT4FiveCoordinateLaw trial trial.graph (ball (0 : MPt) r_pt) r_dir)
    (hLaw_n : FT4FiveCoordinateLaw next next.graph (ball (0 : MPt) r_pt) r_dir)
    (hG_t_hol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hG_n_hol : ∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hRes_t : ∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph i x q) = ft2FlatScalar i x q)
    (hRes_n : ∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph i x q) = ft2FlatScalar i x q)
    (hRestr_G : ∀ x ∈ ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph i x q) = restriction N (trial.graph i x q))
    (hRes_pt_t : ∀ i j, ∀ z ∈ trial.overlap i j,
      (fun d => residue (N + 1) (trial.point i j z d)) = k5Transition i j z)
    (hOv_sub : ∀ i j, next.overlap i j ⊆ trial.overlap i j)
    (hShift : ∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
      next.point i j z d - trial.point i j z d =
        -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N)
    (hH_cg : ∀ i j, H i j ∈ k5CubicGauge (next.overlap j i))
    (hH_sum : ∀ i j, P.independent i j → ∀ w ∈ next.overlap j i,
      HasSum (fun m : ℕ => P.liftCorrection (m + 2) (Δc m) i j w) (H i j w))
    (hEik_t : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε y)⁻¹ y q) = 0)
    (hEik_n : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε y)⁻¹ y q) = 0) :
    let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
    let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
    let δA : MPt → Matrix Index Index ℂ := fun x a b =>
      ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
    ∀ m : ℕ,
      let δA_poly : D5Tensor := fun a b => ctmHomTaylorPoly (fun x => δA x a b) (m + 2)
      ∃ hmem : δA_poly ∈ d5SymTF (m + 2),
        (Submodule.Quotient.mk ⟨δA_poly, hmem⟩ : D5C (m + 2)) = Δc m := by
  intro A_t A_n δA m δA_poly
  have hH_ana : ∀ i j, AnalyticOnNhd ℂ (H i j) (next.overlap j i) := fun i j => by
    have hcalc := C_5_ideal_calculus 5 k5NormalIdx (next.overlap j i) (hFin_n.2.1 j i).1
    exact (hcalc.1 _).mp (hcalc.2.1 0 _ (hcalc.2.1 1 _ (hcalc.2.1 2 _ (hH_cg i j))))
  -- Obtain holomorphic fixed primitives from closed `C_c_1_fixed_lift`
  have hPrim : HasSec5HolomorphicFixedPrimitives P := by
    have hQ := (C_c_1_fixed_lift C_5_poly_pderiv_hom).2.1 P hP R_guard r e he hr1 hrG
    obtain ⟨δ_p, R_p, hδ_p, hR_p, hprim⟩ := hQ
    refine ⟨δ_p, R_p, hδ_p, hR_p, fun n hn h_rep => ?_⟩
    obtain ⟨u, hu_sc, hu_ray, hu_lift⟩ := hprim n hn h_rep
    refine ⟨u, hu_sc, hu_ray, fun i j z hz hov hw => ?_⟩
    rw [hLift]
    exact hu_lift i j z hz hov hw
  obtain ⟨δ_p, R_p, hδ_p, hR_p, hprim⟩ := hPrim
  have hrep_ex : ∀ n : ℕ, ∃ h_rep : d5SymTF (n + 2), Submodule.Quotient.mk h_rep = Δc n :=
    fun n => Submodule.Quotient.mk_surjective _ (Δc n)
  choose h_rep h_rep_eq using hrep_ex
  have hu_ex : ∀ n : ℕ, ∃ u : WChart0,
      WScalar0 R_p (n + 3) u ∧
      (∀ i, ∀ z ∈ k5Tube δ_p R_p,
        wRayD (generationFlatNull P i z) (u i.swap (z 2, z 4)) =
          (1 / 2 : ℂ) • wTensorValue (h_rep n).1 (generationFlatNull P i z)) ∧
      (∀ i j, ∀ z ∈ k5Tube δ_p R_p, z ∈ k5Overlap i j → k5Transition i j z ∈ k5Tube δ_p R_p →
        P.liftCorrection (n + 2) (Δc n) i j (k5Transition i j z) =
          k5Multiplier i j z * MvPolynomial.eval (hitBase (P.physicalChart i) (generationFlatToPhysical z))
              (u i.swap (z 2, z 4)) -
            MvPolynomial.eval (hitBase (P.physicalChart i) (generationFlatToPhysical z))
              (u j.swap ((k5Transition i j z) 2, (k5Transition i j z) 4))) := fun n => by
    obtain ⟨u, h1, h2, h3⟩ := hprim (n + 2) (by omega) (h_rep n)
    rw [h_rep_eq n] at h3
    exact ⟨u, h1, h2, h3⟩
  choose u_all hu_sc hu_ray hu_lift using hu_ex
  let r₁ : ℝ := min (min r_dir r) R_p
  have hr₁ : 1 < r₁ := lt_min (lt_min hrdir hr1) hR_p
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  have hr₁_dir : r₁ ≤ r_dir := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_r : r₁ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_Rp : r₁ ≤ R_p := min_le_right _ _
  -- Ray-constancy lemma: for any `n`, `P.liftCorrection (n + 2) (Δc n) i j w₀` equals `m * eval x u_i - eval x u_j`!
  have hlift_eval_x : ∀ (n : ℕ) (i j : K5Chart) (x : MPt) (q : K5Dir),
      let z₀ := k5Jet1 (ft2FlatScalar i x) q
      z₀ ∈ k5Tube δ_p R_p → z₀ ∈ k5Overlap i j → k5Transition i j z₀ ∈ k5Tube δ_p R_p →
      P.liftCorrection (n + 2) (Δc n) i j (k5Transition i j z₀) =
        k5Multiplier i j z₀ * MvPolynomial.eval x (u_all n i.swap (z₀ 2, z₀ 4)) -
          MvPolynomial.eval x (u_all n j.swap ((k5Transition i j z₀) 2, (k5Transition i j z₀) 4)) := by
    intro n i j x q z₀ hz_t hz_ov hw_t
    rw [hu_lift n i j z₀ hz_t hz_ov hw_t, ctm_hitBase_eq_ft2RayBase hP i z₀]
    let k := ft2RayDir i z₀
    let P_diff : D5Poly :=
      k5Multiplier i j z₀ • u_all n i.swap (z₀ 2, z₀ 4) -
        u_all n j.swap ((k5Transition i j z₀) 2, (k5Transition i j z₀) 4)
    have hD0 : wRayD k P_diff = 0 := by
      have h1 : wRayD k (u_all n i.swap (z₀ 2, z₀ 4)) = (1 / 2 : ℂ) • wTensorValue (h_rep n).1 k := by
        simpa only [k, ctm_generationFlatNull_eq_ft2RayDir hP i z₀] using hu_ray n i z₀ hz_t
      have h2 := hu_ray n j (k5Transition i j z₀) hw_t
      rw [ctm_generationFlatNull_eq_ft2RayDir hP j (k5Transition i j z₀), ctm_rayDir_mul i j hz_ov] at h2
      have hmul_ne : k5Multiplier i j z₀ ≠ 0 := by
        unfold k5Multiplier
        refine mul_ne_zero ?_ ?_
        · split_ifs with hc
          · exact one_ne_zero
          · exact inv_ne_zero (hz_ov.1 hc)
        · split_ifs with hc
          · exact one_ne_zero
          · exact inv_ne_zero (hz_ov.2 hc)
      have hwD_smul : ∀ (c : ℂ) (P : D5Poly), wRayD (c • k) P = c • wRayD k P := fun c P => by
        rw [ctm_wRayD_apply, ctm_wRayD_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, smul_smul]
      have hwT_smul : wTensorValue (h_rep n).1 (k5Multiplier i j z₀ • k) =
          (k5Multiplier i j z₀ * k5Multiplier i j z₀) • wTensorValue (h_rep n).1 k := by
        unfold wTensorValue
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; ring
      rw [hwD_smul, hwT_smul, smul_smul] at h2
      have h2' : wRayD k (u_all n j.swap ((k5Transition i j z₀) 2, (k5Transition i j z₀) 4)) =
          (k5Multiplier i j z₀ * (1 / 2 : ℂ)) • wTensorValue (h_rep n).1 k := by
        have := congrArg ((k5Multiplier i j z₀)⁻¹ • ·) h2
        rw [smul_smul, inv_mul_cancel₀ hmul_ne, one_smul, smul_smul] at this
        exact this.trans (by congr 1; field_simp [hmul_ne])
      dsimp only [P_diff]
      have hsm : wRayD k (k5Multiplier i j z₀ • u_all n i.swap (z₀ 2, z₀ 4)) =
          k5Multiplier i j z₀ • wRayD k (u_all n i.swap (z₀ 2, z₀ 4)) :=
        (wRayD k).toLinearMap.map_smul _ _
      rw [map_sub, hsm, h1, h2', smul_smul, sub_self]
    have hconst := ctm_eval_const_of_wRayD_zero hD0 (ft2RayBase i z₀) (ft2Sign i * x (p1Other i.2, p1Other i.1))
    rw [← ctm_ft2_line i x q] at hconst
    simpa only [P_diff, map_sub, MvPolynomial.smul_eval] using hconst.symm
  -- Homogeneity scaling of `z₀(t • x)` and `P.liftCorrection (n + 2) (Δc n)`
  have hhom_eval : ∀ (n : ℕ) (P : D5Poly), P ∈ d5Hom n → ∀ (t : ℂ) (x : MPt),
      MvPolynomial.eval (t • x) P = t ^ n * MvPolynomial.eval x P := by
    intro n P hPh t x
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdeg : e.degree = n := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp he) ((show P.IsHomogeneous n from hPh).coeff_eq_zero hne)
    have hprod : ∏ a : Index, (t • x) a ^ e a = t ^ n * ∏ a : Index, x a ^ e a := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum_deg : ∑ a : Index, e a = n := by
        rw [← hdeg]
        exact (Finset.sum_subset (Finset.subset_univ e.support) fun a _ ha =>
          Finsupp.notMem_support_iff.mp ha).symm
      rw [hsum_deg]
    rw [hprod]; ring
  -- Glue relation on each of the two independent edges `(true, false) → (false, false)` and `(false, true) → (false, false)`
  have hedge_glue : ∀ (σ : P1P1Chart), (σ = (false, true) ∨ σ = (true, false)) →
      ∀ (x : MPt) (p : ℂ × ℂ), p ∈ p1p1Overlap r₁ σ (false, false) →
        let i := σ.swap
        let q : K5Dir := ![p.1, p.2]
        let q' : K5Dir := ![(p1p1Coord σ (false, false) p).1, (p1p1Coord σ (false, false) p).2]
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          (ampTaylorCoeff (fun t : ℂ =>
              jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
                jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) (m + 3) -
            MvPolynomial.eval x (u_all m σ (p.1, p.2))) =
          ampTaylorCoeff (fun t : ℂ =>
              jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
                jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1)) (m + 3) -
            MvPolynomial.eval x (u_all m (false, false) (q' 0, q' 1)) := by
    intro σ hσ x p hp i q q'
    have hInd : P.independent i (false, false) := by
      rcases hσ with rfl | rfl <;> [exact hP.1; exact hP.2.1]
    have hp_dir : p ∈ p1p1Overlap r_dir σ (false, false) :=
      ⟨⟨hp.1.1.trans_le hr₁_dir, fun hc => (inv_anti₀ hr₁0 hr₁_dir).trans_lt (hp.1.2 hc)⟩,
       ⟨hp.2.1.trans_le hr₁_dir, fun hc => (inv_anti₀ hr₁0 hr₁_dir).trans_lt (hp.2.2 hc)⟩⟩
    have hq'_norm : ‖q' 0‖ < r₁ ∧ ‖q' 1‖ < r₁ := by
      constructor
      · rcases hσ with rfl | rfl
        · simpa [q', p1p1Coord, p1FactorCoord] using hp.1.1
        · have h1 := hp.1.2 (by decide)
          have hq0 : q' 0 = p.1⁻¹ := by simp [q', p1p1Coord, p1FactorCoord]
          rw [hq0, norm_inv, ← inv_inv r₁]
          exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans h1) (inv_pos.mpr hr₁0)).2 h1
      · rcases hσ with rfl | rfl
        · have h2 := hp.2.2 (by decide)
          have hq1 : q' 1 = p.2⁻¹ := by simp [q', p1p1Coord, p1FactorCoord]
          rw [hq1, norm_inv, ← inv_inv r₁]
          exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans h2) (inv_pos.mpr hr₁0)).2 h2
        · simpa [q', p1p1Coord, p1FactorCoord] using hp.2.1
    have hz_k5 : ∀ t : ℂ, k5Jet1 (ft2FlatScalar i (t • x)) q ∈ k5Overlap i (false, false) := fun t => by
      have hz2 : k5Jet1 (ft2FlatScalar i (t • x)) q 2 = p.1 := rfl
      have hz4 : k5Jet1 (ft2FlatScalar i (t • x)) q 4 = p.2 := rfl
      exact ⟨fun hc => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans (hp.2.2 (by simpa [i, Prod.swap] using hc))).ne',
        fun hc => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans (hp.1.2 (by simpa [i, Prod.swap] using hc))).ne'⟩
    have hmul_const : ∀ t : ℂ, k5Multiplier i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) =
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] := fun t => rfl
    have hz_cont : Continuous (fun t : ℂ => k5Jet1 (ft2FlatScalar i (t • x)) q) := by
      have hjet_eq : ∀ t : ℂ, k5Jet1 (ft2FlatScalar i (t • x)) q =
          ![t * (x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1)),
            t * (x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1)), q 0,
            -(t * (x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1))), q 1] := fun t => by
        let π₀ := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ)
        let π₁ := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ)
        have hda := (((hasFDerivAt_const (𝕜 := ℂ) ((t • x) (p1Hat i.2, p1Hat i.1)) q).fun_add
          (π₀.hasFDerivAt.mul_const ((t • x) (p1Other i.2, p1Hat i.1)))).fun_add
          (π₁.hasFDerivAt.mul_const ((t • x) (p1Hat i.2, p1Other i.1)))).fun_add
          ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const ((t • x) (p1Other i.2, p1Other i.1)))
        have heq : fderiv ℂ (ft2FlatScalar i (t • x)) q = _ := hda.fderiv
        funext d; unfold k5Jet1; rw [heq]; fin_cases d <;> simp [ft2FlatScalar, π₀, π₁] <;> ring
      simp_rw [hjet_eq]
      refine continuous_pi fun d => ?_
      fin_cases d <;> fun_prop
    have hz0_eq : k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q = ![0, 0, p.1, 0, p.2] := by
      rw [zero_smul]
      have h0 : ft2FlatScalar i 0 = fun _ => 0 := funext fun _ => by simp [ft2FlatScalar]
      simp [k5Jet1, h0, q]
    have hw0_eq : k5Transition i (false, false) ![0, 0, p.1, 0, p.2] = ![0, 0, q' 0, 0, q' 1] := by
      rcases hσ with rfl | rfl <;> funext d <;> fin_cases d <;>
        simp [i, q', k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord]
    have ht_dom : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
        t • x ∈ ball (0 : MPt) r_pt ∧
        k5Jet1 (ft2FlatScalar i (t • x)) q ∈ next.overlap i (false, false) ∧
        k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) ∈ next.overlap (false, false) i ∧
        k5Jet1 (ft2FlatScalar i (t • x)) q ∈ k5Tube δ_p R_p ∧
        k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) ∈ k5Tube δ_p R_p := by
      have htr_cont : ContinuousAt (fun t : ℂ => k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) (0 : ℂ) :=
        ContinuousAt.comp (g := k5Transition i (false, false))
          (f := fun t : ℂ => k5Jet1 (ft2FlatScalar i (t • x)) q)
          (C_5_flat_charts_contact.1 i (false, false) _ (hz_k5 0)).1.continuousAt
          (hz_cont.continuousAt (x := (0 : ℂ)))
      have htube_open : ∀ δ' R' : ℝ, IsOpen (k5Tube δ' R') := fun δ' R' =>
        (isOpen_lt (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous.norm continuous_const).inter
          ((isOpen_lt (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous.norm continuous_const).inter
            ((isOpen_lt (ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous.norm continuous_const).inter
              ((isOpen_lt (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous.norm continuous_const).inter
                (isOpen_lt (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous.norm continuous_const))))
      have hz0_e : (![0, 0, p.1, 0, p.2] : P9Pt) ∈ k5Tube e r :=
        ⟨by simpa using he, by simpa using he, by simpa using he,
          hp.1.1.trans_le hr₁_r, hp.2.1.trans_le hr₁_r⟩
      have hw0_e : (![0, 0, q' 0, 0, q' 1] : P9Pt) ∈ k5Tube e r :=
        ⟨by simpa using he, by simpa using he, by simpa using he,
          hq'_norm.1.trans_le hr₁_r, hq'_norm.2.trans_le hr₁_r⟩
      have hz0_p : (![0, 0, p.1, 0, p.2] : P9Pt) ∈ k5Tube δ_p R_p :=
        ⟨by simpa using hδ_p, by simpa using hδ_p, by simpa using hδ_p,
          hp.1.1.trans_le hr₁_Rp, hp.2.1.trans_le hr₁_Rp⟩
      have hw0_p : (![0, 0, q' 0, 0, q' 1] : P9Pt) ∈ k5Tube δ_p R_p :=
        ⟨by simpa using hδ_p, by simpa using hδ_p, by simpa using hδ_p,
          hq'_norm.1.trans_le hr₁_Rp, hq'_norm.2.trans_le hr₁_Rp⟩
      have hback := C_5_flat_charts_cocycle.2.1 i (false, false) _ (hz_k5 0)
      rw [hz0_eq] at hback
      have hz0_nov : (![0, 0, p.1, 0, p.2] : P9Pt) ∈ next.overlap i (false, false) := by
        rw [hNextOv i (false, false)]; exact ⟨hz0_e, hz0_eq ▸ hz_k5 0, hw0_eq.symm ▸ hw0_e⟩
      have hw0_nov : (![0, 0, q' 0, 0, q' 1] : P9Pt) ∈ next.overlap (false, false) i := by
        rw [hNextOv (false, false) i]; exact ⟨hw0_e, hw0_eq ▸ hback.1, (hw0_eq ▸ hback.2).symm ▸ hz0_e⟩
      have hz0_nov' : k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q ∈ next.overlap i (false, false) := by
        rw [hz0_eq]; exact hz0_nov
      have hw0_nov' : k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q) ∈ next.overlap (false, false) i := by
        rw [hz0_eq, hw0_eq]; exact hw0_nov
      have hz0_p' : k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q ∈ k5Tube δ_p R_p := by
        rw [hz0_eq]; exact hz0_p
      have hw0_p' : k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q) ∈ k5Tube δ_p R_p := by
        rw [hz0_eq, hw0_eq]; exact hw0_p
      exact (ctm_eventually_smul (isOpen_ball.mem_nhds (mem_ball_self hrpt)) x).and
        ((hz_cont.continuousAt.eventually ((hFin_n.2.1 i (false, false)).1.mem_nhds hz0_nov')).and
        ((htr_cont.eventually ((hFin_n.2.1 (false, false) i).1.mem_nhds hw0_nov')).and
        ((hz_cont.continuousAt.eventually ((htube_open δ_p R_p).mem_nhds hz0_p')).and
        (htr_cont.eventually ((htube_open δ_p R_p).mem_nhds hw0_p')))))
    obtain ⟨ρ_t, hρ_t, hball_t⟩ := Metric.mem_nhds_iff.mp ht_dom
    have hcob_ev : (fun t : ℂ =>
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          (jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
            jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) -
        (jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
          jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1))) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => H i (false, false) (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_t)] with t ht
      have hd := hball_t ht
      have hcob := ft13_contact_shift_coboundary trial next hrpt hrdir
        hFin_t hFin_n hLaw_t hLaw_n hG_t_hol hG_n_hol hRes_t hRes_n hRestr_G hRes_pt_t hOv_sub
        hd.1 σ (false, false) (H i (false, false)) (hShift i (false, false)) (hH_ana i (false, false))
        hp_dir hd.2.1 (hz_k5 t) hd.2.2.1
      change k5Multiplier i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) *
          (jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
            jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) -
        (jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
          jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1)) =
        H i (false, false) (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) at hcob
      rwa [hmul_const t] at hcob
    have hH_t_ana : AnalyticAt ℂ (fun t : ℂ =>
        H i (false, false) (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q))) 0 := by
      have hz_t_ana : AnalyticAt ℂ (fun t : ℂ => k5Jet1 (ft2FlatScalar i (t • x)) q) 0 := by
        have hjet_eq : ∀ t : ℂ, k5Jet1 (ft2FlatScalar i (t • x)) q =
            ![t * (x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1)),
              t * (x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1)), q 0,
              -(t * (x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1))), q 1] := fun t => by
          let π₀ := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ)
          let π₁ := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ)
          have hda := (((hasFDerivAt_const (𝕜 := ℂ) ((t • x) (p1Hat i.2, p1Hat i.1)) q).fun_add
            (π₀.hasFDerivAt.mul_const ((t • x) (p1Other i.2, p1Hat i.1)))).fun_add
            (π₁.hasFDerivAt.mul_const ((t • x) (p1Hat i.2, p1Other i.1)))).fun_add
            ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const ((t • x) (p1Other i.2, p1Other i.1)))
          have heq : fderiv ℂ (ft2FlatScalar i (t • x)) q = _ := hda.fderiv
          funext d; unfold k5Jet1; rw [heq]; fin_cases d <;> simp [ft2FlatScalar, π₀, π₁] <;> ring
        simp_rw [hjet_eq]
        refine AnalyticAt.pi fun d => ?_
        fin_cases d
        · exact analyticAt_id.fun_mul analyticAt_const
        · exact analyticAt_id.fun_mul analyticAt_const
        · exact analyticAt_const
        · exact (analyticAt_id.fun_mul analyticAt_const).fun_neg
        · exact analyticAt_const
      have hov_open : IsOpen (k5Overlap i (false, false)) := by
        refine IsOpen.inter ?_ ?_
        · change IsOpen {z : P9Pt | i.1 ≠ false → z 4 ≠ 0}
          by_cases h1 : i.1 = false
          · have heq : {z : P9Pt | i.1 ≠ false → z 4 ≠ 0} = Set.univ := by
              ext z; simp [h1]
            rw [heq]; exact isOpen_univ
          · have heq : {z : P9Pt | i.1 ≠ false → z 4 ≠ 0} =
                (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5) : P9Pt →L[ℂ] ℂ) ⁻¹' {(0 : ℂ)}ᶜ := by
              ext z; simp [h1]
            rw [heq]; exact isOpen_compl_singleton.preimage
              (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous
        · change IsOpen {z : P9Pt | i.2 ≠ false → z 2 ≠ 0}
          by_cases h2 : i.2 = false
          · have heq : {z : P9Pt | i.2 ≠ false → z 2 ≠ 0} = Set.univ := by
              ext z; simp [h2]
            rw [heq]; exact isOpen_univ
          · have heq : {z : P9Pt | i.2 ≠ false → z 2 ≠ 0} =
                (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) : P9Pt →L[ℂ] ℂ) ⁻¹' {(0 : ℂ)}ᶜ := by
              ext z; simp [h2]
            rw [heq]; exact isOpen_compl_singleton.preimage
              (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) : P9Pt →L[ℂ] ℂ).continuous
      have htr_ana : AnalyticAt ℂ (k5Transition i (false, false)) (k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q) :=
        AnalyticAt.pi fun s =>
          C_holo_osgood P9Pt (k5Overlap i (false, false)) (fun u => k5Transition i (false, false) u s)
            hov_open
            (fun u hu => (differentiableAt_pi.1 (C_5_flat_charts_contact.1 i (false, false) u hu).1 s).differentiableWithinAt)
            _ (hz_k5 0)
      have hH_at := hH_ana i (false, false) _ (hball_t (mem_ball_self hρ_t)).2.2.1
      exact AnalyticAt.comp (g := H i (false, false))
        (f := fun t => k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q))
        hH_at (AnalyticAt.comp (g := k5Transition i (false, false))
          (f := fun t => k5Jet1 (ft2FlatScalar i (t • x)) q) htr_ana hz_t_ana)
    have hH_coeff : ampTaylorCoeff (fun t : ℂ =>
        H i (false, false) (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q))) (m + 3) =
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] * MvPolynomial.eval x (u_all m σ (p.1, p.2)) -
          MvPolynomial.eval x (u_all m (false, false) (q' 0, q' 1)) := by
      refine ctm_taylorCoeff_of_hom3_series hH_t_ana hρ_t
        (a := fun n => k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          MvPolynomial.eval x (u_all n σ (p.1, p.2)) -
          MvPolynomial.eval x (u_all n (false, false) (q' 0, q' 1)))
        (fun t ht => ?_) m
      have hd := hball_t ht
      have hs := hH_sum i (false, false) hInd _ hd.2.2.1
      refine hs.congr_fun fun n => ?_
      rw [hlift_eval_x n i (false, false) (t • x) q hd.2.2.2.1 (hz_k5 t) hd.2.2.2.2, hmul_const t]
      have hz24 : (k5Jet1 (ft2FlatScalar i (t • x)) q 2, k5Jet1 (ft2FlatScalar i (t • x)) q 4) = (p.1, p.2) := rfl
      have hw24 : ((k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) 2,
          (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) 4) = (q' 0, q' 1) := by
        rcases hσ with rfl | rfl <;>
          simp [i, q, q', k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord, k5Jet1]
      rw [hz24, hw24]
      have h1_hom := (hu_sc n).2 σ (p.1, p.2)
        ⟨⟨hp.1.1.trans_le hr₁_Rp, False.elim⟩, ⟨hp.2.1.trans_le hr₁_Rp, False.elim⟩⟩
      have h2_hom := (hu_sc n).2 (false, false) (q' 0, q' 1)
        ⟨⟨hq'_norm.1.trans_le hr₁_Rp, False.elim⟩, ⟨hq'_norm.2.trans_le hr₁_Rp, False.elim⟩⟩
      have hi_sw : i.swap = σ := Prod.swap_swap σ
      rw [hi_sw, show (false, false).swap = (false, false) from rfl,
        hhom_eval (n + 3) _ h1_hom t x, hhom_eval (n + 3) _ h2_hom t x]
      ring
    have hcoeff_eq : ampTaylorCoeff (fun t : ℂ =>
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          (jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
            jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) -
        (jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
          jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1))) (m + 3) =
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] * MvPolynomial.eval x (u_all m σ (p.1, p.2)) -
          MvPolynomial.eval x (u_all m (false, false) (q' 0, q' 1)) := by
      rw [← hH_coeff]
      show (((m + 3).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 3) _ 0 (fun _ => 1) = _
      rw [(hcob_ev.iteratedFDeriv ℂ (m + 3)).eq_of_nhds]; rfl
    have ha_i : AnalyticAt ℂ (fun t : ℂ =>
        jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
          jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) 0 := by
      have hq_in : q ∈ ball (0 : K5Dir) r_dir := by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by fin_cases s <;> [exact hp_dir.1.1; exact hp_dir.2.1]
      exact AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
          jetCoeff (N + 1) (next.graph i p'.1 p'.2) (N + 1) -
            jetCoeff (N + 1) (trial.graph i p'.1 p'.2) (N + 1))
        (f := fun t : ℂ => (t • x, q))
        (by rw [zero_smul]
            exact (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_n_hol i (N + 1))
              (0, q) ⟨mem_ball_self hrpt, hq_in⟩).fun_sub
              (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_t_hol i (N + 1))
                (0, q) ⟨mem_ball_self hrpt, hq_in⟩))
        ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)
    have ha_j : AnalyticAt ℂ (fun t : ℂ =>
        jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
          jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1)) 0 := by
      have hq'_in : q' ∈ ball (0 : K5Dir) r_dir := by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
          fin_cases s <;> [exact hq'_norm.1.trans_le hr₁_dir; exact hq'_norm.2.trans_le hr₁_dir]
      exact AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
          jetCoeff (N + 1) (next.graph (false, false) p'.1 p'.2) (N + 1) -
            jetCoeff (N + 1) (trial.graph (false, false) p'.1 p'.2) (N + 1))
        (f := fun t : ℂ => (t • x, q'))
        (by rw [zero_smul]
            exact (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_n_hol (false, false) (N + 1))
              (0, q') ⟨mem_ball_self hrpt, hq'_in⟩).fun_sub
              (C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_t_hol (false, false) (N + 1))
                (0, q') ⟨mem_ball_self hrpt, hq'_in⟩))
        ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)
    have hsplit_c : ampTaylorCoeff (fun t : ℂ =>
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          (jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
            jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) -
        (jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
          jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1))) (m + 3) =
        k5Multiplier i (false, false) ![0, 0, p.1, 0, p.2] *
          ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph i (t • x) q) (N + 1) -
              jetCoeff (N + 1) (trial.graph i (t • x) q) (N + 1)) (m + 3) -
        ampTaylorCoeff (fun t : ℂ =>
          jetCoeff (N + 1) (next.graph (false, false) (t • x) q') (N + 1) -
            jetCoeff (N + 1) (trial.graph (false, false) (t • x) q') (N + 1)) (m + 3) := by
      rw [ctm_ampTaylorCoeff_sub (analyticAt_const.fun_mul ha_i) ha_j (m + 3),
        ctm_ampTaylorCoeff_const_mul _ ha_i (m + 3)]
    rw [hsplit_c] at hcoeff_eq
    linear_combination hcoeff_eq
  -- Apply `ft13_contact_to_metric_of_primitives`!
  have hinv_r1 : ∀ w : ℂ, r₁⁻¹ < ‖w‖ → ‖w‖ < r₁ → r₁⁻¹ < ‖w⁻¹‖ ∧ ‖w⁻¹‖ < r₁ := fun w hw1 hw2 =>
    ⟨by rw [norm_inv]; exact (inv_lt_inv₀ hr₁0 ((inv_pos.mpr hr₁0).trans hw1)).2 hw2,
     by rw [norm_inv, ← inv_inv r₁]; exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans hw1) (inv_pos.mpr hr₁0)).2 hw1⟩
  have hdiff_to_ana : ∀ (σ : P1P1Chart) (e : Index →₀ ℕ),
      AnalyticOnNhd ℂ (fun q : K5Dir => (u_all m σ (q 0, q 1)).coeff e) (ball (0 : K5Dir) r₁) := fun σ e q hq => by
    have hd : DifferentiableOn ℂ (fun q : K5Dir => (u_all m σ (q 0, q 1)).coeff e) (ball (0 : K5Dir) r₁) := by
      have hpair : DifferentiableOn ℂ (fun q : K5Dir => (q 0, q 1)) (ball (0 : K5Dir) r₁) :=
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : K5Dir →L[ℂ] ℂ).differentiable.prodMk
          (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : K5Dir →L[ℂ] ℂ).differentiable).differentiableOn
      refine ((hu_sc m).1 e σ).comp hpair fun w hw => ?_
      have h0 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hw) 0
      have h1 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hw) 1
      exact ⟨⟨h0.trans_le hr₁_Rp, False.elim⟩, ⟨h1.trans_le hr₁_Rp, False.elim⟩⟩
    exact C_holo_osgood K5Dir (ball (0 : K5Dir) r₁) _ isOpen_ball hd q hq
  obtain ⟨hmem, hcls⟩ := ft13_contact_to_metric_of_primitives trial next hrpt hrdir hr₁ hr₁_dir
    hG_t_hol hG_n_hol (hRes_t (false, false)) (hRes_n (false, false))
    (fun x hx q hq => hRestr_G x hx (false, false) q hq) hEik_t hEik_n
    (h_rep m)
    (fun q => u_all m (false, false) (q 0, q 1))
    (fun q => u_all m (false, true) (q 0, q 1))
    (fun q => u_all m (true, false) (q 0, q 1))
    (fun q hq => by
      have h0 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hq) 0 |>.trans_le hr₁_Rp
      have h1 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hq) 1 |>.trans_le hr₁_Rp
      have hdom : (q 0, q 1) ∈ p1p1ChartDomain R_p := ⟨⟨h0, False.elim⟩, ⟨h1, False.elim⟩⟩
      exact ⟨(hu_sc m).2 _ _ hdom, (hu_sc m).2 _ _ hdom, (hu_sc m).2 _ _ hdom⟩)
    (fun e => ⟨hdiff_to_ana (false, false) e, hdiff_to_ana (false, true) e, hdiff_to_ana (true, false) e⟩)
    (fun q hq => by
      have h0 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hq) 0 |>.trans_le hr₁_Rp
      have h1 := (pi_norm_lt_iff hr₁0).1 (mem_ball_zero_iff.mp hq) 1 |>.trans_le hr₁_Rp
      have hzt : (![0, 0, q 0, 0, q 1] : P9Pt) ∈ k5Tube δ_p R_p :=
        ⟨by simpa using hδ_p, by simpa using hδ_p, by simpa using hδ_p, h0, h1⟩
      have hr := hu_ray m (false, false) ![0, 0, q 0, 0, q 1] hzt
      rw [ctm_generationFlatNull_eq_ft2RayDir hP (false, false)] at hr
      exact hr)
    (fun x ϱ ζ hϱ hζ1 hζ2 => by
      obtain ⟨hi1, hi2⟩ := hinv_r1 ζ hζ1 hζ2
      have h := hedge_glue (false, true) (Or.inl rfl) x (ϱ, ζ⁻¹)
        ⟨⟨hϱ, fun f => absurd rfl f⟩, ⟨hi2, fun _ => hi1⟩⟩
      simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h)
    (fun x ϱ ζ hϱ1 hϱ2 hζ => by
      obtain ⟨hi1, hi2⟩ := hinv_r1 ϱ hϱ1 hϱ2
      have h := hedge_glue (true, false) (Or.inr rfl) x (ϱ⁻¹, ζ)
        ⟨⟨hi2, fun _ => hi1⟩, ⟨hζ, fun f => absurd rfl f⟩⟩
      simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h)
  exact ⟨hmem, hcls.trans (h_rep_eq m)⟩


private theorem ft14_symbol_obstruction_of_mk [FT13CtmCtx] {m : ℕ} (h : d5SymTF (m + 2)) {c : D5C (m + 2)}
    {q : D5Q (m + 2)}
    (hΔ : (Submodule.Quotient.mk h : D5C (m + 2)) = c)
    (hObs : d5Obstruction (m + 2) c = q) :
    ∃ hP_sch : d5SchoutenTF h.1 ∈ d5SymTF (m + 2 - 2),
      (Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP_sch⟩ : D5Q (m + 2)) = q := by
  obtain ⟨h1, _⟩ := C_5_symbol_correction (m + 2) (Nat.le_add_left 2 m)
  obtain ⟨hP_sch, hObst⟩ := h1 h
  exact ⟨hP_sch, hObst.symm.trans ((congrArg (d5Obstruction (m + 2)) hΔ).trans hObs)⟩

private theorem ft14_symbol_record_of_mk [FT13CtmCtx] {m : ℕ} {T : D5Tensor} {c : D5C (m + 2)}
    (hmem : T ∈ d5SymTF (m + 2))
    (hΔ : (Submodule.Quotient.mk ⟨T, hmem⟩ : D5C (m + 2)) = c) :
    d5RecordFun m T = d5Record (m + 2) c := by
  obtain ⟨_, _, h3, _⟩ := C_5_symbol_correction (m + 2) (Nat.le_add_left 2 m)
  exact (h3 ⟨T, hmem⟩).symm.trans (congrArg (d5Record (m + 2)) hΔ)

@[expose] public section

theorem S_5_ft13_contact_to_metric_v1_v1
    (h1 : T_5_flat_charts_cocycle)
    (h2 : T_5_flat_charts_contact)
    (h3 : T_5_ideal_calculus)
    (h4 : T_5_jet_coeff_basic)
    (h5 : T_5_poly_pderiv_hom)
    (h6 : T_5_symbol_correction)
    (h7 : T_6_3_taylor_coeff_bound)
    (h8 : T_6_amp_coeff_spatial_deriv)
    (h9 : T_6_jet_amp_coeff_circle)
    (h10 : T_6_jet_coeff_trunc_formula)
    (h11 : T_6_jet_trunc_lift)
    (h12 : T_6_jet_trunc_ring_hom)
    (h13 : T_c_1_fixed_lift)
    (h14 : T_holo_osgood)
    (h15 : T_5_ft13_contact_coboundary_v1)
    (h16 : T_5_ft13_eikonal_linearize_v1) :
    T_5_ft13_contact_to_metric_v1 := by
  have : FT13CtmCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨
    ft13_homTaylorPoly_spec,
    ft13_contact_to_metric_of_primitives,
    fun {N} P hP R_guard _lower hLift =>
      ft13_contact_to_metric_of_c1_series P hP R_guard hLift,
    ft14_symbol_obstruction_of_mk,
    ft14_symbol_record_of_mk⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
