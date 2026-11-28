module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_marked_gram_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cubic_action_raises_normal_order
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter MeasureTheory
open scoped Topology BigOperators Interval

private class FT13MarkedGramCtx : Prop where
  u1 : T_5_1_contact_cubic_action_raises_normal_order
  u2 : T_5_flat_charts_contact
  u3 : T_5_ideal_calculus
  u4 : T_5_jet_coeff_basic
  u5 : T_6_3_taylor_coeff_bound
  u6 : T_6_amp_coeff_spatial_deriv
  u7 : T_6_jet_amp_coeff_circle
  u8 : T_6_jet_coeff_trunc_formula
  u9 : T_6_jet_multivariate_comp_inner
  u10 : T_6_jet_trunc_lift
  u11 : T_6_jet_trunc_residue
  u12 : T_6_jet_trunc_ring_hom
  u13 : T_6_jet_trunc_truncate
  u14 : T_holo_osgood

private abbrev C_5_1_contact_cubic_action_raises_normal_order [h : FT13MarkedGramCtx] : T_5_1_contact_cubic_action_raises_normal_order := h.u1
private abbrev C_5_flat_charts_contact [h : FT13MarkedGramCtx] : T_5_flat_charts_contact := h.u2
private abbrev C_5_ideal_calculus [h : FT13MarkedGramCtx] : T_5_ideal_calculus := h.u3
private abbrev C_5_jet_coeff_basic [h : FT13MarkedGramCtx] : T_5_jet_coeff_basic := h.u4
private abbrev C_6_3_taylor_coeff_bound [h : FT13MarkedGramCtx] : T_6_3_taylor_coeff_bound := h.u5
private abbrev C_6_amp_coeff_spatial_deriv [h : FT13MarkedGramCtx] : T_6_amp_coeff_spatial_deriv := h.u6
private abbrev C_6_jet_amp_coeff_circle [h : FT13MarkedGramCtx] : T_6_jet_amp_coeff_circle := h.u7
private abbrev C_6_jet_coeff_trunc_formula [h : FT13MarkedGramCtx] : T_6_jet_coeff_trunc_formula := h.u8
private abbrev C_6_jet_multivariate_comp_inner [h : FT13MarkedGramCtx] : T_6_jet_multivariate_comp_inner := h.u9
private abbrev C_6_jet_trunc_lift [h : FT13MarkedGramCtx] : T_6_jet_trunc_lift := h.u10
private abbrev C_6_jet_trunc_residue [h : FT13MarkedGramCtx] : T_6_jet_trunc_residue := h.u11
private abbrev C_6_jet_trunc_ring_hom [h : FT13MarkedGramCtx] : T_6_jet_trunc_ring_hom := h.u12
private abbrev C_6_jet_trunc_truncate [h : FT13MarkedGramCtx] : T_6_jet_trunc_truncate := h.u13
private abbrev C_holo_osgood [h : FT13MarkedGramCtx] : T_holo_osgood := h.u14


/-! ## Private JetAlgebra and analyticity helpers -/

private theorem mgc_analyticAt_id_pow (n : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) 0 :=
  analyticAt_id.pow n

private theorem mgc_analyticAt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] {f : E → ι → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (i : ι) :
    AnalyticAt ℂ (fun y => f y i) x :=
  AnalyticAt.comp (g := fun v : ι → ℂ => v i) (f := f)
    ((ContinuousLinearMap.proj (R := ℂ) i : (ι → ℂ) →L[ℂ] ℂ).analyticAt (f x)) hf

private theorem mgc_sum_range_split_one {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (N + 2), f l = f 0 + ∑ l ∈ Finset.Ico 1 (N + 2), f l := by
  have hset : Finset.range (N + 2) = insert 0 (Finset.Ico 1 (N + 2)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert (by simp)]

private theorem mgc_jetLift_zero [FT13MarkedGramCtx] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm

private theorem mgc_jetLift_eq_sum [FT13MarkedGramCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem mgc_jetCoeff_zero_eq_residue [FT13MarkedGramCtx] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  unfold jetCoeff
  rw [← mgc_jetLift_zero M a, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem mgc_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := fun n => by
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem mgc_jetTrunc_const [FT13MarkedGramCtx] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private theorem mgc_jetTrunc_zero [FT13MarkedGramCtx] (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [mgc_jetTrunc_const, map_zero]

private theorem mgc_jetTrunc_add [FT13MarkedGramCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).1

private theorem mgc_jetTrunc_mul [FT13MarkedGramCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1

private theorem mgc_jetTrunc_neg [FT13MarkedGramCtx] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have e : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun _ => by ring
  rw [e, mgc_jetTrunc_mul M analyticAt_const hf, mgc_jetTrunc_const, map_neg, map_one, neg_one_mul]

private theorem mgc_jetTrunc_sub [FT13MarkedGramCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have e : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [e, mgc_jetTrunc_add M hf hg.fun_neg, mgc_jetTrunc_neg M hg, sub_eq_add_neg]

private theorem mgc_jetTrunc_sum [FT13MarkedGramCtx] (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact mgc_jetTrunc_zero M
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := Finset.analyticAt_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have e : (fun ε => ∑ b ∈ insert a s, f b ε) = fun ε => f a ε + ∑ b ∈ s, f b ε :=
      funext fun ε => Finset.sum_insert ha
    rw [e, mgc_jetTrunc_add M hfa hfs, Finset.sum_insert ha,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem mgc_jetTrunc_eq_iff [FT13MarkedGramCtx] (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k ≤ M, ampTaylorCoeff f k = ampTaylorCoeff g k := by
  constructor
  · intro h k hk
    have hc := congrArg (fun a => jetCoeff M a k) h
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
    simpa only [hk, ↓reduceIte] using hc
  · intro h
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    exact h k hk

private theorem mgc_jetTrunc_pow_highest [FT13MarkedGramCtx] (N : ℕ) :
    jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N := by
  have hlift : jetLift (N + 1) (highestGenerator N) = fun ε : ℂ => ε ^ (N + 1) := by
    funext ε
    rw [mgc_jetLift_eq_sum]
    have hc : ∀ l : ℕ, jetCoeff (N + 1) (highestGenerator N) l = if l = N + 1 then 1 else 0 :=
      fun l => by
        rw [highestGenerator]
        exact (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl
    simp_rw [hc]
    rw [Finset.sum_eq_single (N + 1)]
    · simp
    · intro l _ hl; simp [hl]
    · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))) hm
  rw [← hlift, C_6_jet_trunc_lift]

private theorem mgc_jetTrunc_pow [FT13MarkedGramCtx] (M m : ℕ) :
    jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
  by_cases hm : m ≤ M
  · have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
      rw [mgc_jetLift_eq_sum]
      have hc : ∀ l : ℕ, jetCoeff M (parameter M ^ m) l = if l = m then 1 else 0 :=
        fun l => (C_5_jet_coeff_basic M).2.2.2.2.1 m l hm
      simp_rw [hc]
      rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hl; simp [hl]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
    rw [← hlift, C_6_jet_trunc_lift]
  · have hp0 : parameter M ^ m = 0 := by
      have hs : M + 1 + (m - (M + 1)) = m := by omega
      rw [← hs, pow_add, parameter_pow_succ, zero_mul]
    rw [hp0, ← mgc_jetTrunc_zero M, mgc_jetTrunc_eq_iff]
    intro l hl
    have hlt : l < m := by omega
    have h1 : jetTrunc m (fun ε : ℂ => ε ^ m) = parameter m ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq]; exact mgc_jetTrunc_pow_highest (m - 1)
    have hc := congrArg (fun b => jetCoeff m b l) h1
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic m).2.2.2.2.1 m l le_rfl] at hc
    simp only [hlt.le, hlt.ne, ↓reduceIte] at hc
    simpa [ampTaylorCoeff] using hc

private theorem mgc_jetTrunc_highest_mul [FT13MarkedGramCtx] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * g ε) =
      g 0 • highestGenerator N := by
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    show parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ]
    exact parameter_pow_succ (N + 1)
  rw [mgc_jetTrunc_mul (N + 1) (mgc_analyticAt_id_pow (N + 1)) hg, mgc_jetTrunc_pow_highest]
  have hg_exp : jetTrunc (N + 1) g =
      ∑ l ∈ Finset.range (N + 2),
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g l) * parameter (N + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  rw [hg_exp, Finset.mul_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (N + 1),
      highestGenerator N *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
          parameter (N + 1) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      calc highestGenerator N *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ (k + 1))
          = (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ k) * (highestGenerator N * parameter (N + 1)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hkill, mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one, Algebra.smul_def, mul_comm]
  simp [ampTaylorCoeff]

private theorem mgc_jetTrunc_pow_mul_top [FT13MarkedGramCtx] {k : ℕ} (hk : 1 ≤ k) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc k (fun ε => ε ^ k * g ε) = g 0 • parameter k ^ k := by
  cases k with
  | zero => omega
  | succ m => exact mgc_jetTrunc_highest_mul m hg

private theorem mgc_ampTaylorCoeff_const_mul_pow [FT13MarkedGramCtx] (c : ℂ) (m l : ℕ) :
    ampTaylorCoeff (fun ε : ℂ => c * ε ^ m) l = if l = m then c else 0 := by
  have h1 : jetTrunc (max l m) (fun ε : ℂ => c * ε ^ m) = c • parameter (max l m) ^ m := by
    rw [mgc_jetTrunc_mul (max l m) analyticAt_const (mgc_analyticAt_id_pow m),
      mgc_jetTrunc_const, mgc_jetTrunc_pow, Algebra.smul_def]
  have hc := congrArg (fun a => jetCoeff (max l m) a l) h1
  rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic _).2.1,
    (C_5_jet_coeff_basic _).2.2.2.2.1 m l (le_max_right l m)] at hc
  simp only [le_max_left l m, ↓reduceIte] at hc
  by_cases hlm : l = m <;> simp [hlm] at hc ⊢ <;> exact hc

private theorem mgc_ampTaylorCoeff_polySum [FT13MarkedGramCtx] (M : ℕ) (a : ℕ → ℂ) (l : ℕ) :
    ampTaylorCoeff (fun ε : ℂ => ∑ m ∈ Finset.range (M + 1), a m * ε ^ m) l =
      if l ≤ M then a l else 0 := by
  have h1 := mgc_jetTrunc_sum l (Finset.range (M + 1)) (fun m ε => a m * ε ^ m)
    fun m _ => analyticAt_const.fun_mul (mgc_analyticAt_id_pow m)
  have hc := congrArg (fun b => jetCoeff l b l) h1
  rw [C_6_jet_coeff_trunc_formula] at hc
  simp only [le_rfl, ↓reduceIte] at hc
  rw [hc]
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m, jetCoeff l (jetTrunc l (fun ε : ℂ => a m * ε ^ m)) l =
      if l = m then a m else 0 := fun m => by
    rw [C_6_jet_coeff_trunc_formula]
    simp only [le_rfl, ↓reduceIte]
    exact mgc_ampTaylorCoeff_const_mul_pow (a m) m l
  change (∑ m ∈ Finset.range (M + 1), jetCoeff l (jetTrunc l (fun ε : ℂ => a m * ε ^ m)) l) = _
  simp_rw [hterm]
  by_cases hl : l ≤ M
  · simp only [hl, ↓reduceIte]
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hl)) hnot
  · simp only [hl, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : l ≠ m := by have := Finset.mem_range.mp hm; omega
    simp [hne]

private theorem mgc_jetTrunc_polySum_twoTerm [FT13MarkedGramCtx] {k M : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) (a : ℕ → ℂ)
    (hmid : ∀ l, 1 ≤ l → l < k → a l = 0) :
    jetTrunc k (fun ε : ℂ => ∑ m ∈ Finset.range (M + 1), a m * ε ^ m) =
      algebraMap ℂ (JetAlgebra k) (a 0) + (a k) • parameter k ^ k := by
  apply (C_5_jet_coeff_basic k).2.2.2.2.2
  intro l hl
  rw [C_6_jet_coeff_trunc_formula, mgc_ampTaylorCoeff_polySum M a l,
    (C_5_jet_coeff_basic k).1, (C_5_jet_coeff_basic k).2.2.2.1,
    (C_5_jet_coeff_basic k).2.1, (C_5_jet_coeff_basic k).2.2.2.2.1 k l le_rfl]
  simp only [hl, hl.trans hkM, ↓reduceIte]
  by_cases hl0 : l = 0
  · subst hl0; simp [show (0 : ℕ) ≠ k by omega]
  · by_cases hlk : l = k
    · subst hlk; simp [hl0]
    · simp [hl0, hlk, hmid l (by omega) (by omega)]

private theorem mgc_deriv_snd_eq_fderiv {F : ℂ × ℂ → ℂ} {ε₀ t₀ : ℂ}
    (hF : AnalyticAt ℂ F (ε₀, t₀)) :
    deriv (fun t => F (ε₀, t)) t₀ = fderiv ℂ F (ε₀, t₀) ((0 : ℂ), (1 : ℂ)) := by
  have hpair : HasDerivAt (fun t : ℂ => (ε₀, t)) ((0 : ℂ), (1 : ℂ)) t₀ := by
    have hf := (hasFDerivAt_const (𝕜 := ℂ) ε₀ t₀).prodMk (hasFDerivAt_id (𝕜 := ℂ) t₀)
    simpa using hf.hasDerivAt
  exact (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t₀ hpair).deriv

private theorem mgc_analyticAt_deriv_snd {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0)) :
    AnalyticAt ℂ (fun ε => deriv (fun t => F (ε, t)) 0) 0 := by
  have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ F p ((0 : ℂ), (1 : ℂ))) (0, 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      (f := fderiv ℂ F) hF.fderiv
  refine (AnalyticAt.comp (g := fun p : ℂ × ℂ => fderiv ℂ F p ((0 : ℂ), (1 : ℂ)))
    (f := fun ε : ℂ => (ε, (0 : ℂ))) hlin (analyticAt_id.prod analyticAt_const)).congr ?_
  have hev := (continuous_id.prodMk continuous_const).continuousAt.eventually hF.eventually_analyticAt
  filter_upwards [hev] with ε hε
  exact (mgc_deriv_snd_eq_fderiv hε).symm

private theorem mgc_swap_deriv_ampTaylorCoeff [FT13MarkedGramCtx] (k : ℕ) {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0)) :
    deriv (fun t => ampTaylorCoeff (fun ε => F (ε, t)) k) 0 =
      ampTaylorCoeff (fun ε => deriv (fun t => F (ε, t)) 0) k := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  have hon : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) := fun z hz => by
    rw [ball_prod_same] at hz; exact hball hz
  have hsd := (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) ρ) ρ F isOpen_ball hρ hon).2
    k 1 0 (mem_ball_self hρ) (fun _ => 1)
  simpa [ampTaylorCoeff, iteratedDeriv_one] using hsd

private theorem mgc_ampTaylorCoeff_of_zero_below [FT13MarkedGramCtx] (N : ℕ) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hlow : ∀ k ≤ N, ampTaylorCoeff h k = 0) :
    Tendsto (fun ε : ℂ => h ε / ε ^ (N + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (ampTaylorCoeff h (N + 1))) := by
  obtain ⟨r, hr, hdiff⟩ := Metric.mem_nhds_iff.mp hh.eventually_analyticAt
  let r₁ : ℝ := r / 2
  have hr₁ : 0 < r₁ := half_pos hr
  have hdiff₁ : DifferentiableOn ℂ h (ball (0 : ℂ) r₁) := fun z hz =>
    (hdiff (ball_subset_ball (half_lt_self hr).le hz)).differentiableAt.differentiableWithinAt
  have hsum : ∀ z ∈ ball (0 : ℂ) r₁,
      HasSum (fun m : ℕ => ampTaylorCoeff h (m + (N + 1)) * z ^ (m + (N + 1))) (h z) := by
    intro z hz
    have hT := Complex.hasSum_taylorSeries_on_ball hdiff₁ hz
    have hT' : HasSum (fun n : ℕ => ampTaylorCoeff h n * z ^ n) (h z) :=
      hT.congr_fun fun n => by
        simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]
        ring
    rw [← hasSum_nat_add_iff' (N + 1)] at hT'
    have hfin : ∑ i ∈ Finset.range (N + 1), ampTaylorCoeff h i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hlow i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_mul]
    rw [hfin, sub_zero] at hT'
    exact hT'
  have hball_s : ∀ z ∈ ball (0 : ℂ) r₁, z ≠ 0 →
      h z / z ^ (N + 1) = ∑' m : ℕ, ampTaylorCoeff h (m + (N + 1)) * z ^ m := by
    intro z hz hz0
    have hpow0 : z ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hz0
    have hdiv := (hsum z hz).div_const (z ^ (N + 1))
    have hdiv' : HasSum (fun m : ℕ => ampTaylorCoeff h (m + (N + 1)) * z ^ m) (h z / z ^ (N + 1)) :=
      hdiv.congr_fun fun m => by
        rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hpow0]
    exact hdiv'.tsum_eq.symm
  let r₂ : ℝ := r₁ / 2
  have hr₂ : 0 < r₂ := half_pos hr₁
  have hr₂₁ : r₂ < r₁ := half_lt_self hr₁
  have hcb_diff : DifferentiableOn ℂ h (closedBall (0 : ℂ) r₂) := fun z hz =>
    (hdiff (ball_subset_ball (half_lt_self hr).le
      (closedBall_subset_ball hr₂₁ hz))).differentiableAt.differentiableWithinAt
  have hcb_cont : ContinuousOn h (closedBall (0 : ℂ) r₂) := hcb_diff.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn hcb_cont
  let M' : ℝ := max 0 M
  have hM' : 0 ≤ M' := le_max_left 0 M
  have hbnd : ∀ n : ℕ, ‖ampTaylorCoeff h n‖ ≤ M' / r₂ ^ n := fun n =>
    C_6_3_taylor_coeff_bound ℂ h r₂ M' hr₂
      (hcb_diff.mono ball_subset_closedBall) hcb_cont
      (fun z hz => (hM z (mem_closedBall_zero_iff.mpr hz.le)).trans (le_max_right 0 M)) n
  let g : ℂ → ℂ := fun z => ∑' m : ℕ, ampTaylorCoeff h (m + (N + 1)) * z ^ m
  have hg_cont : ContinuousAt g 0 := by
    let r₃ : ℝ := r₂ / 2
    have hr₃ : 0 < r₃ := half_pos hr₂
    have hr₃₂ : r₃ < r₂ := half_lt_self hr₂
    have hq0 : 0 ≤ r₃ / r₂ := div_nonneg hr₃.le hr₂.le
    have hq1 : r₃ / r₂ < 1 := (div_lt_one hr₂).mpr hr₃₂
    have hsum_u : Summable (fun m : ℕ => (M' / r₂ ^ (N + 1)) * (r₃ / r₂) ^ m) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hcont_on : ContinuousOn g (ball (0 : ℂ) r₃) := by
      refine continuousOn_tsum (fun m => (continuous_const.mul (continuous_pow m)).continuousOn)
        hsum_u fun m z hz => ?_
      rw [norm_mul, norm_pow]
      have hz3 : ‖z‖ ≤ r₃ := (mem_ball_zero_iff.mp hz).le
      calc ‖ampTaylorCoeff h (m + (N + 1))‖ * ‖z‖ ^ m
          ≤ (M' / r₂ ^ (m + (N + 1))) * r₃ ^ m :=
            mul_le_mul (hbnd (m + (N + 1))) (pow_le_pow_left₀ (norm_nonneg z) hz3 m)
              (pow_nonneg (norm_nonneg z) m) (div_nonneg hM' (pow_nonneg hr₂.le _))
        _ = (M' / r₂ ^ (N + 1)) * (r₃ / r₂) ^ m := by
            rw [pow_add, mul_comm (r₂ ^ m) (r₂ ^ (N + 1)), ← div_div, div_mul_eq_mul_div,
              mul_div_assoc, ← div_pow]
    exact hcont_on.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₃))
  have hg0 : g 0 = ampTaylorCoeff h (N + 1) := by
    dsimp only [g]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [zero_pow hm]
  have hev : (fun ε : ℂ => h ε / ε ^ (N + 1)) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₁)),
      self_mem_nhdsWithin] with ε hε hε0
    exact hball_s ε hε hε0
  rw [← hg0]
  exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- **Highest-order jet shift formula**: for any analytic `f : E → ℂ`, analytic `y : ℂ → E`, and
vector `δ : E`, shifting `y ε` by `ε^{N+1} δ` shifts `jetTrunc (N + 1) (f ∘ y)` by
`fderiv ℂ f (y 0) δ • highestGenerator N`. -/
private theorem ft13_jetTrunc_comp_highest_shift [FT13MarkedGramCtx] {ι : Type} [Fintype ι] (N : ℕ)
    {f : (ι → ℂ) → ℂ} {y : ℂ → ι → ℂ} (δ : ι → ℂ)
    (hf : AnalyticAt ℂ f (y 0)) (hy : AnalyticAt ℂ y 0) :
    jetTrunc (N + 1) (fun ε => f (y ε + ε ^ (N + 1) • δ) - f (y ε)) =
      (fderiv ℂ f (y 0) δ) • highestGenerator N := by
  let y' : ℂ → ι → ℂ := fun ε => y ε + ε ^ (N + 1) • δ
  have hy' : AnalyticAt ℂ y' 0 :=
    hy.fun_add ((mgc_analyticAt_id_pow (N + 1)).fun_smul analyticAt_const)
  have hy'0 : y' 0 = y 0 := by simp [y', zero_pow (Nat.succ_ne_zero N)]
  have hcomp1 : AnalyticAt ℂ (fun ε => f (y' ε)) 0 :=
    AnalyticAt.comp (g := f) (f := y') (hy'0.symm ▸ hf) hy'
  have hcomp2 : AnalyticAt ℂ (fun ε => f (y ε)) 0 :=
    AnalyticAt.comp (g := f) (f := y) hf hy
  let L : ℂ := fderiv ℂ f (y 0) δ
  let h : ℂ → ℂ := fun ε => (f (y' ε) - f (y ε)) - ε ^ (N + 1) * L
  have hh : AnalyticAt ℂ h 0 :=
    (hcomp1.fun_sub hcomp2).fun_sub ((mgc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const)
  have hlow_y : jetTruncVec N y' = jetTruncVec N y := by
    funext a
    unfold jetTruncVec
    rw [mgc_jetTrunc_eq_iff]
    intro k hk
    have hdiff : (fun ε => y' ε a - y ε a) = fun ε => ε ^ (N + 1) * δ a :=
      funext fun ε => by simp [y']
    have h0 : ampTaylorCoeff (fun ε => y' ε a - y ε a) k = 0 := by
      rw [hdiff]
      have hjt : jetTrunc N (fun ε : ℂ => ε ^ (N + 1) * δ a) = 0 := by
        have h1 : jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1) * δ a) = δ a • highestGenerator N :=
          mgc_jetTrunc_highest_mul N analyticAt_const
        have hr := congrArg (restriction N) h1
        rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N)] at hr
        rw [hr, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
          smul_zero]
      have h0' := (mgc_jetTrunc_eq_iff N _ _).mp (hjt.trans (mgc_jetTrunc_zero N).symm) k hk
      simpa [ampTaylorCoeff] using h0'
    have hsub : ampTaylorCoeff (fun ε => y' ε a - y ε a) k =
        ampTaylorCoeff (fun ε => y' ε a) k - ampTaylorCoeff (fun ε => y ε a) k := by
      unfold ampTaylorCoeff
      rw [iteratedDeriv_fun_sub (mgc_analyticAt_apply hy' a).contDiffAt
        (mgc_analyticAt_apply hy a).contDiffAt, smul_sub]
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  have hlow_f : jetTrunc N (fun ε => f (y' ε)) = jetTrunc N (fun ε => f (y ε)) := by
    have hF : AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => f p.2) (0, y' 0) :=
      AnalyticAt.comp (g := f) (f := Prod.snd) (hy'0.symm ▸ hf) analyticAt_snd
    exact C_6_jet_multivariate_comp_inner ι N (fun p => f p.2) y' y hy' hy hF hlow_y
  have hlow_h : ∀ k ≤ N, ampTaylorCoeff h k = 0 := by
    have hjt : jetTrunc N h = 0 := by
      dsimp only [h]
      rw [mgc_jetTrunc_sub N (hcomp1.fun_sub hcomp2)
        ((mgc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const),
        mgc_jetTrunc_sub N hcomp1 hcomp2, hlow_f, sub_self, zero_sub]
      have h1 : jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1) * L) = L • highestGenerator N :=
        mgc_jetTrunc_highest_mul N analyticAt_const
      have hr := congrArg (restriction N) h1
      rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N)] at hr
      rw [hr, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
        smul_zero, neg_zero]
    intro k hk
    simpa [ampTaylorCoeff] using (mgc_jetTrunc_eq_iff N h (fun _ => 0)).mp
      (hjt.trans (mgc_jetTrunc_zero N).symm) k hk
  have htend_c : Tendsto (fun ε : ℂ => h ε / ε ^ (N + 1)) (𝓝[≠] (0 : ℂ))
      (𝓝 (ampTaylorCoeff h (N + 1))) :=
    mgc_ampTaylorCoeff_of_zero_below N hh hlow_h
  have hcoeff_top : ampTaylorCoeff h (N + 1) = 0 := by
    have htend_0 : Tendsto (fun ε : ℂ => h ε / ε ^ (N + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hstrict : HasStrictFDerivAt f (fderiv ℂ f (y 0)) (y 0) := hf.hasStrictFDerivAt
      have ho := hstrict.isLittleO
      have hpair : Tendsto (fun ε : ℂ => (y' ε, y ε)) (𝓝[≠] (0 : ℂ)) (𝓝 (y 0, y 0)) := by
        have h1 : Tendsto y' (𝓝 0) (𝓝 (y 0)) := hy'0 ▸ hy'.continuousAt.tendsto
        have h2 : Tendsto y (𝓝 0) (𝓝 (y 0)) := hy.continuousAt.tendsto
        exact (h1.prodMk_nhds h2).mono_left nhdsWithin_le_nhds
      have hcomp_o := ho.comp_tendsto hpair
      rw [Asymptotics.isLittleO_iff] at hcomp_o
      rw [Metric.tendsto_nhds]
      intro η hη
      by_cases hδ : ‖δ‖ = 0
      · have hδ0 : δ = 0 := norm_eq_zero.mp hδ
        refine Filter.Eventually.of_forall fun ε => ?_
        simp [h, y', L, hδ0, hη]
      · have hδpos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg δ) (Ne.symm hδ)
        have hpos : 0 < η / (2 * ‖δ‖) := by positivity
        filter_upwards [hcomp_o hpos, self_mem_nhdsWithin] with ε hε hε0
        have hsub_y : y' ε - y ε = ε ^ (N + 1) • δ := by simp [y']
        have hnorm : ‖h ε‖ ≤ (η / (2 * ‖δ‖)) * (‖ε ^ (N + 1)‖ * ‖δ‖) := by
          dsimp only [Function.comp_def] at hε
          rw [hsub_y, map_smul, smul_eq_mul, norm_smul] at hε
          exact hε
        have hpow_pos : 0 < ‖ε ^ (N + 1)‖ := norm_pos_iff.mpr (pow_ne_zero (N + 1) hε0)
        rw [dist_zero_right, norm_div]
        have hle : ‖h ε‖ / ‖ε ^ (N + 1)‖ ≤ η / 2 := by
          calc ‖h ε‖ / ‖ε ^ (N + 1)‖
              ≤ ((η / (2 * ‖δ‖)) * (‖ε ^ (N + 1)‖ * ‖δ‖)) / ‖ε ^ (N + 1)‖ :=
                div_le_div_of_nonneg_right hnorm hpow_pos.le
            _ = η / 2 := by field_simp [hδpos.ne', hpow_pos.ne']
        linarith
    exact tendsto_nhds_unique htend_c htend_0
  have hh0 : jetTrunc (N + 1) h = 0 := by
    rw [← mgc_jetTrunc_zero (N + 1), mgc_jetTrunc_eq_iff]
    intro k hk
    have hz : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by simp [ampTaylorCoeff]
    rw [hz]
    by_cases hkn : k ≤ N
    · exact hlow_h k hkn
    · have hkeq : k = N + 1 := by omega
      subst hkeq; exact hcoeff_top
  dsimp only [h] at hh0
  rw [mgc_jetTrunc_sub (N + 1) (hcomp1.fun_sub hcomp2)
    ((mgc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const),
    mgc_jetTrunc_highest_mul N analyticAt_const] at hh0
  exact sub_eq_zero.mp hh0

private theorem mgc_ampTaylorCoeff_comp_pow_shift [FT13MarkedGramCtx] {ι : Type} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {f : (ι → ℂ) → ℂ} {z₀ : ι → ℂ} (δ : ι → ℂ) (hf : AnalyticAt ℂ f z₀) :
    ampTaylorCoeff (fun ε => f (z₀ + ε ^ k • δ) - f z₀) k = fderiv ℂ f z₀ δ := by
  cases k with
  | zero => omega
  | succ m =>
    have hsh := ft13_jetTrunc_comp_highest_shift m (f := f) (y := fun _ => z₀) δ hf analyticAt_const
    have hsub_c := congrArg (fun b => jetCoeff (m + 1) b (m + 1)) hsh
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic (m + 1)).2.1,
      highestGenerator, (C_5_jet_coeff_basic (m + 1)).2.2.2.2.1 (m + 1) (m + 1) le_rfl] at hsub_c
    simpa only [le_rfl, ↓reduceIte, mul_one] using hsub_c

/-! ## Part 1: `O(1)` and `O(1, 1)` Liouville theorems on `ℙ¹ × ℙ¹` -/

private theorem mgc_circleIntegral_inv_pow_zero (m : ℕ) (hm : 1 ≤ m) :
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

private theorem mgc_circleIntegral_sum_range (K : ℕ) (f : ℕ → ℂ → ℂ)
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

/-- Every holomorphic `O(1)` section on the two-chart cover of `ℙ¹` of radius `r > 1` is linear. -/
private theorem ft13_o1_linear [FT13MarkedGramCtx] {r : ℝ} (hr : 1 < r) {f g : ℂ → ℂ}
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
          rw [hnm, mgc_circleIntegral_inv_pow_zero (n + m - 1) (by omega), mul_zero]
        have hsum_eq : (fun w => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) * (w * P w)) =
            fun w => ∑ m ∈ Finset.range K, ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (w ^ (n + 1))⁻¹) *
              (w * (ampTaylorCoeff g m * (w⁻¹) ^ m)) := funext fun w => by
          simp only [P, Finset.mul_sum]
        rw [hsum_eq, mgc_circleIntegral_sum_range]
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

/-- A holomorphic function `f00` on `ball (0 : K5Dir) r` (`1 < r`) gluing as `O(1, 1)` along the
two north-south edges `(true, false) → (false, false)` and `(false, true) → (false, false)` is
bilinear and determined by its four-evaluation coordinates `generationEvaluation f00`. -/
private theorem ft13_o11_bilinear_of_two_edges [FT13MarkedGramCtx] {r : ℝ} (hr : 1 < r)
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
    have h1 := ft13_o1_linear hr hf hg hgl 1 (mem_ball_zero_iff.mpr (by simpa using hr))
    have hz := ft13_o1_linear hr hf hg hgl ζ (mem_ball_zero_iff.mpr hζ)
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
    have h1 := ft13_o1_linear hr hf hg hgl 1 (mem_ball_zero_iff.mpr (by simpa using hr))
    have hz := ft13_o1_linear hr hf hg hgl ϱ (mem_ball_zero_iff.mpr hϱ)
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

/-- Four-evaluation vanishing kills `f00`, `f10`, and `f01` on the entire ball `ball 0 r`. -/
private theorem ft13_o11_zero_of_four_eval [FT13MarkedGramCtx] {r : ℝ} (hr : 1 < r)
    {f00 f10 f01 : K5Dir → ℂ}
    (h00 : AnalyticOnNhd ℂ f00 (ball (0 : K5Dir) r))
    (h10 : AnalyticOnNhd ℂ f10 (ball (0 : K5Dir) r))
    (h01 : AnalyticOnNhd ℂ f01 (ball (0 : K5Dir) r))
    (h_pi : ∀ ϱ ζ : ℂ, ‖ϱ‖ < r → r⁻¹ < ‖ζ‖ → ‖ζ‖ < r → ζ * f10 ![ϱ, ζ⁻¹] = f00 ![ϱ, ζ])
    (h_kap : ∀ ϱ ζ : ℂ, r⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r → ‖ζ‖ < r → ϱ * f01 ![ϱ⁻¹, ζ] = f00 ![ϱ, ζ])
    (h4 : ∀ a b : Bool, f00 ![if a then 1 else 0, if b then 1 else 0] = 0) :
    (∀ q ∈ ball (0 : K5Dir) r, f00 q = 0) ∧
    (∀ q ∈ ball (0 : K5Dir) r, f10 q = 0) ∧
    (∀ q ∈ ball (0 : K5Dir) r, f01 q = 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hev0 : generationEvaluation f00 = 0 := by
    funext ⟨a, b⟩
    have h00' := h4 false false
    have h10' := h4 true false
    have h01' := h4 false true
    have h11' := h4 true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00' h10' h01' h11'
    fin_cases a <;> fin_cases b <;> simp [generationEvaluation, h00', h10', h01', h11']
  have hf00 : ∀ q ∈ ball (0 : K5Dir) r, f00 q = 0 := fun q hq => by
    rw [ft13_o11_bilinear_of_two_edges hr h00 h10 h01 h_pi h_kap q hq, hev0]
    simp [ft2FlatScalar]
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hinv_ball : ∀ w : ℂ, r⁻¹ < ‖w‖ → ‖w‖ < r → r⁻¹ < ‖w⁻¹‖ ∧ ‖w⁻¹‖ < r := by
    intro w hw1 hw2
    have hw0 : 0 < ‖w‖ := (inv_pos.mpr hr0).trans hw1
    constructor
    · rw [norm_inv]; exact (inv_lt_inv₀ hr0 hw0).2 hw2
    · rw [norm_inv, ← inv_inv r]; exact (inv_lt_inv₀ hw0 (inv_pos.mpr hr0)).2 hw1
  have hpre : IsPreconnected (ball (0 : K5Dir) r) := (convex_ball (0 : K5Dir) r).isPreconnected
  have hf10 : ∀ q ∈ ball (0 : K5Dir) r, f10 q = 0 := by
    let q₀ : K5Dir := ![0, 1]
    have hq₀ : q₀ ∈ ball (0 : K5Dir) r := by
      rw [mem_ball_zero_iff]
      exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> simp [q₀, hr0, hr]
    have hev : f10 =ᶠ[𝓝 q₀] 0 := by
      let U : Set K5Dir := {q : K5Dir | ‖q 0‖ < r ∧ r⁻¹ < ‖q 1‖ ∧ ‖q 1‖ < r}
      have hU_open : IsOpen U :=
        (isOpen_lt (continuous_apply 0).norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 1).norm).inter
            (isOpen_lt (continuous_apply 1).norm continuous_const))
      have hq₀U : q₀ ∈ U := by simp [U, q₀, hr0, hrinv1, hr]
      filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      obtain ⟨hi1, hi2⟩ := hinv_ball (q 1) hq.2.1 hq.2.2
      have hq1_0 : q 1 ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans hq.2.1).ne'
      have hpi := h_pi (q 0) (q 1)⁻¹ hq.1 hi1 hi2
      rw [inv_inv] at hpi
      have h0 : f00 ![q 0, (q 1)⁻¹] = 0 := hf00 ![q 0, (q 1)⁻¹] (by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> [exact hq.1; exact hi2])
      rw [h0] at hpi
      have hq_eq : q = ![q 0, q 1] := funext fun m => by fin_cases m <;> rfl
      rw [hq_eq]
      exact (mul_eq_zero.mp hpi).resolve_left (inv_ne_zero hq1_0)
    intro q hq
    exact h10.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hpre hq₀ hev hq
  have hf01 : ∀ q ∈ ball (0 : K5Dir) r, f01 q = 0 := by
    let q₀ : K5Dir := ![1, 0]
    have hq₀ : q₀ ∈ ball (0 : K5Dir) r := by
      rw [mem_ball_zero_iff]
      exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> simp [q₀, hr0, hr]
    have hev : f01 =ᶠ[𝓝 q₀] 0 := by
      let U : Set K5Dir := {q : K5Dir | (r⁻¹ < ‖q 0‖ ∧ ‖q 0‖ < r) ∧ ‖q 1‖ < r}
      have hU_open : IsOpen U :=
        ((isOpen_lt continuous_const (continuous_apply 0).norm).inter
          (isOpen_lt (continuous_apply 0).norm continuous_const)).inter
          (isOpen_lt (continuous_apply 1).norm continuous_const)
      have hq₀U : q₀ ∈ U := by simp [U, q₀, hr0, hrinv1, hr]
      filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      obtain ⟨hi1, hi2⟩ := hinv_ball (q 0) hq.1.1 hq.1.2
      have hq0_0 : q 0 ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans hq.1.1).ne'
      have hkap := h_kap (q 0)⁻¹ (q 1) hi1 hi2 hq.2
      rw [inv_inv] at hkap
      have h0 : f00 ![(q 0)⁻¹, q 1] = 0 := hf00 ![(q 0)⁻¹, q 1] (by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> [exact hi2; exact hq.2])
      rw [h0] at hkap
      have hq_eq : q = ![q 0, q 1] := funext fun m => by fin_cases m <;> rfl
      rw [hq_eq]
      exact (mul_eq_zero.mp hkap).resolve_left (inv_ne_zero hq0_0)
    intro q hq
    exact h01.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hpre hq₀ hev hq
  exact ⟨hf00, hf10, hf01⟩

/-- Every global holomorphic `O(1, 1)` section on the four-chart cover of `ℙ¹ × ℙ¹` equals
`ft2FlatScalar i V q` with `V = generationEvaluation (ψ (false, false))`. -/
private theorem ft13_o11_global_section [FT13MarkedGramCtx] {r : ℝ} (hr : 1 < r)
    (ψ : K5Chart → K5Dir → ℂ)
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) (ball (0 : K5Dir) r))
    (hglue : ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap r σ τ,
      k5Multiplier σ.swap τ.swap ![0, 0, p.1, 0, p.2] * ψ σ.swap ![p.1, p.2] =
        ψ τ.swap ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2]) :
    ∀ i, ∀ q ∈ ball (0 : K5Dir) r,
      ψ i q = ft2FlatScalar i (generationEvaluation (ψ (false, false))) q := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hinv_ball : ∀ w : ℂ, r⁻¹ < ‖w‖ → ‖w‖ < r → r⁻¹ < ‖w⁻¹‖ ∧ ‖w⁻¹‖ < r := by
    intro w hw1 hw2
    have hw0 : 0 < ‖w‖ := (inv_pos.mpr hr0).trans hw1
    exact ⟨by rw [norm_inv]; exact (inv_lt_inv₀ hr0 hw0).2 hw2,
      by rw [norm_inv, ← inv_inv r]; exact (inv_lt_inv₀ hw0 (inv_pos.mpr hr0)).2 hw1⟩
  have h_pi : ∀ ϱ ζ : ℂ, ‖ϱ‖ < r → r⁻¹ < ‖ζ‖ → ‖ζ‖ < r →
      ζ * ψ (true, false) ![ϱ, ζ⁻¹] = ψ (false, false) ![ϱ, ζ] := by
    intro ϱ ζ hϱ hζ1 hζ2
    obtain ⟨hi1, hi2⟩ := hinv_ball ζ hζ1 hζ2
    have h := hglue (false, true) (false, false) (ϱ, ζ⁻¹) ⟨⟨hϱ, fun f => absurd rfl f⟩, ⟨hi2, fun _ => hi1⟩⟩
    simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
  have h_kap : ∀ ϱ ζ : ℂ, r⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r → ‖ζ‖ < r →
      ϱ * ψ (false, true) ![ϱ⁻¹, ζ] = ψ (false, false) ![ϱ, ζ] := by
    intro ϱ ζ hϱ1 hϱ2 hζ
    obtain ⟨hi1, hi2⟩ := hinv_ball ϱ hϱ1 hϱ2
    have h := hglue (true, false) (false, false) (ϱ⁻¹, ζ) ⟨⟨hi2, fun _ => hi1⟩, ⟨hζ, fun f => absurd rfl f⟩⟩
    simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
  let V : MPt := generationEvaluation (ψ (false, false))
  have h00 : ∀ q ∈ ball (0 : K5Dir) r, ψ (false, false) q = ft2FlatScalar (false, false) V q :=
    ft13_o11_bilinear_of_two_edges hr (hψ _) (hψ _) (hψ _) h_pi h_kap
  have hflat_ana : ∀ i : K5Chart, AnalyticOnNhd ℂ (ft2FlatScalar i V) (ball (0 : K5Dir) r) := by
    intro i q _
    have hp0 : AnalyticAt ℂ (fun u : K5Dir => u 0) q := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).analyticAt q
    have hp1 : AnalyticAt ℂ (fun u : K5Dir => u 1) q := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).analyticAt q
    exact ((analyticAt_const.fun_add (hp0.fun_mul analyticAt_const)).fun_add
      (hp1.fun_mul analyticAt_const)).fun_add ((hp0.fun_mul hp1).fun_mul analyticAt_const)
  have hflat_glue : ∀ i : K5Chart, ∀ p ∈ p1p1Overlap r (false, false) i.swap,
      k5Multiplier (false, false) i ![0, 0, p.1, 0, p.2] *
        ft2FlatScalar (false, false) V ![p.1, p.2] =
      ft2FlatScalar i V ![(p1p1Coord (false, false) i.swap p).1,
        (p1p1Coord (false, false) i.swap p).2] := by
    intro ⟨i1, i2⟩ ⟨p1, p2⟩ hp
    have hp1_0 : i2 = true → p1 ≠ 0 := fun h =>
      norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans (hp.1.2 (by simp [h]))).ne'
    have hp2_0 : i1 = true → p2 ≠ 0 := fun h =>
      norm_ne_zero_iff.mp ((inv_pos.mpr hr0).trans (hp.2.2 (by simp [h]))).ne'
    cases i1 <;> cases i2
    · simp [k5Multiplier, p1p1Coord, p1FactorCoord, ft2FlatScalar, p1Hat, p1Other]
    · have h1 : p1 ≠ 0 := hp1_0 rfl
      simp [k5Multiplier, p1p1Coord, p1FactorCoord, ft2FlatScalar, p1Hat, p1Other]
      field_simp [h1]; ring
    · have h2 : p2 ≠ 0 := hp2_0 rfl
      simp [k5Multiplier, p1p1Coord, p1FactorCoord, ft2FlatScalar, p1Hat, p1Other]
      field_simp [h2]; ring
    · have h1 : p1 ≠ 0 := hp1_0 rfl
      have h2 : p2 ≠ 0 := hp2_0 rfl
      simp [k5Multiplier, p1p1Coord, p1FactorCoord, ft2FlatScalar, p1Hat, p1Other]
      field_simp [h1, h2]; ring
  intro i q hq
  let q₀ : K5Dir := ![1, 1]
  have hq₀ : q₀ ∈ ball (0 : K5Dir) r := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> simp [q₀, hr]
  have hev : ψ i =ᶠ[𝓝 q₀] ft2FlatScalar i V := by
    let U : Set K5Dir := {u : K5Dir | (r⁻¹ < ‖u 0‖ ∧ ‖u 0‖ < r) ∧ (r⁻¹ < ‖u 1‖ ∧ ‖u 1‖ < r)}
    have hU_open : IsOpen U :=
      ((isOpen_lt continuous_const (continuous_apply 0).norm).inter
        (isOpen_lt (continuous_apply 0).norm continuous_const)).inter
        ((isOpen_lt continuous_const (continuous_apply 1).norm).inter
          (isOpen_lt (continuous_apply 1).norm continuous_const))
    have hq₀U : q₀ ∈ U := by simp [U, q₀, hrinv1, hr]
    filter_upwards [hU_open.mem_nhds hq₀U] with u hu
    let p : ℂ × ℂ := p1p1Coord i.swap (false, false) (u 0, u 1)
    have hp_ov : p ∈ p1p1Overlap r (false, false) i.swap := by
      have hf1 : ‖p.1‖ < r ∧ (false ≠ i.swap.1 → r⁻¹ < ‖p.1‖) := by
        rcases i with ⟨_, _ | _⟩
        · exact ⟨hu.1.2, fun h => absurd rfl h⟩
        · obtain ⟨a, b⟩ := hinv_ball (u 0) hu.1.1 hu.1.2
          exact ⟨b, fun _ => a⟩
      have hf2 : ‖p.2‖ < r ∧ (false ≠ i.swap.2 → r⁻¹ < ‖p.2‖) := by
        rcases i with ⟨_ | _, _⟩
        · exact ⟨hu.2.2, fun h => absurd rfl h⟩
        · obtain ⟨a, b⟩ := hinv_ball (u 1) hu.2.1 hu.2.2
          exact ⟨b, fun _ => a⟩
      exact ⟨hf1, hf2⟩
    have hback : p1p1Coord (false, false) i.swap p = (u 0, u 1) := by
      rcases i with ⟨_ | _, _ | _⟩ <;> simp [p, p1p1Coord, p1FactorCoord]
    have hgl := hglue (false, false) i.swap p hp_ov
    have hsw : (false, false).swap = (false, false) := rfl
    rw [Prod.swap_swap, hsw, hback] at hgl
    have hfg := hflat_glue i p hp_ov
    rw [hback] at hfg
    have hp_ball : (![p.1, p.2] : K5Dir) ∈ ball (0 : K5Dir) r := by
      rw [mem_ball_zero_iff]
      exact (pi_norm_lt_iff hr0).2 fun m => by fin_cases m <;> [exact hp_ov.1.1; exact hp_ov.2.1]
    have hu_eq : u = ![u 0, u 1] := funext fun m => by fin_cases m <;> rfl
    rw [hu_eq, ← hgl, h00 ![p.1, p.2] hp_ball, hfg]
  exact (hψ i).eqOn_of_preconnected_of_eventuallyEq (hflat_ana i)
    (convex_ball (0 : K5Dir) r).isPreconnected hq₀ hev hq

/-! ## Part 2: Marked Gram preservation from cubic gauge + 4-evaluation normalization -/

private theorem mgc_k5Transition_analyticAt [FT13MarkedGramCtx] (i j : K5Chart) {z₀ : P9Pt} (hz : z₀ ∈ k5Overlap i j) :
    AnalyticAt ℂ (k5Transition i j) z₀ :=
  AnalyticAt.pi fun s =>
    C_holo_osgood P9Pt (k5Overlap i j) (fun u => k5Transition i j u s)
      (IsOpen.inter
        (by
          by_cases h1 : i.1 = j.1
          · simp only [h1, ne_eq, not_true_eq_false, false_implies]
            exact isOpen_univ
          · simp only [h1, ne_eq, not_false_eq_true, forall_const]
            exact isOpen_ne.preimage (ContinuousLinearMap.proj (R := ℂ) 4 : P9Pt →L[ℂ] ℂ).continuous)
        (by
          by_cases h2 : i.2 = j.2
          · simp only [h2, ne_eq, not_true_eq_false, false_implies]
            exact isOpen_univ
          · simp only [h2, ne_eq, not_false_eq_true, forall_const]
            exact isOpen_ne.preimage (ContinuousLinearMap.proj (R := ℂ) 2 : P9Pt →L[ℂ] ℂ).continuous))
      (fun u hu => (differentiableAt_pi.1 (C_5_flat_charts_contact.1 i j u hu).1 s).differentiableWithinAt)
      z₀ hz

private theorem mgc_k5Ideal_zero_and_fderiv [FT13MarkedGramCtx] {U : Set P9Pt} (hU : IsOpen U) {f : P9Pt → ℂ}
    (hf : f ∈ k5Ideal U 2) {w : P9Pt} (hwU : w ∈ U) (hwS : w ∈ k5Sky) :
    f w = 0 ∧ fderiv ℂ f w = 0 := by
  have hcalc := C_5_ideal_calculus 5 k5NormalIdx U hU
  have hnorm : ∀ q ∈ k5NormalIdx, w q = 0 := by
    intro q hq
    fin_cases q
    · exact hwS.1
    · exact hwS.2.1
    · exact absurd hq (by decide)
    · exact hwS.2.2
    · exact absurd hq (by decide)
  have hf0 : f w = 0 := hcalc.2.2.2.2.2.1 1 f hf w hwU hnorm
  have hfd : fderiv ℂ f w = 0 := by
    ext v
    have hv : v = ∑ d : Fin 5, v d • (Pi.single d (1 : ℂ) : P9Pt) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, _root_.zero_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [map_smul, smul_eq_mul]
    have hpd : k5PD d f ∈ k5Ideal U 1 := hcalc.2.2.2.2.2.2.2.1 1 f d hf
    have hpd0 : k5PD d f w = 0 := hcalc.2.2.2.2.2.1 0 (k5PD d f) hpd w hwU hnorm
    change v d * k5PD d f w = 0
    rw [hpd0, mul_zero]
  exact ⟨hf0, hfd⟩

private theorem mgc_pointFromLog_target_ideal [FT13MarkedGramCtx] (M : ℕ) {V : Set P9Pt} (hV : IsOpen V)
    (h : ℕ → P9Pt → ℂ) (hh : ∀ m, h m ∈ k5CubicGauge V) (q : Fin 5) :
    let P : P9Pt → JetAlgebra M := fun w =>
      ∑ n ∈ Finset.range (M + 1),
        algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
          ((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) w
    (∀ w, residue M (P w) = w q) ∧
    (∀ l, 1 ≤ l → l ≤ M → (fun w => jetCoeff M (P w) l) ∈ k5Ideal V 2) := by
  intro P
  have hcalc := C_5_ideal_calculus 5 k5NormalIdx V hV
  have hadd : ∀ {n : ℕ} {f g : P9Pt → ℂ}, f ∈ k5Ideal V n → g ∈ k5Ideal V n →
      (fun w => f w + g w) ∈ k5Ideal V n := fun hf hg => (hcalc.2.2.1 _ _ _ hf hg).1
  have hzero : ∀ n : ℕ, (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal V n := fun n => by
    have hg : ∀ m : ℕ, (fun _ : P9Pt => (0 : ℂ)) ∈ k5GenIdeal k5NormalIdx V m := fun m => by
      induction m with
      | zero => exact fun _ _ => analyticAt_const
      | succ m ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩
    exact fun x hx => ⟨V, hV, hx, Subset.rfl, hg n⟩
  have hsmul : ∀ {n : ℕ} (c : ℂ) {f : P9Pt → ℂ}, f ∈ k5Ideal V n →
      (fun w => c * f w) ∈ k5Ideal V n := fun {n} c {f} hf => by
    have hc : (fun _ : P9Pt => c) ∈ k5Ideal V 0 := (hcalc.1 _).mpr fun _ _ => analyticAt_const
    have hmul := hcalc.2.2.2.1 0 n (fun _ : P9Pt => c) f hc hf
    rw [zero_add] at hmul
    exact hcalc.2.2.2.2.2.2.2.2.2.1 n _ _ hmul fun _ _ => rfl
  have hsum : ∀ {ι : Type} {n : ℕ} (s : Finset ι) {f : ι → P9Pt → ℂ},
      (∀ a ∈ s, f a ∈ k5Ideal V n) → (fun w => ∑ a ∈ s, f a w) ∈ k5Ideal V n := by
    classical
    intro ι n s f hf
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero n
    | @insert a s ha ih =>
      exact hcalc.2.2.2.2.2.2.2.2.2.1 n _ _
        (hadd (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))
        fun w _ => (Finset.sum_insert (f := fun b => f b w) ha).symm
  have hact_step : ∀ (f : P9Pt → JetAlgebra M),
      (∀ l, (fun w => jetCoeff M (f w) l) ∈ k5Ideal V 0) →
      (∀ w, residue M (generationLogAction M h f w) = 0) ∧
      (∀ l, (fun w => jetCoeff M (generationLogAction M h f w) l) ∈ k5Ideal V 2) := by
    intro f hf
    constructor
    · intro w
      unfold generationLogAction
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
    · intro r
      have hrew : (fun w => jetCoeff M (generationLogAction M h f w) r) =
          fun w => ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (M + 1),
            jetCoeff M (algebraMap ℂ _ (p9ContactField (h (k + 1)) (fun u => jetCoeff M (f u) l) w) *
              parameter M ^ (k + 1 + l)) r := funext fun w => by
        unfold generationLogAction
        simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
      rw [hrew]
      refine hsum (Finset.range M)
        (f := fun k w => ∑ l ∈ Finset.range (M + 1),
          jetCoeff M (algebraMap ℂ _ (p9ContactField (h (k + 1)) (fun u => jetCoeff M (f u) l) w) *
            parameter M ^ (k + 1 + l)) r) fun k _ =>
        hsum (Finset.range (M + 1))
          (f := fun l w => jetCoeff M (algebraMap ℂ _
            (p9ContactField (h (k + 1)) (fun u => jetCoeff M (f u) l) w) *
              parameter M ^ (k + 1 + l)) r) fun l _ => ?_
      have hterm : (fun w => jetCoeff M (algebraMap ℂ _
            (p9ContactField (h (k + 1)) (fun u => jetCoeff M (f u) l) w) *
              parameter M ^ (k + 1 + l)) r) =
          if r = k + 1 + l ∧ r ≤ M then
            (fun w => p9ContactField (h (k + 1)) (fun u => jetCoeff M (f u) l) w)
          else (fun _ => 0) := funext fun w => by
        rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
        by_cases hle : k + 1 + l ≤ M
        · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 (k + 1 + l) r hle]
          by_cases heq : r = k + 1 + l
          · subst heq; simp [hle]
          · simp [heq]
        · have hpow0 : parameter M ^ (k + 1 + l) = 0 := by
            have hs : M + 1 + (k + 1 + l - (M + 1)) = k + 1 + l := by omega
            rw [← hs, pow_add, parameter_pow_succ, zero_mul]
          rw [hpow0, show jetCoeff M 0 r = 0 from by simp [jetCoeff], mul_zero]
          have hne : ¬ (r = k + 1 + l ∧ r ≤ M) := by omega
          simp [hne]
      rw [hterm]
      split_ifs
      · exact C_5_1_contact_cubic_action_raises_normal_order hV 0 (h (k + 1))
          (fun u => jetCoeff M (f u) l) (hh (k + 1)) (hf l)
      · exact hzero 2
  have hiter : ∀ n : ℕ, 1 ≤ n →
      (∀ w, residue M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) w) = 0) ∧
      (∀ l, (fun w => jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) w) l) ∈
        k5Ideal V 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      cases m with
      | zero =>
        rw [Function.iterate_zero_apply]
        refine hact_step (fun u => algebraMap ℂ _ (u q)) fun l => ?_
        have hl : (fun u : P9Pt => jetCoeff M (algebraMap ℂ (JetAlgebra M) (u q)) l) =
            if l = 0 then (fun u => u q) else (fun _ => 0) := funext fun u => by
          rw [(C_5_jet_coeff_basic M).2.2.2.1 (u q) l]
          split_ifs <;> rfl
        rw [hl]
        split_ifs
        · exact (hcalc.1 _).mpr fun x _ => (ContinuousLinearMap.proj (R := ℂ) q : P9Pt →L[ℂ] ℂ).analyticAt x
        · exact hzero 0
      | succ m' =>
        have hprev := (ih (by omega)).2
        exact hact_step _ fun l => hcalc.2.1 0 _ (hcalc.2.1 1 _ (hprev l))
  constructor
  · intro w
    dsimp only [P]
    rw [map_sum, Finset.sum_range_succ']
    have hrest : ∑ n ∈ Finset.range M,
        residue M (algebraMap ℂ _ (((-1 : ℂ) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
          ((generationLogAction M h)^[n + 1]) (fun u => algebraMap ℂ _ (u q)) w) = 0 :=
      Finset.sum_eq_zero fun n _ => by rw [map_mul, (hiter (n + 1) (by omega)).1 w, mul_zero]
    rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, one_mul]
    simpa using (residue M).commutes (w q)
  · intro l hl1 _
    have hrew : (fun w => jetCoeff M (P w) l) =
        fun w => ∑ n ∈ Finset.range (M + 1),
          (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) w) l :=
      funext fun w => by
        dsimp only [P]
        simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Algebra.smul_def]
        exact (C_5_jet_coeff_basic M).2.1 _ _ l
    rw [hrew]
    refine hsum (Finset.range (M + 1))
      (f := fun n w => (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
        jetCoeff M (((generationLogAction M h)^[n]) (fun u => algebraMap ℂ _ (u q)) w) l)
      fun n _ => hsmul _ ?_
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply]
      have h0 : (fun w : P9Pt => jetCoeff M (algebraMap ℂ (JetAlgebra M) (w q)) l) = fun _ => 0 :=
        funext fun w => by
          rw [(C_5_jet_coeff_basic M).2.2.2.1 (w q) l]
          simp [show l ≠ 0 by omega]
      rw [h0]
      exact hzero 2
    | succ m =>
      exact (hiter (m + 1) (by omega)).2 l

private theorem mgc_graph_fderiv_lift [FT13MarkedGramCtx] {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (ch : K5Chart) {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    {u : K5Dir} (hu : u ∈ ball (0 : K5Dir) r_dir) (ε : ℂ) (e : Fin 2) :
    fderiv ℂ (ft4GraphLift S.graph ε ch x) u (Pi.single e 1) =
      ∑ l ∈ Finset.range (N + 2),
        fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch x w) l) u (Pi.single e 1) * ε ^ l := by
  have heq : ft4GraphLift S.graph ε ch x =
      fun w => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.graph ch x w) l * ε ^ l :=
    funext fun w => mgc_jetLift_eq_sum (N + 1) (S.graph ch x w) ε
  rw [heq]
  have hda : ∀ l ∈ Finset.range (N + 2),
      HasFDerivAt (fun w : K5Dir => jetCoeff (N + 1) (S.graph ch x w) l * ε ^ l)
        ((ε ^ l) • fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch x w) l) u) u := fun l _ => by
    have hd : DifferentiableAt ℂ (fun w : K5Dir => jetCoeff (N + 1) (S.graph ch x w) l) u :=
      (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p.1 p.2) l)
        (f := fun w : K5Dir => (x, w))
        (hG_ana ch l (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
    exact (hd.hasFDerivAt.const_mul (ε ^ l)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => mul_comm _ _)
  rw [(HasFDerivAt.fun_sum hda).fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ε ^ l * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch x w) l) u (Pi.single e 1) = _
  ring

private theorem mgc_graph_dir_deriv_analyticAt {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hrpt : 0 < r_pt)
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (ch : K5Chart) (l : ℕ) (e : Fin 2) {u : K5Dir} (hu : u ∈ ball (0 : K5Dir) r_dir) :
    AnalyticAt ℂ (fun p : MPt × K5Dir =>
      fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch p.1 w) l) p.2 (Pi.single e 1)) (0, u) := by
  have h1 : AnalyticAt ℂ (fun p : MPt × K5Dir =>
      fderiv ℂ (fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p'.1 p'.2) l) p
        ((0 : MPt), Pi.single e (1 : ℂ))) (0, u) :=
    ((ContinuousLinearMap.apply ℂ ℂ (((0 : MPt), Pi.single e (1 : ℂ)) : MPt × K5Dir)).analyticAt _).comp
      (f := fderiv ℂ (fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p'.1 p'.2) l))
      (hG_ana ch l (0, u) ⟨mem_ball_self hrpt, hu⟩).fderiv
  refine h1.congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (Set.mk_mem_prod (mem_ball_self hrpt) hu)] with p hp
  have hda := (hG_ana ch l p hp).differentiableAt.hasFDerivAt
  have hcomp := hda.comp p.2
    ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2))
  have heq := congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single e 1)) hcomp.fderiv
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    _root_.zero_apply] using heq.symm

/-- Chain-rule helper: if `H : MPt × K5Dir → ℂ` is analytic at `(0, u₀)` and `H(0, u) = 0` near
`u₀`, then `deriv (fun t => H (t • v, ψ t)) 0 = fderiv (fun x => H (x, u₀)) 0 v` for any
differentiable curve `ψ` with `ψ 0 = u₀`. -/
private theorem mgc_deriv_vanishing_slice {H : MPt × K5Dir → ℂ} {v : MPt} {ψ : ℂ → K5Dir}
    {u₀ : K5Dir} (hH : AnalyticAt ℂ H (0, u₀)) (hψ : DifferentiableAt ℂ ψ 0) (hψ0 : ψ 0 = u₀)
    (hzero : ∀ᶠ u in 𝓝 u₀, H (0, u) = 0) :
    deriv (fun t : ℂ => H (t • v, ψ t)) 0 = fderiv ℂ (fun x => H (x, u₀)) 0 v := by
  have hlin : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hpair : HasDerivAt (fun t : ℂ => (t • v, ψ t)) (v, deriv ψ 0) 0 := by
    have hf := hlin.hasFDerivAt.prodMk hψ.hasDerivAt.hasFDerivAt
    simpa using hf.hasDerivAt
  have hH_at : HasFDerivAt H (fderiv ℂ H (0, u₀)) ((0 : ℂ) • v, ψ 0) := by
    rw [zero_smul, hψ0]; exact hH.differentiableAt.hasFDerivAt
  have hcomp := hH_at.comp_hasDerivAt 0 hpair
  change deriv (H ∘ fun t : ℂ => (t • v, ψ t)) 0 = _
  rw [hcomp.deriv]
  have hsplit : (v, deriv ψ 0) = ((v, (0 : K5Dir)) : MPt × K5Dir) + ((0 : MPt), deriv ψ 0) := by
    ext <;> simp
  rw [hsplit, map_add]
  have h1 : fderiv ℂ H (0, u₀) (v, (0 : K5Dir)) = fderiv ℂ (fun x => H (x, u₀)) 0 v := by
    have hc := (hH.differentiableAt.hasFDerivAt).comp (0 : MPt)
      ((hasFDerivAt_id (𝕜 := ℂ) (0 : MPt)).prodMk (hasFDerivAt_const (𝕜 := ℂ) u₀ (0 : MPt)))
    have he := congrArg (fun L : MPt →L[ℂ] ℂ => L v) hc.fderiv
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      _root_.zero_apply] using he.symm
  have h2 : fderiv ℂ H (0, u₀) ((0 : MPt), deriv ψ 0) = 0 := by
    have hc := (hH.differentiableAt.hasFDerivAt).comp u₀
      ((hasFDerivAt_const (𝕜 := ℂ) (0 : MPt) u₀).prodMk (hasFDerivAt_id (𝕜 := ℂ) u₀))
    have he := congrArg (fun L : K5Dir →L[ℂ] ℂ => L (deriv ψ 0)) hc.fderiv
    have hfd0 : fderiv ℂ (fun u => H (0, u)) u₀ = 0 := by
      have hev : (fun u => H (0, u)) =ᶠ[𝓝 u₀] fun _ => (0 : ℂ) := hzero
      rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]
    have he' : fderiv ℂ H (0, u₀) ((0 : MPt), deriv ψ 0) =
        fderiv ℂ (fun u => H (0, u)) u₀ (deriv ψ 0) := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        _root_.zero_apply] using he.symm
    rw [he', hfd0, _root_.zero_apply]
  rw [h1, h2, add_zero]

/-- Value-step gluing on the two independent generator edges for `ft13_marked_gram_of_cubic_gauge`. -/
private theorem mgc_marked_gram_val_step [FT13MarkedGramCtx] {N : ℕ} {P : GenerationPresentation}
    (S : GenerationStage (N + 1)) {r_pt r_dir ρ₀ r₁ : ℝ}
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P S r_pt r_dir ρ₀)
    (hCG : ∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i))
    (hr₁ : 1 < r₁) (hr₁_le_dir : r₁ ≤ r_dir)
    (hsky_in_ov : ∀ (σ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap r₁ σ (false, false) →
      (![0, 0, p.1, 0, p.2] : P9Pt) ∈ S.overlap σ.swap (false, false))
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1)
    (hG0_low : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
      ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l < k, jetCoeff (N + 1) (S.graph ch 0 u) l = 0)
    (σ : P1P1Chart) (hσ : σ = (false, true) ∨ σ = (true, false))
    (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r₁ σ (false, false)) :
    k5Multiplier σ.swap (false, false) ![0, 0, p.1, 0, p.2] *
        jetCoeff (N + 1) (S.graph σ.swap 0 ![p.1, p.2]) k =
      jetCoeff (N + 1) (S.graph (false, false) 0
        ![(p1p1Coord σ (false, false) p).1, (p1p1Coord σ (false, false) p).2]) k := by
  obtain ⟨hfin, hind, hrpt, hrdir, hlaw, hann, -, -, -, -⟩ := hGraph
  obtain ⟨-, hopen, -, -, hpt_hol, hinv_pt, -⟩ := hfin
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  let i : K5Chart := σ.swap
  let j : K5Chart := (false, false)
  let q : K5Dir := ![p.1, p.2]
  let q' : K5Dir := ![(p1p1Coord σ (false, false) p).1, (p1p1Coord σ (false, false) p).2]
  let z₀ : P9Pt := ![0, 0, p.1, 0, p.2]
  let w₀ : P9Pt := k5Transition i j z₀
  have hInd_pair : P.independent i j := by rcases hσ with rfl | rfl <;> [exact hP.1; exact hP.2.1]
  have hi_mem : i = (false, false) ∨ i = (true, false) ∨ i = (false, true) := by
    rcases hσ with rfl | rfl <;> simp [i]
  have hz_ov : z₀ ∈ S.overlap i j := hsky_in_ov σ p hp
  have hz_k5 : z₀ ∈ k5Overlap i j := by
    obtain ⟨a2, a4⟩ := hann i j z₀ hz_ov
    have hr0' : (0 : ℝ) < r_dir⁻¹ := inv_pos.mpr (zero_lt_one.trans hrdir)
    exact ⟨fun h1 => norm_ne_zero_iff.mp (hr0'.trans (a4 h1)).ne',
      fun h2 => norm_ne_zero_iff.mp (hr0'.trans (a2 h2)).ne'⟩
  have hw_ov : w₀ ∈ S.overlap j i := by
    have hinv := (hinv_pt i j z₀ hz_ov).1
    have hres_z : (fun d => residue (N + 1) (S.point i j z₀ d)) = w₀ := funext fun d => by
      rw [hind i j hInd_pair z₀ hz_ov d]
      exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).1 w₀
    rwa [hres_z] at hinv
  have hw₀_eq : w₀ = ![0, 0, q' 0, 0, q' 1] := by
    rcases hσ with rfl | rfl <;> funext d <;> fin_cases d <;>
      simp [w₀, z₀, i, j, q', k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord]
  have hp_dir : p ∈ p1p1Overlap r_dir σ (false, false) :=
    ⟨⟨hp.1.1.trans_le hr₁_le_dir, fun h => (inv_anti₀ hr₁0 hr₁_le_dir).trans_lt (hp.1.2 h)⟩,
     ⟨hp.2.1.trans_le hr₁_le_dir, fun h => (inv_anti₀ hr₁0 hr₁_le_dir).trans_lt (hp.2.2 h)⟩⟩
  have hq_in : q ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun m => by
      fin_cases m <;> [exact hp_dir.1.1; exact hp_dir.2.1]
  have hq'_in : q' ∈ ball (0 : K5Dir) r_dir := by
    have h0 : 0 < r_dir := zero_lt_one.trans hrdir
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff h0).2 fun m => by
      rcases hσ with rfl | rfl <;> fin_cases m
      · exact hp_dir.1.1
      · have h2 := hp_dir.2.2 (by decide)
        change ‖(p.2)⁻¹‖ < r_dir
        rw [norm_inv, ← inv_inv r_dir]
        exact (inv_lt_inv₀ ((inv_pos.mpr h0).trans h2) (inv_pos.mpr h0)).2 h2
      · have h1 := hp_dir.1.2 (by decide)
        change ‖(p.1)⁻¹‖ < r_dir
        rw [norm_inv, ← inv_inv r_dir]
        exact (inv_lt_inv₀ ((inv_pos.mpr h0).trans h1) (inv_pos.mpr h0)).2 h1
      · exact hp_dir.2.1
  have hfd_zero_low : ∀ (ch : K5Chart),
      (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
      ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l < k, ∀ e : Fin 2,
        fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch 0 w) l) u (Pi.single e 1) = 0 := by
    intro ch hch u hu l hl e
    have hev : (fun w => jetCoeff (N + 1) (S.graph ch 0 w) l) =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun w hw => hG0_low ch hch w hw l hl
    rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
  let z : ℂ → P9Pt := fun ε => k5Jet1 (ft4GraphLift S.graph ε i 0) q
  let δz_i : P9Pt :=
    ![jetCoeff (N + 1) (S.graph i 0 q) k -
        q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) k) q (Pi.single 0 1),
      fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) k) q (Pi.single 0 1),
      0,
      -fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) k) q (Pi.single 1 1),
      0]
  have hz_ana : AnalyticAt ℂ z 0 := AnalyticAt.pi fun d => by
    have heq_f : ∀ ε : ℂ, ft4GraphLift S.graph ε i 0 q =
        ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.graph i 0 q) l * ε ^ l :=
      fun ε => mgc_jetLift_eq_sum (N + 1) _ ε
    fin_cases d
    · change AnalyticAt ℂ (fun ε => ft4GraphLift S.graph ε i 0 q -
        q 0 * fderiv ℂ (ft4GraphLift S.graph ε i 0) q (Pi.single 0 1)) 0
      simp_rw [heq_f, mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in _ 0]
      exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (mgc_analyticAt_id_pow l)).fun_sub
        (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun l _ =>
          analyticAt_const.fun_mul (mgc_analyticAt_id_pow l)))
    · change AnalyticAt ℂ (fun ε => fderiv ℂ (ft4GraphLift S.graph ε i 0) q (Pi.single 0 1)) 0
      simp_rw [mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in _ 0]
      exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (mgc_analyticAt_id_pow l)
    · exact analyticAt_const
    · change AnalyticAt ℂ (fun ε => -fderiv ℂ (ft4GraphLift S.graph ε i 0) q (Pi.single 1 1)) 0
      simp_rw [mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in _ 1]
      exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (mgc_analyticAt_id_pow l)).fun_neg
    · exact analyticAt_const
  have hz_jet : jetTruncVec k z = jetTruncVec k (fun ε => z₀ + ε ^ k • δz_i) := by
    funext d
    unfold jetTruncVec
    rw [mgc_jetTrunc_eq_iff]
    intro l hl
    have hlN : l ≤ N + 1 := hl.trans hkN
    have hrhs_c : ampTaylorCoeff (fun ε => z₀ d + ε ^ k * δz_i d) l =
        (if l = 0 then z₀ d else 0) + (if l = k then δz_i d else 0) := by
      have h1 := mgc_jetTrunc_add l (f := fun _ : ℂ => z₀ d) (g := fun ε : ℂ => ε ^ k * δz_i d)
        analyticAt_const ((mgc_analyticAt_id_pow k).fun_mul analyticAt_const)
      have hc := congrArg (fun b => jetCoeff l b l) h1
      rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic l).1,
        C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at hc
      simp only [le_rfl, ↓reduceIte] at hc
      rw [hc]
      have hc1 : ampTaylorCoeff (fun _ : ℂ => z₀ d) l = if l = 0 then z₀ d else 0 := by
        simpa using mgc_ampTaylorCoeff_const_mul_pow (z₀ d) 0 l
      have hc2 : ampTaylorCoeff (fun ε : ℂ => ε ^ k * δz_i d) l = if l = k then δz_i d else 0 := by
        have e : (fun ε : ℂ => ε ^ k * δz_i d) = fun ε => δz_i d * ε ^ k := funext fun _ => mul_comm _ _
        rw [e]; exact mgc_ampTaylorCoeff_const_mul_pow (δz_i d) k l
      rw [hc1, hc2]
    change ampTaylorCoeff (fun ε => z ε d) l = ampTaylorCoeff (fun ε => z₀ d + ε ^ k * δz_i d) l
    rw [hrhs_c]
    fin_cases d
    · have heq : (fun ε => z ε 0) = fun ε => ∑ m ∈ Finset.range (N + 2),
          (jetCoeff (N + 1) (S.graph i 0 q) m -
            q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 0 1)) * ε ^ m :=
        funext fun ε => by
          change ft4GraphLift S.graph ε i 0 q -
            q 0 * fderiv ℂ (ft4GraphLift S.graph ε i 0) q (Pi.single 0 1) = _
          rw [mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 0]
          unfold ft4GraphLift
          rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
      change ampTaylorCoeff (fun ε => z ε 0) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1)]
      simp only [hlN, ↓reduceIte]
      by_cases hlk : l = k
      · subst l; simp [z₀, δz_i, show k ≠ 0 by omega]
      · have hlt : l < k := lt_of_le_of_ne hl hlk
        simp [z₀, hlk, hG0_low i hi_mem q hq_in l hlt, hfd_zero_low i hi_mem q hq_in l hlt 0]
    · have heq : (fun ε => z ε 1) = fun ε => ∑ m ∈ Finset.range (N + 2),
          fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 0 1) * ε ^ m :=
        funext fun ε => mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 0
      change ampTaylorCoeff (fun ε => z ε 1) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1)]
      simp only [hlN, ↓reduceIte]
      by_cases hlk : l = k
      · subst l; simp [z₀, δz_i, show k ≠ 0 by omega]
      · have hlt : l < k := lt_of_le_of_ne hl hlk
        simp [z₀, hlk, hfd_zero_low i hi_mem q hq_in l hlt 0]
    · have hc : ampTaylorCoeff (fun _ : ℂ => p.1) l = if l = 0 then p.1 else 0 := by
        simpa using mgc_ampTaylorCoeff_const_mul_pow p.1 0 l
      simpa [z, k5Jet1, q, z₀, δz_i] using hc
    · have heq : (fun ε => z ε 3) = fun ε => ∑ m ∈ Finset.range (N + 2),
          (-fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 1 1)) * ε ^ m :=
        funext fun ε => by
          change -fderiv ℂ (ft4GraphLift S.graph ε i 0) q (Pi.single 1 1) = _
          rw [mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 1, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
      change ampTaylorCoeff (fun ε => z ε 3) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1)]
      simp only [hlN, ↓reduceIte]
      by_cases hlk : l = k
      · subst l; simp [z₀, δz_i, show k ≠ 0 by omega]
      · have hlt : l < k := lt_of_le_of_ne hl hlk
        simp [z₀, hlk, hfd_zero_low i hi_mem q hq_in l hlt 1]
    · have hc : ampTaylorCoeff (fun _ : ℂ => p.2) l = if l = 0 then p.2 else 0 := by
        simpa using mgc_ampTaylorCoeff_const_mul_pow p.2 0 l
      simpa [z, k5Jet1, q, z₀, δz_i] using hc
  have hz0 : z 0 = z₀ := funext fun s => by
    have hs := congrArg (fun v => residue k (v s)) hz_jet
    dsimp only [jetTruncVec] at hs
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hs
    simpa [zero_pow (by omega : k ≠ 0)] using hs
  have htr_ana : AnalyticAt ℂ (k5Transition i j) z₀ := mgc_k5Transition_analyticAt i j hz_k5
  have hlaw_k : ∀ d : Fin 5,
      jetTrunc k (fun ε => ft4PolyTransition S.point ε i j (z ε) d) =
      jetTrunc k (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0)
        (k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift S.graph ε i 0) q) d) := by
    intro d
    have ht := congrArg (truncate hkN) (hlaw 0 (mem_ball_self hrpt) σ (false, false) p hp_dir d)
    rwa [C_6_jet_trunc_truncate k (N + 1) hkN, C_6_jet_trunc_truncate k (N + 1) hkN] at ht
  -- LHS mod `ε^{k+1}` equals `k5Transition i j (z ε)` mod `ε^{k+1}`
  have hlhs_eq : ∀ d : Fin 5,
      jetTrunc k (fun ε => ft4PolyTransition S.point ε i j (z ε) d) =
        jetTrunc k (fun ε => k5Transition i j (z ε) d) := by
    intro d
    let R_l : ℕ → P9Pt → ℂ := fun l w =>
      jetCoeff (N + 1)
        (∑ n ∈ Finset.range (N + 2),
          algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction (N + 1) (S.logCoeff i j))^[n])
              (fun u => algebraMap ℂ _ (u d)) w) l
    have hR_ana : ∀ l, 1 ≤ l → l ≤ N + 1 → AnalyticAt ℂ (R_l l) w₀ := fun l hl1 hlN => by
      have hcalc := C_5_ideal_calculus 5 k5NormalIdx (S.overlap j i) (hopen j i).1
      have hm := (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1
        (S.logCoeff i j) (hCG i j) d).2 l hl1 hlN
      exact ((hcalc.1 _).mp (hcalc.2.1 0 _ (hcalc.2.1 1 _ hm))) w₀ hw_ov
    have hR_zero : ∀ l, 1 ≤ l → l ≤ N + 1 → R_l l w₀ = 0 := fun l hl1 hlN => by
      have hw_sky : w₀ ∈ k5Sky := by rw [hw₀_eq]; exact ⟨rfl, rfl, rfl⟩
      exact (mgc_k5Ideal_zero_and_fderiv (hopen j i).1
        ((mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1
          (S.logCoeff i j) (hCG i j) d).2 l hl1 hlN) hw_ov hw_sky).1
    have hphi_ev : (fun ε => ft4PolyTransition S.point ε i j (z ε) d) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => k5Transition i j (z ε) d +
          ∑ l ∈ Finset.Ico 1 (N + 2), R_l l (k5Transition i j (z ε)) * ε ^ l := by
      have hz_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), z ε ∈ S.overlap i j :=
        hz_ana.continuousAt.eventually ((hopen i j).1.mem_nhds (hz0.symm ▸ hz_ov))
      filter_upwards [hz_ev] with ε hε
      change jetLift (N + 1) (S.point i j (z ε) d) ε = _
      rw [hind i j hInd_pair (z ε) hε d, mgc_jetLift_eq_sum (N + 1), mgc_sum_range_split_one]
      have h0c : jetCoeff (N + 1) (generationPointFromLog (N + 1) (S.logCoeff i j) i j (z ε) d) 0 =
          k5Transition i j (z ε) d := by
        rw [mgc_jetCoeff_zero_eq_residue]
        exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1
          (S.logCoeff i j) (hCG i j) d).1 (k5Transition i j (z ε))
      rw [h0c, pow_zero, mul_one]; rfl
    rw [mgc_jetTrunc_congr k hphi_ev]
    have hw_ana : AnalyticAt ℂ (fun ε => k5Transition i j (z ε)) 0 :=
      AnalyticAt.comp (g := k5Transition i j) (f := z) (hz0.symm ▸ htr_ana) hz_ana
    have hR_term_ana : ∀ l ∈ Finset.Ico 1 (N + 2),
        AnalyticAt ℂ (fun ε => R_l l (k5Transition i j (z ε)) * ε ^ l) 0 := fun l hl => by
      have hl1 := (Finset.mem_Ico.mp hl).1
      have hlN := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2
      have hcw : k5Transition i j (z 0) = w₀ := by rw [hz0]
      exact (AnalyticAt.comp (g := R_l l) (f := fun ε => k5Transition i j (z ε))
        (hcw.symm ▸ hR_ana l hl1 hlN) hw_ana).fun_mul (mgc_analyticAt_id_pow l)
    rw [mgc_jetTrunc_add k (mgc_analyticAt_apply hw_ana d) (Finset.analyticAt_fun_sum _ hR_term_ana),
      mgc_jetTrunc_sum k _ _ hR_term_ana]
    have hz_prev : jetTruncVec (k - 1) z = jetTruncVec (k - 1) (fun _ => z₀) := by
      funext s
      unfold jetTruncVec
      have hs := congrArg (truncate (Nat.sub_le k 1)) (congrFun hz_jet s)
      dsimp only [jetTruncVec] at hs
      rw [C_6_jet_trunc_truncate (k - 1) k (Nat.sub_le k 1),
        C_6_jet_trunc_truncate (k - 1) k (Nat.sub_le k 1)] at hs
      rw [hs]
      change jetTrunc (k - 1) (fun ε => z₀ s + ε ^ k * δz_i s) = jetTrunc (k - 1) (fun _ => z₀ s)
      rw [mgc_jetTrunc_add (k - 1) analyticAt_const ((mgc_analyticAt_id_pow k).fun_mul analyticAt_const),
        mgc_jetTrunc_mul (k - 1) (mgc_analyticAt_id_pow k) analyticAt_const, mgc_jetTrunc_pow (k - 1) k]
      have hp0 : parameter (k - 1) ^ k = 0 := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq]; exact parameter_pow_succ (k - 1)
      rw [hp0, zero_mul, add_zero]
    have hsum0 : ∑ l ∈ Finset.Ico 1 (N + 2),
        jetTrunc k (fun ε => R_l l (k5Transition i j (z ε)) * ε ^ l) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 := (Finset.mem_Ico.mp hl).1
      have hlN := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2
      have hcw : k5Transition i j (z 0) = w₀ := by rw [hz0]
      have hRl_ana : AnalyticAt ℂ (fun ε => R_l l (k5Transition i j (z ε))) 0 :=
        AnalyticAt.comp (g := R_l l) (f := fun ε => k5Transition i j (z ε))
          (hcw.symm ▸ hR_ana l hl1 hlN) hw_ana
      have hRl_prev : jetTrunc (k - 1) (fun ε => R_l l (k5Transition i j (z ε))) = 0 := by
        have hF : AnalyticAt ℂ (fun p : ℂ × P9Pt => R_l l (k5Transition i j p.2)) (0, z 0) :=
          AnalyticAt.comp (g := fun u => R_l l (k5Transition i j u)) (f := Prod.snd)
            (hz0.symm ▸ (AnalyticAt.comp (g := R_l l) (f := k5Transition i j)
              (hR_ana l hl1 hlN) htr_ana)) analyticAt_snd
        rw [C_6_jet_multivariate_comp_inner (Fin 5) (k - 1) _ z (fun _ => z₀) hz_ana analyticAt_const hF hz_prev]
        change jetTrunc (k - 1) (fun _ => R_l l w₀) = 0
        rw [hR_zero l hl1 hlN, mgc_jetTrunc_zero]
      have hRl_top : jetTrunc k (fun ε => R_l l (k5Transition i j (z ε))) =
          ampTaylorCoeff (fun ε => R_l l (k5Transition i j (z ε))) k • parameter k ^ k := by
        apply (C_5_jet_coeff_basic k).2.2.2.2.2
        intro m hm
        rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic k).2.1,
          (C_5_jet_coeff_basic k).2.2.2.2.1 k m le_rfl]
        simp only [hm, ↓reduceIte]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp only [hmk, ↓reduceIte, mul_zero]
          have h0 := (mgc_jetTrunc_eq_iff (k - 1) _ _).mp
            (hRl_prev.trans (mgc_jetTrunc_zero (k - 1)).symm) m (by omega)
          simpa [ampTaylorCoeff] using h0
      rw [mgc_jetTrunc_mul k hRl_ana (mgc_analyticAt_id_pow l), hRl_top, mgc_jetTrunc_pow k l,
        smul_mul_assoc, ← pow_add]
      have hkill : parameter k ^ (k + l) = 0 := by
        have hs : k + 1 + (l - 1) = k + l := by omega
        rw [← hs, pow_add, parameter_pow_succ, zero_mul]
      rw [hkill, smul_zero]
    rw [hsum0, add_zero]
  have hlhs_top : ∀ d : Fin 5,
      ampTaylorCoeff (fun ε => ft4PolyTransition S.point ε i j (z ε) d) k =
        fderiv ℂ (fun u => k5Transition i j u d) z₀ δz_i := by
    intro d
    rw [(mgc_jetTrunc_eq_iff k _ _).mp (hlhs_eq d) k le_rfl]
    have htr_d : AnalyticAt ℂ (fun u => k5Transition i j u d) z₀ := mgc_analyticAt_apply htr_ana d
    have hcomp_eq : jetTrunc k (fun ε => k5Transition i j (z ε) d) =
        jetTrunc k (fun ε => k5Transition i j (z₀ + ε ^ k • δz_i) d) :=
      C_6_jet_multivariate_comp_inner (Fin 5) k (fun p => k5Transition i j p.2 d)
        z (fun ε => z₀ + ε ^ k • δz_i) hz_ana
        (analyticAt_const.fun_add ((mgc_analyticAt_id_pow k).fun_smul analyticAt_const))
        (AnalyticAt.comp (g := fun u => k5Transition i j u d) (f := Prod.snd)
          (hz0.symm ▸ htr_d) analyticAt_snd) hz_jet
    have hsub_c := mgc_ampTaylorCoeff_comp_pow_shift hk1 δz_i htr_d
    have hconst0 : ampTaylorCoeff (fun _ : ℂ => k5Transition i j z₀ d) k = 0 := by
      simp [ampTaylorCoeff, iteratedDeriv_const, show k ≠ 0 by omega]
    have hdiff_c : ampTaylorCoeff (fun ε => k5Transition i j (z₀ + ε ^ k • δz_i) d -
        k5Transition i j z₀ d) k =
        ampTaylorCoeff (fun ε => k5Transition i j (z₀ + ε ^ k • δz_i) d) k := by
      unfold ampTaylorCoeff
      have ha1 : AnalyticAt ℂ (fun ε : ℂ => k5Transition i j (z₀ + ε ^ k • δz_i) d) 0 :=
        AnalyticAt.comp (g := fun u => k5Transition i j u d) (f := fun ε : ℂ => z₀ + ε ^ k • δz_i)
          (by simpa [zero_pow (by omega : k ≠ 0)] using htr_d)
          (analyticAt_const.fun_add ((mgc_analyticAt_id_pow k).fun_smul analyticAt_const))
      rw [iteratedDeriv_fun_sub ha1.contDiffAt contDiffAt_const, smul_sub,
        show ((k.factorial : ℂ))⁻¹ • iteratedDeriv k (fun _ : ℂ => k5Transition i j z₀ d) 0 = 0
          from hconst0, sub_zero]
    rw [(mgc_jetTrunc_eq_iff k _ _).mp hcomp_eq k le_rfl, ← hdiff_c, hsub_c]
  let ψ : ℂ → K5Dir := fun ε =>
    k5DirProj (ft4PolyTransition S.point ε i j) (ft4GraphLift S.graph ε i 0) q
  have hψ0 : ψ 0 = q' := by
    have h2 := congrArg (residue k) (hlhs_eq 2)
    have h4 := congrArg (residue k) (hlhs_eq 4)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at h2 h4
    funext m; fin_cases m
    · change ft4PolyTransition S.point 0 i j (z 0) 2 = q' 0
      rw [h2, hz0]; exact congrFun hw₀_eq 2
    · change ft4PolyTransition S.point 0 i j (z 0) 4 = q' 1
      rw [h4, hz0]; exact congrFun hw₀_eq 4
  have hψ_ana : AnalyticAt ℂ ψ 0 := AnalyticAt.pi fun m => by
    have hpt_ana : ∀ d : Fin 5,
        AnalyticAt ℂ (fun p : ℂ × P9Pt => ft4PolyTransition S.point p.1 i j p.2 d) (0, z 0) :=
      fun d => by
        have heq : (fun p : ℂ × P9Pt => ft4PolyTransition S.point p.1 i j p.2 d) =
            fun p => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.point i j p.2 d) l * p.1 ^ l :=
          funext fun p => mgc_jetLift_eq_sum (N + 1) _ p.1
        rw [heq]
        refine Finset.analyticAt_fun_sum _ fun l _ => ?_
        have hc : AnalyticAt ℂ (fun u => jetCoeff (N + 1) (S.point i j u d) l) (z 0) :=
          C_holo_osgood P9Pt (S.overlap i j) _ (hopen i j).1
            (hpt_hol i j d l) (z 0) (hz0.symm ▸ hz_ov)
        exact (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (S.point i j u d) l)
          (f := Prod.snd) hc analyticAt_snd).fun_mul (analyticAt_fst.pow l)
    fin_cases m
    · exact AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft4PolyTransition S.point p.1 i j p.2 2)
        (f := fun ε : ℂ => (ε, z ε)) (hpt_ana 2) (analyticAt_id.prod hz_ana)
    · exact AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft4PolyTransition S.point p.1 i j p.2 4)
        (f := fun ε : ℂ => (ε, z ε)) (hpt_ana 4) (analyticAt_id.prod hz_ana)
  have hψ_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ψ ε ∈ ball (0 : K5Dir) r_dir :=
    hψ_ana.continuousAt.eventually (isOpen_ball.mem_nhds (hψ0.symm ▸ hq'_in))
  have hrhs_alpha : ampTaylorCoeff (fun ε =>
      k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0 +
        q' 0 * k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) k =
      jetCoeff (N + 1) (S.graph j 0 q') k := by
    have hrew : (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0 +
        q' 0 * k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) =
        fun ε => ft4GraphLift S.graph ε j 0 (ψ ε) +
          (q' 0 - ψ ε 0) * fderiv ℂ (ft4GraphLift S.graph ε j 0) (ψ ε) (Pi.single 0 1) :=
      funext fun ε => by simp [k5Jet1]; ring
    rw [hrew]
    have hterm_ev : (fun ε => ft4GraphLift S.graph ε j 0 (ψ ε) +
        (q' 0 - ψ ε 0) * fderiv ℂ (ft4GraphLift S.graph ε j 0) (ψ ε) (Pi.single 0 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ l ∈ Finset.Ico k (N + 2),
          (jetCoeff (N + 1) (S.graph j 0 (ψ ε)) l +
            (q' 0 - ψ ε 0) * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l)
              (ψ ε) (Pi.single 0 1)) * ε ^ l := by
      filter_upwards [hψ_ev] with ε hε
      rw [mgc_graph_fderiv_lift S hG_ana j (mem_ball_self hrpt) hε ε 0]
      unfold ft4GraphLift
      have hsplit_k : Finset.range (N + 2) = Finset.range k ∪ Finset.Ico k (N + 2) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_k : Disjoint (Finset.range k) (Finset.Ico k (N + 2)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have := Finset.mem_range.mp hx1; have := (Finset.mem_Ico.mp hx2).1; omega
      rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_add_distrib,
        hsplit_k, Finset.sum_union hdisj_k]
      have hlow0 : ∑ l ∈ Finset.range k,
          (jetCoeff (N + 1) (S.graph j 0 (ψ ε)) l * ε ^ l +
            (q' 0 - ψ ε 0) *
              (fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l) (ψ ε) (Pi.single 0 1) *
                ε ^ l)) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hlt : l < k := Finset.mem_range.mp hl
          rw [hG0_low j (Or.inl rfl) (ψ ε) hε l hlt, hfd_zero_low j (Or.inl rfl) (ψ ε) hε l hlt 0]
          ring
      rw [hlow0, zero_add]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hcoef_ana : ∀ l ∈ Finset.Ico k (N + 2),
        AnalyticAt ℂ (fun ε => jetCoeff (N + 1) (S.graph j 0 (ψ ε)) l +
          (q' 0 - ψ ε 0) * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l)
            (ψ ε) (Pi.single 0 1)) 0 := fun l _ => by
      have h1 : AnalyticAt ℂ (fun w : K5Dir => jetCoeff (N + 1) (S.graph j 0 w) l) q' :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j p'.1 p'.2) l)
          (f := fun w : K5Dir => ((0 : MPt), w))
          (hG_ana j l (0, q') ⟨mem_ball_self hrpt, hq'_in⟩) (analyticAt_const.prod analyticAt_id)
      have h2 : AnalyticAt ℂ (fun w : K5Dir =>
          fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1)) q' :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
            fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j p'.1 w') l) p'.2 (Pi.single 0 1))
          (f := fun w : K5Dir => ((0 : MPt), w))
          (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hq'_in)
          (analyticAt_const.prod analyticAt_id)
      exact (AnalyticAt.comp (g := fun w : K5Dir => jetCoeff (N + 1) (S.graph j 0 w) l) (f := ψ)
          (hψ0.symm ▸ h1) hψ_ana).fun_add
        ((analyticAt_const.fun_sub (mgc_analyticAt_apply hψ_ana 0)).fun_mul
          (AnalyticAt.comp (g := fun w : K5Dir =>
            fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1))
            (f := ψ) (hψ0.symm ▸ h2) hψ_ana))
    have hjt_rhs : jetTrunc k (fun ε => ft4GraphLift S.graph ε j 0 (ψ ε) +
        (q' 0 - ψ ε 0) * fderiv ℂ (ft4GraphLift S.graph ε j 0) (ψ ε) (Pi.single 0 1)) =
        jetCoeff (N + 1) (S.graph j 0 q') k • parameter k ^ k := by
      rw [mgc_jetTrunc_congr k hterm_ev,
        mgc_jetTrunc_sum k _ _ fun l hl => (hcoef_ana l hl).fun_mul (mgc_analyticAt_id_pow l),
        Finset.sum_eq_single k]
      · have hmul_c : (fun ε => (jetCoeff (N + 1) (S.graph j 0 (ψ ε)) k +
            (q' 0 - ψ ε 0) * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) k)
              (ψ ε) (Pi.single 0 1)) * ε ^ k) =
            fun ε => ε ^ k * (jetCoeff (N + 1) (S.graph j 0 (ψ ε)) k +
              (q' 0 - ψ ε 0) * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) k)
                (ψ ε) (Pi.single 0 1)) := funext fun _ => mul_comm _ _
        rw [hmul_c, mgc_jetTrunc_pow_mul_top hk1 (hcoef_ana k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))]
        simp [hψ0]
      · intro l hl hlk
        have hgt : k < l := lt_of_le_of_ne (Finset.mem_Ico.mp hl).1 (Ne.symm hlk)
        rw [mgc_jetTrunc_mul k (hcoef_ana l hl) (mgc_analyticAt_id_pow l), mgc_jetTrunc_pow k l]
        have hp0 : parameter k ^ l = 0 := by
          have hs : k + 1 + (l - (k + 1)) = l := by omega
          rw [← hs, pow_add, parameter_pow_succ, zero_mul]
        rw [hp0, mul_zero]
      · intro hm; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hm
    have hc := congrArg (fun b => jetCoeff k b k) hjt_rhs
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic k).2.1,
      (C_5_jet_coeff_basic k).2.2.2.2.1 k k le_rfl] at hc
    simpa only [le_rfl, ↓reduceIte, mul_one] using hc
  have h0 := (mgc_jetTrunc_eq_iff k _ _).mp (hlaw_k 0) k le_rfl
  have h1 := (mgc_jetTrunc_eq_iff k _ _).mp (hlaw_k 1) k le_rfl
  have hcomb_r : ampTaylorCoeff (fun ε =>
        k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0 +
          q' 0 * k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) k =
      ampTaylorCoeff (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0) k +
        q' 0 * ampTaylorCoeff (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) k := by
    have ha0 : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0) 0 := by
      have hev : (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 0) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ l ∈ Finset.range (N + 2),
            (jetCoeff (N + 1) (S.graph j 0 (ψ ε)) l -
              ψ ε 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l)
                (ψ ε) (Pi.single 0 1)) * ε ^ l := by
        filter_upwards [hψ_ev] with ε hε
        change ft4GraphLift S.graph ε j 0 (ψ ε) -
          ψ ε 0 * fderiv ℂ (ft4GraphLift S.graph ε j 0) (ψ ε) (Pi.single 0 1) = _
        rw [mgc_graph_fderiv_lift S hG_ana j (mem_ball_self hrpt) hε ε 0]
        unfold ft4GraphLift
        rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      refine AnalyticAt.congr ?_ hev.symm
      refine Finset.analyticAt_fun_sum _ fun l _ => ?_
      have hcl : AnalyticAt ℂ (fun w : K5Dir => jetCoeff (N + 1) (S.graph j 0 w) l) q' :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j p'.1 p'.2) l)
          (f := fun w : K5Dir => ((0 : MPt), w))
          (hG_ana j l (0, q') ⟨mem_ball_self hrpt, hq'_in⟩) (analyticAt_const.prod analyticAt_id)
      have hdl : AnalyticAt ℂ (fun w : K5Dir =>
          fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1)) q' :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
            fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j p'.1 w') l) p'.2 (Pi.single 0 1))
          (f := fun w : K5Dir => ((0 : MPt), w))
          (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hq'_in)
          (analyticAt_const.prod analyticAt_id)
      exact ((AnalyticAt.comp (g := fun w : K5Dir => jetCoeff (N + 1) (S.graph j 0 w) l)
          (f := ψ) (hψ0.symm ▸ hcl) hψ_ana).fun_sub
        ((mgc_analyticAt_apply hψ_ana 0).fun_mul
          (AnalyticAt.comp (g := fun w : K5Dir =>
            fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1))
            (f := ψ) (hψ0.symm ▸ hdl) hψ_ana))).fun_mul (mgc_analyticAt_id_pow l)
    have ha1 : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) 0 := by
      have hev : (fun ε => k5Jet1 (ft4GraphLift S.graph ε j 0) (ψ ε) 1) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ l ∈ Finset.range (N + 2),
            fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l) (ψ ε) (Pi.single 0 1) * ε ^ l := by
        filter_upwards [hψ_ev] with ε hε
        exact mgc_graph_fderiv_lift S hG_ana j (mem_ball_self hrpt) hε ε 0
      refine AnalyticAt.congr ?_ hev.symm
      refine Finset.analyticAt_fun_sum _ fun l _ => ?_
      have hdl : AnalyticAt ℂ (fun w : K5Dir =>
          fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1)) q' :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
            fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j p'.1 w') l) p'.2 (Pi.single 0 1))
          (f := fun w : K5Dir => ((0 : MPt), w))
          (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hq'_in)
          (analyticAt_const.prod analyticAt_id)
      exact (AnalyticAt.comp (g := fun w : K5Dir =>
          fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j 0 w') l) w (Pi.single 0 1))
        (f := ψ) (hψ0.symm ▸ hdl) hψ_ana).fun_mul (mgc_analyticAt_id_pow l)
    unfold ampTaylorCoeff
    rw [iteratedDeriv_fun_add ha0.contDiffAt (analyticAt_const.fun_mul ha1).contDiffAt,
      iteratedDeriv_const_mul_field, smul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hcontact := (C_5_flat_charts_contact.1 i j z₀ hz_k5).2 δz_i
  have hfd_coord : ∀ d : Fin 5,
      fderiv ℂ (k5Transition i j) z₀ δz_i d = fderiv ℂ (fun u => k5Transition i j u d) z₀ δz_i :=
    fun d => (congrArg (fun L : P9Pt →L[ℂ] ℂ => L δz_i)
      (fderiv_apply (C_5_flat_charts_contact.1 i j z₀ hz_k5).1 d)).symm
  have halpha_lhs : k5Alpha w₀ (fderiv ℂ (k5Transition i j) z₀ δz_i) =
      fderiv ℂ (fun u => k5Transition i j u 0) z₀ δz_i +
        q' 0 * fderiv ℂ (fun u => k5Transition i j u 1) z₀ δz_i := by
    unfold k5Alpha; rw [hfd_coord 0, hfd_coord 1, hw₀_eq]; simp
  have halpha_rhs : k5Alpha z₀ δz_i = jetCoeff (N + 1) (S.graph i 0 q) k := by
    simp [k5Alpha, z₀, δz_i, q]
  rw [halpha_lhs, halpha_rhs] at hcontact
  rw [← hrhs_alpha, hcomb_r, ← h0, ← h1, hlhs_top 0, hlhs_top 1, ← hcontact]

/-- Directional-derivative step gluing on the two independent generator edges for
`ft13_marked_gram_of_cubic_gauge`. -/
private theorem mgc_marked_gram_der_step [FT13MarkedGramCtx] {N : ℕ} {P : GenerationPresentation}
    (S : GenerationStage (N + 1)) {r_pt r_dir ρ₀ r₁ : ℝ}
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P S r_pt r_dir ρ₀)
    (hCG : ∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i))
    (hr₁ : 1 < r₁) (hr₁_le_dir : r₁ ≤ r_dir)
    (hsky_in_ov : ∀ (σ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap r₁ σ (false, false) →
      (![0, 0, p.1, 0, p.2] : P9Pt) ∈ S.overlap σ.swap (false, false))
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1) (v : MPt)
    (hG0_le : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
      ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l ≤ k, jetCoeff (N + 1) (S.graph ch 0 u) l = 0)
    (hDer_low : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
      ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l, 1 ≤ l → l < k →
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x u) l) 0 v = 0)
    (σ : P1P1Chart) (hσ : σ = (false, true) ∨ σ = (true, false))
    (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r₁ σ (false, false)) :
    k5Multiplier σ.swap (false, false) ![0, 0, p.1, 0, p.2] *
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph σ.swap x ![p.1, p.2]) k) 0 v =
      fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph (false, false) x
        ![(p1p1Coord σ (false, false) p).1, (p1p1Coord σ (false, false) p).2]) k) 0 v := by
  obtain ⟨hfin, hind, hrpt, hrdir, hlaw, hann, -, hres, -, -⟩ := hGraph
  obtain ⟨-, hopen, -, -, hpt_hol, hinv_pt, -⟩ := hfin
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  let i : K5Chart := σ.swap
  let j : K5Chart := (false, false)
  let q : K5Dir := ![p.1, p.2]
  let q' : K5Dir := ![(p1p1Coord σ (false, false) p).1, (p1p1Coord σ (false, false) p).2]
  let z₀ : P9Pt := ![0, 0, p.1, 0, p.2]
  let w₀ : P9Pt := k5Transition i j z₀
  let Dv : K5Chart → K5Dir → ℂ := fun ch u => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x u) k) 0 v
  have hInd_pair : P.independent i j := by rcases hσ with rfl | rfl <;> [exact hP.1; exact hP.2.1]
  have hi_mem : i = (false, false) ∨ i = (true, false) ∨ i = (false, true) := by
    rcases hσ with rfl | rfl <;> simp [i]
  have hz_ov : z₀ ∈ S.overlap i j := hsky_in_ov σ p hp
  have hz_k5 : z₀ ∈ k5Overlap i j := by
    obtain ⟨a2, a4⟩ := hann i j z₀ hz_ov
    have hr0' : (0 : ℝ) < r_dir⁻¹ := inv_pos.mpr (zero_lt_one.trans hrdir)
    exact ⟨fun h1 => norm_ne_zero_iff.mp (hr0'.trans (a4 h1)).ne',
      fun h2 => norm_ne_zero_iff.mp (hr0'.trans (a2 h2)).ne'⟩
  have hw_ov : w₀ ∈ S.overlap j i := by
    have hinv := (hinv_pt i j z₀ hz_ov).1
    have hres_z : (fun d => residue (N + 1) (S.point i j z₀ d)) = w₀ := funext fun d => by
      rw [hind i j hInd_pair z₀ hz_ov d]
      exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).1 w₀
    rwa [hres_z] at hinv
  have hw₀_eq : w₀ = ![0, 0, q' 0, 0, q' 1] := by
    rcases hσ with rfl | rfl <;> funext d <;> fin_cases d <;>
      simp [w₀, z₀, i, j, q', k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord]
  have hp_dir : p ∈ p1p1Overlap r_dir σ (false, false) :=
    ⟨⟨hp.1.1.trans_le hr₁_le_dir, fun h => (inv_anti₀ hr₁0 hr₁_le_dir).trans_lt (hp.1.2 h)⟩,
     ⟨hp.2.1.trans_le hr₁_le_dir, fun h => (inv_anti₀ hr₁0 hr₁_le_dir).trans_lt (hp.2.2 h)⟩⟩
  have hq_in : q ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun m => by
      fin_cases m <;> [exact hp_dir.1.1; exact hp_dir.2.1]
  have hq'_in : q' ∈ ball (0 : K5Dir) r_dir := by
    have h0 : 0 < r_dir := zero_lt_one.trans hrdir
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff h0).2 fun m => by
      rcases hσ with rfl | rfl <;> fin_cases m
      · exact hp_dir.1.1
      · have h2 := hp_dir.2.2 (by decide)
        change ‖(p.2)⁻¹‖ < r_dir
        rw [norm_inv, ← inv_inv r_dir]
        exact (inv_lt_inv₀ ((inv_pos.mpr h0).trans h2) (inv_pos.mpr h0)).2 h2
      · have h1 := hp_dir.1.2 (by decide)
        change ‖(p.1)⁻¹‖ < r_dir
        rw [norm_inv, ← inv_inv r_dir]
        exact (inv_lt_inv₀ ((inv_pos.mpr h0).trans h1) (inv_pos.mpr h0)).2 h1
      · exact hp_dir.2.1
  have hG0_val : ∀ ch, ∀ x ∈ ball (0 : MPt) r_pt, ∀ u : K5Dir,
      jetCoeff (N + 1) (S.graph ch x u) 0 = ft2FlatScalar ch x u := fun ch x hx u => by
    rw [mgc_jetCoeff_zero_eq_residue]; exact hres ch x hx u
  let Z : ℂ → ℂ → P9Pt := fun ε t => k5Jet1 (ft4GraphLift S.graph ε i (t • v)) q
  let Φ : ℂ → ℂ → P9Pt := fun ε t => ft4PolyTransition S.point ε i j (Z ε t)
  let Ψ : ℂ → ℂ → K5Dir := fun ε t => ![Φ ε t 2, Φ ε t 4]
  have ht_nhds : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t • v ∈ ball (0 : MPt) r_pt :=
    (continuousAt_id.smul continuousAt_const).eventually
      (isOpen_ball.mem_nhds (by show (0 : ℂ) • v ∈ ball (0 : MPt) r_pt; rw [zero_smul]; exact mem_ball_self hrpt))
  have hZ_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ => Z p'.1 p'.2) (0, 0) := by
    have htv : AnalyticAt ℂ (fun p' : ℂ × ℂ => (p'.2 • v, q)) (0, 0) :=
      (analyticAt_snd.fun_smul analyticAt_const).prod analyticAt_const
    have htv_ev : ∀ᶠ p' : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), p'.2 • v ∈ ball (0 : MPt) r_pt :=
      (continuousAt_snd.smul continuousAt_const).eventually
        (isOpen_ball.mem_nhds (by show (0 : ℂ) • v ∈ ball (0 : MPt) r_pt; rw [zero_smul]; exact mem_ball_self hrpt))
    refine AnalyticAt.pi fun d => ?_
    fin_cases d
    · have h0_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ =>
          ∑ l ∈ Finset.range (N + 2),
            (jetCoeff (N + 1) (S.graph i (p'.2 • v) q) l -
              q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (p'.2 • v) w) l) q (Pi.single 0 1)) *
              p'.1 ^ l) (0, 0) :=
        Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
          ((AnalyticAt.comp (g := fun r' : MPt × K5Dir => jetCoeff (N + 1) (S.graph i r'.1 r'.2) l)
              (f := fun p' : ℂ × ℂ => (p'.2 • v, q))
              (by rw [zero_smul]; exact hG_ana i l (0, q) ⟨mem_ball_self hrpt, hq_in⟩) htv).fun_sub
            (analyticAt_const.fun_mul
              (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
                  fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i r'.1 w) l) r'.2 (Pi.single 0 1))
                (f := fun p' : ℂ × ℂ => (p'.2 • v, q))
                (by rw [zero_smul]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana i l 0 hq_in) htv))).fun_mul
            (analyticAt_fst.pow l)
      refine h0_ana.congr (htv_ev.mono fun p' hp' => ?_)
      change _ = ft4GraphLift S.graph p'.1 i (p'.2 • v) q -
        q 0 * fderiv ℂ (ft4GraphLift S.graph p'.1 i (p'.2 • v)) q (Pi.single 0 1)
      rw [mgc_graph_fderiv_lift S hG_ana i hp' hq_in p'.1 0]
      unfold ft4GraphLift
      rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    · have h1_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ =>
          ∑ l ∈ Finset.range (N + 2),
            fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (p'.2 • v) w) l) q (Pi.single 0 1) *
              p'.1 ^ l) (0, 0) :=
        Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
          (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
              fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i r'.1 w) l) r'.2 (Pi.single 0 1))
            (f := fun p' : ℂ × ℂ => (p'.2 • v, q))
            (by rw [zero_smul]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana i l 0 hq_in) htv).fun_mul
            (analyticAt_fst.pow l)
      refine h1_ana.congr (htv_ev.mono fun p' hp' => ?_)
      exact (mgc_graph_fderiv_lift S hG_ana i hp' hq_in p'.1 0).symm
    · exact analyticAt_const
    · have h3_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ =>
          -(∑ l ∈ Finset.range (N + 2),
            fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (p'.2 • v) w) l) q (Pi.single 1 1) *
              p'.1 ^ l)) (0, 0) :=
        (Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
          (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
              fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i r'.1 w) l) r'.2 (Pi.single 1 1))
            (f := fun p' : ℂ × ℂ => (p'.2 • v, q))
            (by rw [zero_smul]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana i l 1 hq_in) htv).fun_mul
            (analyticAt_fst.pow l)).fun_neg
      refine h3_ana.congr (htv_ev.mono fun p' hp' => ?_)
      change -_ = -fderiv ℂ (ft4GraphLift S.graph p'.1 i (p'.2 • v)) q (Pi.single 1 1)
      rw [mgc_graph_fderiv_lift S hG_ana i hp' hq_in p'.1 1]
    · exact analyticAt_const
  have hZ00 : Z 0 0 = z₀ := by
    have h0v : (0 : ℂ) • v = 0 := zero_smul ℂ v
    have hev_0 : ft4GraphLift S.graph 0 i 0 = fun _ => 0 := funext fun u => by
      change jetLift (N + 1) (S.graph i 0 u) 0 = 0
      rw [mgc_jetLift_zero, hres i 0 (mem_ball_self hrpt) u]; simp [ft2FlatScalar]
    simp [Z, h0v, hev_0, k5Jet1, q, z₀]
  have hpt_ana : ∀ d : Fin 5,
      AnalyticAt ℂ (fun u : ℂ × P9Pt => ft4PolyTransition S.point u.1 i j u.2 d) (0, z₀) := fun d => by
    have heq : (fun u : ℂ × P9Pt => ft4PolyTransition S.point u.1 i j u.2 d) =
        fun u => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.point i j u.2 d) l * u.1 ^ l :=
      funext fun u => mgc_jetLift_eq_sum (N + 1) _ u.1
    rw [heq]
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    have hc : AnalyticAt ℂ (fun u => jetCoeff (N + 1) (S.point i j u d) l) z₀ :=
      C_holo_osgood P9Pt (S.overlap i j) _ (hopen i j).1 (hpt_hol i j d l) z₀ hz_ov
    exact (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (S.point i j u d) l)
      (f := Prod.snd) hc analyticAt_snd).fun_mul (analyticAt_fst.pow l)
  have hΦ_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ => Φ p'.1 p'.2) (0, 0) :=
    AnalyticAt.pi fun d => AnalyticAt.comp
      (g := fun u : ℂ × P9Pt => ft4PolyTransition S.point u.1 i j u.2 d)
      (f := fun p' : ℂ × ℂ => (p'.1, Z p'.1 p'.2))
      (by rw [hZ00]; exact hpt_ana d) (analyticAt_fst.prod hZ_ana)
  have hΨ_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ => Ψ p'.1 p'.2) (0, 0) :=
    AnalyticAt.pi fun m => by fin_cases m <;> [exact mgc_analyticAt_apply hΦ_ana 2; exact mgc_analyticAt_apply hΦ_ana 4]
  have hΦ00 : Φ 0 0 = w₀ := funext fun d => by
    change jetLift (N + 1) (S.point i j (Z 0 0) d) 0 = k5Transition i j z₀ d
    rw [hZ00, mgc_jetLift_zero, hind i j hInd_pair z₀ hz_ov d]
    exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).1 w₀
  have hΨ00 : Ψ 0 0 = q' := funext fun m => by
    fin_cases m
    · change Φ 0 0 2 = q' 0; rw [hΦ00, hw₀_eq]; rfl
    · change Φ 0 0 4 = q' 1; rw [hΦ00, hw₀_eq]; rfl
  -- `Z ε 0 ≡ z₀ (mod ε^{k+1})`
  have hZ_at0 : ∀ d : Fin 5, jetTrunc k (fun ε => Z ε 0 d) = algebraMap ℂ _ (z₀ d) := by
    intro d
    rw [← mgc_jetTrunc_const k, mgc_jetTrunc_eq_iff]
    intro l hl
    have h0v : (0 : ℂ) • v = 0 := zero_smul ℂ v
    have hpow_c : ampTaylorCoeff (fun _ : ℂ => z₀ d) l = if l = 0 then z₀ d else 0 := by
      simpa using mgc_ampTaylorCoeff_const_mul_pow (z₀ d) 0 l
    have hfd0_le : ∀ e : Fin 2,
        fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) l) q (Pi.single e 1) = 0 := fun e => by
      have hev : (fun w => jetCoeff (N + 1) (S.graph i 0 w) l) =ᶠ[𝓝 q] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hq_in) fun w hw => hG0_le i hi_mem w hw l hl
      rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
    fin_cases d
    · have heq : (fun ε => Z ε 0 0) = fun ε => ∑ m ∈ Finset.range (N + 2),
          (jetCoeff (N + 1) (S.graph i 0 q) m -
            q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 0 1)) * ε ^ m :=
        funext fun ε => by
          change ft4GraphLift S.graph ε i ((0 : ℂ) • v) q -
            q 0 * fderiv ℂ (ft4GraphLift S.graph ε i ((0 : ℂ) • v)) q (Pi.single 0 1) = _
          rw [h0v, mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 0]
          unfold ft4GraphLift
          rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
      change ampTaylorCoeff (fun ε => Z ε 0 0) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1), hpow_c]
      simp only [hl.trans hkN, ↓reduceIte, hG0_le i hi_mem q hq_in l hl, hfd0_le 0, z₀]
      simp
    · have heq : (fun ε => Z ε 0 1) = fun ε => ∑ m ∈ Finset.range (N + 2),
          fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 0 1) * ε ^ m :=
        funext fun ε => by
          change fderiv ℂ (ft4GraphLift S.graph ε i ((0 : ℂ) • v)) q (Pi.single 0 1) = _
          rw [h0v]; exact mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 0
      change ampTaylorCoeff (fun ε => Z ε 0 1) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1), hpow_c]
      simp only [hl.trans hkN, ↓reduceIte, hfd0_le 0, z₀]
      simp
    · simp [Z, k5Jet1, q, z₀]
    · have heq : (fun ε => Z ε 0 3) = fun ε => ∑ m ∈ Finset.range (N + 2),
          (-fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i 0 w) m) q (Pi.single 1 1)) * ε ^ m :=
        funext fun ε => by
          change -fderiv ℂ (ft4GraphLift S.graph ε i ((0 : ℂ) • v)) q (Pi.single 1 1) = _
          rw [h0v, mgc_graph_fderiv_lift S hG_ana i (mem_ball_self hrpt) hq_in ε 1, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
      change ampTaylorCoeff (fun ε => Z ε 0 3) l = _
      rw [heq, mgc_ampTaylorCoeff_polySum (N + 1), hpow_c]
      simp only [hl.trans hkN, ↓reduceIte, hfd0_le 1, z₀]
      simp
    · simp [Z, k5Jet1, q, z₀]
  have hder_t_coeff : ∀ (ch : K5Chart) (l : ℕ) (u : K5Dir) (_ : u ∈ ball (0 : K5Dir) r_dir),
      deriv (fun t : ℂ => jetCoeff (N + 1) (S.graph ch (t • v) u) l) 0 =
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x u) l) 0 v := fun ch l u hu => by
    have hda : HasFDerivAt (fun x => jetCoeff (N + 1) (S.graph ch x u) l)
        (fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x u) l) 0) ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p'.1 p'.2) l)
        (f := fun x : MPt => (x, u))
        (hG_ana ch l (0, u) ⟨mem_ball_self hrpt, hu⟩)
        (analyticAt_id.prod analyticAt_const)).differentiableAt.hasFDerivAt
    have hlin : HasDerivAt (fun t : ℂ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    exact (hda.comp_hasDerivAt 0 hlin).deriv
  have hder_t_dir : ∀ (ch : K5Chart) (l : ℕ) (e : Fin 2) (u : K5Dir) (_ : u ∈ ball (0 : K5Dir) r_dir),
      deriv (fun t : ℂ => fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch (t • v) w) l) u (Pi.single e 1)) 0 =
      fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x w) l) 0 v) u (Pi.single e 1) := by
    intro ch l e u hu
    let H : ℂ × K5Dir → ℂ := fun p' => jetCoeff (N + 1) (S.graph ch (p'.1 • v) p'.2) l
    have hH : AnalyticAt ℂ H (0, u) :=
      AnalyticAt.comp (g := fun r' : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch r'.1 r'.2) l)
        (f := fun p' : ℂ × K5Dir => (p'.1 • v, p'.2))
        (by rw [zero_smul]; exact hG_ana ch l (0, u) ⟨mem_ball_self hrpt, hu⟩)
        ((analyticAt_fst.fun_smul analyticAt_const).prod analyticAt_snd)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
    have hon : AnalyticOnNhd ℂ H (ball (0 : ℂ) ρ ×ˢ ball u ρ) := fun p' hp' => by
      rw [ball_prod_same] at hp'; exact hball hp'
    have hsd := (C_6_amp_coeff_spatial_deriv K5Dir (ball u ρ) ρ H isOpen_ball hρ hon).2
      1 1 u (mem_ball_self hρ) (fun _ => Pi.single e 1)
    have hlhs : iteratedFDeriv ℂ 1 (fun w => ampTaylorCoeff (fun t => H (t, w)) 1) u (fun _ => Pi.single e 1) =
        fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x w) l) 0 v) u (Pi.single e 1) := by
      rw [iteratedFDeriv_one_apply]
      have hev : (fun w => ampTaylorCoeff (fun t => H (t, w)) 1) =ᶠ[𝓝 u]
          fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x w) l) 0 v := by
        filter_upwards [isOpen_ball.mem_nhds hu] with w hw
        simpa [ampTaylorCoeff, iteratedDeriv_one, H] using hder_t_coeff ch l w hw
      exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single e 1)) (hev.fderiv_eq (𝕜 := ℂ))
    have hrhs : ampTaylorCoeff (fun t : ℂ => iteratedFDeriv ℂ 1 (fun w => H (t, w)) u (fun _ => Pi.single e 1)) 1 =
        deriv (fun t : ℂ => fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph ch (t • v) w) l) u (Pi.single e 1)) 0 := by
      simp [ampTaylorCoeff, iteratedDeriv_one, iteratedFDeriv_one_apply, H]
    rw [← hlhs, ← hrhs]
    exact hsd.symm
  let Z0_t : P9Pt :=
    ![ft2FlatScalar i v q - q 0 * fderiv ℂ (ft2FlatScalar i v) q (Pi.single 0 1),
      fderiv ℂ (ft2FlatScalar i v) q (Pi.single 0 1),
      0,
      -fderiv ℂ (ft2FlatScalar i v) q (Pi.single 1 1),
      0]
  let δZ_t : P9Pt :=
    ![Dv i q - q 0 * fderiv ℂ (Dv i) q (Pi.single 0 1),
      fderiv ℂ (Dv i) q (Pi.single 0 1),
      0,
      -fderiv ℂ (Dv i) q (Pi.single 1 1),
      0]
  have hZt_jet : ∀ d : Fin 5,
      jetTrunc k (fun ε => deriv (fun t => Z ε t d) 0) =
        algebraMap ℂ _ (Z0_t d) + (δZ_t d) • parameter k ^ k := by
    intro d
    have hder_Z0_flat : ∀ u ∈ ball (0 : K5Dir) r_dir,
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x u) 0) 0 v = ft2FlatScalar i v u := fun u _ => by
      have hev : (fun x => jetCoeff (N + 1) (S.graph i x u) 0) =ᶠ[𝓝 (0 : MPt)] fun x => ft2FlatScalar i x u :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun x hx => hG0_val i x hx u
      have hclm : (fun x => ft2FlatScalar i x u) = ⇑(ft2ScalarCLM i u) :=
        funext fun x => by simp [ft2ScalarCLM, ft2FlatScalar]
      rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]; simp [ft2ScalarCLM, ft2FlatScalar]
    have hder_sum_t : ∀ (f : ℕ → ℂ → ℂ), (∀ l ∈ Finset.range (N + 2), DifferentiableAt ℂ (f l) 0) →
        ∀ ε : ℂ, deriv (fun t => ∑ l ∈ Finset.range (N + 2), f l t * ε ^ l) 0 =
          ∑ l ∈ Finset.range (N + 2), deriv (f l) 0 * ε ^ l := fun f hf ε =>
      (HasDerivAt.fun_sum fun l hl => (hf l hl).hasDerivAt.mul_const (ε ^ l)).deriv
    have hda_G : ∀ l ∈ Finset.range (N + 2),
        DifferentiableAt ℂ (fun t : ℂ => jetCoeff (N + 1) (S.graph i (t • v) q) l) 0 := fun l _ =>
      (AnalyticAt.comp (g := fun r' : MPt × K5Dir => jetCoeff (N + 1) (S.graph i r'.1 r'.2) l)
        (f := fun t : ℂ => (t • v, q))
        (by rw [zero_smul]; exact hG_ana i l (0, q) ⟨mem_ball_self hrpt, hq_in⟩)
        ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)).differentiableAt
    have hda_D : ∀ l ∈ Finset.range (N + 2), ∀ e : Fin 2,
        DifferentiableAt ℂ (fun t : ℂ =>
          fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single e 1)) 0 := fun l _ e =>
      (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
          fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i r'.1 w) l) r'.2 (Pi.single e 1))
        (f := fun t : ℂ => (t • v, q))
        (by rw [zero_smul]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana i l e hq_in)
        ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)).differentiableAt
    have hder_flat_dir : ∀ e : Fin 2,
        fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) 0) 0 v) q (Pi.single e 1) =
          fderiv ℂ (ft2FlatScalar i v) q (Pi.single e 1) := fun e => by
      have hev : (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) 0) 0 v) =ᶠ[𝓝 q]
          ft2FlatScalar i v :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hq_in) fun w hw => hder_Z0_flat w hw
      exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single e 1)) (hev.fderiv_eq (𝕜 := ℂ))
    have hder_low_dir : ∀ l, 1 ≤ l → l < k → ∀ e : Fin 2,
        fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) l) 0 v) q (Pi.single e 1) = 0 :=
      fun l hl1 hlt e => by
        have hev : (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) l) 0 v) =ᶠ[𝓝 q] fun _ => 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hq_in) fun w hw => hDer_low i hi_mem w hw l hl1 hlt
        rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
    fin_cases d
    · have heq : (fun ε => deriv (fun t => Z ε t 0) 0) = fun ε =>
          ∑ l ∈ Finset.range (N + 2),
            (fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x q) l) 0 v -
              q 0 * fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) l) 0 v)
                q (Pi.single 0 1)) * ε ^ l := funext fun ε => by
        have hev : (fun t => Z ε t 0) =ᶠ[𝓝 (0 : ℂ)] fun t =>
            ∑ l ∈ Finset.range (N + 2),
              (jetCoeff (N + 1) (S.graph i (t • v) q) l -
                q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 0 1)) * ε ^ l :=
          ht_nhds.mono fun t ht => by
            change ft4GraphLift S.graph ε i (t • v) q -
              q 0 * fderiv ℂ (ft4GraphLift S.graph ε i (t • v)) q (Pi.single 0 1) = _
            rw [mgc_graph_fderiv_lift S hG_ana i ht hq_in ε 0]
            unfold ft4GraphLift
            rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
        rw [hev.deriv_eq, hder_sum_t (fun l t => jetCoeff (N + 1) (S.graph i (t • v) q) l -
            q 0 * fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 0 1))
          (fun l hl => (hda_G l hl).sub ((hda_D l hl 0).const_mul (q 0))) ε]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [((hda_G l hl).hasDerivAt.fun_sub ((hda_D l hl 0).hasDerivAt.const_mul (q 0))).deriv,
          hder_t_coeff i l q hq_in, hder_t_dir i l 0 q hq_in]
      change jetTrunc k (fun ε => deriv (fun t => Z ε t 0) 0) = _
      rw [heq, mgc_jetTrunc_polySum_twoTerm hk1 hkN _ fun l hl1 hlt => by
        rw [hDer_low i hi_mem q hq_in l hl1 hlt, hder_low_dir l hl1 hlt 0]; ring]
      simp [Z0_t, δZ_t, Dv, hder_Z0_flat q hq_in, hder_flat_dir 0]
    · have heq : (fun ε => deriv (fun t => Z ε t 1) 0) = fun ε =>
          ∑ l ∈ Finset.range (N + 2),
            fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) l) 0 v)
              q (Pi.single 0 1) * ε ^ l := funext fun ε => by
        have hev : (fun t => Z ε t 1) =ᶠ[𝓝 (0 : ℂ)] fun t =>
            ∑ l ∈ Finset.range (N + 2),
              fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 0 1) * ε ^ l :=
          ht_nhds.mono fun t ht => mgc_graph_fderiv_lift S hG_ana i ht hq_in ε 0
        rw [hev.deriv_eq, hder_sum_t (fun l t =>
            fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 0 1))
          (fun l hl => hda_D l hl 0) ε]
        refine Finset.sum_congr rfl fun l _ => by rw [hder_t_dir i l 0 q hq_in]
      change jetTrunc k (fun ε => deriv (fun t => Z ε t 1) 0) = _
      rw [heq, mgc_jetTrunc_polySum_twoTerm hk1 hkN _ fun l hl1 hlt => hder_low_dir l hl1 hlt 0]
      simp [Z0_t, δZ_t, Dv, hder_flat_dir 0]
    · simp [Z, k5Jet1, q, Z0_t, δZ_t, mgc_jetTrunc_zero]
    · have heq : (fun ε => deriv (fun t => Z ε t 3) 0) = fun ε =>
          ∑ l ∈ Finset.range (N + 2),
            (-fderiv ℂ (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x w) l) 0 v)
              q (Pi.single 1 1)) * ε ^ l := funext fun ε => by
        have hev : (fun t => Z ε t 3) =ᶠ[𝓝 (0 : ℂ)] fun t =>
            ∑ l ∈ Finset.range (N + 2),
              (-fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 1 1)) * ε ^ l :=
          ht_nhds.mono fun t ht => by
            change -fderiv ℂ (ft4GraphLift S.graph ε i (t • v)) q (Pi.single 1 1) = _
            rw [mgc_graph_fderiv_lift S hG_ana i ht hq_in ε 1, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
        rw [hev.deriv_eq, hder_sum_t (fun l t =>
            -fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph i (t • v) w) l) q (Pi.single 1 1))
          (fun l hl => (hda_D l hl 1).neg) ε]
        refine Finset.sum_congr rfl fun l hl => by
          rw [(hda_D l hl 1).hasDerivAt.fun_neg.deriv, hder_t_dir i l 1 q hq_in]
      change jetTrunc k (fun ε => deriv (fun t => Z ε t 3) 0) = _
      rw [heq, mgc_jetTrunc_polySum_twoTerm hk1 hkN _ fun l hl1 hlt => by rw [hder_low_dir l hl1 hlt 1, neg_zero] ]
      simp [Z0_t, δZ_t, Dv, hder_flat_dir 1]
    · simp [Z, k5Jet1, q, Z0_t, δZ_t, mgc_jetTrunc_zero]
  -- Compute `jetTrunc k (fun ε => deriv (fun t => Φ ε t d) 0)` via chain rule at `t = 0`
  have htr_ana : AnalyticAt ℂ (k5Transition i j) z₀ := mgc_k5Transition_analyticAt i j hz_k5
  have hZ0_ana : AnalyticAt ℂ (fun ε => Z ε 0) 0 :=
    AnalyticAt.comp (g := fun p' : ℂ × ℂ => Z p'.1 p'.2) (f := fun ε : ℂ => (ε, (0 : ℂ)))
      hZ_ana (analyticAt_id.prod analyticAt_const)
  have hΦt_jet : ∀ d : Fin 5,
      jetTrunc k (fun ε => deriv (fun t => Φ ε t d) 0) =
        algebraMap ℂ _ (fderiv ℂ (fun u => k5Transition i j u d) z₀ Z0_t) +
          (fderiv ℂ (fun u => k5Transition i j u d) z₀ δZ_t) • parameter k ^ k := by
    intro d
    let R_l : ℕ → P9Pt → ℂ := fun l w =>
      jetCoeff (N + 1)
        (∑ n ∈ Finset.range (N + 2),
          algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction (N + 1) (S.logCoeff i j))^[n])
              (fun u => algebraMap ℂ _ (u d)) w) l
    have hR_ana : ∀ l, 1 ≤ l → l ≤ N + 1 → AnalyticAt ℂ (R_l l) w₀ := fun l hl1 hlN => by
      have hcalc := C_5_ideal_calculus 5 k5NormalIdx (S.overlap j i) (hopen j i).1
      have hm := (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).2 l hl1 hlN
      exact ((hcalc.1 _).mp (hcalc.2.1 0 _ (hcalc.2.1 1 _ hm))) w₀ hw_ov
    have hR_fd0 : ∀ l, 1 ≤ l → l ≤ N + 1 → fderiv ℂ (R_l l) w₀ = 0 := fun l hl1 hlN => by
      have hw_sky : w₀ ∈ k5Sky := by rw [hw₀_eq]; exact ⟨rfl, rfl, rfl⟩
      exact (mgc_k5Ideal_zero_and_fderiv (hopen j i).1
        ((mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).2 l hl1 hlN)
        hw_ov hw_sky).2
    have hZt_ana : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => deriv (fun t => Z ε t s) 0) 0 := fun s =>
      mgc_analyticAt_deriv_snd (mgc_analyticAt_apply hZ_ana s)
    have hchain : (fun ε => deriv (fun t => Φ ε t d) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ s : Fin 5,
          fderiv ℂ (fun u => ft4PolyTransition S.point ε i j u d) (Z ε 0) (Pi.single s 1) *
            deriv (fun t => Z ε t s) 0 := by
      have hZ_t_diff : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun t => Z ε t) 0 :=
        ((continuous_id.prodMk continuous_const).continuousAt.eventually hZ_ana.eventually_analyticAt).mono
          fun ε hε => (AnalyticAt.comp (g := fun p' : ℂ × ℂ => Z p'.1 p'.2)
            (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hpt_diff : ∀ᶠ ε in 𝓝 (0 : ℂ),
          DifferentiableAt ℂ (fun u => ft4PolyTransition S.point ε i j u d) (Z ε 0) :=
        ((continuousAt_id.prodMk hZ0_ana.continuousAt).eventually
          (hZ00.symm ▸ hpt_ana d).eventually_analyticAt).mono
          fun ε hε => (AnalyticAt.comp
            (g := fun u : ℂ × P9Pt => ft4PolyTransition S.point u.1 i j u.2 d)
            (f := fun u : P9Pt => (ε, u)) hε (analyticAt_const.prod analyticAt_id)).differentiableAt
      filter_upwards [hZ_t_diff, hpt_diff] with ε hZd hPd
      change deriv ((fun u => ft4PolyTransition S.point ε i j u d) ∘ fun t => Z ε t) 0 = _
      rw [(hPd.hasFDerivAt.comp_hasDerivAt 0 hZd.hasDerivAt).deriv]
      have hdecomp : deriv (fun t => Z ε t) 0 =
          ∑ s : Fin 5, deriv (fun t => Z ε t s) 0 • (Pi.single s (1 : ℂ) : P9Pt) := by
        funext s'
        have hproj := ((ContinuousLinearMap.proj (R := ℂ) s' : P9Pt →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0
          hZd.hasDerivAt).deriv
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hproj.symm
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hpd_jet : ∀ s : Fin 5,
        AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => ft4PolyTransition S.point ε i j u d)
          (Z ε 0) (Pi.single s 1)) 0 ∧
        jetTrunc k (fun ε => fderiv ℂ (fun u => ft4PolyTransition S.point ε i j u d)
          (Z ε 0) (Pi.single s 1)) =
          algebraMap ℂ _ (fderiv ℂ (fun u => k5Transition i j u d) z₀ (Pi.single s 1)) := by
      intro s
      have hpd_ana_2 : AnalyticAt ℂ (fun p' : ℂ × P9Pt =>
          fderiv ℂ (fun u => ft4PolyTransition S.point p'.1 i j u d) p'.2 (Pi.single s 1)) (0, z₀) := by
        have h1 : AnalyticAt ℂ (fun p' : ℂ × P9Pt =>
            fderiv ℂ (fun q'' : ℂ × P9Pt => ft4PolyTransition S.point q''.1 i j q''.2 d) p'
              ((0 : ℂ), Pi.single s (1 : ℂ))) (0, z₀) :=
          ((ContinuousLinearMap.apply ℂ ℂ (((0 : ℂ), Pi.single s (1 : ℂ)) : ℂ × P9Pt)).analyticAt _).comp
            (f := fderiv ℂ (fun q'' : ℂ × P9Pt => ft4PolyTransition S.point q''.1 i j q''.2 d))
            (hpt_ana d).fderiv
        refine h1.congr ?_
        filter_upwards [(hpt_ana d).eventually_analyticAt] with p' hp'
        have hcomp := hp'.differentiableAt.hasFDerivAt.comp p'.2
          ((hasFDerivAt_const (𝕜 := ℂ) p'.1 p'.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p'.2))
        have heq := congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single s 1)) hcomp.fderiv
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          _root_.zero_apply] using heq.symm
      refine ⟨AnalyticAt.comp
        (g := fun p' : ℂ × P9Pt => fderiv ℂ (fun u => ft4PolyTransition S.point p'.1 i j u d)
          p'.2 (Pi.single s 1))
        (f := fun ε : ℂ => (ε, Z ε 0))
        (by rw [hZ00]; exact hpd_ana_2) (analyticAt_id.prod hZ0_ana), ?_⟩
      have hZ_const : jetTruncVec k (fun ε => Z ε 0) = jetTruncVec k (fun _ => z₀) :=
        funext fun s' => (hZ_at0 s').trans (mgc_jetTrunc_const k (z₀ s')).symm
      rw [C_6_jet_multivariate_comp_inner (Fin 5) k
        (fun p' : ℂ × P9Pt => fderiv ℂ (fun u => ft4PolyTransition S.point p'.1 i j u d) p'.2 (Pi.single s 1))
        (fun ε => Z ε 0) (fun _ => z₀)
        hZ0_ana analyticAt_const (by rw [hZ00]; exact hpd_ana_2) hZ_const]
      have hev_z0 : ∀ ε : ℂ,
          fderiv ℂ (fun u => ft4PolyTransition S.point ε i j u d) z₀ (Pi.single s 1) =
            fderiv ℂ (fun u => k5Transition i j u d) z₀ (Pi.single s 1) := by
        intro ε
        have hev_u : (fun u => ft4PolyTransition S.point ε i j u d) =ᶠ[𝓝 z₀]
            fun u => k5Transition i j u d +
              ∑ l ∈ Finset.Ico 1 (N + 2), R_l l (k5Transition i j u) * ε ^ l := by
          filter_upwards [(hopen i j).1.mem_nhds hz_ov] with u hu
          change jetLift (N + 1) (S.point i j u d) ε = _
          rw [hind i j hInd_pair u hu d, mgc_jetLift_eq_sum (N + 1), mgc_sum_range_split_one]
          have h0c : jetCoeff (N + 1) (generationPointFromLog (N + 1) (S.logCoeff i j) i j u d) 0 =
              k5Transition i j u d := by
            rw [mgc_jetCoeff_zero_eq_residue]
            exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).1
              (k5Transition i j u)
          rw [h0c, pow_zero, mul_one]; rfl
        rw [hev_u.fderiv_eq (𝕜 := ℂ)]
        have hda0 := (mgc_analyticAt_apply htr_ana d).differentiableAt.hasFDerivAt
        have hda_sum : HasFDerivAt
            (fun u => ∑ l ∈ Finset.Ico 1 (N + 2), R_l l (k5Transition i j u) * ε ^ l)
            (0 : P9Pt →L[ℂ] ℂ) z₀ := by
          have hterm : ∀ l ∈ Finset.Ico 1 (N + 2),
              HasFDerivAt (fun u => R_l l (k5Transition i j u) * ε ^ l)
                (0 : P9Pt →L[ℂ] ℂ) z₀ := fun l hl => by
            have hl1 := (Finset.mem_Ico.mp hl).1
            have hlN := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2
            have hRda := (hR_ana l hl1 hlN).differentiableAt.hasFDerivAt
            rw [hR_fd0 l hl1 hlN] at hRda
            have hc := (hRda.comp z₀ htr_ana.differentiableAt.hasFDerivAt).const_mul (ε ^ l)
            have h0 : (ε ^ l) • ((0 : P9Pt →L[ℂ] ℂ).comp (fderiv ℂ (k5Transition i j) z₀)) = 0 := by
              ext w'; simp
            rw [h0] at hc
            exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => mul_comm _ _)
          have hs := HasFDerivAt.fun_sum hterm
          have h0 : (∑ _l ∈ Finset.Ico 1 (N + 2), (0 : P9Pt →L[ℂ] ℂ)) = 0 := Finset.sum_const_zero
          rwa [h0] at hs
        have hsum_add := hda0.fun_add hda_sum
        rw [add_zero] at hsum_add
        rw [hsum_add.fderiv]
      simp_rw [hev_z0]
      exact mgc_jetTrunc_const k _
    rw [mgc_jetTrunc_congr k hchain,
      mgc_jetTrunc_sum k Finset.univ _ fun s _ => (hpd_jet s).1.fun_mul (hZt_ana s)]
    have hsum_split : (∑ s : Fin 5, jetTrunc k (fun ε =>
          fderiv ℂ (fun u => ft4PolyTransition S.point ε i j u d) (Z ε 0) (Pi.single s 1) *
            deriv (fun t => Z ε t s) 0)) =
        algebraMap ℂ _ (∑ s : Fin 5,
          fderiv ℂ (fun u => k5Transition i j u d) z₀ (Pi.single s 1) * Z0_t s) +
        (∑ s : Fin 5,
          fderiv ℂ (fun u => k5Transition i j u d) z₀ (Pi.single s 1) * δZ_t s) • parameter k ^ k := by
      rw [map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mgc_jetTrunc_mul k (hpd_jet s).1 (hZt_ana s), (hpd_jet s).2, hZt_jet s,
        mul_add, ← map_mul, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
    rw [hsum_split]
    have hlin_eval : ∀ (u : P9Pt),
        (∑ s : Fin 5, fderiv ℂ (fun w => k5Transition i j w d) z₀ (Pi.single s 1) * u s) =
          fderiv ℂ (fun w => k5Transition i j w d) z₀ u := fun u => by
      have hu : u = ∑ s : Fin 5, u s • (Pi.single s (1 : ℂ) : P9Pt) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin_eval Z0_t, hlin_eval δZ_t]
  -- Compute RHS `deriv_t|_{0}` paired with `k5Alpha w₀` (i.e. `v 0 + q' 0 * v 1`)
  let Rhs : ℂ → ℂ → ℂ := fun ε t =>
    k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 0 +
      q' 0 * k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 1
  have hRhs_eq : ∀ ε t, Rhs ε t =
      ft4GraphLift S.graph ε j (t • v) (Ψ ε t) +
        (q' 0 - Ψ ε t 0) * fderiv ℂ (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) (Pi.single 0 1) :=
    fun ε t => by simp [Rhs, k5Jet1]; ring
  let B : ℕ → ℂ → ℂ → ℂ := fun l ε t =>
    jetCoeff (N + 1) (S.graph j (t • v) (Ψ ε t)) l +
      (q' 0 - Ψ ε t 0) *
        fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) l) (Ψ ε t) (Pi.single 0 1)
  have hB_ana : ∀ l, AnalyticAt ℂ (fun p' : ℂ × ℂ => B l p'.1 p'.2) (0, 0) := fun l => by
    have htvΨ : AnalyticAt ℂ (fun p' : ℂ × ℂ => (p'.2 • v, Ψ p'.1 p'.2)) (0, 0) :=
      (analyticAt_snd.fun_smul analyticAt_const).prod hΨ_ana
    have h1 := AnalyticAt.comp (g := fun r' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j r'.1 r'.2) l)
      (f := fun p' : ℂ × ℂ => (p'.2 • v, Ψ p'.1 p'.2))
      (by rw [zero_smul, hΨ00]; exact hG_ana j l (0, q') ⟨mem_ball_self hrpt, hq'_in⟩) htvΨ
    have h2 := AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
        fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j r'.1 w) l) r'.2 (Pi.single 0 1))
      (f := fun p' : ℂ × ℂ => (p'.2 • v, Ψ p'.1 p'.2))
      (by rw [zero_smul, hΨ00]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hq'_in) htvΨ
    exact h1.fun_add ((analyticAt_const.fun_sub (mgc_analyticAt_apply hΨ_ana 0)).fun_mul h2)
  have hRhs_dom : ∀ᶠ p' : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      p'.2 • v ∈ ball (0 : MPt) r_pt ∧ Ψ p'.1 p'.2 ∈ ball (0 : K5Dir) r_dir :=
    ((continuousAt_snd.smul continuousAt_const).eventually
      (isOpen_ball.mem_nhds (by show (0 : ℂ) • v ∈ ball (0 : MPt) r_pt; rw [zero_smul]; exact mem_ball_self hrpt))).and
      (hΨ_ana.continuousAt.eventually
        (isOpen_ball.mem_nhds (by change Ψ 0 0 ∈ ball (0 : K5Dir) r_dir; rw [hΨ00]; exact hq'_in)))
  obtain ⟨ρ_p, hρ_p, hball_p⟩ := Metric.mem_nhds_iff.mp hRhs_dom
  have hRhs_sum_on : ∀ ε ∈ ball (0 : ℂ) ρ_p, ∀ t ∈ ball (0 : ℂ) ρ_p,
      Rhs ε t = ∑ l ∈ Finset.range (N + 2), B l ε t * ε ^ l := fun ε hε t ht => by
    have hp' := hball_p (show (ε, t) ∈ ball ((0 : ℂ), (0 : ℂ)) ρ_p by
      rw [← ball_prod_same]; exact ⟨hε, ht⟩)
    rw [hRhs_eq, mgc_graph_fderiv_lift S hG_ana j hp'.1 hp'.2 ε 0]
    unfold ft4GraphLift
    rw [mgc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by dsimp only [B]; ring
  have hRhs_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ => Rhs p'.1 p'.2) (0, 0) := by
    refine AnalyticAt.congr (Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
      (hB_ana l).fun_mul (analyticAt_fst.pow l)) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p)] with p' hp'
    rw [← ball_prod_same] at hp'
    exact (hRhs_sum_on p'.1 hp'.1 p'.2 hp'.2).symm
  have hBt_ana : ∀ l, AnalyticAt ℂ (fun ε => deriv (fun t => B l ε t) 0) 0 := fun l =>
    mgc_analyticAt_deriv_snd (hB_ana l)
  have hΨ_at0 : ∀ m : Fin 2, jetTrunc k (fun ε => Ψ ε 0 m) = algebraMap ℂ _ (q' m) := by
    have hΦ_at0 : ∀ d : Fin 5, jetTrunc k (fun ε => Φ ε 0 d) = algebraMap ℂ _ (w₀ d) := by
      intro d
      have hZ_const : jetTruncVec k (fun ε => Z ε 0) = jetTruncVec k (fun _ => z₀) :=
        funext fun s' => (hZ_at0 s').trans (mgc_jetTrunc_const k (z₀ s')).symm
      change jetTrunc k (fun ε => ft4PolyTransition S.point ε i j (Z ε 0) d) = _
      rw [C_6_jet_multivariate_comp_inner (Fin 5) k
        (fun p' : ℂ × P9Pt => ft4PolyTransition S.point p'.1 i j p'.2 d)
        (fun ε => Z ε 0) (fun _ => z₀)
        hZ0_ana analyticAt_const (by rw [hZ00]; exact hpt_ana d) hZ_const]
      have heq_const : (fun ε => ft4PolyTransition S.point ε i j z₀ d) = fun _ => w₀ d :=
        funext fun ε => by
          change jetLift (N + 1) (S.point i j z₀ d) ε = k5Transition i j z₀ d
          rw [hind i j hInd_pair z₀ hz_ov d, mgc_jetLift_eq_sum (N + 1), mgc_sum_range_split_one]
          have h0c : jetCoeff (N + 1) (generationPointFromLog (N + 1) (S.logCoeff i j) i j z₀ d) 0 = w₀ d := by
            rw [mgc_jetCoeff_zero_eq_residue]
            exact (mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).1 w₀
          have hhi : ∑ l ∈ Finset.Ico 1 (N + 2),
              jetCoeff (N + 1) (generationPointFromLog (N + 1) (S.logCoeff i j) i j z₀ d) l * ε ^ l = 0 :=
            Finset.sum_eq_zero fun l hl => by
              have hw_sky : w₀ ∈ k5Sky := by rw [hw₀_eq]; exact ⟨rfl, rfl, rfl⟩
              have hlc : jetCoeff (N + 1) (generationPointFromLog (N + 1) (S.logCoeff i j) i j z₀ d) l = 0 :=
                (mgc_k5Ideal_zero_and_fderiv (hopen j i).1
                  ((mgc_pointFromLog_target_ideal (N + 1) (hopen j i).1 (S.logCoeff i j) (hCG i j) d).2
                    l (Finset.mem_Ico.mp hl).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2))
                  hw_ov hw_sky).1
              rw [hlc, zero_mul]
          rw [h0c, hhi, pow_zero, mul_one, add_zero]
      rw [heq_const, mgc_jetTrunc_const]
    intro m; fin_cases m
    · change jetTrunc k (fun ε => Φ ε 0 2) = algebraMap ℂ _ (q' 0)
      rw [hΦ_at0 2, hw₀_eq]; rfl
    · change jetTrunc k (fun ε => Φ ε 0 4) = algebraMap ℂ _ (q' 1)
      rw [hΦ_at0 4, hw₀_eq]; rfl
  have hRhs_der_ev : (fun ε => deriv (fun t => Rhs ε t) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ l ∈ Finset.range (N + 2), deriv (fun t => B l ε t) 0 * ε ^ l := by
    have hB_t_diff : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ l ∈ Finset.range (N + 2), DifferentiableAt ℂ (fun t => B l ε t) 0 := by
      rw [Filter.eventually_all_finset]
      intro l _
      exact ((continuous_id.prodMk continuous_const).continuousAt.eventually (hB_ana l).eventually_analyticAt).mono
        fun ε hε => (AnalyticAt.comp (g := fun p' : ℂ × ℂ => B l p'.1 p'.2)
          (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)).differentiableAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p), hB_t_diff] with ε hε hBd
    have hev_t : (fun t => Rhs ε t) =ᶠ[𝓝 (0 : ℂ)] fun t => ∑ l ∈ Finset.range (N + 2), B l ε t * ε ^ l :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ_p)) fun t ht => hRhs_sum_on ε hε t ht
    rw [hev_t.deriv_eq]
    exact (HasDerivAt.fun_sum fun l hl => (hBd l hl).hasDerivAt.mul_const (ε ^ l)).deriv
  have hΨ_t_diff : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun t => Ψ ε t) 0 :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hΨ_ana.eventually_analyticAt).mono
      fun ε hε => (AnalyticAt.comp (g := fun p' : ℂ × ℂ => Ψ p'.1 p'.2)
        (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hRhs_jt : jetTrunc k (fun ε => deriv (fun t => Rhs ε t) 0) =
      algebraMap ℂ _ (ft2FlatScalar j v q') + (Dv j q') • parameter k ^ k := by
    rw [mgc_jetTrunc_congr k hRhs_der_ev,
      mgc_jetTrunc_sum k (Finset.range (N + 2)) _ fun l _ => (hBt_ana l).fun_mul (mgc_analyticAt_id_pow l),
      mgc_sum_range_split_one]
    -- `l = 0` term: `deriv_t|_{0} (B 0 ε t) = ft2FlatScalar j v (Ψ ε 0) + (q' 0 - Ψ ε 0 0) * ∂_0(...)`
    have h0_term : jetTrunc k (fun ε => deriv (fun t => B 0 ε t) 0 * ε ^ 0) =
        algebraMap ℂ _ (ft2FlatScalar j v q') := by
      simp only [pow_zero, mul_one]
      let g0 : K5Dir → ℂ := fun u =>
        ft2FlatScalar j v u + (q' 0 - u 0) * fderiv ℂ (ft2FlatScalar j v) u (Pi.single 0 1)
      have hg0_ana : AnalyticAt ℂ g0 q' := by
        have hp0 : AnalyticAt ℂ (fun u : K5Dir => u 0) q' := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ).analyticAt q'
        have hp1 : AnalyticAt ℂ (fun u : K5Dir => u 1) q' := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ).analyticAt q'
        have hfl : AnalyticAt ℂ (ft2FlatScalar j v) q' :=
          ((analyticAt_const.fun_add (hp0.fun_mul analyticAt_const)).fun_add
            (hp1.fun_mul analyticAt_const)).fun_add ((hp0.fun_mul hp1).fun_mul analyticAt_const)
        have hfd : AnalyticAt ℂ (fun u => fderiv ℂ (ft2FlatScalar j v) u (Pi.single 0 1)) q' :=
          ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir)).analyticAt _).comp
            (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir))
            (f := fderiv ℂ (ft2FlatScalar j v)) hfl.fderiv
        exact hfl.fun_add ((analyticAt_const.fun_sub hp0).fun_mul hfd)
      have hB0_der_ev : (fun ε => deriv (fun t => B 0 ε t) 0) =ᶠ[𝓝 (0 : ℂ)] fun ε => g0 (Ψ ε 0) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p), hΨ_t_diff] with ε hε hΨd
        have hB0_t : (fun t => B 0 ε t) =ᶠ[𝓝 (0 : ℂ)] fun t => t * g0 (Ψ ε t) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p)] with t ht
          have hp' := hball_p (show (ε, t) ∈ ball ((0 : ℂ), (0 : ℂ)) ρ_p by
            rw [← ball_prod_same]; exact ⟨hε, ht⟩)
          have hfl_smul : ∀ u, ft2FlatScalar j (t • v) u = t * ft2FlatScalar j v u := fun u => by
            simp [ft2FlatScalar]; ring
          have hfd_smul : fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) 0) (Ψ ε t) (Pi.single 0 1) =
              t * fderiv ℂ (ft2FlatScalar j v) (Ψ ε t) (Pi.single 0 1) := by
            have hev_w : (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) 0) = fun w => t * ft2FlatScalar j v w :=
              funext fun w => (hG0_val j (t • v) hp'.1 w).trans (hfl_smul w)
            rw [hev_w]
            have hda : HasFDerivAt (fun w => t * ft2FlatScalar j v w)
                (t • fderiv ℂ (ft2FlatScalar j v) (Ψ ε t)) (Ψ ε t) := by
              have hd : DifferentiableAt ℂ (ft2FlatScalar j v) (Ψ ε t) := by
                have hp0 : AnalyticAt ℂ (fun u : K5Dir => u 0) (Ψ ε t) :=
                  (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ).analyticAt _
                have hp1 : AnalyticAt ℂ (fun u : K5Dir => u 1) (Ψ ε t) :=
                  (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ).analyticAt _
                exact (((analyticAt_const.fun_add (hp0.fun_mul analyticAt_const)).fun_add
                  (hp1.fun_mul analyticAt_const)).fun_add ((hp0.fun_mul hp1).fun_mul analyticAt_const)).differentiableAt
              exact hd.hasFDerivAt.const_mul t
            rw [hda.fderiv]; rfl
          dsimp only [B, g0]
          rw [hG0_val j (t • v) hp'.1 (Ψ ε t), hfl_smul, hfd_smul]; ring
        have hg0_diff : DifferentiableAt ℂ (fun t => g0 (Ψ ε t)) 0 := by
          have hg0_u : AnalyticAt ℂ g0 (Ψ ε 0) := by
            have hp0 : AnalyticAt ℂ (fun u : K5Dir => u 0) (Ψ ε 0) :=
              (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ).analyticAt _
            have hp1 : AnalyticAt ℂ (fun u : K5Dir => u 1) (Ψ ε 0) :=
              (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ).analyticAt _
            have hfl : AnalyticAt ℂ (ft2FlatScalar j v) (Ψ ε 0) :=
              ((analyticAt_const.fun_add (hp0.fun_mul analyticAt_const)).fun_add
                (hp1.fun_mul analyticAt_const)).fun_add ((hp0.fun_mul hp1).fun_mul analyticAt_const)
            have hfd : AnalyticAt ℂ (fun u => fderiv ℂ (ft2FlatScalar j v) u (Pi.single 0 1)) (Ψ ε 0) :=
              ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir)).analyticAt _).comp
                (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir))
                (f := fderiv ℂ (ft2FlatScalar j v)) hfl.fderiv
            exact hfl.fun_add ((analyticAt_const.fun_sub hp0).fun_mul hfd)
          exact hg0_u.differentiableAt.comp 0 hΨd
        rw [hB0_t.deriv_eq]
        have hm := (hasDerivAt_id (0 : ℂ)).fun_mul hg0_diff.hasDerivAt
        simpa using hm.deriv
      rw [mgc_jetTrunc_congr k hB0_der_ev]
      have hΨ0_ana : AnalyticAt ℂ (fun ε => Ψ ε 0) 0 :=
        AnalyticAt.comp (g := fun p' : ℂ × ℂ => Ψ p'.1 p'.2) (f := fun ε : ℂ => (ε, (0 : ℂ)))
          hΨ_ana (analyticAt_id.prod analyticAt_const)
      have hΨ_const : jetTruncVec k (fun ε => Ψ ε 0) = jetTruncVec k (fun _ => q') :=
        funext fun m => (hΨ_at0 m).trans (mgc_jetTrunc_const k (q' m)).symm
      rw [C_6_jet_multivariate_comp_inner (Fin 2) k (fun p' => g0 p'.2) (fun ε => Ψ ε 0) (fun _ => q')
        hΨ0_ana analyticAt_const (AnalyticAt.comp (g := g0) (f := Prod.snd) (hΨ00.symm ▸ hg0_ana) analyticAt_snd)
        hΨ_const]
      change jetTrunc k (fun _ => g0 q') = _
      rw [mgc_jetTrunc_const]
      simp [g0]
    -- `1 ≤ l ≤ N + 1`: only `l = k` contributes `(Dv j q') • parameter k ^ k`!
    have hhi_sum : ∑ l ∈ Finset.Ico 1 (N + 2),
        jetTrunc k (fun ε => deriv (fun t => B l ε t) 0 * ε ^ l) = (Dv j q') • parameter k ^ k := by
      rw [Finset.sum_eq_single k]
      · have hmul_c : (fun ε => deriv (fun t => B k ε t) 0 * ε ^ k) =
            fun ε => ε ^ k * deriv (fun t => B k ε t) 0 := funext fun _ => mul_comm _ _
        rw [hmul_c, mgc_jetTrunc_pow_mul_top hk1 (hBt_ana k)]
        -- Evaluate `deriv (fun t => B k 0 t) 0 = Dv j q'`!
        have hBk0 : deriv (fun t => B k 0 t) 0 = Dv j q' := by
          have hΨ0t_ana : AnalyticAt ℂ (fun t : ℂ => Ψ 0 t) 0 :=
            AnalyticAt.comp (g := fun p' : ℂ × ℂ => Ψ p'.1 p'.2) (f := fun t : ℂ => ((0 : ℂ), t))
              hΨ_ana (analyticAt_const.prod analyticAt_id)
          have hΨ0d : DifferentiableAt ℂ (fun t => Ψ 0 t) 0 := hΨ0t_ana.differentiableAt
          have hH1 : deriv (fun t => jetCoeff (N + 1) (S.graph j (t • v) (Ψ 0 t)) k) 0 = Dv j q' :=
            mgc_deriv_vanishing_slice (hG_ana j k (0, q') ⟨mem_ball_self hrpt, hq'_in⟩) hΨ0d hΨ00
              (Filter.eventually_of_mem (isOpen_ball.mem_nhds hq'_in) fun u hu => hG0_le j (Or.inl rfl) u hu k le_rfl)
          have hD0_0 : fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) k) q' (Pi.single 0 1) = 0 := by
            have hev : (fun w => jetCoeff (N + 1) (S.graph j 0 w) k) =ᶠ[𝓝 q'] fun _ => 0 :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hq'_in) fun w hw => hG0_le j (Or.inl rfl) w hw k le_rfl
            rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
          have hD1_diff : DifferentiableAt ℂ (fun t =>
              jetCoeff (N + 1) (S.graph j (t • v) (Ψ 0 t)) k) 0 :=
            (AnalyticAt.comp (g := fun r' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j r'.1 r'.2) k)
              (f := fun t : ℂ => (t • v, Ψ 0 t))
              (by rw [zero_smul, hΨ00]; exact hG_ana j k (0, q') ⟨mem_ball_self hrpt, hq'_in⟩)
              ((analyticAt_id.fun_smul analyticAt_const).prod hΨ0t_ana)).differentiableAt
          have hD2_diff : DifferentiableAt ℂ (fun t =>
              fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) k) (Ψ 0 t) (Pi.single 0 1)) 0 :=
            (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
                fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j r'.1 w) k) r'.2 (Pi.single 0 1))
              (f := fun t : ℂ => (t • v, Ψ 0 t))
              (by rw [zero_smul, hΨ00]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j k 0 hq'_in)
              ((analyticAt_id.fun_smul analyticAt_const).prod hΨ0t_ana)).differentiableAt
          have hq_diff : DifferentiableAt ℂ (fun t => q' 0 - Ψ 0 t 0) 0 :=
            (differentiableAt_const _).sub ((differentiableAt_pi.mp hΨ0d) 0)
          have hprod0 : deriv (fun t => (q' 0 - Ψ 0 t 0) *
              fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) k) (Ψ 0 t) (Pi.single 0 1)) 0 = 0 := by
            rw [(hq_diff.hasDerivAt.fun_mul hD2_diff.hasDerivAt).deriv]
            have hz0 : (0 : ℂ) • v = 0 := zero_smul ℂ v
            rw [hΨ00, hz0, sub_self, hD0_0]; ring
          have hadd := (hD1_diff.hasDerivAt.fun_add (hq_diff.fun_mul hD2_diff).hasDerivAt).deriv
          dsimp only [B]
          rw [hadd, hH1, hprod0, add_zero]
        rw [hBk0]
      · intro l hl hlk
        have hl1 := (Finset.mem_Ico.mp hl).1
        by_cases hlt : l < k
        · -- `1 ≤ l < k`: `deriv (fun t => B l ε t) 0 = 0` for all small `ε`!
          have hBl0 : (fun ε => deriv (fun t => B l ε t) 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p), hΨ_t_diff] with ε hε hΨd
            have hΨε_in : Ψ ε 0 ∈ ball (0 : K5Dir) r_dir :=
              (hball_p (show (ε, (0 : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) ρ_p by
                rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hρ_p⟩)).2
            have hD1_eq : deriv (fun t => jetCoeff (N + 1) (S.graph j (t • v) (Ψ ε t)) l) 0 = 0 := by
              rw [mgc_deriv_vanishing_slice (hG_ana j l (0, Ψ ε 0) ⟨mem_ball_self hrpt, hΨε_in⟩) hΨd rfl
                (Filter.eventually_of_mem (isOpen_ball.mem_nhds hΨε_in) fun u hu => hG0_le j (Or.inl rfl) u hu l hlt.le)]
              exact hDer_low j (Or.inl rfl) (Ψ ε 0) hΨε_in l hl1 hlt
            have hD0_zero : ∀ u ∈ ball (0 : K5Dir) r_dir,
                fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j 0 w) l) u (Pi.single 0 1) = 0 := fun u hu => by
              have hev : (fun w => jetCoeff (N + 1) (S.graph j 0 w) l) =ᶠ[𝓝 u] fun _ => 0 :=
                Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun w hw => hG0_le j (Or.inl rfl) w hw l hlt.le
              rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
            have hD2_eq : deriv (fun t =>
                fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) l) (Ψ ε t) (Pi.single 0 1)) 0 = 0 := by
              rw [mgc_deriv_vanishing_slice (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hΨε_in) hΨd rfl
                (Filter.eventually_of_mem (isOpen_ball.mem_nhds hΨε_in) fun u hu => hD0_zero u hu)]
              have hlin_t : HasDerivAt (fun t : ℂ => t • v) v 0 := by
                simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
              have hda_x : HasFDerivAt (fun x => fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j x w) l)
                  (Ψ ε 0) (Pi.single 0 1))
                  (fderiv ℂ (fun x => fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j x w) l)
                    (Ψ ε 0) (Pi.single 0 1)) 0) ((0 : ℂ) • v) := by
                rw [zero_smul]
                exact (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
                    fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j r'.1 w) l) r'.2 (Pi.single 0 1))
                  (f := fun x : MPt => (x, Ψ ε 0))
                  (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hΨε_in)
                  (analyticAt_id.prod analyticAt_const)).differentiableAt.hasFDerivAt
              rw [← (hda_x.comp_hasDerivAt 0 hlin_t).deriv]
              dsimp only [Function.comp_def]
              rw [hder_t_dir j l 0 (Ψ ε 0) hΨε_in]
              have hev : (fun w => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph j x w) l) 0 v) =ᶠ[𝓝 (Ψ ε 0)]
                  fun _ => 0 :=
                Filter.eventually_of_mem (isOpen_ball.mem_nhds hΨε_in) fun w hw => hDer_low j (Or.inl rfl) w hw l hl1 hlt
              rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]; rfl
            have h0v : (0 : ℂ) • v = 0 := zero_smul ℂ v
            have hD1_diff : DifferentiableAt ℂ (fun t => jetCoeff (N + 1) (S.graph j (t • v) (Ψ ε t)) l) 0 := by
              have hg : DifferentiableAt ℂ (fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j p'.1 p'.2) l)
                  ((0 : ℂ) • v, Ψ ε 0) := by
                rw [h0v]; exact (hG_ana j l (0, Ψ ε 0) ⟨mem_ball_self hrpt, hΨε_in⟩).differentiableAt
              exact hg.comp (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const v).differentiableAt.prodMk hΨd)
            have hD2_diff : DifferentiableAt ℂ (fun t =>
                fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) l) (Ψ ε t) (Pi.single 0 1)) 0 := by
              have hg : DifferentiableAt ℂ (fun p' : MPt × K5Dir =>
                  fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j p'.1 w) l) p'.2 (Pi.single 0 1))
                  ((0 : ℂ) • v, Ψ ε 0) := by
                rw [h0v]; exact (mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hΨε_in).differentiableAt
              exact hg.comp (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const v).differentiableAt.prodMk hΨd)
            have hq_diff : DifferentiableAt ℂ (fun t => q' 0 - Ψ ε t 0) 0 :=
              (differentiableAt_const _).sub ((differentiableAt_pi.mp hΨd) 0)
            have hprod0 : deriv (fun t => (q' 0 - Ψ ε t 0) *
                fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j (t • v) w) l) (Ψ ε t) (Pi.single 0 1)) 0 = 0 := by
              rw [(hq_diff.hasDerivAt.fun_mul hD2_diff.hasDerivAt).deriv, hD2_eq]
              have hz0 : (0 : ℂ) • v = 0 := zero_smul ℂ v
              rw [hz0, hD0_zero (Ψ ε 0) hΨε_in]; ring
            dsimp only [B]
            rw [(hD1_diff.hasDerivAt.fun_add (hq_diff.fun_mul hD2_diff).hasDerivAt).deriv, hD1_eq, hprod0, add_zero]
          have hmul0 : (fun ε => deriv (fun t => B l ε t) 0 * ε ^ l) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
            hBl0.mono fun ε hε => by dsimp only at hε ⊢; rw [hε, zero_mul]
          rw [mgc_jetTrunc_congr k hmul0, mgc_jetTrunc_zero]
        · -- `l > k`: `jetTrunc k (ε ^ l) = 0`
          have hgt : k < l := by omega
          rw [mgc_jetTrunc_mul k (hBt_ana l) (mgc_analyticAt_id_pow l), mgc_jetTrunc_pow k l]
          have hp0 : parameter k ^ l = 0 := by
            have hs : k + 1 + (l - (k + 1)) = l := by omega
            rw [← hs, pow_add, parameter_pow_succ, zero_mul]
          rw [hp0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hk1, by omega⟩) hnot
    rw [h0_term, hhi_sum]
  -- Now equate `deriv_t|_{0} (ampTaylorCoeff (Φ · t 0 + q' 0 * Φ · t 1) k)` with `deriv_t|_{0} (ampTaylorCoeff (Rhs · t) k)`!
  have hK1_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ =>
      k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 1) (0, 0) := by
    have htvΨ : AnalyticAt ℂ (fun p' : ℂ × ℂ => (p'.2 • v, Ψ p'.1 p'.2)) (0, 0) :=
      (analyticAt_snd.fun_smul analyticAt_const).prod hΨ_ana
    refine AnalyticAt.congr (Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
      (AnalyticAt.comp (g := fun r' : MPt × K5Dir =>
          fderiv ℂ (fun w => jetCoeff (N + 1) (S.graph j r'.1 w) l) r'.2 (Pi.single 0 1))
        (f := fun p' : ℂ × ℂ => (p'.2 • v, Ψ p'.1 p'.2))
        (by rw [zero_smul, hΨ00]; exact mgc_graph_dir_deriv_analyticAt S hrpt hG_ana j l 0 hq'_in) htvΨ).fun_mul
        (analyticAt_fst.pow l)) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_p)] with p' hp'
    have hdom := hball_p hp'
    exact (mgc_graph_fderiv_lift S hG_ana j hdom.1 hdom.2 p'.1 0).symm
  have hK0_ana : AnalyticAt ℂ (fun p' : ℂ × ℂ =>
      k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 0) (0, 0) :=
    (hRhs_ana.fun_sub (analyticAt_const.fun_mul hK1_ana)).congr
      (Filter.Eventually.of_forall fun p' => by dsimp only [Rhs]; ring)
  have hlaw_t : (fun t => ampTaylorCoeff (fun ε => Φ ε t 0 + q' 0 * Φ ε t 1) k) =ᶠ[𝓝 (0 : ℂ)]
      fun t => ampTaylorCoeff (fun ε => Rhs ε t) k := by
    have hΦ_t : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun p' : ℂ × ℂ => Φ p'.1 p'.2) (0, t) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : ℂ))).eventually hΦ_ana.eventually_analyticAt
    have hK0_t : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun p' : ℂ × ℂ => k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 0) (0, t) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : ℂ))).eventually hK0_ana.eventually_analyticAt
    have hK1_t : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun p' : ℂ × ℂ => k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 1) (0, t) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : ℂ))).eventually hK1_ana.eventually_analyticAt
    filter_upwards [ht_nhds, hΦ_t, hK0_t, hK1_t] with t ht hΦt hK0t hK1t
    have h0 := congrArg (fun a => jetCoeff (N + 1) a k) (hlaw (t • v) ht σ (false, false) p hp_dir 0)
    have h1 := congrArg (fun a => jetCoeff (N + 1) a k) (hlaw (t • v) ht σ (false, false) p hp_dir 1)
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at h0 h1
    simp only [hkN, ↓reduceIte] at h0 h1
    have hΦ0a : AnalyticAt ℂ (fun ε => Φ ε t 0) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × ℂ => Φ p'.1 p'.2 0) (f := fun ε : ℂ => (ε, t))
        (mgc_analyticAt_apply hΦt 0) (analyticAt_id.prod analyticAt_const)
    have hΦ1a : AnalyticAt ℂ (fun ε => Φ ε t 1) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × ℂ => Φ p'.1 p'.2 1) (f := fun ε : ℂ => (ε, t))
        (mgc_analyticAt_apply hΦt 1) (analyticAt_id.prod analyticAt_const)
    have hK0a : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 0) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × ℂ => k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 0)
        (f := fun ε : ℂ => (ε, t)) hK0t (analyticAt_id.prod analyticAt_const)
    have hK1a : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 1) 0 :=
      AnalyticAt.comp (g := fun p' : ℂ × ℂ => k5Jet1 (ft4GraphLift S.graph p'.1 j (p'.2 • v)) (Ψ p'.1 p'.2) 1)
        (f := fun ε : ℂ => (ε, t)) hK1t (analyticAt_id.prod analyticAt_const)
    have hlinL : ampTaylorCoeff (fun ε => Φ ε t 0 + q' 0 * Φ ε t 1) k =
        ampTaylorCoeff (fun ε => Φ ε t 0) k + q' 0 * ampTaylorCoeff (fun ε => Φ ε t 1) k := by
      unfold ampTaylorCoeff
      rw [iteratedDeriv_fun_add hΦ0a.contDiffAt (analyticAt_const.fun_mul hΦ1a).contDiffAt,
        iteratedDeriv_const_mul_field, smul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hlinR : ampTaylorCoeff (fun ε => Rhs ε t) k =
        ampTaylorCoeff (fun ε => k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 0) k +
          q' 0 * ampTaylorCoeff (fun ε => k5Jet1 (ft4GraphLift S.graph ε j (t • v)) (Ψ ε t) 1) k := by
      unfold ampTaylorCoeff Rhs
      rw [iteratedDeriv_fun_add hK0a.contDiffAt (analyticAt_const.fun_mul hK1a).contDiffAt,
        iteratedDeriv_const_mul_field, smul_add, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hlinL, hlinR]
    exact congrArg₂ (fun a b => a + q' 0 * b) h0 h1
  have hder_eq := hlaw_t.deriv_eq
  rw [mgc_swap_deriv_ampTaylorCoeff k ((mgc_analyticAt_apply hΦ_ana 0).fun_add
      (analyticAt_const.fun_mul (mgc_analyticAt_apply hΦ_ana 1))),
    mgc_swap_deriv_ampTaylorCoeff k hRhs_ana] at hder_eq
  have hΦ_comb_ev : (fun ε => deriv (fun t => Φ ε t 0 + q' 0 * Φ ε t 1) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => Φ ε t 0) 0 + q' 0 * deriv (fun t => Φ ε t 1) 0 := by
    have hΦ_ε : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun p' : ℂ × ℂ => Φ p'.1 p'.2) (ε, 0) :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℂ))).eventually hΦ_ana.eventually_analyticAt
    filter_upwards [hΦ_ε] with ε hΦε
    have hd0 : DifferentiableAt ℂ (fun t => Φ ε t 0) 0 :=
      (AnalyticAt.comp (g := fun p' : ℂ × ℂ => Φ p'.1 p'.2 0) (f := fun t : ℂ => (ε, t))
        (mgc_analyticAt_apply hΦε 0) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hd1 : DifferentiableAt ℂ (fun t => Φ ε t 1) 0 :=
      (AnalyticAt.comp (g := fun p' : ℂ × ℂ => Φ p'.1 p'.2 1) (f := fun t : ℂ => (ε, t))
        (mgc_analyticAt_apply hΦε 1) (analyticAt_const.prod analyticAt_id)).differentiableAt
    exact (hd0.hasDerivAt.fun_add (hd1.hasDerivAt.const_mul (q' 0))).deriv
  have hΦ0_t_ana : AnalyticAt ℂ (fun ε => deriv (fun t => Φ ε t 0) 0) 0 :=
    mgc_analyticAt_deriv_snd (mgc_analyticAt_apply hΦ_ana 0)
  have hΦ1_t_ana : AnalyticAt ℂ (fun ε => deriv (fun t => Φ ε t 1) 0) 0 :=
    mgc_analyticAt_deriv_snd (mgc_analyticAt_apply hΦ_ana 1)
  have hcomb_jt : jetTrunc k (fun ε => deriv (fun t => Φ ε t 0 + q' 0 * Φ ε t 1) 0) =
      jetTrunc k (fun ε => deriv (fun t => Φ ε t 0) 0) +
        algebraMap ℂ _ (q' 0) * jetTrunc k (fun ε => deriv (fun t => Φ ε t 1) 0) := by
    rw [mgc_jetTrunc_congr k hΦ_comb_ev,
      mgc_jetTrunc_add k hΦ0_t_ana (analyticAt_const.fun_mul hΦ1_t_ana),
      mgc_jetTrunc_mul k analyticAt_const hΦ1_t_ana, mgc_jetTrunc_const]
  have hcoeff_L : ampTaylorCoeff (fun ε => deriv (fun t => Φ ε t 0 + q' 0 * Φ ε t 1) 0) k =
      fderiv ℂ (fun u => k5Transition i j u 0) z₀ δZ_t +
        q' 0 * fderiv ℂ (fun u => k5Transition i j u 1) z₀ δZ_t := by
    have hcomb_jt' : jetTrunc k (fun ε => deriv (fun t => Φ ε t 0 + q' 0 * Φ ε t 1) 0) =
        algebraMap ℂ _ (fderiv ℂ (fun u => k5Transition i j u 0) z₀ Z0_t +
          q' 0 * fderiv ℂ (fun u => k5Transition i j u 1) z₀ Z0_t) +
        (fderiv ℂ (fun u => k5Transition i j u 0) z₀ δZ_t +
          q' 0 * fderiv ℂ (fun u => k5Transition i j u 1) z₀ δZ_t) • parameter k ^ k := by
      rw [hcomb_jt, hΦt_jet 0, hΦt_jet 1, map_add, map_mul, add_smul]
      simp only [Algebra.smul_def, map_mul]
      ring
    have hc := congrArg (fun a => jetCoeff k a k) hcomb_jt'
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic k).1,
      (C_5_jet_coeff_basic k).2.2.2.1, (C_5_jet_coeff_basic k).2.1,
      (C_5_jet_coeff_basic k).2.2.2.2.1 k k le_rfl] at hc
    simpa only [le_rfl, show k ≠ 0 by omega, ↓reduceIte, zero_add, mul_one] using hc
  have hcoeff_R : ampTaylorCoeff (fun ε => deriv (fun t => Rhs ε t) 0) k = Dv j q' := by
    have hc := congrArg (fun a => jetCoeff k a k) hRhs_jt
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic k).1,
      (C_5_jet_coeff_basic k).2.2.2.1, (C_5_jet_coeff_basic k).2.1,
      (C_5_jet_coeff_basic k).2.2.2.2.1 k k le_rfl] at hc
    simpa only [le_rfl, show k ≠ 0 by omega, ↓reduceIte, zero_add, mul_one] using hc
  have hcontact := (C_5_flat_charts_contact.1 i j z₀ hz_k5).2 δZ_t
  have hfd_coord : ∀ d : Fin 5,
      fderiv ℂ (k5Transition i j) z₀ δZ_t d = fderiv ℂ (fun u => k5Transition i j u d) z₀ δZ_t :=
    fun d => (congrArg (fun L : P9Pt →L[ℂ] ℂ => L δZ_t)
      (fderiv_apply (C_5_flat_charts_contact.1 i j z₀ hz_k5).1 d)).symm
  have halpha_lhs : k5Alpha w₀ (fderiv ℂ (k5Transition i j) z₀ δZ_t) =
      fderiv ℂ (fun u => k5Transition i j u 0) z₀ δZ_t +
        q' 0 * fderiv ℂ (fun u => k5Transition i j u 1) z₀ δZ_t := by
    unfold k5Alpha; rw [hfd_coord 0, hfd_coord 1, hw₀_eq]; simp
  have halpha_rhs : k5Alpha z₀ δZ_t = Dv i q := by
    simp [k5Alpha, z₀, δZ_t, q]
  rw [halpha_lhs, halpha_rhs] at hcontact
  rw [hcoeff_L, hcoeff_R] at hder_eq
  exact hcontact.symm.trans hder_eq

/-- Invertibility of the flat 9-direction linear system + marked Gram `trialMetricOfGraph ... ε 0 = η`. -/
private theorem mgc_trialMetric_at_zero_of_order2 [FT13MarkedGramCtx] {N : ℕ} (S : GenerationStage (N + 1))
    {r_pt r_dir : ℝ} (hrpt : 0 < r_pt) (hrdir : 1 < r_dir)
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hres : ∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q, residue (N + 1) (S.graph i x q) = ft2FlatScalar i x q)
    (hder0 : ∀ k, 1 ≤ k → k ≤ N + 1 → ∀ q ∈ ball (0 : K5Dir) r_dir,
      fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph (false, false) x q) k) 0 = 0) :
    ∀ a b : Index,
      jetTrunc (N + 1) (fun ε =>
        trialMetricOfGraph (fun e => ft4GraphLift S.graph e (false, false)) ε 0 a b) =
        metricOver (JetAlgebra (N + 1)) a b := by
  let f := fun e => ft4GraphLift S.graph e (false, false)
  have hcov : ∀ ε : ℂ, ∀ j : Fin 9, nineGraphCovectors (f ε) 0 j =
      fun a => ft2FlatScalar (false, false) (Pi.single a 1)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    intro ε j
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    have hqj_in : qj ∈ ball (0 : K5Dir) r_dir := by
      rw [mem_ball_zero_iff]
      refine (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun m => ?_
      fin_cases j <;> fin_cases m <;> simp [qj, nineDirectionGrid, zero_lt_one.trans hrdir, hrdir]
    funext a
    change fderiv ℂ (fun y => ft4GraphLift S.graph ε (false, false) y qj) 0 (Pi.single a 1) = _
    have heq_y : (fun y => ft4GraphLift S.graph ε (false, false) y qj) =
        fun y => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.graph (false, false) y qj) l * ε ^ l :=
      funext fun y => mgc_jetLift_eq_sum (N + 1) _ ε
    rw [heq_y]
    have hda : ∀ l ∈ Finset.range (N + 2),
        HasFDerivAt (fun y : MPt => jetCoeff (N + 1) (S.graph (false, false) y qj) l * ε ^ l)
          ((ε ^ l) • fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph (false, false) y qj) l) 0) 0 :=
      fun l _ => by
        have hd := (AnalyticAt.comp
          (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph (false, false) p.1 p.2) l)
          (f := fun y : MPt => (y, qj))
          (hG_ana (false, false) l (0, qj) ⟨mem_ball_self hrpt, hqj_in⟩)
          (analyticAt_id.prod analyticAt_const)).differentiableAt
        exact (hd.hasFDerivAt.const_mul (ε ^ l)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => mul_comm _ _)
    rw [(HasFDerivAt.fun_sum hda).fderiv, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single 0]
    · have hev0 : (fun y => jetCoeff (N + 1) (S.graph (false, false) y qj) 0) =ᶠ[𝓝 (0 : MPt)]
          fun y => ft2FlatScalar (false, false) y qj :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrpt)) fun y hy => by
          dsimp only; rw [mgc_jetCoeff_zero_eq_residue]; exact hres (false, false) y hy qj
      have hclm : (fun y => ft2FlatScalar (false, false) y qj) = ⇑(ft2ScalarCLM (false, false) qj) :=
        funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
      change ε ^ 0 * fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph (false, false) y qj) 0) 0 (Pi.single a 1) = _
      rw [pow_zero, one_mul, hev0.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]
      simp [qj, ft2ScalarCLM, ft2FlatScalar]
    · intro l hl hl0
      have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      have hlN : l ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      change ε ^ l * fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph (false, false) y qj) l) 0 (Pi.single a 1) = 0
      rw [hder0 l hl1 hlN qj hqj_in, _root_.zero_apply, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) hnot
  let A : Matrix (Fin 10) (Fin 10) ℂ := trialNineDirectionSystem f (0, 0)
  have hA_eq : ∀ ε : ℂ, trialNineDirectionSystem f (ε, 0) = A := fun ε => by
    unfold A trialNineDirectionSystem
    congr 1; funext j; rw [hcov ε j, hcov 0 j]
  have hA_inj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hrow : ∀ r : Fin 10, dotProduct (A r) w = 0 := fun r => congrFun hw r
    have hdot : ∀ u : Fin 10 → ℂ, dotProduct u w =
        u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 + u 4 * w 4 +
        u 5 * w 5 + u 6 * w 6 + u 7 * w 7 + u 8 * w 8 + u 9 * w 9 := fun u => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      change u 0 * w 0 + (u 1 * w 1 + (u 2 * w 2 + (u 3 * w 3 + (u 4 * w 4 +
        (u 5 * w 5 + (u 6 * w 6 + (u 7 * w 7 + (u 8 * w 8 + u 9 * w 9)))))))) = _
      ring
    have h0 : w 0 = 0 := by
      have h := hrow 0; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h1 : w 0 + 2 * w 1 + w 4 = 0 := by
      have h := hrow 1; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h2 : w 0 - 2 * w 1 + w 4 = 0 := by
      have h := hrow 2; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h3 : w 0 + 2 * w 2 + w 7 = 0 := by
      have h := hrow 3; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h4 : w 0 - 2 * w 2 + w 7 = 0 := by
      have h := hrow 4; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h5 : w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 + w 4 + 2 * w 5 + 2 * w 6 + w 7 + 2 * w 8 + w 9 = 0 := by
      have h := hrow 5; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h6 : w 0 + 2 * w 1 - 2 * w 2 - 2 * w 3 + w 4 - 2 * w 5 - 2 * w 6 + w 7 + 2 * w 8 + w 9 = 0 := by
      have h := hrow 6; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h7 : w 0 - 2 * w 1 + 2 * w 2 - 2 * w 3 + w 4 - 2 * w 5 + 2 * w 6 + w 7 - 2 * w 8 + w 9 = 0 := by
      have h := hrow 7; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h8 : w 0 - 2 * w 1 - 2 * w 2 + 2 * w 3 + w 4 + 2 * w 5 - 2 * w 6 + w 7 - 2 * w 8 + w 9 = 0 := by
      have h := hrow 8; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
      linear_combination h
    have h9 : 2 * w 3 - 2 * w 5 = 0 := by
      have h := hrow 9; rw [hdot] at h
      simp [A, trialNineDirectionSystem, nineDirectionSystem] at h
      linear_combination h
    funext m
    fin_cases m
    · exact h0
    · change w 1 = 0; linear_combination (h1 - h2) / 4
    · change w 2 = 0; linear_combination (h3 - h4) / 4
    · change w 3 = 0; linear_combination (h5 - h6 - h7 + h8 + 4 * h9) / 16
    · change w 4 = 0; linear_combination (h1 + h2 - 2 * h0) / 2
    · change w 5 = 0; linear_combination (h5 - h6 - h7 + h8 - 4 * h9) / 16
    · change w 6 = 0; linear_combination (h5 - h6 + h7 - h8 - 2 * h3 + 2 * h4) / 8
    · change w 7 = 0; linear_combination (h3 + h4 - 2 * h0) / 2
    · change w 8 = 0; linear_combination (h5 + h6 - h7 - h8 - 2 * h1 + 2 * h2) / 8
    · change w 9 = 0; linear_combination (h5 + h6 + h7 + h8 - 2 * h1 - 2 * h2 - 2 * h3 - 2 * h4 + 4 * h0) / 4
  have hA_det : A.det ≠ 0 := by
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin A)
      ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
    let B : Matrix (Fin 10) (Fin 10) ℂ := fun i j => e.symm (Pi.single j 1) i
    have hAB : A * B = 1 := by
      ext i j
      have h := congrFun (e.apply_symm_apply (Pi.single j (1 : ℂ))) i
      have h1 : (A * B) i j = (e (e.symm (Pi.single j (1 : ℂ)))) i := rfl
      rw [h1, h, Pi.single_apply, Matrix.one_apply]
    intro h0
    have hd := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  let u_flat : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]
  have hdot_uflat : ∀ v : Fin 10 → ℂ, dotProduct v u_flat = v 3 - v 5 := fun v => by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    change v 0 * 0 + (v 1 * 0 + (v 2 * 0 + (v 3 * 1 + (v 4 * 0 + (v 5 * (-1) +
      (v 6 * 0 + (v 7 * 0 + (v 8 * 0 + v 9 * 0)))))))) = v 3 - v 5
    ring
  have hrhs : ∀ r : Fin 10, nineTraceRhs r = if r = 9 then 4 else 0 := fun r => by
    fin_cases r <;> rfl
  have hAu : A.mulVec u_flat = nineTraceRhs := by
    funext r
    change dotProduct (A r) u_flat = nineTraceRhs r
    rw [hdot_uflat, hrhs]
    fin_cases r <;>
      simp [A, trialNineDirectionSystem, nineDirectionSystem, nineQuadRow,
        nineSpinEntries, hcov, nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other]
    norm_num
  have hcoeff : ∀ ε : ℂ, trialNineDirectionCoefficients f (ε, 0) = u_flat := fun ε => by
    unfold trialNineDirectionCoefficients
    rw [hA_eq ε, ← hAu, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA_det), Matrix.one_mulVec]
  have hunp : trialUnpack u_flat = FixedTangent.metric := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      norm_num [trialUnpack, trialMetricSpinIndex, u_flat, FixedTangent.metric, epsilonLower]
  have hmet : ∀ ε : ℂ, trialMetricOfGraph f ε 0 = FixedTangent.metric := fun ε => by
    unfold trialMetricOfGraph
    rw [hcoeff ε, hunp]
    exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  intro a b
  have hfun : (fun ε => trialMetricOfGraph f ε 0 a b) = fun _ => FixedTangent.metric a b :=
    funext fun ε => congrFun (congrFun (hmet ε) a) b
  rw [hfun, mgc_jetTrunc_const]
  rfl

/-- **Marked Gram preservation from cubic gauge + 4-evaluation normalization**:
for ANY contact stage `S` with `S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i)`,
`FT14LightStageGraphHyp P S r_pt r_dir ρ₀`, and 4-evaluation normalization on `ball 0 r_pt`:
1. Every higher graph coefficient (`1 ≤ k ≤ N + 1`) vanishes to order 2 at `x = 0` (`G^{(k)}(0, q) = 0`
   and `fderiv_x G^{(k)}(0, q) = 0`) on `(false, false)`, `(true, false)`, `(false, true)`;
2. The 9-direction auxiliary metric at `x = 0` is identically the flat marked metric `η` mod `ε^{N+2}`! -/
private theorem ft13_marked_gram_of_cubic_gauge [FT13MarkedGramCtx] {N : ℕ} {P : GenerationPresentation}
    (S : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P S r_pt r_dir ρ₀)
    (hCG : ∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i))
    (hNorm4 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a₁ b₁ : Bool,
      S.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) :
    (∀ k, 1 ≤ k → k ≤ N + 1 →
      ∀ i : K5Chart, (i = (false, false) ∨ i = (true, false) ∨ i = (false, true)) →
      ∀ q ∈ ball (0 : K5Dir) r_dir,
        jetCoeff (N + 1) (S.graph i 0 q) k = 0 ∧
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x q) k) 0 = 0) ∧
    (∀ a b : Index,
      jetTrunc (N + 1) (fun ε =>
        trialMetricOfGraph (fun e => ft4GraphLift S.graph e (false, false)) ε 0 a b) =
        metricOver (JetAlgebra (N + 1)) a b) := by
  have hfin := hGraph.1
  have hrpt := hGraph.2.2.1
  have hrdir := hGraph.2.2.2.1
  have hhol := hGraph.2.2.2.2.2.2.1
  have hres := hGraph.2.2.2.2.2.2.2.1
  obtain ⟨⟨δ₀, R₀, hδ₀, hR₀, htube⟩, -, -, hsky_ov, -, -, -⟩ := hfin
  let r₁ : ℝ := min r_dir R₀
  have hr₁ : 1 < r₁ := lt_min hrdir hR₀
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  have hr₁_le_dir : r₁ ≤ r_dir := min_le_left _ _
  have hr₁_le_R : r₁ ≤ R₀ := min_le_right _ _
  have hsky_in_ov : ∀ (σ : P1P1Chart) (p : ℂ × ℂ), p ∈ p1p1Overlap r₁ σ (false, false) →
      (![0, 0, p.1, 0, p.2] : P9Pt) ∈ S.overlap σ.swap (false, false) := by
    intro σ p hp
    have hz_tube : (![0, 0, p.1, 0, p.2] : P9Pt) ∈ k5Tube δ₀ R₀ :=
      ⟨by simpa using hδ₀, by simpa using hδ₀, by simpa using hδ₀,
        hp.1.1.trans_le hr₁_le_R, hp.2.1.trans_le hr₁_le_R⟩
    have hz_k5 : (![0, 0, p.1, 0, p.2] : P9Pt) ∈ k5Overlap σ.swap (false, false) :=
      ⟨fun h1 => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans (hp.2.2 (by simpa [Prod.swap] using h1))).ne',
       fun h2 => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans (hp.1.2 (by simpa [Prod.swap] using h2))).ne'⟩
    have hinv_b : ∀ w : ℂ, r₁⁻¹ < ‖w‖ → ‖w‖ < r₁ → ‖w⁻¹‖ < R₀ := fun w hw1 _ => by
      rw [norm_inv]
      refine (lt_of_lt_of_le ?_ hr₁_le_R)
      rw [← inv_inv r₁]
      exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans hw1) (inv_pos.mpr hr₁0)).2 hw1
    have hw_tube : k5Transition σ.swap (false, false) ![0, 0, p.1, 0, p.2] ∈ k5Tube δ₀ R₀ := by
      rcases σ with ⟨_ | _, _ | _⟩
      · simpa [k5Transition] using hz_tube
      · exact ⟨by simp [k5Transition, k5FlipPi, hδ₀], by simp [k5Transition, k5FlipPi, hδ₀],
          by simp [k5Transition, k5FlipPi, hδ₀],
          by simpa [k5Transition, k5FlipPi] using hp.1.1.trans_le hr₁_le_R,
          by simpa [k5Transition, k5FlipPi] using hinv_b p.2 (hp.2.2 (by decide)) hp.2.1⟩
      · exact ⟨by simp [k5Transition, k5FlipKappa, hδ₀], by simp [k5Transition, k5FlipKappa, hδ₀],
          by simp [k5Transition, k5FlipKappa, hδ₀],
          by simpa [k5Transition, k5FlipKappa] using hinv_b p.1 (hp.1.2 (by decide)) hp.1.1,
          by simpa [k5Transition, k5FlipKappa] using hp.2.1.trans_le hr₁_le_R⟩
      · exact ⟨by simp [k5Transition, k5FlipPi, k5FlipKappa, hδ₀],
          by simp [k5Transition, k5FlipPi, k5FlipKappa, hδ₀],
          by simp [k5Transition, k5FlipPi, k5FlipKappa, hδ₀],
          by simpa [k5Transition, k5FlipPi, k5FlipKappa] using hinv_b p.1 (hp.1.2 (by decide)) hp.1.1,
          by simpa [k5Transition, k5FlipPi, k5FlipKappa] using hinv_b p.2 (hp.2.2 (by decide)) hp.2.1⟩
    exact hsky_ov σ.swap (false, false) _ (htube _ hz_tube) ⟨rfl, rfl, rfl⟩ hz_k5 (htube _ hw_tube)
  have hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun i k =>
    C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hhol i k)
  have h4_k : ∀ k, 1 ≤ k → ∀ a₁ b₁ : Bool,
      jetCoeff (N + 1) (S.graph (false, false) 0 ![if a₁ then 1 else 0, if b₁ then 1 else 0]) k = 0 ∧
      fderiv ℂ (fun x => jetCoeff (N + 1)
        (S.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]) k) 0 = 0 := by
    intro k hk a₁ b₁
    have hev : (fun x => jetCoeff (N + 1)
        (S.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]) k) =ᶠ[𝓝 (0 : MPt)]
        fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrpt)] with x hx
      rw [hNorm4 x hx a₁ b₁, (C_5_jet_coeff_basic (N + 1)).2.2.2.1]
      simp [show k ≠ 0 by omega]
    exact ⟨hev.self_of_nhds, by rw [hev.fderiv_eq (𝕜 := ℂ), fderiv_const_apply]⟩
  have hinv_r1 : ∀ w : ℂ, r₁⁻¹ < ‖w‖ → ‖w‖ < r₁ → r₁⁻¹ < ‖w⁻¹‖ ∧ ‖w⁻¹‖ < r₁ := fun w hw1 hw2 =>
    ⟨by rw [norm_inv]; exact (inv_lt_inv₀ hr₁0 ((inv_pos.mpr hr₁0).trans hw1)).2 hw2,
     by rw [norm_inv, ← inv_inv r₁]; exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans hw1) (inv_pos.mpr hr₁0)).2 hw1⟩
  have hind_k : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
      ∀ i : K5Chart, (i = (false, false) ∨ i = (true, false) ∨ i = (false, true)) →
      ∀ q ∈ ball (0 : K5Dir) r_dir,
        jetCoeff (N + 1) (S.graph i 0 q) k = 0 ∧
        fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x q) k) 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hkN
      have hG0_low : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
          ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l < k, jetCoeff (N + 1) (S.graph ch 0 u) l = 0 := by
        intro ch hch u hu l hl
        cases l with
        | zero => rw [mgc_jetCoeff_zero_eq_residue, hres ch 0 (mem_ball_self hrpt) u]; simp [ft2FlatScalar]
        | succ l' => exact (ih (l' + 1) hl (by omega) (by omega) ch hch u hu).1
      have hval0_r1 :
          (∀ q ∈ ball (0 : K5Dir) r₁, jetCoeff (N + 1) (S.graph (false, false) 0 q) k = 0) ∧
          (∀ q ∈ ball (0 : K5Dir) r₁, jetCoeff (N + 1) (S.graph (true, false) 0 q) k = 0) ∧
          (∀ q ∈ ball (0 : K5Dir) r₁, jetCoeff (N + 1) (S.graph (false, true) 0 q) k = 0) := by
        have hana_r1 : ∀ i, AnalyticOnNhd ℂ (fun q => jetCoeff (N + 1) (S.graph i 0 q) k)
            (ball (0 : K5Dir) r₁) := fun i q hq =>
          AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
            (f := fun u : K5Dir => ((0 : MPt), u))
            (hG_ana i k (0, q) ⟨mem_ball_self hrpt, ball_subset_ball hr₁_le_dir hq⟩)
            (analyticAt_const.prod analyticAt_id)
        refine ft13_o11_zero_of_four_eval hr₁ (hana_r1 _) (hana_r1 _) (hana_r1 _) ?_ ?_ (fun a b => (h4_k k hk1 a b).1)
        · intro ϱ ζ hϱ hζ1 hζ2
          obtain ⟨hi1, hi2⟩ := hinv_r1 ζ hζ1 hζ2
          have h := mgc_marked_gram_val_step S hP hGraph hCG hr₁ hr₁_le_dir hsky_in_ov hG_ana
            hk1 hkN hG0_low (false, true) (Or.inl rfl) (ϱ, ζ⁻¹) ⟨⟨hϱ, fun f => absurd rfl f⟩, ⟨hi2, fun _ => hi1⟩⟩
          simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
        · intro ϱ ζ hϱ1 hϱ2 hζ
          obtain ⟨hi1, hi2⟩ := hinv_r1 ϱ hϱ1 hϱ2
          have h := mgc_marked_gram_val_step S hP hGraph hCG hr₁ hr₁_le_dir hsky_in_ov hG_ana
            hk1 hkN hG0_low (true, false) (Or.inr rfl) (ϱ⁻¹, ζ) ⟨⟨hi2, fun _ => hi1⟩, ⟨hζ, fun f => absurd rfl f⟩⟩
          simpa [k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
      have hval0_dir : ∀ i : K5Chart, (i = (false, false) ∨ i = (true, false) ∨ i = (false, true)) →
          ∀ q ∈ ball (0 : K5Dir) r_dir, jetCoeff (N + 1) (S.graph i 0 q) k = 0 := by
        intro i hi q hq
        have hana_i : AnalyticOnNhd ℂ (fun u => jetCoeff (N + 1) (S.graph i 0 u) k) (ball (0 : K5Dir) r_dir) :=
          fun u hu => AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
            (f := fun w : K5Dir => ((0 : MPt), w))
            (hG_ana i k (0, u) ⟨mem_ball_self hrpt, hu⟩) (analyticAt_const.prod analyticAt_id)
        have hev : (fun u => jetCoeff (N + 1) (S.graph i 0 u) k) =ᶠ[𝓝 (0 : K5Dir)] 0 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁0)] with u hu
          rcases hi with rfl | rfl | rfl
          · exact hval0_r1.1 u hu
          · exact hval0_r1.2.1 u hu
          · exact hval0_r1.2.2 u hu
        exact hana_i.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
          (convex_ball (0 : K5Dir) r_dir).isPreconnected (mem_ball_self (zero_lt_one.trans hrdir)) hev hq
      have hG0_le : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
          ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l ≤ k, jetCoeff (N + 1) (S.graph ch 0 u) l = 0 := by
        intro ch hch u hu l hl
        by_cases hlt : l < k
        · exact hG0_low ch hch u hu l hlt
        · have heq : l = k := by omega
          rw [heq]; exact hval0_dir ch hch u hu
      have hder0_dir : ∀ (v : MPt), ∀ i : K5Chart, (i = (false, false) ∨ i = (true, false) ∨ i = (false, true)) →
          ∀ q ∈ ball (0 : K5Dir) r_dir,
            fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x q) k) 0 v = 0 := by
        intro v
        let Dv : K5Chart → K5Dir → ℂ := fun i u => fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph i x u) k) 0 v
        have hDv_ana : ∀ i, AnalyticOnNhd ℂ (Dv i) (ball (0 : K5Dir) r_dir) := fun i u hu => by
          have hpair : AnalyticAt ℂ (fun p' : MPt × K5Dir =>
              fderiv ℂ (fun p'' : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p''.1 p''.2) k) p' (v, 0)) (0, u) :=
            ((ContinuousLinearMap.apply ℂ ℂ ((v, (0 : K5Dir)) : MPt × K5Dir)).analyticAt _).comp
              (g := ContinuousLinearMap.apply ℂ ℂ ((v, (0 : K5Dir)) : MPt × K5Dir))
              (f := fderiv ℂ (fun p'' : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p''.1 p''.2) k))
              (hG_ana i k (0, u) ⟨mem_ball_self hrpt, hu⟩).fderiv
          refine (AnalyticAt.comp (g := fun p' : MPt × K5Dir =>
              fderiv ℂ (fun p'' : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p''.1 p''.2) k) p' (v, 0))
            (f := fun w : K5Dir => ((0 : MPt), w)) hpair (analyticAt_const.prod analyticAt_id)).congr ?_
          filter_upwards [isOpen_ball.mem_nhds hu] with w hw
          have hda := (hG_ana i k (0, w) ⟨mem_ball_self hrpt, hw⟩).differentiableAt.hasFDerivAt
          have hcomp := hda.comp (0 : MPt)
            ((hasFDerivAt_id (𝕜 := ℂ) (0 : MPt)).prodMk (hasFDerivAt_const (𝕜 := ℂ) w (0 : MPt)))
          have heq := congrArg (fun L : MPt →L[ℂ] ℂ => L v) hcomp.fderiv
          simpa only [Dv, Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
            _root_.zero_apply] using heq.symm
        have hDer_low : ∀ ch : K5Chart, (ch = (false, false) ∨ ch = (true, false) ∨ ch = (false, true)) →
            ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ l, 1 ≤ l → l < k →
              fderiv ℂ (fun x => jetCoeff (N + 1) (S.graph ch x u) l) 0 v = 0 := fun ch hch u hu l hl1 hlt => by
          rw [(ih l hlt hl1 (by omega) ch hch u hu).2]; rfl
        have hder0_r1 :
            (∀ q ∈ ball (0 : K5Dir) r₁, Dv (false, false) q = 0) ∧
            (∀ q ∈ ball (0 : K5Dir) r₁, Dv (true, false) q = 0) ∧
            (∀ q ∈ ball (0 : K5Dir) r₁, Dv (false, true) q = 0) := by
          refine ft13_o11_zero_of_four_eval hr₁
            ((hDv_ana _).mono (ball_subset_ball hr₁_le_dir))
            ((hDv_ana _).mono (ball_subset_ball hr₁_le_dir))
            ((hDv_ana _).mono (ball_subset_ball hr₁_le_dir)) ?_ ?_
            (fun a b => by dsimp only [Dv]; rw [(h4_k k hk1 a b).2]; rfl)
          · intro ϱ ζ hϱ hζ1 hζ2
            obtain ⟨hi1, hi2⟩ := hinv_r1 ζ hζ1 hζ2
            have h := mgc_marked_gram_der_step S hP hGraph hCG hr₁ hr₁_le_dir hsky_in_ov hG_ana
              hk1 hkN v hG0_le hDer_low (false, true) (Or.inl rfl) (ϱ, ζ⁻¹)
              ⟨⟨hϱ, fun f => absurd rfl f⟩, ⟨hi2, fun _ => hi1⟩⟩
            simpa [Dv, k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
          · intro ϱ ζ hϱ1 hϱ2 hζ
            obtain ⟨hi1, hi2⟩ := hinv_r1 ϱ hϱ1 hϱ2
            have h := mgc_marked_gram_der_step S hP hGraph hCG hr₁ hr₁_le_dir hsky_in_ov hG_ana
              hk1 hkN v hG0_le hDer_low (true, false) (Or.inr rfl) (ϱ⁻¹, ζ)
              ⟨⟨hi2, fun _ => hi1⟩, ⟨hζ, fun f => absurd rfl f⟩⟩
            simpa [Dv, k5Multiplier, p1p1Coord, p1FactorCoord, Prod.swap] using h
        intro i hi q hq
        have hev : Dv i =ᶠ[𝓝 (0 : K5Dir)] 0 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁0)] with u hu
          rcases hi with rfl | rfl | rfl
          · exact hder0_r1.1 u hu
          · exact hder0_r1.2.1 u hu
          · exact hder0_r1.2.2 u hu
        exact (hDv_ana i).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
          (convex_ball (0 : K5Dir) r_dir).isPreconnected (mem_ball_self (zero_lt_one.trans hrdir)) hev hq
      intro i hi q hq
      exact ⟨hval0_dir i hi q hq, by ext v; exact hder0_dir v i hi q hq⟩
  exact ⟨hind_k, mgc_trialMetric_at_zero_of_order2 S hrpt hrdir hG_ana hres
    fun k hk1 hkN q hq => (hind_k k hk1 hkN (false, false) (Or.inl rfl) q hq).2⟩


@[expose] public section

theorem S_5_ft13_marked_gram_coboundary_v1_v1
    (h1 : T_5_1_contact_cubic_action_raises_normal_order)
    (h2 : T_5_flat_charts_contact)
    (h3 : T_5_ideal_calculus)
    (h4 : T_5_jet_coeff_basic)
    (h5 : T_6_3_taylor_coeff_bound)
    (h6 : T_6_amp_coeff_spatial_deriv)
    (h7 : T_6_jet_amp_coeff_circle)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_6_jet_multivariate_comp_inner)
    (h10 : T_6_jet_trunc_lift)
    (h11 : T_6_jet_trunc_residue)
    (h12 : T_6_jet_trunc_ring_hom)
    (h13 : T_6_jet_trunc_truncate)
    (h14 : T_holo_osgood) :
    T_5_ft13_marked_gram_coboundary_v1 := by
  have : FT13MarkedGramCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨
    ft13_jetTrunc_comp_highest_shift,
    ft13_o1_linear,
    ft13_o11_bilinear_of_two_edges,
    ft13_o11_zero_of_four_eval,
    ft13_o11_global_section,
    ft13_marked_gram_of_cubic_gauge⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
