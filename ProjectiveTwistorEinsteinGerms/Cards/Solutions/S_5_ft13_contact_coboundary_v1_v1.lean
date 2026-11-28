module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private class FT13ContactCobCtx : Prop where
  u1 : T_5_jet_coeff_basic
  u2 : T_6_jet_coeff_trunc_formula
  u3 : T_6_jet_multivariate_comp_inner
  u4 : T_6_jet_trunc_lift
  u5 : T_6_jet_trunc_residue
  u6 : T_6_jet_trunc_ring_hom
  u7 : T_6_jet_trunc_truncate
  u8 : T_holo_osgood

private abbrev C_5_jet_coeff_basic [h : FT13ContactCobCtx] : T_5_jet_coeff_basic := h.u1
private abbrev C_6_jet_coeff_trunc_formula [h : FT13ContactCobCtx] : T_6_jet_coeff_trunc_formula := h.u2
private abbrev C_6_jet_multivariate_comp_inner [h : FT13ContactCobCtx] : T_6_jet_multivariate_comp_inner := h.u3
private abbrev C_6_jet_trunc_lift [h : FT13ContactCobCtx] : T_6_jet_trunc_lift := h.u4
private abbrev C_6_jet_trunc_residue [h : FT13ContactCobCtx] : T_6_jet_trunc_residue := h.u5
private abbrev C_6_jet_trunc_ring_hom [h : FT13ContactCobCtx] : T_6_jet_trunc_ring_hom := h.u6
private abbrev C_6_jet_trunc_truncate [h : FT13ContactCobCtx] : T_6_jet_trunc_truncate := h.u7
private abbrev C_holo_osgood [h : FT13ContactCobCtx] : T_holo_osgood := h.u8


/-! ## Part 0: Private JetAlgebra, analyticity, and rational shift helpers -/

private theorem cc_analyticAt_id_pow (n : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) 0 :=
  analyticAt_id.pow n

private theorem cc_analyticAt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] {f : E → ι → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (i : ι) :
    AnalyticAt ℂ (fun y => f y i) x :=
  AnalyticAt.comp (g := fun v : ι → ℂ => v i) (f := f)
    ((ContinuousLinearMap.proj (R := ℂ) i : (ι → ℂ) →L[ℂ] ℂ).analyticAt (f x)) hf

private theorem cc_sum_range_split_one {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (N + 2), f l = f 0 + ∑ l ∈ Finset.Ico 1 (N + 2), f l := by
  have hset : Finset.range (N + 2) = insert 0 (Finset.Ico 1 (N + 2)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert (by simp)]

private theorem cc_jetLift_zero [FT13ContactCobCtx] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm

private theorem cc_jetLift_eq_sum [FT13ContactCobCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem cc_jetCoeff_zero_eq_residue [FT13ContactCobCtx] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  unfold jetCoeff
  rw [← cc_jetLift_zero M a, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem cc_jetCoeff_restriction [FT13ContactCobCtx] {N : ℕ} (a : JetAlgebra (N + 1)) {l : ℕ} (hl : l ≤ N) :
    jetCoeff N (restriction N a) l = jetCoeff (N + 1) a l := by
  have h1 : restriction N a = jetTrunc N (jetLift (N + 1) a) := by
    rw [← C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), C_6_jet_trunc_lift]
  have h2 := congrArg (fun b => jetCoeff N b l) h1
  rw [C_6_jet_coeff_trunc_formula] at h2
  simp only [hl, ↓reduceIte] at h2
  have h3 := congrArg (fun b => jetCoeff (N + 1) b l) (C_6_jet_trunc_lift (N + 1) a)
  rw [C_6_jet_coeff_trunc_formula] at h3
  simp only [hl.trans (Nat.le_succ N), ↓reduceIte] at h3
  exact h2.trans h3

private theorem cc_jetLift_sub [FT13ContactCobCtx] (M : ℕ) (a b : JetAlgebra M) (ε : ℂ) :
    jetLift M (a - b) ε = jetLift M a ε - jetLift M b ε := by
  rw [cc_jetLift_eq_sum, cc_jetLift_eq_sum, cc_jetLift_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
    rw [sub_eq_add_neg, (C_5_jet_coeff_basic M).1, show -b = (-1 : ℂ) • b from by simp,
      (C_5_jet_coeff_basic M).2.1]
    ring
  rw [hc]; ring

private theorem cc_jetLift_highest [FT13ContactCobCtx] (N : ℕ) (c ε : ℂ) :
    jetLift (N + 1) (c • highestGenerator N) ε = c * ε ^ (N + 1) := by
  rw [cc_jetLift_eq_sum, Finset.sum_eq_single (N + 1)]
  · rw [(C_5_jet_coeff_basic (N + 1)).2.1, highestGenerator,
      (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl]
    simp
  · intro l _ hl
    rw [(C_5_jet_coeff_basic (N + 1)).2.1, highestGenerator,
      (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl]
    simp [hl]
  · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))) hnot

private theorem cc_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := fun n => by
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem cc_jetTrunc_const [FT13ContactCobCtx] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private theorem cc_jetTrunc_zero [FT13ContactCobCtx] (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [cc_jetTrunc_const, map_zero]

private theorem cc_jetTrunc_add [FT13ContactCobCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).1

private theorem cc_jetTrunc_mul [FT13ContactCobCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1

private theorem cc_jetTrunc_neg [FT13ContactCobCtx] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have e : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun _ => by ring
  rw [e, cc_jetTrunc_mul M analyticAt_const hf, cc_jetTrunc_const, map_neg, map_one, neg_one_mul]

private theorem cc_jetTrunc_sub [FT13ContactCobCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have e : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [e, cc_jetTrunc_add M hf hg.fun_neg, cc_jetTrunc_neg M hg, sub_eq_add_neg]

private theorem cc_jetTrunc_sum [FT13ContactCobCtx] (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact cc_jetTrunc_zero M
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := Finset.analyticAt_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have e : (fun ε => ∑ b ∈ insert a s, f b ε) = fun ε => f a ε + ∑ b ∈ s, f b ε :=
      funext fun ε => Finset.sum_insert ha
    rw [e, cc_jetTrunc_add M hfa hfs, Finset.sum_insert ha,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem cc_jetTrunc_eq_iff [FT13ContactCobCtx] (M : ℕ) (f g : ℂ → ℂ) :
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

private theorem cc_jetTrunc_pow [FT13ContactCobCtx] (M m : ℕ) :
    jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
  by_cases hm : m ≤ M
  · have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
      rw [cc_jetLift_eq_sum, Finset.sum_eq_single m]
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m hm]; simp
      · intro l _ hl
        rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m l hm]; simp [hl]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
    rw [← hlift, C_6_jet_trunc_lift]
  · have hp0 : parameter M ^ m = 0 := by
      have hs : M + 1 + (m - (M + 1)) = m := by omega
      rw [← hs, pow_add, parameter_pow_succ, zero_mul]
    rw [hp0, ← cc_jetTrunc_zero M, cc_jetTrunc_eq_iff]
    intro l hl
    have hlt : l < m := by omega
    have hlift : jetLift m (parameter m ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
      rw [cc_jetLift_eq_sum, Finset.sum_eq_single m]
      · rw [(C_5_jet_coeff_basic m).2.2.2.2.1 m m le_rfl]; simp
      · intro r _ hr
        rw [(C_5_jet_coeff_basic m).2.2.2.2.1 m r le_rfl]; simp [hr]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hnot
    have h1 : jetTrunc m (fun ε : ℂ => ε ^ m) = parameter m ^ m := by
      rw [← hlift, C_6_jet_trunc_lift]
    have hc := congrArg (fun b => jetCoeff m b l) h1
    rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic m).2.2.2.2.1 m l le_rfl] at hc
    simp only [hlt.le, hlt.ne, ↓reduceIte] at hc
    simpa [ampTaylorCoeff] using hc

private theorem cc_jetTrunc_highest_mul [FT13ContactCobCtx] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * g ε) = g 0 • highestGenerator N := by
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    show parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ]
    exact parameter_pow_succ (N + 1)
  rw [cc_jetTrunc_mul (N + 1) (cc_analyticAt_id_pow (N + 1)) hg, cc_jetTrunc_pow (N + 1) (N + 1)]
  have hg_exp : jetTrunc (N + 1) g =
      ∑ l ∈ Finset.range (N + 2),
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g l) * parameter (N + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  rw [hg_exp, Finset.mul_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (N + 1),
      parameter (N + 1) ^ (N + 1) *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
          parameter (N + 1) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      calc parameter (N + 1) ^ (N + 1) *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ (k + 1))
          = (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ k) * (highestGenerator N * parameter (N + 1)) := by
              rw [highestGenerator, pow_succ]; ring
        _ = 0 := by rw [hkill, mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one, highestGenerator, Algebra.smul_def, mul_comm]
  simp [ampTaylorCoeff]

private theorem cc_jetTrunc_mul_highest [FT13ContactCobCtx] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) g * highestGenerator N = g 0 • highestGenerator N := by
  conv_lhs =>
    rw [mul_comm, highestGenerator, ← cc_jetTrunc_pow (N + 1) (N + 1),
      ← cc_jetTrunc_mul (N + 1) (cc_analyticAt_id_pow (N + 1)) hg]
  exact cc_jetTrunc_highest_mul N hg

private theorem cc_jetTrunc_top_of_prev_zero [FT13ContactCobCtx] (N : ℕ) {f : ℂ → ℂ} (hprev : jetTrunc N f = 0) :
    jetTrunc (N + 1) f = ampTaylorCoeff f (N + 1) • highestGenerator N := by
  apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
  intro k hk
  rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic (N + 1)).2.1,
    highestGenerator, (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) k le_rfl]
  simp only [hk, ↓reduceIte]
  by_cases hkeq : k = N + 1
  · subst hkeq; simp
  · simp only [hkeq, ↓reduceIte, mul_zero]
    have h0 := (cc_jetTrunc_eq_iff N _ _).mp (hprev.trans (cc_jetTrunc_zero N).symm) k (by omega)
    simpa [ampTaylorCoeff] using h0

private theorem cc_jetTrunc_top_mul_pow_pos [FT13ContactCobCtx] {N l : ℕ} (hl : 1 ≤ l) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hprev : jetTrunc N f = 0) :
    jetTrunc (N + 1) (fun ε => f ε * ε ^ l) = 0 := by
  rw [cc_jetTrunc_mul (N + 1) hf (cc_analyticAt_id_pow l), cc_jetTrunc_top_of_prev_zero N hprev,
    cc_jetTrunc_pow (N + 1) l, smul_mul_assoc, highestGenerator, ← pow_add]
  have hs : N + 2 + (l - 1) = N + 1 + l := by omega
  rw [← hs, pow_add, parameter_pow_succ, zero_mul, smul_zero]

private theorem cc_highestGenerator_smul_inj [FT13ContactCobCtx] {N : ℕ} {a b : ℂ}
    (h : a • highestGenerator N = b • highestGenerator N) : a = b := by
  have hc := congrArg (fun x => jetCoeff (N + 1) x (N + 1)) h
  rw [(C_5_jet_coeff_basic (N + 1)).2.1, (C_5_jet_coeff_basic (N + 1)).2.1,
    highestGenerator, (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl] at hc
  simpa only [↓reduceIte, mul_one] using hc

/-! ### Elementary rational shift calculus for `k5Transition` (zero `TaylorSeries` imports) -/

private theorem cc_shift_eq_zero_at_zero [FT13ContactCobCtx] {N : ℕ} {a' a : ℂ → ℂ} {da : ℂ}
    (h : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N) :
    a' 0 = a 0 := by
  have hr := congrArg (residue (N + 1)) h
  rw [C_6_jet_trunc_residue, map_smul, highestGenerator, map_pow, residue_parameter,
    zero_pow (Nat.succ_ne_zero N), smul_zero] at hr
  exact sub_eq_zero.mp hr

private theorem cc_shift_add [FT13ContactCobCtx] {N : ℕ} {a' a b' b : ℂ → ℂ} {da db : ℂ}
    (ha' : AnalyticAt ℂ a' 0) (ha : AnalyticAt ℂ a 0)
    (hb' : AnalyticAt ℂ b' 0) (hb : AnalyticAt ℂ b 0)
    (hda : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N)
    (hdb : jetTrunc (N + 1) (fun ε => b' ε - b ε) = db • highestGenerator N) :
    jetTrunc (N + 1) (fun ε => (a' ε + b' ε) - (a ε + b ε)) =
      (da + db) • highestGenerator N := by
  have heq : (fun ε => (a' ε + b' ε) - (a ε + b ε)) = fun ε => (a' ε - a ε) + (b' ε - b ε) :=
    funext fun _ => by ring
  rw [heq, cc_jetTrunc_add (N + 1) (ha'.fun_sub ha) (hb'.fun_sub hb), hda, hdb, ← add_smul]

private theorem cc_shift_neg [FT13ContactCobCtx] {N : ℕ} {a' a : ℂ → ℂ} {da : ℂ}
    (ha' : AnalyticAt ℂ a' 0) (ha : AnalyticAt ℂ a 0)
    (hda : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N) :
    jetTrunc (N + 1) (fun ε => (-a' ε) - (-a ε)) = (-da) • highestGenerator N := by
  have heq : (fun ε => (-a' ε) - (-a ε)) = fun ε => -(a' ε - a ε) := funext fun _ => by ring
  rw [heq, cc_jetTrunc_neg (N + 1) (ha'.fun_sub ha), hda, neg_smul]

private theorem cc_shift_mul [FT13ContactCobCtx] {N : ℕ} {a' a b' b : ℂ → ℂ} {da db : ℂ}
    (ha' : AnalyticAt ℂ a' 0) (ha : AnalyticAt ℂ a 0)
    (hb' : AnalyticAt ℂ b' 0) (hb : AnalyticAt ℂ b 0)
    (hda : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N)
    (hdb : jetTrunc (N + 1) (fun ε => b' ε - b ε) = db • highestGenerator N) :
    jetTrunc (N + 1) (fun ε => a' ε * b' ε - a ε * b ε) =
      (da * b 0 + a 0 * db) • highestGenerator N := by
  have hb0 : b' 0 = b 0 := cc_shift_eq_zero_at_zero hdb
  have heq : (fun ε => a' ε * b' ε - a ε * b ε) =
      fun ε => (a' ε - a ε) * b' ε + a ε * (b' ε - b ε) := funext fun _ => by ring
  rw [heq, cc_jetTrunc_add (N + 1) ((ha'.fun_sub ha).fun_mul hb') (ha.fun_mul (hb'.fun_sub hb)),
    cc_jetTrunc_mul (N + 1) (ha'.fun_sub ha) hb',
    cc_jetTrunc_mul (N + 1) ha (hb'.fun_sub hb), hda, hdb,
    smul_mul_assoc, mul_comm (highestGenerator N), cc_jetTrunc_mul_highest N hb', smul_smul,
    mul_smul_comm, cc_jetTrunc_mul_highest N ha, smul_smul, hb0, ← add_smul]
  congr 1; ring

private theorem cc_shift_inv [FT13ContactCobCtx] {N : ℕ} {a' a : ℂ → ℂ} {da : ℂ}
    (ha' : AnalyticAt ℂ a' 0) (ha : AnalyticAt ℂ a 0) (ha0 : a 0 ≠ 0)
    (hda : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N) :
    jetTrunc (N + 1) (fun ε => (a' ε)⁻¹ - (a ε)⁻¹) =
      (-(da / (a 0 * a 0))) • highestGenerator N := by
  have ha'0 : a' 0 = a 0 := cc_shift_eq_zero_at_zero hda
  have ha'ne : a' 0 ≠ 0 := ha'0.symm ▸ ha0
  have hev : (fun ε => (a' ε)⁻¹ - (a ε)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => -((a' ε - a ε) * ((a' ε)⁻¹ * (a ε)⁻¹)) := by
    filter_upwards [ha'.continuousAt.eventually_ne ha'ne, ha.continuousAt.eventually_ne ha0] with ε h1 h2
    field_simp [h1, h2]; ring
  have hinv_ana : AnalyticAt ℂ (fun ε => (a' ε)⁻¹ * (a ε)⁻¹) 0 :=
    (ha'.fun_inv ha'ne).fun_mul (ha.fun_inv ha0)
  rw [cc_jetTrunc_congr (N + 1) hev,
    cc_jetTrunc_neg (N + 1) ((ha'.fun_sub ha).fun_mul hinv_ana),
    cc_jetTrunc_mul (N + 1) (ha'.fun_sub ha) hinv_ana, hda,
    smul_mul_assoc, mul_comm (highestGenerator N), cc_jetTrunc_mul_highest N hinv_ana,
    smul_smul, ← neg_smul, ha'0]
  congr 1; field_simp [ha0]

private theorem cc_shift_div [FT13ContactCobCtx] {N : ℕ} {a' a b' b : ℂ → ℂ} {da db : ℂ}
    (ha' : AnalyticAt ℂ a' 0) (ha : AnalyticAt ℂ a 0)
    (hb' : AnalyticAt ℂ b' 0) (hb : AnalyticAt ℂ b 0) (hb0 : b 0 ≠ 0)
    (hda : jetTrunc (N + 1) (fun ε => a' ε - a ε) = da • highestGenerator N)
    (hdb : jetTrunc (N + 1) (fun ε => b' ε - b ε) = db • highestGenerator N) :
    jetTrunc (N + 1) (fun ε => a' ε / b' ε - a ε / b ε) =
      ((da * b 0 - a 0 * db) / (b 0 * b 0)) • highestGenerator N := by
  have hb'0 : b' 0 = b 0 := cc_shift_eq_zero_at_zero hdb
  have hb'ne : b' 0 ≠ 0 := hb'0.symm ▸ hb0
  have heq : (fun ε => a' ε / b' ε - a ε / b ε) = fun ε => a' ε * (b' ε)⁻¹ - a ε * (b ε)⁻¹ :=
    funext fun _ => by simp only [div_eq_mul_inv]
  rw [heq, cc_shift_mul ha' ha (hb'.fun_inv hb'ne) (hb.fun_inv hb0) hda (cc_shift_inv hb' hb hb0 hdb)]
  congr 1; field_simp [hb0]; ring

private def ccFlipKappaDeriv (u v : P9Pt) : P9Pt :=
  ![v 1, v 0, -(v 2 / (u 2 * u 2)), (v 3 * u 2 - u 3 * v 2) / (u 2 * u 2), v 4]

private def ccFlipPiDeriv (u v : P9Pt) : P9Pt :=
  ![(v 0 * u 4 - u 0 * v 4) / (u 4 * u 4),
    (v 1 * u 4 - u 1 * v 4) / (u 4 * u 4),
    v 2,
    -(v 0 + (v 2 * u 1 + u 2 * v 1) + (v 4 * u 3 + u 4 * v 3)),
    -(v 4 / (u 4 * u 4))]

private def ccTransitionDeriv (i j : K5Chart) (u v : P9Pt) : P9Pt :=
  let y := if i.2 = j.2 then u else k5FlipKappa u
  let vy := if i.2 = j.2 then v else ccFlipKappaDeriv u v
  if i.1 = j.1 then vy else ccFlipPiDeriv y vy

private theorem cc_flipKappa_analyticAt {u : P9Pt} (hu2 : u 2 ≠ 0) :
    AnalyticAt ℂ k5FlipKappa u := by
  have hpr : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) u := fun m =>
    (ContinuousLinearMap.proj (R := ℂ) m : P9Pt →L[ℂ] ℂ).analyticAt u
  refine AnalyticAt.pi fun d => ?_
  fin_cases d
  · exact hpr 1
  · exact hpr 0
  · exact (hpr 2).fun_inv hu2
  · exact (hpr 3).fun_div (hpr 2) hu2
  · exact hpr 4

private theorem cc_flipPi_analyticAt {u : P9Pt} (hu4 : u 4 ≠ 0) :
    AnalyticAt ℂ k5FlipPi u := by
  have hpr : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) u := fun m =>
    (ContinuousLinearMap.proj (R := ℂ) m : P9Pt →L[ℂ] ℂ).analyticAt u
  refine AnalyticAt.pi fun d => ?_
  fin_cases d
  · exact (hpr 0).fun_div (hpr 4) hu4
  · exact (hpr 1).fun_div (hpr 4) hu4
  · exact hpr 2
  · exact (((hpr 0).fun_add ((hpr 2).fun_mul (hpr 1))).fun_add ((hpr 4).fun_mul (hpr 3))).fun_neg
  · exact (hpr 4).fun_inv hu4

private theorem cc_k5Transition_analyticAt (i j : K5Chart) {z₀ : P9Pt} (hz : z₀ ∈ k5Overlap i j) :
    AnalyticAt ℂ (k5Transition i j) z₀ := by
  unfold k5Transition
  have hy_ana : AnalyticAt ℂ (fun x => if i.2 = j.2 then x else k5FlipKappa x) z₀ := by
    by_cases h2 : i.2 = j.2
    · simp only [h2, ↓reduceIte]; exact analyticAt_id
    · simp only [h2, ↓reduceIte]; exact cc_flipKappa_analyticAt (hz.2 h2)
  have hy4 : (if i.2 = j.2 then z₀ else k5FlipKappa z₀) 4 = z₀ 4 := by
    split_ifs <;> rfl
  by_cases h1 : i.1 = j.1
  · simp only [h1, ↓reduceIte]; exact hy_ana
  · simp only [h1, ↓reduceIte]
    exact AnalyticAt.comp (g := k5FlipPi) (f := fun x => if i.2 = j.2 then x else k5FlipKappa x)
      (cc_flipPi_analyticAt (hy4.symm ▸ hz.1 h1)) hy_ana

private theorem cc_transitionDeriv_alpha (i j : K5Chart) {u : P9Pt} (hu : u ∈ k5Overlap i j)
    (v : P9Pt) :
    k5Alpha (k5Transition i j u) (ccTransitionDeriv i j u v) = k5Multiplier i j u * k5Alpha u v := by
  have hkap : ∀ (w dw : P9Pt), w 2 ≠ 0 →
      k5Alpha (k5FlipKappa w) (ccFlipKappaDeriv w dw) = (w 2)⁻¹ * k5Alpha w dw := by
    intro w dw hw2
    simp only [k5Alpha, k5FlipKappa, ccFlipKappaDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
    field_simp [hw2]; ring
  have hpi : ∀ (w dw : P9Pt), w 4 ≠ 0 →
      k5Alpha (k5FlipPi w) (ccFlipPiDeriv w dw) = (w 4)⁻¹ * k5Alpha w dw := by
    intro w dw hw4
    simp only [k5Alpha, k5FlipPi, ccFlipPiDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
    field_simp [hw4]; ring
  unfold k5Transition ccTransitionDeriv k5Multiplier
  have hy4 : (if i.2 = j.2 then u else k5FlipKappa u) 4 = u 4 := by split_ifs <;> rfl
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte, one_mul]; exact hkap u v (hu.2 h2)
  · simp only [h1, h2, ↓reduceIte, mul_one]; exact hpi u v (hu.1 h1)
  · simp only [h1, h2, ↓reduceIte]
    rw [hpi _ _ (show (k5FlipKappa u) 4 ≠ 0 from hu.1 h1),
      hkap u v (hu.2 h2), show (k5FlipKappa u) 4 = u 4 from rfl]
    ring

private theorem cc_flipKappa_shift [FT13ContactCobCtx] (N : ℕ) {z_n z_t : ℂ → P9Pt} {δ : P9Pt}
    (hz_n : AnalyticAt ℂ z_n 0) (hz_t : AnalyticAt ℂ z_t 0) (ht2 : z_t 0 2 ≠ 0)
    (hsh : ∀ d : Fin 5, jetTrunc (N + 1) (fun ε => z_n ε d - z_t ε d) = δ d • highestGenerator N) :
    ∀ d : Fin 5,
      jetTrunc (N + 1) (fun ε => k5FlipKappa (z_n ε) d - k5FlipKappa (z_t ε) d) =
        ccFlipKappaDeriv (z_t 0) δ d • highestGenerator N := by
  intro d
  fin_cases d
  · exact hsh 1
  · exact hsh 0
  · exact cc_shift_inv (cc_analyticAt_apply hz_n 2) (cc_analyticAt_apply hz_t 2) ht2 (hsh 2)
  · exact cc_shift_div (cc_analyticAt_apply hz_n 3) (cc_analyticAt_apply hz_t 3)
      (cc_analyticAt_apply hz_n 2) (cc_analyticAt_apply hz_t 2) ht2 (hsh 3) (hsh 2)
  · exact hsh 4

private theorem cc_flipPi_shift [FT13ContactCobCtx] (N : ℕ) {z_n z_t : ℂ → P9Pt} {δ : P9Pt}
    (hz_n : AnalyticAt ℂ z_n 0) (hz_t : AnalyticAt ℂ z_t 0) (ht4 : z_t 0 4 ≠ 0)
    (hsh : ∀ d : Fin 5, jetTrunc (N + 1) (fun ε => z_n ε d - z_t ε d) = δ d • highestGenerator N) :
    ∀ d : Fin 5,
      jetTrunc (N + 1) (fun ε => k5FlipPi (z_n ε) d - k5FlipPi (z_t ε) d) =
        ccFlipPiDeriv (z_t 0) δ d • highestGenerator N := by
  intro d
  have an := fun m => cc_analyticAt_apply hz_n m
  have at' := fun m => cc_analyticAt_apply hz_t m
  fin_cases d
  · exact cc_shift_div (an 0) (at' 0) (an 4) (at' 4) ht4 (hsh 0) (hsh 4)
  · exact cc_shift_div (an 1) (at' 1) (an 4) (at' 4) ht4 (hsh 1) (hsh 4)
  · exact hsh 2
  · have h21 := cc_shift_mul (an 2) (at' 2) (an 1) (at' 1) (hsh 2) (hsh 1)
    have h43 := cc_shift_mul (an 4) (at' 4) (an 3) (at' 3) (hsh 4) (hsh 3)
    have h021 := cc_shift_add (an 0) (at' 0) ((an 2).fun_mul (an 1)) ((at' 2).fun_mul (at' 1))
      (hsh 0) h21
    have hall := cc_shift_add ((an 0).fun_add ((an 2).fun_mul (an 1)))
      ((at' 0).fun_add ((at' 2).fun_mul (at' 1))) ((an 4).fun_mul (an 3)) ((at' 4).fun_mul (at' 3))
      h021 h43
    exact cc_shift_neg (((an 0).fun_add ((an 2).fun_mul (an 1))).fun_add ((an 4).fun_mul (an 3)))
      (((at' 0).fun_add ((at' 2).fun_mul (at' 1))).fun_add ((at' 4).fun_mul (at' 3))) hall
  · exact cc_shift_inv (an 4) (at' 4) ht4 (hsh 4)

private theorem cc_k5Transition_shift [FT13ContactCobCtx] (N : ℕ) (i j : K5Chart) {z_n z_t : ℂ → P9Pt} {δ : P9Pt}
    (hz_n : AnalyticAt ℂ z_n 0) (hz_t : AnalyticAt ℂ z_t 0) (hov : z_t 0 ∈ k5Overlap i j)
    (hsh : ∀ d : Fin 5, jetTrunc (N + 1) (fun ε => z_n ε d - z_t ε d) = δ d • highestGenerator N) :
    ∀ d : Fin 5,
      jetTrunc (N + 1) (fun ε => k5Transition i j (z_n ε) d - k5Transition i j (z_t ε) d) =
        ccTransitionDeriv i j (z_t 0) δ d • highestGenerator N := by
  have hz0 : z_n 0 = z_t 0 := funext fun d => cc_shift_eq_zero_at_zero (hsh d)
  let yn : ℂ → P9Pt := fun ε => if i.2 = j.2 then z_n ε else k5FlipKappa (z_n ε)
  let yt : ℂ → P9Pt := fun ε => if i.2 = j.2 then z_t ε else k5FlipKappa (z_t ε)
  let δy : P9Pt := if i.2 = j.2 then δ else ccFlipKappaDeriv (z_t 0) δ
  have hyn_ana : AnalyticAt ℂ yn 0 := by
    by_cases h2 : i.2 = j.2
    · simpa only [yn, h2, ↓reduceIte] using hz_n
    · simp only [yn, h2, ↓reduceIte]
      exact AnalyticAt.comp (g := k5FlipKappa) (f := z_n)
        (hz0.symm ▸ cc_flipKappa_analyticAt (hov.2 h2)) hz_n
  have hyt_ana : AnalyticAt ℂ yt 0 := by
    by_cases h2 : i.2 = j.2
    · simpa only [yt, h2, ↓reduceIte] using hz_t
    · simp only [yt, h2, ↓reduceIte]
      exact AnalyticAt.comp (g := k5FlipKappa) (f := z_t)
        (cc_flipKappa_analyticAt (hov.2 h2)) hz_t
  have hsh_y : ∀ d : Fin 5, jetTrunc (N + 1) (fun ε => yn ε d - yt ε d) = δy d • highestGenerator N := by
    by_cases h2 : i.2 = j.2
    · simpa only [yn, yt, δy, h2, ↓reduceIte] using hsh
    · simpa only [yn, yt, δy, h2, ↓reduceIte] using cc_flipKappa_shift N hz_n hz_t (hov.2 h2) hsh
  have hyt4 : yt 0 4 = z_t 0 4 := by dsimp only [yt]; split_ifs <;> rfl
  intro d
  unfold k5Transition ccTransitionDeriv
  by_cases h1 : i.1 = j.1
  · simpa only [h1, ↓reduceIte] using hsh_y d
  · simpa only [h1, ↓reduceIte] using cc_flipPi_shift N hyn_ana hyt_ana (hyt4.symm ▸ hov.1 h1) hsh_y d

private theorem cc_p81ContactVector_analyticAt {h : P9Pt → ℂ} {w₀ : P9Pt}
    (hh : AnalyticAt ℂ h w₀) (d : Fin 5) :
    AnalyticAt ℂ (fun w => p81ContactVector h w d) w₀ := by
  have hpd : ∀ m : Fin 5, AnalyticAt ℂ (p9D m h) w₀ := fun m =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : P9Pt)).analyticAt _).comp
      (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : P9Pt))
      (f := fderiv ℂ h) hh.fderiv
  have hpr : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) w₀ := fun m =>
    (ContinuousLinearMap.proj (R := ℂ) m : P9Pt →L[ℂ] ℂ).analyticAt w₀
  fin_cases d
  · exact (hh.fun_sub ((hpr 2).fun_mul (hpd 2))).fun_sub ((hpr 3).fun_mul (hpd 3))
  · exact hpd 2
  · exact ((hpr 2).fun_mul (hpd 0)).fun_sub (hpd 1)
  · exact ((hpr 3).fun_mul (hpd 0)).fun_sub (hpd 4)
  · exact hpd 3

private theorem cc_graph_fderiv_lift [FT13ContactCobCtx] {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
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
    funext fun w => cc_jetLift_eq_sum (N + 1) (S.graph ch x w) ε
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

private theorem cc_graph_dir_deriv_analyticAt {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (ch : K5Chart) (l : ℕ) (e : Fin 2) {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    {u : K5Dir} (hu : u ∈ ball (0 : K5Dir) r_dir) :
    AnalyticAt ℂ (fun w : K5Dir =>
      fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph ch x w') l) w (Pi.single e 1)) u :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single e (1 : ℂ) : K5Dir)).analyticAt _).comp
    (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single e (1 : ℂ) : K5Dir))
    (f := fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph ch x w') l))
    (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p.1 p.2) l)
      (f := fun w' : K5Dir => (x, w'))
      (hG_ana ch l (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).fderiv

/-! ## Part 1: Contact-shift coboundary law (M1, modularized for low peak RAM) -/

private theorem cc_coboundary_phi_diff [FT13ContactCobCtx] {N : ℕ}
    (trial next : GenerationStage (N + 1))
    (i j : K5Chart) (H : P9Pt → ℂ)
    (hFin_t : IsFiniteContactStage trial) (hFin_n : IsFiniteContactStage next)
    (hRes_pt_t : ∀ i' j', ∀ z ∈ trial.overlap i' j',
      (fun d => residue (N + 1) (trial.point i' j' z d)) = k5Transition i' j' z)
    (hOv_sub : ∀ i' j', next.overlap i' j' ⊆ trial.overlap i' j')
    (hShift : ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
      next.point i j z d - trial.point i j z d =
        -(p81ContactVector H (k5Transition i j z) d) • highestGenerator N)
    (hH_ana : AnalyticOnNhd ℂ H (next.overlap j i))
    {z_t z_n : ℂ → P9Pt} {z₀ δz : P9Pt}
    (hz_t_ana : AnalyticAt ℂ z_t 0) (hz_n_ana : AnalyticAt ℂ z_n 0)
    (hz_t0 : z_t 0 = z₀) (hz_n0 : z_n 0 = z₀)
    (hz_shift : ∀ ε : ℂ, z_n ε = z_t ε + ε ^ (N + 1) • δz)
    (hz_prev : jetTruncVec N z_n = jetTruncVec N z_t)
    (hz_ov : z₀ ∈ next.overlap i j) (hz_k5 : z₀ ∈ k5Overlap i j)
    (hw_ov : k5Transition i j z₀ ∈ next.overlap j i) :
    let Φ_t : ℂ → P9Pt := fun ε => ft4PolyTransition trial.point ε i j (z_t ε)
    let Φ_n : ℂ → P9Pt := fun ε => ft4PolyTransition next.point ε i j (z_n ε)
    AnalyticAt ℂ Φ_t 0 ∧ AnalyticAt ℂ Φ_n 0 ∧
    ∀ d : Fin 5,
      jetTrunc (N + 1) (fun ε => Φ_n ε d - Φ_t ε d) =
        (ccTransitionDeriv i j z₀ δz d -
          p81ContactVector H (k5Transition i j z₀) d) • highestGenerator N := by
  intro Φ_t Φ_n
  let w₀ : P9Pt := k5Transition i j z₀
  have htr_ana : AnalyticAt ℂ (k5Transition i j) z₀ := cc_k5Transition_analyticAt i j hz_k5
  have hΦ_t_ana : AnalyticAt ℂ Φ_t 0 := AnalyticAt.pi fun d => by
    have hev : (fun ε => Φ_t ε d) =ᶠ[𝓝 (0 : ℂ)] fun ε =>
        ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.point i j (z_t ε) d) l * ε ^ l :=
      Filter.Eventually.of_forall fun ε => cc_jetLift_eq_sum (N + 1) _ ε
    refine AnalyticAt.congr (Finset.analyticAt_fun_sum _ fun l _ => ?_) hev.symm
    have hc := C_holo_osgood P9Pt (trial.overlap i j) _ (hFin_t.2.1 i j).1
      (hFin_t.2.2.2.2.1 i j d l) z₀ (hOv_sub i j hz_ov)
    exact (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l) (f := z_t)
      (hz_t0.symm ▸ hc) hz_t_ana).fun_mul (cc_analyticAt_id_pow l)
  have hΦ_n_ana : AnalyticAt ℂ Φ_n 0 := AnalyticAt.pi fun d => by
    have hev : (fun ε => Φ_n ε d) =ᶠ[𝓝 (0 : ℂ)] fun ε =>
        ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (next.point i j (z_n ε) d) l * ε ^ l :=
      Filter.Eventually.of_forall fun ε => cc_jetLift_eq_sum (N + 1) _ ε
    refine AnalyticAt.congr (Finset.analyticAt_fun_sum _ fun l _ => ?_) hev.symm
    have hc := C_holo_osgood P9Pt (next.overlap i j) _ (hFin_n.2.1 i j).1
      (hFin_n.2.2.2.2.1 i j d l) z₀ hz_ov
    exact (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (next.point i j u d) l) (f := z_n)
      (hz_n0.symm ▸ hc) hz_n_ana).fun_mul (cc_analyticAt_id_pow l)
  refine ⟨hΦ_t_ana, hΦ_n_ana, fun d => ?_⟩
  have hsplit : (fun ε => Φ_n ε d - Φ_t ε d) =
      fun ε => (ft4PolyTransition next.point ε i j (z_n ε) d -
          ft4PolyTransition trial.point ε i j (z_n ε) d) +
        (ft4PolyTransition trial.point ε i j (z_n ε) d -
          ft4PolyTransition trial.point ε i j (z_t ε) d) :=
    funext fun ε => by dsimp only [Φ_n, Φ_t]; ring
  have hpart1_ev : (fun ε => ft4PolyTransition next.point ε i j (z_n ε) d -
        ft4PolyTransition trial.point ε i j (z_n ε) d) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ε ^ (N + 1) * (-(p81ContactVector H (k5Transition i j (z_n ε)) d)) := by
    have hzn_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), z_n ε ∈ next.overlap i j :=
      hz_n_ana.continuousAt.eventually ((hFin_n.2.1 i j).1.mem_nhds (hz_n0.symm ▸ hz_ov))
    filter_upwards [hzn_ev] with ε hε
    change jetLift (N + 1) (next.point i j (z_n ε) d) ε -
      jetLift (N + 1) (trial.point i j (z_n ε) d) ε = _
    rw [← cc_jetLift_sub, hShift (z_n ε) hε d, cc_jetLift_highest]; ring
  have hX_ana : AnalyticAt ℂ (fun ε => -(p81ContactVector H (k5Transition i j (z_n ε)) d)) 0 := by
    have hH_at : AnalyticAt ℂ H w₀ := hH_ana w₀ hw_ov
    have hX_w : AnalyticAt ℂ (fun u => p81ContactVector H (k5Transition i j u) d) z₀ :=
      AnalyticAt.comp (g := fun w => p81ContactVector H w d) (f := k5Transition i j)
        (cc_p81ContactVector_analyticAt hH_at d) htr_ana
    exact (AnalyticAt.comp (g := fun u => p81ContactVector H (k5Transition i j u) d)
      (f := z_n) (hz_n0.symm ▸ hX_w) hz_n_ana).fun_neg
  have hpart1_ana : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j (z_n ε) d -
      ft4PolyTransition trial.point ε i j (z_n ε) d) 0 :=
    AnalyticAt.congr ((cc_analyticAt_id_pow (N + 1)).fun_mul hX_ana) hpart1_ev.symm
  have hpart1_jt : jetTrunc (N + 1) (fun ε => ft4PolyTransition next.point ε i j (z_n ε) d -
        ft4PolyTransition trial.point ε i j (z_n ε) d) =
      (-(p81ContactVector H w₀ d)) • highestGenerator N := by
    rw [cc_jetTrunc_congr (N + 1) hpart1_ev, cc_jetTrunc_highest_mul N hX_ana, hz_n0]
  have hc_ana : ∀ l : ℕ, AnalyticAt ℂ (fun u => jetCoeff (N + 1) (trial.point i j u d) l) z₀ :=
    fun l => C_holo_osgood P9Pt (trial.overlap i j) _ (hFin_t.2.1 i j).1
      (hFin_t.2.2.2.2.1 i j d l) z₀ (hOv_sub i j hz_ov)
  have hpart2_ev : (fun ε => ft4PolyTransition trial.point ε i j (z_n ε) d -
        ft4PolyTransition trial.point ε i j (z_t ε) d) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (k5Transition i j (z_n ε) d - k5Transition i j (z_t ε) d) +
        ∑ l ∈ Finset.Ico 1 (N + 2),
          (jetCoeff (N + 1) (trial.point i j (z_n ε) d) l -
            jetCoeff (N + 1) (trial.point i j (z_t ε) d) l) * ε ^ l := by
    have hzn_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), z_n ε ∈ trial.overlap i j :=
      hz_n_ana.continuousAt.eventually ((hFin_t.2.1 i j).1.mem_nhds (hz_n0.symm ▸ hOv_sub i j hz_ov))
    have hzt_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), z_t ε ∈ trial.overlap i j :=
      hz_t_ana.continuousAt.eventually ((hFin_t.2.1 i j).1.mem_nhds (hz_t0.symm ▸ hOv_sub i j hz_ov))
    filter_upwards [hzn_ev, hzt_ev] with ε hεn hεt
    change jetLift (N + 1) (trial.point i j (z_n ε) d) ε -
      jetLift (N + 1) (trial.point i j (z_t ε) d) ε = _
    rw [cc_jetLift_eq_sum (N + 1), cc_jetLift_eq_sum (N + 1),
      cc_sum_range_split_one, cc_sum_range_split_one,
      cc_jetCoeff_zero_eq_residue, cc_jetCoeff_zero_eq_residue,
      congrFun (hRes_pt_t i j (z_n ε) hεn) d, congrFun (hRes_pt_t i j (z_t ε) hεt) d]
    simp only [pow_zero, mul_one]
    have hsub_s : (∑ l ∈ Finset.Ico 1 (N + 2), jetCoeff (N + 1) (trial.point i j (z_n ε) d) l * ε ^ l) -
        (∑ l ∈ Finset.Ico 1 (N + 2), jetCoeff (N + 1) (trial.point i j (z_t ε) d) l * ε ^ l) =
        ∑ l ∈ Finset.Ico 1 (N + 2),
          (jetCoeff (N + 1) (trial.point i j (z_n ε) d) l -
            jetCoeff (N + 1) (trial.point i j (z_t ε) d) l) * ε ^ l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    linear_combination hsub_s
  have hdiff0_ana : AnalyticAt ℂ (fun ε => k5Transition i j (z_n ε) d - k5Transition i j (z_t ε) d) 0 :=
    (AnalyticAt.comp (g := fun u => k5Transition i j u d) (f := z_n)
      (hz_n0.symm ▸ cc_analyticAt_apply htr_ana d) hz_n_ana).fun_sub
      (AnalyticAt.comp (g := fun u => k5Transition i j u d) (f := z_t)
        (hz_t0.symm ▸ cc_analyticAt_apply htr_ana d) hz_t_ana)
  have hdiffl_ana : ∀ l : ℕ, AnalyticAt ℂ (fun ε =>
      jetCoeff (N + 1) (trial.point i j (z_n ε) d) l -
        jetCoeff (N + 1) (trial.point i j (z_t ε) d) l) 0 := fun l =>
    (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l) (f := z_n)
      (hz_n0.symm ▸ hc_ana l) hz_n_ana).fun_sub
      (AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l) (f := z_t)
        (hz_t0.symm ▸ hc_ana l) hz_t_ana)
  have hpart2_ana : AnalyticAt ℂ (fun ε => ft4PolyTransition trial.point ε i j (z_n ε) d -
      ft4PolyTransition trial.point ε i j (z_t ε) d) 0 :=
    AnalyticAt.congr (hdiff0_ana.fun_add (Finset.analyticAt_fun_sum _ fun l _ =>
      (hdiffl_ana l).fun_mul (cc_analyticAt_id_pow l))) hpart2_ev.symm
  have hz_sh_d : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => z_n ε m - z_t ε m) = δz m • highestGenerator N :=
    fun m => by
      have heq : (fun ε => z_n ε m - z_t ε m) = fun ε => ε ^ (N + 1) * δz m :=
        funext fun ε => by rw [hz_shift ε]; simp
      rw [heq, cc_jetTrunc_highest_mul N analyticAt_const]
  have hpart2_jt : jetTrunc (N + 1) (fun ε => ft4PolyTransition trial.point ε i j (z_n ε) d -
        ft4PolyTransition trial.point ε i j (z_t ε) d) =
      (ccTransitionDeriv i j z₀ δz d) • highestGenerator N := by
    rw [cc_jetTrunc_congr (N + 1) hpart2_ev,
      cc_jetTrunc_add (N + 1) hdiff0_ana (Finset.analyticAt_fun_sum _ fun l _ =>
        (hdiffl_ana l).fun_mul (cc_analyticAt_id_pow l)),
      cc_jetTrunc_sum (N + 1) _ _ fun l _ => (hdiffl_ana l).fun_mul (cc_analyticAt_id_pow l)]
    have hhi0 : ∑ l ∈ Finset.Ico 1 (N + 2),
        jetTrunc (N + 1) (fun ε => (jetCoeff (N + 1) (trial.point i j (z_n ε) d) l -
          jetCoeff (N + 1) (trial.point i j (z_t ε) d) l) * ε ^ l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        refine cc_jetTrunc_top_mul_pow_pos (Finset.mem_Ico.mp hl).1 (hdiffl_ana l) ?_
        have hcn : AnalyticAt ℂ (fun ε => jetCoeff (N + 1) (trial.point i j (z_n ε) d) l) 0 :=
          AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l) (f := z_n)
            (hz_n0.symm ▸ hc_ana l) hz_n_ana
        have hct : AnalyticAt ℂ (fun ε => jetCoeff (N + 1) (trial.point i j (z_t ε) d) l) 0 :=
          AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l) (f := z_t)
            (hz_t0.symm ▸ hc_ana l) hz_t_ana
        rw [cc_jetTrunc_sub N hcn hct]
        have hF : AnalyticAt ℂ (fun p' : ℂ × P9Pt => jetCoeff (N + 1) (trial.point i j p'.2 d) l)
            (0, z_n 0) :=
          AnalyticAt.comp (g := fun u => jetCoeff (N + 1) (trial.point i j u d) l)
            (f := Prod.snd) (hz_n0.symm ▸ hc_ana l) analyticAt_snd
        rw [C_6_jet_multivariate_comp_inner (Fin 5) N _ z_n z_t hz_n_ana hz_t_ana hF hz_prev, sub_self]
    rw [hhi0, add_zero]
    have hsh := cc_k5Transition_shift N i j hz_n_ana hz_t_ana (hz_t0.symm ▸ hz_k5) hz_sh_d d
    rwa [hz_t0] at hsh
  rw [hsplit, cc_jetTrunc_add (N + 1) hpart1_ana hpart2_ana, hpart1_jt, hpart2_jt, ← add_smul]
  congr 1; ring

private theorem cc_coboundary_rhs_jt [FT13ContactCobCtx] {N : ℕ}
    (trial next : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hGt_ana : ∀ ch k, AnalyticOnNhd ℂ
      (fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph ch p'.1 p'.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hGn_ana : ∀ ch k, AnalyticOnNhd ℂ
      (fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph ch p'.1 p'.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hRes_t : ∀ ch, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph ch x q) = ft2FlatScalar ch x q)
    (hRestr_G : ∀ x ∈ ball (0 : MPt) r_pt, ∀ ch : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph ch x q) = restriction N (trial.graph ch x q))
    (j : K5Chart) {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    {q' : K5Dir} (hq'_in : q' ∈ ball (0 : K5Dir) r_dir)
    {ψ_t ψ_n : ℂ → K5Dir} (hψ_t_ana : AnalyticAt ℂ ψ_t 0) (hψ_n_ana : AnalyticAt ℂ ψ_n 0)
    (hψ_t0 : ψ_t 0 = q') (hψ_n0 : ψ_n 0 = q')
    (hψ_prev : jetTruncVec N ψ_n = jetTruncVec N ψ_t) :
    let w₀ : P9Pt := k5Jet1 (ft2FlatScalar j x) q'
    jetTrunc (N + 1) (fun ε =>
        k5Alpha w₀ (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε)) -
        k5Alpha w₀ (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε))) =
      (jetCoeff (N + 1) (next.graph j x q') (N + 1) -
        jetCoeff (N + 1) (trial.graph j x q') (N + 1)) • highestGenerator N := by
  intro w₀
  let δG : K5Dir → ℂ := fun u =>
    jetCoeff (N + 1) (next.graph j x u) (N + 1) - jetCoeff (N + 1) (trial.graph j x u) (N + 1)
  have hδG_ana : AnalyticOnNhd ℂ δG (ball (0 : K5Dir) r_dir) := fun u hu =>
    (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph j p'.1 p'.2) (N + 1))
      (f := fun w : K5Dir => (x, w))
      (hGn_ana j (N + 1) (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).fun_sub
      (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph j p'.1 p'.2) (N + 1))
        (f := fun w : K5Dir => (x, w))
        (hGt_ana j (N + 1) (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id))
  have hlift_diff : ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ ε : ℂ,
      ft4GraphLift next.graph ε j x u = ft4GraphLift trial.graph ε j x u + ε ^ (N + 1) * δG u := by
    intro u hu ε
    change jetLift (N + 1) (next.graph j x u) ε =
      jetLift (N + 1) (trial.graph j x u) ε + ε ^ (N + 1) * δG u
    rw [cc_jetLift_eq_sum (N + 1), cc_jetLift_eq_sum (N + 1)]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlow : ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (next.graph j x u) l * ε ^ l =
        ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (trial.graph j x u) l * ε ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hle : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← cc_jetCoeff_restriction _ hle, ← cc_jetCoeff_restriction _ hle, hRestr_G x hx j u hu]
    rw [hlow]; dsimp only [δG]; ring
  have hfderiv_diff : ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ ε : ℂ,
      fderiv ℂ (ft4GraphLift next.graph ε j x) u (Pi.single 0 1) =
        fderiv ℂ (ft4GraphLift trial.graph ε j x) u (Pi.single 0 1) +
          ε ^ (N + 1) * fderiv ℂ δG u (Pi.single 0 1) := by
    intro u hu ε
    have hev : ft4GraphLift next.graph ε j x =ᶠ[𝓝 u]
        fun w => ft4GraphLift trial.graph ε j x w + ε ^ (N + 1) * δG w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun w hw => hlift_diff w hw ε
    rw [hev.fderiv_eq (𝕜 := ℂ)]
    have hd_t : DifferentiableAt ℂ (ft4GraphLift trial.graph ε j x) u := by
      have heq : ft4GraphLift trial.graph ε j x =
          fun w => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.graph j x w) l * ε ^ l :=
        funext fun w => cc_jetLift_eq_sum (N + 1) _ ε
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun l _ =>
        (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph j p'.1 p'.2) l)
          (f := fun w : K5Dir => (x, w))
          (hGt_ana j l (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).fun_mul
          analyticAt_const).differentiableAt
    rw [(hd_t.hasFDerivAt.fun_add ((hδG_ana u hu).differentiableAt.hasFDerivAt.const_mul (ε ^ (N + 1)))).fderiv]
    rfl
  let F_l : ℕ → K5Dir → ℂ := fun l u =>
    jetCoeff (N + 1) (trial.graph j x u) l +
      (w₀ 2 - u 0) * fderiv ℂ (fun w => jetCoeff (N + 1) (trial.graph j x w) l) u (Pi.single 0 1)
  have hF0_const : ∀ u ∈ ball (0 : K5Dir) r_dir,
      F_l 0 u + w₀ 3 * u 1 = x (p1Hat j.2, p1Hat j.1) + q' 0 * x (p1Other j.2, p1Hat j.1) := by
    intro u _hu
    have hev0 : (fun w => jetCoeff (N + 1) (trial.graph j x w) 0) = ft2FlatScalar j x :=
      funext fun w => by rw [cc_jetCoeff_zero_eq_residue, hRes_t j x hx w]
    have hfd_flat : ∀ w : K5Dir,
        fderiv ℂ (ft2FlatScalar j x) w (Pi.single 0 1) =
          x (p1Other j.2, p1Hat j.1) + w 1 * x (p1Other j.2, p1Other j.1) ∧
        fderiv ℂ (ft2FlatScalar j x) w (Pi.single 1 1) =
          x (p1Hat j.2, p1Other j.1) + w 0 * x (p1Other j.2, p1Other j.1) := fun w => by
      let π₀ := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ)
      let π₁ := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ)
      have hda := (((hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat j.2, p1Hat j.1)) w).fun_add
        (π₀.hasFDerivAt.mul_const (x (p1Other j.2, p1Hat j.1)))).fun_add
        (π₁.hasFDerivAt.mul_const (x (p1Hat j.2, p1Other j.1)))).fun_add
        ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const (x (p1Other j.2, p1Other j.1)))
      have heq : fderiv ℂ (ft2FlatScalar j x) w = _ := hda.fderiv
      constructor <;> (rw [heq]; simp [π₀, π₁]; ring)
    have hw2 : w₀ 2 = q' 0 := rfl
    have hw3 : w₀ 3 = -(x (p1Hat j.2, p1Other j.1) + q' 0 * x (p1Other j.2, p1Other j.1)) := by
      change -fderiv ℂ (ft2FlatScalar j x) q' (Pi.single 1 1) = _; rw [(hfd_flat q').2]
    have hu0 : jetCoeff (N + 1) (trial.graph j x u) 0 = ft2FlatScalar j x u := congrFun hev0 u
    dsimp only [F_l]
    rw [hu0, hev0, (hfd_flat u).1, hw2, hw3]
    unfold ft2FlatScalar; ring
  have hψ_n_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ψ_n ε ∈ ball (0 : K5Dir) r_dir :=
    hψ_n_ana.continuousAt.eventually (isOpen_ball.mem_nhds (hψ_n0.symm ▸ hq'_in))
  have hψ_t_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ψ_t ε ∈ ball (0 : K5Dir) r_dir :=
    hψ_t_ana.continuousAt.eventually (isOpen_ball.mem_nhds (hψ_t0.symm ▸ hq'_in))
  have hR_ev : (fun ε => k5Alpha w₀ (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε)) -
        k5Alpha w₀ (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε))) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ε ^ (N + 1) * (δG (ψ_n ε) + (w₀ 2 - ψ_n ε 0) * fderiv ℂ δG (ψ_n ε) (Pi.single 0 1)) +
        ∑ l ∈ Finset.Ico 1 (N + 2), (F_l l (ψ_n ε) - F_l l (ψ_t ε)) * ε ^ l := by
    filter_upwards [hψ_n_ev, hψ_t_ev] with ε hεn hεt
    have hRn_val : k5Alpha w₀ (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε)) =
        (∑ l ∈ Finset.range (N + 2), F_l l (ψ_n ε) * ε ^ l) + w₀ 3 * ψ_n ε 1 +
          ε ^ (N + 1) * (δG (ψ_n ε) + (w₀ 2 - ψ_n ε 0) * fderiv ℂ δG (ψ_n ε) (Pi.single 0 1)) := by
      have h1 : k5Alpha w₀ (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε)) =
          ft4GraphLift next.graph ε j x (ψ_n ε) +
          (w₀ 2 - ψ_n ε 0) * fderiv ℂ (ft4GraphLift next.graph ε j x) (ψ_n ε) (Pi.single 0 1) +
          w₀ 3 * ψ_n ε 1 := by simp [k5Alpha, k5Jet1]; ring
      rw [h1, hlift_diff (ψ_n ε) hεn ε, hfderiv_diff (ψ_n ε) hεn ε,
        cc_graph_fderiv_lift trial hGt_ana j hx hεn ε 0]
      unfold ft4GraphLift
      rw [cc_jetLift_eq_sum (N + 1)]
      have hsum_f : ∑ l ∈ Finset.range (N + 2), F_l l (ψ_n ε) * ε ^ l =
          (∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.graph j x (ψ_n ε)) l * ε ^ l) +
          (w₀ 2 - ψ_n ε 0) *
            ∑ l ∈ Finset.range (N + 2),
              fderiv ℂ (fun w => jetCoeff (N + 1) (trial.graph j x w) l) (ψ_n ε) (Pi.single 0 1) * ε ^ l := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by dsimp only [F_l]; ring
      rw [hsum_f]; ring
    have hRt_val : k5Alpha w₀ (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε)) =
        (∑ l ∈ Finset.range (N + 2), F_l l (ψ_t ε) * ε ^ l) + w₀ 3 * ψ_t ε 1 := by
      have h1 : k5Alpha w₀ (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε)) =
          ft4GraphLift trial.graph ε j x (ψ_t ε) +
          (w₀ 2 - ψ_t ε 0) * fderiv ℂ (ft4GraphLift trial.graph ε j x) (ψ_t ε) (Pi.single 0 1) +
          w₀ 3 * ψ_t ε 1 := by simp [k5Alpha, k5Jet1]; ring
      rw [h1, cc_graph_fderiv_lift trial hGt_ana j hx hεt ε 0]
      unfold ft4GraphLift
      rw [cc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ => by dsimp only [F_l]; ring
    rw [hRn_val, hRt_val, cc_sum_range_split_one, cc_sum_range_split_one]
    simp only [pow_zero, mul_one]
    have hc0 : F_l 0 (ψ_n ε) + w₀ 3 * ψ_n ε 1 = F_l 0 (ψ_t ε) + w₀ 3 * ψ_t ε 1 :=
      (hF0_const (ψ_n ε) hεn).trans (hF0_const (ψ_t ε) hεt).symm
    have hsub_s : (∑ l ∈ Finset.Ico 1 (N + 2), F_l l (ψ_n ε) * ε ^ l) -
        (∑ l ∈ Finset.Ico 1 (N + 2), F_l l (ψ_t ε) * ε ^ l) =
        ∑ l ∈ Finset.Ico 1 (N + 2), (F_l l (ψ_n ε) - F_l l (ψ_t ε)) * ε ^ l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    linear_combination hc0 + hsub_s
  have hFl_ana : ∀ l : ℕ, AnalyticAt ℂ (F_l l) q' := fun l =>
    (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph j p'.1 p'.2) l)
      (f := fun w : K5Dir => (x, w))
      (hGt_ana j l (x, q') ⟨hx, hq'_in⟩) (analyticAt_const.prod analyticAt_id)).fun_add
      ((analyticAt_const.fun_sub ((ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ).analyticAt q')).fun_mul
        (cc_graph_dir_deriv_analyticAt trial hGt_ana j l 0 hx hq'_in))
  have hδ_term_ana : AnalyticAt ℂ (fun ε =>
      δG (ψ_n ε) + (w₀ 2 - ψ_n ε 0) * fderiv ℂ δG (ψ_n ε) (Pi.single 0 1)) 0 := by
    have hd_δ : AnalyticAt ℂ (fun u => fderiv ℂ δG u (Pi.single 0 1)) q' :=
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir)).analyticAt _).comp
        (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : K5Dir))
        (f := fderiv ℂ δG) (hδG_ana q' hq'_in).fderiv
    exact (AnalyticAt.comp (g := δG) (f := ψ_n) (hψ_n0.symm ▸ hδG_ana q' hq'_in) hψ_n_ana).fun_add
      ((analyticAt_const.fun_sub (cc_analyticAt_apply hψ_n_ana 0)).fun_mul
        (AnalyticAt.comp (g := fun u => fderiv ℂ δG u (Pi.single 0 1)) (f := ψ_n)
          (hψ_n0.symm ▸ hd_δ) hψ_n_ana))
  have hFl_diff_ana : ∀ l : ℕ, AnalyticAt ℂ (fun ε => F_l l (ψ_n ε) - F_l l (ψ_t ε)) 0 := fun l =>
    (AnalyticAt.comp (g := F_l l) (f := ψ_n) (hψ_n0.symm ▸ hFl_ana l) hψ_n_ana).fun_sub
      (AnalyticAt.comp (g := F_l l) (f := ψ_t) (hψ_t0.symm ▸ hFl_ana l) hψ_t_ana)
  rw [cc_jetTrunc_congr (N + 1) hR_ev,
    cc_jetTrunc_add (N + 1) ((cc_analyticAt_id_pow (N + 1)).fun_mul hδ_term_ana)
      (Finset.analyticAt_fun_sum _ fun l _ => (hFl_diff_ana l).fun_mul (cc_analyticAt_id_pow l)),
    cc_jetTrunc_sum (N + 1) _ _ fun l _ => (hFl_diff_ana l).fun_mul (cc_analyticAt_id_pow l),
    cc_jetTrunc_highest_mul N hδ_term_ana]
  have hhi0 : ∑ l ∈ Finset.Ico 1 (N + 2),
      jetTrunc (N + 1) (fun ε => (F_l l (ψ_n ε) - F_l l (ψ_t ε)) * ε ^ l) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      refine cc_jetTrunc_top_mul_pow_pos (Finset.mem_Ico.mp hl).1 (hFl_diff_ana l) ?_
      have hfn : AnalyticAt ℂ (fun ε => F_l l (ψ_n ε)) 0 :=
        AnalyticAt.comp (g := F_l l) (f := ψ_n) (hψ_n0.symm ▸ hFl_ana l) hψ_n_ana
      have hft : AnalyticAt ℂ (fun ε => F_l l (ψ_t ε)) 0 :=
        AnalyticAt.comp (g := F_l l) (f := ψ_t) (hψ_t0.symm ▸ hFl_ana l) hψ_t_ana
      rw [cc_jetTrunc_sub N hfn hft]
      have hF : AnalyticAt ℂ (fun p' : ℂ × K5Dir => F_l l p'.2) (0, ψ_n 0) :=
        AnalyticAt.comp (g := F_l l) (f := Prod.snd) (hψ_n0.symm ▸ hFl_ana l) analyticAt_snd
      rw [C_6_jet_multivariate_comp_inner (Fin 2) N _ ψ_n ψ_t hψ_n_ana hψ_t_ana hF hψ_prev, sub_self]
  have hw2 : w₀ 2 = q' 0 := rfl
  rw [hhi0, add_zero, hψ_n0, hw2, sub_self, zero_mul, add_zero]

/-- **Contact-shift coboundary law (M1)**: when `next` and `trial` agree through order `N` on
graphs (`restriction N`) and satisfy `next.point - trial.point = -X_H • highestGenerator N` on
`next.overlap`, the top-order (`N + 1`) graph difference `δG` satisfies
`k5Multiplier i j z₀ * δG i x q - δG j x q' = H i j w₀`. -/
private theorem ft13_contact_shift_coboundary [FT13ContactCobCtx] {N : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir : ℝ} (_hrpt : 0 < r_pt) (hrdir : 1 < r_dir)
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
    (_hRes_n : ∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph i x q) = ft2FlatScalar i x q)
    (hRestr_G : ∀ x ∈ ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph i x q) = restriction N (trial.graph i x q))
    (hRes_pt_t : ∀ i j, ∀ z ∈ trial.overlap i j,
      (fun d => residue (N + 1) (trial.point i j z d)) = k5Transition i j z)
    (hOv_sub : ∀ i j, next.overlap i j ⊆ trial.overlap i j)
    {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    (σ τ : P1P1Chart) (H : P9Pt → ℂ)
    (hShift : ∀ z ∈ next.overlap σ.swap τ.swap, ∀ d : Fin 5,
      next.point σ.swap τ.swap z d - trial.point σ.swap τ.swap z d =
        -(p81ContactVector H (k5Transition σ.swap τ.swap z) d) • highestGenerator N)
    (hH_ana : AnalyticOnNhd ℂ H (next.overlap τ.swap σ.swap))
    {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap r_dir σ τ)
    (hz_ov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ next.overlap σ.swap τ.swap)
    (hz_k5 : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap)
    (hw_ov : k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) ∈
      next.overlap τ.swap σ.swap) :
    let i := σ.swap
    let j := τ.swap
    let q : K5Dir := ![p.1, p.2]
    let q' : K5Dir := ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2]
    let z₀ : P9Pt := k5Jet1 (ft2FlatScalar i x) q
    k5Multiplier i j z₀ *
        (jetCoeff (N + 1) (next.graph i x q) (N + 1) -
          jetCoeff (N + 1) (trial.graph i x q) (N + 1)) -
      (jetCoeff (N + 1) (next.graph j x q') (N + 1) -
        jetCoeff (N + 1) (trial.graph j x q') (N + 1)) =
      H (k5Transition i j z₀) := by
  have hrdir0 : 0 < r_dir := zero_lt_one.trans hrdir
  let i : K5Chart := σ.swap
  let j : K5Chart := τ.swap
  let q : K5Dir := ![p.1, p.2]
  let q' : K5Dir := ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2]
  let z₀ : P9Pt := k5Jet1 (ft2FlatScalar i x) q
  let w₀ : P9Pt := k5Transition i j z₀
  let δG : K5Chart → K5Dir → ℂ := fun ch u =>
    jetCoeff (N + 1) (next.graph ch x u) (N + 1) - jetCoeff (N + 1) (trial.graph ch x u) (N + 1)
  have hGt_ana : ∀ ch k, AnalyticOnNhd ℂ
      (fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph ch p'.1 p'.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun ch k =>
    C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_t_hol ch k)
  have hGn_ana : ∀ ch k, AnalyticOnNhd ℂ
      (fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph ch p'.1 p'.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun ch k =>
    C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_n_hol ch k)
  have hq_in : q ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff hrdir0).2 fun m => by fin_cases m <;> [exact hp.1.1; exact hp.2.1]
  have hq'_in : q' ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff hrdir0).2 fun m => ?_
    fin_cases m
    · dsimp only [q', p1p1Coord, p1FactorCoord]
      by_cases h1 : σ.1 = τ.1
      · simp [h1, hp.1.1]
      · change ‖if σ.1 = τ.1 then p.1 else p.1⁻¹‖ < r_dir
        simp only [h1, ↓reduceIte]
        rw [norm_inv, ← inv_inv r_dir]
        have hlt := hp.1.2 h1
        exact (inv_lt_inv₀ ((inv_pos.mpr hrdir0).trans hlt) (inv_pos.mpr hrdir0)).2 hlt
    · dsimp only [q', p1p1Coord, p1FactorCoord]
      by_cases h2 : σ.2 = τ.2
      · simp [h2, hp.2.1]
      · change ‖if σ.2 = τ.2 then p.2 else p.2⁻¹‖ < r_dir
        simp only [h2, ↓reduceIte]
        rw [norm_inv, ← inv_inv r_dir]
        have hlt := hp.2.2 h2
        exact (inv_lt_inv₀ ((inv_pos.mpr hrdir0).trans hlt) (inv_pos.mpr hrdir0)).2 hlt
  have hδG_ana : ∀ ch, AnalyticOnNhd ℂ (δG ch) (ball (0 : K5Dir) r_dir) := fun ch u hu =>
    (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (next.graph ch p'.1 p'.2) (N + 1))
      (f := fun w : K5Dir => (x, w))
      (hGn_ana ch (N + 1) (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).fun_sub
      (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph ch p'.1 p'.2) (N + 1))
        (f := fun w : K5Dir => (x, w))
        (hGt_ana ch (N + 1) (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id))
  have hlift_diff : ∀ ch, ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ ε : ℂ,
      ft4GraphLift next.graph ε ch x u =
        ft4GraphLift trial.graph ε ch x u + ε ^ (N + 1) * δG ch u := by
    intro ch u hu ε
    change jetLift (N + 1) (next.graph ch x u) ε =
      jetLift (N + 1) (trial.graph ch x u) ε + ε ^ (N + 1) * δG ch u
    rw [cc_jetLift_eq_sum (N + 1), cc_jetLift_eq_sum (N + 1)]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlow : ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (next.graph ch x u) l * ε ^ l =
        ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (trial.graph ch x u) l * ε ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hle : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← cc_jetCoeff_restriction _ hle, ← cc_jetCoeff_restriction _ hle, hRestr_G x hx ch u hu]
    rw [hlow]; dsimp only [δG]; ring
  have hfderiv_diff : ∀ ch, ∀ u ∈ ball (0 : K5Dir) r_dir, ∀ ε : ℂ, ∀ e : Fin 2,
      fderiv ℂ (ft4GraphLift next.graph ε ch x) u (Pi.single e 1) =
        fderiv ℂ (ft4GraphLift trial.graph ε ch x) u (Pi.single e 1) +
          ε ^ (N + 1) * fderiv ℂ (δG ch) u (Pi.single e 1) := by
    intro ch u hu ε e
    have hev : ft4GraphLift next.graph ε ch x =ᶠ[𝓝 u]
        fun w => ft4GraphLift trial.graph ε ch x w + ε ^ (N + 1) * δG ch w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun w hw => hlift_diff ch w hw ε
    rw [hev.fderiv_eq (𝕜 := ℂ)]
    have hd_t : DifferentiableAt ℂ (ft4GraphLift trial.graph ε ch x) u := by
      have heq : ft4GraphLift trial.graph ε ch x =
          fun w => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.graph ch x w) l * ε ^ l :=
        funext fun w => cc_jetLift_eq_sum (N + 1) _ ε
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun l _ =>
        (AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (trial.graph ch p'.1 p'.2) l)
          (f := fun w : K5Dir => (x, w))
          (hGt_ana ch l (x, u) ⟨hx, hu⟩) (analyticAt_const.prod analyticAt_id)).fun_mul
          analyticAt_const).differentiableAt
    rw [(hd_t.hasFDerivAt.fun_add ((hδG_ana ch u hu).differentiableAt.hasFDerivAt.const_mul (ε ^ (N + 1)))).fderiv]
    rfl
  let z_t : ℂ → P9Pt := fun ε => k5Jet1 (ft4GraphLift trial.graph ε i x) q
  let z_n : ℂ → P9Pt := fun ε => k5Jet1 (ft4GraphLift next.graph ε i x) q
  let δz_i : P9Pt :=
    ![δG i q - q 0 * fderiv ℂ (δG i) q (Pi.single 0 1),
      fderiv ℂ (δG i) q (Pi.single 0 1), 0, -fderiv ℂ (δG i) q (Pi.single 1 1), 0]
  have hz_shift : ∀ ε : ℂ, z_n ε = z_t ε + ε ^ (N + 1) • δz_i := fun ε => by
    funext d; fin_cases d
    · change ft4GraphLift next.graph ε i x q -
          q 0 * fderiv ℂ (ft4GraphLift next.graph ε i x) q (Pi.single 0 1) =
        (ft4GraphLift trial.graph ε i x q -
          q 0 * fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 0 1)) +
        ε ^ (N + 1) * (δG i q - q 0 * fderiv ℂ (δG i) q (Pi.single 0 1))
      rw [hlift_diff i q hq_in ε, hfderiv_diff i q hq_in ε 0]; ring
    · change fderiv ℂ (ft4GraphLift next.graph ε i x) q (Pi.single 0 1) =
        fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 0 1) +
        ε ^ (N + 1) * fderiv ℂ (δG i) q (Pi.single 0 1)
      rw [hfderiv_diff i q hq_in ε 0]
    · simp [z_n, z_t, k5Jet1, δz_i]
    · change -fderiv ℂ (ft4GraphLift next.graph ε i x) q (Pi.single 1 1) =
        -fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 1 1) +
        ε ^ (N + 1) * (-fderiv ℂ (δG i) q (Pi.single 1 1))
      rw [hfderiv_diff i q hq_in ε 1]; ring
    · simp [z_n, z_t, k5Jet1, δz_i]
  have hz_t0 : z_t 0 = z₀ := by
    have heq : ft4GraphLift trial.graph 0 i x = ft2FlatScalar i x := funext fun u => by
      change jetLift (N + 1) (trial.graph i x u) 0 = ft2FlatScalar i x u
      rw [cc_jetLift_zero, hRes_t i x hx u]
    simp [z_t, z₀, heq]
  have hz_n0 : z_n 0 = z₀ := by
    rw [hz_shift 0, zero_pow (Nat.succ_ne_zero N), zero_smul, add_zero, hz_t0]
  have hz_t_ana : AnalyticAt ℂ z_t 0 := AnalyticAt.pi fun d => by
    have heq_f : ∀ ε : ℂ, ft4GraphLift trial.graph ε i x q =
        ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.graph i x q) l * ε ^ l :=
      fun ε => cc_jetLift_eq_sum (N + 1) _ ε
    fin_cases d
    · change AnalyticAt ℂ (fun ε => ft4GraphLift trial.graph ε i x q -
        q 0 * fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 0 1)) 0
      simp_rw [heq_f, cc_graph_fderiv_lift trial hGt_ana i hx hq_in _ 0]
      exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)).fun_sub
        (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun l _ =>
          analyticAt_const.fun_mul (cc_analyticAt_id_pow l)))
    · change AnalyticAt ℂ (fun ε => fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 0 1)) 0
      simp_rw [cc_graph_fderiv_lift trial hGt_ana i hx hq_in _ 0]
      exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)
    · exact analyticAt_const
    · change AnalyticAt ℂ (fun ε => -fderiv ℂ (ft4GraphLift trial.graph ε i x) q (Pi.single 1 1)) 0
      simp_rw [cc_graph_fderiv_lift trial hGt_ana i hx hq_in _ 1]
      exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)).fun_neg
    · exact analyticAt_const
  have hz_n_ana : AnalyticAt ℂ z_n 0 := by
    have heq : z_n = fun ε => z_t ε + ε ^ (N + 1) • δz_i := funext hz_shift
    rw [heq]; exact hz_t_ana.fun_add ((cc_analyticAt_id_pow (N + 1)).fun_smul analyticAt_const)
  have hz_prev : jetTruncVec N z_n = jetTruncVec N z_t := by
    funext d; unfold jetTruncVec
    have heq : (fun ε => z_n ε d) = fun ε => z_t ε d + ε ^ (N + 1) * δz_i d :=
      funext fun ε => by rw [hz_shift ε]; rfl
    rw [heq, cc_jetTrunc_add N (cc_analyticAt_apply hz_t_ana d)
        ((cc_analyticAt_id_pow (N + 1)).fun_mul analyticAt_const),
      cc_jetTrunc_mul N (cc_analyticAt_id_pow (N + 1)) analyticAt_const, cc_jetTrunc_pow N (N + 1),
      parameter_pow_succ, zero_mul, add_zero]
  let Φ_t : ℂ → P9Pt := fun ε => ft4PolyTransition trial.point ε i j (z_t ε)
  let Φ_n : ℂ → P9Pt := fun ε => ft4PolyTransition next.point ε i j (z_n ε)
  let ψ_t : ℂ → K5Dir := fun ε => ![Φ_t ε 2, Φ_t ε 4]
  let ψ_n : ℂ → K5Dir := fun ε => ![Φ_n ε 2, Φ_n ε 4]
  have hPhi := cc_coboundary_phi_diff trial next i j H hFin_t hFin_n hRes_pt_t hOv_sub hShift hH_ana
    hz_t_ana hz_n_ana hz_t0 hz_n0 hz_shift hz_prev hz_ov hz_k5 hw_ov
  have hΦ_t_ana : AnalyticAt ℂ Φ_t 0 := hPhi.1
  have hΦ_n_ana : AnalyticAt ℂ Φ_n 0 := hPhi.2.1
  have hΦ_diff : ∀ d : Fin 5, jetTrunc (N + 1) (fun ε => Φ_n ε d - Φ_t ε d) =
      (ccTransitionDeriv i j z₀ δz_i d - p81ContactVector H w₀ d) • highestGenerator N :=
    hPhi.2.2
  have hψ_t_ana : AnalyticAt ℂ ψ_t 0 := AnalyticAt.pi fun m => by
    fin_cases m <;> [exact cc_analyticAt_apply hΦ_t_ana 2; exact cc_analyticAt_apply hΦ_t_ana 4]
  have hψ_n_ana : AnalyticAt ℂ ψ_n 0 := AnalyticAt.pi fun m => by
    fin_cases m <;> [exact cc_analyticAt_apply hΦ_n_ana 2; exact cc_analyticAt_apply hΦ_n_ana 4]
  have hΦ_t0 : Φ_t 0 = w₀ := funext fun d => by
    change jetLift (N + 1) (trial.point i j (z_t 0) d) 0 = w₀ d
    rw [hz_t0, cc_jetLift_zero]; exact congrFun (hRes_pt_t i j z₀ (hOv_sub i j hz_ov)) d
  have hΦ_n0 : Φ_n 0 = w₀ := funext fun d =>
    (cc_shift_eq_zero_at_zero (hΦ_diff d)).trans (congrFun hΦ_t0 d)
  have hw₀_24 : ![w₀ 2, w₀ 4] = q' := by
    have hz2 : z₀ 2 = p.1 := rfl
    have hz4 : z₀ 4 = p.2 := rfl
    funext m; fin_cases m
    · change k5Transition σ.swap τ.swap z₀ 2 = (p1p1Coord σ τ p).1
      rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
        simp [k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord, hz2, hz4]
    · change k5Transition σ.swap τ.swap z₀ 4 = (p1p1Coord σ τ p).2
      rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
        simp [k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord, hz2, hz4]
  have hψ_t0 : ψ_t 0 = q' := by simp [ψ_t, hΦ_t0, hw₀_24]
  have hψ_n0 : ψ_n 0 = q' := by simp [ψ_n, hΦ_n0, hw₀_24]
  have hw₀_jet : w₀ = k5Jet1 (ft2FlatScalar j x) q' := funext fun d => by
    have hr := congrArg (residue (N + 1)) (hLaw_t x hx σ τ p hp d)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    have heq_j : ft4GraphLift trial.graph 0 j x = ft2FlatScalar j x := funext fun u => by
      change jetLift (N + 1) (trial.graph j x u) 0 = ft2FlatScalar j x u
      rw [cc_jetLift_zero, hRes_t j x hx u]
    have hL : Φ_t 0 d = w₀ d := congrFun hΦ_t0 d
    have hR : k5DirProj (ft4PolyTransition trial.point 0 i j) (ft4GraphLift trial.graph 0 i x) q = q' := hψ_t0
    change Φ_t 0 d = k5Jet1 (ft4GraphLift trial.graph 0 j x)
      (k5DirProj (ft4PolyTransition trial.point 0 i j) (ft4GraphLift trial.graph 0 i x) q) d at hr
    rw [hL, heq_j, hR] at hr; exact hr
  have hψ_prev : jetTruncVec N ψ_n = jetTruncVec N ψ_t := by
    have hprev_d : ∀ d : Fin 5, jetTrunc N (fun ε => Φ_n ε d) = jetTrunc N (fun ε => Φ_t ε d) := fun d => by
      have hr := congrArg (restriction N) (hΦ_diff d)
      rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), map_smul, highestGenerator, map_pow,
        restriction_parameter, parameter_pow_succ, smul_zero,
        cc_jetTrunc_sub N (cc_analyticAt_apply hΦ_n_ana d) (cc_analyticAt_apply hΦ_t_ana d)] at hr
      exact sub_eq_zero.mp hr
    funext m; fin_cases m <;> [exact hprev_d 2; exact hprev_d 4]
  have hLHS_alpha : jetTrunc (N + 1) (fun ε => k5Alpha w₀ (Φ_n ε) - k5Alpha w₀ (Φ_t ε)) =
      (k5Multiplier i j z₀ * δG i q - H w₀) • highestGenerator N := by
    have heq : (fun ε => k5Alpha w₀ (Φ_n ε) - k5Alpha w₀ (Φ_t ε)) =
        fun ε => (Φ_n ε 0 - Φ_t ε 0) + w₀ 2 * (Φ_n ε 1 - Φ_t ε 1) + w₀ 3 * (Φ_n ε 4 - Φ_t ε 4) :=
      funext fun ε => by simp [k5Alpha]; ring
    have hd_ana : ∀ d : Fin 5, AnalyticAt ℂ (fun ε => Φ_n ε d - Φ_t ε d) 0 := fun d =>
      (cc_analyticAt_apply hΦ_n_ana d).fun_sub (cc_analyticAt_apply hΦ_t_ana d)
    rw [heq, cc_jetTrunc_add (N + 1) ((hd_ana 0).fun_add (analyticAt_const.fun_mul (hd_ana 1)))
        (analyticAt_const.fun_mul (hd_ana 4)),
      cc_jetTrunc_add (N + 1) (hd_ana 0) (analyticAt_const.fun_mul (hd_ana 1)),
      cc_jetTrunc_mul (N + 1) analyticAt_const (hd_ana 1),
      cc_jetTrunc_mul (N + 1) analyticAt_const (hd_ana 4),
      cc_jetTrunc_const, cc_jetTrunc_const, hΦ_diff 0, hΦ_diff 1, hΦ_diff 4]
    have halpha_z : k5Alpha z₀ δz_i = δG i q := by
      have hz2 : z₀ 2 = q 0 := rfl
      simp [k5Alpha, δz_i, hz2]
    have h1 : k5Alpha w₀ (ccTransitionDeriv i j z₀ δz_i) = k5Multiplier i j z₀ * δG i q := by
      rw [← halpha_z]; exact cc_transitionDeriv_alpha i j hz_k5 δz_i
    have h2 : k5Alpha w₀ (p81ContactVector H w₀) = H w₀ := by
      simp [k5Alpha, p81ContactVector]; ring
    have hcomb : (ccTransitionDeriv i j z₀ δz_i 0 - p81ContactVector H w₀ 0) +
        w₀ 2 * (ccTransitionDeriv i j z₀ δz_i 1 - p81ContactVector H w₀ 1) +
        w₀ 3 * (ccTransitionDeriv i j z₀ δz_i 4 - p81ContactVector H w₀ 4) =
        k5Multiplier i j z₀ * δG i q - H w₀ := by
      simp only [k5Alpha] at h1 h2; linear_combination h1 - h2
    rw [← hcomb]; simp only [Algebra.smul_def, map_add, map_sub, map_mul]; ring
  let R_n : ℂ → ℂ := fun ε => k5Alpha w₀ (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε))
  let R_t : ℂ → ℂ := fun ε => k5Alpha w₀ (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε))
  have hR_eq_L : jetTrunc (N + 1) (fun ε => k5Alpha w₀ (Φ_n ε) - k5Alpha w₀ (Φ_t ε)) =
      jetTrunc (N + 1) (fun ε => R_n ε - R_t ε) := by
    have hK_ana : ∀ (S : GenerationStage (N + 1)),
        (∀ ch k, AnalyticOnNhd ℂ (fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p'.1 p'.2) k)
          (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
        ∀ (ψ : ℂ → K5Dir), AnalyticAt ℂ ψ 0 → ψ 0 = q' →
        ∀ d : Fin 5, AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift S.graph ε j x) (ψ ε) d) 0 := by
      intro S hSa ψ hψa hψ0 d
      have hψ_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ψ ε ∈ ball (0 : K5Dir) r_dir :=
        hψa.continuousAt.eventually (isOpen_ball.mem_nhds (hψ0.symm ▸ hq'_in))
      have hG_q' : ∀ l, AnalyticAt ℂ (fun w : K5Dir => jetCoeff (N + 1) (S.graph j x w) l) q' := fun l =>
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff (N + 1) (S.graph j p'.1 p'.2) l)
          (f := fun w : K5Dir => (x, w))
          (hSa j l (x, q') ⟨hx, hq'_in⟩) (analyticAt_const.prod analyticAt_id)
      fin_cases d
      · have h0_ana : AnalyticAt ℂ (fun ε =>
            ∑ l ∈ Finset.range (N + 2),
              (jetCoeff (N + 1) (S.graph j x (ψ ε)) l -
                ψ ε 0 * fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) (ψ ε) (Pi.single 0 1)) *
                ε ^ l) 0 :=
          Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
            ((AnalyticAt.comp (g := fun w : K5Dir => jetCoeff (N + 1) (S.graph j x w) l)
                (f := ψ) (hψ0.symm ▸ hG_q' l) hψa).fun_sub
              ((cc_analyticAt_apply hψa 0).fun_mul
                (AnalyticAt.comp (g := fun w : K5Dir =>
                    fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) w (Pi.single 0 1))
                  (f := ψ) (hψ0.symm ▸ cc_graph_dir_deriv_analyticAt S hSa j l 0 hx hq'_in) hψa))).fun_mul
              (cc_analyticAt_id_pow l)
        refine h0_ana.congr (hψ_ev.mono fun ε hε => ?_)
        change _ = ft4GraphLift S.graph ε j x (ψ ε) -
          ψ ε 0 * fderiv ℂ (ft4GraphLift S.graph ε j x) (ψ ε) (Pi.single 0 1)
        rw [cc_graph_fderiv_lift S hSa j hx hε ε 0]; unfold ft4GraphLift
        rw [cc_jetLift_eq_sum (N + 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      · have h1_ana : AnalyticAt ℂ (fun ε =>
            ∑ l ∈ Finset.range (N + 2),
              fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) (ψ ε) (Pi.single 0 1) * ε ^ l) 0 :=
          Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
            (AnalyticAt.comp (g := fun w : K5Dir =>
                fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) w (Pi.single 0 1))
              (f := ψ) (hψ0.symm ▸ cc_graph_dir_deriv_analyticAt S hSa j l 0 hx hq'_in) hψa).fun_mul
              (cc_analyticAt_id_pow l)
        exact h1_ana.congr (hψ_ev.mono fun ε hε => (cc_graph_fderiv_lift S hSa j hx hε ε 0).symm)
      · exact cc_analyticAt_apply hψa 0
      · have h3_ana : AnalyticAt ℂ (fun ε =>
            -(∑ l ∈ Finset.range (N + 2),
              fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) (ψ ε) (Pi.single 1 1) * ε ^ l)) 0 :=
          (Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
            (AnalyticAt.comp (g := fun w : K5Dir =>
                fderiv ℂ (fun w' => jetCoeff (N + 1) (S.graph j x w') l) w (Pi.single 1 1))
              (f := ψ) (hψ0.symm ▸ cc_graph_dir_deriv_analyticAt S hSa j l 1 hx hq'_in) hψa).fun_mul
              (cc_analyticAt_id_pow l)).fun_neg
        refine h3_ana.congr (hψ_ev.mono fun ε hε => ?_)
        change -_ = -fderiv ℂ (ft4GraphLift S.graph ε j x) (ψ ε) (Pi.single 1 1)
        rw [cc_graph_fderiv_lift S hSa j hx hε ε 1]
      · exact cc_analyticAt_apply hψa 1
    have hKn := hK_ana next hGn_ana ψ_n hψ_n_ana hψ_n0
    have hKt := hK_ana trial hGt_ana ψ_t hψ_t_ana hψ_t0
    have hL_an : AnalyticAt ℂ (fun ε => k5Alpha w₀ (Φ_n ε)) 0 :=
      ((cc_analyticAt_apply hΦ_n_ana 0).fun_add (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_n_ana 1))).fun_add
        (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_n_ana 4))
    have hL_at : AnalyticAt ℂ (fun ε => k5Alpha w₀ (Φ_t ε)) 0 :=
      ((cc_analyticAt_apply hΦ_t_ana 0).fun_add (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_t_ana 1))).fun_add
        (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_t_ana 4))
    have hRn_a : AnalyticAt ℂ R_n 0 :=
      ((hKn 0).fun_add (analyticAt_const.fun_mul (hKn 1))).fun_add (analyticAt_const.fun_mul (hKn 4))
    have hRt_a : AnalyticAt ℂ R_t 0 :=
      ((hKt 0).fun_add (analyticAt_const.fun_mul (hKt 1))).fun_add (analyticAt_const.fun_mul (hKt 4))
    rw [cc_jetTrunc_sub (N + 1) hL_an hL_at, cc_jetTrunc_sub (N + 1) hRn_a hRt_a]
    have hLn : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => Φ_n ε m) =
        jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε) m) := fun m => by
      have h1 : (fun ε => Φ_n ε m) = fun ε => ft4PolyTransition next.point ε σ.swap τ.swap
          (k5Jet1 (ft4GraphLift next.graph ε σ.swap x) ![p.1, p.2]) m := rfl
      have h2 : (fun ε => k5Jet1 (ft4GraphLift next.graph ε τ.swap x)
            (k5DirProj (ft4PolyTransition next.point ε σ.swap τ.swap)
              (ft4GraphLift next.graph ε σ.swap x) ![p.1, p.2]) m) =
          fun ε => k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε) m := rfl
      rw [h1, ← h2]
      exact hLaw_n x hx σ τ p hp m
    have hLt : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => Φ_t ε m) =
        jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε) m) := fun m => by
      have h1 : (fun ε => Φ_t ε m) = fun ε => ft4PolyTransition trial.point ε σ.swap τ.swap
          (k5Jet1 (ft4GraphLift trial.graph ε σ.swap x) ![p.1, p.2]) m := rfl
      have h2 : (fun ε => k5Jet1 (ft4GraphLift trial.graph ε τ.swap x)
            (k5DirProj (ft4PolyTransition trial.point ε σ.swap τ.swap)
              (ft4GraphLift trial.graph ε σ.swap x) ![p.1, p.2]) m) =
          fun ε => k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε) m := rfl
      rw [h1, ← h2]
      exact hLaw_t x hx σ τ p hp m
    have hln : jetTrunc (N + 1) (fun ε => k5Alpha w₀ (Φ_n ε)) = jetTrunc (N + 1) R_n := by
      unfold R_n k5Alpha
      rw [cc_jetTrunc_add (N + 1) ((cc_analyticAt_apply hΦ_n_ana 0).fun_add
            (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_n_ana 1)))
          (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_n_ana 4)),
        cc_jetTrunc_add (N + 1) (cc_analyticAt_apply hΦ_n_ana 0)
          (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_n_ana 1)),
        cc_jetTrunc_mul (N + 1) analyticAt_const (cc_analyticAt_apply hΦ_n_ana 1),
        cc_jetTrunc_mul (N + 1) analyticAt_const (cc_analyticAt_apply hΦ_n_ana 4),
        cc_jetTrunc_add (N + 1) ((hKn 0).fun_add (analyticAt_const.fun_mul (hKn 1)))
          (analyticAt_const.fun_mul (hKn 4)),
        cc_jetTrunc_add (N + 1) (hKn 0) (analyticAt_const.fun_mul (hKn 1)),
        cc_jetTrunc_mul (N + 1) analyticAt_const (hKn 1),
        cc_jetTrunc_mul (N + 1) analyticAt_const (hKn 4),
        hLn 0, hLn 1, hLn 4]
    have hlt : jetTrunc (N + 1) (fun ε => k5Alpha w₀ (Φ_t ε)) = jetTrunc (N + 1) R_t := by
      unfold R_t k5Alpha
      rw [cc_jetTrunc_add (N + 1) ((cc_analyticAt_apply hΦ_t_ana 0).fun_add
            (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_t_ana 1)))
          (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_t_ana 4)),
        cc_jetTrunc_add (N + 1) (cc_analyticAt_apply hΦ_t_ana 0)
          (analyticAt_const.fun_mul (cc_analyticAt_apply hΦ_t_ana 1)),
        cc_jetTrunc_mul (N + 1) analyticAt_const (cc_analyticAt_apply hΦ_t_ana 1),
        cc_jetTrunc_mul (N + 1) analyticAt_const (cc_analyticAt_apply hΦ_t_ana 4),
        cc_jetTrunc_add (N + 1) ((hKt 0).fun_add (analyticAt_const.fun_mul (hKt 1)))
          (analyticAt_const.fun_mul (hKt 4)),
        cc_jetTrunc_add (N + 1) (hKt 0) (analyticAt_const.fun_mul (hKt 1)),
        cc_jetTrunc_mul (N + 1) analyticAt_const (hKt 1),
        cc_jetTrunc_mul (N + 1) analyticAt_const (hKt 4),
        hLt 0, hLt 1, hLt 4]
    rw [hln, hlt]
  have hRHS_jt : jetTrunc (N + 1) (fun ε => R_n ε - R_t ε) = δG j q' • highestGenerator N := by
    have h := cc_coboundary_rhs_jt trial next hGt_ana hGn_ana hRes_t hRestr_G j hx hq'_in
      hψ_t_ana hψ_n_ana hψ_t0 hψ_n0 hψ_prev
    have hfun : (fun ε => k5Alpha (k5Jet1 (ft2FlatScalar j x) q')
          (k5Jet1 (ft4GraphLift next.graph ε j x) (ψ_n ε)) -
        k5Alpha (k5Jet1 (ft2FlatScalar j x) q')
          (k5Jet1 (ft4GraphLift trial.graph ε j x) (ψ_t ε))) =
        fun ε => R_n ε - R_t ε := funext fun ε => by rw [← hw₀_jet]
    dsimp only at h
    rw [hfun] at h
    exact h
  have heq := cc_highestGenerator_smul_inj ((hLHS_alpha.symm.trans hR_eq_L).trans hRHS_jt)
  linear_combination heq


@[expose] public section

theorem S_5_ft13_contact_coboundary_v1_v1
    (h1 : T_5_jet_coeff_basic)
    (h2 : T_6_jet_coeff_trunc_formula)
    (h3 : T_6_jet_multivariate_comp_inner)
    (h4 : T_6_jet_trunc_lift)
    (h5 : T_6_jet_trunc_residue)
    (h6 : T_6_jet_trunc_ring_hom)
    (h7 : T_6_jet_trunc_truncate)
    (h8 : T_holo_osgood) :
    T_5_ft13_contact_coboundary_v1 := by
  have : FT13ContactCobCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  intro N
  exact ft13_contact_shift_coboundary (N := N)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
