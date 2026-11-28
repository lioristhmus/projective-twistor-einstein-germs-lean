module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_eikonal_linearize_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private class FT13EikLinCtx : Prop where
  u1 : T_5_jet_coeff_basic
  u2 : T_6_amp_coeff_spatial_deriv
  u3 : T_6_jet_coeff_trunc_formula
  u4 : T_6_jet_trunc_lift
  u5 : T_6_jet_trunc_residue
  u6 : T_6_jet_trunc_ring_hom
  u7 : T_6_jet_trunc_truncate
  u8 : T_holo_osgood

private abbrev C_5_jet_coeff_basic [h : FT13EikLinCtx] : T_5_jet_coeff_basic := h.u1
private abbrev C_6_amp_coeff_spatial_deriv [h : FT13EikLinCtx] : T_6_amp_coeff_spatial_deriv := h.u2
private abbrev C_6_jet_coeff_trunc_formula [h : FT13EikLinCtx] : T_6_jet_coeff_trunc_formula := h.u3
private abbrev C_6_jet_trunc_lift [h : FT13EikLinCtx] : T_6_jet_trunc_lift := h.u4
private abbrev C_6_jet_trunc_residue [h : FT13EikLinCtx] : T_6_jet_trunc_residue := h.u5
private abbrev C_6_jet_trunc_ring_hom [h : FT13EikLinCtx] : T_6_jet_trunc_ring_hom := h.u6
private abbrev C_6_jet_trunc_truncate [h : FT13EikLinCtx] : T_6_jet_trunc_truncate := h.u7
private abbrev C_holo_osgood [h : FT13EikLinCtx] : T_holo_osgood := h.u8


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

private theorem cc_jetLift_zero [FT13EikLinCtx] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm

private theorem cc_jetLift_eq_sum [FT13EikLinCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem cc_jetCoeff_zero_eq_residue [FT13EikLinCtx] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  unfold jetCoeff
  rw [← cc_jetLift_zero M a, jetLift, Polynomial.coeff_zero_eq_eval_zero]

private theorem cc_jetCoeff_restriction [FT13EikLinCtx] {N : ℕ} (a : JetAlgebra (N + 1)) {l : ℕ} (hl : l ≤ N) :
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

private theorem cc_jetLift_sub [FT13EikLinCtx] (M : ℕ) (a b : JetAlgebra M) (ε : ℂ) :
    jetLift M (a - b) ε = jetLift M a ε - jetLift M b ε := by
  rw [cc_jetLift_eq_sum, cc_jetLift_eq_sum, cc_jetLift_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
    rw [sub_eq_add_neg, (C_5_jet_coeff_basic M).1, show -b = (-1 : ℂ) • b from by simp,
      (C_5_jet_coeff_basic M).2.1]
    ring
  rw [hc]; ring

private theorem cc_jetLift_highest [FT13EikLinCtx] (N : ℕ) (c ε : ℂ) :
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

private theorem cc_jetTrunc_const [FT13EikLinCtx] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private theorem cc_jetTrunc_zero [FT13EikLinCtx] (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [cc_jetTrunc_const, map_zero]

private theorem cc_jetTrunc_add [FT13EikLinCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).1

private theorem cc_jetTrunc_mul [FT13EikLinCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1

private theorem cc_jetTrunc_neg [FT13EikLinCtx] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have e : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun _ => by ring
  rw [e, cc_jetTrunc_mul M analyticAt_const hf, cc_jetTrunc_const, map_neg, map_one, neg_one_mul]

private theorem cc_jetTrunc_sub [FT13EikLinCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have e : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [e, cc_jetTrunc_add M hf hg.fun_neg, cc_jetTrunc_neg M hg, sub_eq_add_neg]

private theorem cc_jetTrunc_sum [FT13EikLinCtx] (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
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

private theorem cc_jetTrunc_eq_iff [FT13EikLinCtx] (M : ℕ) (f g : ℂ → ℂ) :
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

private theorem cc_jetTrunc_pow [FT13EikLinCtx] (M m : ℕ) :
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

private theorem cc_jetTrunc_highest_mul [FT13EikLinCtx] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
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

private theorem cc_jetTrunc_mul_highest [FT13EikLinCtx] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) g * highestGenerator N = g 0 • highestGenerator N := by
  conv_lhs =>
    rw [mul_comm, highestGenerator, ← cc_jetTrunc_pow (N + 1) (N + 1),
      ← cc_jetTrunc_mul (N + 1) (cc_analyticAt_id_pow (N + 1)) hg]
  exact cc_jetTrunc_highest_mul N hg

private theorem cc_jetTrunc_top_of_prev_zero [FT13EikLinCtx] (N : ℕ) {f : ℂ → ℂ} (hprev : jetTrunc N f = 0) :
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

private theorem cc_jetTrunc_top_mul_pow_pos [FT13EikLinCtx] {N l : ℕ} (hl : 1 ≤ l) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hprev : jetTrunc N f = 0) :
    jetTrunc (N + 1) (fun ε => f ε * ε ^ l) = 0 := by
  rw [cc_jetTrunc_mul (N + 1) hf (cc_analyticAt_id_pow l), cc_jetTrunc_top_of_prev_zero N hprev,
    cc_jetTrunc_pow (N + 1) l, smul_mul_assoc, highestGenerator, ← pow_add]
  have hs : N + 2 + (l - 1) = N + 1 + l := by omega
  rw [← hs, pow_add, parameter_pow_succ, zero_mul, smul_zero]

private theorem cc_highestGenerator_smul_inj [FT13EikLinCtx] {N : ℕ} {a b : ℂ}
    (h : a • highestGenerator N = b • highestGenerator N) : a = b := by
  have hc := congrArg (fun x => jetCoeff (N + 1) x (N + 1)) h
  rw [(C_5_jet_coeff_basic (N + 1)).2.1, (C_5_jet_coeff_basic (N + 1)).2.1,
    highestGenerator, (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl] at hc
  simpa only [↓reduceIte, mul_one] using hc

private theorem cc_graph_space_fderiv_lift [FT13EikLinCtx] {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (ch : K5Chart) {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    {u : K5Dir} (hu : u ∈ ball (0 : K5Dir) r_dir) (ε : ℂ) (a : Index) :
    fderiv ℂ (fun y => ft4GraphLift S.graph ε ch y u) x (Pi.single a 1) =
      ∑ l ∈ Finset.range (N + 2),
        fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph ch y u) l) x (Pi.single a 1) * ε ^ l := by
  have heq : (fun y => ft4GraphLift S.graph ε ch y u) =
      fun y => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (S.graph ch y u) l * ε ^ l :=
    funext fun y => cc_jetLift_eq_sum (N + 1) (S.graph ch y u) ε
  rw [heq]
  have hda : ∀ l ∈ Finset.range (N + 2),
      HasFDerivAt (fun y : MPt => jetCoeff (N + 1) (S.graph ch y u) l * ε ^ l)
        ((ε ^ l) • fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph ch y u) l) x) x := fun l _ => by
    have hd : DifferentiableAt ℂ (fun y : MPt => jetCoeff (N + 1) (S.graph ch y u) l) x :=
      (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p.1 p.2) l)
        (f := fun y : MPt => (y, u))
        (hG_ana ch l (x, u) ⟨hx, hu⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
    exact (hd.hasFDerivAt.const_mul (ε ^ l)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => mul_comm _ _)
  rw [(HasFDerivAt.fun_sum hda).fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ε ^ l * fderiv ℂ (fun y => jetCoeff (N + 1) (S.graph ch y u) l) x (Pi.single a 1) = _
  ring

private theorem cc_graph_space_deriv_analyticAt {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (ch : K5Chart) (l : ℕ) (a : Index) {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt)
    {u : K5Dir} (hu : u ∈ ball (0 : K5Dir) r_dir) :
    AnalyticAt ℂ (fun y : MPt =>
      fderiv ℂ (fun y' => jetCoeff (N + 1) (S.graph ch y' u) l) y (Pi.single a 1)) x :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ) : MPt)).analyticAt _).comp
    (g := ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ) : MPt))
    (f := fderiv ℂ (fun y' => jetCoeff (N + 1) (S.graph ch y' u) l))
    (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph ch p.1 p.2) l)
      (f := fun y' : MPt => (y', u))
      (hG_ana ch l (x, u) ⟨hx, hu⟩) (analyticAt_id.prod analyticAt_const)).fderiv

/-! ## Part 2: Invertibility of flat 9-direction system, eikonal linearization, and null uniqueness -/

private def ccFlatNineSystem : Matrix (Fin 10) (Fin 10) ℂ :=
  nineDirectionSystem fun j =>
    nineSpinEntries fun a =>
      ft2FlatScalar (false, false) (Pi.single a 1)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]

private def ccFlatNineCoeffs : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]

private theorem cc_eta_sym (a b : Index) : FixedTangent.metric a b = FixedTangent.metric b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [FixedTangent.metric, epsilonLower]

private theorem cc_eta_alpha (q : K5Dir) (a : Index) :
    (∑ b : Index, FixedTangent.metric a b * ft2FlatScalar (false, false) (Pi.single b 1) q) =
      ft2RayDir (false, false) ![0, 0, q 0, 0, q 1] a := by
  rcases a with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;>
    simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower,
      ft2RayDir, ft2Sign, ft2Coord, ft2FlatScalar, p1Hat, p1Other]

private theorem cc_alpha_eta (q : K5Dir) (b : Index) :
    (∑ a : Index, ft2FlatScalar (false, false) (Pi.single a 1) q * FixedTangent.metric a b) =
      ft2RayDir (false, false) ![0, 0, q 0, 0, q 1] b := by
  rw [← cc_eta_alpha q b]
  exact Finset.sum_congr rfl fun a _ => by rw [cc_eta_sym, mul_comm]

private theorem cc_eta_quad_contract (M : Matrix Index Index ℂ) (q : K5Dir) :
    let α : Index → ℂ := fun a => ft2FlatScalar (false, false) (Pi.single a 1) q
    let k : MPt := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
    (∑ a : Index, ∑ b : Index,
      α a * (∑ c : Index, ∑ d : Index, FixedTangent.metric a c * M c d * FixedTangent.metric d b) * α b) =
      metricPair M k k := by
  intro α k
  have hmp : metricPair M k k = ∑ c : Index, ∑ d : Index, k c * M c d * k d := by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hmp]
  calc (∑ a : Index, ∑ b : Index,
        α a * (∑ c : Index, ∑ d : Index, FixedTangent.metric a c * M c d * FixedTangent.metric d b) * α b)
      = ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
          (α a * FixedTangent.metric a c * M c d) * (FixedTangent.metric d b * α b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ a : Index, ∑ c : Index, ∑ d : Index,
          (α a * FixedTangent.metric a c) * (M c d * k d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum, cc_eta_alpha q d]; ring
    _ = ∑ c : Index, ∑ d : Index, k c * M c d * k d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_mul, cc_alpha_eta q c]; ring

private theorem cc_flat_nine_inj : Function.Injective (Matrix.mulVecLin ccFlatNineSystem) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hrow : ∀ r : Fin 10, dotProduct (ccFlatNineSystem r) w = 0 := fun r => congrFun hw r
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
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h1 : w 0 + 2 * w 1 + w 4 = 0 := by
    have h := hrow 1; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h2 : w 0 - 2 * w 1 + w 4 = 0 := by
    have h := hrow 2; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h3 : w 0 + 2 * w 2 + w 7 = 0 := by
    have h := hrow 3; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h4 : w 0 - 2 * w 2 + w 7 = 0 := by
    have h := hrow 4; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h5 : w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 + w 4 + 2 * w 5 + 2 * w 6 + w 7 + 2 * w 8 + w 9 = 0 := by
    have h := hrow 5; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h6 : w 0 + 2 * w 1 - 2 * w 2 - 2 * w 3 + w 4 - 2 * w 5 - 2 * w 6 + w 7 + 2 * w 8 + w 9 = 0 := by
    have h := hrow 6; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h7 : w 0 - 2 * w 1 + 2 * w 2 - 2 * w 3 + w 4 - 2 * w 5 + 2 * w 6 + w 7 - 2 * w 8 + w 9 = 0 := by
    have h := hrow 7; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h8 : w 0 - 2 * w 1 - 2 * w 2 + 2 * w 3 + w 4 + 2 * w 5 - 2 * w 6 + w 7 - 2 * w 8 + w 9 = 0 := by
    have h := hrow 8; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
      nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other] at h
    linear_combination h
  have h9 : 2 * w 3 - 2 * w 5 = 0 := by
    have h := hrow 9; rw [hdot] at h
    simp [ccFlatNineSystem, nineDirectionSystem] at h
    linear_combination h
  funext m; fin_cases m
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

private theorem cc_flat_nine_det : ccFlatNineSystem.det ≠ 0 := by
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin ccFlatNineSystem)
    ⟨cc_flat_nine_inj, LinearMap.injective_iff_surjective.mp cc_flat_nine_inj⟩
  let B : Matrix (Fin 10) (Fin 10) ℂ := fun i j => e.symm (Pi.single j 1) i
  have hAB : ccFlatNineSystem * B = 1 := by
    ext i j
    have h := congrFun (e.apply_symm_apply (Pi.single j (1 : ℂ))) i
    have h1 : (ccFlatNineSystem * B) i j = (e (e.symm (Pi.single j (1 : ℂ)))) i := rfl
    rw [h1, h, Pi.single_apply, Matrix.one_apply]
  intro h0
  have hd := congrArg Matrix.det hAB
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private theorem cc_flat_nine_solve :
    ccFlatNineSystem.mulVec ccFlatNineCoeffs = nineTraceRhs ∧
    trialUnpack ccFlatNineCoeffs = FixedTangent.metric := by
  constructor
  · funext r
    have hdot : ∀ v : Fin 10 → ℂ, dotProduct v ccFlatNineCoeffs = v 3 - v 5 := fun v => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      change v 0 * 0 + (v 1 * 0 + (v 2 * 0 + (v 3 * 1 + (v 4 * 0 + (v 5 * (-1) +
        (v 6 * 0 + (v 7 * 0 + (v 8 * 0 + v 9 * 0)))))))) = v 3 - v 5
      ring
    have hrhs : ∀ m : Fin 10, nineTraceRhs m = if m = 9 then 4 else 0 := fun m => by
      fin_cases m <;> rfl
    change dotProduct (ccFlatNineSystem r) ccFlatNineCoeffs = nineTraceRhs r
    rw [hdot, hrhs]
    fin_cases r <;>
      simp [ccFlatNineSystem, nineDirectionSystem, nineQuadRow, nineSpinEntries,
        nineDirectionGrid, ft2FlatScalar, p1Hat, p1Other]
    norm_num
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      norm_num [trialUnpack, trialMetricSpinIndex, ccFlatNineCoeffs, FixedTangent.metric,
        epsilonLower]

private theorem cc_metric_det : FixedTangent.metric.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private theorem cc_trialUnpack_symm (u : Fin 10 → ℂ) : (trialUnpack u)ᵀ = trialUnpack u := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

private theorem cc_trialUnpack_trace (u : Fin 10 → ℂ) :
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * trialUnpack u a b) = 2 * u 3 - 2 * u 5 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower,
    trialUnpack, trialMetricSpinIndex]
  ring

private theorem cc_trialMetric_basic [FT13EikLinCtx] {N : ℕ} (S : GenerationStage (N + 1)) {r_pt r_dir : ℝ}
    (hrdir : 1 < r_dir)
    (hG_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (S.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hRes : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (S.graph (false, false) x q) = ft2FlatScalar (false, false) x q) :
    let f := fun e => ft4GraphLift S.graph e (false, false)
    let A := trialMetricOfGraph f
    (∀ ε x a b, A ε x a b = A ε x b a) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, trialNineDirectionSystem f (0, x) = ccFlatNineSystem) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, A 0 x = FixedTangent.metric) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x)) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ),
      (A ε x).det ≠ 0 ∧ ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A ε x)⁻¹ a b = 4) := by
  intro f A
  have hgrid_in : ∀ j : Fin 9,
      (![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈
        ball (0 : K5Dir) r_dir := fun j => by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun m => ?_
    fin_cases j <;> fin_cases m <;> simp [nineDirectionGrid, zero_lt_one.trans hrdir, hrdir]
  have hsym : ∀ ε x a b, A ε x a b = A ε x b a := fun ε x a b => by
    have ht : (A ε x)ᵀ = A ε x := by
      unfold A trialMetricOfGraph
      rw [Matrix.transpose_nonsing_inv, cc_trialUnpack_symm]
    exact congrFun (congrFun ht b) a
  have hsys0 : ∀ x ∈ ball (0 : MPt) r_pt, trialNineDirectionSystem f (0, x) = ccFlatNineSystem := by
    intro x hx
    unfold trialNineDirectionSystem ccFlatNineSystem
    congr 1; funext j; congr 1; funext a
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    change fderiv ℂ (fun y => ft4GraphLift S.graph 0 (false, false) y qj) x (Pi.single a 1) =
      ft2FlatScalar (false, false) (Pi.single a 1) qj
    have hev : (fun y => ft4GraphLift S.graph 0 (false, false) y qj) =ᶠ[𝓝 x]
        fun y => ft2FlatScalar (false, false) y qj :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
        change jetLift (N + 1) (S.graph (false, false) y qj) 0 = _
        rw [cc_jetLift_zero, hRes y hy qj]
    have hclm : (fun y => ft2FlatScalar (false, false) y qj) = ⇑(ft2ScalarCLM (false, false) qj) :=
      funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
    rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]
    simp [ft2ScalarCLM, ft2FlatScalar]
  have hA0 : ∀ x ∈ ball (0 : MPt) r_pt, A 0 x = FixedTangent.metric := by
    intro x hx
    have hcoef : trialNineDirectionCoefficients f (0, x) = ccFlatNineCoeffs := by
      unfold trialNineDirectionCoefficients
      rw [hsys0 x hx, ← cc_flat_nine_solve.1, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 cc_flat_nine_det), Matrix.one_mulVec]
    unfold A trialMetricOfGraph
    rw [hcoef, cc_flat_nine_solve.2]
    exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hsys_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ r s : Fin 10,
      AnalyticAt ℂ (fun p : ℂ × MPt => trialNineDirectionSystem f p r s) (0, x) := by
    intro x hx r s
    have hcov_ana : ∀ j : Fin 9, ∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => nineGraphCovectors (f p.1) p.2 j a) (0, x) := by
      intro j a
      let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
      refine AnalyticAt.congr (Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
        (AnalyticAt.comp (g := fun y : MPt =>
            fderiv ℂ (fun y' => jetCoeff (N + 1) (S.graph (false, false) y' qj) l) y (Pi.single a 1))
          (f := Prod.snd)
          (cc_graph_space_deriv_analyticAt S hG_ana (false, false) l a hx (hgrid_in j))
          analyticAt_snd).fun_mul (analyticAt_fst.pow l)) ?_
      filter_upwards [continuousAt_snd.eventually (isOpen_ball.mem_nhds hx)] with p hp
      exact (cc_graph_space_fderiv_lift S hG_ana (false, false) hp (hgrid_in j) p.1 a).symm
    have hspin_ana : ∀ j : Fin 9, ∀ m : Fin 4,
        AnalyticAt ℂ (fun p : ℂ × MPt => nineSpinEntries (nineGraphCovectors (f p.1) p.2 j) m) (0, x) :=
      fun j m => by fin_cases m <;> exact hcov_ana j _
    have hquad_ana : ∀ j : Fin 9, ∀ m : Fin 10,
        AnalyticAt ℂ (fun p : ℂ × MPt =>
          nineQuadRow (nineSpinEntries (nineGraphCovectors (f p.1) p.2 j)) m) (0, x) := by
      intro j m; fin_cases m
      · exact (hspin_ana j 0).fun_mul (hspin_ana j 0)
      · exact (analyticAt_const.fun_mul (hspin_ana j 0)).fun_mul (hspin_ana j 1)
      · exact (analyticAt_const.fun_mul (hspin_ana j 0)).fun_mul (hspin_ana j 2)
      · exact (analyticAt_const.fun_mul (hspin_ana j 0)).fun_mul (hspin_ana j 3)
      · exact (hspin_ana j 1).fun_mul (hspin_ana j 1)
      · exact (analyticAt_const.fun_mul (hspin_ana j 1)).fun_mul (hspin_ana j 2)
      · exact (analyticAt_const.fun_mul (hspin_ana j 1)).fun_mul (hspin_ana j 3)
      · exact (hspin_ana j 2).fun_mul (hspin_ana j 2)
      · exact (analyticAt_const.fun_mul (hspin_ana j 2)).fun_mul (hspin_ana j 3)
      · exact (hspin_ana j 3).fun_mul (hspin_ana j 3)
    fin_cases r
    · exact hquad_ana 0 s
    · exact hquad_ana 1 s
    · exact hquad_ana 2 s
    · exact hquad_ana 3 s
    · exact hquad_ana 4 s
    · exact hquad_ana 5 s
    · exact hquad_ana 6 s
    · exact hquad_ana 7 s
    · exact hquad_ana 8 s
    · exact analyticAt_const
  have hcoef_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ m : Fin 10,
      AnalyticAt ℂ (fun p : ℂ × MPt => trialNineDirectionCoefficients f p m) (0, x) := by
    intro x hx m
    have hinv := fun r s => AnalyticMatrixInverse.analyticAt_inverse_component (trialNineDirectionSystem f)
      (hsys_ana x hx) (by rw [hsys0 x hx]; exact cc_flat_nine_det) r s
    exact Finset.analyticAt_fun_sum Finset.univ fun s _ => (hinv m s).fun_mul analyticAt_const
  have hunp_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients f p) a b) (0, x) := by
    intro x hx ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> exact hcoef_ana x hx _
  have hA_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x) := fun x hx a b => by
    have hdet0 : (trialUnpack (trialNineDirectionCoefficients f (0, x))).det ≠ 0 := by
      have hcoef : trialNineDirectionCoefficients f (0, x) = ccFlatNineCoeffs := by
        unfold trialNineDirectionCoefficients
        rw [hsys0 x hx, ← cc_flat_nine_solve.1, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 cc_flat_nine_det), Matrix.one_mulVec]
      rw [hcoef, cc_flat_nine_solve.2]; exact cc_metric_det
    exact AnalyticMatrixInverse.analyticAt_inverse_component
      (fun p : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients f p)) (hunp_ana x hx) hdet0 a b
  have htr_ev : ∀ x ∈ ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ),
      (A ε x).det ≠ 0 ∧ ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A ε x)⁻¹ a b = 4 := by
    intro x hx
    have hdet_sys : ∀ᶠ ε in 𝓝 (0 : ℂ), (trialNineDirectionSystem f (ε, x)).det ≠ 0 :=
      ((AnalyticMatrixInverse.analyticAt_det (fun ε => trialNineDirectionSystem f (ε, x))
        (fun r s => AnalyticAt.comp (g := fun p : ℂ × MPt => trialNineDirectionSystem f p r s)
          (f := fun ε : ℂ => (ε, x)) (hsys_ana x hx r s)
          (analyticAt_id.prod analyticAt_const))).continuousAt).eventually_ne
        (by rw [hsys0 x hx]; exact cc_flat_nine_det)
    have hdet_unp : ∀ᶠ ε in 𝓝 (0 : ℂ), (trialUnpack (trialNineDirectionCoefficients f (ε, x))).det ≠ 0 := by
      have hdet0 : (trialUnpack (trialNineDirectionCoefficients f (0, x))).det ≠ 0 := by
        have hcoef : trialNineDirectionCoefficients f (0, x) = ccFlatNineCoeffs := by
          unfold trialNineDirectionCoefficients
          rw [hsys0 x hx, ← cc_flat_nine_solve.1, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 cc_flat_nine_det), Matrix.one_mulVec]
        rw [hcoef, cc_flat_nine_solve.2]; exact cc_metric_det
      exact ((AnalyticMatrixInverse.analyticAt_det
        (fun ε => trialUnpack (trialNineDirectionCoefficients f (ε, x)))
        (fun a b => AnalyticAt.comp
          (g := fun p : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients f p) a b)
          (f := fun ε : ℂ => (ε, x)) (hunp_ana x hx a b)
          (analyticAt_id.prod analyticAt_const))).continuousAt).eventually_ne hdet0
    filter_upwards [hdet_sys, hdet_unp] with ε hds hdu
    have hdA : (A ε x).det ≠ 0 := by
      intro h0
      have h1 : A ε x * trialUnpack (trialNineDirectionCoefficients f (ε, x)) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdu)
      have h2 := congrArg Matrix.det h1
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
      exact zero_ne_one h2
    refine ⟨hdA, ?_⟩
    have hinv_A : (A ε x)⁻¹ = trialUnpack (trialNineDirectionCoefficients f (ε, x)) :=
      Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdu))
    rw [hinv_A, cc_trialUnpack_trace]
    have hmul : (trialNineDirectionSystem f (ε, x)).mulVec (trialNineDirectionCoefficients f (ε, x)) = nineTraceRhs := by
      unfold trialNineDirectionCoefficients
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hds), Matrix.one_mulVec]
    have hrow9 := congrFun hmul 9
    have hr9 : trialNineDirectionSystem f (ε, x) 9 = ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl
    change dotProduct (trialNineDirectionSystem f (ε, x) 9) (trialNineDirectionCoefficients f (ε, x)) = 4 at hrow9
    rw [hr9] at hrow9
    have hdot9 : ∀ u : Fin 10 → ℂ, dotProduct ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] u = 2 * u 3 - 2 * u 5 := fun u => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      change 0 * u 0 + (0 * u 1 + (0 * u 2 + (2 * u 3 + (0 * u 4 + ((-2) * u 5 +
        (0 * u 6 + (0 * u 7 + (0 * u 8 + 0 * u 9)))))))) = _
      ring
    rw [hdot9] at hrow9
    exact hrow9
  exact ⟨hsym, hsys0, hA0, hA_ana, htr_ev⟩

/-! ### Modular steps of  (low peak RAM) -/

private theorem cc_jetTrunc_mat_mul [FT13EikLinCtx] {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => (A ε * B ε) i j)) =
      Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => B ε i j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [cc_jetTrunc_sum M Finset.univ (fun k ε => A ε i k * B ε k j) fun k _ =>
    (hA i k).fun_mul (hB k j)]
  exact Finset.sum_congr rfl fun k _ => cc_jetTrunc_mul M (hA i k) (hB k j)

private theorem cc_jetTrunc_mat_one [FT13EikLinCtx] {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ) :
    Matrix.of (fun i j : n => jetTrunc M (fun _ : ℂ => (1 : Matrix n n ℂ) i j)) = 1 := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, cc_jetTrunc_const, map_one]
  · simp only [h, ↓reduceIte, cc_jetTrunc_const, map_zero]

private theorem cc_jetTrunc_mat_inv_mul [FT13EikLinCtx] {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (A : ℂ → Matrix n n ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hdet : (A 0).det ≠ 0) :
    Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)) = 1 ∧
      Matrix.of (fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)) *
        Matrix.of (fun i j => jetTrunc M (fun ε => A ε i j)) = 1 := by
  have hAi : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 := fun i j =>
    AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  refine ⟨?_, ?_⟩
  · rw [← cc_jetTrunc_mat_mul M A (fun ε => (A ε)⁻¹) hA hAi, ← cc_jetTrunc_mat_one M]
    ext i j; simp only [Matrix.of_apply]
    exact cc_jetTrunc_congr M (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.mul_nonsing_inv (A ε) (isUnit_iff_ne_zero.2 hε)])
  · rw [← cc_jetTrunc_mat_mul M (fun ε => (A ε)⁻¹) A hAi hA, ← cc_jetTrunc_mat_one M]
    ext i j; simp only [Matrix.of_apply]
    exact cc_jetTrunc_congr M (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.2 hε)])

private theorem cc_jetTrunc_mat_inv_congr [FT13EikLinCtx] {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0)
    (hdetA : (A 0).det ≠ 0) (hdetB : (B 0).det ≠ 0)
    (heq : ∀ i j, jetTrunc M (fun ε => A ε i j) = jetTrunc M (fun ε => B ε i j)) :
    ∀ i j, jetTrunc M (fun ε => (A ε)⁻¹ i j) = jetTrunc M (fun ε => (B ε)⁻¹ i j) := by
  let jA : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => A ε i j)
  let jAi : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => (A ε)⁻¹ i j)
  let jBi : Matrix n n (JetAlgebra M) := Matrix.of fun i j => jetTrunc M (fun ε => (B ε)⁻¹ i j)
  have hAB : Matrix.of (fun i j => jetTrunc M (fun ε => B ε i j)) = jA := by
    ext i j; exact (heq i j).symm
  have h1 : jAi * jA = 1 := (cc_jetTrunc_mat_inv_mul M A hA hdetA).2
  have h2 : jA * jBi = 1 := by rw [← hAB]; exact (cc_jetTrunc_mat_inv_mul M B hB hdetB).1
  have hinv : jAi = jBi := by
    calc jAi = jAi * 1 := (Matrix.mul_one jAi).symm
      _ = jAi * (jA * jBi) := by rw [h2]
      _ = (jAi * jA) * jBi := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * jBi := by rw [h1]
      _ = jBi := Matrix.one_mul jBi
  intro i j; exact congrFun (congrFun hinv i) j

/-- **Null-quadratic uniqueness (M1c)**: any symmetric trace-free matrix `M` whose quadratic form
vanishes on the 9 grid flat null directions vanishes identically. -/
private theorem ft13_sym_tf_zero_of_null_quad (M : Matrix Index Index ℂ)
    (hsym : ∀ a b : Index, M a b = M b a)
    (htf : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * M a b) = 0)
    (hnull : ∀ j : Fin 9,
      let u := nineDirectionGrid (K := ℂ) j
      let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
      metricPair M k k = 0) :
    M = 0 := by
  let N_mat : Matrix Index Index ℂ := FixedTangent.metric * M * FixedTangent.metric
  let w : Fin 10 → ℂ :=
    ![N_mat (0, 0) (0, 0), N_mat (0, 0) (1, 0), N_mat (0, 0) (0, 1), N_mat (0, 0) (1, 1),
      N_mat (1, 0) (1, 0), N_mat (1, 0) (0, 1), N_mat (1, 0) (1, 1),
      N_mat (0, 1) (0, 1), N_mat (0, 1) (1, 1), N_mat (1, 1) (1, 1)]
  have hN_sym : ∀ a b : Index, N_mat a b = N_mat b a := by
    have ht : N_matᵀ = N_mat := by
      have hM_t : Mᵀ = M := by ext a b; exact hsym b a
      have hη_t : FixedTangent.metricᵀ = FixedTangent.metric := by
        ext a b; exact cc_eta_sym b a
      dsimp only [N_mat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hη_t, hM_t, Matrix.mul_assoc]
    intro a b; exact congrFun (congrFun ht b) a
  have hN_ent : ∀ a b : Index, N_mat a b =
      ∑ c : Index, ∑ d : Index, FixedTangent.metric a c * M c d * FixedTangent.metric d b := fun a b => by
    dsimp only [N_mat]; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hAw : ccFlatNineSystem.mulVec w = 0 := by
    funext r
    have hdot : ∀ u : Fin 10 → ℂ, dotProduct u w =
        u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 + u 4 * w 4 +
        u 5 * w 5 + u 6 * w 6 + u 7 * w 7 + u 8 * w 8 + u 9 * w 9 := fun u => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      change u 0 * w 0 + (u 1 * w 1 + (u 2 * w 2 + (u 3 * w 3 + (u 4 * w 4 +
        (u 5 * w 5 + (u 6 * w 6 + (u 7 * w 7 + (u 8 * w 8 + u 9 * w 9)))))))) = _
      ring
    have hquad_gen : ∀ u : ℂ × ℂ,
        dotProduct (nineQuadRow (nineSpinEntries fun a =>
          ft2FlatScalar (false, false) (Pi.single a 1) ![u.1, u.2])) w =
        metricPair M (ft2RayDir (false, false) ![0, 0, u.1, 0, u.2])
          (ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]) := fun u => by
      have h1 : dotProduct (nineQuadRow (nineSpinEntries fun a =>
            ft2FlatScalar (false, false) (Pi.single a 1) ![u.1, u.2])) w =
          ∑ a : Index, ∑ b : Index,
            ft2FlatScalar (false, false) (Pi.single a 1) ![u.1, u.2] * N_mat a b *
              ft2FlatScalar (false, false) (Pi.single b 1) ![u.1, u.2] := by
        rw [hdot]
        simp [nineQuadRow, nineSpinEntries, w, Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [hN_sym (1, 0) (0, 0), hN_sym (0, 1) (0, 0), hN_sym (1, 1) (0, 0),
          hN_sym (0, 1) (1, 0), hN_sym (1, 1) (1, 0), hN_sym (1, 1) (0, 1)]
        ring
      rw [h1]
      simp_rw [hN_ent]
      exact cc_eta_quad_contract M ![u.1, u.2]
    have hquad_eq : ∀ j : Fin 9,
        dotProduct (ccFlatNineSystem ⟨j.1, by omega⟩) w =
          metricPair M
            (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
              (nineDirectionGrid (K := ℂ) j).2])
            (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
              (nineDirectionGrid (K := ℂ) j).2]) := fun j => by
      have hrow : ccFlatNineSystem ⟨j.1, by omega⟩ =
          nineQuadRow (nineSpinEntries fun a =>
            ft2FlatScalar (false, false) (Pi.single a 1)
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) := by
        fin_cases j <;> rfl
      rw [hrow]; exact hquad_gen (nineDirectionGrid (K := ℂ) j)
    change dotProduct (ccFlatNineSystem r) w = 0
    fin_cases r
    · exact (hquad_eq 0).trans (hnull 0)
    · exact (hquad_eq 1).trans (hnull 1)
    · exact (hquad_eq 2).trans (hnull 2)
    · exact (hquad_eq 3).trans (hnull 3)
    · exact (hquad_eq 4).trans (hnull 4)
    · exact (hquad_eq 5).trans (hnull 5)
    · exact (hquad_eq 6).trans (hnull 6)
    · exact (hquad_eq 7).trans (hnull 7)
    · exact (hquad_eq 8).trans (hnull 8)
    · have hrow9 : dotProduct (ccFlatNineSystem 9) w = 2 * w 3 - 2 * w 5 := by
        rw [hdot]; simp [ccFlatNineSystem, nineDirectionSystem]; ring
      have hN3 : w 3 = M (1, 1) (0, 0) := by
        change N_mat (0, 0) (1, 1) = M (1, 1) (0, 0)
        rw [hN_ent]; simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower]
      have hN5 : w 5 = M (0, 1) (1, 0) := by
        change N_mat (1, 0) (0, 1) = M (0, 1) (1, 0)
        rw [hN_ent]; simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower]
      dsimp only
      change dotProduct (ccFlatNineSystem 9) w = 0
      rw [hrow9, hN3, hN5]
      simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower] at htf
      linear_combination htf - hsym (0, 0) (1, 1) + hsym (1, 0) (0, 1)
  have hw0 : w = 0 := cc_flat_nine_inj (by simpa using hAw)
  have hN0 : N_mat = 0 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have hwi : ∀ m : Fin 10, w m = 0 := fun m => congrFun hw0 m
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2
    · exact hwi 0
    · exact hwi 2
    · exact hwi 1
    · exact hwi 3
    · rw [hN_sym]; exact hwi 2
    · exact hwi 7
    · rw [hN_sym]; exact hwi 5
    · exact hwi 8
    · rw [hN_sym]; exact hwi 1
    · exact hwi 5
    · exact hwi 4
    · exact hwi 6
    · rw [hN_sym]; exact hwi 3
    · rw [hN_sym]; exact hwi 8
    · rw [hN_sym]; exact hwi 6
    · exact hwi 9
  have hrec : M = FixedTangent.metric * N_mat * FixedTangent.metric := by
    dsimp only [N_mat]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.one_mul]
  rw [hrec, hN0, Matrix.mul_zero, Matrix.zero_mul]

private theorem cc_eta_conj_trace (M : Matrix Index Index ℂ) :
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (FixedTangent.metric * M * FixedTangent.metric) a b) =
      ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d := by
  have h1 : ∀ a b : Index, (FixedTangent.metric * M * FixedTangent.metric) a b =
      ∑ c : Index, ∑ d : Index, FixedTangent.metric a c * M c d * FixedTangent.metric d b := fun a b => by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [h1]
  have hη_sq : ∀ b c : Index,
      (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) = if b = c then 1 else 0 := by
    intro b c
    have h := congrFun (congrFun FixedTangent.metric_mul_self b) c
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by rw [cc_eta_sym a b]
  calc (∑ a : Index, ∑ b : Index, FixedTangent.metric a b *
          ∑ c : Index, ∑ d : Index, FixedTangent.metric a c * M c d * FixedTangent.metric d b)
      = ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
          FixedTangent.metric a b * FixedTangent.metric a c * M c d * FixedTangent.metric d b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c : Index, ∑ d : Index,
          (∑ b : Index, (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) *
            FixedTangent.metric d b) * M c d := by
          rw [Finset.sum_comm]
          have hs : (∑ b : Index, ∑ a : Index, ∑ c : Index, ∑ d : Index,
              FixedTangent.metric a b * FixedTangent.metric a c * M c d * FixedTangent.metric d b) =
              ∑ b : Index, ∑ c : Index, ∑ d : Index,
                (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) *
                  FixedTangent.metric d b * M c d := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hs, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          simp_rw [hη_sq]; simp [cc_eta_sym d c]

private theorem cc_auxInv_eq_of_nine_null [FT13EikLinCtx] {N : ℕ}
    {I₁ I₂ : ℂ → Matrix Index Index ℂ} {α : Fin 9 → ℂ → Index → ℂ}
    (hI₁ : ∀ a b, AnalyticAt ℂ (fun ε => I₁ ε a b) 0)
    (hI₂ : ∀ a b, AnalyticAt ℂ (fun ε => I₂ ε a b) 0)
    (hI0 : I₁ 0 = I₂ 0)
    (hα : ∀ j a, AnalyticAt ℂ (fun ε => α j ε a) 0)
    (hα0 : ∀ j a, α j 0 a = ft2FlatScalar (false, false) (Pi.single a 1)
      ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
    (hsym₁ : ∀ ε a b, I₁ ε a b = I₁ ε b a)
    (hsym₂ : ∀ ε a b, I₂ ε a b = I₂ ε b a)
    (htr : jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (I₁ ε a b - I₂ ε a b)) = 0)
    (hnull : ∀ j : Fin 9, jetTrunc N (fun ε =>
      ∑ a : Index, ∑ b : Index, α j ε a * (I₁ ε a b - I₂ ε a b) * α j ε b) = 0) :
    ∀ a b, jetTrunc N (fun ε => I₁ ε a b) = jetTrunc N (fun ε => I₂ ε a b) := by
  have hind : ∀ m : ℕ, m ≤ N → ∀ a b : Index, jetTrunc m (fun ε => I₁ ε a b - I₂ ε a b) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ a b
      rw [← cc_jetTrunc_zero 0, cc_jetTrunc_eq_iff]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [ampTaylorCoeff, hI0]
    | succ m ih =>
      intro hm a b
      have ihm := ih (by omega)
      let M : Matrix Index Index ℂ := fun c d => ampTaylorCoeff (fun ε => I₁ ε c d - I₂ ε c d) (m + 1)
      let Nmat : Matrix Index Index ℂ := FixedTangent.metric * M * FixedTangent.metric
      have hMsym : ∀ c d, M c d = M d c := fun c d => by
        dsimp only [M]
        have heq : (fun ε => I₁ ε c d - I₂ ε c d) = fun ε => I₁ ε d c - I₂ ε d c :=
          funext fun ε => by rw [hsym₁ ε c d, hsym₂ ε c d]
        rw [heq]
      have hNsym : ∀ c d, Nmat c d = Nmat d c := fun c d => by
        have ht : Nmatᵀ = Nmat := by
          have hMt : Mᵀ = M := by ext p q; exact hMsym q p
          have hηt : FixedTangent.metricᵀ = FixedTangent.metric := by ext p q; exact cc_eta_sym q p
          dsimp only [Nmat]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hηt, hMt, Matrix.mul_assoc]
        exact congrFun (congrFun ht d) c
      have hMtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d) = 0 := by
        have htr_m : jetTrunc (m + 1) (fun ε => ∑ c : Index, ∑ d : Index,
            FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) = 0 := by
          rw [← cc_jetTrunc_zero (m + 1), cc_jetTrunc_eq_iff]
          intro k hk
          exact (cc_jetTrunc_eq_iff N _ _).mp (htr.trans (cc_jetTrunc_zero N).symm) k (hk.trans hm)
        rw [cc_jetTrunc_sum (m + 1) Finset.univ
          (fun c ε => ∑ d : Index, FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ =>
            (analyticAt_const (v := FixedTangent.metric c d)).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))] at htr_m
        have hsum_val : (∑ c : Index, jetTrunc (m + 1) (fun ε => ∑ d : Index,
              FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d))) =
            (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * M c d) • highestGenerator m := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [cc_jetTrunc_sum (m + 1) Finset.univ
              (fun d ε => FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) fun d _ =>
              (analyticAt_const (v := FixedTangent.metric c d)).fun_mul ((hI₁ c d).fun_sub (hI₂ c d)), Finset.sum_smul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [cc_jetTrunc_mul (m + 1) (analyticAt_const (v := FixedTangent.metric c d)) ((hI₁ c d).fun_sub (hI₂ c d)),
            cc_jetTrunc_const, cc_jetTrunc_top_of_prev_zero m (ihm c d), ← Algebra.smul_def, smul_smul]
        rw [hsum_val] at htr_m
        exact cc_highestGenerator_smul_inj (htr_m.trans (zero_smul ℂ (highestGenerator m)).symm)
      have hNtf : (∑ c : Index, ∑ d : Index, FixedTangent.metric c d * Nmat c d) = 0 := by
        rw [cc_eta_conj_trace M, hMtf]
      have hrec_mat : FixedTangent.metric * Nmat * FixedTangent.metric = M := by
        dsimp only [Nmat]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.mul_one,
          ← Matrix.mul_assoc, FixedTangent.metric_mul_self, Matrix.one_mul]
      have hNnull : ∀ j : Fin 9,
          let u := nineDirectionGrid (K := ℂ) j
          let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
          metricPair Nmat k k = 0 := fun j => by
        dsimp only
        have hquad_m : metricPair Nmat
            (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
              (nineDirectionGrid (K := ℂ) j).2])
            (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
              (nineDirectionGrid (K := ℂ) j).2]) =
            ∑ c : Index, ∑ d : Index, α j 0 c * M c d * α j 0 d := by
          have hq := (cc_eta_quad_contract Nmat ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2]).symm
          change metricPair Nmat
              (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
                (nineDirectionGrid (K := ℂ) j).2])
              (ft2RayDir (false, false) ![0, 0, (nineDirectionGrid (K := ℂ) j).1, 0,
                (nineDirectionGrid (K := ℂ) j).2]) = _ at hq
          rw [hq]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          have hent : (∑ p : Index, ∑ q : Index, FixedTangent.metric c p * Nmat p q * FixedTangent.metric q d) =
              M c d := by
            rw [← hrec_mat, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hent, hα0 j c, hα0 j d]
        rw [hquad_m]
        have hnj : jetTrunc (m + 1) (fun ε => ∑ c : Index, ∑ d : Index,
            α j ε c * (I₁ ε c d - I₂ ε c d) * α j ε d) = 0 := by
          rw [← cc_jetTrunc_zero (m + 1), cc_jetTrunc_eq_iff]
          intro k hk
          exact (cc_jetTrunc_eq_iff N _ _).mp ((hnull j).trans (cc_jetTrunc_zero N).symm) k (hk.trans hm)
        rw [cc_jetTrunc_sum (m + 1) Finset.univ _ fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ =>
            ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))).fun_mul (hα j d)] at hnj
        have hsum_val : (∑ c : Index, jetTrunc (m + 1) (fun ε => ∑ d : Index,
              α j ε c * (I₁ ε c d - I₂ ε c d) * α j ε d)) =
            (∑ c : Index, ∑ d : Index, α j 0 c * M c d * α j 0 d) • highestGenerator m := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [cc_jetTrunc_sum (m + 1) Finset.univ _ fun d _ =>
              ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))).fun_mul (hα j d), Finset.sum_smul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [cc_jetTrunc_mul (m + 1) ((hα j c).fun_mul ((hI₁ c d).fun_sub (hI₂ c d))) (hα j d),
            cc_jetTrunc_mul (m + 1) (hα j c) ((hI₁ c d).fun_sub (hI₂ c d)),
            cc_jetTrunc_top_of_prev_zero m (ihm c d),
            mul_smul_comm, cc_jetTrunc_mul_highest m (hα j c), smul_smul, smul_mul_assoc,
            mul_comm (highestGenerator m), cc_jetTrunc_mul_highest m (hα j d), smul_smul]
          congr 1; ring
        rw [hsum_val] at hnj
        exact cc_highestGenerator_smul_inj (hnj.trans (zero_smul ℂ (highestGenerator m)).symm)
      have hN0 : Nmat = 0 := ft13_sym_tf_zero_of_null_quad Nmat hNsym hNtf hNnull
      have hM0 : M = 0 := by rw [← hrec_mat, hN0, Matrix.mul_zero, Matrix.zero_mul]
      rw [cc_jetTrunc_top_of_prev_zero m (ihm a b)]
      change M a b • highestGenerator m = 0
      rw [hM0, Matrix.zero_apply, zero_smul]
  intro a b
  have h0 := hind N le_rfl a b
  rw [cc_jetTrunc_sub N (hI₁ a b) (hI₂ a b)] at h0
  exact sub_eq_zero.mp h0

private theorem cc_eikonal_prev_eq [FT13EikLinCtx] {N : ℕ}
    (trial next : GenerationStage (N + 1)) {r_pt r_dir : ℝ} (hrdir : 1 < r_dir)
    (hGt_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (trial.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hGn_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (next.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hRes_t : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hAn_sym : ∀ ε x a b,
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x a b =
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x b a)
    (hAt_sym : ∀ ε x a b,
      trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x a b =
      trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x b a)
    {x : MPt}
    (hAn0 : trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) 0 x = FixedTangent.metric)
    (hAt0 : trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) 0 x = FixedTangent.metric)
    (hAn_e : ∀ a b, AnalyticAt ℂ (fun ε =>
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x a b) 0)
    (hAt_e : ∀ a b, AnalyticAt ℂ (fun ε =>
      trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x a b) 0)
    (hAn_inv_e : ∀ a b, AnalyticAt ℂ (fun ε =>
      (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x)⁻¹ a b) 0)
    (hAt_inv_e : ∀ a b, AnalyticAt ℂ (fun ε =>
      (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x)⁻¹ a b) 0)
    (hAn_tr : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x).det ≠ 0 ∧
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b *
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x)⁻¹ a b = 4)
    (hAt_tr : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x).det ≠ 0 ∧
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b *
        (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x)⁻¹ a b = 4)
    (hfderiv_space_diff : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      ∀ ε : ℂ, ∀ a : Index,
        fderiv ℂ (fun y' => ft4GraphLift next.graph ε (false, false) y' q) y (Pi.single a 1) -
          fderiv ℂ (fun y' => ft4GraphLift trial.graph ε (false, false) y' q) y (Pi.single a 1) =
        ε ^ (N + 1) * fderiv ℂ (fun y' =>
          jetCoeff (N + 1) (next.graph (false, false) y' q) (N + 1) -
            jetCoeff (N + 1) (trial.graph (false, false) y' q) (N + 1)) y (Pi.single a 1))
    (hEik_t : ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x)⁻¹ x q) = 0)
    (hEik_n : ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x)⁻¹ x q) = 0)
    (hx : x ∈ ball (0 : MPt) r_pt) (a b : Index) :
    jetTrunc N (fun ε =>
      trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x a b -
      trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x a b) = 0 := by
  let A_n := fun ε => trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x
  let A_t := fun ε => trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x
  let I₁ : ℂ → Matrix Index Index ℂ := fun ε => (A_n ε)⁻¹
  let I₂ : ℂ → Matrix Index Index ℂ := fun ε => (A_t ε)⁻¹
  have hgrid_in : ∀ j : Fin 9,
      (![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈
        ball (0 : K5Dir) r_dir := fun j => by
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun m => ?_
    fin_cases j <;> fin_cases m <;> simp [nineDirectionGrid, zero_lt_one.trans hrdir, hrdir]
  let αn : Fin 9 → ℂ → Index → ℂ := fun j ε c =>
    fderiv ℂ (fun y => ft4GraphLift next.graph ε (false, false) y
      ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single c 1)
  let αt : Fin 9 → ℂ → Index → ℂ := fun j ε c =>
    fderiv ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y
      ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single c 1)
  have hαn_A : ∀ j c, AnalyticAt ℂ (fun ε => αn j ε c) 0 := fun j c => by
    have heq : (fun ε => αn j ε c) = fun ε => ∑ l ∈ Finset.range (N + 2),
        fderiv ℂ (fun y => jetCoeff (N + 1) (next.graph (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l) x
            (Pi.single c 1) * ε ^ l :=
      funext fun ε => cc_graph_space_fderiv_lift next hGn_ana (false, false) hx (hgrid_in j) ε c
    rw [heq]; exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)
  have hαt_A : ∀ j c, AnalyticAt ℂ (fun ε => αt j ε c) 0 := fun j c => by
    have heq : (fun ε => αt j ε c) = fun ε => ∑ l ∈ Finset.range (N + 2),
        fderiv ℂ (fun y => jetCoeff (N + 1) (trial.graph (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) l) x
            (Pi.single c 1) * ε ^ l :=
      funext fun ε => cc_graph_space_fderiv_lift trial hGt_ana (false, false) hx (hgrid_in j) ε c
    rw [heq]; exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)
  have hα_eq : ∀ j c, jetTrunc N (fun ε => αn j ε c) = jetTrunc N (fun ε => αt j ε c) := fun j c => by
    have hsub : (fun ε => αn j ε c - αt j ε c) = fun ε => ε ^ (N + 1) * fderiv ℂ (fun y =>
        jetCoeff (N + 1) (next.graph (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (N + 1) -
        jetCoeff (N + 1) (trial.graph (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (N + 1)) x
        (Pi.single c 1) :=
      funext fun ε => hfderiv_space_diff x hx _ (hgrid_in j) ε c
    have h0 : jetTrunc N (fun ε => αn j ε c - αt j ε c) = 0 := by
      rw [hsub, cc_jetTrunc_mul N (cc_analyticAt_id_pow (N + 1)) analyticAt_const,
        cc_jetTrunc_pow N (N + 1), parameter_pow_succ, zero_mul]
    rw [cc_jetTrunc_sub N (hαn_A j c) (hαt_A j c)] at h0
    exact sub_eq_zero.mp h0
  have hαt0 : ∀ j c, αt j 0 c = ft2FlatScalar (false, false) (Pi.single c 1)
      ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := fun j c => by
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    have hev : (fun y => ft4GraphLift trial.graph 0 (false, false) y qj) =ᶠ[𝓝 x]
        fun y => ft2FlatScalar (false, false) y qj :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
        change jetLift (N + 1) (trial.graph (false, false) y qj) 0 = _
        rw [cc_jetLift_zero, hRes_t y hy qj]
    have hclm : (fun y => ft2FlatScalar (false, false) y qj) = ⇑(ft2ScalarCLM (false, false) qj) :=
      funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
    dsimp only [αt]
    rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]; simp [ft2ScalarCLM, ft2FlatScalar, qj]
  have hsym₁ : ∀ ε c d, I₁ ε c d = I₁ ε d c := fun ε c d => by
    have ht : (A_n ε)ᵀ = A_n ε := by ext p q; exact hAn_sym ε x q p
    have hti : (I₁ ε)ᵀ = I₁ ε := by dsimp only [I₁]; rw [Matrix.transpose_nonsing_inv, ht]
    exact congrFun (congrFun hti d) c
  have hsym₂ : ∀ ε c d, I₂ ε c d = I₂ ε d c := fun ε c d => by
    have ht : (A_t ε)ᵀ = A_t ε := by ext p q; exact hAt_sym ε x q p
    have hti : (I₂ ε)ᵀ = I₂ ε := by dsimp only [I₂]; rw [Matrix.transpose_nonsing_inv, ht]
    exact congrFun (congrFun hti d) c
  have htr : jetTrunc N (fun ε => ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) = 0 := by
    have hev : (fun ε => ∑ c : Index, ∑ d : Index, FixedTangent.metric c d * (I₁ ε c d - I₂ ε c d)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => 0 := by
      filter_upwards [hAn_tr, hAt_tr] with ε hεn hεt
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hεn.2, hεt.2, sub_self]
    rw [cc_jetTrunc_congr N hev, cc_jetTrunc_zero]
  have hnull : ∀ j : Fin 9, jetTrunc N (fun ε =>
      ∑ c : Index, ∑ d : Index, αt j ε c * (I₁ ε c d - I₂ ε c d) * αt j ε d) = 0 := fun j => by
    have hEt : jetTrunc N (fun ε => ∑ c : Index, ∑ d : Index, αt j ε c * I₂ ε c d * αt j ε d) = 0 := by
      have hr := congrArg (restriction N) (hEik_t _ (hgrid_in j))
      rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), map_zero] at hr
      have heq : (fun ε => ∑ c : Index, ∑ d : Index, αt j ε c * I₂ ε c d * αt j ε d) =
          fun ε => ft14LightStageEik
            (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
            (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x)⁻¹ x
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
        funext fun ε => by
          unfold ft14LightStageEik; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => mul_assoc (αt j ε c) (I₂ ε c d) (αt j ε d)
      rwa [heq]
    have hEn_n : jetTrunc N (fun ε => ∑ c : Index, ∑ d : Index, αn j ε c * I₁ ε c d * αn j ε d) = 0 := by
      have hr := congrArg (restriction N) (hEik_n _ (hgrid_in j))
      rw [C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N), map_zero] at hr
      have heq : (fun ε => ∑ c : Index, ∑ d : Index, αn j ε c * I₁ ε c d * αn j ε d) =
          fun ε => ft14LightStageEik
            (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
            (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x)⁻¹ x
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
        funext fun ε => by
          unfold ft14LightStageEik; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => mul_assoc (αn j ε c) (I₁ ε c d) (αn j ε d)
      rwa [heq]
    have hEn_t : jetTrunc N (fun ε => ∑ c : Index, ∑ d : Index, αt j ε c * I₁ ε c d * αt j ε d) = 0 := by
      rw [← hEn_n,
        cc_jetTrunc_sum N Finset.univ _ fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ => ((hαt_A j c).fun_mul (hAn_inv_e c d)).fun_mul (hαt_A j d),
        cc_jetTrunc_sum N Finset.univ _ fun c _ =>
          Finset.analyticAt_fun_sum Finset.univ fun d _ => ((hαn_A j c).fun_mul (hAn_inv_e c d)).fun_mul (hαn_A j d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [cc_jetTrunc_sum N Finset.univ _ fun d _ => ((hαt_A j c).fun_mul (hAn_inv_e c d)).fun_mul (hαt_A j d),
        cc_jetTrunc_sum N Finset.univ _ fun d _ => ((hαn_A j c).fun_mul (hAn_inv_e c d)).fun_mul (hαn_A j d)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [cc_jetTrunc_mul N ((hαt_A j c).fun_mul (hAn_inv_e c d)) (hαt_A j d),
        cc_jetTrunc_mul N (hαt_A j c) (hAn_inv_e c d),
        cc_jetTrunc_mul N ((hαn_A j c).fun_mul (hAn_inv_e c d)) (hαn_A j d),
        cc_jetTrunc_mul N (hαn_A j c) (hAn_inv_e c d),
        hα_eq j c, hα_eq j d]
    have hsplit : (fun ε => ∑ c : Index, ∑ d : Index, αt j ε c * (I₁ ε c d - I₂ ε c d) * αt j ε d) =
        fun ε => (∑ c : Index, ∑ d : Index, αt j ε c * I₁ ε c d * αt j ε d) -
          (∑ c : Index, ∑ d : Index, αt j ε c * I₂ ε c d * αt j ε d) := funext fun ε => by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hsplit, cc_jetTrunc_sub N
      (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ => ((hαt_A j c).fun_mul (hAn_inv_e c d)).fun_mul (hαt_A j d))
      (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ => ((hαt_A j c).fun_mul (hAt_inv_e c d)).fun_mul (hαt_A j d)),
      hEn_t, hEt, sub_self]
  have hI0 : I₁ 0 = I₂ 0 := by dsimp only [I₁, I₂, A_n, A_t]; rw [hAn0, hAt0]
  have hI_eq := cc_auxInv_eq_of_nine_null hAn_inv_e hAt_inv_e hI0 hαt_A hαt0 hsym₁ hsym₂ htr hnull
  have hη_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
    Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hdet_I1 : (I₁ 0).det ≠ 0 := by dsimp only [I₁, A_n]; rw [hAn0, hη_inv]; exact cc_metric_det
  have hdet_I2 : (I₂ 0).det ≠ 0 := by dsimp only [I₂, A_t]; rw [hAt0, hη_inv]; exact cc_metric_det
  have hInv2 := cc_jetTrunc_mat_inv_congr N I₁ I₂ hAn_inv_e hAt_inv_e hdet_I1 hdet_I2 hI_eq a b
  have hev1 : (fun ε => (I₁ ε)⁻¹ a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => A_n ε a b :=
    hAn_tr.mono fun ε hε => by
      dsimp only [I₁]; rw [Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul (A_n ε) (isUnit_iff_ne_zero.2 hε.1))]
  have hev2 : (fun ε => (I₂ ε)⁻¹ a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => A_t ε a b :=
    hAt_tr.mono fun ε hε => by
      dsimp only [I₂]; rw [Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul (A_t ε) (isUnit_iff_ne_zero.2 hε.1))]
  rw [cc_jetTrunc_congr N hev1, cc_jetTrunc_congr N hev2] at hInv2
  rw [cc_jetTrunc_sub N (hAn_e a b) (hAt_e a b)]
  exact sub_eq_zero.2 hInv2

private theorem cc_eikonal_inv_shift [FT13EikLinCtx] {N : ℕ}
    {A_n A_t : ℂ → Matrix Index Index ℂ}
    (hAn_e : ∀ c d : Index, AnalyticAt ℂ (fun ε => A_n ε c d) 0)
    (hAt_e : ∀ c d : Index, AnalyticAt ℂ (fun ε => A_t ε c d) 0)
    (hAn0 : A_n 0 = FixedTangent.metric) (hAt0 : A_t 0 = FixedTangent.metric)
    (hAn_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (A_n ε).det ≠ 0)
    (hAt_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (A_t ε).det ≠ 0)
    (hA_prev : ∀ c d : Index, jetTrunc N (fun ε => A_n ε c d - A_t ε c d) = 0) (a b : Index) :
    let δA : Matrix Index Index ℂ := fun c d => ampTaylorCoeff (fun ε => A_n ε c d - A_t ε c d) (N + 1)
    jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) =
      (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) •
        highestGenerator N := by
  intro δA
  have hAn_inv_e : ∀ c d : Index, AnalyticAt ℂ (fun ε => (A_n ε)⁻¹ c d) 0 := fun c d =>
    AnalyticMatrixInverse.analyticAt_inverse_component A_n hAn_e (by rw [hAn0]; exact cc_metric_det) c d
  have hAt_inv_e : ∀ c d : Index, AnalyticAt ℂ (fun ε => (A_t ε)⁻¹ c d) 0 := fun c d =>
    AnalyticMatrixInverse.analyticAt_inverse_component A_t hAt_e (by rw [hAt0]; exact cc_metric_det) c d
  have hev : (fun ε => (A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => -(∑ c : Index, ∑ d : Index, (A_t ε)⁻¹ a c * (A_n ε c d - A_t ε c d) * (A_n ε)⁻¹ d b) := by
    filter_upwards [hAn_det, hAt_det] with ε hεn hεt
    have hmat : (A_n ε)⁻¹ - (A_t ε)⁻¹ = -((A_t ε)⁻¹ * (A_n ε - A_t ε) * (A_n ε)⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (A_n ε) (isUnit_iff_ne_zero.2 hεn), Matrix.mul_one,
        Matrix.nonsing_inv_mul (A_t ε) (isUnit_iff_ne_zero.2 hεt), Matrix.one_mul]; abel
    simpa only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc] using congrFun (congrFun hmat a) b
  have ht_ana : ∀ c d : Index, AnalyticAt ℂ (fun ε => (A_t ε)⁻¹ a c * (A_n ε c d - A_t ε c d) * (A_n ε)⁻¹ d b) 0 :=
    fun c d => ((hAt_inv_e a c).fun_mul ((hAn_e c d).fun_sub (hAt_e c d))).fun_mul (hAn_inv_e d b)
  rw [cc_jetTrunc_congr (N + 1) hev,
    cc_jetTrunc_neg (N + 1) (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => ht_ana c d),
    cc_jetTrunc_sum (N + 1) Finset.univ _ fun c _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => ht_ana c d]
  have hη_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
    Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hsum_val : (∑ c : Index, jetTrunc (N + 1) (fun ε => ∑ d : Index,
        (A_t ε)⁻¹ a c * (A_n ε c d - A_t ε c d) * (A_n ε)⁻¹ d b)) =
      (∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b) •
        highestGenerator N := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cc_jetTrunc_sum (N + 1) Finset.univ _ fun d _ =>
        ((hAt_inv_e a c).fun_mul ((hAn_e c d).fun_sub (hAt_e c d))).fun_mul (hAn_inv_e d b),
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cc_jetTrunc_mul (N + 1) ((hAt_inv_e a c).fun_mul ((hAn_e c d).fun_sub (hAt_e c d))) (hAn_inv_e d b),
      cc_jetTrunc_mul (N + 1) (hAt_inv_e a c) ((hAn_e c d).fun_sub (hAt_e c d)),
      cc_jetTrunc_top_of_prev_zero N (hA_prev c d)]
    calc jetTrunc (N + 1) (fun ε => (A_t ε)⁻¹ a c) * (δA c d • highestGenerator N) *
          jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ d b)
        = δA c d • ((jetTrunc (N + 1) (fun ε => (A_t ε)⁻¹ a c) * highestGenerator N) *
            jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ d b)) := by rw [mul_smul_comm, smul_mul_assoc]
      _ = (FixedTangent.metric a c * δA c d * FixedTangent.metric d b) • highestGenerator N := by
            rw [cc_jetTrunc_mul_highest N (hAt_inv_e a c), smul_mul_assoc, mul_comm (highestGenerator N),
              cc_jetTrunc_mul_highest N (hAn_inv_e d b), smul_smul, smul_smul, hAt0, hAn0, hη_inv]
            congr 1; ring
  rw [hsum_val, neg_smul]

private theorem cc_eikonal_trace_zero [FT13EikLinCtx] {N : ℕ}
    {A_n A_t : ℂ → Matrix Index Index ℂ}
    (hAn_inv_e : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A_n ε)⁻¹ a b) 0)
    (hAt_inv_e : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A_t ε)⁻¹ a b) 0)
    (hAn_tr : ∀ᶠ ε in 𝓝 (0 : ℂ), ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_n ε)⁻¹ a b = 4)
    (hAt_tr : ∀ᶠ ε in 𝓝 (0 : ℂ), ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_t ε)⁻¹ a b = 4)
    {δA : Matrix Index Index ℂ}
    (hInv_shift : ∀ a b : Index, jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) =
      (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) •
        highestGenerator N) :
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * δA a b) = 0 := by
  have hev0 : (fun ε => ∑ a : Index, ∑ b : Index,
      FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [hAn_tr, hAt_tr] with ε hεn hεt
    have hsplit : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b)) =
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_n ε)⁻¹ a b) -
          (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_t ε)⁻¹ a b) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hεn, hεt, sub_self]
  have hjt0 : jetTrunc (N + 1) (fun ε => ∑ a : Index, ∑ b : Index,
      FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b)) = 0 := by
    rw [cc_jetTrunc_congr (N + 1) hev0, cc_jetTrunc_zero]
  rw [cc_jetTrunc_sum (N + 1) Finset.univ
      (fun a ε => ∑ b : Index, FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b))
      fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        analyticAt_const.fun_mul ((hAn_inv_e a b).fun_sub (hAt_inv_e a b))] at hjt0
  have hinner : ∀ a : Index, jetTrunc (N + 1) (fun ε => ∑ b : Index,
        FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b)) =
      (∑ b : Index, FixedTangent.metric a b *
        (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b))) •
          highestGenerator N := fun a => by
    rw [cc_jetTrunc_sum (N + 1) Finset.univ
        (fun b ε => FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b))
        fun b _ => analyticAt_const.fun_mul ((hAn_inv_e a b).fun_sub (hAt_inv_e a b)), Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cc_jetTrunc_mul (N + 1) analyticAt_const ((hAn_inv_e a b).fun_sub (hAt_inv_e a b)),
      cc_jetTrunc_const, hInv_shift a b, ← Algebra.smul_def, smul_smul]
  have hη_sq : ∀ b c : Index,
      (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) = if b = c then 1 else 0 := by
    intro b c
    have h := congrFun (congrFun FixedTangent.metric_mul_self b) c
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by rw [cc_eta_sym a b]
  have hsum_s : (∑ a : Index, jetTrunc (N + 1) (fun ε => ∑ b : Index,
        FixedTangent.metric a b * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b))) =
      (-(∑ c : Index, ∑ d : Index, FixedTangent.metric c d * δA c d)) • highestGenerator N := by
    simp_rw [hinner]
    rw [← Finset.sum_smul]
    congr 1
    calc (∑ a : Index, ∑ b : Index, FixedTangent.metric a b *
            (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)))
        = -(∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
            FixedTangent.metric a b * FixedTangent.metric a c * δA c d * FixedTangent.metric d b) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_neg, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
      _ = -(∑ c : Index, ∑ d : Index,
            (∑ b : Index, (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) *
              FixedTangent.metric d b) * δA c d) := by
            congr 1; rw [Finset.sum_comm]
            have h1 : (∑ b : Index, ∑ a : Index, ∑ c : Index, ∑ d : Index,
                FixedTangent.metric a b * FixedTangent.metric a c * δA c d * FixedTangent.metric d b) =
                ∑ b : Index, ∑ c : Index, ∑ d : Index,
                  (∑ a : Index, FixedTangent.metric a b * FixedTangent.metric a c) *
                    FixedTangent.metric d b * δA c d := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
      _ = -(∑ c : Index, ∑ d : Index, FixedTangent.metric c d * δA c d) := by
            congr 1
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            simp_rw [hη_sq]; simp [cc_eta_sym d c]
  rw [hsum_s] at hjt0
  have h0 := cc_highestGenerator_smul_inj (hjt0.trans (zero_smul ℂ (highestGenerator N)).symm)
  linear_combination -h0

private theorem cc_eikonal_lin_quad [FT13EikLinCtx] {N : ℕ}
    {vn vt : ℂ → Index → ℂ} {A_n A_t : ℂ → Matrix Index Index ℂ}
    {δA : Matrix Index Index ℂ} {q : K5Dir} {D : Index → ℂ}
    (hvn_ana : ∀ a : Index, AnalyticAt ℂ (fun ε => vn ε a) 0)
    (hvt_ana : ∀ a : Index, AnalyticAt ℂ (fun ε => vt ε a) 0)
    (hAn_inv_e : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A_n ε)⁻¹ a b) 0)
    (hAt_inv_e : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A_t ε)⁻¹ a b) 0)
    (hvn0 : ∀ a : Index, vn 0 a = ft2FlatScalar (false, false) (Pi.single a 1) q)
    (hvt0 : ∀ a : Index, vt 0 a = ft2FlatScalar (false, false) (Pi.single a 1) q)
    (hAn0 : A_n 0 = FixedTangent.metric) (hAt0 : A_t 0 = FixedTangent.metric)
    (hv_jt : ∀ a : Index, jetTrunc (N + 1) (fun ε => vn ε a - vt ε a) = D a • highestGenerator N)
    (hInv_shift : ∀ a b : Index, jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) =
      (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) •
        highestGenerator N)
    (hEik_diff0 : jetTrunc (N + 1) (fun ε =>
      (∑ a : Index, ∑ b : Index, vn ε a * (A_n ε)⁻¹ a b * vn ε b) -
      (∑ a : Index, ∑ b : Index, vt ε a * (A_t ε)⁻¹ a b * vt ε b)) = 0) :
    let k : MPt := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
    2 * (∑ a : Index, k a * D a) = metricPair δA k k := by
  intro k
  let α : Index → ℂ := fun a => ft2FlatScalar (false, false) (Pi.single a 1) q
  have hη_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
    Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hsplit_eik : (fun ε =>
      (∑ a : Index, ∑ b : Index, vn ε a * (A_n ε)⁻¹ a b * vn ε b) -
      (∑ a : Index, ∑ b : Index, vt ε a * (A_t ε)⁻¹ a b * vt ε b)) =
      fun ε => ∑ a : Index, ∑ b : Index,
        ((vn ε a - vt ε a) * (A_n ε)⁻¹ a b * vn ε b +
         vt ε a * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) * vn ε b +
         vt ε a * (A_t ε)⁻¹ a b * (vn ε b - vt ε b)) := funext fun ε => by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hterm_jt : ∀ a b : Index,
      jetTrunc (N + 1) (fun ε =>
        (vn ε a - vt ε a) * (A_n ε)⁻¹ a b * vn ε b +
        vt ε a * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) * vn ε b +
        vt ε a * (A_t ε)⁻¹ a b * (vn ε b - vt ε b)) =
      (D a * FixedTangent.metric a b * α b +
       α a * (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) * α b +
       α a * FixedTangent.metric a b * D b) • highestGenerator N := fun a b => by
    have ha1 := (((hvn_ana a).fun_sub (hvt_ana a)).fun_mul (hAn_inv_e a b)).fun_mul (hvn_ana b)
    have ha2 := ((hvt_ana a).fun_mul ((hAn_inv_e a b).fun_sub (hAt_inv_e a b))).fun_mul (hvn_ana b)
    have ha3 := ((hvt_ana a).fun_mul (hAt_inv_e a b)).fun_mul ((hvn_ana b).fun_sub (hvt_ana b))
    rw [cc_jetTrunc_add (N + 1) (ha1.fun_add ha2) ha3, cc_jetTrunc_add (N + 1) ha1 ha2,
      cc_jetTrunc_mul (N + 1) (((hvn_ana a).fun_sub (hvt_ana a)).fun_mul (hAn_inv_e a b)) (hvn_ana b),
      cc_jetTrunc_mul (N + 1) ((hvn_ana a).fun_sub (hvt_ana a)) (hAn_inv_e a b),
      cc_jetTrunc_mul (N + 1) ((hvt_ana a).fun_mul ((hAn_inv_e a b).fun_sub (hAt_inv_e a b))) (hvn_ana b),
      cc_jetTrunc_mul (N + 1) (hvt_ana a) ((hAn_inv_e a b).fun_sub (hAt_inv_e a b)),
      cc_jetTrunc_mul (N + 1) ((hvt_ana a).fun_mul (hAt_inv_e a b)) ((hvn_ana b).fun_sub (hvt_ana b)),
      cc_jetTrunc_mul (N + 1) (hvt_ana a) (hAt_inv_e a b),
      hv_jt a, hv_jt b, hInv_shift a b]
    have h1 : D a • highestGenerator N *
          jetTrunc (N + 1) (fun ε => (A_n ε)⁻¹ a b) * jetTrunc (N + 1) (fun ε => vn ε b) =
        (D a * FixedTangent.metric a b * α b) • highestGenerator N := by
      rw [smul_mul_assoc, mul_comm (highestGenerator N), cc_jetTrunc_mul_highest N (hAn_inv_e a b),
        smul_smul, smul_mul_assoc, mul_comm (highestGenerator N), cc_jetTrunc_mul_highest N (hvn_ana b),
        smul_smul, hAn0, hη_inv, hvn0 b]
    have h2 : jetTrunc (N + 1) (fun ε => vt ε a) *
          ((-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) •
            highestGenerator N) * jetTrunc (N + 1) (fun ε => vn ε b) =
        (α a * (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) * α b) •
          highestGenerator N := by
      rw [mul_smul_comm, cc_jetTrunc_mul_highest N (hvt_ana a), smul_smul, smul_mul_assoc,
        mul_comm (highestGenerator N), cc_jetTrunc_mul_highest N (hvn_ana b), smul_smul,
        hvt0 a, hvn0 b]; congr 1; ring
    have h3 : jetTrunc (N + 1) (fun ε => vt ε a) * jetTrunc (N + 1) (fun ε => (A_t ε)⁻¹ a b) *
          (D b • highestGenerator N) =
        (α a * FixedTangent.metric a b * D b) • highestGenerator N := by
      rw [mul_assoc, mul_smul_comm, cc_jetTrunc_mul_highest N (hAt_inv_e a b),
        mul_smul_comm, mul_smul_comm, cc_jetTrunc_mul_highest N (hvt_ana a), smul_smul, smul_smul,
        hvt0 a, hAt0, hη_inv]; congr 1; ring
    rw [h1, h2, h3, ← add_smul, ← add_smul]
  have hterm_ana : ∀ a b : Index, AnalyticAt ℂ (fun ε =>
        (vn ε a - vt ε a) * (A_n ε)⁻¹ a b * vn ε b +
        vt ε a * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) * vn ε b +
        vt ε a * (A_t ε)⁻¹ a b * (vn ε b - vt ε b)) 0 := fun a b =>
    ((((hvn_ana a).fun_sub (hvt_ana a)).fun_mul (hAn_inv_e a b)).fun_mul (hvn_ana b)).fun_add
      (((hvt_ana a).fun_mul ((hAn_inv_e a b).fun_sub (hAt_inv_e a b))).fun_mul (hvn_ana b)) |>.fun_add
      (((hvt_ana a).fun_mul (hAt_inv_e a b)).fun_mul ((hvn_ana b).fun_sub (hvt_ana b)))
  rw [hsplit_eik, cc_jetTrunc_sum (N + 1) Finset.univ _ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => hterm_ana a b] at hEik_diff0
  have hinner : ∀ a : Index, jetTrunc (N + 1) (fun ε => ∑ b : Index,
        ((vn ε a - vt ε a) * (A_n ε)⁻¹ a b * vn ε b +
         vt ε a * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) * vn ε b +
         vt ε a * (A_t ε)⁻¹ a b * (vn ε b - vt ε b))) =
      (∑ b : Index,
        (D a * FixedTangent.metric a b * α b +
         α a * (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) * α b +
         α a * FixedTangent.metric a b * D b)) • highestGenerator N := fun a => by
    rw [cc_jetTrunc_sum (N + 1) Finset.univ _ fun b _ => hterm_ana a b, Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => hterm_jt a b
  have hterm1 : (∑ a : Index, ∑ b : Index, D a * FixedTangent.metric a b * α b) = ∑ a : Index, k a * D a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [k, α]
    rw [← cc_eta_alpha q a, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hterm3 : (∑ a : Index, ∑ b : Index, α a * FixedTangent.metric a b * D b) = ∑ b : Index, k b * D b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [k, α]
    rw [← cc_alpha_eta q b, Finset.sum_mul]
  have hterm2 : (∑ a : Index, ∑ b : Index,
        α a * (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA c d * FixedTangent.metric d b)) * α b) =
      -metricPair δA k k := by
    rw [← cc_eta_quad_contract δA q, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hsum_eik : (∑ a : Index, jetTrunc (N + 1) (fun ε => ∑ b : Index,
        ((vn ε a - vt ε a) * (A_n ε)⁻¹ a b * vn ε b +
         vt ε a * ((A_n ε)⁻¹ a b - (A_t ε)⁻¹ a b) * vn ε b +
         vt ε a * (A_t ε)⁻¹ a b * (vn ε b - vt ε b)))) =
      (2 * (∑ a : Index, k a * D a) - metricPair δA k k) • highestGenerator N := by
    simp_rw [hinner]; rw [← Finset.sum_smul]; congr 1
    simp only [Finset.sum_add_distrib]
    rw [hterm1, hterm2, hterm3]; ring
  rw [hsum_eik] at hEik_diff0
  exact sub_eq_zero.mp (cc_highestGenerator_smul_inj (hEik_diff0.trans (zero_smul ℂ (highestGenerator N)).symm))

/-- **Eikonal and trace linearization (M1b)**: when `next` and `trial` agree through order `N` on
`(false, false)` graphs and both satisfy the `(N + 1)`-jet eikonal equation, the top-order
auxiliary-metric shift `δA` is analytic on `ball 0 r_pt`, symmetric, trace-free with respect to
`FixedTangent.metric`, and satisfies `2 * fderiv (δG · q) x k = metricPair (δA x) k k` for every
null direction `k = ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]`. -/
private theorem ft13_eikonal_linearize [FT13EikLinCtx] {N : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir : ℝ} (_hrpt : 0 < r_pt) (hrdir : 1 < r_dir)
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
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε y)⁻¹ y q) = 0) :
    let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
    let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
    let δA : MPt → Matrix Index Index ℂ := fun x a b =>
      ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
    let δG : MPt → K5Dir → ℂ := fun x q =>
      jetCoeff (N + 1) (next.graph (false, false) x q) (N + 1) -
        jetCoeff (N + 1) (trial.graph (false, false) x q) (N + 1)
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      jetTrunc N (fun ε => A_n ε x a b - A_t ε x a b) = 0) ∧
    (∀ a b : Index, AnalyticOnNhd ℂ (fun x => δA x a b) (ball (0 : MPt) r_pt)) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index, δA x a b = δA x b a) ∧
    (∀ x ∈ ball (0 : MPt) r_pt,
      (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * δA x a b) = 0) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      let k : MPt := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
      2 * fderiv ℂ (fun y => δG y q) x k = metricPair (δA x) k k) := by
  intro A_t A_n δA δG
  have hGt_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (trial.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun i k =>
    C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_t_hol i k)
  have hGn_ana : ∀ i k, AnalyticOnNhd ℂ
      (fun p : MPt × K5Dir => jetCoeff (N + 1) (next.graph i p.1 p.2) k)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := fun i k =>
    C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_n_hol i k)
  have hAt_basic := cc_trialMetric_basic trial hrdir hGt_ana hRes_t
  have hAt_sym : ∀ ε x a b, A_t ε x a b = A_t ε x b a := hAt_basic.1
  have hAt0 : ∀ x ∈ ball (0 : MPt) r_pt, A_t 0 x = FixedTangent.metric := hAt_basic.2.2.1
  have hAt_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A_t p.1 p.2 a b) (0, x) := hAt_basic.2.2.2.1
  have hAt_tr : ∀ x ∈ ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ),
      (A_t ε x).det ≠ 0 ∧ ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_t ε x)⁻¹ a b = 4 :=
    hAt_basic.2.2.2.2
  have hAn_basic := cc_trialMetric_basic next hrdir hGn_ana hRes_n
  have hAn_sym : ∀ ε x a b, A_n ε x a b = A_n ε x b a := hAn_basic.1
  have hAn0 : ∀ x ∈ ball (0 : MPt) r_pt, A_n 0 x = FixedTangent.metric := hAn_basic.2.2.1
  have hAn_ana : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A_n p.1 p.2 a b) (0, x) := hAn_basic.2.2.2.1
  have hAn_tr : ∀ x ∈ ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ),
      (A_n ε x).det ≠ 0 ∧ ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A_n ε x)⁻¹ a b = 4 :=
    hAn_basic.2.2.2.2
  have hfderiv_space_diff : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      ∀ ε : ℂ, ∀ a : Index,
        fderiv ℂ (fun y => ft4GraphLift next.graph ε (false, false) y q) x (Pi.single a 1) -
          fderiv ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y q) x (Pi.single a 1) =
        ε ^ (N + 1) * fderiv ℂ (fun y => δG y q) x (Pi.single a 1) := by
    intro x hx q hq ε a
    have hev : (fun y => ft4GraphLift next.graph ε (false, false) y q) =ᶠ[𝓝 x]
        fun y => ft4GraphLift trial.graph ε (false, false) y q + ε ^ (N + 1) * δG y q := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      change jetLift (N + 1) (next.graph (false, false) y q) ε =
        jetLift (N + 1) (trial.graph (false, false) y q) ε + ε ^ (N + 1) * δG y q
      rw [cc_jetLift_eq_sum (N + 1), cc_jetLift_eq_sum (N + 1)]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have hlow : ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (next.graph (false, false) y q) l * ε ^ l =
          ∑ l ∈ Finset.range (N + 1), jetCoeff (N + 1) (trial.graph (false, false) y q) l * ε ^ l := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← cc_jetCoeff_restriction _ hle, ← cc_jetCoeff_restriction _ hle, hRestr_G y hy q hq]
      rw [hlow]; dsimp only [δG]; ring
    have hd_t : DifferentiableAt ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y q) x := by
      have heq : (fun y => ft4GraphLift trial.graph ε (false, false) y q) =
          fun y => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (trial.graph (false, false) y q) l * ε ^ l :=
        funext fun y => cc_jetLift_eq_sum (N + 1) _ ε
      rw [heq]
      exact (Finset.analyticAt_fun_sum _ fun l _ =>
        (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (trial.graph (false, false) p.1 p.2) l)
          (f := fun y : MPt => (y, q))
          (hGt_ana (false, false) l (x, q) ⟨hx, hq⟩) (analyticAt_id.prod analyticAt_const)).fun_mul
          analyticAt_const).differentiableAt
    have hd_δ : DifferentiableAt ℂ (fun y => δG y q) x :=
      ((AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (next.graph (false, false) p.1 p.2) (N + 1))
          (f := fun y : MPt => (y, q))
          (hGn_ana (false, false) (N + 1) (x, q) ⟨hx, hq⟩) (analyticAt_id.prod analyticAt_const)).fun_sub
        (AnalyticAt.comp (g := fun p : MPt × K5Dir => jetCoeff (N + 1) (trial.graph (false, false) p.1 p.2) (N + 1))
          (f := fun y : MPt => (y, q))
          (hGt_ana (false, false) (N + 1) (x, q) ⟨hx, hq⟩) (analyticAt_id.prod analyticAt_const))).differentiableAt
    rw [hev.fderiv_eq (𝕜 := ℂ), (hd_t.hasFDerivAt.fun_add (hd_δ.hasFDerivAt.const_mul (ε ^ (N + 1)))).fderiv]
    change (fderiv ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y q) x (Pi.single a 1) +
        ε ^ (N + 1) * fderiv ℂ (fun y => δG y q) x (Pi.single a 1)) -
      fderiv ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y q) x (Pi.single a 1) = _
    ring
  have hAn_e : ∀ x ∈ ball (0 : MPt) r_pt, ∀ c d : Index, AnalyticAt ℂ (fun ε => A_n ε x c d) 0 :=
    fun x hx c d => AnalyticAt.comp (g := fun p : ℂ × MPt => A_n p.1 p.2 c d)
      (f := fun ε : ℂ => (ε, x)) (hAn_ana x hx c d) (analyticAt_id.prod analyticAt_const)
  have hAt_e : ∀ x ∈ ball (0 : MPt) r_pt, ∀ c d : Index, AnalyticAt ℂ (fun ε => A_t ε x c d) 0 :=
    fun x hx c d => AnalyticAt.comp (g := fun p : ℂ × MPt => A_t p.1 p.2 c d)
      (f := fun ε : ℂ => (ε, x)) (hAt_ana x hx c d) (analyticAt_id.prod analyticAt_const)
  have hAn_inv_e : ∀ x ∈ ball (0 : MPt) r_pt, ∀ c d : Index, AnalyticAt ℂ (fun ε => (A_n ε x)⁻¹ c d) 0 :=
    fun x hx c d => AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => A_n ε x)
      (hAn_e x hx) (by rw [hAn0 x hx]; exact cc_metric_det) c d
  have hAt_inv_e : ∀ x ∈ ball (0 : MPt) r_pt, ∀ c d : Index, AnalyticAt ℂ (fun ε => (A_t ε x)⁻¹ c d) 0 :=
    fun x hx c d => AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => A_t ε x)
      (hAt_e x hx) (by rw [hAt0 x hx]; exact cc_metric_det) c d
  have hA_prev : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      jetTrunc N (fun ε => A_n ε x a b - A_t ε x a b) = 0 := fun x hx a b =>
    cc_eikonal_prev_eq trial next hrdir hGt_ana hGn_ana hRes_t hAn_sym hAt_sym (hAn0 x hx) (hAt0 x hx)
      (hAn_e x hx) (hAt_e x hx) (hAn_inv_e x hx) (hAt_inv_e x hx) (hAn_tr x hx) (hAt_tr x hx)
      hfderiv_space_diff (hEik_t x hx) (hEik_n x hx) hx a b
  have hδA_ana : ∀ a b : Index, AnalyticOnNhd ℂ (fun x => δA x a b) (ball (0 : MPt) r_pt) := by
    intro a b x hx
    have hdiff_ana : AnalyticAt ℂ (fun p : ℂ × MPt => A_n p.1 p.2 a b - A_t p.1 p.2 a b) (0, x) :=
      (hAn_ana x hx a b).fun_sub (hAt_ana x hx a b)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hdiff_ana.eventually_analyticAt
    have hon : AnalyticOnNhd ℂ (fun p : ℂ × MPt => A_n p.1 p.2 a b - A_t p.1 p.2 a b)
        (ball (0 : ℂ) ρ ×ˢ ball x ρ) := fun p hp => by rw [ball_prod_same] at hp; exact hball hp
    exact (C_6_amp_coeff_spatial_deriv MPt (ball x ρ) ρ _ isOpen_ball hρ hon).1
      (N + 1) x (mem_ball_self hρ)
  have hδA_sym : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index, δA x a b = δA x b a := fun x _ a b => by
    dsimp only [δA]
    have heq : (fun ε => A_n ε x a b - A_t ε x a b) = fun ε => A_n ε x b a - A_t ε x b a :=
      funext fun ε => by rw [hAn_sym ε x a b, hAt_sym ε x a b]
    rw [heq]
  have hInv_shift : ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      jetTrunc (N + 1) (fun ε => (A_n ε x)⁻¹ a b - (A_t ε x)⁻¹ a b) =
        (-(∑ c : Index, ∑ d : Index, FixedTangent.metric a c * δA x c d * FixedTangent.metric d b)) •
          highestGenerator N := fun x hx a b =>
    cc_eikonal_inv_shift (hAn_e x hx) (hAt_e x hx) (hAn0 x hx) (hAt0 x hx)
      ((hAn_tr x hx).mono fun _ h => h.1) ((hAt_tr x hx).mono fun _ h => h.1) (hA_prev x hx) a b
  have hδA_tf : ∀ x ∈ ball (0 : MPt) r_pt,
      (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * δA x a b) = 0 := fun x hx =>
    cc_eikonal_trace_zero (hAn_inv_e x hx) (hAt_inv_e x hx)
      ((hAn_tr x hx).mono fun _ h => h.2) ((hAt_tr x hx).mono fun _ h => h.2) (hInv_shift x hx)
  have hEik_lin : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      let k : MPt := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
      2 * fderiv ℂ (fun y => δG y q) x k = metricPair (δA x) k k := by
    intro x hx q hq k
    let vn : ℂ → Index → ℂ := fun ε a =>
      fderiv ℂ (fun y => ft4GraphLift next.graph ε (false, false) y q) x (Pi.single a 1)
    let vt : ℂ → Index → ℂ := fun ε a =>
      fderiv ℂ (fun y => ft4GraphLift trial.graph ε (false, false) y q) x (Pi.single a 1)
    have hvn_ana : ∀ a : Index, AnalyticAt ℂ (fun ε => vn ε a) 0 := fun a => by
      have heq : (fun ε => vn ε a) = fun ε => ∑ l ∈ Finset.range (N + 2),
          fderiv ℂ (fun y => jetCoeff (N + 1) (next.graph (false, false) y q) l) x (Pi.single a 1) * ε ^ l :=
        funext fun ε => cc_graph_space_fderiv_lift next hGn_ana (false, false) hx hq ε a
      rw [heq]; exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)
    have hvt_ana : ∀ a : Index, AnalyticAt ℂ (fun ε => vt ε a) 0 := fun a => by
      have heq : (fun ε => vt ε a) = fun ε => ∑ l ∈ Finset.range (N + 2),
          fderiv ℂ (fun y => jetCoeff (N + 1) (trial.graph (false, false) y q) l) x (Pi.single a 1) * ε ^ l :=
        funext fun ε => cc_graph_space_fderiv_lift trial hGt_ana (false, false) hx hq ε a
      rw [heq]; exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (cc_analyticAt_id_pow l)
    have hvn0 : ∀ a : Index, vn 0 a = ft2FlatScalar (false, false) (Pi.single a 1) q := fun a => by
      have hev : (fun y => ft4GraphLift next.graph 0 (false, false) y q) =ᶠ[𝓝 x]
          fun y => ft2FlatScalar (false, false) y q :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
          change jetLift (N + 1) (next.graph (false, false) y q) 0 = _
          rw [cc_jetLift_zero, hRes_n y hy q]
      have hclm : (fun y => ft2FlatScalar (false, false) y q) = ⇑(ft2ScalarCLM (false, false) q) :=
        funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
      dsimp only [vn]
      rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]; simp [ft2ScalarCLM, ft2FlatScalar]
    have hvt0 : ∀ a : Index, vt 0 a = ft2FlatScalar (false, false) (Pi.single a 1) q := fun a => by
      have hev : (fun y => ft4GraphLift trial.graph 0 (false, false) y q) =ᶠ[𝓝 x]
          fun y => ft2FlatScalar (false, false) y q :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
          change jetLift (N + 1) (trial.graph (false, false) y q) 0 = _
          rw [cc_jetLift_zero, hRes_t y hy q]
      have hclm : (fun y => ft2FlatScalar (false, false) y q) = ⇑(ft2ScalarCLM (false, false) q) :=
        funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
      dsimp only [vt]
      rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]; simp [ft2ScalarCLM, ft2FlatScalar]
    have hv_jt : ∀ a : Index, jetTrunc (N + 1) (fun ε => vn ε a - vt ε a) =
        (fderiv ℂ (fun y => δG y q) x (Pi.single a 1)) • highestGenerator N := fun a => by
      have heq : (fun ε => vn ε a - vt ε a) =
          fun ε => ε ^ (N + 1) * fderiv ℂ (fun y => δG y q) x (Pi.single a 1) :=
        funext fun ε => hfderiv_space_diff x hx q hq ε a
      rw [heq, cc_jetTrunc_highest_mul N analyticAt_const]
    have hEik_diff0 : jetTrunc (N + 1) (fun ε =>
        (∑ a : Index, ∑ b : Index, vn ε a * (A_n ε x)⁻¹ a b * vn ε b) -
        (∑ a : Index, ∑ b : Index, vt ε a * (A_t ε x)⁻¹ a b * vt ε b)) = 0 := by
      have hE_n_eq : (fun ε => ∑ a : Index, ∑ b : Index, vn ε a * (A_n ε x)⁻¹ a b * vn ε b) =
          fun ε => ft14LightStageEik
            (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
            (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε x)⁻¹ x q :=
        funext fun ε => by
          unfold ft14LightStageEik; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_assoc (vn ε a) ((A_n ε x)⁻¹ a b) (vn ε b)
      have hE_t_eq : (fun ε => ∑ a : Index, ∑ b : Index, vt ε a * (A_t ε x)⁻¹ a b * vt ε b) =
          fun ε => ft14LightStageEik
            (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
            (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε x)⁻¹ x q :=
        funext fun ε => by
          unfold ft14LightStageEik; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_assoc (vt ε a) ((A_t ε x)⁻¹ a b) (vt ε b)
      rw [cc_jetTrunc_sub (N + 1)
          (Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            ((hvn_ana a).fun_mul (hAn_inv_e x hx a b)).fun_mul (hvn_ana b))
          (Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            ((hvt_ana a).fun_mul (hAt_inv_e x hx a b)).fun_mul (hvt_ana b)),
        hE_n_eq, hE_t_eq, hEik_n x hx q hq, hEik_t x hx q hq, sub_self]
    have hk_decomp : fderiv ℂ (fun y => δG y q) x k =
        ∑ a : Index, k a * fderiv ℂ (fun y => δG y q) x (Pi.single a 1) := by
      have hk_eq : k = ∑ a : Index, k a • (Pi.single a (1 : ℂ) : MPt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hk_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    rw [hk_decomp]
    exact cc_eikonal_lin_quad hvn_ana hvt_ana (hAn_inv_e x hx) (hAt_inv_e x hx)
      hvn0 hvt0 (hAn0 x hx) (hAt0 x hx) hv_jt (hInv_shift x hx) hEik_diff0
  exact ⟨hA_prev, hδA_ana, hδA_sym, hδA_tf, hEik_lin⟩


@[expose] public section

theorem S_5_ft13_eikonal_linearize_v1_v1
    (h1 : T_5_jet_coeff_basic)
    (h2 : T_6_amp_coeff_spatial_deriv)
    (h3 : T_6_jet_coeff_trunc_formula)
    (h4 : T_6_jet_trunc_lift)
    (h5 : T_6_jet_trunc_residue)
    (h6 : T_6_jet_trunc_ring_hom)
    (h7 : T_6_jet_trunc_truncate)
    (h8 : T_holo_osgood) :
    T_5_ft13_eikonal_linearize_v1 := by
  have : FT13EikLinCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨ft13_sym_tf_zero_of_null_quad, ft13_eikonal_linearize⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
