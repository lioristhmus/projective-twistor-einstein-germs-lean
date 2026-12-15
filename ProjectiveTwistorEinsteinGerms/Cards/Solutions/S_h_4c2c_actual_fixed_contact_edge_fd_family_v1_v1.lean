module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_fixed_contact_edge_fd_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators Matrix

private def s1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)

private def s1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s1DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s1DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s1DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s1DirD v f) U :=
  fun q hq => s1DirD_analyticAt v (hf q hq)

private theorem s1DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact s1DirD_analyticOnNhd v ih

private theorem s1IterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  s1DirD_iter_analyticOnNhd (s1DirY 2) (α 2)
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf))

private theorem s1DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s1DirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero =>
    intro q _
    simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => s1DirD v f (q + z • v) := by
      have hcont : ContinuousAt (fun z : ℂ => q + z • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hq0 : q + (0 : ℂ) • v = q := by simp
      have hmem : (fun z : ℂ => q + z • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.preimage_mem_nhds (by rw [hq0]; exact hU.mem_nhds hq)
      filter_upwards [hmem] with z hz
      have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
        let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => q + M w) (M 1) z :=
          ((M.hasFDerivAt (x := z)).const_add q).hasDerivAt
        have hMeq : (fun w : ℂ => q + M w) = fun w : ℂ => q + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact ((hf _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    exact ih (s1DirD_analyticOnNhd v hf) q hq

private theorem s1Cauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(s1DirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by
    have := hsub 0 (Metric.mem_closedBall_self hr.le)
    simpa using this
  have heq := s1DirD_iter_eq_iteratedDeriv v n hU hf q hq
  rw [heq]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (q + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
      let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => q + M w) (M 1) z :=
        ((M.hasFDerivAt (x := z)).const_add q).hasDerivAt
      have hMeq : (fun w : ℂ => q + M w) = fun w : ℂ => q + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (q + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

private theorem s1Cauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY rP M : ℝ}
    (hrY : 0 < rY) (hrP : 0 < rP) (hM : 0 ≤ M)
    (hsub : Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP, ‖f z‖ ≤ M)
    (α β : Fin 3 → ℕ) :
    ‖f1IterP β (f1IterY α f) q‖ ≤
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
  have hstepY : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rY,
        w + z • s1DirY i ∈ U ∧ ‖g (w + z • s1DirY i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DY i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rY ^ n := fun i S g C n hg hSw w hw =>
    s1Cauchy_1D_dir (s1DirY i) n hU hg hrY (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  have hstepP : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rP,
        w + z • s1DirP i ∈ U ∧ ‖g (w + z • s1DirP i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DP i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rP ^ n := fun i S g C n hg hSw w hw =>
    s1Cauchy_1D_dir (s1DirP i) n hU hg hrP (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  -- Nested slices fixing coordinates one by one:
  let S0 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ ‖w.1 1 - q.1 1‖ ≤ rY ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧
    w.2 ∈ Metric.closedBall q.2 rP}
  let S1 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ w.1 1 = q.1 1 ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧
    w.2 ∈ Metric.closedBall q.2 rP}
  let S2 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 ∈ Metric.closedBall q.2 rP}
  let S3 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ ‖w.2 1 - q.2 1‖ ≤ rP ∧
    ‖w.2 2 - q.2 2‖ ≤ rP}
  let S4 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ w.2 1 = q.2 1 ∧
    ‖w.2 2 - q.2 2‖ ≤ rP}
  have hmemBallY : ∀ (w : F1PhasePt),
      ‖w.1 0 - q.1 0‖ ≤ rY → ‖w.1 1 - q.1 1‖ ≤ rY → ‖w.1 2 - q.1 2‖ ≤ rY →
      w.1 ∈ Metric.closedBall q.1 rY := by
    intro w h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrY.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hmemBallP : ∀ (w : F1PhasePt),
      ‖w.2 0 - q.2 0‖ ≤ rP → ‖w.2 1 - q.2 1‖ ≤ rP → ‖w.2 2 - q.2 2‖ ≤ rP →
      w.2 ∈ Metric.closedBall q.2 rP := by
    intro w h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrP.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hY0 : ∀ w ∈ S0, ‖(f1DY 0)^[α 0] f w‖ ≤ M * ((α 0).factorial : ℝ) / rY ^ (α 0) := by
    refine hstepY 0 S0 f M (α 0) hf fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hw_mem : w + z • s1DirY 0 ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP := by
      refine ⟨hmemBallY _ ?_ ?_ ?_, ?_⟩
      · simp [s1DirY, hw.1, hz']
      · simp [s1DirY, hw.2.1]
      · simp [s1DirY, hw.2.2.1]
      · simpa [s1DirY] using hw.2.2.2
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    refine hstepY 1 S1 _ _ (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • s1DirY 1 ∈ S0 := by
      refine ⟨by simp [s1DirY, hw.1], by simp [s1DirY, hw.2.1, hz'],
        by simp [s1DirY, hw.2.2.1], by simpa [s1DirY] using hw.2.2.2⟩
    have hwU : w + z • s1DirY 1 ∈ U := hsub ⟨hmemBallY _ (by simp [hwS0.1, hrY.le])
      hwS0.2.1 hwS0.2.2.1, hwS0.2.2.2⟩
    exact ⟨hwU, hY0 _ hwS0⟩
  have hY2 : ∀ w ∈ S2, ‖f1IterY α f w‖ ≤
      ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := by
    refine hstepY 2 S2 _ _ (α 2)
      (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS1 : w + z • s1DirY 2 ∈ S1 := by
      refine ⟨by simp [s1DirY, hw.1], by simp [s1DirY, hw.1], by simp [s1DirY, hw.1, hz'],
        by simpa [s1DirY] using hw.2⟩
    have hwU : w + z • s1DirY 2 ∈ U := hsub ⟨hmemBallY _ (by simp [hwS1.1, hrY.le])
      (by simp [hwS1.2.1, hrY.le]) hwS1.2.2.1, hwS1.2.2.2⟩
    exact ⟨hwU, hY1 _ hwS1⟩
  have hP0 : ∀ w ∈ S3, ‖(f1DP 0)^[β 0] (f1IterY α f) w‖ ≤
      (((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    refine hstepP 0 S3 _ _ (β 0) (s1IterY_analyticOnNhd α hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS2 : w + z • s1DirP 0 ∈ S2 := by
      refine ⟨by simpa [s1DirP] using hw.1, hmemBallP _ (by simp [s1DirP, hw.2.1, hz'])
        (by simp [s1DirP, hw.2.2.1]) (by simp [s1DirP, hw.2.2.2])⟩
    have hwU : w + z • s1DirP 0 ∈ U := hsub ⟨by rw [hwS2.1]; exact Metric.mem_closedBall_self hrY.le, hwS2.2⟩
    exact ⟨hwU, hY2 _ hwS2⟩
  have hP1 : ∀ w ∈ S4, ‖(f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1IterY α f)) w‖ ≤
      ((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    refine hstepP 1 S4 _ _ (β 1)
      (s1DirD_iter_analyticOnNhd (s1DirP 0) (β 0) (s1IterY_analyticOnNhd α hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS3 : w + z • s1DirP 1 ∈ S3 := by
      refine ⟨by simpa [s1DirP] using hw.1, by simp [s1DirP, hw.2.1],
        by simp [s1DirP, hw.2.2.1, hz'], by simp [s1DirP, hw.2.2.2]⟩
    have hwU : w + z • s1DirP 1 ∈ U :=
      hsub ⟨by rw [hwS3.1]; exact Metric.mem_closedBall_self hrY.le,
        hmemBallP _ (by simp [hwS3.2.1, hrP.le]) hwS3.2.2.1 hwS3.2.2.2⟩
    exact ⟨hwU, hP0 _ hwS3⟩
  have hP2 : ‖f1IterP β (f1IterY α f) q‖ ≤
      (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine hstepP 2 {q} _ _ (β 2)
      (s1DirD_iter_analyticOnNhd (s1DirP 1) (β 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (β 0) (s1IterY_analyticOnNhd α hf)))
      (fun w hw z hz => ?_) q rfl
    have hwq : w = q := Set.mem_singleton_iff.mp hw
    rw [hwq]
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS4 : q + z • s1DirP 2 ∈ S4 := by
      refine ⟨by simp [s1DirP], by simp [s1DirP], by simp [s1DirP], by simp [s1DirP, hz']⟩
    have hqU : q + z • s1DirP 2 ∈ U :=
      hsub ⟨by rw [hqS4.1]; exact Metric.mem_closedBall_self hrY.le,
        hmemBallP _ (by simp [hqS4.2.1, hrP.le]) (by simp [hqS4.2.2.1, hrP.le]) hqS4.2.2.2⟩
    exact ⟨hqU, hP1 _ hqS4⟩
  have hEq : (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) =
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
    have hY0ne : rY ≠ 0 := hrY.ne'
    have hP0ne : rP ≠ 0 := hrP.ne'
    unfold f1MultiFact
    push_cast
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp [hY0ne, hP0ne]
  have _ := hM
  linarith

private theorem s1Compact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (r : ℝ) (K' : Set F1PhasePt), 0 < r ∧ IsCompact K' ∧ K' ⊆ U ∧
      ∀ q ∈ K, Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r ⊆ K' := by
  have hex : ∀ q ∈ K, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall q.1 (2 * r) ×ˢ Metric.closedBall q.2 (2 * r) ⊆ U := by
    intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hz1 : dist z.1 q.1 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.1
    have hz2 : dist z.2 q.2 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.2
    exact ⟨by linarith, by linarith⟩
  choose r_of hr_pos hr_sub using hex
  have hcov : K ⊆ ⋃ q : K, Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2) := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos q hq), Metric.mem_ball_self (hr_pos q hq)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun q : K => Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2))
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcov
  by_cases hsEmpty : s = ∅
  · refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset U, fun q hq => ?_⟩
    have hq' := hs hq
    simp [hsEmpty] at hq'
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsEmpty
    let rMin : ℝ := s.inf' hne (fun q => r_of q.1 q.2)
    have hrMin : 0 < rMin := (Finset.lt_inf'_iff hne).mpr fun q _ => hr_pos q.1 q.2
    let K' : Set F1PhasePt :=
      ⋃ q ∈ s, Metric.closedBall q.1.1 (2 * r_of q.1 q.2) ×ˢ Metric.closedBall q.1.2 (2 * r_of q.1 q.2)
    have hK'comp : IsCompact K' :=
      s.isCompact_biUnion fun q _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hK'sub : K' ⊆ U := by
      intro z hz
      simp only [K', Set.mem_iUnion] at hz
      obtain ⟨q, _, hzq⟩ := hz
      exact hr_sub q.1 q.2 hzq
    refine ⟨rMin, K', hrMin, hK'comp, hK'sub, fun q hq z hz => ?_⟩
    have hqcov := hs hq
    simp only [Set.mem_iUnion] at hqcov
    obtain ⟨q₀, hq₀s, hq₀1, hq₀2⟩ := hqcov
    have hrle : rMin ≤ r_of q₀.1 q₀.2 := Finset.inf'_le (fun q : K => r_of q.1 q.2) hq₀s
    simp only [K', Set.mem_iUnion]
    refine ⟨q₀, hq₀s, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have d1 : dist z.1 q.1 ≤ rMin := Metric.mem_closedBall.mp hz.1
      have d2 : dist q.1 q₀.1.1 < r_of q₀.1 q₀.2 := Metric.mem_ball.mp hq₀1
      linarith [dist_triangle z.1 q.1 q₀.1.1]
    · rw [Metric.mem_closedBall]
      have d1 : dist z.2 q.2 ≤ rMin := Metric.mem_closedBall.mp hz.2
      have d2 : dist q.2 q₀.1.2 < r_of q₀.1 q₀.2 := Metric.mem_ball.mp hq₀2
      linarith [dist_triangle z.2 q.2 q₀.1.2]

private theorem s1MultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (α 0 + α 1 + α 2).factorial := by
  unfold f1MultiFact
  have h1 : (α 0).factorial * (α 1).factorial ≤ (α 0 + α 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add (α 0) (α 1) |> Nat.le_of_dvd (Nat.factorial_pos _)
  have h2 : (α 0 + α 1).factorial * (α 2).factorial ≤ (α 0 + α 1 + α 2).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add (α 0 + α 1) (α 2) |>
      Nat.le_of_dvd (Nat.factorial_pos _)
  exact le_trans (Nat.mul_le_mul_right _ h1) h2

private theorem s1Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

private theorem s1MultiSum_count_le (k : ℕ) :
    ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) ≤ (3 : ℝ) ^ k := by
  have hsum : ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) = ((k + 1) * (k + 2) : ℝ) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hterm : ∀ x ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) + 1 - ((x + 1 : ℕ) : ℝ)) =
          ((k : ℝ) + 1 - (x : ℝ)) := fun x _ => by push_cast; ring
      rw [Finset.sum_congr rfl hterm, ih]
      push_cast
      ring
  rw [hsum]
  have hnat : ∀ n : ℕ, (n + 1) * (n + 2) ≤ 2 * 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      cases n with
      | zero => norm_num
      | succ m =>
        have h3 : (m + 3) * (m + 4) ≤ 3 * ((m + 2) * (m + 3)) := by nlinarith
        calc
          (m + 1 + 1 + 1) * (m + 1 + 1 + 2) = (m + 3) * (m + 4) := by ring
          _ ≤ 3 * ((m + 2) * (m + 3)) := h3
          _ ≤ 3 * (2 * 3 ^ (m + 1)) := Nat.mul_le_mul_left 3 (by simpa [Nat.add_assoc] using ih)
          _ = 2 * 3 ^ (m + 1 + 1) := by ring
  have hreal : ((k + 1) * (k + 2) : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast hnat k
  linarith

private theorem s1MultiSum_norm_le (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → ‖g α‖ ≤ B) :
    ‖f1MultiSum k g‖ ≤ (3 : ℝ) ^ k * B := by
  unfold f1MultiSum
  calc
    ‖∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0), g ![a0, a1, k - a0 - a1]‖
        ≤ ∑ a0 ∈ Finset.range (k + 1),
            ‖∑ a1 ∈ Finset.range (k + 1 - a0), g ![a0, a1, k - a0 - a1]‖ := norm_sum_le _ _
    _ ≤ ∑ a0 ∈ Finset.range (k + 1),
            ∑ a1 ∈ Finset.range (k + 1 - a0), ‖g ![a0, a1, k - a0 - a1]‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), B := by
          refine Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun a1 ha1 => ?_
          have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          have h1 : a1 ≤ k - a0 := Nat.lt_succ_iff.mp (by
            have := Finset.mem_range.mp ha1; omega)
          refine hg ![a0, a1, k - a0 - a1] ?_
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
    _ = (∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ)) * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a0 ha0 => ?_
          have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    _ ≤ (3 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right (s1MultiSum_count_le k) hB

private def s6DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)

private def s6DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private def s6DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s6JointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => s6DirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hEq : Set.EqOn (fun x : E × F1PhasePt => s6DirD v (fun z => F (x.1, z)) x.2)
      (fun x : E × F1PhasePt => fderiv ℂ F x ((0 : E), v)) (Ω ×ˢ U) := by
    intro x hx
    let ι : F1PhasePt → E × F1PhasePt := fun z => (x.1, z)
    let L : F1PhasePt →L[ℂ] E × F1PhasePt :=
      (0 : F1PhasePt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F1PhasePt)
    have hι : HasFDerivAt ι L x.2 := (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := (hF x hx).differentiableAt.hasFDerivAt.comp (f := ι) x.2 hι
    unfold s6DirD
    change fderiv ℂ (F ∘ ι) x.2 v = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl
  have hAna : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x ((0 : E), v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s6JointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (s6DirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have h1 := s6JointDirD_analyticOnNhd v hΩ hU hF
    simpa only [Function.iterate_succ_apply] using ih h1

private theorem s6JointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s6JointDirD_iter_analyticOnNhd (s6DirY 2) (α 2) hΩ hU
    (s6JointDirD_iter_analyticOnNhd (s6DirY 1) (α 1) hΩ hU
      (s6JointDirD_iter_analyticOnNhd (s6DirY 0) (α 0) hΩ hU hF))

private theorem s6JointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s6JointDirD_iter_analyticOnNhd (s6DirP 2) (β 2) hΩ hU
    (s6JointDirD_iter_analyticOnNhd (s6DirP 1) (β 1) hΩ hU
      (s6JointDirD_iter_analyticOnNhd (s6DirP 0) (β 0) hΩ hU hF))

private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem s6Family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFG : ∀ x ∈ Ω, f1ZEqOn U (F x) (G x)) :
    f4FamilyIsAnalytic m Ω U G := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by rw [← hFG x hx d q hq]; exact hF.1.2.2.2.1 x hx d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hx) fun y hy => hFG y.1 hy.1 (m - r) y.2 hy.2),
      fun x hx q hq c hc => by
        unfold f1ZPiece
        rw [← hFG x hx (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hFG x hx (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 x hx q hq c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨M, A, hG.1, hG.2.1, fun x hx => ⟨hG.1, hG.2.1, fun r q hq => ?_⟩⟩
  change ‖G x (m - r) q.1 q.2‖ ≤ _
  rw [← hFG x (hSsub hx) (m - r) q (hKsub hq)]
  exact (hG.2.2 x hx).2.2 r q hq

private theorem s6Family_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZAdd (F x) (G x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZAdd
      rw [hF.1.2.2.2.1 x hx d hd q hq, hG.1.2.2.2.1 x hx d hd q hq, add_zero],
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).add ((hG.1.2.2.2.2 r).1 x hx),
      fun x hx q hq c hc => by
        dsimp only [f1ZPiece, f1ZAdd]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq c hc
        have h2 := (hG.1.2.2.2.2 r).2 x hx q hq c hc
        dsimp only [f1ZPiece] at h1 h2
        rw [h1, h2]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M1, A1, h1⟩ := hF.2 S K hS hSsub hK hKsub
  obtain ⟨M2, A2, h2⟩ := hG.2 S K hS hSsub hK hKsub
  refine ⟨M1 + M2, max A1 A2, add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun x hx =>
    ⟨add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun r q hq => ?_⟩⟩
  have hb1 := (h1.2.2 x hx).2.2 r q hq
  have hb2 := (h2.2.2 x hx).2.2 r q hq
  have ha1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h1.2.1.le (le_max_left _ _) r
  have ha2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h2.2.1.le (le_max_right _ _) r
  calc ‖f1ToDrop m (f1ZAdd (F x) (G x)) r q.1 q.2‖
      ≤ ‖F x (m - r) q.1 q.2‖ + ‖G x (m - r) q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add hb1 hb2
    _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 h1.1) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 h2.1) (by positivity))
    _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private theorem s6Family_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} (c : ℂ) {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (F x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZSmul
      rw [hF.1.2.2.2.1 x hx d hd q hq, mul_zero],
    fun r => ⟨fun x hx => analyticAt_const.mul ((hF.1.2.2.2.2 r).1 x hx),
      fun x hx q hq lam hlam => by
        dsimp only [f1ZPiece, f1ZSmul]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq lam hlam
        dsimp only [f1ZPiece] at h1
        rw [h1]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, h1⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun x hx =>
    ⟨mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun r q hq => ?_⟩⟩
  change ‖c * F x (m - r) q.1 q.2‖ ≤ _
  rw [norm_mul, mul_assoc, mul_assoc]
  have hb : ‖F x (m - r) q.1 q.2‖ ≤ M * (A ^ r * (r.factorial : ℝ)) := by
    have h0 := (h1.2.2 x hx).2.2 r q hq
    dsimp only [f1ToDrop] at h0
    linarith
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)

private theorem s6Family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSub (F x) (G x)) :=
  s6Family_congr (s6Family_add hF (s6Family_smul (-1) hG)) fun _ _ _ _ _ => by
    unfold f1ZAdd f1ZSmul f1ZSub; ring

private theorem s6Family_of_local_cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    (hLoc : ∀ x0 ∈ Ω, ∃ V : Set E, IsOpen V ∧ x0 ∈ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F) :
    f4FamilyIsAnalytic m Ω U F := by
  refine ⟨⟨hΩ, hU, hUc, fun x hx => ?_, fun r => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact hFV.1.2.2.2.1 x hxV
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x.1 hx.1
    exact (hFV.1.2.2.2.2 r).1 x ⟨hxV, hx.2⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact (hFV.1.2.2.2.2 r).2 x hxV
  · classical
    have hdis : ∀ x ∈ S, ∃ r > 0, ∃ V : Set E,
        IsOpen V ∧ Metric.closedBall x r ⊆ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F := by
      intro x hx
      obtain ⟨V, hV, hxV, hVΩ, hFV⟩ := hLoc x (hSsub hx)
      obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hV x hxV
      exact ⟨r0 / 2, half_pos hr0, V, hV,
        fun y hy => hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr0))),
        hVΩ, hFV⟩
    choose r_of hr_pos V_of _ hcb_sub _ hFV_of using hdis
    have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (r_of x.1 x.2) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
    obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun x : S => Metric.ball x.1 (r_of x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hPiece : ∀ x : S, ∃ M A : ℝ,
        f1DropHasUniformGevrey (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K (fun μ => f1ToDrop m (F μ)) M A :=
      fun x => (hFV_of x.1 x.2).2 (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K
        (hS.inter_right Metric.isClosed_closedBall)
        (fun y hy => hcb_sub x.1 x.2 hy.2) hK hKsub
    choose M_of A_of hG_of using hPiece
    set M : ℝ := ∑ x ∈ t, M_of x
    set A : ℝ := 1 + ∑ x ∈ t, A_of x
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ => (hG_of x).1
    have hA_pos : 0 < A := by
      have hsum_nn : 0 ≤ ∑ x ∈ t, A_of x := Finset.sum_nonneg fun x _ => (hG_of x).2.1.le
      linarith
    refine ⟨M, A, hM_nn, hA_pos, fun s hs => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
    have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨x, hxt, hs_ball⟩
    have hs_cb : s ∈ S ∩ Metric.closedBall x.1 (r_of x.1 x.2) := ⟨hs, Metric.ball_subset_closedBall hs_ball⟩
    have hMx : M_of x ≤ M := Finset.single_le_sum (fun y _ => (hG_of y).1) hxt
    have hAx : A_of x ≤ A := by
      have h2 : A_of x ≤ ∑ y ∈ t, A_of y := Finset.single_le_sum (fun y _ => (hG_of y).2.1.le) hxt
      linarith
    have hb := ((hG_of x).2.2 s hs_cb).2.2 r q hq
    have hApow : (A_of x) ^ r ≤ A ^ r := pow_le_pow_left₀ (hG_of x).2.1.le hAx r
    calc ‖f1ToDrop m (F s) r q.1 q.2‖
        ≤ M_of x * (A_of x) ^ r * (r.factorial : ℝ) := hb
      _ ≤ M * A ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMx hApow (pow_nonneg (hG_of x).2.1.le r) hM_nn) (by positivity)

private lemma h4s_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
       ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
     exact ⟨M, A, hM, hA, (hG μ rfl).2.2⟩⟩

/-- The fixed parameter is not differentiated in the normal product. The Cauchy buffer
is chosen in phase space before either family is estimated on the same compact parameter set. -/
private theorem toDrop_prod (m n : ℤ) (P Q : F1ZSym) :
    f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
  ext r y p
  unfold f1ToDrop f1ZProd f1OfDrop
  simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]; rfl

private theorem family_product (hF1 : T_f_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    {U : Set F1PhasePt} {m n : ℤ} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hQ : f4FamilyIsAnalytic n Ω U Q) :
    f4FamilyIsAnalytic (m + n) Ω U (fun a => f1ZProd m n (P a) (Q a)) := by
  have hPW : ∀ a ∈ Ω, f1ZIsAnalytic (m + n) U (f1ZProd m n (P a) (Q a)) := fun a ha =>
    (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 U m n (P a) (Q a)
      (h4s_family_pointwise hP ha) (h4s_family_pointwise hQ ha)
  refine ⟨⟨hP.1.1,hP.1.2.1,hP.1.2.2.1,fun a ha => (hPW a ha).1,?_⟩,?_⟩
  · intro k
    refine ⟨?_, fun a ha => ((hPW a ha).2.2.2.1 k).2⟩
    have heq (a : E) (q : F1PhasePt) :
        f1ZProd m n (P a) (Q a) (m + n - k) q.1 q.2 =
          f1DropProd (f1ToDrop m (P a)) (f1ToDrop n (Q a)) k q.1 q.2 :=
      congrFun (congrFun (congrFun (toDrop_prod m n (P a) (Q a)) k) q.1) q.2
    simp only [heq, f1DropProd, f1MultiSum]
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun s _ =>
      Finset.analyticOnNhd_fun_sum _ fun j _ => Finset.analyticOnNhd_fun_sum _ fun l _ => ?_
    exact (analyticOnNhd_const.mul (s6JointIterP_analyticOnNhd _ hP.1.1 hP.1.2.1
      (hP.1.2.2.2.2 r).1)).mul (s6JointIterY_analyticOnNhd _ hQ.1.1 hQ.1.2.1 (hQ.1.2.2.2.2 s).1)
  intro S K hS hSΩ hK hKU
  obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := s1Compact_polydisc_buffer hP.1.2.1 hK hKU
  obtain ⟨MP, AP, hMP, hAP, hBP⟩ := hP.2 S K' hS hSΩ hK' hK'U
  obtain ⟨MQ, AQ, hMQ, hAQ, hBQ⟩ := hQ.2 S K' hS hSΩ hK' hK'U
  let A : ℝ := 3 * max (max AP AQ) (3 / ρ ^ 2)
  have hApos : 0 < A := by
    have : 0 < max (max AP AQ) (3 / ρ ^ 2) := lt_of_lt_of_le hAP (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hAPle : AP ≤ A / 3 := by
    change AP ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : AP ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hAQle : AQ ≤ A / 3 := by
    change AQ ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : AQ ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hρle : 3 / ρ ^ 2 ≤ A / 3 := by
    change 3 / ρ ^ 2 ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : 3 / ρ ^ 2 ≤ max (max AP AQ) (3 / ρ ^ 2) := le_max_right _ _
    linarith
  refine ⟨MP * MQ, A, mul_nonneg hMP hMQ, hApos, fun a ha => ⟨mul_nonneg hMP hMQ, hApos, ?_⟩⟩
  change ∀ k q, q ∈ K → ‖f1ToDrop (m+n) (f1ZProd m n (P a) (Q a)) k q.1 q.2‖ ≤ _
  have hp := h4s_family_pointwise hP (hSΩ ha)
  have hq' := h4s_family_pointwise hQ (hSΩ ha)
  have hbP := (hBP a ha).2.2
  have hbQ := (hBQ a ha).2.2
  intro k q hq
  rw [toDrop_prod]
  have hqsub : Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ U :=
    (hbuf q hq).trans hK'U
  have hterm : ∀ r s : ℕ, r + s ≤ k →
      ‖f1MultiSum (k - r - s) fun α =>
        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q * f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
      MP * MQ * (A / 3) ^ k * (k.factorial : ℝ) := by
    intro r s hrs
    let d := k - r - s
    have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d →
        ‖((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q * f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
          MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ) := by
      intro α hα
      have hPbound : ‖f1IterP α (f1Piece (f1ToDrop m (P a)) r) q‖ ≤
          (MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
        have h0 := s1Cauchy_6D hp.2.1 (hp.2.2.2.1 r).1 hρ hρ (by positivity) hqsub
          (fun z hz => hbP r z (hbuf q hq hz)) ![0, 0, 0] α
        have hIter0 : f1IterY ![0, 0, 0] (f1Piece (f1ToDrop m (P a)) r) = f1Piece (f1ToDrop m (P a)) r := rfl
        rw [hIter0, hα] at h0
        simpa [f1MultiFact] using h0
      have hQbound : ‖f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
          (MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
        have h0 := s1Cauchy_6D hp.2.1 (hq'.2.2.2.1 s).1 hρ hρ (by positivity) hqsub
          (fun z hz => hbQ s z (hbuf q hq hz)) α ![0, 0, 0]
        have hIter0 : f1IterP ![0, 0, 0] (f1IterY α (f1Piece (f1ToDrop n (Q a)) s)) = f1IterY α (f1Piece (f1ToDrop n (Q a)) s) := rfl
        rw [hIter0, hα] at h0
        simpa [f1MultiFact] using h0
      have hα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
        unfold f1MultiFact
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      have hfact_le : (r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤
          (k.factorial : ℝ) := by
        have h1 : f1MultiFact α ≤ d.factorial := by
          rw [← hα]; exact s1MultiFact_le_len_fact α
        have h2 : r.factorial * s.factorial * d.factorial ≤ k.factorial := by
          have ha := s1Fact_mul_le r s
          have hb := s1Fact_mul_le (r + s) d
          have hsum : r + s + d = k := by omega
          rw [hsum] at hb
          exact le_trans (Nat.mul_le_mul_right _ ha) hb
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ h1) h2
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := mul_le_mul hPbound hQbound (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
      have hsimp : (f1MultiFact α : ℝ)⁻¹ *
          ((MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d *
            ((MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d)) =
          MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d *
            ((r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ)) := by
        have hαne : (f1MultiFact α : ℝ) ≠ 0 := hα_pos.ne'
        have hρne : ρ ≠ 0 := hρ.ne'
        rw [one_div, inv_pow, ← pow_mul, mul_comm 2 d, pow_mul, sq]
        field_simp [hαne, hρne]
      rw [hsimp] at h2
      rw [mul_assoc]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hfact_le (by positivity))
    have hms := s1MultiSum_norm_le d _ _ (by positivity) hbound_α
    have h3d : (3 : ℝ) ^ d * (MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ)) =
        MP * MQ * (AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d) * (k.factorial : ℝ) := by
      rw [div_pow, div_pow, one_pow]
      ring
    rw [h3d] at hms
    have hpow_le : AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ k := by
      have hA3 : 0 ≤ A / 3 := by linarith
      have h1 : AP ^ r ≤ (A / 3) ^ r := pow_le_pow_left₀ hAP.le hAPle r
      have h2 : AQ ^ s ≤ (A / 3) ^ s := pow_le_pow_left₀ hAQ.le hAQle s
      have h3 : (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ d := pow_le_pow_left₀ (by positivity) hρle d
      have hsum : r + s + d = k := by omega
      calc
        AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d
            ≤ (A / 3) ^ r * (A / 3) ^ s * (A / 3) ^ d :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                (by positivity) (by positivity)
        _ = (A / 3) ^ (r + s + d) := by rw [pow_add, pow_add]
        _ = (A / 3) ^ k := by rw [hsum]
    exact le_trans hms (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hMP hMQ)) (Nat.cast_nonneg _))
  unfold f1DropProd
  calc
    ‖∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q * f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖
        ≤ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
            ‖f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q * f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ r ∈ Finset.range (k + 1), ∑ _s ∈ Finset.range (k + 1 - r),
          (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsr : s ≤ k - r := by have := Finset.mem_range.mp hs; omega
          exact hterm r s (by omega)
    _ = (∑ r ∈ Finset.range (k + 1), (k + 1 - r : ℝ)) *
          (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    _ ≤ (3 : ℝ) ^ k * (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (s1MultiSum_count_le k) (by positivity)
    _ = MP * MQ * A ^ k * (k.factorial : ℝ) := by
          rw [div_pow]
          have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h3ne]

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) =
      fun x => f0 x • Pi.single (0 : Fin 2) (1 : ℂ) + f1 x • Pi.single (1 : Fin 2) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)

private lemma h4s_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a)
    (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) =
      fun x => (f0 x • Pi.single (0 : Fin 3) (1 : ℂ) + f1 x • Pi.single (1 : Fin 3) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 3) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h4s_p9ToH2Pt_h2ToP9Pt (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h4s_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4s_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma h4s_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4s_pi_ana {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ (fun w : F1PhasePt => p9ToH2Pt (f1PhaseToContact w)) q := by
  have h0 : q.2 0 ≠ 0 := hq
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact h4s_analyticAt_prod (hy 0)
    (h4s_analyticAt_prod (h4s_analyticAt_fin2 (hy 1) (hy 2))
      (h4s_analyticAt_fin2 ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)))

private lemma h4s_conicTube_basics (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) ∧ f1IsConic (h2ConicTube a0 r) ∧ h2ConicTube a0 r ⊆ f1ConicSector := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ⟨?_, ?_, fun q hq => hq.1⟩
  · rw [Metric.isOpen_iff]; intro q hq
    have hcont : ContinuousAt (fun w : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact w) - a0‖) q :=
      ((h4s_pi_ana hq.1).continuousAt.sub continuousAt_const).norm
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hOsec.mem_nhds hq.1)
      (hcont.preimage_mem_nhds ((isOpen_gt' r).mem_nhds hq.2)))
  · intro q hq c hc
    exact ⟨mul_ne_zero hc hq.1, by
      show ‖p9ToH2Pt (f1PhaseToContact (q.1, c • q.2)) - a0‖ < r
      rw [h4s_phaseToContact_scale q hc]; exact hq.2⟩

private lemma h4s_contactSymplect_pi (φ : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    let Φq := f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    Φq ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact Φq) = φ (p9ToH2Pt (f1PhaseToContact q)) ∧
    Φq.2 0 = (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := by
  dsimp only
  have ht : (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact ⟨ht, by simp only [f1ContactSymplect, h4s_phaseToContact_contactToPhase _ ht, h4s_p9ToH2Pt_h2ToP9Pt],
    by simp [f1ContactSymplect, f1ContactToPhase]⟩

private lemma h4s_contactSymplect_comp
    (φ1 φ2 : H2ContactPt → H2ContactPt) (c1 c2 : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc2 : c2 (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (p9ToH2Pt y))) (fun y => c1 (p9ToH2Pt y))
      (f1ContactSymplect (fun y => h2ToP9Pt (φ2 (p9ToH2Pt y))) (fun y => c2 (p9ToH2Pt y)) q) =
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (φ2 (p9ToH2Pt y))))
      (fun y => c1 (φ2 (p9ToH2Pt y)) * c2 (p9ToH2Pt y)) q := by
  have hpi := h4s_contactSymplect_pi φ2 c2 hq hc2
  simp only [f1ContactSymplect] at hpi ⊢
  rw [hpi.2.1, hpi.2.2]; congr 1; rw [mul_inv_rev]; ring

private lemma h4s_contactPt_coords_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → H2ContactPt} {a : E} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => (f x).1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 1) a :=
  ⟨((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf⟩

private lemma h4s_h2ToP9Pt_p9ToH2Pt (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private theorem phase_analytic
    {Phi : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector)
    (hΦ : AnalyticAt ℂ Phi (p9ToH2Pt (f1PhaseToContact q)))
    (hc : AnalyticAt ℂ c (p9ToH2Pt (f1PhaseToContact q)))
    (hc0 : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    AnalyticAt ℂ (f1ContactSymplect (fun x => h2ToP9Pt (Phi (p9ToH2Pt x)))
      (fun x => c (p9ToH2Pt x))) q := by
  have hPhi' : AnalyticAt ℂ (fun w => Phi (p9ToH2Pt (f1PhaseToContact w))) q :=
    AnalyticAt.comp (f := fun w => p9ToH2Pt (f1PhaseToContact w)) hΦ (h4s_pi_ana hq)
  have hc' : AnalyticAt ℂ (fun w => c (p9ToH2Pt (f1PhaseToContact w))) q :=
    AnalyticAt.comp (f := fun w => p9ToH2Pt (f1PhaseToContact w)) hc (h4s_pi_ana hq)
  obtain ⟨hz,hq1,hq2,hp1,hp2⟩ := h4s_contactPt_coords_ana hPhi'
  have ht : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have hscale := (hc'.inv hc0).mul ht
  exact (h4s_analyticAt_fin3 hz hq1 hq2).prod
    (h4s_analyticAt_fin3 hscale (hscale.mul hp1) (hscale.mul hp2))

private theorem phase_scale (Phi : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt)
    {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Phi c (q.1, s • q.2) =
      ((f1ContactSymplect Phi c q).1, s • (f1ContactSymplect Phi c q).2) := by
  unfold f1ContactSymplect
  rw [h4s_phaseToContact_scale q hs]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma spatial_conic_preimage {U W : Set F1PhasePt} {φ : F1PhasePt → F1PhasePt}
    (hU : f1IsConic U) (hW : f1IsConic W)
    (hφ : ∀ q ∈ U, ∀ s : ℂ, s ≠ 0 → φ (q.1,s • q.2) = ((φ q).1,s • (φ q).2)) :
    f1IsConic (U ∩ φ ⁻¹' W) := fun q hq s hs =>
  ⟨hU q hq.1 s hs, by
    change φ (q.1,s • q.2) ∈ W
    rw [hφ q hq.1 s hs]
    exact hW _ hq.2 s hs⟩

private theorem coord_analytic {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
    (i : Fin 3) : f1ZIsAnalytic 0 W (f1ZCoordY i) := by
  refine ⟨fun d hd _ _ => by simp [f1ZCoordY, f1OfDrop, not_le.mpr hd], hW, hWc, ?_, ?_⟩
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1ZCoordY i)) r) W ∧ _
    by_cases hr : r = 0
    · subst hr
      have he : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
        funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [he]
      exact ⟨fun z _ =>
        ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z,
        by intro q _ s _; simp⟩
    · have he : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => 0 := by
        funext z
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [he]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · intro K hK _
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (((continuous_apply i).comp continuous_fst).continuousOn)
    refine ⟨max C 0,1,le_max_right C 0,one_pos,fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hC q hq).trans (le_max_left C 0)
    · have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have hn : (0 - (0 - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]
      positivity

private theorem compose_local {V W : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
    {φ kInv : F1ZSym → F1ZSym} (hMaps : MapsTo Ψ V W) (hInv : LeftInvOn Φ Ψ V)
    (h1 : f1IsLocalOpMap V W φ (fun f q => f (Φ q)))
    (h2 : f1IsLocalOpMap W V kInv (fun f q => f (Ψ q))) :
    f1IsLocalOpMap V V (fun P => kInv (φ P)) id := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Ψ q) (hMaps hq)).trans (by dsimp only [id]; rw [hInv hq]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

/-- Insert the fixed edge only on the inner, constant coordinate tests. -/
private theorem fixed_edge_on_parameter_seed (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {V W : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
    {φ : F1ZSym → F1ZSym} {k kInv : E → F1ZSym → F1ZSym}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hVc : f1IsConic V) (hVs : V ⊆ f1ConicSector)
    (hW : IsOpen W) (hWc : f1IsConic W)
    (hΦ : ContinuousOn Φ W)
    (hΦs : ∀ q ∈ W, ∀ s : ℂ, s ≠ 0 → Φ (q.1,s • q.2) = ((Φ q).1,s • (Φ q).2))
    (hMap : MapsTo Φ W V) (hMapInv : MapsTo Ψ V W) (hInv : LeftInvOn Φ Ψ V)
    (hφ : f1IsSheafLocalOpMap V W φ Φ)
    (hk : ∀ b ∈ Ω, f1IsLocalOpMap V W (k b) (fun f q => f (Φ q)))
    (hkInv : ∀ b ∈ Ω, f1IsSheafLocalOpMap W V (kInv b) Ψ)
    (hInvOp : ∀ b ∈ Ω, ∀ m P, f1ZIsAnalytic m W P → f1ZEqOn W (k b (kInv b P)) P)
    (hFam : ∀ m P, f4FamilyIsAnalytic m Ω V P → f4FamilyIsAnalytic m Ω W (fun b => k b (P b)))
    (hFamInv : ∀ m P, f4FamilyIsAnalytic m Ω W P → f4FamilyIsAnalytic m Ω V (fun b => kInv b (P b))) :
    ∀ m P, f4FamilyIsAnalytic m Ω V P → f4FamilyIsAnalytic m Ω W (fun b => φ (P b)) := by
  let χ : E → F1ZSym → F1ZSym := fun b P => kInv b (φ P)
  have hχ : ∀ b ∈ Ω, ∀ V' : Set F1PhasePt, V' ⊆ V → IsOpen V' → f1IsConic V' →
      f1IsLocalOpMap V' V' (χ b) id := by
    intro b hb V' hV'V hV' hV'c
    let W' := W ∩ Φ ⁻¹' V'
    have hW' : IsOpen W' := hΦ.isOpen_inter_preimage hW hV'
    have hW'c : f1IsConic W' := spatial_conic_preimage hWc hV'c hΦs
    have hMaps : MapsTo Ψ V' W' := fun q hq => ⟨hMapInv (hV'V hq), by
      change Φ (Ψ q) ∈ V'
      rwa [hInv (hV'V hq)]⟩
    exact compose_local hMaps (fun q hq => hInv (hV'V hq))
      (hφ V' W' hV' hV'c hV'V hW' hW'c inter_subset_left (fun _ h => h.2))
      (hkInv b hb W' V' hW' hW'c inter_subset_left hV' hV'c hV'V hMaps)
  have hφ0 := hφ V W hV hVc Subset.rfl hW hWc Subset.rfl hMap
  have hCoord : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω V (fun b => f4CoordDiff χ b i) := by
    intro i
    have hq := coord_analytic hV hVc i
    have hφq := (hφ0.2.2.2.2.1 0 _ hq).1
    exact s6Family_sub (hFamInv 0 (fun _ => φ (f1ZCoordY i)) (s6Family_const hΩ hφq))
      (s6Family_const hΩ hq)
  obtain ⟨hU,hUs,hInner,_,_⟩ := hF8.2.2.2.2.2.2 E Ω V χ hΩ hV hVc hVs hχ hCoord
  intro m P hP
  let G : E → F1ZSym := fun b =>
    f1ZProd m 0 (f1ZProd 0 m (f1EulerInnerUnit (f4CoordDiff χ b)) (P b))
      (f1ZAdjoint 0 (f1EulerInnerUnit (f4CoordDiff χ b)))
  have hUP := family_product hF1 hU hP
  rw [zero_add] at hUP
  have hG := family_product hF1 hUP hUs
  rw [add_zero] at hG
  change f4FamilyIsAnalytic m Ω V G at hG
  refine s6Family_congr (hFam m G hG) ?_
  intro b hb d q hq
  have hPa := h4s_family_pointwise hP hb
  have hInnerP := (hInner b hb).2.2.2.2.1 m (P b) hPa
  exact ((hk b hb).1 _ _ hInnerP d q hq).symm.trans
    (hInvOp b hb m (φ (P b)) (hφ0.2.2.2.2.1 m _ hPa).1 d q hq)

private theorem enlarge_parameter_domain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V W : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω) (hΩb : Ω ⊆ Metric.ball 0 1)
    (hW : IsOpen W) (hWc : f1IsConic W)
    (hφ : ∀ m P, f4FamilyIsAnalytic m Ω V P → f4FamilyIsAnalytic m Ω W (fun b => φ (P b)))
    {D : Set E} {m : ℤ} {P : E → F1ZSym} (hP : f4FamilyIsAnalytic m D V P) :
    f4FamilyIsAnalytic m D W (fun a => φ (P a)) := by
  apply s6Family_of_local_cover hP.1.1 hW hWc
  intro a ha
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hP.1.1 a ha
  let f : E → E := fun b => a + (r : ℂ) • b
  let g : E → E := fun s => (r : ℂ)⁻¹ • (s-a)
  have hfg (s : E) : f (g s) = s := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    change a + (r : ℂ) • ((r : ℂ)⁻¹ • (s-a)) = s
    rw [smul_smul,mul_inv_cancel₀ hr0,one_smul,add_comm a,sub_add_cancel]
  have hfD : MapsTo f Ω D := by
    intro b hb
    apply hrD
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖a + (r : ℂ) • b - a‖ < r
    rw [add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have hb1 : ‖b‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hΩb hb
    nlinarith
  have hf_ana : AnalyticOnNhd ℂ f Ω := fun _ _ => analyticAt_const.add (analyticAt_const.smul analyticAt_id)
  have hg_ana (s : E) : AnalyticAt ℂ g s := analyticAt_const.smul (analyticAt_id.sub analyticAt_const)
  let D' := D ∩ g ⁻¹' Ω
  have hD' : IsOpen D' := hP.1.1.inter (hΩ.preimage (continuous_iff_continuousAt.mpr fun s => (hg_ana s).continuousAt))
  have ha' : a ∈ D' := ⟨ha,by change g a ∈ Ω; simpa [g] using h0⟩
  refine ⟨D',hD',ha',inter_subset_left,?_⟩
  have hSeed := hφ m (fun b => P (f b)) (s6Family_comp hP hΩ hf_ana (fun _ hb => hfD hb))
  have hLocal := s6Family_comp (g := g) hSeed hD' (fun s _ => hg_ana s) (fun _ h => h.2)
  simpa only [hfg] using hLocal
private theorem phase_inverse {Phi PhiInv : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    let x := p9ToH2Pt (f1PhaseToContact q)
    let Φ := f1ContactSymplect (fun x => h2ToP9Pt (Phi (p9ToH2Pt x))) (fun x => c (p9ToH2Pt x))
    let Ψ := f1ContactSymplect (fun x => h2ToP9Pt (PhiInv (p9ToH2Pt x)))
      (fun x => (c (PhiInv (p9ToH2Pt x)))⁻¹)
    (PhiInv (Phi x) = x → c x ≠ 0 → Ψ (Φ q) = q) ∧
    (Phi (PhiInv x) = x → c (PhiInv x) ≠ 0 → Φ (Ψ q) = q) := by
  dsimp only
  constructor
  · intro hInv hc
    rw [h4s_contactSymplect_comp PhiInv Phi (fun y => (c (PhiInv y))⁻¹) c hq hc]
    simpa only [f1ContactSymplect, hInv, inv_mul_cancel₀ hc, inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt] using
      h4s_contactToPhase_phaseToContact hq
  · intro hInv hc
    rw [h4s_contactSymplect_comp Phi PhiInv c (fun y => (c (PhiInv y))⁻¹) hq (inv_ne_zero hc)]
    simpa only [f1ContactSymplect, hInv, mul_inv_cancel₀ hc, inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt] using
      h4s_contactToPhase_phaseToContact hq

/-- The actual fixed edge is compared to an H.2 family with constant classical phase,
using the left quotient on the source chart. -/
theorem S_h_4c2c_actual_fixed_contact_edge_fd_family_v1_v1
    (hH2 : T_h_4a_sheaf_contact_quant_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_4c2c_actual_fixed_contact_edge_fd_family_v1 := by
  intro E _ _ _ Phi PhiInv c r U_src U_tgt φ t
  dsimp only
  let Φ := f1ContactSymplect (fun x => h2ToP9Pt (Phi (p9ToH2Pt x))) (fun x => c (p9ToH2Pt x))
  let Ψ := f1ContactSymplect (fun x => h2ToP9Pt (PhiInv (p9ToH2Pt x)))
    (fun x => (c (PhiInv (p9ToH2Pt x)))⁻¹)
  let q₀ := f1ContactToPhase (h2ToP9Pt 0) t
  let z₀ := Φ q₀
  intro hr ht hPhi hPhiInv hc hc0 hContact hInvL hInvR hOu hCu hOv hCv hqU hzU hφ
  have hqS : q₀ ∈ f1ConicSector := ht
  have hx0 : p9ToH2Pt (f1PhaseToContact q₀) = 0 := by
    rw [h4s_phaseToContact_contactToPhase _ ht, h4s_p9ToH2Pt_h2ToP9Pt]
  have hcent := h4s_contactSymplect_pi Phi c hqS (by rwa [hx0])
  have hzS : z₀ ∈ f1ConicSector := hcent.1
  have hz0 : p9ToH2Pt (f1PhaseToContact z₀) = Phi 0 := by
    change p9ToH2Pt (f1PhaseToContact (Φ q₀)) = Phi 0
    exact hcent.2.1.trans (congrArg Phi hx0)
  let Ω₀ : Set E := Metric.ball 0 1
  obtain ⟨Ω,rs,rt,rr,ri,k,kInv,hΩ,hμ,hΩ₀,hrr,hrs,_,hri,hrt,_,
    _,_,_,hk,hkInv,_,hRight,hFam,hFamInv⟩ :=
    hH2.1 E Ω₀ 0 r (fun _ => Phi) (fun _ => PhiInv) (fun _ => c)
      Metric.isOpen_ball (Metric.mem_ball_self one_pos) hr
      (fun x hx => (hPhi x.2 hx.2).comp analyticAt_snd)
      (fun x hx => (hPhiInv x.2 hx.2).comp analyticAt_snd)
      (fun x hx => (hc x.2 hx.2).comp analyticAt_snd)
      hc0 (fun _ _ x hx v => hContact x hx v)
      (((continuous_snd : Continuous (Prod.snd : E × H2ContactPt → H2ContactPt)).continuousAt
        (x := ((0 : E),(0 : H2ContactPt)))).eventually hInvL)
      (((continuous_snd : Continuous (Prod.snd : E × H2ContactPt → H2ContactPt)).continuousAt
        (x := ((0 : E),Phi 0))).eventually hInvR)
  have hL0 := hInvL.self_of_nhds
  have h0r : (0 : H2ContactPt) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hAc0 := hc _ h0r
  have hAψ0 := hPhiInv (Phi 0) (Metric.mem_ball_self hr)
  have hcNear : ∀ᶠ x in 𝓝 (0 : H2ContactPt), c x ≠ 0 :=
    hAc0.continuousAt.eventually_ne hc0
  have hXb := Filter.inter_mem (Metric.isOpen_ball.mem_nhds h0r)
    (Filter.inter_mem hInvL hcNear)
  obtain ⟨rx,hrx,hX⟩ := Metric.mem_nhds_iff.mp hXb
  have hYx : ∀ᶠ x in 𝓝 (Phi 0), PhiInv x ∈ Metric.ball (0 : H2ContactPt) rx :=
    hAψ0.continuousAt.preimage_mem_nhds (by rw [hL0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrx))
  have hYb := Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr : Phi 0 ∈ Metric.ball (Phi 0) r))
    (Filter.inter_mem hInvR hYx)
  obtain ⟨ry,hry,hY⟩ := Metric.mem_nhds_iff.mp hYb
  let W₀ := (h2ConicTube 0 ri ∩ h2ConicTube 0 rx) ∩ U_tgt
  let V₀ := (h2ConicTube (Phi 0) rr ∩ h2ConicTube (Phi 0) ry) ∩ U_src
  have hx := h4s_conicTube_basics 0 rx
  have hy := h4s_conicTube_basics (Phi 0) ry
  have hi := h4s_conicTube_basics 0 ri
  have hv := h4s_conicTube_basics (Phi 0) rr
  have hW₀ : IsOpen W₀ := (hi.1.inter hx.1).inter hOv
  have hV₀ : IsOpen V₀ := (hv.1.inter hy.1).inter hOu
  have hW₀c : f1IsConic W₀ := fun _ hq s hs => ⟨⟨hi.2.1 _ hq.1.1 s hs, hx.2.1 _ hq.1.2 s hs⟩,hCv _ hq.2 s hs⟩
  have hV₀c : f1IsConic V₀ := fun _ hz s hs => ⟨⟨hv.2.1 _ hz.1.1 s hs, hy.2.1 _ hz.1.2 s hs⟩,hCu _ hz.2 s hs⟩
  have hWX : ∀ q ∈ W₀, p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball (0 : H2ContactPt) rx := fun q hq =>
    Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hq.1.2.2)
  have hVY : ∀ z ∈ V₀, p9ToH2Pt (f1PhaseToContact z) ∈ Metric.ball (Phi 0) ry := fun z hz =>
    Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hz.1.2.2)
  have hΦc : ContinuousOn Φ W₀ := fun q hq =>
    (phase_analytic hq.1.1.1 (hPhi _ (hX (hWX q hq)).1) (hc _ (hX (hWX q hq)).1)
      (hX (hWX q hq)).2.2).continuousAt.continuousWithinAt
  have hΨc : ContinuousOn Ψ V₀ := fun z hz => by
    have h := hY (hVY z hz)
    have hψ := hPhiInv _ h.1
    have hc' := hX h.2.2
    exact (phase_analytic hz.1.1.1 hψ ((hc _ hc'.1).comp hψ |>.inv hc'.2.2)
      (inv_ne_zero hc'.2.2)).continuousAt.continuousWithinAt
  have hΦs : ∀ q : F1PhasePt, ∀ a : ℂ, a ≠ 0 → Φ (q.1,a • q.2) = ((Φ q).1,a • (Φ q).2) :=
    fun q _ ha => phase_scale _ _ q ha
  have hΨs : ∀ z : F1PhasePt, ∀ a : ℂ, a ≠ 0 → Ψ (z.1,a • z.2) = ((Ψ z).1,a • (Ψ z).2) :=
    fun z _ ha => phase_scale _ _ z ha
  have hΨΦ : LeftInvOn Ψ Φ W₀ := fun q hq =>
    (phase_inverse (Phi := Phi) (PhiInv := PhiInv) (c := c) hq.1.1.1).1
      (hX (hWX q hq)).2.1 (hX (hWX q hq)).2.2
  have hΦΨ : LeftInvOn Φ Ψ V₀ := fun z hz =>
    (phase_inverse (Phi := Phi) (PhiInv := PhiInv) (c := c) hz.1.1.1).2
      (hY (hVY z hz)).2.1 (hX (hY (hVY z hz)).2.2).2.2
  have hqW₀ : q₀ ∈ W₀ := ⟨⟨⟨hqS,by rw [hx0, sub_self,norm_zero]; exact hri⟩,
    ⟨hqS,by rw [hx0,sub_self,norm_zero]; exact hrx⟩⟩,hqU⟩
  have hzV₀ : z₀ ∈ V₀ := ⟨⟨⟨hzS,by rw [hz0,sub_self,norm_zero]; exact hrr⟩,
    ⟨hzS,by rw [hz0,sub_self,norm_zero]; exact hry⟩⟩,hzU⟩
  let W := W₀ ∩ Φ ⁻¹' V₀
  let V := V₀ ∩ Ψ ⁻¹' W₀
  have hW : IsOpen W := hΦc.isOpen_inter_preimage hW₀ hV₀
  have hV : IsOpen V := hΨc.isOpen_inter_preimage hV₀ hW₀
  have hWc : f1IsConic W := spatial_conic_preimage hW₀c hV₀c (fun q _ => hΦs q)
  have hVc : f1IsConic V := spatial_conic_preimage hV₀c hW₀c (fun q _ => hΨs q)
  have hWΦ : MapsTo Φ W V := fun q hq => ⟨hq.2,by change Ψ (Φ q) ∈ W₀; rw [hΨΦ hq.1]; exact hq.1⟩
  have hVΨ : MapsTo Ψ V W := fun z hz => ⟨hz.2,by change Φ (Ψ z) ∈ V₀; rw [hΦΨ hz.1]; exact hz.1⟩
  have hWU : W ⊆ U_tgt := fun _ h => h.1.2
  have hVU : V ⊆ U_src := fun _ h => h.1.2
  have hWS : W ⊆ f1ConicSector := fun _ h => h.1.1.1.1
  have hVS : V ⊆ f1ConicSector := fun _ h => h.1.1.1.1
  refine ⟨V,W,hV,hVc,hW,hWc,hVU,hWU,hVS,hWS,
    ⟨hzV₀,by change Ψ (Φ q₀) ∈ W₀; rwa [hΨΦ hqW₀]⟩,⟨hqW₀,hzV₀⟩,hWΦ,hVΨ,
    (fun _ h => hΨΦ h.1),(fun _ h => hΦΨ h.1),?_⟩
  intro V' W' hV' hV'c hV'V hW' hW'c hW'W hMaps D m P hP
  let V'' := V' ∩ Ψ ⁻¹' W'
  have hΨc' : ContinuousOn Ψ V' := hΨc.mono (hV'V.trans inter_subset_left)
  have hV'' : IsOpen V'' := hΨc'.isOpen_inter_preimage hV' hW'
  have hV''c : f1IsConic V'' := spatial_conic_preimage hV'c hW'c (fun q _ => hΨs q)
  have hV''V : V'' ⊆ V := inter_subset_left.trans hV'V
  have hSW' : W' ⊆ h2ConicTube 0 ri := fun q hq => (hW'W hq).1.1.1
  have hSV'' : V'' ⊆ h2ConicTube (Phi 0) rr := fun z hz => (hV''V hz).1.1.1
  have hSU : V'' ⊆ h2ConicTube (Phi 0) rs := fun q hq =>
    ⟨(hSV'' hq).1, (hSV'' hq).2.trans_le hrs⟩
  have hST : W' ⊆ h2ConicTube 0 rt := fun q hq =>
    ⟨(hSW' hq).1, (hSW' hq).2.trans_le hrt⟩
  have hFW : MapsTo Φ W' V'' := fun q hq => ⟨hMaps hq,by change Ψ (Φ q) ∈ W'; rwa [hΨΦ (hW'W hq).1]⟩
  have hIV : MapsTo Ψ V'' W' := fun _ hz => hz.2
  have hφR : f1IsSheafLocalOpMap V'' W' φ Φ := fun Vs Wt hvo hvc hvs hwo hwc hwt hm =>
    hφ Vs Wt hvo hvc (hvs.trans (hV''V.trans hVU)) hwo hwc (hwt.trans (hW'W.trans hWU)) hm
  have hkR : ∀ b ∈ Ω, f1IsLocalOpMap V'' W' (k b) (fun f q => f (Φ q)) := fun b hb =>
    hk b hb V'' W' hV'' hV''c hSU hW' hW'c hST hFW
  have hiR : ∀ b ∈ Ω, f1IsSheafLocalOpMap W' V'' (kInv b) Ψ := fun b hb Vs Wt hvo hvc hvs hwo hwc hwt hm =>
    hkInv b hb Vs Wt hvo hvc (hvs.trans hST) hwo hwc (hwt.trans hSV'') hm
  have hSeed := fixed_edge_on_parameter_seed hF1 hF8 hΩ hV'' hV''c (hV''V.trans hVS)
      hW' hW'c (hΦc.mono (hW'W.trans inter_subset_left)) (fun q _ => hΦs q)
      hFW hIV (fun _ h => hΦΨ (hV''V h).1) hφR hkR hiR
      (fun b hb n G hG => hRight b hb W' V'' W' hW' hW'c hST hV'' hV''c hSV'' hW' hW'c hSW'
        Subset.rfl hIV hFW n G hG)
      (fun n G hG => hFam V'' W' n G hV'' hV''c hSU hW' hW'c hST (fun _ _ => hFW) hG)
      (fun n G hG => hFamInv W' V'' n G hW' hW'c hST hV'' hV''c hSV'' (fun _ _ => hIV) hG)
  exact enlarge_parameter_domain hΩ hμ hΩ₀ hW' hW'c hSeed
    (s6Family_restrict hP hP.1.1 Subset.rfl hV'' hV''c inter_subset_left)

end ProjectiveTwistorEinsteinGerms.Cards

end
