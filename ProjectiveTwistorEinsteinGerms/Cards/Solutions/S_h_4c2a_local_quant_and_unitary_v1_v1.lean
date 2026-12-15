module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block C2a (`S_h_4c2a_local_quant_and_unitary_v1_v1`)

Constructive, complete proof of `T_h_4c2a_local_quant_and_unitary_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 0. Self-Contained Multivariate Holomorphic-to-Analytic Engine & Liouville on `ℙ¹ × ℙ¹` -/

private lemma h4c2_fderiv_cauchy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) (R C : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball x R))
    (hC : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ C) :
    ‖fderiv ℂ f x‖ ≤ C / R := by
  have hdir : ∀ (s : ℝ), 0 < s → s < R → ∀ v : E, ‖v‖ ≠ 0 → ‖fderiv ℂ f x v‖ * s ≤ C * ‖v‖ := by
    intro s hs hsR v hv
    have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hr0 : 0 < s / ‖v‖ := div_pos hs hvpos
    have hgd : ∀ z : ℂ, HasDerivAt (fun w : ℂ => x + w • v) ((1 : ℂ) • v) z := fun z =>
      ((hasDerivAt_id' z).smul_const v).const_add x
    have hmaps : Set.MapsTo (fun w : ℂ => x + w • v) (Metric.closedBall 0 (s / ‖v‖))
        (Metric.ball x R) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖z‖ * ‖v‖ ≤ s / ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg v)
        _ = s := div_mul_cancel₀ s hv
        _ < R := hsR
    have hdiff : DifferentiableOn ℂ (f ∘ fun w : ℂ => x + w • v)
        (Metric.closedBall 0 (s / ‖v‖)) :=
      hf.comp (fun z _ => (hgd z).differentiableAt.differentiableWithinAt) hmaps
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      (hdiff.diffContOnCl_ball subset_rfl)
      (fun z hz => hC _ (hmaps (Metric.sphere_subset_closedBall hz)))
    have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
      (hf.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hs.trans hsR)))).hasFDerivAt
    have hder : deriv (f ∘ fun w : ℂ => x + w • v) 0 = fderiv ℂ f x v := by
      rw [(hfx.comp_hasDerivAt_of_eq (0 : ℂ) (hgd 0) (by simp)).deriv, one_smul]
    rw [hder, le_div_iff₀ hr0] at hb
    calc ‖fderiv ℂ f x v‖ * s = ‖fderiv ℂ f x v‖ * (s / ‖v‖) * ‖v‖ := by
          rw [mul_assoc, div_mul_cancel₀ s hv]
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg v)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (Metric.mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC0 hR.le) fun v hv => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases le_or_gt a 0 with h0 | h0
  · exact h0.trans (mul_nonneg hC0 (norm_nonneg v))
  have hL : 0 < ‖fderiv ℂ f x v‖ := by
    by_contra hn
    have h' : ‖fderiv ℂ f x v‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
    rw [h', zero_mul] at ha
    exact lt_irrefl _ (h0.trans ha)
  have hsR : a / ‖fderiv ℂ f x v‖ < R := by
    rw [div_lt_iff₀ hL, mul_comm]; exact ha
  have key := hdir (a / ‖fderiv ℂ f x v‖) (div_pos h0 hL) hsR v hv
  rwa [mul_div_cancel₀ a hL.ne'] at key

private lemma h4c2_circle_integral_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Set E) (f : E → ℂ → ℂ) (c : ℂ) (R : ℝ) (hU : IsOpen U)
    (hcont : ContinuousOn (fun p : E × ℂ => f p.1 p.2) (U ×ˢ Metric.sphere c |R|))
    (hdiff : ∀ w ∈ Metric.sphere c |R|, DifferentiableOn ℂ (fun y => f y w) U) :
    DifferentiableOn ℂ (fun y => circleIntegral (fun w => f y w) c R) U := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  intro x0 hx0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
  let r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hK : Metric.closedBall x0 (2 * r) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hεU
  have hsmall : Metric.ball x0 r ⊆ Metric.closedBall x0 (2 * r) :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  have hKc : IsCompact (Metric.closedBall x0 (2 * r) ×ˢ Metric.sphere c |R|) :=
    (isCompact_closedBall x0 (2 * r)).prod (isCompact_sphere c |R|)
  have hcK := hcont.mono (Set.prod_mono hK (subset_refl _))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcK
  have hγ : ∀ θ, circleMap c R θ ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R
  have hfc : ∀ x ∈ U, Continuous fun θ : ℝ => f x (circleMap c R θ) := fun x hx =>
    hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c R))
      fun θ => ⟨hx, hγ θ⟩
  have huc : ∀ η > 0, ∃ δ > 0, ∀ w ∈ Metric.sphere c |R|, ∀ w' ∈ Metric.sphere c |R|,
      dist w w' < δ → ∀ y ∈ Metric.ball x0 r, ‖f y w - f y w'‖ ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hKc.uniformContinuousOn_of_continuous hcK) η hη
    refine ⟨δ, hδ, fun w hw w' hw' hww y hy => ?_⟩
    have hd : dist (y, w) (y, w') < δ := by
      rw [Prod.dist_eq]; show max (dist y y) (dist w w') < δ; rw [dist_self]; exact max_lt hδ hww
    have := h (y, w) ⟨hsmall hy, hw⟩ (y, w') ⟨hsmall hy, hw'⟩ hd
    rw [dist_eq_norm] at this; exact this.le
  have hDc : ContinuousOn (fun w => fderiv ℂ (fun y => f y w) x0) (Metric.sphere c |R|) := by
    rw [Metric.continuousOn_iff]
    intro b hb η hη
    obtain ⟨δ, hδ, hδ'⟩ := huc (η / 2 * r) (mul_pos (half_pos hη) hr)
    refine ⟨δ, hδ, fun a ha hab => ?_⟩
    have hx0b : Metric.ball x0 r ∈ nhds x0 := Metric.ball_mem_nhds x0 hr
    have hda := ((hdiff a ha).mono (hsmall.trans hK)).differentiableAt hx0b
    have hdb := ((hdiff b hb).mono (hsmall.trans hK)).differentiableAt hx0b
    have key := h4c2_fderiv_cauchy_bound (fun y => f y a - f y b) x0 r (η / 2 * r) hr
      (((hdiff a ha).mono (hsmall.trans hK)).fun_sub ((hdiff b hb).mono (hsmall.trans hK)))
      (fun y hy => hδ' a ha b hb hab y hy)
    rw [fderiv_fun_sub hda hdb, mul_div_cancel_right₀ _ hr.ne'] at key
    rw [dist_eq_norm]; linarith
  have hDc' := hDc.comp_continuous (continuous_circleMap c R) hγ
  have hDb : ∀ w ∈ Metric.sphere c |R|, ∀ x ∈ Metric.ball x0 r,
      ‖fderiv ℂ (fun y => f y w) x‖ ≤ M / r := fun w hw x hx => by
    have hsub : Metric.ball x r ⊆ Metric.closedBall x0 (2 * r) :=
      (Metric.ball_subset_ball' (by have := Metric.mem_ball.1 hx; linarith)).trans
        Metric.ball_subset_closedBall
    exact h4c2_fderiv_cauchy_bound (fun y => f y w) x r M hr
      ((hdiff w hw).mono (hsub.trans hK)) (fun y hy => hM (y, w) ⟨hsub hy, hw⟩)
  have hdc : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) :=
    ((continuous_circleMap 0 R).mul continuous_const).congr fun θ => (deriv_circleMap c R θ).symm
  have hnd : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := fun θ => by
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have H := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun x θ => deriv (circleMap c R) θ • f x (circleMap c R θ))
    (F' := fun x θ => deriv (circleMap c R) θ • fderiv ℂ (fun y => f y (circleMap c R θ)) x)
    (bound := fun _ => |R| * (M / r)) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
      (hdc.smul (hfc x (hsmall.trans hK hx))).aestronglyMeasurable)
    ((hdc.smul (hfc x0 hx0)).intervalIntegrable _ _)
    (hdc.smul hDc').aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ x hx => by
      rw [norm_smul, hnd θ]
      exact mul_le_mul_of_nonneg_left (hDb _ (hγ θ) x hx) (abs_nonneg R))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx =>
      (((hdiff _ (hγ θ)).differentiableAt
        (hU.mem_nhds (hsmall.trans hK hx))).hasFDerivAt).fun_const_smul _)
  exact H.differentiableAt.differentiableWithinAt

private lemma h4c2_partial_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Set E) (f : E → ℂ) (v : E)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
  let r : ℝ := ρ / (4 * (‖v‖ + 1))
  have hr : 0 < r := by positivity
  have hrv : r * ‖v‖ ≤ ρ / 4 := by
    calc r * ‖v‖ ≤ ρ / (4 * (‖v‖ + 1)) * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ρ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv1]
  have hmem : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r → y + z • v ∈ U := fun y hy z hz => by
    apply hsub
    rw [Metric.mem_ball] at hy ⊢
    have h1 : ‖z • v‖ ≤ r * ‖v‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg v)
    have h2 : dist (y + z • v) x ≤ dist y x + ‖z • v‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖y + z • v - x‖ = ‖(y - x) + z • v‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖z • v‖ := norm_add_le _ _
    linarith
  have hU' : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r →
      DifferentiableAt ℂ f (y + z • v) :=
    fun y hy z hz => hf.differentiableAt (hU.mem_nhds (hmem y hy z hz))
  have hcauchy : ∀ y ∈ Metric.ball x (ρ / 2),
      circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) • fderiv ℂ f y v := fun y hy => by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (y + z • v)) (Metric.closedBall 0 r) := fun z hz =>
      ((hU' y hy z (mem_closedBall_zero_iff.mp hz)).comp z
        ((differentiableAt_const y).add (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hfy : DifferentiableAt ℂ f y := by
      have := hU' y hy 0 (by simp [hr.le]); simpa using this
    have hc0 := DifferentiableOn.deriv_eq_smul_circleIntegral hr hdiff
    have hline : deriv (fun z : ℂ => f (y + z • v)) 0 = fderiv ℂ f y v := by
      have hg : HasDerivAt (fun z : ℂ => y + z • v) ((1 : ℂ) • v) 0 :=
        ((hasDerivAt_id' (x := (0 : ℂ))).smul_const v).const_add y
      have h := hfy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
      rw [one_smul] at h; exact h.deriv
    rw [hc0, hline]
  have habs : |r| = r := abs_of_pos hr
  have hD : DifferentiableOn ℂ
      (fun y => circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r)
      (Metric.ball x (ρ / 2)) := by
    refine h4c2_circle_integral_diff (Metric.ball x (ρ / 2))
      (fun y z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r Metric.isOpen_ball ?_ ?_
    · intro p ⟨hp1, hp2⟩
      have hz : ‖p.2‖ = r := by rw [habs] at hp2; exact mem_sphere_zero_iff_norm.mp hp2
      have hne : p.2 - 0 ≠ 0 := by
        rw [sub_zero]; intro h; rw [h, norm_zero] at hz; linarith
      refine ContinuousAt.continuousWithinAt (ContinuousAt.fun_smul ?_ ?_)
      · exact continuousAt_const.div₀ ((continuous_snd.sub continuous_const).pow 2).continuousAt
          (pow_ne_zero 2 hne)
      · exact ContinuousAt.comp (f := fun q : E × ℂ => q.1 + q.2 • v)
          (hf.continuousOn.continuousAt (hU.mem_nhds (hmem p.1 hp1 p.2 hz.le)))
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
    · intro z hz y hy
      rw [habs] at hz
      exact (((hU' y hy z (mem_sphere_zero_iff_norm.mp hz).le).comp y
        (differentiableAt_id.add_const (z • v))).fun_const_smul
          (1 / (z - 0) ^ 2)).differentiableWithinAt
  have hD2 : DifferentiableOn ℂ (fun y => fderiv ℂ f y v) (Metric.ball x (ρ / 2)) :=
    (hD.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr fun y hy => by
      show fderiv ℂ f y v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r
      rw [hcauchy y hy, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  exact (hD2.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (half_pos hρ)))).differentiableWithinAt

private lemma h4c2_diffOn_to_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {f : E → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  have hC : ∀ (g : E → ℂ), DifferentiableOn ℂ g U → ∀ m : ℕ, ContDiffOn ℂ m g U := by
    intro g hg m
    induction m generalizing g with
    | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.2 hg.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hg, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
      have hsum : ContDiffOn ℂ n (fun y => ∑ i, fderiv ℂ g y (Module.finBasis ℂ E i) •
          LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i)) U :=
        ContDiffOn.sum fun i _ => (ih _ (h4c2_partial_diff U g _ hU hg)).smul contDiffOn_const
      refine hsum.congr fun y _ => ContinuousLinearMap.ext fun w => ?_
      rw [_root_.sum_apply]
      calc fderiv ℂ g y w = fderiv ℂ g y (∑ i, (Module.finBasis ℂ E).repr w i • Module.finBasis ℂ E i) := by
            rw [Module.Basis.sum_repr]
        _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
            Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hCf := hC f hf
  have hProper : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hR0 : 0 < ε / 2 := by linarith
  have hR : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hR)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR0.le))
  have hstep : ∀ (s : ℝ), 0 < s → ∀ k : ℕ, ∀ y : E, dist y x ≤ ε / 2 - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
    intro s hs k
    induction k with
    | zero =>
      intro y hy v
      rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
      exact hM y (by rw [Metric.mem_closedBall]; simpa using hy)
    | succ k ih =>
      intro y hy v
      have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
      rw [Nat.cast_succ] at hy
      have hyU : y ∈ U := hR (by rw [Metric.mem_closedBall]; nlinarith)
      have hdk : ∀ z ∈ U, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
        ((hCf (k + 1)).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self k)
      have hdist : ∀ z ∈ Metric.ball y s, dist z x ≤ ε / 2 - k * s := fun z hz => by
        have h1 := dist_triangle z y x; have h2 : dist z y < s := hz; nlinarith
      have hsub : Metric.ball y s ⊆ U := fun z hz =>
        hR (by rw [Metric.mem_closedBall]; have := hdist z hz; nlinarith)
      have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
          (Metric.ball y s) := fun z hz =>
        ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
      have h1 := h4c2_fderiv_cauchy_bound (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y s _ hs hgd
        (fun z hz => ih z (hdist z hz) (Fin.tail v))
      rw [iteratedFDeriv_succ_apply_left,
        ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyU)]
      calc ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y (v 0)‖
          ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
            rw [Fin.prod_univ_succ]; simp only [Fin.tail]; rw [div_eq_mul_inv]; ring
  have hDn : ∀ n : ℕ, ‖iteratedFDeriv ℂ n f x‖ ≤ M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n := fun n => by
    have hs : 0 < ε / 2 / ((n + 1 : ℕ) : ℝ) := by positivity
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hs.le) n)) fun v =>
      hstep _ hs n x ?_ v
    rw [dist_self, sub_nonneg, mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]; nlinarith
  set r : ℝ := ε / 2 / Real.exp 1 with hr
  have hr0 : 0 < r := by positivity
  have hbound : ∀ n : ℕ, ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n ≤ M * Real.exp 1 := fun n => by
    have hq : (ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r = ((n + 1 : ℕ) : ℝ) / Real.exp 1 := by
      rw [hr, inv_div, div_mul_div_comm, mul_comm (((n + 1 : ℕ) : ℝ)) (ε / 2),
        mul_div_mul_left _ _ hR0.ne']
    have hfac : ((n + 1 : ℕ) : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
      have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
        rw [← Real.exp_nat_mul, mul_one]
      have h1 := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ,
        mul_comm (((n + 1 : ℕ) : ℝ)) ((n ! : ℕ) : ℝ),
        mul_div_mul_right _ _ (by positivity), he] at h1
      exact h1
    have key : ((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n ≤ Real.exp 1 := by
      rw [hq, div_pow, ← mul_div_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
      exact hfac
    calc ‖((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x)‖ * r ^ n
        = ((n ! : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * r ^ n := by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ ((n ! : ℕ) : ℝ)⁻¹ * (M * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹) ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDn n) (by positivity))
            (pow_nonneg hr0.le n)
      _ = M * (((n ! : ℕ) : ℝ)⁻¹ * ((ε / 2 / ((n + 1 : ℕ) : ℝ))⁻¹ * r) ^ n) := by
          rw [mul_pow]; ring
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left key hM0
  have hps : HasFPowerSeriesOnBall f
      (fun n => ((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) : FormalMultilinearSeries ℂ E ℂ) x
      (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hr0, ?_⟩
    · exact FormalMultilinearSeries.le_radius_of_bound _ (M * Real.exp 1)
        (r := r.toNNReal) fun n => by rw [Real.coe_toNNReal _ hr0.le]; exact hbound n
    · intro y hy
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
      let L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) y
      have hL : ∀ t : ℂ, L t = t • y := fun t => by simp [L]
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hmaps : Set.MapsTo (fun t : ℂ => L t + x) (Metric.ball 0 (Real.exp 1)) U := fun t ht => by
        rw [mem_ball_zero_iff] at ht
        apply hR
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, hL, norm_smul]
        calc ‖t‖ * ‖y‖ ≤ Real.exp 1 * (ε / 2 / Real.exp 1) :=
              mul_le_mul ht.le hy.le (norm_nonneg _) (Real.exp_pos 1).le
          _ = ε / 2 := by field_simp
      have hgd : DifferentiableOn ℂ (fun t : ℂ => f (L t + x)) (Metric.ball 0 (Real.exp 1)) :=
        hf.comp (L.differentiable.add_const x).differentiableOn hmaps
      have hT := Complex.hasSum_taylorSeries_on_ball hgd (by rw [mem_ball_zero_iff, norm_one]; exact he1)
      have hSo : IsOpen ((fun u : E => u + x) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
      have hLo : IsOpen (L ⁻¹' ((fun u : E => u + x) ⁻¹' U)) := hSo.preimage L.continuous
      have h0Lo : (0 : ℂ) ∈ L ⁻¹' ((fun u : E => u + x) ⁻¹' U) := by
        show L 0 + x ∈ U; rw [map_zero, zero_add]; exact hx
      have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
          iteratedDeriv n (fun t : ℂ => f (L t + x)) 0 =
          (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => y) := fun n => by
        have hga : ContDiffOn ℂ n (fun u : E => f (u + x)) ((fun u : E => u + x) ⁻¹' U) :=
          (hCf n).comp (contDiff_id.add contDiff_const).contDiffOn fun _ hu => hu
        have key := L.iteratedFDerivWithin_comp_right hga hSo.uniqueDiffOn hLo.uniqueDiffOn h0Lo
          (i := n) le_rfl
        rw [iteratedFDerivWithin_of_isOpen n hLo h0Lo,
          iteratedFDerivWithin_of_isOpen n hSo h0Lo] at key
        have h1 : iteratedFDeriv ℂ n (fun t : ℂ => f (L t + x)) 0 (fun _ => 1) =
            iteratedFDeriv ℂ n f x (fun _ => y) := by
          change iteratedFDeriv ℂ n ((fun u : E => f (u + x)) ∘ L) 0 (fun _ => 1) = _
          rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply,
            iteratedFDeriv_comp_add_right, map_zero, zero_add]
          congr 1; funext i; show L 1 = y; rw [hL, one_smul]
        rw [sub_zero, one_pow, one_smul, iteratedDeriv_eq_iteratedFDeriv, h1]
      have hval : f (L 1 + x) = f (x + y) := by rw [hL, one_smul, add_comm]
      have hterm' : (fun n : ℕ => (n ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
          iteratedDeriv n (fun t : ℂ => f (L t + x)) 0) =
          (fun n : ℕ => ((n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) (fun _ => y)) := by
        funext n; rw [smul_apply, hterm n]
      rw [← hval, ← hterm']; exact hT
  exact hps.analyticAt

private lemma h4c2_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4c2_diffOn_pi_to_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} {U : Set E} {f : E → Fin k → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  have hcomp : ∀ i : Fin k, AnalyticAt ℂ (fun y => f y i) x := fun i =>
    h4c2_diffOn_to_analyticOnNhd hU (fun y hy => (differentiableWithinAt_pi.mp (hf y hy)) i) x hx
  have heq : f = ∑ i : Fin k, (fun y => f y i) • (fun _ : E => (Pi.single i (1 : ℂ) : Fin k → ℂ)) := by
    funext y j
    rw [Finset.sum_apply, Finset.sum_apply]
    change f y j = ∑ c : Fin k, f y c * (Pi.single c (1 : ℂ) : Fin k → ℂ) j
    simp [Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_sum _ fun i _ => (hcomp i).smul analyticAt_const

/-- Liouville vanishing of a global holomorphic 1-form on `ℙ¹`: if `f, g : ℂ → ℂ` are entire and
`f z = -z⁻² * g z⁻¹` for all `z ≠ 0`, then `f = 0` everywhere. -/
private lemma h4c2_p1_holo_oneform_zero {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgl : ∀ z : ℂ, z ≠ 0 → f z = -(z ^ 2)⁻¹ * g z⁻¹) : ∀ z : ℂ, f z = 0 := by
  have hbd_in : ∃ M1 : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M1 := by
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    exact ⟨M1, fun z hz => hM1 z (by simpa [Metric.mem_closedBall] using hz)⟩
  have hbd_g : ∃ M2 : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖g w‖ ≤ M2 := by
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    exact ⟨M2, fun w hw => hM2 w (by simpa [Metric.mem_closedBall] using hw)⟩
  obtain ⟨M1, hM1⟩ := hbd_in
  obtain ⟨M2, hM2⟩ := hbd_g
  have hbd : ∀ z : ℂ, ‖f z‖ ≤ max M1 M2 := fun z => by
    by_cases hz : ‖z‖ ≤ 1
    · exact (hM1 z hz).trans (le_max_left _ _)
    · push Not at hz
      have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
      have hinv_le : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
      have hnorm : ‖f z‖ ≤ ‖g z⁻¹‖ := by
        rw [hgl z hzne, norm_mul, norm_neg, norm_inv, norm_pow]
        have h1 : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        calc (‖z‖ ^ 2)⁻¹ * ‖g z⁻¹‖ ≤ 1 * ‖g z⁻¹‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖g z⁻¹‖ := one_mul _
      exact (hnorm.trans (hM2 z⁻¹ hinv_le)).trans (le_max_right _ _)
  have hconst : ∀ z : ℂ, f z = f 0 := fun z =>
    hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨max M1 M2, by
      rintro _ ⟨w, rfl⟩; exact hbd w⟩) z 0
  have hf0 : f 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr hne
    let R : ℝ := max 2 (max M2 1 / ‖f 0‖ + 1)
    have hR1 : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hRpos : 0 < R := by linarith
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hinv_le : ‖((R : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
      exact inv_le_one_of_one_le₀ hR1.le
    have hle : ‖f 0‖ ≤ M2 / R ^ 2 := by
      rw [← hconst (R : ℂ), hgl (R : ℂ) hRne, norm_mul, norm_neg, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hRpos.le, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hM2 _ hinv_le) (by positivity)
    have hM2_le : M2 ≤ max M2 1 := le_max_left _ _
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hlt : M2 / R ^ 2 < ‖f 0‖ := by
      have h1 : max M2 1 / ‖f 0‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h2 : max M2 1 < R * ‖f 0‖ := (div_lt_iff₀ hpos).mp h1
      have h3 : M2 < R ^ 2 * ‖f 0‖ := by nlinarith
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  intro z; rw [hconst z, hf0]

/-! ### 1A. Microdifferential Algebra, Conic Sets, Local Analyticity, and `f1ZConj` -/

private lemma h4c2_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma h4c2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma h4c2_f1OfDrop_toDrop {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hF : f1InFiltration m U P) : f1ZEqOn U (f1OfDrop m (f1ToDrop m P)) P := by
  intro d q hq
  simp only [f1OfDrop, f1ToDrop]
  split_ifs with hd
  · have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hF d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma h4c2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (heq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  have hU : IsOpen U := hP.2.1
  refine ⟨fun d hd q hq => by rw [← heq d q hq]; exact hP.1 d hd q hq,
    hU, hP.2.2.1, ?_, ?_⟩
  · intro r
    refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · refine (hP.2.2.2.1 r).1 q hq |>.congr ?_
      filter_upwards [hU.mem_nhds hq] with z hz
      exact heq (m - r) z hz
    · change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
      rw [← heq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← heq (m - r) q hq]
      exact (hP.2.2.2.1 r).2 q hq c hc
  · intro K hKc hKU
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    change ‖Q (m - r) q.1 q.2‖ ≤ _
    rw [← heq (m - r) q (hKU hq)]
    exact hbd r q hq

private lemma h4c2_f1ZIsAnalytic_local {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hU : IsOpen U) (hUc : f1IsConic U)
    (hloc : ∀ q ∈ U, ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ q ∈ V ∧ V ⊆ U ∧
      f1ZIsAnalytic m V P) :
    f1ZIsAnalytic m U P := by
  have hProp : ProperSpace F1PhasePt := FiniteDimensional.proper_rclike ℂ F1PhasePt
  refine ⟨fun d hd q hq => ?_, hU, hUc, ?_, ?_⟩
  · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
    exact hPV.1 d hd q hqV
  · intro r
    refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
      exact (hPV.2.2.2.1 r).1 q hqV
    · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
      exact (hPV.2.2.2.1 r).2 q hqV c hc
  · intro K hKc hKU
    have hball : ∀ q : K, ∃ (V : Set F1PhasePt) (r : ℝ) (M A : ℝ),
        0 < r ∧ Metric.closedBall q.1 r ⊆ V ∧ f1DropHasGevrey (Metric.closedBall q.1 r) (f1ToDrop m P) M A := by
      intro q
      obtain ⟨V, hVo, _, hqV, _, hPV⟩ := hloc q.1 (hKU q.2)
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo q.1 hqV
      have hcb : Metric.closedBall q.1 (ε / 2) ⊆ V :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεV
      obtain ⟨M, A, hG⟩ := hPV.2.2.2.2 (Metric.closedBall q.1 (ε / 2))
        (isCompact_closedBall q.1 (ε / 2)) hcb
      exact ⟨V, ε / 2, M, A, half_pos hε, hcb, hG⟩
    choose V rad Mf Af hrad hcb hG using hball
    have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (rad q) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun q : K => Metric.ball q.1 (rad q))
      (fun _ => Metric.isOpen_ball) hcov
    let M : ℝ := ∑ q ∈ s, Mf q
    let A : ℝ := 1 + ∑ q ∈ s, Af q
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun q _ => (hG q).1
    have hA0 : 0 < A := by
      have : 0 ≤ ∑ q ∈ s, Af q := Finset.sum_nonneg fun q _ => (hG q).2.1.le
      linarith
    refine ⟨M, A, hM0, hA0, fun r x hx => ?_⟩
    obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hMle : Mf q ≤ M := Finset.single_le_sum (fun j _ => (hG j).1) hqs
    have hAle : Af q ≤ A := by
      have := Finset.single_le_sum (fun j _ => (hG j).2.1.le) hqs
      dsimp only [A]; linarith
    calc ‖f1ToDrop m P r x.1 x.2‖
        ≤ Mf q * Af q ^ r * (r.factorial : ℝ) := (hG q).2.2 r x (Metric.ball_subset_closedBall hxq)
      _ ≤ M * A ^ r * (r.factorial : ℝ) := by
          have h1 : Mf q * Af q ^ r ≤ M * A ^ r :=
            mul_le_mul hMle (pow_le_pow_left₀ (hG q).2.1.le hAle r)
              (pow_nonneg (hG q).2.1.le r) hM0
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

private lemma h4c2_f1ZIsAnalytic_to_formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private lemma h4c2_h2FamilyIsAnalytic_const {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : h2FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ => P) := by
  refine ⟨⟨isOpen_univ, hP.2.1, hP.2.2.1, fun _ _ => hP.1, fun r => ?_⟩, ?_⟩
  · refine ⟨fun p hp => (hP.2.2.2.1 r).1 p.2 hp.2 |>.comp analyticAt_snd,
      fun _ _ => (hP.2.2.2.1 r).2⟩
  · intro S K _ _ hKc hKU
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hbd⟩⟩

private lemma h4c2_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity

private lemma h4c2_f1ZCoordY_analytic (i : Fin 3) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by simp [f1ZCoordY, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun q => if r = 0 then q.1 i else 0 := by
      funext q; simp [f1Piece, f1ZCoordY, h4c2_f1ToDrop_ofDrop, f1DropQ0]
    rw [hEq]
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, Nat.cast_zero, sub_zero]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ c _ => by simp⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · intro K hKc _
    have hcont : Continuous (fun q : F1PhasePt => q.1 i) :=
      (continuous_apply i).comp continuous_fst
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 1, 1, by positivity, zero_lt_one, fun r q hq => ?_⟩
    have hEq : f1ToDrop 0 (f1ZCoordY i) r q.1 q.2 = if r = 0 then q.1 i else 0 := by
      simp [f1ZCoordY, h4c2_f1ToDrop_ofDrop, f1DropQ0]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact (hM q hq).trans (le_max_left M 1)
    · rw [norm_zero]; positivity

private lemma h4c2_f1DY_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2_f1DP_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2_iter_congr {U : Set F1PhasePt} (op : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hop : ∀ f g, (∀ q ∈ U, f q = g q) → ∀ q ∈ U, op f q = op g q)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, op^[n] f q = op^[n] g q := by
  induction n with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    exact hop _ _ ih q hq

private lemma h4c2_f1IterY_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
  refine h4c2_iter_congr (f1DY 2) (fun _ _ h => h4c2_f1DY_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DY 1) (fun _ _ h => h4c2_f1DY_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DY 0) (fun _ _ h => h4c2_f1DY_congr hU 0 h) (α 0) hfg

private lemma h4c2_f1IterP_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
  refine h4c2_iter_congr (f1DP 2) (fun _ _ h => h4c2_f1DP_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DP 1) (fun _ _ h => h4c2_f1DP_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DP 0) (fun _ _ h => h4c2_f1DP_congr hU 0 h) (α 0) hfg

private lemma h4c2_f1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := h4c2_f1IterP_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r)
      (fun z hz => hP (m - r) z hz) q hq
    have h2 := h4c2_f1IterY_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s)
      (fun z hz => hQ (n - s) z hz) q hq
    exact congrArg₂ (fun x y => ((f1MultiFact _ : ℂ))⁻¹ * x * y) h1 h2
  · rfl

private lemma h4c2_f1ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : ∀ z ∈ U, f1NegMom (f1Piece (f1ToDrop m P1) r) z =
        f1NegMom (f1Piece (f1ToDrop m P2) r) z := fun z hz => by
      have hz' : (z.1, -z.2) ∈ U := by
        simpa using hUc z hz (-1) (by norm_num)
      exact hP (m - r) (z.1, -z.2) hz'
    rw [h4c2_f1IterP_congr hU _ (h4c2_f1IterY_congr hU _ hneg) q hq]
  · rfl

private lemma h4c2_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZProd, h4c2_f1ToDrop_ofDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    hP.2 hQ.2 (h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1).2).2.2.2

private lemma h4c2_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1 := h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hL := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).1
  intro d q hq
  simp only [f1ZProd, zero_add, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hL (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  have h1 := h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hR := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).2.1
  intro d q hq
  simp only [f1ZProd, add_zero, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hR (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hA := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
    hP.2 hQ.2 hR.2).2.2.1
  intro d q hq
  simp only [f1ZProd, h4c2_f1ToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs with hd
  · exact hA (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2_f1ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  have h1 := h4c2_f1ZOne_analytic hU hUc
  have hA := (hF1.2.2.1 U 0 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne) h1.2 h1.2).2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZOne, h4c2_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs with hd
  · exact hA (0 - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  have hI := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1
  intro d q hq
  simp only [f1ZAdjoint, h4c2_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs with hd
  · rw [hI (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hR := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, h4c2_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact hR (m + n - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_firstUnit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hS := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1
  refine ⟨(h4c2_f1ZAdjoint_analytic hF1 hP).1, fun q hq => ?_⟩
  simp only [f1ZAdjoint, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  rw [hS q hq, zpow_zero, one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private lemma h4c2_f1ZProd_firstUnit {U : Set F1PhasePt} {P Q : F1ZSym}
    (hU1 : f1FirstUnitClass U P) (hU2 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
    hU1.2 q hq, hU2.2 q hq]

private lemma h4c2_f1FirstUnitClass_congr {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (heq : f1ZEqOn U P Q) : f1FirstUnitClass U Q :=
  ⟨fun d hd q hq => by rw [← heq d q hq]; exact hP.1 d hd q hq,
   fun q hq => by rw [← heq 0 q hq]; exact hP.2 q hq⟩

private lemma h4c2_f1FirstUnitClass_localOp {D_src D_tgt : Set F1PhasePt}
    {psi : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hpsi : f1IsLocalOpMap D_src D_tgt psi (fun f q => f (Φ q)))
    (hmaps : Set.MapsTo Φ D_tgt D_src) {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 D_src P) (hU1 : f1FirstUnitClass D_src P) :
    f1FirstUnitClass D_tgt (psi P) := by
  have hpsiP := hpsi.2.2.2.2.1 0 P hP
  refine ⟨hpsiP.1.1, fun q hq => ?_⟩
  change f1Principal 0 (psi P) q = 1
  rw [hpsiP.2 q hq]
  exact hU1.2 (Φ q) (hmaps hq)

private lemma h4c2_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

/-! #### Antilinear Conjugation `f1ZConj` Laws -/

private def h4c2_conjPhase (q : F1PhasePt) : F1PhasePt :=
  (conjVec q.1, conjVec q.2)

private lemma h4c2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma h4c2_conjPhase_invol (q : F1PhasePt) : h4c2_conjPhase (h4c2_conjPhase q) = q :=
  Prod.ext (h4c2_conjVec_invol q.1) (h4c2_conjVec_invol q.2)

private lemma h4c2_conjPhase_add (p q : F1PhasePt) :
    h4c2_conjPhase (p + q) = h4c2_conjPhase p + h4c2_conjPhase q := by
  refine Prod.ext (funext fun i => star_add (p.1 i) (q.1 i))
    (funext fun i => star_add (p.2 i) (q.2 i))

private lemma h4c2_conjPhase_sub (p q : F1PhasePt) :
    h4c2_conjPhase (p - q) = h4c2_conjPhase p - h4c2_conjPhase q := by
  refine Prod.ext (funext fun i => star_sub (p.1 i) (q.1 i))
    (funext fun i => star_sub (p.2 i) (q.2 i))

private lemma h4c2_conjPhase_smul (c : ℂ) (q : F1PhasePt) :
    h4c2_conjPhase (c • q) = star c • h4c2_conjPhase q := by
  refine Prod.ext (funext fun i => star_mul' c (q.1 i))
    (funext fun i => star_mul' c (q.2 i))

private lemma h4c2_norm_conjVec {n : ℕ} (v : Fin n → ℂ) : ‖conjVec v‖ = ‖v‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma h4c2_norm_conjPhase (q : F1PhasePt) : ‖h4c2_conjPhase q‖ = ‖q‖ := by
  simp only [Prod.norm_def, h4c2_conjPhase, h4c2_norm_conjVec]

private lemma h4c2_continuous_conjVec {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun k => continuous_star.comp (continuous_apply k)

private lemma h4c2_continuous_conjPhase : Continuous h4c2_conjPhase :=
  (h4c2_continuous_conjVec.comp continuous_fst).prodMk
    (h4c2_continuous_conjVec.comp continuous_snd)

private lemma h4c2_isOpen_f1ConjPhaseSet {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) :=
  hU.preimage h4c2_continuous_conjPhase

private lemma h4c2_isConic_f1ConjPhaseSet {U : Set F1PhasePt} (hUc : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := by
  intro q hq c hc
  have h1 : (conjVec q.1, star c • conjVec q.2) ∈ U := hUc _ hq (star c) (star_ne_zero.mpr hc)
  have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => star_mul' c (q.2 i)
  change (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [h2]; exact h1

private lemma h4c2_conj_hasFDerivAt {f : F1PhasePt → ℂ} {L : F1PhasePt →L[ℂ] ℂ} {q : F1PhasePt}
    (hf : HasFDerivAt f L (h4c2_conjPhase q)) :
    HasFDerivAt (fun x => star (f (h4c2_conjPhase x)))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v => star (L (h4c2_conjPhase v))
           map_add' := fun u v => by rw [h4c2_conjPhase_add, map_add, star_add]
           map_smul' := fun (c : ℂ) v => by
             simp only [h4c2_conjPhase_smul, map_smul, smul_eq_mul, star_mul', star_star,
               RingHom.id_apply] } : F1PhasePt →ₗ[ℂ] ℂ)) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  have h0 : Filter.Tendsto h4c2_conjPhase (𝓝 (0 : F1PhasePt)) (𝓝 (0 : F1PhasePt)) := by
    have h0' : h4c2_conjPhase 0 = 0 := by
      refine Prod.ext (funext fun _ => star_zero _) (funext fun _ => star_zero _)
    simpa only [h0'] using (h4c2_continuous_conjPhase.continuousAt (x := (0 : F1PhasePt))).tendsto
  filter_upwards [h0.eventually (hf hc)] with h hh
  have heq : star (f (h4c2_conjPhase (q + h))) - star (f (h4c2_conjPhase q)) -
      star (L (h4c2_conjPhase h)) =
      star (f (h4c2_conjPhase q + h4c2_conjPhase h) - f (h4c2_conjPhase q) -
        L (h4c2_conjPhase h)) := by
    rw [h4c2_conjPhase_add, star_sub, star_sub]
  change ‖star (f (h4c2_conjPhase (q + h))) - star (f (h4c2_conjPhase q)) -
      star (L (h4c2_conjPhase h))‖ ≤ c * ‖h‖
  rw [heq, norm_star, ← h4c2_norm_conjPhase h]
  exact hh

private lemma h4c2_conj_analyticOnNhd {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x => star (f (h4c2_conjPhase x))) (f1ConjPhaseSet U) :=
  h4c2_diffOn_to_analyticOnNhd (h4c2_isOpen_f1ConjPhaseSet hU) fun _ hq =>
    (h4c2_conj_hasFDerivAt (hf _ hq).differentiableAt.hasFDerivAt).differentiableAt.differentiableWithinAt

private lemma h4c2_conj_f1DY {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : DifferentiableOn ℂ f U) (i : Fin 3) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1DY i (fun x => star (f (h4c2_conjPhase x))) q = star (f1DY i f (h4c2_conjPhase q)) := by
  intro q hq
  have hD := h4c2_conj_hasFDerivAt (hf.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hsingle : h4c2_conjPhase (Pi.single i (1 : ℂ), 0) = (Pi.single i 1, 0) := by
    refine Prod.ext (funext fun k => ?_) (funext fun _ => star_zero _)
    change star ((Pi.single i (1 : ℂ) : F1Coord) k) = (Pi.single i (1 : ℂ) : F1Coord) k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  dsimp only [f1DY]
  rw [hD.fderiv]
  change star (fderiv ℂ f (h4c2_conjPhase q) (h4c2_conjPhase (Pi.single i 1, 0))) = _
  rw [hsingle]

private lemma h4c2_conj_f1DP {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : DifferentiableOn ℂ f U) (i : Fin 3) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1DP i (fun x => star (f (h4c2_conjPhase x))) q = star (f1DP i f (h4c2_conjPhase q)) := by
  intro q hq
  have hD := h4c2_conj_hasFDerivAt (hf.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hsingle : h4c2_conjPhase (0, Pi.single i (1 : ℂ)) = (0, Pi.single i 1) := by
    refine Prod.ext (funext fun _ => star_zero _) (funext fun k => ?_)
    change star ((Pi.single i (1 : ℂ) : F1Coord) k) = (Pi.single i (1 : ℂ) : F1Coord) k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  dsimp only [f1DP]
  rw [hD.fderiv]
  change star (fderiv ℂ f (h4c2_conjPhase q) (h4c2_conjPhase (0, Pi.single i 1))) = _
  rw [hsingle]

private lemma h4c2_f1DY_analytic {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin 3) : AnalyticOnNhd ℂ (f1DY i f) U :=
  h4c2_diffOn_to_analyticOnNhd hU (h4c2_partial_diff U f (Pi.single i 1, 0) hU hf.differentiableOn)

private lemma h4c2_f1DP_analytic {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin 3) : AnalyticOnNhd ℂ (f1DP i f) U :=
  h4c2_diffOn_to_analyticOnNhd hU (h4c2_partial_diff U f (0, Pi.single i 1) hU hf.differentiableOn)

private lemma h4c2_conj_f1DY_iter {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3) (n : ℕ) :
    ∀ {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ ((f1DY i)^[n] f) U ∧
      ∀ q ∈ f1ConjPhaseSet U,
        (f1DY i)^[n] (fun x => star (f (h4c2_conjPhase x))) q =
          star ((f1DY i)^[n] f (h4c2_conjPhase q)) := by
  induction n with
  | zero => intro f hf; exact ⟨hf, fun _ _ => rfl⟩
  | succ k ih =>
    intro f hf
    obtain ⟨hka, hke⟩ := ih hf
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Function.iterate_succ_apply']; exact h4c2_f1DY_analytic hU hka i
    · simp only [Function.iterate_succ_apply']
      rw [h4c2_f1DY_congr (h4c2_isOpen_f1ConjPhaseSet hU) i hke q hq]
      exact h4c2_conj_f1DY hU hka.differentiableOn i q hq

private lemma h4c2_conj_f1DP_iter {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3) (n : ℕ) :
    ∀ {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ ((f1DP i)^[n] f) U ∧
      ∀ q ∈ f1ConjPhaseSet U,
        (f1DP i)^[n] (fun x => star (f (h4c2_conjPhase x))) q =
          star ((f1DP i)^[n] f (h4c2_conjPhase q)) := by
  induction n with
  | zero => intro f hf; exact ⟨hf, fun _ _ => rfl⟩
  | succ k ih =>
    intro f hf
    obtain ⟨hka, hke⟩ := ih hf
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Function.iterate_succ_apply']; exact h4c2_f1DP_analytic hU hka i
    · simp only [Function.iterate_succ_apply']
      rw [h4c2_f1DP_congr (h4c2_isOpen_f1ConjPhaseSet hU) i hke q hq]
      exact h4c2_conj_f1DP hU hka.differentiableOn i q hq

private lemma h4c2_conj_f1IterY {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (f1IterY α f) U ∧
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterY α (fun x => star (f (h4c2_conjPhase x))) q = star (f1IterY α f (h4c2_conjPhase q)) := by
  obtain ⟨ha0, he0⟩ := h4c2_conj_f1DY_iter hU 0 (α 0) hf
  obtain ⟨ha1, he1⟩ := h4c2_conj_f1DY_iter hU 1 (α 1) ha0
  obtain ⟨ha2, he2⟩ := h4c2_conj_f1DY_iter hU 2 (α 2) ha1
  have hUo := h4c2_isOpen_f1ConjPhaseSet hU
  refine ⟨ha2, fun q hq => ?_⟩
  simp only [f1IterY]
  rw [h4c2_iter_congr (f1DY 2) (fun _ _ h => h4c2_f1DY_congr hUo 2 h) (α 2)
        (h4c2_iter_congr (f1DY 1) (fun _ _ h => h4c2_f1DY_congr hUo 1 h) (α 1) he0) q hq,
      h4c2_iter_congr (f1DY 2) (fun _ _ h => h4c2_f1DY_congr hUo 2 h) (α 2) he1 q hq,
      he2 q hq]

private lemma h4c2_conj_f1IterP {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (f1IterP α f) U ∧
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterP α (fun x => star (f (h4c2_conjPhase x))) q = star (f1IterP α f (h4c2_conjPhase q)) := by
  obtain ⟨ha0, he0⟩ := h4c2_conj_f1DP_iter hU 0 (α 0) hf
  obtain ⟨ha1, he1⟩ := h4c2_conj_f1DP_iter hU 1 (α 1) ha0
  obtain ⟨ha2, he2⟩ := h4c2_conj_f1DP_iter hU 2 (α 2) ha1
  have hUo := h4c2_isOpen_f1ConjPhaseSet hU
  refine ⟨ha2, fun q hq => ?_⟩
  simp only [f1IterP]
  rw [h4c2_iter_congr (f1DP 2) (fun _ _ h => h4c2_f1DP_congr hUo 2 h) (α 2)
        (h4c2_iter_congr (f1DP 1) (fun _ _ h => h4c2_f1DP_congr hUo 1 h) (α 1) he0) q hq,
      h4c2_iter_congr (f1DP 2) (fun _ _ h => h4c2_f1DP_congr hUo 2 h) (α 2) he1 q hq,
      he2 q hq]

private lemma h4c2_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, h4c2_conjVec_invol]

private lemma h4c2_f1ZConj_one : f1ZConj f1ZOne = f1ZOne := by
  funext d y p; simp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]
  split_ifs <;> simp

private lemma h4c2_f1ZConj_analytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P) := by
  refine ⟨fun d hd q hq => by simp [f1ZConj, hP.1 d hd _ hq],
    h4c2_isOpen_f1ConjPhaseSet hP.2.1, h4c2_isConic_f1ConjPhaseSet hP.2.2.1, ?_, ?_⟩
  · intro r
    refine ⟨h4c2_conj_analyticOnNhd hP.2.1 (hP.2.2.2.1 r).1, fun q hq c hc => ?_⟩
    have h1 := (hP.2.2.2.1 r).2 (h4c2_conjPhase q) hq (star c) (star_ne_zero.mpr hc)
    have h2 : conjVec (c • q.2) = star c • conjVec q.2 := funext fun i => star_mul' c (q.2 i)
    change star (P (m - r) (conjVec q.1) (conjVec (c • q.2))) =
      c ^ (m - r) * star (P (m - r) (conjVec q.1) (conjVec q.2))
    rw [h2]
    have h3 := congrArg star h1
    simpa [f1Piece, f1ToDrop, h4c2_conjPhase, map_mul, map_zpow₀] using h3
  · intro K hKc hKU
    have hK' : IsCompact (h4c2_conjPhase '' K) := hKc.image h4c2_continuous_conjPhase
    have hK'U : h4c2_conjPhase '' K ⊆ U := by
      rintro _ ⟨q, hq, rfl⟩; exact hKU hq
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 _ hK' hK'U
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    simpa [f1ToDrop, f1ZConj, h4c2_conjPhase, Complex.norm_conj] using
      hbd r (h4c2_conjPhase q) ⟨q, hq, rfl⟩

private lemma h4c2_f1ZConj_firstUnit {U : Set F1PhasePt} {P : F1ZSym}
    (hU1 : f1FirstUnitClass U P) : f1FirstUnitClass (f1ConjPhaseSet U) (f1ZConj P) :=
  ⟨fun d hd q hq => by simp [f1ZConj, hU1.1 d hd _ hq],
   fun q hq => by simp [f1ZConj, hU1.2 _ hq]⟩

private lemma h4c2_f1ZConj_prod {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
      (f1ZProd m n (f1ZConj P) (f1ZConj Q)) := by
  intro d q hq
  simp only [f1ZConj, f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum, star_sum, star_mul', star_inv₀, star_natCast]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hPp := (h4c2_conj_f1IterP hP.2.1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hP.2.2.2.1 r).1).2 q hq
    have hQy := (h4c2_conj_f1IterY hQ.2.1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hQ.2.2.2.1 s).1).2 q hq
    change ((f1MultiFact _ : ℂ))⁻¹ *
        star (f1IterP _ (f1Piece (f1ToDrop m P) r) (h4c2_conjPhase q)) *
        star (f1IterY _ (f1Piece (f1ToDrop n Q) s) (h4c2_conjPhase q)) = _
    rw [← hPp, ← hQy]
    rfl
  · simp

private lemma h4c2_f1ZConj_adjoint {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P))
      (f1ZAdjoint m (f1ZConj P)) := by
  intro d q hq
  simp only [f1ZConj, f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum, star_sum, star_mul', star_inv₀, star_natCast]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg_a : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U := by
      intro z hz
      have hz' : (z.1, -z.2) ∈ U := by simpa using hP.2.2.1 z hz (-1) (by norm_num)
      let negM : F1PhasePt →L[ℂ] F1PhasePt :=
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
          (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      have hneg_eq : f1NegMom (f1Piece (f1ToDrop m P) r) =
          (f1Piece (f1ToDrop m P) r) ∘ negM := rfl
      rw [hneg_eq]
      exact ((hP.2.2.2.1 r).1 (negM z) hz').comp (negM.analyticAt z)
    have hY := h4c2_conj_f1IterY hP.2.1 ![a0, a1, (m - d).toNat - r - a0 - a1] hneg_a
    have hP' := h4c2_conj_f1IterP hP.2.1 ![a0, a1, (m - d).toNat - r - a0 - a1] hY.1
    have hUo := h4c2_isOpen_f1ConjPhaseSet hP.2.1
    have hneg_eq : ∀ z ∈ f1ConjPhaseSet U,
        f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r) z =
          star (f1NegMom (f1Piece (f1ToDrop m P) r) (h4c2_conjPhase z)) := fun z _ => by
      have hn : conjVec (-z.2) = -conjVec z.2 := funext fun i => star_neg (z.2 i)
      simp [f1NegMom, f1Piece, f1ToDrop, f1ZConj, h4c2_conjPhase, hn]
    have h1 := h4c2_f1IterP_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1]
      (fun z hz => (h4c2_f1IterY_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1] hneg_eq z hz).trans (hY.2 z hz)) q hq
    rw [h1, hP'.2 q hq]; rfl
  · simp

private lemma h4c2_f1IsSheafLocalOpMap_conj {D_src D_tgt : Set F1PhasePt}
    {psi : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hpsi : f1IsSheafLocalOpMap D_src D_tgt psi Φ) :
    f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
      (fun P => f1ZConj (psi (f1ZConj P)))
      (fun q => h4c2_conjPhase (Φ (h4c2_conjPhase q))) := by
  intro V_src V_tgt hVso hVsc hVss hVto hVtc hVts hmaps
  have hmaps' : Set.MapsTo Φ (f1ConjPhaseSet V_tgt) (f1ConjPhaseSet V_src) := fun q hq => by
    have h1 : h4c2_conjPhase (Φ (h4c2_conjPhase (h4c2_conjPhase q))) ∈ V_src := hmaps hq
    rw [h4c2_conjPhase_invol] at h1
    exact h1
  have hsub_s : f1ConjPhaseSet V_src ⊆ D_src := fun q hq => by
    have h1 : h4c2_conjPhase q ∈ f1ConjPhaseSet D_src := hVss hq
    change h4c2_conjPhase (h4c2_conjPhase q) ∈ D_src at h1
    rwa [h4c2_conjPhase_invol] at h1
  have hsub_t : f1ConjPhaseSet V_tgt ⊆ D_tgt := fun q hq => by
    have h1 : h4c2_conjPhase q ∈ f1ConjPhaseSet D_tgt := hVts hq
    change h4c2_conjPhase (h4c2_conjPhase q) ∈ D_tgt at h1
    rwa [h4c2_conjPhase_invol] at h1
  have hL := hpsi (f1ConjPhaseSet V_src) (f1ConjPhaseSet V_tgt)
    (h4c2_isOpen_f1ConjPhaseSet hVso) (h4c2_isConic_f1ConjPhaseSet hVsc) hsub_s
    (h4c2_isOpen_f1ConjPhaseSet hVto) (h4c2_isConic_f1ConjPhaseSet hVtc) hsub_t hmaps'
  have hmem_t : ∀ {q}, q ∈ V_tgt → h4c2_conjPhase q ∈ f1ConjPhaseSet V_tgt := fun {q} hq => by
    change h4c2_conjPhase (h4c2_conjPhase q) ∈ V_tgt
    rwa [h4c2_conjPhase_invol]
  refine ⟨fun P Q hPQ d q hq => by
      change star (psi (f1ZConj P) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) =
        star (psi (f1ZConj Q) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2)
      exact congrArg star (hL.1 (f1ZConj P) (f1ZConj Q) (fun d' z hz =>
        congrArg star (hPQ d' (h4c2_conjPhase z) hz)) d (h4c2_conjPhase q) (hmem_t hq)),
    fun d q hq => by
      change star (psi (f1ZConj f1ZOne) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) = f1ZOne d q.1 q.2
      rw [h4c2_f1ZConj_one, hL.2.1 d (h4c2_conjPhase q) (hmem_t hq)]
      exact congrFun (congrFun (congrFun h4c2_f1ZConj_one d) q.1) q.2,
    fun P Q d q hq => by
      have hadd : f1ZConj (f1ZAdd P Q) = f1ZAdd (f1ZConj P) (f1ZConj Q) := by
        funext d' y p; exact star_add _ _
      change star (psi (f1ZConj (f1ZAdd P Q)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) =
        star (psi (f1ZConj P) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) +
          star (psi (f1ZConj Q) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2)
      rw [hadd, hL.2.2.1 (f1ZConj P) (f1ZConj Q) d (h4c2_conjPhase q) (hmem_t hq)]
      exact star_add _ _,
    fun c P d q hq => by
      have hsm : f1ZConj (f1ZSmul c P) = f1ZSmul (star c) (f1ZConj P) := by
        funext d' y p; exact star_mul' _ _
      change star (psi (f1ZConj (f1ZSmul c P)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) =
        c * star (psi (f1ZConj P) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2)
      rw [hsm, hL.2.2.2.1 (star c) (f1ZConj P) d (h4c2_conjPhase q) (hmem_t hq)]
      change star (star c * psi (f1ZConj P) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) = _
      rw [star_mul', star_star],
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have hPc := h4c2_f1ZConj_analytic hP
    have hpsiP := hL.2.2.2.2.1 m _ hPc
    have hVteq : f1ConjPhaseSet (f1ConjPhaseSet V_tgt) = V_tgt := by
      ext q; simp [f1ConjPhaseSet, h4c2_conjVec_invol]
    refine ⟨by simpa only [hVteq] using h4c2_f1ZConj_analytic hpsiP.1, fun q hq => ?_⟩
    have h1 := hpsiP.2 (h4c2_conjPhase q) (hmem_t hq)
    change star (psi (f1ZConj P) m (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) =
      P m (h4c2_conjPhase (Φ (h4c2_conjPhase q))).1 (h4c2_conjPhase (Φ (h4c2_conjPhase q))).2
    have h2 : star (psi (f1ZConj P) m (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) =
        star (star (P m (h4c2_conjPhase (Φ (h4c2_conjPhase q))).1 (h4c2_conjPhase (Φ (h4c2_conjPhase q))).2)) :=
      congrArg star h1
    rwa [star_star] at h2
  · have hPc := h4c2_f1ZConj_analytic hP
    have hQc := h4c2_f1ZConj_analytic hQ
    have hpsiP := (hL.2.2.2.2.1 m _ hPc).1
    have hpsiQ := (hL.2.2.2.2.1 n _ hQc).1
    have h1 := h4c2_f1ZConj_prod hP hQ
    have h2 := hL.1 _ _ h1
    have h3 := hL.2.2.2.2.2.1 m n _ _ hPc hQc
    have h4 := h4c2_f1ZConj_prod hpsiP hpsiQ
    intro d q hq
    have hVteq : q ∈ f1ConjPhaseSet (f1ConjPhaseSet V_tgt) := by
      simpa [f1ConjPhaseSet, h4c2_conjVec_invol] using hq
    calc f1ZConj (psi (f1ZConj (f1ZProd m n P Q))) d q.1 q.2
        = star (psi (f1ZProd m n (f1ZConj P) (f1ZConj Q)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) :=
          congrArg star (h2 d (h4c2_conjPhase q) (hmem_t hq))
      _ = star (f1ZProd m n (psi (f1ZConj P)) (psi (f1ZConj Q)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) :=
          congrArg star (h3 d (h4c2_conjPhase q) (hmem_t hq))
      _ = f1ZProd m n (f1ZConj (psi (f1ZConj P))) (f1ZConj (psi (f1ZConj Q))) d q.1 q.2 :=
          h4 d q hVteq
  · have hPc := h4c2_f1ZConj_analytic hP
    have hpsiP := (hL.2.2.2.2.1 m _ hPc).1
    have h1 := h4c2_f1ZConj_adjoint hP
    have h2 := hL.1 _ _ h1
    have h3 := hL.2.2.2.2.2.2 m _ hPc
    have h4 := h4c2_f1ZConj_adjoint hpsiP
    intro d q hq
    have hVteq : q ∈ f1ConjPhaseSet (f1ConjPhaseSet V_tgt) := by
      simpa [f1ConjPhaseSet, h4c2_conjVec_invol] using hq
    calc f1ZConj (psi (f1ZConj (f1ZAdjoint m P))) d q.1 q.2
        = star (psi (f1ZAdjoint m (f1ZConj P)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) :=
          congrArg star (h2 d (h4c2_conjPhase q) (hmem_t hq))
      _ = star (f1ZAdjoint m (psi (f1ZConj P)) d (h4c2_conjPhase q).1 (h4c2_conjPhase q).2) :=
          congrArg star (h3 d (h4c2_conjPhase q) (hmem_t hq))
      _ = f1ZAdjoint m (f1ZConj (psi (f1ZConj P))) d q.1 q.2 :=
          h4 d q hVteq

/-! ### 1B. Contact Coordinates, Shifted Contact Quantization, and Universal Unitary Gluing -/

private lemma h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2
      right_inv := h4c2_p9ToH2_h2ToP9
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private lemma h4c2_h2Alpha_eq_p81 (y v : P9Pt) :
    h2Alpha (p9ToH2Pt y) (p9ToH2Pt v) = p81ContactForm y v := by
  simp [h2Alpha, p9ToH2Pt, p81ContactForm]

private lemma h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4c2_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private lemma h4c2_isOpen_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) := by
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hc : ContinuousOn (fun q : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact q) - a0‖)
      f1ConicSector := by
    have h1 : ContinuousOn (fun q : F1PhasePt => L (f1PhaseToContact q) - a0) f1ConicSector :=
      (L.continuous.continuousOn.comp h4c2_continuousOn_f1PhaseToContact (fun _ _ => Set.mem_univ _)).sub
        continuousOn_const
    simpa only [hL] using h1.norm
  exact hc.isOpen_inter_preimage h4c2_isOpen_f1ConicSector isOpen_Iio

private lemma h4c2_isConic_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    f1IsConic (h2ConicTube a0 r) := by
  intro q ⟨hq0, hqr⟩ c hc
  refine ⟨mul_ne_zero hc hq0, ?_⟩
  simpa only [h4c2_f1PhaseToContact_smul _ hc] using hqr

private lemma h4c2_h2ContactTransPhase_eq_symplect (a : H2ContactPt) {q : F1PhasePt}
    (hq : q ∈ f1ConicSector) :
    h2ContactTransPhase a q =
      f1ContactSymplect (fun y => h2ToP9Pt (h2ContactTrans a (p9ToH2Pt y))) (fun _ => 1) q := by
  have hq0 : q.2 0 ≠ 0 := hq
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;>
      simp [h2ContactTransPhase, h2ContactTransBase, f1ContactSymplect, f1ContactToPhase,
        h2ToP9Pt, h2ContactTrans, p9ToH2Pt, f1PhaseToContact]
  · fin_cases i <;>
      simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt,
        h2ContactTrans, p9ToH2Pt, f1PhaseToContact] <;>
      field_simp [hq0]

private lemma h4c2_h2ContactTrans_sheafLocal (hH2 : T_h_2_contact_factor_v1)
    (a : H2ContactPt) {U V : Set F1PhasePt}
    (hUs : U ⊆ f1ConicSector) :
    f1IsSheafLocalOpMap U V (h2ContactTransOpLift a) (h2ContactTransPhase a) := by
  intro V_src V_tgt hVso hVsc hVss hVto hVtc _ hmv
  have h1 := (hH2.1 a).2.2.2.2.2 V_src hVso hVsc (hVss.trans hUs)
  have hsub : V_tgt ⊆ h2ContactTransPhase a ⁻¹' V_src := fun q hq => hmv hq
  have hL := h1.2.2.2.1
  refine ⟨fun P Q hPQ => h4c2_f1ZEqOn_mono hsub (hL.1 P Q hPQ),
    h4c2_f1ZEqOn_mono hsub hL.2.1,
    fun P Q => h4c2_f1ZEqOn_mono hsub (hL.2.2.1 P Q),
    fun c P => h4c2_f1ZEqOn_mono hsub (hL.2.2.2.1 c P),
    fun m P hP => ⟨h4c2_f1ZIsAnalytic_mono hVto hVtc hsub (hL.2.2.2.2.1 m P hP).1,
      fun q hq => (hL.2.2.2.2.1 m P hP).2 q (hsub hq)⟩,
    fun m n P Q hP hQ => h4c2_f1ZEqOn_mono hsub (hL.2.2.2.2.2.1 m n P Q hP hQ),
    fun m P hP => h4c2_f1ZEqOn_mono hsub (hL.2.2.2.2.2.2 m P hP)⟩

private lemma h4c2_f1IsSheafLocalOpMap_comp' {D1 D2 D3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2 : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (h1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (h2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hmaps
  let V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hD2 hV1o
  have hV2c : f1IsConic V2 := fun q ⟨hq2, hq1⟩ c hc =>
    ⟨hD2c q hq2 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_hom q hq2 c hc]; exact hV1c _ hq1 c hc⟩
  have hV2s : V2 ⊆ D2 := Set.inter_subset_left
  have hm1 : Set.MapsTo Φ1 V2 V1 := fun _ h => h.2
  have hm2 : Set.MapsTo Φ2 V3 V2 := fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩
  exact h4c2_f1IsLocalOpMap_comp (h1 V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hm1)
    (h2 V2 V3 hV2o hV2c hV2s hV3o hV3c hV3s hm2) hm2

/-- Local Darboux contact quantization around an arbitrary contact point `y0' ↦ y0`, obtained by
shifting `y0'` to `0` via `T_h_2` Part (1) and invoking `T_h_4a_sheaf` Part (1). -/
private lemma h4c2_quantize_contact_local
    (hH2 : T_h_2_contact_factor_v1) (hH4s : T_h_4a_sheaf_contact_quant_v1)
    (y0' : P9Pt) (r0 : ℝ) (hr0 : 0 < r0)
    (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0))
    (hΦInv : AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0))
    (hc : AnalyticOnNhd ℂ c_c (Metric.ball y0' r0))
    (hc0 : c_c y0' ≠ 0)
    (hcont : ∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
      p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v)
    (hl : ∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y)
    (hr : ∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) :
    ∃ (r_tgt r_src_in : ℝ) (U_src : Set F1PhasePt) (k kInv : F1ZSym → F1ZSym),
      0 < r_tgt ∧ r_tgt ≤ r0 ∧ 0 < r_src_in ∧ r_src_in ≤ r0 ∧
      let U_tgt := h2ConicTube (p9ToH2Pt y0') r_tgt
      let Φ_sym := f1ContactSymplect Φ_c c_c
      let ΦInv_sym := f1ContactSymplect ΦInv_c (fun z => (c_c (ΦInv_c z))⁻¹)
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ f1ConicSector ∧
      h2ConicTube (p9ToH2Pt (Φ_c y0')) r_src_in ⊆ U_src ∧
      U_src ⊆ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ∧
      ContinuousOn Φ_sym U_tgt ∧ ContinuousOn ΦInv_sym U_src ∧
      Set.MapsTo Φ_sym U_tgt U_src ∧ Set.MapsTo ΦInv_sym U_src U_tgt ∧
      (∀ q ∈ U_tgt, ΦInv_sym (Φ_sym q) = q) ∧
      (∀ z ∈ U_src, Φ_sym (ΦInv_sym z) = z) ∧
      f1IsSheafLocalOpMap U_src U_tgt k Φ_sym ∧
      f1IsSheafLocalOpMap U_tgt U_src kInv ΦInv_sym ∧
      (∀ V, IsOpen V → f1IsConic V → V ⊆ U_tgt →
        ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (k (kInv P)) P) ∧
      (∀ V, IsOpen V → f1IsConic V → V ⊆ U_src →
        ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (kInv (k P)) P) := by
  obtain ⟨L, hL, hLs⟩ := h4c2_p9ToH2_linear
  let a0 : H2ContactPt := p9ToH2Pt y0'
  let a0Inv : H2ContactPt :=
    (-a0.1 - (a0.2.2 0 * a0.2.1 0 + a0.2.2 1 * a0.2.1 1), fun i => -a0.2.1 i, fun i => -a0.2.2 i)
  have hT := hH2.1 a0
  have hTa0 : h2ContactTrans a0 0 = a0 := hT.1
  have hT_cont : Continuous (h2ContactTrans a0) :=
    continuous_iff_continuousAt.mpr fun x => (hT.2.2.1 x).continuousAt
  have hTinv_cont : Continuous (h2ContactTrans a0Inv) :=
    continuous_iff_continuousAt.mpr fun x => ((hH2.1 a0Inv).2.2.1 x).continuousAt
  obtain ⟨r_b, hr_b, hr_b_le, hsub_l, hsub_r, hc_ne⟩ :
      ∃ r_b > 0, r_b ≤ r0 ∧
        (∀ y ∈ Metric.ball y0' r_b, ΦInv_c (Φ_c y) = y) ∧
        (∀ z ∈ Metric.ball (Φ_c y0') r_b, Φ_c (ΦInv_c z) = z) ∧
        (∀ y ∈ Metric.ball y0' r_b, c_c y ≠ 0) := by
    obtain ⟨r1, hr1, h1⟩ := Metric.mem_nhds_iff.mp hl
    obtain ⟨r2, hr2, h2⟩ := Metric.mem_nhds_iff.mp hr
    obtain ⟨r3, hr3, h3⟩ := Metric.mem_nhds_iff.mp
      ((hc y0' (Metric.mem_ball_self hr0)).continuousAt.eventually_ne hc0)
    refine ⟨min r0 (min r1 (min r2 r3)), by positivity, min_le_left _ _,
      fun y hy => h1 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy),
      fun z hz => h2 (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hz),
      fun y hy => h3 (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hy)⟩
  have h0_mem : h2ContactTrans a0 0 ∈ Metric.ball a0 r_b := by
    rw [hTa0]; exact Metric.mem_ball_self hr_b
  obtain ⟨r1, hr1, hr1_maps⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hT_cont) 0 h0_mem
  let r_sh : ℝ := min r1 r_b
  have hr_sh : 0 < r_sh := lt_min hr1 hr_b
  let Phi_sh : ℂ → H2ContactPt → H2ContactPt := fun _ x =>
    p9ToH2Pt (Φ_c (h2ToP9Pt (h2ContactTrans a0 x)))
  let PhiInv_sh : ℂ → H2ContactPt → H2ContactPt := fun _ z =>
    h2ContactTrans a0Inv (p9ToH2Pt (ΦInv_c (h2ToP9Pt z)))
  let c_sh : ℂ → H2ContactPt → ℂ := fun _ x =>
    c_c (h2ToP9Pt (h2ContactTrans a0 x))
  have hPhi_sh0 : Phi_sh 0 0 = p9ToH2Pt (Φ_c y0') := by
    simp [Phi_sh, hTa0, a0, h4c2_h2ToP9_p9ToH2]
  have hball_to_y0' : ∀ x ∈ Metric.ball (0 : H2ContactPt) r_sh,
      h2ToP9Pt (h2ContactTrans a0 x) ∈ Metric.ball y0' r_b := fun x hx => by
    have hx1 : h2ContactTrans a0 x ∈ Metric.ball a0 r_b :=
      hr1_maps (Metric.ball_subset_ball (min_le_left _ _) hx)
    rw [Metric.mem_ball, dist_eq_norm] at hx1 ⊢
    have hsub : p9ToH2Pt (h2ToP9Pt (h2ContactTrans a0 x) - y0') = h2ContactTrans a0 x - a0 := by
      rw [← hL, map_sub, hL, hL, h4c2_p9ToH2_h2ToP9]
    rw [← h4c2_norm_p9ToH2, hsub]; exact hx1
  have hball_to_Φy0' : ∀ z ∈ Metric.ball (Phi_sh 0 0) r_sh,
      h2ToP9Pt z ∈ Metric.ball (Φ_c y0') r_b := fun z hz => by
    rw [hPhi_sh0, Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2]
    have hsub : p9ToH2Pt (h2ToP9Pt z - Φ_c y0') = z - p9ToH2Pt (Φ_c y0') := by
      rw [← hL, map_sub, hL, hL, h4c2_p9ToH2_h2ToP9]
    rw [hsub]; exact hz.trans_le (min_le_right _ _)
  have hT_inv_l : ∀ x : H2ContactPt, h2ContactTrans a0Inv (h2ContactTrans a0 x) = x :=
    fun x => (hT.2.1 x).1
  have hT_inv_r : ∀ x : H2ContactPt, h2ContactTrans a0 (h2ContactTrans a0Inv x) = x :=
    fun x => (hT.2.1 x).2
  have hS := hH4s.1 ℂ Set.univ 0 r_sh Phi_sh PhiInv_sh c_sh isOpen_univ (Set.mem_univ _) hr_sh
    (fun p hp => by
      have hmem : (L.symm : H2ContactPt →L[ℂ] P9Pt) (h2ContactTrans a0 p.2) ∈ Metric.ball y0' r0 := by
        rw [ContinuousLinearEquiv.coe_coe, hLs]
        exact Metric.ball_subset_ball hr_b_le (hball_to_y0' p.2 hp.2)
      have h0a : AnalyticAt ℂ (⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) p.2 :=
        ((L.symm : H2ContactPt →L[ℂ] P9Pt).analyticAt (h2ContactTrans a0 p.2)).comp
          (f := h2ContactTrans a0) (hT.2.2.1 p.2)
      have h1 : AnalyticAt ℂ
          (⇑(L : P9Pt →L[ℂ] H2ContactPt) ∘ Φ_c ∘
            ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) p.2 :=
        ((L : P9Pt →L[ℂ] H2ContactPt).analyticAt _).comp
          ((hΦ _ hmem).comp (f := ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) h0a)
      have hEq : Phi_sh 0 =
          ⇑(L : P9Pt →L[ℂ] H2ContactPt) ∘ Φ_c ∘
            ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0 := by
        funext x; simp [Phi_sh, hL, hLs]
      have h2 : AnalyticAt ℂ (Phi_sh 0) p.2 := by rw [hEq]; exact h1
      exact h2.comp analyticAt_snd)
    (fun p hp => by
      have hmem : (L.symm : H2ContactPt →L[ℂ] P9Pt) p.2 ∈ Metric.ball (Φ_c y0') r0 := by
        rw [ContinuousLinearEquiv.coe_coe, hLs]
        exact Metric.ball_subset_ball hr_b_le (hball_to_Φy0' p.2 hp.2)
      have h1 : AnalyticAt ℂ
          (h2ContactTrans a0Inv ∘ ⇑(L : P9Pt →L[ℂ] H2ContactPt) ∘ ΦInv_c ∘
            ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt)) p.2 :=
        ((hH2.1 a0Inv).2.2.1 _).comp (((L : P9Pt →L[ℂ] H2ContactPt).analyticAt _).comp
          ((hΦInv _ hmem).comp ((L.symm : H2ContactPt →L[ℂ] P9Pt).analyticAt _)))
      have hEq : PhiInv_sh 0 =
          h2ContactTrans a0Inv ∘ ⇑(L : P9Pt →L[ℂ] H2ContactPt) ∘ ΦInv_c ∘
            ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) := by
        funext z; simp [PhiInv_sh, hL, hLs]
      have h2 : AnalyticAt ℂ (PhiInv_sh 0) p.2 := by rw [hEq]; exact h1
      exact h2.comp analyticAt_snd)
    (fun p hp => by
      have hmem : (L.symm : H2ContactPt →L[ℂ] P9Pt) (h2ContactTrans a0 p.2) ∈ Metric.ball y0' r0 := by
        rw [ContinuousLinearEquiv.coe_coe, hLs]
        exact Metric.ball_subset_ball hr_b_le (hball_to_y0' p.2 hp.2)
      have h0a : AnalyticAt ℂ (⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) p.2 :=
        ((L.symm : H2ContactPt →L[ℂ] P9Pt).analyticAt (h2ContactTrans a0 p.2)).comp
          (f := h2ContactTrans a0) (hT.2.2.1 p.2)
      have h1 : AnalyticAt ℂ
          (c_c ∘ ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) p.2 :=
        (hc _ hmem).comp (f := ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0) h0a
      have hEq : c_sh 0 = c_c ∘ ⇑(L.symm : H2ContactPt →L[ℂ] P9Pt) ∘ h2ContactTrans a0 := by
        funext x; simp [c_sh, hLs]
      have h2 : AnalyticAt ℂ (c_sh 0) p.2 := by rw [hEq]; exact h1
      exact h2.comp analyticAt_snd)
    (by simpa only [c_sh, hTa0, a0, h4c2_h2ToP9_p9ToH2] using hc0)
    (fun _ _ x hx v => by
      have hx' := Metric.ball_subset_ball hr_b_le (hball_to_y0' x hx)
      have hΦa := (hΦ _ hx').differentiableAt.hasFDerivAt
      have hTa := (hT.2.2.1 x).differentiableAt.hasFDerivAt
      have hcomp : HasFDerivAt (Phi_sh 0)
          ((L : P9Pt →L[ℂ] H2ContactPt).comp
            ((fderiv ℂ Φ_c (h2ToP9Pt (h2ContactTrans a0 x))).comp
              ((L.symm : H2ContactPt →L[ℂ] P9Pt).comp
                (fderiv ℂ (h2ContactTrans a0) x)))) x := by
        have hEq : Phi_sh 0 = fun u => L (Φ_c (L.symm (h2ContactTrans a0 u))) := by
          funext u; simp [Phi_sh, hL, hLs]
        rw [hEq]
        have hLs' : HasFDerivAt (fun u => L.symm (h2ContactTrans a0 u))
            ((L.symm : H2ContactPt →L[ℂ] P9Pt).comp (fderiv ℂ (h2ContactTrans a0) x)) x :=
          (L.symm : H2ContactPt →L[ℂ] P9Pt).hasFDerivAt.comp x hTa
        have hΦa' : HasFDerivAt Φ_c (fderiv ℂ Φ_c (h2ToP9Pt (h2ContactTrans a0 x)))
            (L.symm (h2ContactTrans a0 x)) := by
          simpa only [hLs] using hΦa
        have hΦ' : HasFDerivAt (fun u => Φ_c (L.symm (h2ContactTrans a0 u)))
            ((fderiv ℂ Φ_c (h2ToP9Pt (h2ContactTrans a0 x))).comp
              ((L.symm : H2ContactPt →L[ℂ] P9Pt).comp (fderiv ℂ (h2ContactTrans a0) x))) x :=
          hΦa'.comp x hLs'
        exact (L : P9Pt →L[ℂ] H2ContactPt).hasFDerivAt.comp x hΦ'
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Phi_sh, hL, hLs]
      rw [h4c2_h2Alpha_eq_p81, hcont _ hx', ← h4c2_h2Alpha_eq_p81, h4c2_p9ToH2_h2ToP9,
        h4c2_p9ToH2_h2ToP9, hT.2.2.2.1 x v])
    (by
      filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨Set.mem_univ (0 : ℂ), Metric.mem_ball_self hr_sh⟩] with p hp
      simp only [PhiInv_sh, Phi_sh, h4c2_h2ToP9_p9ToH2,
        hsub_l _ (hball_to_y0' p.2 hp.2), h4c2_p9ToH2_h2ToP9, hT_inv_l])
    (by
      filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨Set.mem_univ (0 : ℂ), Metric.mem_ball_self hr_sh⟩] with p hp
      simp only [Phi_sh, PhiInv_sh, hT_inv_r, h4c2_h2ToP9_p9ToH2,
        hsub_r _ (hball_to_Φy0' p.2 hp.2), h4c2_p9ToH2_h2ToP9])
  rcases hS with ⟨Ω', r_s1, r_t1, r_rev1, r_inv1, k_sh, kInv_sh,
    _, h0Ω', _, hr_rev1, hr_rev_le, hr_s1_le, hr_inv1, hr_inv_le, hr_t1_le,
    hmaps_sh, hmaps_inv_sh, hmaps_rev_sh, hk_sh, hkInv_sh, hleft_sh, hright_sh, _, _⟩
  let Φ_sym := f1ContactSymplect Φ_c c_c
  let ΦInv_sym := f1ContactSymplect ΦInv_c (fun z => (c_c (ΦInv_c z))⁻¹)
  let Φ_sh_sym := f1ContactSymplect (fun y => h2ToP9Pt (Phi_sh 0 (p9ToH2Pt y)))
    (fun y => c_sh 0 (p9ToH2Pt y))
  let ΦInv_sh_sym := f1ContactSymplect (fun y => h2ToP9Pt (PhiInv_sh 0 (p9ToH2Pt y)))
    (fun y => (c_sh 0 (PhiInv_sh 0 (p9ToH2Pt y)))⁻¹)
  have hΦ_sh_eq : ∀ q ∈ f1ConicSector, Φ_sh_sym (h2ContactTransPhase a0Inv q) = Φ_sym q := by
    intro q hq
    have h1 := h4c2_h2ContactTransPhase_eq_symplect a0Inv hq
    have hp0 : (h2ContactTransPhase a0Inv q).2 0 = q.2 0 := ((hH2.1 a0Inv).2.2.2.2.1 q).2.2
    have hbase : f1PhaseToContact (h2ContactTransPhase a0Inv q) =
        h2ToP9Pt (h2ContactTrans a0Inv (p9ToH2Pt (f1PhaseToContact q))) := by
      rw [h1]; simp only [f1ContactSymplect, inv_one, one_mul]
      exact h4c2_f1PhaseToContact_contactToPhase _ hq
    simp only [Φ_sh_sym, Φ_sym, f1ContactSymplect, hbase, hp0, Phi_sh, c_sh,
      h4c2_p9ToH2_h2ToP9, hT_inv_r, h4c2_h2ToP9_p9ToH2]
  have hΦInv_sh_direct : ∀ z : F1PhasePt,
      h2ContactTransPhase a0 (ΦInv_sh_sym z) = ΦInv_sym z := by
    intro z
    have hbase : ∀ x : H2ContactPt, ∀ t : ℂ,
        h2ContactTransPhase a0 (f1ContactToPhase (h2ToP9Pt x) t) =
          f1ContactToPhase (h2ToP9Pt (h2ContactTrans a0 x)) t := fun x t => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase, f1ContactToPhase,
          h2ToP9Pt, h2ContactTrans]
      · fin_cases i <;> simp [h2ContactTransPhase, f1ContactToPhase, h2ToP9Pt, h2ContactTrans] <;>
          ring
    simp only [ΦInv_sh_sym, ΦInv_sym, f1ContactSymplect, hbase, PhiInv_sh, c_sh,
      hT_inv_r, h4c2_h2ToP9_p9ToH2]
  have hinv_a0 : h2ContactTrans a0Inv a0 = 0 := by rw [← hTa0, (hT.2.1 0).1]
  obtain ⟨r_t0, hr_t0, hr_t0_maps⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_inv1)).preimage hTinv_cont) a0
    (show h2ContactTrans a0Inv a0 ∈ Metric.ball (0 : H2ContactPt) r_inv1 by
      rw [hinv_a0]; exact Metric.mem_ball_self hr_inv1)
  have hΦInv_y0 : ΦInv_c (Φ_c y0') = y0' := hsub_l y0' (Metric.mem_ball_self hr_b)
  have hΦInv_cont : ContinuousAt ΦInv_c (Φ_c y0') :=
    (hΦInv (Φ_c y0') (Metric.mem_ball_self hr0)).continuousAt
  obtain ⟨r_r0, hr_r0, hr_r0_maps⟩ :=
    Metric.continuousAt_iff.mp hΦInv_cont r_b hr_b
  replace hr_r0_maps : ∀ {z}, dist z (Φ_c y0') < r_r0 → dist (ΦInv_c z) y0' < r_b :=
    fun hz => by simpa only [hΦInv_y0] using hr_r0_maps hz
  let r_rev2 : ℝ := min r_rev1 (min r_r0 r_b)
  have hr_rev2 : 0 < r_rev2 := by positivity
  have hr_rev2_le_rev1 : r_rev2 ≤ r_rev1 := min_le_left _ _
  have hr_rev2_le_rb : r_rev2 ≤ r_b := (min_le_right _ _).trans (min_le_right _ _)
  have hr_rev2_le_r0 : r_rev2 ≤ r0 := hr_rev2_le_rb.trans hr_b_le
  obtain ⟨r_t2, hr_t2, hr_t2_maps⟩ :=
    Metric.continuousAt_iff.mp (hΦ y0' (Metric.mem_ball_self hr0)).continuousAt r_rev2 hr_rev2
  let r_tgt : ℝ := min r_t0 (min r_t2 r_b)
  have hr_tgt : 0 < r_tgt := by positivity
  have hr_tgt_le_rb : r_tgt ≤ r_b := (min_le_right _ _).trans (min_le_right _ _)
  have hr_tgt_le : r_tgt ≤ r0 := hr_tgt_le_rb.trans hr_b_le
  obtain ⟨r_s0, hr_s0, hr_s0_maps⟩ :=
    Metric.continuousAt_iff.mp hΦInv_cont r_tgt hr_tgt
  replace hr_s0_maps : ∀ {z}, dist z (Φ_c y0') < r_s0 → dist (ΦInv_c z) y0' < r_tgt :=
    fun hz => by simpa only [hΦInv_y0] using hr_s0_maps hz
  let r_src_in : ℝ := min r_rev2 r_s0
  have hr_src_in : 0 < r_src_in := lt_min hr_rev2 hr_s0
  have hr_src_in_le : r_src_in ≤ r0 := (min_le_left _ _).trans hr_rev2_le_r0
  let U_tgt : Set F1PhasePt := h2ConicTube a0 r_tgt
  let U_rev_full : Set F1PhasePt := h2ConicTube (p9ToH2Pt (Φ_c y0')) r_rev2
  have hmem_ball_a0 : ∀ q ∈ U_tgt, f1PhaseToContact q ∈ Metric.ball y0' r_tgt := fun q hq => by
    have hsub : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - a0 := by
      rw [← hL, map_sub, hL, hL]
    rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
  have hmem_ball_Φy0' : ∀ z ∈ U_rev_full, f1PhaseToContact z ∈ Metric.ball (Φ_c y0') r_rev2 :=
    fun z hz => by
      have hsub : p9ToH2Pt (f1PhaseToContact z - Φ_c y0') =
          p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (Φ_c y0') := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hz.2
  have hΦ_cont_Utgt : ContinuousOn Φ_sym U_tgt := by
    have hfc : ContinuousOn (fun q => Φ_c (f1PhaseToContact q)) U_tgt :=
      hΦ.continuousOn.comp (h4c2_continuousOn_f1PhaseToContact.mono fun _ h => h.1)
        fun q hq => Metric.ball_subset_ball hr_tgt_le (hmem_ball_a0 q hq)
    have hcc : ContinuousOn (fun q => (c_c (f1PhaseToContact q))⁻¹ * q.2 0) U_tgt :=
      ((hc.continuousOn.comp (h4c2_continuousOn_f1PhaseToContact.mono fun _ h => h.1)
        fun q hq => Metric.ball_subset_ball hr_tgt_le (hmem_ball_a0 q hq)).inv₀ fun q hq =>
        hc_ne _ (Metric.ball_subset_ball hr_tgt_le_rb (hmem_ball_a0 q hq))).mul
        ((continuous_apply 0).comp continuous_snd).continuousOn
    exact h4c2_continuous_f1ContactToPhase.continuousOn.comp (hfc.prodMk hcc) fun _ _ => Set.mem_univ _
  have hΦInv_cont_Urev : ContinuousOn ΦInv_sym U_rev_full := by
    have hfc : ContinuousOn (fun z => ΦInv_c (f1PhaseToContact z)) U_rev_full :=
      hΦInv.continuousOn.comp (h4c2_continuousOn_f1PhaseToContact.mono fun _ h => h.1)
        fun z hz => Metric.ball_subset_ball hr_rev2_le_r0 (hmem_ball_Φy0' z hz)
    have hcc : ContinuousOn (fun z => ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0) U_rev_full := by
      have hEq : (fun z : F1PhasePt => ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0) =
          fun z => c_c (ΦInv_c (f1PhaseToContact z)) * z.2 0 := by
        funext z; rw [inv_inv]
      rw [hEq]
      exact (hc.continuousOn.comp hfc fun z hz =>
        Metric.ball_subset_ball hr_b_le (by
          have hz0 : dist (f1PhaseToContact z) (Φ_c y0') < r_r0 :=
            (hmem_ball_Φy0' z hz).trans_le ((min_le_right _ _).trans (min_le_left _ _))
          exact Metric.mem_ball.mpr (hr_r0_maps hz0))).mul
        ((continuous_apply 0).comp continuous_snd).continuousOn
    exact h4c2_continuous_f1ContactToPhase.continuousOn.comp (hfc.prodMk hcc) fun _ _ => Set.mem_univ _
  let U_src : Set F1PhasePt := U_rev_full ∩ ΦInv_sym ⁻¹' U_tgt
  have hU_tgt_o : IsOpen U_tgt := h4c2_isOpen_h2ConicTube a0 r_tgt
  have hU_tgt_c : f1IsConic U_tgt := h4c2_isConic_h2ConicTube a0 r_tgt
  have hU_src_o : IsOpen U_src :=
    hΦInv_cont_Urev.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) hU_tgt_o
  have hU_src_c : f1IsConic U_src := fun z ⟨hz1, hz2⟩ s hs =>
    ⟨h4c2_isConic_h2ConicTube _ _ z hz1 s hs, by
      change ΦInv_sym (z.1, s • z.2) ∈ U_tgt
      dsimp only [ΦInv_sym]
      rw [h4c2_f1ContactSymplect_smul _ _ z hs]
      exact hU_tgt_c _ hz2 s hs⟩
  have hΦ_inv_left : ∀ q ∈ U_tgt, ΦInv_sym (Φ_sym q) = q := fun q hq => by
    have hq_rb : f1PhaseToContact q ∈ Metric.ball y0' r_b :=
      Metric.ball_subset_ball hr_tgt_le_rb (hmem_ball_a0 q hq)
    have hcq : c_c (f1PhaseToContact q) ≠ 0 := hc_ne _ hq_rb
    have ht_ne : (c_c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcq) hq.1
    dsimp only [ΦInv_sym, Φ_sym, f1ContactSymplect]
    rw [h4c2_f1PhaseToContact_contactToPhase _ ht_ne, hsub_l _ hq_rb, inv_inv]
    have hp0 : (f1ContactToPhase (Φ_c (f1PhaseToContact q)) ((c_c (f1PhaseToContact q))⁻¹ * q.2 0)).2 0 =
        (c_c (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    rw [hp0]
    have hmul : c_c (f1PhaseToContact q) * ((c_c (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
      field_simp [hcq]
    rw [hmul, h4c2_f1ContactToPhase_phaseToContact hq.1]
  have hΦ_inv_right : ∀ z ∈ U_src, Φ_sym (ΦInv_sym z) = z := fun z ⟨hz1, _⟩ => by
    have hz_rb : f1PhaseToContact z ∈ Metric.ball (Φ_c y0') r_b :=
      Metric.ball_subset_ball hr_rev2_le_rb (hmem_ball_Φy0' z hz1)
    have hfz_rb : ΦInv_c (f1PhaseToContact z) ∈ Metric.ball y0' r_b := by
      have hz0 : dist (f1PhaseToContact z) (Φ_c y0') < r_r0 :=
        (hmem_ball_Φy0' z hz1).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact Metric.mem_ball.mpr (hr_r0_maps hz0)
    have hcz : c_c (ΦInv_c (f1PhaseToContact z)) ≠ 0 := hc_ne _ hfz_rb
    have ht_ne : ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0 ≠ 0 := by
      rw [inv_inv]; exact mul_ne_zero hcz hz1.1
    dsimp only [Φ_sym, ΦInv_sym, f1ContactSymplect]
    rw [h4c2_f1PhaseToContact_contactToPhase _ ht_ne, hsub_r _ hz_rb]
    have hp0 : (f1ContactToPhase (ΦInv_c (f1PhaseToContact z))
        (((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0)).2 0 =
        c_c (ΦInv_c (f1PhaseToContact z)) * z.2 0 := by
      change ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0 = _
      rw [inv_inv]
    rw [hp0]
    have hmul : (c_c (ΦInv_c (f1PhaseToContact z)))⁻¹ *
        (c_c (ΦInv_c (f1PhaseToContact z)) * z.2 0) = z.2 0 := by
      field_simp [hcz]
    rw [hmul, h4c2_f1ContactToPhase_phaseToContact hz1.1]
  have hΦ_maps : Set.MapsTo Φ_sym U_tgt U_src := fun q hq => by
    have hq_rb : f1PhaseToContact q ∈ Metric.ball y0' r_b :=
      Metric.ball_subset_ball hr_tgt_le_rb (hmem_ball_a0 q hq)
    have hcq : c_c (f1PhaseToContact q) ≠ 0 := hc_ne _ hq_rb
    have ht_ne : (c_c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcq) hq.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ht_ne
    · simp only [Φ_sym, f1ContactSymplect, h4c2_f1PhaseToContact_contactToPhase _ ht_ne]
      have hsub : p9ToH2Pt (Φ_c (f1PhaseToContact q)) - p9ToH2Pt (Φ_c y0') =
          p9ToH2Pt (Φ_c (f1PhaseToContact q) - Φ_c y0') := by
        rw [← hL (Φ_c (f1PhaseToContact q) - Φ_c y0'), map_sub, hL, hL]
      rw [hsub, h4c2_norm_p9ToH2, ← dist_eq_norm]
      exact hr_t2_maps ((hmem_ball_a0 q hq).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · change ΦInv_sym (Φ_sym q) ∈ U_tgt
      rw [hΦ_inv_left q hq]; exact hq
  have hΦInv_maps : Set.MapsTo ΦInv_sym U_src U_tgt := fun _ hz => hz.2
  have hsrc_in : h2ConicTube (p9ToH2Pt (Φ_c y0')) r_src_in ⊆ U_src := fun z hz => by
    have hz_rev : z ∈ U_rev_full := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have hz_rb : f1PhaseToContact z ∈ Metric.ball (Φ_c y0') r_b :=
      Metric.ball_subset_ball hr_rev2_le_rb (hmem_ball_Φy0' z hz_rev)
    have hfz_rb : ΦInv_c (f1PhaseToContact z) ∈ Metric.ball y0' r_b := by
      have hz0 : dist (f1PhaseToContact z) (Φ_c y0') < r_r0 :=
        (hmem_ball_Φy0' z hz_rev).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact Metric.mem_ball.mpr (hr_r0_maps hz0)
    have hcz : c_c (ΦInv_c (f1PhaseToContact z)) ≠ 0 := hc_ne _ hfz_rb
    have ht_ne : ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0 ≠ 0 := by
      rw [inv_inv]; exact mul_ne_zero hcz hz.1
    refine ⟨hz_rev, ⟨?_, ?_⟩⟩
    · exact ht_ne
    · simp only [ΦInv_sym, f1ContactSymplect, h4c2_f1PhaseToContact_contactToPhase _ ht_ne]
      have hsub : p9ToH2Pt (ΦInv_c (f1PhaseToContact z)) - a0 =
          p9ToH2Pt (ΦInv_c (f1PhaseToContact z) - y0') := by
        rw [← hL (ΦInv_c (f1PhaseToContact z) - y0'), map_sub, hL, hL]
      rw [hsub, h4c2_norm_p9ToH2, ← dist_eq_norm]
      have hzs : dist (f1PhaseToContact z) (Φ_c y0') < r_s0 := by
        have hsub2 : p9ToH2Pt (f1PhaseToContact z - Φ_c y0') =
            p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (Φ_c y0') := by
          rw [← hL, map_sub, hL, hL]
        rw [dist_eq_norm, ← h4c2_norm_p9ToH2, hsub2]
        exact hz.2.trans_le (min_le_right _ _)
      exact hr_s0_maps hzs
  -- Now connect k and kInv to k_sh 0 and kInv_sh 0 via h2ContactTransOpLift
  let k : F1ZSym → F1ZSym := fun P => h2ContactTransOpLift a0Inv (k_sh 0 P)
  let kInv : F1ZSym → F1ZSym := fun Q => kInv_sh 0 (h2ContactTransOpLift a0 Q)
  have hTinv_maps : Set.MapsTo (h2ContactTransPhase a0Inv) U_tgt (h2ConicTube 0 r_inv1) := fun q hq => by
    have h1 := h4c2_h2ContactTransPhase_eq_symplect a0Inv hq.1
    have hp0 : (h2ContactTransPhase a0Inv q).2 0 = q.2 0 := ((hH2.1 a0Inv).2.2.2.2.1 q).2.2
    refine ⟨by change (h2ContactTransPhase a0Inv q).2 0 ≠ 0; rw [hp0]; exact hq.1, ?_⟩
    rw [h1]; simp only [f1ContactSymplect, inv_one, one_mul,
      h4c2_f1PhaseToContact_contactToPhase _ hq.1, h4c2_p9ToH2_h2ToP9, sub_zero]
    have hq_t0 : p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball a0 r_t0 := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hq.2.trans_le (min_le_left _ _)
    simpa [Metric.mem_ball, dist_eq_norm] using hr_t0_maps hq_t0
  have hU_src_sub_rev : U_src ⊆ h2ConicTube (Phi_sh 0 0) r_rev1 := fun z ⟨hz1, _⟩ =>
    ⟨hz1.1, by rw [hPhi_sh0]; exact hz1.2.trans_le hr_rev2_le_rev1⟩
  have hU_src_sub_s1 : U_src ⊆ h2ConicTube (Phi_sh 0 0) r_s1 := fun z hz =>
    ⟨(hU_src_sub_rev hz).1, (hU_src_sub_rev hz).2.trans_le hr_rev_le⟩
  have hTinv_maps_t1 : Set.MapsTo (h2ContactTransPhase a0Inv) U_tgt (h2ConicTube 0 r_t1) := fun q hq =>
    ⟨(hTinv_maps hq).1, (hTinv_maps hq).2.trans_le hr_inv_le⟩
  have hΦ_sh_cont : ContinuousOn Φ_sh_sym (h2ConicTube 0 r_t1) := by
    have hfc : ContinuousOn (fun q => h2ToP9Pt (Phi_sh 0 (p9ToH2Pt (f1PhaseToContact q))))
        (h2ConicTube 0 r_t1) := by
      have h1 : ContinuousOn (fun q => h2ContactTrans a0 (L (f1PhaseToContact q))) (h2ConicTube 0 r_t1) :=
        hT_cont.continuousOn.comp
          (L.continuous.continuousOn.comp (h4c2_continuousOn_f1PhaseToContact.mono fun _ h => h.1)
            fun _ _ => Set.mem_univ _) fun _ _ => Set.mem_univ _
      have h2 : ContinuousOn (fun q => Φ_c (L.symm (h2ContactTrans a0 (L (f1PhaseToContact q)))))
          (h2ConicTube 0 r_t1) :=
        hΦ.continuousOn.comp (L.symm.continuous.continuousOn.comp h1 fun _ _ => Set.mem_univ _)
          fun q hq => by
            rw [hL, hLs]
            exact Metric.ball_subset_ball hr_b_le (hball_to_y0' (p9ToH2Pt (f1PhaseToContact q))
              (by rw [Metric.mem_ball, dist_zero_right]; exact by simpa only [sub_zero] using hq.2.trans_le hr_t1_le))
      simpa only [Phi_sh, hL, hLs, h4c2_h2ToP9_p9ToH2] using h2
    have hcc : ContinuousOn (fun q => (c_sh 0 (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0)
        (h2ConicTube 0 r_t1) := by
      have h1 : ContinuousOn (fun q => c_c (L.symm (h2ContactTrans a0 (L (f1PhaseToContact q)))))
          (h2ConicTube 0 r_t1) :=
        hc.continuousOn.comp (L.symm.continuous.continuousOn.comp
          (hT_cont.continuousOn.comp
            (L.continuous.continuousOn.comp (h4c2_continuousOn_f1PhaseToContact.mono fun _ h => h.1)
              fun _ _ => Set.mem_univ _) fun _ _ => Set.mem_univ _) fun _ _ => Set.mem_univ _)
          fun q hq => by
            rw [hL, hLs]
            exact Metric.ball_subset_ball hr_b_le (hball_to_y0' (p9ToH2Pt (f1PhaseToContact q))
              (by rw [Metric.mem_ball, dist_zero_right]; exact by simpa only [sub_zero] using hq.2.trans_le hr_t1_le))
      have h1' : ContinuousOn (fun q => c_sh 0 (p9ToH2Pt (f1PhaseToContact q))) (h2ConicTube 0 r_t1) := by
        simpa only [c_sh, hL, hLs] using h1
      exact (h1'.inv₀ fun q hq => hc_ne _ (hball_to_y0' _
        (by rw [Metric.mem_ball, dist_zero_right]; exact by simpa only [sub_zero] using hq.2.trans_le hr_t1_le))).mul
        ((continuous_apply 0).comp continuous_snd).continuousOn
    exact h4c2_continuous_f1ContactToPhase.continuousOn.comp (hfc.prodMk hcc) fun _ _ => Set.mem_univ _
  have hT_phase_cont : Continuous (h2ContactTransPhase a0) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · fin_cases i <;> dsimp [h2ContactTransPhase, h2ContactTransBase] <;> fun_prop
    · fin_cases i <;> dsimp [h2ContactTransPhase] <;> fun_prop
  have hT_phase_hom : ∀ (b : H2ContactPt) (q : F1PhasePt) (c : ℂ),
      h2ContactTransPhase b (q.1, c • q.2) =
        ((h2ContactTransPhase b q).1, c • (h2ContactTransPhase b q).2) := fun b q c => by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [h2ContactTransPhase, Pi.smul_apply, smul_eq_mul] <;> ring
  have hk_sheaf : f1IsSheafLocalOpMap U_src U_tgt k Φ_sym := by
    have hcomp := h4c2_f1IsSheafLocalOpMap_comp'
      (h4c2_isOpen_h2ConicTube 0 r_t1) (h4c2_isConic_h2ConicTube 0 r_t1)
      hΦ_sh_cont (fun q _ c hc => h4c2_f1ContactSymplect_smul _ _ q hc)
      hTinv_maps_t1 (hk_sh 0 h0Ω')
      (h4c2_h2ContactTrans_sheafLocal hH2 a0Inv (fun _ h => h.1))
    intro V_src V_tgt hVso hVsc hVss hVto hVtc hVts hmv
    have hmv' : Set.MapsTo (fun q => Φ_sh_sym (h2ContactTransPhase a0Inv q)) V_tgt V_src :=
      fun q hq => by
        change Φ_sh_sym (h2ContactTransPhase a0Inv q) ∈ V_src
        rw [hΦ_sh_eq q (hVts hq).1]; exact hmv hq
    have hL := hcomp V_src V_tgt hVso hVsc (hVss.trans hU_src_sub_s1) hVto hVtc hVts hmv'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by
        rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only
        change P m (Φ_sh_sym (h2ContactTransPhase a0Inv q)).1 (Φ_sh_sym (h2ContactTransPhase a0Inv q)).2 = _
        rw [hΦ_sh_eq q (hVts hq).1]; rfl⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hT_maps_rev : Set.MapsTo ΦInv_sh_sym U_src (h2ConicTube 0 r_t1) :=
    fun z hz => hmaps_inv_sh 0 h0Ω' (hU_src_sub_rev hz)
  have hT_pre_open : IsOpen (h2ContactTransPhase a0 ⁻¹' U_tgt) := hU_tgt_o.preimage hT_phase_cont
  have hT_pre_conic : f1IsConic (h2ContactTransPhase a0 ⁻¹' U_tgt) := fun q hq c hc => by
    change h2ContactTransPhase a0 (q.1, c • q.2) ∈ U_tgt
    rw [hT_phase_hom]; exact hU_tgt_c _ hq c hc
  have hkInv_sheaf : f1IsSheafLocalOpMap U_tgt U_src kInv ΦInv_sym := by
    let D_mid : Set F1PhasePt := h2ConicTube 0 r_t1 ∩ h2ContactTransPhase a0 ⁻¹' U_tgt
    have hD_mid_o : IsOpen D_mid := (h4c2_isOpen_h2ConicTube 0 r_t1).inter hT_pre_open
    have hD_mid_c : f1IsConic D_mid := fun q ⟨h1, h2⟩ c hc =>
      ⟨h4c2_isConic_h2ConicTube 0 r_t1 q h1 c hc, hT_pre_conic q h2 c hc⟩
    have hcomp := h4c2_f1IsSheafLocalOpMap_comp'
      hD_mid_o hD_mid_c hT_phase_cont.continuousOn (fun q _ c _ => hT_phase_hom a0 q c)
      (fun z hz => ⟨hT_maps_rev hz, (by
        change h2ContactTransPhase a0 (ΦInv_sh_sym z) ∈ U_tgt
        rw [hΦInv_sh_direct z]; exact hΦInv_maps hz)⟩)
      (h4c2_h2ContactTrans_sheafLocal hH2 a0 (U := U_tgt) (V := D_mid) (fun _ h => h.1))
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hm =>
        hkInv_sh 0 h0Ω' V1 V2 h1o h1c (h1s.trans Set.inter_subset_left) h2o h2c
          (h2s.trans hU_src_sub_rev) hm)
    intro V_tgt V_src hVto hVtc hVts hVso hVsc hVss hmv
    have hmv' : Set.MapsTo (fun z => h2ContactTransPhase a0 (ΦInv_sh_sym z)) V_src V_tgt :=
      fun z hz => by
        change h2ContactTransPhase a0 (ΦInv_sh_sym z) ∈ V_tgt
        rw [hΦInv_sh_direct z]; exact hmv hz
    have hL := hcomp V_tgt V_src hVto hVtc hVts hVso hVsc hVss hmv'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun z hz => by
        rw [(hL.2.2.2.2.1 m P hP).2 z hz]; dsimp only
        change P m (h2ContactTransPhase a0 (ΦInv_sh_sym z)).1 (h2ContactTransPhase a0 (ΦInv_sh_sym z)).2 = _
        rw [hΦInv_sh_direct z]; rfl⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  -- Two-sided inverses
  have hkkInv : ∀ V, IsOpen V → f1IsConic V → V ⊆ U_tgt →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (k (kInv P)) P := by
    intro V hVo hVc hVs m P hP
    let V0 : Set F1PhasePt := h2ContactTransPhase a0 ⁻¹' V
    have hV0o : IsOpen V0 := hVo.preimage hT_phase_cont
    have hV0c : f1IsConic V0 := fun q hq c hc => by
      change h2ContactTransPhase a0 (q.1, c • q.2) ∈ V; rw [hT_phase_hom]; exact hVc _ hq c hc
    have hV0_inv : V0 ⊆ h2ConicTube 0 r_inv1 := fun q hq => by
      have h1 : h2ContactTransPhase a0Inv (h2ContactTransPhase a0 q) ∈ h2ConicTube 0 r_inv1 :=
        hTinv_maps (hVs hq)
      rwa [(hT.2.2.2.2.1 q).1] at h1
    have hV0_t1 : V0 ⊆ h2ConicTube 0 r_t1 := fun q hq =>
      ⟨(hV0_inv hq).1, (hV0_inv hq).2.trans_le hr_inv_le⟩
    let V_rev : Set F1PhasePt := U_rev_full ∩ ΦInv_sym ⁻¹' V
    have hVro : IsOpen V_rev :=
      hΦInv_cont_Urev.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) hVo
    have hVrc : f1IsConic V_rev := fun z ⟨h1, h2⟩ c hc =>
      ⟨h4c2_isConic_h2ConicTube _ _ z h1 c hc, by
        change ΦInv_sym (z.1, c • z.2) ∈ V; dsimp only [ΦInv_sym]
        rw [h4c2_f1ContactSymplect_smul _ _ z hc]
        exact hVc _ h2 c hc⟩
    have hVrs : V_rev ⊆ h2ConicTube (Phi_sh 0 0) r_rev1 := fun z ⟨h1, _⟩ =>
      ⟨h1.1, by rw [hPhi_sh0]; exact h1.2.trans_le hr_rev2_le_rev1⟩
    have hP0 : f1ZIsAnalytic m V0 (h2ContactTransOpLift a0 P) :=
      ((hH2.1 a0).2.2.2.2.2 V hVo hVc (hVs.trans fun _ h => h.1)).2.2.2.1.2.2.2.2.1 m P hP |>.1
    have hsh := hright_sh 0 h0Ω' V0 V_rev V0 hV0o hV0c hV0_t1 hVro hVrc hVrs hV0o hV0c hV0_inv
      subset_rfl
      (fun z ⟨_, hz2⟩ => by change h2ContactTransPhase a0 (ΦInv_sh_sym z) ∈ V
                            rw [hΦInv_sh_direct z]; exact hz2)
      (fun q hq => by
        have hq' : h2ContactTransPhase a0 q ∈ U_tgt := hVs hq
        have hEq : Φ_sh_sym q = Φ_sym (h2ContactTransPhase a0 q) := by
          have := hΦ_sh_eq (h2ContactTransPhase a0 q) hq'.1
          rwa [(hT.2.2.2.2.1 q).1] at this
        change Φ_sh_sym q ∈ V_rev
        rw [hEq]
        have hm := hΦ_maps hq'
        refine ⟨hm.1, ?_⟩
        change ΦInv_sym (Φ_sym (h2ContactTransPhase a0 q)) ∈ V
        rw [hΦ_inv_left _ hq']; exact hq)
      m (h2ContactTransOpLift a0 P) hP0
    have hT_l := ((hH2.1 a0).2.2.2.2.2 V hVo hVc (hVs.trans fun _ h => h.1)).2.2.2.2.1 m P hP
    intro d q hq
    have hq0 : h2ContactTransPhase a0Inv q ∈ V0 := by
      change h2ContactTransPhase a0 (h2ContactTransPhase a0Inv q) ∈ V
      rw [(hT.2.2.2.2.1 q).2.1]; exact hq
    calc k (kInv P) d q.1 q.2
        = k_sh 0 (kInv_sh 0 (h2ContactTransOpLift a0 P)) d
            (h2ContactTransPhase a0Inv q).1 (h2ContactTransPhase a0Inv q).2 := rfl
      _ = h2ContactTransOpLift a0 P d
            (h2ContactTransPhase a0Inv q).1 (h2ContactTransPhase a0Inv q).2 := hsh d _ hq0
      _ = h2ContactTransOpLift a0Inv (h2ContactTransOpLift a0 P) d q.1 q.2 := rfl
      _ = P d q.1 q.2 := hT_l d q hq
  have hkInvk : ∀ V, IsOpen V → f1IsConic V → V ⊆ U_src →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (kInv (k P)) P := by
    intro V hVo hVc hVs m P hP
    let V_t : Set F1PhasePt := U_tgt ∩ Φ_sym ⁻¹' V
    have hVto : IsOpen V_t := hΦ_cont_Utgt.isOpen_inter_preimage hU_tgt_o hVo
    have hVtc : f1IsConic V_t := fun q ⟨h1, h2⟩ c hc =>
      ⟨hU_tgt_c q h1 c hc, by
        change Φ_sym (q.1, c • q.2) ∈ V; dsimp only [Φ_sym]
        rw [h4c2_f1ContactSymplect_smul _ _ q hc]
        exact hVc _ h2 c hc⟩
    let V0 : Set F1PhasePt := h2ContactTransPhase a0 ⁻¹' V_t
    have hV0o : IsOpen V0 := hVto.preimage hT_phase_cont
    have hV0c : f1IsConic V0 := fun q hq c hc => by
      change h2ContactTransPhase a0 (q.1, c • q.2) ∈ V_t; rw [hT_phase_hom]; exact hVtc _ hq c hc
    have hV0_t1 : V0 ⊆ h2ConicTube 0 r_t1 := fun q hq => by
      have h1 : h2ContactTransPhase a0Inv (h2ContactTransPhase a0 q) ∈ h2ConicTube 0 r_t1 :=
        hTinv_maps_t1 hq.1
      rwa [(hT.2.2.2.2.1 q).1] at h1
    have hkP_an : f1ZIsAnalytic m V0 (k_sh 0 P) :=
      ((hk_sh 0 h0Ω' V V0 hVo hVc (hVs.trans hU_src_sub_s1) hV0o hV0c hV0_t1 fun q hq => by
        have hEq : Φ_sh_sym q = Φ_sym (h2ContactTransPhase a0 q) := by
          have := hΦ_sh_eq (h2ContactTransPhase a0 q) hq.1.1
          rwa [(hT.2.2.2.2.1 q).1] at this
        change Φ_sh_sym q ∈ V
        rw [hEq]; exact hq.2).2.2.2.2.1 m P hP).1
    have hcancel : f1ZEqOn V0 (h2ContactTransOpLift a0 (h2ContactTransOpLift a0Inv (k_sh 0 P)))
        (k_sh 0 P) :=
      ((hH2.1 a0).2.2.2.2.2 V_t hVto hVtc (Set.inter_subset_left.trans fun _ h => h.1)).2.2.2.2.2
        m (k_sh 0 P) hkP_an
    have hcongr := (hkInv_sh 0 h0Ω' V0 V hV0o hV0c hV0_t1 hVo hVc (hVs.trans hU_src_sub_rev)
      fun z hz => by
        refine ⟨by change h2ContactTransPhase a0 (ΦInv_sh_sym z) ∈ U_tgt
                   rw [hΦInv_sh_direct z]; exact hΦInv_maps (hVs hz), ?_⟩
        change Φ_sym (h2ContactTransPhase a0 (ΦInv_sh_sym z)) ∈ V
        rw [hΦInv_sh_direct z, hΦ_inv_right z (hVs hz)]; exact hz).1 _ _ hcancel
    have hsh := hleft_sh 0 h0Ω' V V0 V hVo hVc (hVs.trans hU_src_sub_s1) hV0o hV0c hV0_t1
      hVo hVc (hVs.trans hU_src_sub_rev) subset_rfl
      (fun q hq => by
        have hEq : Φ_sh_sym q = Φ_sym (h2ContactTransPhase a0 q) := by
          have := hΦ_sh_eq (h2ContactTransPhase a0 q) hq.1.1
          rwa [(hT.2.2.2.2.1 q).1] at this
        change Φ_sh_sym q ∈ V
        rw [hEq]; exact hq.2)
      (fun z hz => by
        refine ⟨by change h2ContactTransPhase a0 (ΦInv_sh_sym z) ∈ U_tgt
                   rw [hΦInv_sh_direct z]; exact hΦInv_maps (hVs hz), ?_⟩
        change Φ_sym (h2ContactTransPhase a0 (ΦInv_sh_sym z)) ∈ V
        rw [hΦInv_sh_direct z, hΦ_inv_right z (hVs hz)]; exact hz)
      m P hP
    exact h4c2_f1ZEqOn_trans hcongr hsh
  exact ⟨r_tgt, r_src_in, U_src, k, kInv, hr_tgt, hr_tgt_le, hr_src_in, hr_src_in_le,
    hU_src_o, hU_src_c, fun _ h => h.1.1, hsrc_in,
    fun z ⟨hz1, _⟩ => ⟨hz1.1, hz1.2.trans_le hr_rev2_le_r0⟩,
    hΦ_cont_Utgt, hΦInv_cont_Urev.mono Set.inter_subset_left,
    hΦ_maps, hΦInv_maps, hΦ_inv_left, hΦ_inv_right, hk_sheaf, hkInv_sheaf, hkkInv, hkInvk⟩

/-- Predicate that `Φ : F1PhasePt → F1PhasePt` is locally a Darboux contact symplectomorphism
around every point of `D_tgt ⊆ f1ConicSector` mapping into `D_src`. -/
private def h4c2_IsLocalDarbouxSymplect (D_src D_tgt : Set F1PhasePt)
    (Φ : F1PhasePt → F1PhasePt) : Prop :=
  ∀ q0 ∈ D_tgt,
    let y0' := f1PhaseToContact q0
    ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
      0 < r0 ∧
      AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
      AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
      AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
      c_c y0' ≠ 0 ∧
      (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
        p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
      (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
      (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
      h2ConicTube (p9ToH2Pt y0') r0 ⊆ D_tgt ∧
      h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D_src ∧
      ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q

/-- Universal uniqueness of normalized unitary intertwiners: if `P1, P2` are analytic normalized
unitary order-0 symbols on conic open `D_tgt` inducing the same inner conjugation on a sheaf-local
quantization `φ1` of a local Darboux contact symplectomorphism `Φ`, then `P1 = P2` on `D_tgt`. -/
private lemma h4c2_unitary_intertwiner_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hH2 : T_h_2_contact_factor_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4s : T_h_4a_sheaf_contact_quant_v1)
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {φ1 : F1ZSym → F1ZSym}
    {P1 P2 : F1ZSym}
    (_hDso : IsOpen D_src) (_hDsc : f1IsConic D_src) (_hDss : D_src ⊆ f1ConicSector)
    (_hDto : IsOpen D_tgt) (_hDtc : f1IsConic D_tgt) (hDts : D_tgt ⊆ f1ConicSector)
    (hLoc : h4c2_IsLocalDarbouxSymplect D_src D_tgt Φ)
    (hφ1 : f1IsSheafLocalOpMap D_src D_tgt φ1 Φ)
    (hP1a : f1ZIsAnalytic 0 D_tgt P1) (hP1u : f1FirstUnitClass D_tgt P1)
    (hP1L : f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P1) P1) f1ZOne)
    (hP1R : f1ZEqOn D_tgt (f1ZProd 0 0 P1 (f1ZAdjoint 0 P1)) f1ZOne)
    (hP2a : f1ZIsAnalytic 0 D_tgt P2) (hP2u : f1FirstUnitClass D_tgt P2)
    (hP2L : f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P2) P2) f1ZOne)
    (hAdEq : ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
      Set.MapsTo Φ V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt
          (f1ZProd m 0 (f1ZProd 0 m P1 (φ1 A)) (f1ZAdjoint 0 P1))
          (f1ZProd m 0 (f1ZProd 0 m P2 (φ1 A)) (f1ZAdjoint 0 P2))) :
    f1ZEqOn D_tgt P1 P2 := by
  intro d q0 hq0
  obtain ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hΦ, hΦInv, hc, hc0, hcont, hl, hr, hUt0, hUs0, hΦeq⟩ :=
    hLoc q0 hq0
  obtain ⟨r_tgt, r_src_in, U_src, k, kInv, hr_tgt, hr_tgt_le, _, _, hUso, hUsc, hUss, _, hUs_sub,
    hΦ_cont, hΦInv_cont, hΦ_maps, hΦInv_maps, hΦ_l, hΦ_r, hk, hkInv, hkkInv, hkInvk⟩ :=
    h4c2_quantize_contact_local hH2 hH4s (f1PhaseToContact q0) r0 hr0 Φ_c ΦInv_c c_c
      hΦ hΦInv hc hc0 hcont hl hr
  let U_tgt := h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r_tgt
  have hUto : IsOpen U_tgt := h4c2_isOpen_h2ConicTube _ _
  have hUtc : f1IsConic U_tgt := h4c2_isConic_h2ConicTube _ _
  have hUts : U_tgt ⊆ D_tgt := fun q hq => hUt0 ⟨hq.1, hq.2.trans_le hr_tgt_le⟩
  have hUs_D : U_src ⊆ D_src := hUs_sub.trans hUs0
  have hq0_Utgt : q0 ∈ U_tgt := ⟨hDts hq0, by simp [hr_tgt]⟩
  have hΦeq_t : ∀ q ∈ U_tgt, Φ q = f1ContactSymplect Φ_c c_c q :=
    fun q hq => hΦeq q ⟨hq.1, hq.2.trans_le hr_tgt_le⟩
  have hφ1_loc : f1IsSheafLocalOpMap U_src U_tgt φ1 (f1ContactSymplect Φ_c c_c) := by
    intro V1 V2 h1o h1c h1s h2o h2c h2s hm
    have hm' : Set.MapsTo Φ V2 V1 := fun q hq => by rw [hΦeq_t q (h2s hq)]; exact hm hq
    have hL := hφ1 V1 V2 h1o h1c (h1s.trans hUs_D) h2o h2c (h2s.trans hUts) hm'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by
        rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hΦeq_t q (h2s hq)]⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hGl := hH4s.2 ℂ Set.univ U_src U_tgt
    (fun _ => f1ContactSymplect Φ_c c_c)
    (fun _ => f1ContactSymplect ΦInv_c (fun z => (c_c (ΦInv_c z))⁻¹))
    (fun _ => k) (fun _ => kInv) (fun _ => φ1)
    isOpen_univ hUso hUsc hUss hUto hUtc (fun _ h => h.1)
    (fun _ _ => ⟨hΦ_cont, hΦInv_cont,
      fun q _ c hc => h4c2_f1ContactSymplect_smul _ _ q hc,
      fun z _ c hc => h4c2_f1ContactSymplect_smul _ _ z hc,
      hΦ_maps, hΦInv_maps, hΦ_l, hΦ_r⟩)
    (fun _ _ => hk) (fun _ _ => hkInv) (fun _ _ => hφ1_loc)
    (fun _ _ => hkkInv) (fun _ _ => hkInvk)
    (fun i => h4c2_h2FamilyIsAnalytic_const
      ((hφ1_loc U_src U_tgt hUso hUsc subset_rfl hUto hUtc subset_rfl hΦ_maps).2.2.2.2.1 0 _
        ((hkInv U_tgt U_src hUto hUtc subset_rfl hUso hUsc subset_rfl hΦInv_maps).2.2.2.2.1 0 _
          (h4c2_f1ZCoordY_analytic i hUto hUtc)).1).1)
  rcases hGl with ⟨U1f, hU1_fam, _, hU1_prop⟩
  rcases hU1_prop 0 (Set.mem_univ _) with ⟨hU1_1, hU1_L, hU1_R, hU1_ad, _⟩
  have hU1a : f1ZIsAnalytic 0 U_tgt (U1f 0) :=
    ⟨hU1_fam.1.2.2.2.1 0 (Set.mem_univ _), hUto, hUtc,
      fun r => ⟨fun q hq => ((hU1_fam.1.2.2.2.2 r).1 (0, q) ⟨Set.mem_univ _, hq⟩).comp
        (h4c2_analyticAt_prodMk analyticAt_const analyticAt_id), (hU1_fam.1.2.2.2.2 r).2 0 (Set.mem_univ _)⟩,
      fun K hKc hKU => by
        obtain ⟨M, A, _, _, hbd⟩ := hU1_fam.2 {(0 : ℂ)} K isCompact_singleton
          (Set.singleton_subset_iff.mpr (Set.mem_univ _)) hKc hKU
        exact ⟨M, A, hbd 0 (Set.mem_singleton _)⟩⟩
  have hU1_adja := h4c2_f1ZAdjoint_analytic hF1 hU1a
  have hP1a_t := h4c2_f1ZIsAnalytic_mono hUto hUtc hUts hP1a
  have hP2a_t := h4c2_f1ZIsAnalytic_mono hUto hUtc hUts hP2a
  have hP1_adja := h4c2_f1ZAdjoint_analytic hF1 hP1a_t
  have hP1u_t : f1FirstUnitClass U_tgt P1 := ⟨hP1a_t.1, fun q hq => hP1u.2 q (hUts hq)⟩
  have hP2u_t : f1FirstUnitClass U_tgt P2 := ⟨hP2a_t.1, fun q hq => hP2u.2 q (hUts hq)⟩
  have hP1L_t := h4c2_f1ZEqOn_mono hUts hP1L
  have hP1R_t := h4c2_f1ZEqOn_mono hUts hP1R
  have hP2L_t := h4c2_f1ZEqOn_mono hUts hP2L
  let Q1 := f1ZProd 0 0 P1 (U1f 0)
  let Q2 := f1ZProd 0 0 P2 (U1f 0)
  have hQ1a : f1ZIsAnalytic 0 U_tgt Q1 := h4c2_f1ZProd_analytic hF1 hP1a_t hU1a
  have hQ2a : f1ZIsAnalytic 0 U_tgt Q2 := h4c2_f1ZProd_analytic hF1 hP2a_t hU1a
  have hQ1u : f1FirstUnitClass U_tgt Q1 := h4c2_f1ZProd_firstUnit hP1u_t hU1_1
  have hQ2u : f1FirstUnitClass U_tgt Q2 := h4c2_f1ZProd_firstUnit hP2u_t hU1_1
  have hQ_unitL : ∀ (P : F1ZSym), f1ZIsAnalytic 0 U_tgt P →
      f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne →
      f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 P (U1f 0))) (f1ZProd 0 0 P (U1f 0)))
        f1ZOne := fun P hPa hPL => by
    have hPadj := h4c2_f1ZAdjoint_analytic hF1 hPa
    have hPU := h4c2_f1ZProd_analytic hF1 hPa hU1a
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZAdjoint_prod hF1 hPa hU1a) (h4c2_f1ZEqOn_refl _ _)) ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hU1_adja hPadj hPU) ?_
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
        (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hPadj hPa hU1a))) ?_
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hPL (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hU1a))) hU1_L
  have hQ1R : f1ZEqOn U_tgt (f1ZProd 0 0 Q1 (f1ZAdjoint 0 Q1)) f1ZOne := by
    have h1 := h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ Q1)
      (h4c2_f1ZAdjoint_prod hF1 hP1a_t hU1a)
    refine h4c2_f1ZEqOn_trans h1 ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hP1a_t hU1a
      (h4c2_f1ZProd_analytic hF1 hU1_adja hP1_adja)) ?_
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ P1)
        (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hU1a hU1_adja hP1_adja))) ?_
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ P1)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hU1_R (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hP1_adja))) hP1R_t
  have hAd_conj : ∀ (P : F1ZSym), f1ZIsAnalytic 0 U_tgt P →
      ∀ (m : ℤ) (B : F1ZSym), f1ZIsAnalytic m U_tgt B →
        f1ZEqOn U_tgt
          (f1ZProd m 0 (f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m (U1f 0) B) (f1ZAdjoint 0 (U1f 0))))
            (f1ZAdjoint 0 P))
          (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P (U1f 0)) B)
            (f1ZAdjoint 0 (f1ZProd 0 0 P (U1f 0)))) := fun P hPa m B hBa => by
    have hPadj := h4c2_f1ZAdjoint_analytic hF1 hPa
    have hUB := h4c2_f1ZProd_analytic hF1 hU1a hBa
    have hPU := h4c2_f1ZProd_analytic hF1 hPa hU1a
    have hPUB2 := h4c2_f1ZProd_analytic hF1 hPU hBa
    have hstep1 : f1ZEqOn U_tgt
        (f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m (U1f 0) B) (f1ZAdjoint 0 (U1f 0))))
        (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P (U1f 0)) B) (f1ZAdjoint 0 (U1f 0))) := by
      have ha1 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hPa hUB hU1_adja)
      have ha2 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hPa hU1a hBa)
      exact h4c2_f1ZEqOn_trans
        (by simpa only [zero_add, add_zero] using ha1)
        (h4c2_f1ZProd_congr hUto m 0 (by simpa only [zero_add] using ha2) (h4c2_f1ZEqOn_refl _ _))
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto m 0 hstep1 (h4c2_f1ZEqOn_refl _ _)) ?_
    have ha3 := h4c2_f1ZProd_assoc hF1 hPUB2 hU1_adja hPadj
    refine h4c2_f1ZEqOn_trans (by simpa only [zero_add, add_zero] using ha3) ?_
    exact h4c2_f1ZProd_congr hUto m 0 (h4c2_f1ZEqOn_refl _ _)
      (h4c2_f1ZEqOn_symm (h4c2_f1ZAdjoint_prod hF1 hPa hU1a))
  have hQ_ad_y : ∀ i : Fin 3,
      f1ZEqOn U_tgt
        (f1ZProd 0 0 (f1ZProd 0 0 Q1 (f1ZCoordY i)) (f1ZAdjoint 0 Q1))
        (f1ZProd 0 0 (f1ZProd 0 0 Q2 (f1ZCoordY i)) (f1ZAdjoint 0 Q2)) := fun i => by
    let Ai := kInv (f1ZCoordY i)
    have hYi := h4c2_f1ZCoordY_analytic i hUto hUtc
    have hAia : f1ZIsAnalytic 0 U_src Ai :=
      ((hkInv U_tgt U_src hUto hUtc subset_rfl hUso hUsc subset_rfl hΦInv_maps).2.2.2.2.1 0 _ hYi).1
    have hkAi : f1ZEqOn U_tgt (k Ai) (f1ZCoordY i) := hkkInv U_tgt hUto hUtc subset_rfl 0 _ hYi
    have hφ1Ai : f1ZEqOn U_tgt (φ1 Ai)
        (f1ZProd 0 0 (f1ZProd 0 0 (U1f 0) (f1ZCoordY i)) (f1ZAdjoint 0 (U1f 0))) := by
      have h1 := hU1_ad U_src U_tgt hUso hUsc subset_rfl hUto hUtc subset_rfl hΦ_maps 0 Ai hAia
      refine h4c2_f1ZEqOn_trans h1 ?_
      exact h4c2_f1ZProd_congr hUto 0 0
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hkAi) (h4c2_f1ZEqOn_refl _ _)
    have h1 : f1ZEqOn U_tgt
        (f1ZProd 0 0 (f1ZProd 0 0 P1 (φ1 Ai)) (f1ZAdjoint 0 P1))
        (f1ZProd 0 0 (f1ZProd 0 0 Q1 (f1ZCoordY i)) (f1ZAdjoint 0 Q1)) :=
      h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0
          (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hφ1Ai) (h4c2_f1ZEqOn_refl _ _))
        (hAd_conj P1 hP1a_t 0 (f1ZCoordY i) hYi)
    have h2 : f1ZEqOn U_tgt
        (f1ZProd 0 0 (f1ZProd 0 0 P2 (φ1 Ai)) (f1ZAdjoint 0 P2))
        (f1ZProd 0 0 (f1ZProd 0 0 Q2 (f1ZCoordY i)) (f1ZAdjoint 0 Q2)) :=
      h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0
          (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hφ1Ai) (h4c2_f1ZEqOn_refl _ _))
        (hAd_conj P2 hP2a_t 0 (f1ZCoordY i) hYi)
    have hmid := hAdEq U_src U_tgt hUso hUsc hUs_D hUto hUtc hUts
      (fun q hq => by rw [hΦeq_t q hq]; exact hΦ_maps hq) 0 Ai hAia
    exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm h1) (h4c2_f1ZEqOn_trans hmid h2)
  let Q := f1ZProd 0 0 (f1ZAdjoint 0 Q1) Q2
  have hQ1adj := h4c2_f1ZAdjoint_analytic hF1 hQ1a
  have hQ2adj := h4c2_f1ZAdjoint_analytic hF1 hQ2a
  have hQa : f1ZIsAnalytic 0 U_tgt Q := h4c2_f1ZProd_analytic hF1 hQ1adj hQ2a
  have hQu : f1FirstUnitClass U_tgt Q :=
    h4c2_f1ZProd_firstUnit (h4c2_f1ZAdjoint_firstUnit hF1 hQ1a hQ1u) hQ2u
  have hQ1L : f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 Q1) Q1) f1ZOne := hQ_unitL P1 hP1a_t hP1L_t
  have hQ2L : f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 Q2) Q2) f1ZOne := hQ_unitL P2 hP2a_t hP2L_t
  have hComm : ∀ i : Fin 3, f1ZEqOn U_tgt (f1ZComm 0 0 Q (f1ZCoordY i)) f1ZZero := fun i => by
    have hYi := h4c2_f1ZCoordY_analytic i hUto hUtc
    have hQ1Y := h4c2_f1ZProd_analytic hF1 hQ1a hYi
    have hQ2Y := h4c2_f1ZProd_analytic hF1 hQ2a hYi
    have hAd1 := h4c2_f1ZProd_analytic hF1 hQ1Y hQ1adj
    have hAd2 := h4c2_f1ZProd_analytic hF1 hQ2Y hQ2adj
    -- Multiply Q1 * y_i * Q1^* = Q2 * y_i * Q2^* on left by Q1^* and on right by Q2:
    have hmul := h4c2_f1ZProd_congr hUto 0 0
      (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ (f1ZAdjoint 0 Q1)) (hQ_ad_y i))
      (h4c2_f1ZEqOn_refl _ Q2)
    have hlhs : f1ZEqOn U_tgt
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Q1) (f1ZProd 0 0 (f1ZProd 0 0 Q1 (f1ZCoordY i)) (f1ZAdjoint 0 Q1))) Q2)
        (f1ZProd 0 0 (f1ZCoordY i) Q) := by
      have ha : f1ZEqOn U_tgt
          (f1ZProd 0 0 (f1ZAdjoint 0 Q1) (f1ZProd 0 0 (f1ZProd 0 0 Q1 (f1ZCoordY i)) (f1ZAdjoint 0 Q1)))
          (f1ZProd 0 0 (f1ZCoordY i) (f1ZAdjoint 0 Q1)) := by
        refine h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hQ1adj hQ1Y hQ1adj)) ?_
        refine h4c2_f1ZProd_congr hUto 0 0 ?_ (h4c2_f1ZEqOn_refl _ _)
        exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hQ1adj hQ1a hYi))
          (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hQ1L (h4c2_f1ZEqOn_refl _ _))
            (h4c2_f1ZProd_one_left hF1 hYi))
      exact h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 ha (h4c2_f1ZEqOn_refl _ _))
        (h4c2_f1ZProd_assoc hF1 hYi hQ1adj hQ2a)
    have hrhs : f1ZEqOn U_tgt
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Q1) (f1ZProd 0 0 (f1ZProd 0 0 Q2 (f1ZCoordY i)) (f1ZAdjoint 0 Q2))) Q2)
        (f1ZProd 0 0 Q (f1ZCoordY i)) := by
      have ha : f1ZEqOn U_tgt
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Q1) (f1ZProd 0 0 (f1ZProd 0 0 Q2 (f1ZCoordY i)) (f1ZAdjoint 0 Q2))) Q2)
          (f1ZProd 0 0 (f1ZAdjoint 0 Q1) (f1ZProd 0 0 (f1ZProd 0 0 Q2 (f1ZCoordY i)) (f1ZProd 0 0 (f1ZAdjoint 0 Q2) Q2))) :=
        h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hQ1adj hAd2 hQ2a)
          (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
            (h4c2_f1ZProd_assoc hF1 hQ2Y hQ2adj hQ2a))
      refine h4c2_f1ZEqOn_trans ha ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
          (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hQ2L)
            (h4c2_f1ZProd_one_right hF1 hQ2Y))) ?_
      exact h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hQ1adj hQ2a hYi)
    have hEq := h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm hrhs)
      (h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm hmul) hlhs)
    intro k q hq
    simp only [f1ZComm, f1ZSub, f1ZZero, hEq k q hq, sub_self]
  have hQ_one : f1ZEqOn U_tgt Q f1ZOne :=
    hH4a.1.2.1.2 U_tgt Q (h4c2_f1ZIsAnalytic_to_formal hQa) hQu hComm
  have hQ12 : f1ZEqOn U_tgt Q1 Q2 := by
    have h1 := h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ Q1) hQ_one
    have h2 : f1ZEqOn U_tgt (f1ZProd 0 0 Q1 Q) Q2 :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hQ1a hQ1adj hQ2a))
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hQ1R (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hQ2a))
    exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_one_right hF1 hQ1a))
      (h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm h1) h2)
  have hP12 : f1ZEqOn U_tgt P1 P2 := by
    have h1 := h4c2_f1ZProd_congr hUto 0 0 hQ12 (h4c2_f1ZEqOn_refl _ (f1ZAdjoint 0 (U1f 0)))
    have hl : f1ZEqOn U_tgt (f1ZProd 0 0 Q1 (f1ZAdjoint 0 (U1f 0))) P1 :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hP1a_t hU1a hU1_adja)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hU1_R)
          (h4c2_f1ZProd_one_right hF1 hP1a_t))
    have hr' : f1ZEqOn U_tgt (f1ZProd 0 0 Q2 (f1ZAdjoint 0 (U1f 0))) P2 :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hP2a_t hU1a hU1_adja)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hU1_R)
          (h4c2_f1ZProd_one_right hF1 hP2a_t))
    exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm hl) (h4c2_f1ZEqOn_trans h1 hr')
  exact hP12 d q0 hq0_Utgt

/-- Universal existence and gluing of a normalized unitary intertwiner `P` on conic open `D_tgt`
between any two sheaf-local quantizations `φ1, φ2` of the same local Darboux contact
symplectomorphism `Φ : D_tgt → D_src`. -/
private lemma h4c2_exists_unique_unitary_intertwiner
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hH2 : T_h_2_contact_factor_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4s : T_h_4a_sheaf_contact_quant_v1)
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym}
    (hDso : IsOpen D_src) (hDsc : f1IsConic D_src) (hDss : D_src ⊆ f1ConicSector)
    (hDto : IsOpen D_tgt) (hDtc : f1IsConic D_tgt) (hDts : D_tgt ⊆ f1ConicSector)
    (hLoc : h4c2_IsLocalDarbouxSymplect D_src D_tgt Φ)
    (hφ1 : f1IsSheafLocalOpMap D_src D_tgt φ1 Φ)
    (hφ2 : f1IsSheafLocalOpMap D_src D_tgt φ2 Φ) :
    ∃ P : F1ZSym,
      f1ZIsAnalytic 0 D_tgt P ∧
      f1FirstUnitClass D_tgt P ∧
      f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
      f1ZEqOn D_tgt (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (φ2 A)
            (f1ZProd m 0 (f1ZProd 0 m P (φ1 A)) (f1ZAdjoint 0 P))) := by
  have hloc_ex : ∀ q0 : D_tgt, ∃ (V_t : Set F1PhasePt) (P_loc : F1ZSym),
      IsOpen V_t ∧ f1IsConic V_t ∧ q0.1 ∈ V_t ∧ V_t ⊆ D_tgt ∧
      f1ZIsAnalytic 0 V_t P_loc ∧ f1FirstUnitClass V_t P_loc ∧
      f1ZEqOn V_t (f1ZProd 0 0 (f1ZAdjoint 0 P_loc) P_loc) f1ZOne ∧
      f1ZEqOn V_t (f1ZProd 0 0 P_loc (f1ZAdjoint 0 P_loc)) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ V_t →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (φ2 A)
            (f1ZProd m 0 (f1ZProd 0 m P_loc (φ1 A)) (f1ZAdjoint 0 P_loc))) := by
    intro ⟨q0, hq0⟩
    obtain ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hΦ, hΦInv, hc, hc0, hcont, hl, hr, hUt0, hUs0, hΦeq⟩ :=
      hLoc q0 hq0
    obtain ⟨r_tgt, _, U_src, k, kInv, hr_tgt, hr_tgt_le, _, _, hUso, hUsc, hUss, _, hUs_sub,
      hΦ_cont, hΦInv_cont, hΦ_maps, hΦInv_maps, hΦ_l, hΦ_r, hk, hkInv, hkkInv, hkInvk⟩ :=
      h4c2_quantize_contact_local hH2 hH4s (f1PhaseToContact q0) r0 hr0 Φ_c ΦInv_c c_c
        hΦ hΦInv hc hc0 hcont hl hr
    let U_tgt := h2ConicTube (p9ToH2Pt (f1PhaseToContact q0)) r_tgt
    have hUto : IsOpen U_tgt := h4c2_isOpen_h2ConicTube _ _
    have hUtc : f1IsConic U_tgt := h4c2_isConic_h2ConicTube _ _
    have hUts : U_tgt ⊆ D_tgt := fun q hq => hUt0 ⟨hq.1, hq.2.trans_le hr_tgt_le⟩
    have hUs_D : U_src ⊆ D_src := hUs_sub.trans hUs0
    have hq0_Utgt : q0 ∈ U_tgt := ⟨hDts hq0, by simp [hr_tgt]⟩
    have hΦeq_t : ∀ q ∈ U_tgt, Φ q = f1ContactSymplect Φ_c c_c q :=
      fun q hq => hΦeq q ⟨hq.1, hq.2.trans_le hr_tgt_le⟩
    have mk_loc : ∀ psi : F1ZSym → F1ZSym, f1IsSheafLocalOpMap D_src D_tgt psi Φ →
        f1IsSheafLocalOpMap U_src U_tgt psi (f1ContactSymplect Φ_c c_c) := fun psi hpsi => by
      intro V1 V2 h1o h1c h1s h2o h2c h2s hm
      have hm' : Set.MapsTo Φ V2 V1 := fun q hq => by rw [hΦeq_t q (h2s hq)]; exact hm hq
      have hL := hpsi V1 V2 h1o h1c (h1s.trans hUs_D) h2o h2c (h2s.trans hUts) hm'
      refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
        fun q hq => by
          rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hΦeq_t q (h2s hq)]⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    have get_U : ∀ psi : F1ZSym → F1ZSym, f1IsSheafLocalOpMap D_src D_tgt psi Φ →
        ∃ U : F1ZSym, f1ZIsAnalytic 0 U_tgt U ∧ f1FirstUnitClass U_tgt U ∧
          f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 U) U) f1ZOne ∧
          f1ZEqOn U_tgt (f1ZProd 0 0 U (f1ZAdjoint 0 U)) f1ZOne ∧
          (∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_src →
            IsOpen V2 → f1IsConic V2 → V2 ⊆ U_tgt → Set.MapsTo Φ V2 V1 →
            ∀ m A, f1ZIsAnalytic m V1 A →
              f1ZEqOn V2 (psi A) (f1ZProd m 0 (f1ZProd 0 m U (k A)) (f1ZAdjoint 0 U))) := fun psi hpsi => by
      have hpsi_loc := mk_loc psi hpsi
      have hG := hH4s.2 ℂ Set.univ U_src U_tgt
        (fun _ => f1ContactSymplect Φ_c c_c)
        (fun _ => f1ContactSymplect ΦInv_c (fun z => (c_c (ΦInv_c z))⁻¹))
        (fun _ => k) (fun _ => kInv) (fun _ => psi)
        isOpen_univ hUso hUsc hUss hUto hUtc (fun _ h => h.1)
        (fun _ _ => ⟨hΦ_cont, hΦInv_cont,
          fun q _ c hc => h4c2_f1ContactSymplect_smul _ _ q hc,
          fun z _ c hc => h4c2_f1ContactSymplect_smul _ _ z hc,
          hΦ_maps, hΦInv_maps, hΦ_l, hΦ_r⟩)
        (fun _ _ => hk) (fun _ _ => hkInv) (fun _ _ => hpsi_loc)
        (fun _ _ => hkkInv) (fun _ _ => hkInvk)
        (fun i => h4c2_h2FamilyIsAnalytic_const
          ((hpsi_loc U_src U_tgt hUso hUsc subset_rfl hUto hUtc subset_rfl hΦ_maps).2.2.2.2.1 0 _
            ((hkInv U_tgt U_src hUto hUtc subset_rfl hUso hUsc subset_rfl hΦInv_maps).2.2.2.2.1 0 _
              (h4c2_f1ZCoordY_analytic i hUto hUtc)).1).1)
      rcases hG with ⟨Uf, hUfam, _, hUprop⟩
      rcases hUprop 0 (Set.mem_univ _) with ⟨hU1, hUL, hUR, hUad, _⟩
      have hUa : f1ZIsAnalytic 0 U_tgt (Uf 0) :=
        ⟨hUfam.1.2.2.2.1 0 (Set.mem_univ _), hUto, hUtc,
          fun r => ⟨fun q hq => ((hUfam.1.2.2.2.2 r).1 (0, q) ⟨Set.mem_univ _, hq⟩).comp
            (h4c2_analyticAt_prodMk analyticAt_const analyticAt_id), (hUfam.1.2.2.2.2 r).2 0 (Set.mem_univ _)⟩,
          fun K hKc hKU => by
            obtain ⟨M, A, _, _, hbd⟩ := hUfam.2 {(0 : ℂ)} K isCompact_singleton
              (Set.singleton_subset_iff.mpr (Set.mem_univ _)) hKc hKU
            exact ⟨M, A, hbd 0 (Set.mem_singleton _)⟩⟩
      exact ⟨Uf 0, hUa, hU1, hUL, hUR, fun V1 V2 h1o h1c h1s h2o h2c h2s hm m A hA =>
        hUad V1 V2 h1o h1c h1s h2o h2c h2s
          (fun q hq => by rw [← hΦeq_t q (h2s hq)]; exact hm hq) m A hA⟩
    obtain ⟨U1, hU1a, hU1_1, hU1_L, hU1_R, hU1_ad⟩ := get_U φ1 hφ1
    obtain ⟨U2, hU2a, hU2_1, hU2_L, hU2_R, hU2_ad⟩ := get_U φ2 hφ2
    let P_loc := f1ZProd 0 0 U2 (f1ZAdjoint 0 U1)
    have hU1_adja := h4c2_f1ZAdjoint_analytic hF1 hU1a
    have hU2_adja := h4c2_f1ZAdjoint_analytic hF1 hU2a
    have hPa : f1ZIsAnalytic 0 U_tgt P_loc := h4c2_f1ZProd_analytic hF1 hU2a hU1_adja
    have hPu : f1FirstUnitClass U_tgt P_loc :=
      h4c2_f1ZProd_firstUnit hU2_1 (h4c2_f1ZAdjoint_firstUnit hF1 hU1a hU1_1)
    have hPadj : f1ZEqOn U_tgt (f1ZAdjoint 0 P_loc) (f1ZProd 0 0 U1 (f1ZAdjoint 0 U2)) :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZAdjoint_prod hF1 hU2a hU1_adja)
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZAdjoint_invol hF1 hU1a) (h4c2_f1ZEqOn_refl _ _))
    have hPL : f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P_loc) P_loc) f1ZOne := by
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 hPadj (h4c2_f1ZEqOn_refl _ _)) ?_
      refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hU1a hU2_adja hPa) ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
          (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hU2_adja hU2a hU1_adja))) ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
          (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hU2_L (h4c2_f1ZEqOn_refl _ _))
            (h4c2_f1ZProd_one_left hF1 hU1_adja))) hU1_R
    have hPR : f1ZEqOn U_tgt (f1ZProd 0 0 P_loc (f1ZAdjoint 0 P_loc)) f1ZOne := by
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _) hPadj) ?_
      refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hU2a hU1_adja
        (h4c2_f1ZProd_analytic hF1 hU1a hU2_adja)) ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
          (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hU1_adja hU1a hU2_adja))) ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hUto 0 0 (h4c2_f1ZEqOn_refl _ _)
          (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUto 0 0 hU1_L (h4c2_f1ZEqOn_refl _ _))
            (h4c2_f1ZProd_one_left hF1 hU2_adja))) hU2_R
    refine ⟨U_tgt, P_loc, hUto, hUtc, hq0_Utgt, hUts, hPa, hPu, hPL, hPR, ?_⟩
    intro V_src V_tgt hVso hVsc hVss hVto hVtc hVts hm m A hA
    let V1 := V_src ∩ U_src
    have hV1o : IsOpen V1 := hVso.inter hUso
    have hV1c : f1IsConic V1 := fun q ⟨h1, h2⟩ c hc => ⟨hVsc q h1 c hc, hUsc q h2 c hc⟩
    have hm1 : Set.MapsTo Φ V_tgt V1 := fun q hq =>
      ⟨hm hq, by rw [hΦeq_t q (hVts hq)]; exact hΦ_maps (hVts hq)⟩
    have hA1 : f1ZIsAnalytic m V1 A := h4c2_f1ZIsAnalytic_mono hV1o hV1c Set.inter_subset_left hA
    have hkA : f1ZIsAnalytic m V_tgt (k A) :=
      ((hk V1 V_tgt hV1o hV1c Set.inter_subset_right hVto hVtc hVts
        (fun q hq => by rw [← hΦeq_t q (hVts hq)]; exact hm1 hq)).2.2.2.2.1 m A hA1).1
    have h1 := hU1_ad V1 V_tgt hV1o hV1c Set.inter_subset_right hVto hVtc hVts hm1 m A hA1
    have h2 := hU2_ad V1 V_tgt hV1o hV1c Set.inter_subset_right hVto hVtc hVts hm1 m A hA1
    have hU1a_v := h4c2_f1ZIsAnalytic_mono hVto hVtc hVts hU1a
    have hU2a_v := h4c2_f1ZIsAnalytic_mono hVto hVtc hVts hU2a
    have hU1_adja_v := h4c2_f1ZAdjoint_analytic hF1 hU1a_v
    have hU2_adja_v := h4c2_f1ZAdjoint_analytic hF1 hU2a_v
    have hPa_v := h4c2_f1ZIsAnalytic_mono hVto hVtc hVts hPa
    have hU1_L_v := h4c2_f1ZEqOn_mono hVts hU1_L
    have hU1_R_v := h4c2_f1ZEqOn_mono hVts hU1_R
    have hPadj_v := h4c2_f1ZEqOn_mono hVts hPadj
    -- Compute P_loc * (U1 * k A * U1^*) * P_loc^* = U2 * k A * U2^*
    have hleft_step : f1ZEqOn V_tgt
        (f1ZProd 0 m P_loc (f1ZProd m 0 (f1ZProd 0 m U1 (k A)) (f1ZAdjoint 0 U1)))
        (f1ZProd m 0 (f1ZProd 0 m U2 (k A)) (f1ZAdjoint 0 U1)) := by
      have hU1k := h4c2_f1ZProd_analytic hF1 hU1a_v hkA
      have ha1 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hPa_v hU1k hU1_adja_v)
      have ha2 := h4c2_f1ZProd_assoc hF1 hU2a_v hU1_adja_v hU1k
      have ha3 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hU1_adja_v hU1a_v hkA)
      refine h4c2_f1ZEqOn_trans (by simpa only [zero_add, add_zero] using ha1) ?_
      refine h4c2_f1ZProd_congr hVto m 0 ?_ (h4c2_f1ZEqOn_refl _ _)
      refine h4c2_f1ZEqOn_trans (by simpa only [zero_add] using ha2) ?_
      refine h4c2_f1ZProd_congr hVto 0 m (h4c2_f1ZEqOn_refl _ U2) ?_
      refine h4c2_f1ZEqOn_trans (by simpa only [zero_add] using ha3) ?_
      exact h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hVto 0 m hU1_L_v (h4c2_f1ZEqOn_refl _ _))
        (h4c2_f1ZProd_one_left hF1 hkA)
    have hright_step : f1ZEqOn V_tgt
        (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m U2 (k A)) (f1ZAdjoint 0 U1)) (f1ZAdjoint 0 P_loc))
        (f1ZProd m 0 (f1ZProd 0 m U2 (k A)) (f1ZAdjoint 0 U2)) := by
      have hU2k := h4c2_f1ZProd_analytic hF1 hU2a_v hkA
      have hb1 := h4c2_f1ZProd_assoc hF1 hU2k hU1_adja_v (h4c2_f1ZProd_analytic hF1 hU1a_v hU2_adja_v)
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hVto m 0 (h4c2_f1ZEqOn_refl _ _) hPadj_v) ?_
      refine h4c2_f1ZEqOn_trans (by simpa only [zero_add, add_zero] using hb1) ?_
      refine h4c2_f1ZProd_congr hVto m 0 (h4c2_f1ZEqOn_refl _ _) ?_
      refine h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hU1_adja_v hU1a_v hU2_adja_v)) ?_
      exact h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hVto 0 0 hU1_L_v (h4c2_f1ZEqOn_refl _ _))
        (h4c2_f1ZProd_one_left hF1 hU2_adja_v)
    refine h4c2_f1ZEqOn_trans h2 (h4c2_f1ZEqOn_symm ?_)
    refine h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hVto m 0 (h4c2_f1ZProd_congr hVto 0 m (h4c2_f1ZEqOn_refl _ _) h1)
        (h4c2_f1ZEqOn_refl _ _)) ?_
    exact h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hVto m 0 hleft_step (h4c2_f1ZEqOn_refl _ _)) hright_step
  choose Vt Ploc hVto hVtc hq0Vt hVts hPa hPu hPL hPR hPad using hloc_ex
  -- Glue P pointwise from Ploc
  have hoverlap : ∀ (q1 q2 : D_tgt), f1ZEqOn (Vt q1 ∩ Vt q2) (Ploc q1) (Ploc q2) := by
    intro q1 q2
    let W := Vt q1 ∩ Vt q2
    have hWo : IsOpen W := (hVto q1).inter (hVto q2)
    have hWc : f1IsConic W := fun q ⟨h1, h2⟩ c hc => ⟨hVtc q1 q h1 c hc, hVtc q2 q h2 c hc⟩
    have hWs : W ⊆ D_tgt := Set.inter_subset_left.trans (hVts q1)
    have hLocW : h4c2_IsLocalDarbouxSymplect D_src W Φ := by
      intro q hq
      obtain ⟨r0, Φ_c, ΦInv_c, c_c, hr0, hΦ, hΦInv, hc, hc0, hcont, hl, hr, hUt0, hUs0, hΦeq⟩ :=
        hLoc q (hWs hq)
      obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
      obtain ⟨r1, hr1, hr1_sub⟩ : ∃ r1 > 0, r1 ≤ r0 ∧
          h2ConicTube (p9ToH2Pt (f1PhaseToContact q)) r1 ⊆ W := by
        have hq' : f1ContactToPhase (f1PhaseToContact q) (q.2 0) ∈ W := by
          rw [h4c2_f1ContactToPhase_phaseToContact (hDts (hWs hq))]; exact hq
        obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp
          (hWo.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
          (f1PhaseToContact q) hq'
        refine ⟨min r0 ε, lt_min hr0 hε, min_le_left _ _, fun z hz => ?_⟩
        have hzb : f1PhaseToContact z ∈ Metric.ball (f1PhaseToContact q) ε := by
          have hsub : p9ToH2Pt (f1PhaseToContact z - f1PhaseToContact q) =
              p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (f1PhaseToContact q) := by
            rw [← hL, map_sub, hL, hL]
          rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]
          exact hz.2.trans_le (min_le_right _ _)
        have hmem : f1ContactToPhase (f1PhaseToContact z) (q.2 0) ∈ W := hεW hzb
        have hq0 : q.2 0 ≠ 0 := hDts (hWs hq)
        have hsc : (q.2 0)⁻¹ * z.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hq0) hz.1
        have hmem2 := hWc _ hmem ((q.2 0)⁻¹ * z.2 0) hsc
        rw [h4c2_f1ContactToPhase_smul] at hmem2
        have hmul : (q.2 0)⁻¹ * z.2 0 * q.2 0 = z.2 0 := by field_simp [hq0]
        rw [hmul, h4c2_f1ContactToPhase_phaseToContact hz.1] at hmem2
        exact hmem2
      refine ⟨r1, Φ_c, ΦInv_c, c_c, hr1, hΦ.mono (Metric.ball_subset_ball hr1_sub.1),
        hΦInv.mono (Metric.ball_subset_ball hr1_sub.1), hc.mono (Metric.ball_subset_ball hr1_sub.1),
        hc0, fun y hy => hcont y (Metric.ball_subset_ball hr1_sub.1 hy), hl, hr, hr1_sub.2,
        fun z hz => hUs0 ⟨hz.1, hz.2.trans_le hr1_sub.1⟩,
        fun z hz => hΦeq z ⟨hz.1, hz.2.trans_le hr1_sub.1⟩⟩
    exact h4c2_unitary_intertwiner_eq hF1 hH2 hH4a hH4s hDso hDsc hDss hWo hWc (hWs.trans hDts)
      hLocW (fun V1 V2 h1o h1c h1s h2o h2c h2s hm => hφ1 V1 V2 h1o h1c h1s h2o h2c (h2s.trans hWs) hm)
      (h4c2_f1ZIsAnalytic_mono hWo hWc Set.inter_subset_left (hPa q1))
      ⟨(h4c2_f1ZIsAnalytic_mono hWo hWc Set.inter_subset_left (hPa q1)).1,
        fun q hq => (hPu q1).2 q hq.1⟩
      (h4c2_f1ZEqOn_mono Set.inter_subset_left (hPL q1))
      (h4c2_f1ZEqOn_mono Set.inter_subset_left (hPR q1))
      (h4c2_f1ZIsAnalytic_mono hWo hWc Set.inter_subset_right (hPa q2))
      ⟨(h4c2_f1ZIsAnalytic_mono hWo hWc Set.inter_subset_right (hPa q2)).1,
        fun q hq => (hPu q2).2 q hq.2⟩
      (h4c2_f1ZEqOn_mono Set.inter_subset_right (hPL q2))
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hm m A hA =>
        h4c2_f1ZEqOn_trans
          (h4c2_f1ZEqOn_symm (hPad q1 V1 V2 h1o h1c h1s h2o h2c (h2s.trans Set.inter_subset_left) hm m A hA))
          (hPad q2 V1 V2 h1o h1c h1s h2o h2c (h2s.trans Set.inter_subset_right) hm m A hA))
  let P : F1ZSym := fun d y p =>
    if h : (y, p) ∈ D_tgt then Ploc ⟨(y, p), h⟩ d y p else 0
  have hP_loc_eq : ∀ q0 : D_tgt, f1ZEqOn (Vt q0) P (Ploc q0) := fun q0 d q hq => by
    have hqD : q ∈ D_tgt := hVts q0 hq
    simp only [P, hqD, ↓reduceDIte]
    exact hoverlap ⟨q, hqD⟩ q0 d q ⟨hq0Vt ⟨q, hqD⟩, hq⟩
  have hPa_all : f1ZIsAnalytic 0 D_tgt P :=
    h4c2_f1ZIsAnalytic_local hDto hDtc fun q hq =>
      ⟨Vt ⟨q, hq⟩, hVto ⟨q, hq⟩, hVtc ⟨q, hq⟩, hq0Vt ⟨q, hq⟩, hVts ⟨q, hq⟩,
        h4c2_f1ZIsAnalytic_congr (hPa ⟨q, hq⟩) (h4c2_f1ZEqOn_symm (hP_loc_eq ⟨q, hq⟩))⟩
  have hPu_all : f1FirstUnitClass D_tgt P :=
    ⟨hPa_all.1, fun q hq => by
      rw [hP_loc_eq ⟨q, hq⟩ 0 q (hq0Vt ⟨q, hq⟩)]; exact (hPu ⟨q, hq⟩).2 q (hq0Vt ⟨q, hq⟩)⟩
  have hPL_all : f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne := fun d q hq => by
    have h1 := h4c2_f1ZProd_congr (hVto ⟨q, hq⟩) 0 0
      (h4c2_f1ZAdjoint_congr (hVto ⟨q, hq⟩) (hVtc ⟨q, hq⟩) 0 (hP_loc_eq ⟨q, hq⟩))
      (hP_loc_eq ⟨q, hq⟩)
    exact (h1 d q (hq0Vt ⟨q, hq⟩)).trans (hPL ⟨q, hq⟩ d q (hq0Vt ⟨q, hq⟩))
  have hPR_all : f1ZEqOn D_tgt (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne := fun d q hq => by
    have h1 := h4c2_f1ZProd_congr (hVto ⟨q, hq⟩) 0 0
      (hP_loc_eq ⟨q, hq⟩)
      (h4c2_f1ZAdjoint_congr (hVto ⟨q, hq⟩) (hVtc ⟨q, hq⟩) 0 (hP_loc_eq ⟨q, hq⟩))
    exact (h1 d q (hq0Vt ⟨q, hq⟩)).trans (hPR ⟨q, hq⟩ d q (hq0Vt ⟨q, hq⟩))
  refine ⟨P, hPa_all, hPu_all, hPL_all, hPR_all, ?_⟩
  intro V_src V_tgt hVso hVsc hVss hVto' hVtc' hVts' hm m A hA d q hq
  have hqD : q ∈ D_tgt := hVts' hq
  let W := V_tgt ∩ Vt ⟨q, hqD⟩
  have hWo : IsOpen W := hVto'.inter (hVto ⟨q, hqD⟩)
  have hWc : f1IsConic W := fun z ⟨h1, h2⟩ c hc => ⟨hVtc' z h1 c hc, hVtc ⟨q, hqD⟩ z h2 c hc⟩
  have hqW : q ∈ W := ⟨hq, hq0Vt ⟨q, hqD⟩⟩
  have h1 := hPad ⟨q, hqD⟩ V_src W hVso hVsc hVss hWo hWc Set.inter_subset_right
    (fun z hz => hm hz.1) m A hA
  have hP_W : f1ZEqOn W P (Ploc ⟨q, hqD⟩) := h4c2_f1ZEqOn_mono Set.inter_subset_right (hP_loc_eq ⟨q, hqD⟩)
  have h2 := h4c2_f1ZProd_congr hWo m 0
    (h4c2_f1ZProd_congr hWo 0 m hP_W (h4c2_f1ZEqOn_refl W (φ1 A)))
    (h4c2_f1ZAdjoint_congr hWo hWc 0 hP_W)
  exact (h1 d q hqW).trans (h2 d q hqW).symm


/-- Injectivity of the complex differential of any analytic Darboux contact map on `P9Pt`. -/
private lemma h4c2_contact_fderiv_injective {U : Set P9Pt} {y0 : P9Pt}
    {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hUo : IsOpen U) (hy0 : y0 ∈ U)
    (hΦ : AnalyticOnNhd ℂ Φ U) (hc : AnalyticOnNhd ℂ c U) (hc0 : c y0 ≠ 0)
    (hcont : ∀ y ∈ U, ∀ w : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y w) = c y * p81ContactForm y w) :
    Function.Injective (fderiv ℂ Φ y0) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hαw : p81ContactForm y0 w = 0 := by
    have h1 := hcont y0 hy0 w
    rw [hw] at h1
    simp only [p81ContactForm, Pi.zero_apply, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc0
  have hsymp : ∀ u : P9Pt, p81ContactForm y0 u = 0 →
      (w 2 * u 1 - u 2 * w 1) + (w 3 * u 4 - u 3 * w 4) = 0 := by
    intro u hαu
    let compΦ : Fin 5 → P9Pt → ℂ := fun k y => Φ y k
    have hcomp_an : ∀ k : Fin 5, AnalyticAt ℂ (compΦ k) y0 := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).analyticAt (Φ y0)).comp (hΦ y0 hy0)
    have hcomp_cd : ∀ k : Fin 5, ContDiffAt ℂ 2 (compΦ k) y0 := fun k =>
      (hcomp_an k).contDiffAt
    have hcomp_symm : ∀ k : Fin 5,
        fderiv ℂ (fderiv ℂ (compΦ k)) y0 w u = fderiv ℂ (fderiv ℂ (compΦ k)) y0 u w := fun k =>
      (hcomp_cd k).isSymmSndFDerivAt (by simp) w u
    have hcomp_fd : ∀ k : Fin 5, ∀ y ∈ U, ∀ v : P9Pt,
        fderiv ℂ (compΦ k) y v = fderiv ℂ Φ y v k := fun k y hy v => by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) k).hasFDerivAt).comp y
        (hΦ y hy).differentiableAt.hasFDerivAt
      have h2 := h1.fderiv
      exact congrFun (congrArg DFunLike.coe h2) v
    have hfd_apply : ∀ (k : Fin 5) (v1 v2 : P9Pt),
        HasFDerivAt (fun y => fderiv ℂ (compΦ k) y v1)
          ((ContinuousLinearMap.apply ℂ ℂ v1).comp (fderiv ℂ (fderiv ℂ (compΦ k)) y0)) y0 :=
      fun k v1 _ =>
        (ContinuousLinearMap.apply ℂ ℂ v1).hasFDerivAt.comp y0
          (((hcomp_an k).fderiv).differentiableAt.hasFDerivAt)
    have hL_deriv : ∀ v1 v2 : P9Pt,
        fderiv ℂ (fun y => p81ContactForm (Φ y) (fderiv ℂ Φ y v1)) y0 v2 =
          fderiv ℂ (fderiv ℂ (compΦ 0)) y0 v2 v1 +
          fderiv ℂ Φ y0 v2 2 * fderiv ℂ Φ y0 v1 1 +
          Φ y0 2 * fderiv ℂ (fderiv ℂ (compΦ 1)) y0 v2 v1 +
          fderiv ℂ Φ y0 v2 3 * fderiv ℂ Φ y0 v1 4 +
          Φ y0 3 * fderiv ℂ (fderiv ℂ (compΦ 4)) y0 v2 v1 := by
      intro v1 v2
      have hEq : (fun y => p81ContactForm (Φ y) (fderiv ℂ Φ y v1)) =ᶠ[𝓝 y0]
          (fun y => fderiv ℂ (compΦ 0) y v1 +
            compΦ 2 y * fderiv ℂ (compΦ 1) y v1 +
            compΦ 3 y * fderiv ℂ (compΦ 4) y v1) := by
        filter_upwards [hUo.mem_nhds hy0] with y hy
        simp only [p81ContactForm, hcomp_fd _ y hy v1, compΦ]
      rw [hEq.fderiv_eq]
      have hd0 := hfd_apply 0 v1 v2
      have hd1 : HasFDerivAt (fun y => compΦ 2 y * fderiv ℂ (compΦ 1) y v1) _ y0 :=
        ((hcomp_an 2).differentiableAt.hasFDerivAt).mul (hfd_apply 1 v1 v2)
      have hd2 : HasFDerivAt (fun y => compΦ 3 y * fderiv ℂ (compΦ 4) y v1) _ y0 :=
        ((hcomp_an 3).differentiableAt.hasFDerivAt).mul (hfd_apply 4 v1 v2)
      have hall : HasFDerivAt (fun y => fderiv ℂ (compΦ 0) y v1 +
          compΦ 2 y * fderiv ℂ (compΦ 1) y v1 +
          compΦ 3 y * fderiv ℂ (compΦ 4) y v1) _ y0 := (hd0.add hd1).add hd2
      rw [hall.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, smul_eq_mul, hcomp_fd _ y0 hy0, compΦ]
      ring
    have hR_deriv : ∀ v1 v2 : P9Pt,
        fderiv ℂ (fun y => c y * p81ContactForm y v1) y0 v2 =
          fderiv ℂ c y0 v2 * p81ContactForm y0 v1 +
          c y0 * (v2 2 * v1 1 + v2 3 * v1 4) := by
      intro v1 v2
      have hα_lin : HasFDerivAt (fun y : P9Pt => p81ContactForm y v1)
          (v1 1 • ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) +
            v1 4 • ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)) y0 := by
        have hEq : (fun y : P9Pt => p81ContactForm y v1) =
            (fun y : P9Pt => v1 0 + (v1 1 * y 2 + v1 4 * y 3)) := by
          funext y; simp [p81ContactForm]; ring
        rw [hEq]
        have h1 : HasFDerivAt (fun y : P9Pt => v1 1 * y 2)
            (v1 1 • ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)) y0 :=
          ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).hasFDerivAt (x := y0)).const_mul (v1 1)
        have h2 : HasFDerivAt (fun y : P9Pt => v1 4 * y 3)
            (v1 4 • ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)) y0 :=
          ((ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)).hasFDerivAt (x := y0)).const_mul (v1 4)
        have h12 : HasFDerivAt (fun y : P9Pt => v1 1 * y 2 + v1 4 * y 3)
            (v1 1 • ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) +
              v1 4 • ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)) y0 := h1.add h2
        have h012 : HasFDerivAt (fun y : P9Pt => v1 0 + (v1 1 * y 2 + v1 4 * y 3))
            (0 + (v1 1 • ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5) +
              v1 4 • ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5))) y0 :=
          (hasFDerivAt_const (v1 0) y0).add h12
        simpa only [zero_add] using h012
      have hprod : HasFDerivAt (fun y : P9Pt => c y * p81ContactForm y v1) _ y0 :=
        (hc y0 hy0).differentiableAt.hasFDerivAt.mul hα_lin
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have heq_wu : fderiv ℂ (fun y => p81ContactForm (Φ y) (fderiv ℂ Φ y u)) y0 w =
        fderiv ℂ (fun y => c y * p81ContactForm y u) y0 w :=
      congrFun (congrArg DFunLike.coe (Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hUo.mem_nhds hy0) fun y hy => hcont y hy u))) w
    have heq_uw : fderiv ℂ (fun y => p81ContactForm (Φ y) (fderiv ℂ Φ y w)) y0 u =
        fderiv ℂ (fun y => c y * p81ContactForm y w) y0 u :=
      congrFun (congrArg DFunLike.coe (Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hUo.mem_nhds hy0) fun y hy => hcont y hy w))) u
    rw [hL_deriv u w, hR_deriv u w, hαu, mul_zero, zero_add] at heq_wu
    rw [hL_deriv w u, hR_deriv w u, hαw, mul_zero, zero_add] at heq_uw
    have hdiff := congrArg₂ (· - ·) heq_wu heq_uw
    simp only [hw, Pi.zero_apply, zero_mul, mul_zero, hcomp_symm 0, hcomp_symm 1, hcomp_symm 4] at hdiff
    have hzero : c y0 * ((w 2 * u 1 - u 2 * w 1) + (w 3 * u 4 - u 3 * w 4)) = 0 := by
      linear_combination -hdiff
    exact (mul_eq_zero.mp hzero).resolve_left hc0
  have hw2 : w 2 = 0 := by
    have h := hsymp ![-y0 2, 1, 0, 0, 0] (by simp [p81ContactForm])
    simpa using h
  have hw1 : w 1 = 0 := by
    have h := hsymp ![0, 0, 1, 0, 0] (by simp [p81ContactForm])
    simpa using h
  have hw3 : w 3 = 0 := by
    have h := hsymp ![-y0 3, 0, 0, 0, 1] (by simp [p81ContactForm])
    simpa using h
  have hw4 : w 4 = 0 := by
    have h := hsymp ![0, 0, 0, 1, 0] (by simp [p81ContactForm])
    simpa using h
  have hw0 : w 0 = 0 := by
    simp [p81ContactForm, hw1, hw4] at hαw; exact hαw
  funext k; fin_cases k <;> assumption

/-- Local analytic inverse of any analytic Darboux contact map on `P9Pt`. -/
private lemma h4c2_contact_local_inv {U : Set P9Pt} {y0 : P9Pt}
    {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hUo : IsOpen U) (hy0 : y0 ∈ U)
    (hΦ : AnalyticOnNhd ℂ Φ U) (hc : AnalyticOnNhd ℂ c U) (hc0 : c y0 ≠ 0)
    (hcont : ∀ y ∈ U, ∀ w : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y w) = c y * p81ContactForm y w) :
    ∃ (r0 : ℝ) (ΦInv : P9Pt → P9Pt), 0 < r0 ∧
      Metric.ball y0 r0 ⊆ U ∧
      AnalyticOnNhd ℂ ΦInv (Metric.ball (Φ y0) r0) ∧
      (∀ᶠ y in 𝓝 y0, ΦInv (Φ y) = y) ∧
      (∀ᶠ z in 𝓝 (Φ y0), Φ (ΦInv z) = z) := by
  have hinj := h4c2_contact_fderiv_injective hUo hy0 hΦ hc hc0 hcont
  let L := fderiv ℂ Φ y0
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hinj
  let e : P9Pt ≃L[ℂ] P9Pt :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he_eq : (e : P9Pt →L[ℂ] P9Pt) = L :=
    ContinuousLinearMap.ext fun v =>
      congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
        (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩)) v
  have hstrict : HasStrictFDerivAt Φ (e : P9Pt →L[ℂ] P9Pt) y0 := by
    rw [he_eq]; exact (hΦ y0 hy0).hasStrictFDerivAt
  let chart := hstrict.toOpenPartialHomeomorph (f' := e) Φ
  have hy0_src : y0 ∈ chart.source := hstrict.mem_toOpenPartialHomeomorph_source (f' := e)
  have hΦy0_tgt : Φ y0 ∈ chart.target := chart.map_source hy0_src
  have hInv_an : AnalyticAt ℂ chart.symm (Φ y0) := by
    have h := chart.analyticAt_symm' (i := e) hy0_src (hΦ y0 hy0) he_eq.symm
    exact h
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.isOpen_iff.mp hUo y0 hy0
  obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp hInv_an.eventually_analyticAt
  refine ⟨min r1 r2, chart.symm, lt_min hr1 hr2,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub,
    fun z hz => hr2_sub (Metric.ball_subset_ball (min_le_right _ _) hz), ?_, ?_⟩
  · filter_upwards [chart.open_source.mem_nhds hy0_src] with y hy
    exact chart.left_inv hy
  · filter_upwards [chart.open_target.mem_nhds hΦy0_tgt] with z hz
    exact chart.right_inv hz


/-! ### Main Theorem -/

theorem S_h_4c2a_local_quant_and_unitary_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hH2 : T_h_2_contact_factor_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4s : T_h_4a_sheaf_contact_quant_v1) :
    T_h_4c2a_local_quant_and_unitary_v1 := by
  refine ⟨⟨fun _ _ _ _ _ _ hU hf => h4c2_diffOn_to_analyticOnNhd hU hf,
      fun _ _ _ _ _ _ _ hU hf => h4c2_diffOn_pi_to_analyticOnNhd hU hf,
      fun _ _ hf hg hgl => h4c2_p1_holo_oneform_zero hf hg hgl⟩,
    ⟨fun _ _ _ hP => h4c2_f1ZConj_analytic hP,
      fun _ _ hU => h4c2_f1ZConj_firstUnit hU,
      fun _ _ _ _ _ hP hQ => h4c2_f1ZConj_prod hP hQ,
      fun _ _ _ hP => h4c2_f1ZConj_adjoint hP,
      fun _ _ _ _ hpsi => h4c2_f1IsSheafLocalOpMap_conj hpsi⟩,
    fun _ _ _ _ hUo hy0 hΦ hc hc0 hcont =>
      h4c2_contact_local_inv hUo hy0 hΦ hc hc0 hcont,
    fun y0 r0 Φ_c ΦInv_c c_c hr0 hΦ hΦInv hc hc0 hcont hl hr =>
      h4c2_quantize_contact_local hH2 hH4s y0 r0 hr0 Φ_c ΦInv_c c_c hΦ hΦInv hc hc0 hcont hl hr,
    fun _ _ _ _ _ _ hDso hDsc hDss hDto hDtc hDts hLoc hpsi1 hP1a hP1u hP1L hP1R hP2a hP2u hP2L hAdEq =>
      h4c2_unitary_intertwiner_eq hF1 hH2 hH4a hH4s hDso hDsc hDss hDto hDtc hDts
        hLoc hpsi1 hP1a hP1u hP1L hP1R hP2a hP2u hP2L hAdEq,
    fun _ _ _ _ _ hDso hDsc hDss hDto hDtc hDts hLoc hpsi1 hpsi2 =>
      h4c2_exists_unique_unitary_intertwiner hF1 hH2 hH4a hH4s hDso hDsc hDss hDto hDtc hDts
        hLoc hpsi1 hpsi2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
