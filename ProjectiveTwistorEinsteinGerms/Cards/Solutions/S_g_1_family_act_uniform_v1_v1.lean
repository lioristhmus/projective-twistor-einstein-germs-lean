module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

private def sg1DirD {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℂ f x v

private def sg1DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)

private def sg1DirT : G1ModPt := (0, 1)

private def sg1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)

private def sg1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private theorem sg1ModDq_eq (i : Fin 2) : g1ModDq i = sg1DirD (sg1DirQ i) := rfl

private theorem sg1ModDt_eq : g1ModDt = sg1DirD sg1DirT := rfl

private theorem sg1ClosedBall_prod {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (x : E) (y : F) (r : ℝ) :
    Metric.closedBall (x, y) r = Metric.closedBall x r ×ˢ Metric.closedBall y r := by
  ext ⟨a, b⟩
  simp [Metric.mem_closedBall, Prod.dist_eq]

private theorem sg1Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h1
  have hpos : 1 ≤ Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
  calc a.factorial * b.factorial
      = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ Nat.choose (a + b) a * (a.factorial * b.factorial) :=
        Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by rw [← mul_assoc]; exact h1

private theorem sg1DirD_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sg1DirD v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem sg1DirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (sg1DirD v f) U :=
  fun x hx => sg1DirD_analyticAt v (hf x hx)

private theorem sg1DirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((sg1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sg1DirD_analyticOnNhd v ih

private theorem sg1DirD_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (sg1DirD v f) (sg1DirD v g) U := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hU.mem_nhds hx) hfg
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem sg1DirD_iter_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((sg1DirD v)^[n] f) ((sg1DirD v)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg1DirD_congr v hU ih hx

private theorem sg1DirD_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    sg1DirD v (sg1DirD w f) x = sg1DirD w (sg1DirD v f) x := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 x, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : E) : sg1DirD a (sg1DirD b f) x = fderiv ℂ (fderiv ℂ f) x a b := by
    unfold sg1DirD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private theorem sg1DirD_iter_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : E) (m n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((sg1DirD v)^[m] ((sg1DirD w)^[n] f)) ((sg1DirD w)^[n] ((sg1DirD v)^[m] f)) U := by
  have h1 : ∀ k : ℕ, ∀ g : E → ℂ, AnalyticOnNhd ℂ g U →
      Set.EqOn (sg1DirD v ((sg1DirD w)^[k] g)) ((sg1DirD w)^[k] (sg1DirD v g)) U := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [sg1DirD_comm v w (sg1DirD_iter_analyticOnNhd w k hg x hx)]
      exact sg1DirD_congr w hU (ih g hg) hx
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1DirD_congr v hU ih hx]
    exact h1 n _ (sg1DirD_iter_analyticOnNhd v m hf) hx

private theorem sg1DirD_iter_eq_iteratedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ x ∈ U, (sg1DirD v)^[n] f x = iteratedDeriv n (fun z : ℂ => f (x + z • v)) 0 := by
  induction n generalizing f with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : deriv (fun z : ℂ => f (x + z • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => sg1DirD v f (x + z • v) := by
      have hcont : ContinuousAt (fun z : ℂ => x + z • v) (0 : ℂ) :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hx0 : x + (0 : ℂ) • v = x := by simp
      have hmem : (fun z : ℂ => x + z • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.preimage_mem_nhds (by rw [hx0]; exact hU.mem_nhds hx)
      filter_upwards [hmem] with z hz
      have hL : HasDerivAt (fun w : ℂ => x + w • v) v z := by
        let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) z :=
          ((M.hasFDerivAt (x := z)).const_add x).hasDerivAt
        have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact ((hf _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    exact ih (sg1DirD_analyticOnNhd v hf) x hx

private theorem sg1Cauchy_1D {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (x + z • v)‖ ≤ M) :
    ‖(sg1DirD v)^[n] f x‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hx : x ∈ U := by
    have := hsub 0 (Metric.mem_closedBall_self hr.le)
    simpa using this
  rw [sg1DirD_iter_eq_iteratedDeriv v n hU hf x hx]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => x + w • v) v z := by
      let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) z :=
        ((M.hasFDerivAt (x := z)).const_add x).hasDerivAt
      have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

private theorem sg1CompactThick {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (Kt : Set E), 0 < δ ∧ IsCompact Kt ∧ Kt ⊆ U ∧
      ∀ x ∈ K, Metric.closedBall x δ ⊆ Kt := by
  by_cases hKe : K.Nonempty
  · have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ U := by
      intro x
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
      exact ⟨ε / 2, half_pos hε, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hεU⟩
    choose r hrpos hrsub using hrad
    have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrpos ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
      (fun _ => Metric.isOpen_ball) hcov
    have hsne : s.Nonempty := by
      obtain ⟨x0, hx0⟩ := hKe
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hs hx0)
      exact ⟨i, hi⟩
    let δ : ℝ := (s.inf' hsne r) / 2
    have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hsne).mpr fun i _ => hrpos i)
    let Kt : Set E := (fun p : E × E => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E) δ)
    refine ⟨δ, Kt, hδ, ?_, ?_, ?_⟩
    · exact (hK.prod (isCompact_closedBall 0 δ)).image continuous_add
    · rintro y ⟨⟨x, h⟩, ⟨hx, hh⟩, rfl⟩
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
      have hδi : δ ≤ r i / 2 := div_le_div_of_nonneg_right (Finset.inf'_le r hi) (by norm_num)
      have hh' : ‖h‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
      have hdist : dist (x + h) i.1 < 2 * r i := by
        calc dist (x + h) i.1 ≤ dist (x + h) x + dist x i.1 := dist_triangle _ _ _
          _ = ‖h‖ + dist x i.1 := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ + r i := add_lt_add_of_le_of_lt hh' (Metric.mem_ball.mp hxi)
          _ ≤ 2 * r i := by linarith [hrpos i]
      exact hrsub i (Metric.mem_ball.mpr hdist)
    · intro x hx y hy
      refine ⟨(x, y - x), ⟨hx, ?_⟩, add_sub_cancel x y⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  · rw [Set.not_nonempty_iff_eq_empty] at hKe
    refine ⟨1, ∅, zero_lt_one, isCompact_empty, Set.empty_subset U, ?_⟩
    intro x hx
    rw [hKe] at hx
    exact False.elim hx

private theorem sg1IsOpen_g1ConeDom {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private theorem sg1IsOpen_g1Tube {V : Set G1Q} (hV : IsOpen V) (rZ rTheta : ℝ) :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hbase : Continuous g1BaseQ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hV.preimage hbase
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_Iio.preimage (((continuous_apply 0).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt :=
      (((continuous_apply 1).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} := by
    rw [isOpen_iff_mem_nhds]
    intro pt hpt
    have hcont : ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt :=
      (((continuous_apply 2).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hpt.1).norm
    exact Filter.inter_mem (h1.mem_nhds hpt.1) (hcont.preimage_mem_nhds (Iio_mem_nhds hpt.2))
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | g1BaseQ pt ∈ V}) ∩
      ({pt : F1PhasePt | ‖pt.1 0‖ < rZ} ∩
       ({pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
        {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt
    constructor
    · rintro ⟨h1', h2', h3', h4', h5'⟩
      exact ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨h1', h4'⟩, ⟨h1', h5'⟩⟩⟩⟩
    · rintro ⟨⟨h1', h2'⟩, ⟨h3', ⟨⟨_, h4'⟩, ⟨_, h5'⟩⟩⟩⟩
      exact ⟨h1', h2', h3', h4', h5'⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem sg1Embed_mem_g1Tube {V : Set G1Q} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) {q : G1Q} (hq : q ∈ V) :
    (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have hbase : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; fin_cases i <;> rfl
  rwa [hbase]

private theorem sg1Cauchy_Mod3D {W : Set G1ModPt} (hW : IsOpen W) {f : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) {qt : G1ModPt} {ρ M : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ ⊆ W)
    (hb : ∀ w ∈ Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ, ‖f w‖ ≤ M)
    (b0 b1 a : ℕ) :
    ‖g1ModIterQ ![b0, b1] (g1ModIterT a f) qt‖ ≤
      M * ((b0.factorial : ℝ) * (b1.factorial : ℝ) * (a.factorial : ℝ)) /
        ρ ^ (b0 + b1 + a) := by
  have hmemQ : ∀ (q : G1Q), ‖q 0 - qt.1 0‖ ≤ ρ → ‖q 1 - qt.1 1‖ ≤ ρ →
      q ∈ Metric.closedBall qt.1 ρ := by
    intro q h0 h1
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hρ.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  let S0 : Set G1ModPt := {w | w.1 ∈ Metric.closedBall qt.1 ρ ∧ w.2 = qt.2}
  let S1 : Set G1ModPt := {w | w.1 0 = qt.1 0 ∧ ‖w.1 1 - qt.1 1‖ ≤ ρ ∧ w.2 = qt.2}
  have hT : ∀ w ∈ S0, ‖g1ModIterT a f w‖ ≤ M * (a.factorial : ℝ) / ρ ^ a := by
    intro w hw
    refine sg1Cauchy_1D sg1DirT a hW hf hρ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hmem : w + z • sg1DirT ∈ Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ := by
        refine ⟨by simpa [sg1DirT] using hw.1, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [sg1DirT, hw.2] using hz'
      exact hsub hmem
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hmem : w + z • sg1DirT ∈ Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ := by
        refine ⟨by simpa [sg1DirT] using hw.1, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [sg1DirT, hw.2] using hz'
      exact hb _ hmem
  have hQ0 : ∀ w ∈ S1, ‖(g1ModDq 0)^[b0] (g1ModIterT a f) w‖ ≤
      (M * (a.factorial : ℝ) / ρ ^ a) * (b0.factorial : ℝ) / ρ ^ b0 := by
    intro w hw
    refine sg1Cauchy_1D (sg1DirQ 0) b0 hW (sg1DirD_iter_analyticOnNhd sg1DirT a hf) hρ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirQ 0 ∈ S0 := by
        refine ⟨hmemQ _ ?_ ?_, by simpa [sg1DirQ] using hw.2.2⟩
        · simp [sg1DirQ, hw.1, hz']
        · simp [sg1DirQ, hw.2.1]
      exact hsub ⟨hw0.1, by rw [hw0.2]; exact Metric.mem_closedBall_self hρ.le⟩
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirQ 0 ∈ S0 := by
        refine ⟨hmemQ _ ?_ ?_, by simpa [sg1DirQ] using hw.2.2⟩
        · simp [sg1DirQ, hw.1, hz']
        · simp [sg1DirQ, hw.2.1]
      exact hT _ hw0
  have hQ1 : ‖g1ModIterQ ![b0, b1] (g1ModIterT a f) qt‖ ≤
      ((M * (a.factorial : ℝ) / ρ ^ a) * (b0.factorial : ℝ) / ρ ^ b0) *
        (b1.factorial : ℝ) / ρ ^ b1 := by
    refine sg1Cauchy_1D (sg1DirQ 1) b1 hW
      (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (sg1DirD_iter_analyticOnNhd sg1DirT a hf)) hρ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : qt + z • sg1DirQ 1 ∈ S1 :=
        ⟨by simp [sg1DirQ], by simp [sg1DirQ, hz'], by simp [sg1DirQ]⟩
      exact hsub ⟨hmemQ _ (by simp [hw1.1, hρ.le]) hw1.2.1,
        by rw [hw1.2.2]; exact Metric.mem_closedBall_self hρ.le⟩
    · intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : qt + z • sg1DirQ 1 ∈ S1 :=
        ⟨by simp [sg1DirQ], by simp [sg1DirQ, hz'], by simp [sg1DirQ]⟩
      exact hQ0 _ hw1
  refine hQ1.trans_eq ?_
  have hρne : ρ ≠ 0 := hρ.ne'
  rw [pow_add, pow_add]
  field_simp [hρne]

private theorem sg1Cauchy_Phase3D {U : Set F1PhasePt} (hU : IsOpen U) {g : F1PhasePt → ℂ}
    (hg : AnalyticOnNhd ℂ g U) {pt : F1PhasePt} {δ M : ℝ} (hδ : 0 < δ)
    (hsub : Metric.closedBall pt.1 δ ×ˢ Metric.closedBall pt.2 δ ⊆ U)
    (hb : ∀ w ∈ Metric.closedBall pt.1 δ ×ˢ Metric.closedBall pt.2 δ, ‖g w‖ ≤ M)
    (h b0 b1 : ℕ) :
    ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) pt‖ ≤
      M * ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ)) /
        δ ^ (h + b0 + b1) := by
  have hmemY : ∀ (y : F1Coord), ‖y 0 - pt.1 0‖ ≤ δ → ‖y 1 - pt.1 1‖ ≤ δ →
      ‖y 2 - pt.1 2‖ ≤ δ → y ∈ Metric.closedBall pt.1 δ := by
    intro y h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hmemP : ∀ (p : F1Coord), ‖p 0 - pt.2 0‖ ≤ δ → ‖p 1 - pt.2 1‖ ≤ δ →
      ‖p 2 - pt.2 2‖ ≤ δ → p ∈ Metric.closedBall pt.2 δ := by
    intro p h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  let S0 : Set F1PhasePt := {w | ‖w.1 0 - pt.1 0‖ ≤ δ ∧ w.1 1 = pt.1 1 ∧ w.1 2 = pt.1 2 ∧
    w.2 0 = pt.2 0 ∧ ‖w.2 1 - pt.2 1‖ ≤ δ ∧ w.2 2 = pt.2 2}
  let S1 : Set F1PhasePt := {w | ‖w.1 0 - pt.1 0‖ ≤ δ ∧ w.1 1 = pt.1 1 ∧ w.1 2 = pt.1 2 ∧
    w.2 = pt.2}
  have hP2 : ∀ w ∈ S0, ‖(f1DP 2)^[b1] g w‖ ≤ M * (b1.factorial : ℝ) / δ ^ b1 := by
    intro w hw
    refine sg1Cauchy_1D (sg1DirP 2) b1 hU hg hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hsub ⟨hmemY _ (by simp [sg1DirP, hw.1]) (by simp [sg1DirP, hw.2.1, hδ.le])
          (by simp [sg1DirP, hw.2.2.1, hδ.le]),
        hmemP _ (by simp [sg1DirP, hw.2.2.2.1, hδ.le]) (by simp [sg1DirP, hw.2.2.2.2.1])
          (by simp [sg1DirP, hw.2.2.2.2.2, hz'])⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hb _ ⟨hmemY _ (by simp [sg1DirP, hw.1]) (by simp [sg1DirP, hw.2.1, hδ.le])
          (by simp [sg1DirP, hw.2.2.1, hδ.le]),
        hmemP _ (by simp [sg1DirP, hw.2.2.2.1, hδ.le]) (by simp [sg1DirP, hw.2.2.2.2.1])
          (by simp [sg1DirP, hw.2.2.2.2.2, hz'])⟩
  have hP1 : ∀ w ∈ S1, ‖(f1DP 1)^[b0] ((f1DP 2)^[b1] g) w‖ ≤
      (M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0 := by
    intro w hw
    refine sg1Cauchy_1D (sg1DirP 1) b0 hU (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hg) hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirP 1 ∈ S0 :=
        ⟨by simp [sg1DirP, hw.1], by simp [sg1DirP, hw.2.1], by simp [sg1DirP, hw.2.2.1],
         by simp [sg1DirP, hw.2.2.2], by simp [sg1DirP, hw.2.2.2, hz'], by simp [sg1DirP, hw.2.2.2]⟩
      exact hsub ⟨hmemY _ hw0.1 (by simp [hw0.2.1, hδ.le]) (by simp [hw0.2.2.1, hδ.le]),
        hmemP _ (by simp [hw0.2.2.2.1, hδ.le]) hw0.2.2.2.2.1 (by simp [hw0.2.2.2.2.2, hδ.le])⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw0 : w + z • sg1DirP 1 ∈ S0 :=
        ⟨by simp [sg1DirP, hw.1], by simp [sg1DirP, hw.2.1], by simp [sg1DirP, hw.2.2.1],
         by simp [sg1DirP, hw.2.2.2], by simp [sg1DirP, hw.2.2.2, hz'], by simp [sg1DirP, hw.2.2.2]⟩
      exact hP2 _ hw0
  have hY0 : ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) pt‖ ≤
      ((M * (b1.factorial : ℝ) / δ ^ b1) * (b0.factorial : ℝ) / δ ^ b0) *
        (h.factorial : ℝ) / δ ^ h := by
    refine sg1Cauchy_1D (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hg))
      hδ ?_ ?_
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : pt + z • sg1DirY 0 ∈ S1 :=
        ⟨by simp [sg1DirY, hz'], by simp [sg1DirY], by simp [sg1DirY], by simp [sg1DirY]⟩
      exact hsub ⟨hmemY _ hw1.1 (by simp [hw1.2.1, hδ.le]) (by simp [hw1.2.2.1, hδ.le]),
        by rw [hw1.2.2.2]; exact Metric.mem_closedBall_self hδ.le⟩
    · intro z hz
      have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hw1 : pt + z • sg1DirY 0 ∈ S1 :=
        ⟨by simp [sg1DirY, hz'], by simp [sg1DirY], by simp [sg1DirY], by simp [sg1DirY]⟩
      exact hP1 _ hw1
  refine hY0.trans_eq ?_
  have hδne : δ ≠ 0 := hδ.ne'
  rw [pow_add, pow_add]
  field_simp [hδne]

/-- The parameters and compact thickenings are chosen before evaluating a fibre. -/
theorem S_g_1_family_act_uniform_v1_v1
    (hG1a : T_g_1a_weyl_and_action_basics_v1) :
    T_g_1_family_act_uniform_v1 := by
  intro ι S V rZ rTheta m d P f U W hV hrZ hrTheta hPa hfa hPG hfG K hK hKW
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ hqt => hqt.2
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  by_cases hKne : K.Nonempty
  · -- Compact thickening of K in W
    obtain ⟨ρ, KtW, hρ, hKtW, hKtWU, hKball⟩ := sg1CompactThick hW hK hKW
    obtain ⟨Mf, Af, hMf, hAf, hfb_all⟩ := hfG KtW hKtW hKtWU
    -- Embed K.1 into U and thicken in U
    let emb : G1ModPt → F1PhasePt := fun qt => (![0, qt.1 0, qt.1 1], ![1, 0, 0])
    have hemb_cont : Continuous emb := by
      refine (continuous_pi fun i => ?_).prodMk continuous_const
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).comp continuous_fst
      · exact (continuous_apply 1).comp continuous_fst
    let KU0 : Set F1PhasePt := emb '' K
    have hKU0_comp : IsCompact KU0 := hK.image hemb_cont
    have hKU0_sub : KU0 ⊆ U := by
      rintro _ ⟨qt, hqt, rfl⟩
      exact sg1Embed_mem_g1Tube hrZ hrTheta (hKW hqt).1
    obtain ⟨δ, KtU, hδ, hKtU, hKtUU, hKUball⟩ := sg1CompactThick hU hKU0_comp hKU0_sub
    obtain ⟨MP, AP, hMP, hAP, hPb_all⟩ := hPG KtU hKtU hKtUU
    -- Positive lower and upper bounds for ‖t‖ on compact K
    have ht_cont : ContinuousOn (fun qt : G1ModPt => ‖qt.2‖) K := continuous_snd.norm.continuousOn
    obtain ⟨qt_min, hqt_min, hmin⟩ := hK.exists_isMinOn hKne ht_cont
    obtain ⟨qt_max, hqt_max, hmax⟩ := hK.exists_isMaxOn hKne ht_cont
    let Rlo : ℝ := ‖qt_min.2‖
    let Rhi : ℝ := ‖qt_max.2‖
    have hRlo : 0 < Rlo := norm_pos_iff.mpr (hW0 qt_min (hKW hqt_min))
    have hRhi : 0 < Rhi := hRlo.trans_le (hmin hqt_max)
    let Ct : ℝ := max (Rhi ^ m) (Rlo ^ m)
    have hCt : 0 < Ct := lt_of_lt_of_le (zpow_pos hRhi m) (le_max_left _ _)
    have ht_pow : ∀ (qt : G1ModPt), qt ∈ K → ∀ k : ℕ,
        ‖qt.2 ^ (m - (k : ℤ))‖ ≤ Ct * (max 1 Rlo⁻¹) ^ k := by
      intro qt hqt k
      have hlo : Rlo ≤ ‖qt.2‖ := hmin hqt
      have hhi : ‖qt.2‖ ≤ Rhi := hmax hqt
      have hne : qt.2 ≠ 0 := hW0 qt (hKW hqt)
      rw [norm_zpow, zpow_sub₀ (norm_ne_zero_iff.mpr hne), zpow_natCast]
      have hm_bd : ‖qt.2‖ ^ m ≤ Ct := by
        cases m with
        | ofNat n =>
          calc ‖qt.2‖ ^ (n : ℤ) = ‖qt.2‖ ^ n := zpow_natCast _ _
            _ ≤ Rhi ^ n := pow_le_pow_left₀ (norm_nonneg _) hhi n
            _ = Rhi ^ (n : ℤ) := (zpow_natCast _ _).symm
            _ ≤ Ct := le_max_left _ _
        | negSucc n =>
          have : ‖qt.2‖ ^ Int.negSucc n ≤ Rlo ^ Int.negSucc n := by
            simp only [zpow_negSucc]
            exact inv_anti₀ (pow_pos hRlo _) (pow_le_pow_left₀ hRlo.le hlo _)
          exact this.trans (le_max_right _ _)
      have hinv : (‖qt.2‖ ^ k)⁻¹ ≤ (max 1 Rlo⁻¹) ^ k := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          ((inv_anti₀ hRlo hlo).trans (le_max_right 1 Rlo⁻¹)) k
      rw [div_eq_mul_inv]
      exact mul_le_mul hm_bd hinv (by positivity) hCt.le
    -- Combine constants into a single clean base B ≥ 1
    let Cm : ℝ := (2 : ℝ) ^ (m.natAbs + 1)
    let B0 : ℝ := max 1 (max AP (max Af (max δ⁻¹ (max ρ⁻¹ (max (max 1 Rlo⁻¹) (2 * Cm))))))
    have hB0 : 1 ≤ B0 := le_max_left _ _
    have hB0_pos : 0 < B0 := by linarith
    have hAP_B : AP ≤ B0 := (le_max_left _ _).trans (le_max_right _ _)
    have hAf_B : Af ≤ B0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hδ_B : δ⁻¹ ≤ B0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hρ_B : ρ⁻¹ ≤ B0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hR_B : max 1 Rlo⁻¹ ≤ B0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have h2Cm_B : 2 * Cm ≤ B0 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have hCm_B : Cm ≤ B0 := by
      have : (1 : ℝ) ≤ Cm := one_le_pow₀ (by norm_num)
      linarith
    -- Bound each inner term by (MP * Mf * Ct) * (B0^5)^r * r!, sum has ≤ (r+1)^5 ≤ 32^r terms
    have hM : 0 ≤ MP * Mf * Ct := by positivity
    have hA_out : 0 < 32 * B0 ^ 5 := by positivity
    refine ⟨MP * Mf * Ct, 32 * B0 ^ 5, hM, hA_out, fun μ hμ => ⟨hM, hA_out, ?_⟩⟩
    have hP := hPa μ hμ
    have hf := hfa μ hμ
    have hPb := (hPb_all μ hμ).2.2
    have hfb := (hfb_all μ hμ).2.2
    let P := P μ
    let f := f μ
    intro r qt hqt
    change ‖g1Act m P f r qt.1 qt.2‖ ≤ _
    have hqtW : qt ∈ W := hKW hqt
    -- Bound a single (r0, l, h, b0) summand
    have hterm_bd : ∀ r0 ∈ Finset.range (r + 1),
        ∀ l ∈ Finset.range (r + 1 - r0),
        ∀ h ∈ Finset.range (r + 1 - r0 - l),
        ∀ b0 ∈ Finset.range (r + 1 - r0 - l - h),
        let b1 := r - r0 - l - h - b0
        let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
        ‖g1SymTaylorCoeff m P l h ![b0, b1] qt.1 *
            (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x)) qt‖ ≤
          (MP * Mf * Ct) * ((h + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
      intro r0 hr0 l hl h hh b0 hb0 b1 s
      have hr0' : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
      have hl' : l ≤ r - r0 := by have := Finset.mem_range.mp hl; omega
      have hh' : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
      have hb0' : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
      have hsum : r0 + l + h + b0 + b1 = r := by omega
      -- Bound g1SymTaylorCoeff via 3D Cauchy on F1PhasePt
      have hcoeff_bd : ‖g1SymTaylorCoeff m P l h ![b0, b1] qt.1‖ ≤
          MP * AP ^ l * (l.factorial : ℝ) / δ ^ (h + b0 + b1) := by
        unfold g1SymTaylorCoeff
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [norm_mul, norm_inv]
        have hsubU : Metric.closedBall (emb qt).1 δ ×ˢ Metric.closedBall (emb qt).2 δ ⊆ U := by
          rw [← sg1ClosedBall_prod]
          exact (hKUball (emb qt) ⟨qt, hqt, rfl⟩).trans hKtUU
        have hbU : ∀ w ∈ Metric.closedBall (emb qt).1 δ ×ˢ Metric.closedBall (emb qt).2 δ,
            ‖f1ZPiece P (m - (l : ℤ)) w‖ ≤ MP * AP ^ l * (l.factorial : ℝ) := by
          intro w hw
          rw [← sg1ClosedBall_prod] at hw
          exact hPb l w (hKUball (emb qt) ⟨qt, hqt, rfl⟩ hw)
        have hC := sg1Cauchy_Phase3D hU (hP.2.2.2.1 l).1 hδ hsubU hbU h b0 b1
        have hposF : (0 : ℝ) < (h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ) := by
          positivity
        have hnormF' : ‖(h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ)‖ =
            (h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        rw [hnormF']
        calc ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ))⁻¹ *
              ‖((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ)))))) (emb qt)‖
            ≤ ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ))⁻¹ *
                (MP * AP ^ l * (l.factorial : ℝ) *
                  ((h.factorial : ℝ) * (b0.factorial : ℝ) * (b1.factorial : ℝ)) /
                  δ ^ (h + b0 + b1)) :=
              mul_le_mul_of_nonneg_left hC (by positivity)
          _ = MP * AP ^ l * (l.factorial : ℝ) / δ ^ (h + b0 + b1) := by
              field_simp [hposF.ne']
      -- Expand Z^h(t^s ∂_q^β f_{r0})
      have hqAna : AnalyticOnNhd ℂ (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) W :=
        sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1
          (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1)
      have hZexp := hG1a.2.2.1.2.2.2.2 W (fun x => g1ModIterQ ![b0, b1] (g1ModPiece f r0) x) h s hW hW0 hqAna qt hqtW
      rw [hZexp, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖g1SymTaylorCoeff m P l h ![b0, b1] qt.1‖ *
            ‖∑ a ∈ Finset.range (h + 1),
              (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
                g1ModIterT a (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) qt‖
          ≤ (MP * AP ^ l * (l.factorial : ℝ) / δ ^ (h + b0 + b1)) *
            ∑ a ∈ Finset.range (h + 1),
              ‖(Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
                g1ModIterT a (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) qt‖ :=
            mul_le_mul hcoeff_bd (norm_sum_le _ _) (norm_nonneg _) (by positivity)
        _ = ∑ a ∈ Finset.range (h + 1),
            (MP * AP ^ l * (l.factorial : ℝ) / δ ^ (h + b0 + b1)) *
              ‖(Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                qt.2 ^ (s - (h : ℤ) + (a : ℤ)) *
                g1ModIterT a (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) qt‖ := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _a ∈ Finset.range (h + 1), (MP * Mf * Ct) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hah : a ≤ h := by have := Finset.mem_range.mp ha; omega
            -- Commute g1ModIterT a inside g1ModIterQ ![b0, b1]
            have hcomm : g1ModIterT a (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) qt =
                g1ModIterQ ![b0, b1] (g1ModIterT a (g1ModPiece f r0)) qt := by
              unfold g1ModIterT g1ModIterQ
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                sg1ModDt_eq, sg1ModDq_eq]
              rw [sg1DirD_iter_comm sg1DirT (sg1DirQ 1) a b1 hW
                (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) hqtW]
              exact sg1DirD_iter_congr (sg1DirQ 1) b1 hW
                (sg1DirD_iter_comm sg1DirT (sg1DirQ 0) a b0 hW (hf.2.2.2.1 r0).1) hqtW
            rw [hcomm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
            -- 3D Cauchy bound on f_{r0}
            have hsubW : Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ ⊆ W := by
              rw [← sg1ClosedBall_prod]
              exact (hKball qt hqt).trans hKtWU
            have hbW : ∀ w ∈ Metric.closedBall qt.1 ρ ×ˢ Metric.closedBall qt.2 ρ,
                ‖g1ModPiece f r0 w‖ ≤ Mf * Af ^ r0 * (r0.factorial : ℝ) := by
              intro w hw
              rw [← sg1ClosedBall_prod] at hw
              exact hfb r0 w (hKball qt hqt hw)
            have hCmod := sg1Cauchy_Mod3D hW (hf.2.2.2.1 r0).1 hρ hsubW hbW b0 b1 a
            -- Falling factorial bound
            have hff := hG1a.2.2.1.2.2.1 m l (b0 + b1) (h - a)
            have hs_eq : ((s : ℂ) - 1 / 2) =
                (((m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2) := rfl
            rw [hs_eq]
            -- Power of t bound
            have ht_exp : s - (h : ℤ) + (a : ℤ) = m - ((l + (b0 + b1) + (h - a) : ℕ) : ℤ) := by
              simp only [s]
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hah]
              push_cast; ring
            rw [ht_exp]
            have htb := ht_pow qt hqt (l + (b0 + b1) + (h - a))
            -- Binomial bound
            have hch : (Nat.choose h a : ℝ) ≤ (2 : ℝ) ^ h := by
              exact_mod_cast Nat.choose_le_two_pow h a
            -- Factorial product ≤ r!
            have hfact_le : (r0.factorial : ℝ) * ((l + (h - a)).factorial : ℝ) *
                (b0.factorial : ℝ) * (b1.factorial : ℝ) * (a.factorial : ℝ) ≤ (r.factorial : ℝ) := by
              have h1 := sg1Fact_mul_le r0 (l + (h - a))
              have h2 := sg1Fact_mul_le (r0 + (l + (h - a))) b0
              have h3 := sg1Fact_mul_le (r0 + (l + (h - a)) + b0) b1
              have h4 := sg1Fact_mul_le
                (r0 + (l + (h - a)) + b0 + b1) a
              have htot : r0 + (l + (h - a)) + b0 + b1 + a = r := by omega
              rw [htot] at h4
              have hnat : r0.factorial * (l + (h - a)).factorial * b0.factorial * b1.factorial *
                  a.factorial ≤ r.factorial := by
                calc r0.factorial * (l + (h - a)).factorial * b0.factorial * b1.factorial * a.factorial
                    ≤ (r0 + (l + (h - a))).factorial * b0.factorial * b1.factorial * a.factorial := by
                      gcongr
                  _ ≤ (r0 + (l + (h - a)) + b0).factorial * b1.factorial * a.factorial := by gcongr
                  _ ≤ (r0 + (l + (h - a)) + b0 + b1).factorial * a.factorial := by gcongr
                  _ ≤ r.factorial := h4
              exact_mod_cast hnat
            -- Bound all geometric factors by (B0^5)^r
            have hgeom : AP ^ l * (δ⁻¹) ^ (h + b0 + b1) * (2 : ℝ) ^ h *
                Cm ^ (l + (b0 + b1) + (h - a)) * (max 1 Rlo⁻¹) ^ (l + (b0 + b1) + (h - a)) *
                Af ^ r0 * (ρ⁻¹) ^ (b0 + b1 + a) ≤ (B0 ^ 5) ^ r := by
              have h2_B : (2 : ℝ) ≤ B0 := by
                have hCm1 : (1 : ℝ) ≤ Cm := one_le_pow₀ (by norm_num)
                linarith
              have hAP_p : AP ^ l ≤ B0 ^ l := pow_le_pow_left₀ hAP.le hAP_B l
              have hδ_p : (δ⁻¹) ^ (h + b0 + b1) ≤ B0 ^ (h + b0 + b1) :=
                pow_le_pow_left₀ (by positivity) hδ_B _
              have h2_p : (2 : ℝ) ^ h ≤ B0 ^ h := pow_le_pow_left₀ (by norm_num) h2_B _
              have hCm_p : Cm ^ (l + (b0 + b1) + (h - a)) ≤ B0 ^ (l + (b0 + b1) + (h - a)) :=
                pow_le_pow_left₀ (by positivity) hCm_B _
              have hR_p : (max 1 Rlo⁻¹) ^ (l + (b0 + b1) + (h - a)) ≤
                  B0 ^ (l + (b0 + b1) + (h - a)) :=
                pow_le_pow_left₀ (by positivity) hR_B _
              have hAf_p : Af ^ r0 ≤ B0 ^ r0 := pow_le_pow_left₀ hAf.le hAf_B _
              have hρ_p : (ρ⁻¹) ^ (b0 + b1 + a) ≤ B0 ^ (b0 + b1 + a) :=
                pow_le_pow_left₀ (by positivity) hρ_B _
              have hpow_le : l + (h + b0 + b1) + h + (l + (b0 + b1) + (h - a)) +
                  (l + (b0 + b1) + (h - a)) + r0 + (b0 + b1 + a) ≤ 5 * r := by omega
              calc AP ^ l * (δ⁻¹) ^ (h + b0 + b1) * (2 : ℝ) ^ h *
                    Cm ^ (l + (b0 + b1) + (h - a)) * (max 1 Rlo⁻¹) ^ (l + (b0 + b1) + (h - a)) *
                    Af ^ r0 * (ρ⁻¹) ^ (b0 + b1 + a)
                  ≤ B0 ^ l * B0 ^ (h + b0 + b1) * B0 ^ h * B0 ^ (l + (b0 + b1) + (h - a)) *
                      B0 ^ (l + (b0 + b1) + (h - a)) * B0 ^ r0 * B0 ^ (b0 + b1 + a) := by
                    gcongr
                _ = B0 ^ (l + (h + b0 + b1) + h + (l + (b0 + b1) + (h - a)) +
                      (l + (b0 + b1) + (h - a)) + r0 + (b0 + b1 + a)) := by
                    simp only [pow_add]
                _ ≤ B0 ^ (5 * r) := pow_le_pow_right₀ hB0 hpow_le
                _ = (B0 ^ 5) ^ r := by rw [pow_mul]
            -- Assemble all factors cleanly
            have hstep1 : (MP * AP ^ l * (l.factorial : ℝ) / δ ^ (h + b0 + b1)) *
                ((Nat.choose h a : ℝ) *
                  ‖g1FallingFact (((m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2) (h - a)‖ *
                  ‖qt.2 ^ (m - ((l + (b0 + b1) + (h - a) : ℕ) : ℤ))‖ *
                  ‖g1ModIterQ ![b0, b1] (g1ModIterT a (g1ModPiece f r0)) qt‖) =
                (MP * AP ^ l * (δ⁻¹) ^ (h + b0 + b1)) *
                  ((l.factorial : ℝ) *
                    ‖g1FallingFact (((m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2) (h - a)‖) *
                  (Nat.choose h a : ℝ) *
                  ‖qt.2 ^ (m - ((l + (b0 + b1) + (h - a) : ℕ) : ℤ))‖ *
                  ‖g1ModIterQ ![b0, b1] (g1ModIterT a (g1ModPiece f r0)) qt‖ := by
              rw [inv_pow, div_eq_mul_inv]; ring
            rw [hstep1]
            calc (MP * AP ^ l * (δ⁻¹) ^ (h + b0 + b1)) *
                  ((l.factorial : ℝ) *
                    ‖g1FallingFact (((m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ) : ℤ) : ℂ) - 1 / 2) (h - a)‖) *
                  (Nat.choose h a : ℝ) *
                  ‖qt.2 ^ (m - ((l + (b0 + b1) + (h - a) : ℕ) : ℤ))‖ *
                  ‖g1ModIterQ ![b0, b1] (g1ModIterT a (g1ModPiece f r0)) qt‖
                ≤ (MP * AP ^ l * (δ⁻¹) ^ (h + b0 + b1)) *
                    (Cm ^ (l + (b0 + b1) + (h - a)) * ((l + (h - a)).factorial : ℝ)) *
                    (2 : ℝ) ^ h *
                    (Ct * (max 1 Rlo⁻¹) ^ (l + (b0 + b1) + (h - a))) *
                    (Mf * Af ^ r0 * (r0.factorial : ℝ) *
                      ((b0.factorial : ℝ) * (b1.factorial : ℝ) * (a.factorial : ℝ)) /
                      ρ ^ (b0 + b1 + a)) := by
                  gcongr
              _ = (MP * Mf * Ct) *
                    (AP ^ l * (δ⁻¹) ^ (h + b0 + b1) * (2 : ℝ) ^ h *
                      Cm ^ (l + (b0 + b1) + (h - a)) * (max 1 Rlo⁻¹) ^ (l + (b0 + b1) + (h - a)) *
                      Af ^ r0 * (ρ⁻¹) ^ (b0 + b1 + a)) *
                    ((r0.factorial : ℝ) * ((l + (h - a)).factorial : ℝ) *
                      (b0.factorial : ℝ) * (b1.factorial : ℝ) * (a.factorial : ℝ)) := by
                  rw [inv_pow, div_eq_mul_inv]; ring
              _ ≤ (MP * Mf * Ct) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
                  gcongr
        _ = (MP * Mf * Ct) * ((h + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    -- Sum over all 4 outer loops (each has ≤ r + 1 terms; h + 1 ≤ r + 1)
    have hcard : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [pow_succ]
          omega
      exact_mod_cast hnat r
    unfold g1Act
    dsimp only
    calc ‖∑ r0 ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - r0),
            ∑ h ∈ Finset.range (r + 1 - r0 - l), ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
              g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt‖
        ≤ ∑ r0 ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - r0),
            ∑ h ∈ Finset.range (r + 1 - r0 - l), ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
              ‖g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _r0 ∈ Finset.range (r + 1), ∑ _l ∈ Finset.range (r + 1 - _r0),
            ∑ _h ∈ Finset.range (r + 1 - _r0 - _l), ∑ _b0 ∈ Finset.range (r + 1 - _r0 - _l - _h),
              (MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
          refine Finset.sum_le_sum fun r0 hr0 => Finset.sum_le_sum fun l hl =>
            Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun b0 hb0 => ?_
          have hh_le : h ≤ r := by
            have := Finset.mem_range.mp hh; omega
          have h1 := hterm_bd r0 hr0 l hl h hh b0 hb0
          refine h1.trans ?_
          have hhR : ((h + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hh_le
          gcongr
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ 4 * ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r *
            (r.factorial : ℝ)) := by
          have hle_sum : ∀ (n : ℕ) (c : ℝ), n ≤ r + 1 → 0 ≤ c →
              ∑ _i ∈ Finset.range n, c ≤ ((r + 1 : ℕ) : ℝ) * c := by
            intro n c hn hc
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc
          have hCnn : 0 ≤ (MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ) := by
            positivity
          calc ∑ _r0 ∈ Finset.range (r + 1), ∑ _l ∈ Finset.range (r + 1 - _r0),
                  ∑ _h ∈ Finset.range (r + 1 - _r0 - _l), ∑ _b0 ∈ Finset.range (r + 1 - _r0 - _l - _h),
                    (MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ)
              ≤ ∑ _r0 ∈ Finset.range (r + 1), ∑ _l ∈ Finset.range (r + 1 - _r0),
                  ∑ _h ∈ Finset.range (r + 1 - _r0 - _l),
                    ((r + 1 : ℕ) : ℝ) * ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r *
                      (r.factorial : ℝ)) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                  Finset.sum_le_sum fun _ _ => hle_sum _ _ (by omega) hCnn
            _ ≤ ∑ _r0 ∈ Finset.range (r + 1), ∑ _l ∈ Finset.range (r + 1 - _r0),
                  ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) *
                    (B0 ^ 5) ^ r * (r.factorial : ℝ))) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                  hle_sum _ _ (by omega) (by positivity)
            _ ≤ ∑ _r0 ∈ Finset.range (r + 1),
                  ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) *
                    ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r * (r.factorial : ℝ)))) :=
                Finset.sum_le_sum fun _ _ => hle_sum _ _ (by omega) (by positivity)
            _ ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) *
                  (((r + 1 : ℕ) : ℝ) * ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r *
                    (r.factorial : ℝ))))) :=
                hle_sum _ _ le_rfl (by positivity)
            _ = ((r + 1 : ℕ) : ℝ) ^ 4 * ((MP * Mf * Ct) * ((r + 1 : ℕ) : ℝ) * (B0 ^ 5) ^ r *
                  (r.factorial : ℝ)) := by ring
      _ = (MP * Mf * Ct) * (((r + 1 : ℕ) : ℝ) ^ 5 * (B0 ^ 5) ^ r) * (r.factorial : ℝ) := by ring
      _ ≤ (MP * Mf * Ct) * (((2 : ℝ) ^ r) ^ 5 * (B0 ^ 5) ^ r) * (r.factorial : ℝ) := by gcongr
      _ = (MP * Mf * Ct) * (32 * B0 ^ 5) ^ r * (r.factorial : ℝ) := by
          have h32 : ((2 : ℝ) ^ r) ^ 5 = (32 : ℝ) ^ r := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h32, ← mul_pow]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨0, 1, le_rfl, zero_lt_one, fun _ _ => ⟨le_rfl, zero_lt_one, fun _ qt hqt => ?_⟩⟩
    rw [hKne] at hqt
    exact False.elim hqt

end ProjectiveTwistorEinsteinGerms.Cards

end
