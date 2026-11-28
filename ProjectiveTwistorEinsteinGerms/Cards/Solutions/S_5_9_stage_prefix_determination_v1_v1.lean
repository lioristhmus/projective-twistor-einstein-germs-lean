module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_first_lift_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_graph_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_metric_curv_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_density_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_cauchy_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Solution for Block I-D Core Card D3 (`T_5_9_stage_prefix_determination_v1`)

Proves Proposition 5.9 raw stage finite-prefix determination (`StageTransverseJetEqV2`) by
induction on the stage order `N`, combining Block I-D helpers `D2`, `D3a`, `Engine`, and the four
split `D3b` cards (`graph`, `metric_curv`, `density`, `cauchy`) with zero Cartan `W` or nonlinear
Einstein solver dependencies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators Matrix

/-! ## Section 1: Analytic, `ampTaylorCoeff`, Ideal, Tube, and Transition Helpers -/

private theorem d3_an_proj {d : ℕ} (k : Fin d) (u : Fin d → ℂ) :
    AnalyticAt ℂ (fun y : Fin d → ℂ => y k) u :=
  (ContinuousLinearMap.proj (R := ℂ) k : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt u

private theorem d3_an_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun y => -f y) x :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hne : f x ≠ 0) :
    AnalyticAt ℂ (fun y => (f y)⁻¹) x :=
  (hf.inv hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hne : g x ≠ 0) :
    AnalyticAt ℂ (fun y => f y / g y) x :=
  (hf.div hg hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → ι → ℂ} {u : E}
    (hf : ∀ i, AnalyticAt ℂ (fun x => f x i) u) : AnalyticAt ℂ f u := by
  have heq : f = fun x => ∑ i : ι, f x i • Pi.single i (1 : ℂ) :=
    funext fun x => by ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  have hsum : ∀ s : Finset ι, AnalyticAt ℂ (fun x => ∑ i ∈ s, f x i • Pi.single i (1 : ℂ)) u := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (analyticAt_const (v := (0 : ι → ℂ)))
    | @insert a t ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a t, f x i • Pi.single i (1 : ℂ)) =
          fun x => f x a • Pi.single a (1 : ℂ) + ∑ i ∈ t, f x i • Pi.single i (1 : ℂ) :=
        funext fun x => Finset.sum_insert ha
      rw [h1]
      exact (hf a |>.smul analyticAt_const).add ih |>.congr (Eventually.of_forall fun _ => rfl)
  exact hsum Finset.univ

private theorem d3_an_comp_of {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun y => g (f y)) x :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y + g y) x :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y - g y) x :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y * g y) x :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {c : E → ℂ} {f : E → F} {x : E}
    (hc : AnalyticAt ℂ c x) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => c y • f y) x :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d3_an_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : ℂ)))
  | @insert a t ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y :=
      funext fun y => Finset.sum_insert ha
    rw [h1]
    exact d3_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem d3_an_pow_id (k : ℕ) (z : ℂ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ k) z := by
  induction k with
  | zero => simpa using (analyticAt_const (v := (1 : ℂ)))
  | succ k ih =>
    have : (fun ε : ℂ => ε ^ (k + 1)) = fun ε => ε ^ k * ε := funext fun ε => pow_succ ε k
    rw [this]; exact d3_an_mul ih analyticAt_id

private theorem d3_an_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ × E → F} {ε0 : ℂ} {x : E}
    (hf : AnalyticAt ℂ f (ε0, x)) : AnalyticAt ℂ (fun ε : ℂ => f (ε, x)) ε0 :=
  d3_an_comp_of (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const) hf

private theorem d3_an_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ × E → F} {ε0 : ℂ} {x : E}
    (hf : AnalyticAt ℂ f (ε0, x)) : AnalyticAt ℂ (fun y : E => f (ε0, y)) x :=
  d3_an_comp_of (f := fun y : E => (ε0, y)) (analyticAt_const.prod analyticAt_id) hf

private theorem d3_hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) x).add ((hasDerivAt_id (0 : ℂ)).smul_const v)
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have h0 : x + (0 : ℂ) • v = x := by simp
  have hfd : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by rw [h0]; exact hf.differentiableAt.hasFDerivAt
  exact (hfd.comp_hasDerivAt (0 : ℂ) hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private theorem d3_anOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (_hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ × E => iteratedDeriv l (fun ε => f (ε, q.2)) q.1) (ball 0 r ×ˢ U) := by
  induction l with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ l ih =>
    intro q hq
    have hfd0 : AnalyticAt ℂ (fun p : ℂ × E =>
        ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))
          (fderiv ℂ (fun u => iteratedDeriv l (fun ε => f (ε, u.2)) u.1) p)) q :=
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp (ih q hq).fderiv
    have hfd : AnalyticAt ℂ (fun p : ℂ × E =>
        fderiv ℂ (fun u => iteratedDeriv l (fun ε => f (ε, u.2)) u.1) p (1, 0)) q :=
      hfd0.congr (Eventually.of_forall fun _ => rfl)
    refine hfd.congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun p hp => ?_)
    have hcomp := (ih p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
      (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt
    dsimp only
    rw [iteratedDeriv_succ]
    exact hcomp.deriv.symm

private theorem d3_anOn_ampTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => ampTaylorCoeff (fun ε => f (ε, x)) l) U := by
  intro x hx
  have h1 := d3_an_slice_snd (d3_anOn_iteratedDeriv_fst hU hr hf l (0, x) ⟨Metric.mem_ball_self hr, hx⟩)
  refine (d3_an_mul (analyticAt_const (v := (l.factorial : ℂ)⁻¹)) h1).congr (Eventually.of_forall fun y => ?_)
  simp [ampTaylorCoeff, smul_eq_mul]

private theorem d3_ampTaylorCoeff_zero (f : ℂ → ℂ) : ampTaylorCoeff f 0 = f 0 := by
  simp [ampTaylorCoeff]

private theorem d3_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  unfold ampTaylorCoeff; rw [(h.iteratedDeriv l).eq_of_nhds]

private theorem d3_jetCoeff_sub (hBasic : T_5_jet_coeff_basic) (M : ℕ) (a b : JetAlgebra M) (l : ℕ) :
    jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
  have h := (hBasic M).1 (a - b) b l
  rw [sub_add_cancel] at h; linear_combination h.symm

private theorem d3_residue_eq_jetCoeff_zero (M : ℕ) (a : JetAlgebra M) :
    residue M a = jetCoeff M a 0 := by
  conv_lhs => rw [← coefficientPolynomial_represents M a]
  rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero]; rfl

private theorem d3_residue_jetTrunc (hTrunc : T_6_jet_coeff_trunc_formula) (M : ℕ) (f : ℂ → ℂ) :
    residue M (jetTrunc M f) = f 0 := by
  rw [d3_residue_eq_jetCoeff_zero, hTrunc M f 0]; simp [ampTaylorCoeff]

private theorem d3_jetLift_zero (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  rw [d3_residue_eq_jetCoeff_zero, jetLift, jetCoeff, Polynomial.coeff_zero_eq_eval_zero]

private theorem d3_jetLift_eq_sum (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ k ∈ Finset.range (M + 1), jetCoeff M a k * ε ^ k := by
  unfold jetLift jetCoeff
  by_cases hp : coefficientPolynomial M a = 0
  · simp [hp]
  · rw [Polynomial.eval_eq_sum_range' (n := M + 1)]
    have hdeg := coefficientPolynomial_degree_lt M a
    rw [Polynomial.degree_eq_natDegree hp] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

private theorem d3_ampTaylorCoeff_add_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) l = ampTaylorCoeff f l + ampTaylorCoeff g l := by
  have h1 := congrArg (fun a => jetCoeff l a l) ((hRing l f g hf hg).1)
  rw [hTrunc l _ l, (hBasic l).1, hTrunc l _ l, hTrunc l _ l] at h1
  simpa using h1

private theorem d3_ampTaylorCoeff_sub_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  have h1 := congrArg (fun a => jetCoeff l a l) ((hRing l (fun ε => f ε - g ε) g (hf.sub hg) hg).1)
  have heq : (fun ε => (f ε - g ε) + g ε) = f := funext fun ε => sub_add_cancel _ _
  rw [heq, (hBasic l).1, hTrunc l _ l, hTrunc l _ l, hTrunc l _ l] at h1
  simp only [le_refl, ↓reduceIte] at h1
  linear_combination h1.symm

private theorem d3_ampTaylorCoeff_const
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (c : ℂ) (l : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => c) l = if l = 0 then c else 0 := by
  have h1 := congrArg (fun a => jetCoeff l a l)
    ((hRing l (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c)
  rw [hTrunc l _ l, (hBasic l).2.2.2.1 c l] at h1
  simpa using h1

private theorem d3_ampTaylorCoeff_pow_mul
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (m : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => ε ^ m * f ε) l =
      if m ≤ l then ampTaylorCoeff f (l - m) else 0 := by
  have hpow : ∀ k : ℕ, jetTrunc l (fun ε : ℂ => ε ^ k) = parameter l ^ k := by
    intro k
    induction k with
    | zero => simpa using (hRing l (fun _ => 1) (fun _ => 1) analyticAt_const analyticAt_const).2.2 1
    | succ k ih =>
      have h1 := (hRing l (fun ε => ε ^ k) id (d3_an_pow_id k 0) analyticAt_id).2.1
      have hid : jetTrunc l id = parameter l := by
        apply (hBasic l).2.2.2.2.2; intro j hj
        rw [hTrunc l id j]; simp only [hj, ↓reduceIte]
        by_cases hj1 : j = 1
        · subst hj1; rw [← pow_one (parameter l), (hBasic l).2.2.2.2.1 1 1 hj]
          simp [ampTaylorCoeff, iteratedDeriv_one]
        · have h1j : jetCoeff l (parameter l ^ 1) j = if j = 1 then 1 else 0 := by
            by_cases hl : 1 ≤ l
            · exact (hBasic l).2.2.2.2.1 1 j hl
            · have hl0 : l = 0 := by omega
              subst hl0; have hj0 : j = 0 := by omega
              subst hj0; simp only [pow_one, zero_ne_one, ↓reduceIte]
              have h0p : parameter 0 = 0 := by simpa using parameter_pow_succ 0
              rw [h0p]; have hz := (hBasic 0).2.2.2.1 0 0; rw [map_zero] at hz; simpa using hz
          simp only [pow_one, hj1, ↓reduceIte] at h1j; rw [h1j]
          rcases j with _ | _ | j'
          · simp [ampTaylorCoeff]
          · exact False.elim (hj1 rfl)
          · have hid_ge2 : ∀ n : ℕ, iteratedDeriv (n + 2) (id : ℂ → ℂ) = fun _ => 0 := by
              intro n; induction n with
              | zero =>
                have h1' : iteratedDeriv 1 (id : ℂ → ℂ) = fun _ => 1 := by
                  funext x; rw [iteratedDeriv_one]; exact deriv_id x
                funext x; rw [iteratedDeriv_succ, h1', deriv_const]
              | succ n ihn => funext x; rw [iteratedDeriv_succ, ihn, deriv_const]
            simp [ampTaylorCoeff, hid_ge2 j']
      have hpow_eq : (fun ε : ℂ => ε ^ (k + 1)) = (fun ε : ℂ => ε ^ k * id ε) := funext fun ε => pow_succ ε k
      rw [hpow_eq, h1, ih, hid, ← pow_succ]
  have hmul := (hRing l (fun ε => ε ^ m) f (d3_an_pow_id m 0) hf).2.1
  rw [hpow m] at hmul
  have hsum_jc : ∀ (s : Finset ℕ) (g : ℕ → JetAlgebra l) (k : ℕ),
      jetCoeff l (∑ j ∈ s, g j) k = ∑ j ∈ s, jetCoeff l (g j) k := by
    intro s g k; classical
    induction s using Finset.induction with
    | empty => have hz := (hBasic l).2.2.2.1 0 k; rw [map_zero] at hz; simp [hz]
    | @insert a t ha ih => rw [Finset.sum_insert ha, (hBasic l).1, ih, Finset.sum_insert ha]
  have hdecomp : jetTrunc l f =
      ∑ j ∈ Finset.range (l + 1), algebraMap ℂ _ (ampTaylorCoeff f j) * parameter l ^ j := by
    apply (hBasic l).2.2.2.2.2; intro k hk
    rw [hTrunc l f k]; simp only [hk, ↓reduceIte]; rw [hsum_jc, Finset.sum_eq_single k]
    · rw [← Algebra.smul_def, (hBasic l).2.1, (hBasic l).2.2.2.2.1 k k hk]; simp
    · intro j hj hjk
      rw [← Algebra.smul_def, (hBasic l).2.1,
        (hBasic l).2.2.2.2.1 j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  have h2 := congrArg (fun a => jetCoeff l a l) hmul
  rw [hTrunc l _ l, hdecomp, Finset.mul_sum, hsum_jc] at h2
  simp only [le_refl, ↓reduceIte] at h2
  rw [h2]
  have hterm : ∀ j ∈ Finset.range (l + 1),
      jetCoeff l (parameter l ^ m * (algebraMap ℂ (JetAlgebra l) (ampTaylorCoeff f j) * parameter l ^ j)) l =
        if m + j = l then ampTaylorCoeff f j else 0 := by
    intro j _
    have hrew : parameter l ^ m * (algebraMap ℂ (JetAlgebra l) (ampTaylorCoeff f j) * parameter l ^ j) =
        ampTaylorCoeff f j • parameter l ^ (m + j) := by
      rw [Algebra.smul_def, pow_add]; ring
    rw [hrew, (hBasic l).2.1]
    by_cases hle : m + j ≤ l
    · rw [(hBasic l).2.2.2.2.1 (m + j) l hle]
      by_cases heq : m + j = l
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · have hgt : l + 1 ≤ m + j := by omega
      have h0p : parameter l ^ (m + j) = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgt
        rw [hk, pow_add, parameter_pow_succ, zero_mul]
      rw [h0p]; have hz := (hBasic l).2.2.2.1 0 l; rw [map_zero] at hz
      have hne : m + j ≠ l := by omega
      simp [hz, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hml : m ≤ l
  · simp only [hml, ↓reduceIte]; rw [Finset.sum_eq_single (l - m)]
    · simp [Nat.add_sub_of_le hml]
    · intro j _ hne; have : m + j ≠ l := by omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hml, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : m + j ≠ l := by omega
    simp [this]

private theorem d3_ampTaylorCoeff_jetLift (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (M : ℕ) (a : JetAlgebra M) (l : ℕ) (hl : l ≤ M) :
    ampTaylorCoeff (fun ε => jetLift M a ε) l = jetCoeff M a l := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℂ → ℂ), (∀ k ∈ s, AnalyticAt ℂ (f k) 0) →
      ampTaylorCoeff (fun ε => ∑ k ∈ s, f k ε) l = ∑ k ∈ s, ampTaylorCoeff (f k) l := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty =>
      have h0 := d3_ampTaylorCoeff_const hTrunc hRing hBasic 0 l
      simpa using h0
    | @insert x t hx ih =>
      have heq : (fun ε => ∑ k ∈ insert x t, f k ε) = fun ε => f x ε + ∑ k ∈ t, f k ε :=
        funext fun ε => Finset.sum_insert hx
      rw [heq, d3_ampTaylorCoeff_add_lin hTrunc hRing hBasic (hf x (Finset.mem_insert_self x t))
        (d3_an_finset_sum t _ fun k hk => hf k (Finset.mem_insert_of_mem hk)) l,
        ih fun k hk => hf k (Finset.mem_insert_of_mem hk), Finset.sum_insert hx]
  simp_rw [d3_jetLift_eq_sum]
  rw [hsum _ _ (fun k _ => d3_an_mul analyticAt_const (d3_an_pow_id k 0))]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      ampTaylorCoeff (fun ε => jetCoeff M a k * ε ^ k) l = if k = l then jetCoeff M a k else 0 := by
    intro k _
    have hrew : (fun ε : ℂ => jetCoeff M a k * ε ^ k) = fun ε => ε ^ k * jetCoeff M a k :=
      funext fun ε => mul_comm _ _
    rw [hrew, d3_ampTaylorCoeff_pow_mul hTrunc hRing hBasic k analyticAt_const l,
      d3_ampTaylorCoeff_const hTrunc hRing hBasic (jetCoeff M a k) (l - k)]
    by_cases hkl : k = l
    · subst hkl; simp
    · by_cases hle : k ≤ l
      · have hne : l - k ≠ 0 := by omega
        simp [hle, hkl, hne]
      · simp [hle, hkl]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_range, Nat.lt_succ_of_le hl]

private theorem d3_ampTaylorCoeff_div_tendsto
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (l : ℕ) (h : ℂ → ℂ) (c : ℂ) (hh : AnalyticAt ℂ h 0)
    (ht : Tendsto (fun ε : ℂ => h ε / ε ^ l) (𝓝[≠] (0 : ℂ)) (𝓝 c)) :
    (∀ k < l, ampTaylorCoeff h k = 0) ∧ ampTaylorCoeff h l = c := by
  induction l generalizing h c with
  | zero =>
    refine ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    rw [d3_ampTaylorCoeff_zero]
    have ht' : Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 c) := by simpa using ht
    exact tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht'
  | succ l ih =>
    have h0 : h 0 = 0 := by
      have hpow : Tendsto (fun ε : ℂ => ε ^ (l + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [zero_pow (Nat.succ_ne_zero l)] using
          ((continuous_pow (l + 1)).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun ε : ℂ => (h ε / ε ^ (l + 1)) * ε ^ (l + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (c * 0)) :=
        ht.mul hpow
      rw [mul_zero] at hprod
      have hev : (fun ε : ℂ => (h ε / ε ^ (l + 1)) * ε ^ (l + 1)) =ᶠ[𝓝[≠] (0 : ℂ)] h :=
        Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => div_mul_cancel₀ (h ε) (pow_ne_zero (l + 1) hε)
      exact tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hprod.congr' hev)
    obtain ⟨r, hr, hAnBall⟩ := Metric.eventually_nhds_iff_ball.mp hh.eventually_analyticAt
    let U1 : Set (Fin 1 → ℂ) := ball 0 r
    let h1 : (Fin 1 → ℂ) → ℂ := fun w => h (w 0)
    have hh1An : AnalyticOnNhd ℂ h1 U1 := fun w hw =>
      d3_an_comp_of (d3_an_proj 0 w) (hAnBall (w 0) (by
        simpa [U1, Metric.mem_ball] using lt_of_le_of_lt (norm_le_pi_norm w 0) (by simpa [U1] using hw)))
    have hh1Id : h1 ∈ k5LocIdeal ({0} : Finset (Fin 1)) U1 1 := by
      rw [hCalc.1 1 {0} U1 isOpen_ball 1 h1 hh1An]
      intro w _ hw0 ls hls _
      have hls0 : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hls0; simp [h1, hw0 0 (by simp), h0]
    obtain ⟨W, hWopen, h0W, _, coeff, hcoeff0, hfac⟩ := hh1Id 0 (Metric.mem_ball_self hr)
    let g : ℂ → ℂ := fun ε => coeff 0 (fun _ => ε)
    have hgAn : AnalyticAt ℂ g 0 := d3_an_comp_of (d3_an_pi fun _ => analyticAt_id) (hcoeff0 0 (by simp) 0 h0W)
    have hheq : h =ᶠ[𝓝 (0 : ℂ)] (fun ε => ε * g ε) := by
      filter_upwards [(continuous_pi fun _ : Fin 1 => continuous_id).continuousAt.preimage_mem_nhds (hWopen.mem_nhds h0W)] with ε hε
      simpa [h1, g] using hfac hε
    have ht_g : Tendsto (fun ε : ℂ => g ε / ε ^ l) (𝓝[≠] (0 : ℂ)) (𝓝 c) :=
      ht.congr' (by
        filter_upwards [nhdsWithin_le_nhds hheq, self_mem_nhdsWithin] with ε hεeq hεne
        rw [hεeq, pow_succ', mul_div_mul_left _ _ hεne])
    obtain ⟨ih_lt, ih_eq⟩ := ih g c hgAn ht_g
    have hcoeff : ∀ k : ℕ, ampTaylorCoeff h (k + 1) = ampTaylorCoeff g k := fun k => by
      rw [d3_ampTaylorCoeff_congr_eq hheq (k + 1)]
      simpa using d3_ampTaylorCoeff_pow_mul hTrunc hRing hBasic 1 hgAn (k + 1)
    refine ⟨fun k hk => ?_, by rw [hcoeff l]; exact ih_eq⟩
    rcases k with _ | k
    · rw [d3_ampTaylorCoeff_zero]; exact h0
    · rw [hcoeff k]; exact ih_lt k (by omega)

private theorem d3_ampTaylorCoeff_perturb
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {y : ℂ → E} (v : E) {l : ℕ} (hl : 1 ≤ l)
    (hF : AnalyticAt ℂ F (0, y 0)) (hy : AnalyticAt ℂ y 0) :
    (∀ k < l, ampTaylorCoeff (fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)) k = 0) ∧
    ampTaylorCoeff (fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)) l =
      fderiv ℂ (fun w => F (0, w)) (y 0) v := by
  let h : ℂ → ℂ := fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)
  have hpow0 : (0 : ℂ) ^ l = 0 := zero_pow (by omega)
  have hy_pert : AnalyticAt ℂ (fun ε : ℂ => y ε + ε ^ l • v) 0 :=
    d3_an_add hy (d3_an_smul (d3_an_pow_id l 0) analyticAt_const)
  have hhAn : AnalyticAt ℂ h 0 :=
    d3_an_sub (d3_an_comp_of (analyticAt_id.prod hy_pert) (by simpa [hpow0] using hF))
      (d3_an_comp_of (analyticAt_id.prod hy) hF)
  have hlin_c : fderiv ℂ F (0, y 0) (0, v) = fderiv ℂ (fun w => F (0, w)) (y 0) v := by
    have hinr : HasFDerivAt (fun w : E => ((0 : ℂ), w)) (ContinuousLinearMap.inr ℂ ℂ E) (y 0) :=
      (hasFDerivAt_const (0 : ℂ) (y 0)).prodMk (hasFDerivAt_id (y 0))
    have hc := hF.differentiableAt.hasFDerivAt.comp (y 0) hinr
    change fderiv ℂ F (0, y 0) (0, v) = fderiv ℂ (F ∘ Prod.mk (0 : ℂ)) (y 0) v
    rw [hc.fderiv]; rfl
  have ht_lhs1 : Tendsto (fun ε : ℂ => (ε, y ε + ε ^ l • v)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), y 0)) := by
    simpa [hpow0] using (analyticAt_id.prod hy_pert).continuousAt.tendsto
  have ht_lhs : Tendsto (fun ε : ℂ => ((ε, y ε + ε ^ l • v), (ε, y ε)))
      (𝓝 (0 : ℂ)) (𝓝 ((0, y 0), (0, y 0))) :=
    ht_lhs1.prodMk_nhds (analyticAt_id.prod hy).continuousAt.tendsto
  have hlo := hF.hasStrictFDerivAt.isLittleO.comp_tendsto ht_lhs
  have ht_strict : Tendsto (fun ε : ℂ => h ε / ε ^ l) (𝓝[≠] (0 : ℂ))
      (𝓝 (fderiv ℂ (fun w => F (0, w)) (y 0) v)) := by
    rw [Metric.tendsto_nhds]; intro η hη
    by_cases hv : v = 0
    · subst hv; filter_upwards [self_mem_nhdsWithin] with ε _; simp [h, hη]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      filter_upwards [nhdsWithin_le_nhds (hlo.bound (div_pos (half_pos hη) hvpos)), self_mem_nhdsWithin] with ε hε hεne
      have hpow_ne : ε ^ l ≠ 0 := pow_ne_zero l hεne
      have hpow_pos : 0 < ‖ε ^ l‖ := norm_pos_iff.mpr hpow_ne
      have hsub_diff : (ε, y ε + ε ^ l • v) - (ε, y ε) = ((0 : ℂ), ε ^ l • v) := by ext <;> simp
      have hnorm_diff : ‖(ε, y ε + ε ^ l • v) - (ε, y ε)‖ = ‖ε ^ l‖ * ‖v‖ := by
        rw [hsub_diff, Prod.norm_def, norm_zero, norm_smul, max_eq_right (by positivity)]
      have hmap_diff : fderiv ℂ F (0, y 0) ((ε, y ε + ε ^ l • v) - (ε, y ε)) =
          ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v := by
        rw [hsub_diff, ← hlin_c, show ((0 : ℂ), ε ^ l • v) = ε ^ l • ((0 : ℂ), v) by ext <;> simp,
          map_smul, smul_eq_mul]
      change ‖h ε - fderiv ℂ F (0, y 0) ((ε, y ε + ε ^ l • v) - (ε, y ε))‖ ≤
        (η / 2 / ‖v‖) * ‖(ε, y ε + ε ^ l • v) - (ε, y ε)‖ at hε
      rw [hmap_diff, hnorm_diff] at hε
      rw [dist_eq_norm,
        show h ε / ε ^ l - fderiv ℂ (fun w => F (0, w)) (y 0) v =
          (h ε - ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v) / ε ^ l by field_simp [hpow_ne], norm_div]
      calc ‖h ε - ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v‖ / ‖ε ^ l‖
          ≤ (η / 2 / ‖v‖ * (‖ε ^ l‖ * ‖v‖)) / ‖ε ^ l‖ := div_le_div_of_nonneg_right hε (le_of_lt hpow_pos)
        _ = η / 2 := by field_simp [ne_of_gt hvpos, ne_of_gt hpow_pos]
        _ < η := half_lt_self hη
  exact d3_ampTaylorCoeff_div_tendsto hCalc hTrunc hRing hBasic l h _ hhAn ht_strict

private theorem d3_ideal_zero {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (n : ℕ) : (fun _ : Fin d → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U n := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem d3_ideal_analytic (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) {n : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U n) :
    AnalyticOnNhd ℂ f U :=
  (hId d S U hU).1 f |>.mp (hCalc.2.2.2.2.1 d S U hU f (Nat.zero_le n) hf)

private theorem d3_ideal_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hV : IsOpen V) (hVU : V ⊆ U)
    {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    f ∈ k5LocIdeal S V m := by
  intro z hz
  obtain ⟨Wz, hWzO, hzW, _, hWzMem⟩ := hf z (hVU hz)
  have hLoc : f ∈ k5LocIdeal S Wz m := fun y hy => ⟨Wz, hWzO, hy, Subset.rfl, hWzMem⟩
  have hRest := (hId p S Wz hWzO).2.2.2.2.2.2.2.2.2.2.1 m f (Wz ∩ V)
    (hWzO.inter hV) Set.inter_subset_left hLoc
  obtain ⟨W', hW'O, hzW', hW'sub, hW'm⟩ := hRest z ⟨hzW, hz⟩
  exact ⟨W', hW'O, hzW', Subset.trans hW'sub Set.inter_subset_right, hW'm⟩

private theorem d3_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  unfold k5Tube
  exact (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))

private theorem d3_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have heq : k5Overlap i j =
      (if i.1 ≠ j.1 then (fun z : P9Pt => z 4) ⁻¹' {c : ℂ | c ≠ 0} else Set.univ) ∩
      (if i.2 ≠ j.2 then (fun z : P9Pt => z 2) ⁻¹' {c : ℂ | c ≠ 0} else Set.univ) := by
    ext z; by_cases h1 : i.1 ≠ j.1 <;> by_cases h2 : i.2 ≠ j.2 <;> simp [k5Overlap, h1, h2]
  rw [heq]
  exact IsOpen.inter (by split_ifs; exact isOpen_ne.preimage (continuous_apply (4 : Fin 5)); exact isOpen_univ)
    (by split_ifs; exact isOpen_ne.preimage (continuous_apply (2 : Fin 5)); exact isOpen_univ)

private theorem d3_isOpen_supplementTubeOverlap (hCont : T_5_flat_charts_contact)
    (δ R : ℝ) (i j : K5Chart) : IsOpen (supplementTubeOverlap δ R i j) := by
  have hc : ContinuousOn (k5Transition i j) (k5Overlap i j) :=
    fun z hz => (hCont.1 i j z hz).1.continuousAt.continuousWithinAt
  have heq : supplementTubeOverlap δ R i j =
      k5Tube δ R ∩ (k5Overlap i j ∩ (k5Transition i j) ⁻¹' k5Tube δ R) := by
    ext z; simp only [supplementTubeOverlap, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  rw [heq]
  exact (d3_isOpen_k5Tube δ R).inter
    (hc.isOpen_inter_preimage (d3_isOpen_k5Overlap i j) (d3_isOpen_k5Tube δ R))

private theorem d3_isOpen_ft13TripleTube (δ R : ℝ) (i j k : K5Chart) :
    IsOpen (ft13TripleTube δ R i j k) := by
  have heq : ft13TripleTube δ R i j k =
      k5Tube δ R ∩
        (({w : P9Pt | ‖w 2‖ < R} ∩
          (if k.2 ≠ j.2 ∨ k.2 ≠ i.2 then {w : P9Pt | R⁻¹ < ‖w 2‖} else Set.univ)) ∩
         ({w : P9Pt | ‖w 4‖ < R} ∩
          (if k.1 ≠ j.1 ∨ k.1 ≠ i.1 then {w : P9Pt | R⁻¹ < ‖w 4‖} else Set.univ))) := by
    ext w
    by_cases h1 : k.2 ≠ j.2 ∨ k.2 ≠ i.2 <;> by_cases h2 : k.1 ≠ j.1 ∨ k.1 ≠ i.1 <;>
      simp [ft13TripleTube, p1p1Overlap3, p1p1Domain, h1, h2, and_assoc] <;> tauto
  rw [heq]
  exact (d3_isOpen_k5Tube δ R).inter
    (IsOpen.inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
        (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (2 : Fin 5))); exact isOpen_univ))
      ((isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const).inter
        (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5))); exact isOpen_univ)))

private theorem d3_supplementTubeOverlap_mono {δ₁ δ₂ R₁ R₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) (i j : K5Chart) :
    supplementTubeOverlap δ₁ R₁ i j ⊆ supplementTubeOverlap δ₂ R₂ i j := fun _ hz =>
  ⟨⟨lt_of_lt_of_le hz.1.1 hδ, lt_of_lt_of_le hz.1.2.1 hδ, lt_of_lt_of_le hz.1.2.2.1 hδ,
      lt_of_lt_of_le hz.1.2.2.2.1 hR, lt_of_lt_of_le hz.1.2.2.2.2 hR⟩,
   hz.2.1,
   ⟨lt_of_lt_of_le hz.2.2.1 hδ, lt_of_lt_of_le hz.2.2.2.1 hδ, lt_of_lt_of_le hz.2.2.2.2.1 hδ,
      lt_of_lt_of_le hz.2.2.2.2.2.1 hR, lt_of_lt_of_le hz.2.2.2.2.2.2 hR⟩⟩

private theorem d3_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨lt_of_lt_of_le hz.1 hδ, lt_of_lt_of_le hz.2.1 hδ, lt_of_lt_of_le hz.2.2.1 hδ,
   lt_of_lt_of_le hz.2.2.2.1 hR, lt_of_lt_of_le hz.2.2.2.2 hR⟩

private theorem d3_supplementTubeOverlap_swap (hCoc : T_5_flat_charts_cocycle)
    (δ R : ℝ) (i j : K5Chart) :
    MapsTo (k5Transition i j) (supplementTubeOverlap δ R i j) (supplementTubeOverlap δ R j i) :=
  fun _ hz => ⟨hz.2.2, (hCoc.2.1 i j _ hz.2.1).1, by rw [(hCoc.2.1 i j _ hz.2.1).2]; exact hz.1⟩

private theorem d3_compactModelSkyOverlap_sub_supplement
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) (i j : K5Chart) :
    {z | CompactModelSkyOverlap i j z} ⊆ supplementTubeOverlap δ R i j := fun z hz =>
  ⟨⟨by simpa [hz.1.1.1] using hδ, by simpa [hz.1.1.2.1] using hδ,
      by simpa [hz.1.1.2.2] using hδ, lt_of_le_of_lt hz.1.2.1 hR, lt_of_le_of_lt hz.1.2.2 hR⟩,
    hz.2.1,
    ⟨by simpa [hz.2.2.1.1] using hδ, by simpa [hz.2.2.1.2.1] using hδ,
      by simpa [hz.2.2.1.2.2] using hδ, lt_of_le_of_lt hz.2.2.2.1 hR, lt_of_le_of_lt hz.2.2.2.2 hR⟩⟩

private theorem d3_supplement_sub_ft13OverlapTube {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) :
    supplementTubeOverlap δ r i j ⊆ ft13OverlapTube δ r i j := by
  intro z hz
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  refine ⟨hz.1, ⟨hz.1.2.2.2.1, fun hne => ?_⟩, ⟨hz.1.2.2.2.2, fun hne => ?_⟩⟩
  · have h2 : i.2 ≠ j.2 := hne
    have hz2ne : z 2 ≠ 0 := hz.2.1.2 h2
    have htr := hz.2.2.2.2.2.1
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_inv] at h2 htr
    all_goals first | exact absurd rfl h2 | exact (inv_lt_comm₀ hrpos (norm_pos_iff.mpr hz2ne)).mpr htr
  · have h1 : i.1 ≠ j.1 := hne
    have hz4ne : z 4 ≠ 0 := hz.2.1.1 h1
    have htr := hz.2.2.2.2.2.2
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, norm_inv] at h1 htr
    all_goals first | exact absurd rfl h1 | exact (inv_lt_comm₀ hrpos (norm_pos_iff.mpr hz4ne)).mpr htr

private theorem d3_k5Transition_an (_hCont : T_5_flat_charts_contact)
    (i j : K5Chart) {U : Set P9Pt} (hsub : U ⊆ k5Overlap i j) (q : Fin 5) :
    AnalyticOnNhd ℂ (fun z => k5Transition i j z q) U := by
  intro z hz
  have hov := hsub hz
  have hKappa : ∀ (y : P9Pt → P9Pt), (∀ s, AnalyticAt ℂ (fun w => y w s) z) → y z 2 ≠ 0 →
      ∀ s, AnalyticAt ℂ (fun w => k5FlipKappa (y w) s) z := by
    intro y hy h2 s
    fin_cases s
    · exact hy 1
    · exact hy 0
    · exact d3_an_inv (hy 2) h2
    · exact d3_an_div (hy 3) (hy 2) h2
    · exact hy 4
  have hPi : ∀ (y : P9Pt → P9Pt), (∀ s, AnalyticAt ℂ (fun w => y w s) z) → y z 4 ≠ 0 →
      ∀ s, AnalyticAt ℂ (fun w => k5FlipPi (y w) s) z := by
    intro y hy h4 s
    fin_cases s
    · exact d3_an_div (hy 0) (hy 4) h4
    · exact d3_an_div (hy 1) (hy 4) h4
    · exact hy 2
    · exact d3_an_neg (d3_an_add (d3_an_add (hy 0) (d3_an_mul (hy 2) (hy 1))) (d3_an_mul (hy 4) (hy 3)))
    · exact d3_an_inv (hy 4) h4
  let y : P9Pt → P9Pt := fun w => if i.2 = j.2 then w else k5FlipKappa w
  have hy_an : ∀ s, AnalyticAt ℂ (fun w => y w s) z := by
    by_cases h2 : i.2 = j.2
    · simp only [y, h2, ↓reduceIte]; intro s; exact d3_an_proj s z
    · simp only [y, h2, ↓reduceIte]
      exact hKappa id (fun s => d3_an_proj s z) (hov.2 h2)
  have hy4 : y z 4 = z 4 := by by_cases h2 : i.2 = j.2 <;> simp [y, h2, k5FlipKappa]
  by_cases h1 : i.1 = j.1
  · have heq : (fun w => k5Transition i j w q) = fun w => y w q := funext fun w => by simp [k5Transition, y, h1]
    rw [heq]; exact hy_an q
  · have heq : (fun w => k5Transition i j w q) = fun w => k5FlipPi (y w) q := funext fun w => by simp [k5Transition, y, h1]
    rw [heq]; exact hPi y hy_an (by rw [hy4]; exact hov.1 h1) q

private theorem d3_finite_contact_has_tube_overlap
    {N : ℕ} {C : GenerationStage N} (hFC : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, supplementTubeOverlap δ R i j ⊆ C.overlap i j) := by
  obtain ⟨δ₁, R₁, hδ₁, h1R₁, hT1⟩ := hFC.1
  let R₂ : ℝ := (1 + R₁) / 2
  have h1R₂ : 1 < R₂ := by simp only [R₂]; linarith
  have hR₂R₁ : R₂ < R₁ := by simp only [R₂]; linarith
  have hR₂pos : 0 < R₂ := lt_trans zero_lt_one h1R₂
  have hpair : ∀ p : K5Chart × K5Chart, ∃ ε > (0 : ℝ),
      ∀ w ∈ supplementTubeOverlap ε R₂ p.1 p.2, w ∈ C.overlap p.1 p.2 := by
    intro ⟨i, j⟩
    let K : Set P9Pt :=
      {z | z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧ ‖z 2‖ ≤ R₂ ∧ ‖z 4‖ ≤ R₂ ∧
        (i.2 ≠ j.2 → R₂⁻¹ ≤ ‖z 2‖) ∧ (i.1 ≠ j.1 → R₂⁻¹ ≤ ‖z 4‖)}
    have hK_comp : IsCompact K := by
      have hsub : K ⊆ Metric.closedBall (0 : P9Pt) R₂ := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_of_lt hR₂pos)]
        intro k; fin_cases k
        · simp [hz.1, le_of_lt hR₂pos]
        · simp [hz.2.1, le_of_lt hR₂pos]
        · exact hz.2.2.2.1
        · simp [hz.2.2.1, le_of_lt hR₂pos]
        · exact hz.2.2.2.2.1
      have hcl : IsClosed K := by
        have heq : K =
            {z : P9Pt | z 0 = 0} ∩ ({z : P9Pt | z 1 = 0} ∩ ({z : P9Pt | z 3 = 0} ∩
              ({z : P9Pt | ‖z 2‖ ≤ R₂} ∩ ({z : P9Pt | ‖z 4‖ ≤ R₂} ∩
                ((if i.2 ≠ j.2 then {z : P9Pt | R₂⁻¹ ≤ ‖z 2‖} else Set.univ) ∩
                 (if i.1 ≠ j.1 then {z : P9Pt | R₂⁻¹ ≤ ‖z 4‖} else Set.univ)))))) := by
          ext z; by_cases h1 : i.2 ≠ j.2 <;> by_cases h2 : i.1 ≠ j.1 <;> simp [K, h1, h2]
        rw [heq]
        exact (isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
          ((isClosed_eq (continuous_apply (1 : Fin 5)) continuous_const).inter
            ((isClosed_eq (continuous_apply (3 : Fin 5)) continuous_const).inter
              ((isClosed_le (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
                ((isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const).inter
                  (IsClosed.inter
                    (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (2 : Fin 5))); exact isClosed_univ)
                    (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5))); exact isClosed_univ))))))
      exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
    have hK_sub : K ⊆ C.overlap i j := by
      intro z hz
      have hsky : z ∈ k5Sky := ⟨hz.1, hz.2.1, hz.2.2.1⟩
      have hci : z ∈ C.chart i := hT1 i ⟨by simpa [hz.1] using hδ₁, by simpa [hz.2.1] using hδ₁,
        by simpa [hz.2.2.1] using hδ₁, lt_of_le_of_lt hz.2.2.2.1 hR₂R₁, lt_of_le_of_lt hz.2.2.2.2.1 hR₂R₁⟩
      have hov : z ∈ k5Overlap i j :=
        ⟨fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR₂pos) (hz.2.2.2.2.2.2 h))),
         fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR₂pos) (hz.2.2.2.2.2.1 h)))⟩
      have hcj : k5Transition i j z ∈ C.chart j := by
        apply hT1 j
        have hi2 : i.2 ≠ j.2 → ‖(z 2)⁻¹‖ ≤ R₂ := fun h => by
          rw [norm_inv]; exact (inv_le_comm₀ (norm_pos_iff.mpr (hov.2 h)) hR₂pos).mpr (hz.2.2.2.2.2.1 h)
        have hi4 : i.1 ≠ j.1 → ‖(z 4)⁻¹‖ ≤ R₂ := fun h => by
          rw [norm_inv]; exact (inv_le_comm₀ (norm_pos_iff.mpr (hov.1 h)) hR₂pos).mpr (hz.2.2.2.2.2.2 h)
        rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
        cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
          simp only [k5Transition, k5FlipPi, k5FlipKappa, k5Tube, Set.mem_ofPred_eq,
            ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            hz.1, hz.2.1, hz.2.2.1, zero_div, mul_zero, add_zero, neg_zero, norm_zero]
        all_goals
          refine ⟨hδ₁, hδ₁, hδ₁, ?_, ?_⟩
          · first | exact lt_of_le_of_lt hz.2.2.2.1 hR₂R₁ | exact lt_of_le_of_lt (hi2 (by decide)) hR₂R₁
          · first | exact lt_of_le_of_lt hz.2.2.2.2.1 hR₂R₁ | exact lt_of_le_of_lt (hi4 (by decide)) hR₂R₁
      exact hFC.2.2.2.1 i j z hci hsky hov hcj
    have hloc : ∀ z ∈ K, ∃ r > (0 : ℝ), Metric.ball z (2 * r) ⊆ C.overlap i j := by
      intro z hz
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hFC.2.1 i j).1 z (hK_sub hz)
      exact ⟨η / 2, half_pos hη, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball⟩
    classical
    choose r hr hball using hloc
    obtain ⟨t, -, ht⟩ := hK_comp.elim_nhds_subcover
      (fun z => if hz : z ∈ K then Metric.ball z (r z hz) else ∅)
      (fun z hz => by simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (hr z hz))
    by_cases htE : t.Nonempty
    · let ε := t.inf' htE (fun z => if hz : z ∈ K then r z hz else 1)
      have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun z _ => by
        by_cases hz : z ∈ K
        · simp only [hz, ↓reduceDIte]; exact hr z hz
        · simp only [hz, ↓reduceDIte]; exact zero_lt_one
      refine ⟨ε, hε, fun w hw => ?_⟩
      let z0 : P9Pt := ![0, 0, w 2, 0, w 4]
      have hz0K : z0 ∈ K := by
        have hft := d3_supplement_sub_ft13OverlapTube h1R₂ i j hw
        refine ⟨rfl, rfl, rfl, le_of_lt hw.1.2.2.2.1, le_of_lt hw.1.2.2.2.2,
          fun h => le_of_lt (hft.2.1.2 h), fun h => le_of_lt (hft.2.2.2 h)⟩
      obtain ⟨z1, hz1t, hz0b⟩ := Set.mem_iUnion₂.mp (ht hz0K)
      by_cases hz1K : z1 ∈ K
      · simp only [hz1K, ↓reduceDIte] at hz0b
        have hε_le : ε ≤ r z1 hz1K := by
          have := Finset.inf'_le (f := fun z => if hz : z ∈ K then r z hz else 1) hz1t
          simpa only [hz1K, ↓reduceDIte] using this
        have hdw : dist w z0 < ε := by
          rw [dist_pi_lt_iff hε]; intro k; fin_cases k
          · simpa [z0] using hw.1.1
          · simpa [z0] using hw.1.2.1
          · simpa [z0] using hε
          · simpa [z0] using hw.1.2.2.1
          · simpa [z0] using hε
        exact hball z1 hz1K (by
          rw [Metric.mem_ball]; have h1 := Metric.mem_ball.mp hz0b
          calc dist w z1 ≤ dist w z0 + dist z0 z1 := dist_triangle w z0 z1
            _ < ε + r z1 hz1K := add_lt_add hdw h1
            _ ≤ 2 * r z1 hz1K := by linarith)
      · simp only [hz1K, ↓reduceDIte] at hz0b; exact False.elim hz0b
    · rw [Finset.not_nonempty_iff_eq_empty] at htE; subst htE
      refine ⟨1, zero_lt_one, fun w hw => ?_⟩
      let z0 : P9Pt := ![0, 0, w 2, 0, w 4]
      have hz0K : z0 ∈ K := by
        have hft := d3_supplement_sub_ft13OverlapTube h1R₂ i j hw
        refine ⟨rfl, rfl, rfl, le_of_lt hw.1.2.2.2.1, le_of_lt hw.1.2.2.2.2,
          fun h => le_of_lt (hft.2.1.2 h), fun h => le_of_lt (hft.2.2.2 h)⟩
      have := ht hz0K; simp at this
  choose ε hε hεok using hpair
  let δ := min δ₁ (Finset.univ.inf' Finset.univ_nonempty ε)
  have hδ : 0 < δ := lt_min hδ₁ ((Finset.lt_inf'_iff _).mpr fun p _ => hε p)
  refine ⟨δ, R₂, hδ, h1R₂, fun i z hz => hT1 i ⟨lt_of_lt_of_le hz.1 (min_le_left _ _),
      lt_of_lt_of_le hz.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
      lt_trans hz.2.2.2.1 hR₂R₁, lt_trans hz.2.2.2.2 hR₂R₁⟩,
    fun i j w hw => hεok (i, j) w (d3_supplementTubeOverlap_mono
      (le_trans (min_le_right _ _) (Finset.inf'_le ε (Finset.mem_univ (i, j)))) le_rfl i j hw)⟩

private theorem d3_tripleTube_maps_to_supplement (hCoc : T_5_flat_charts_cocycle)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) :
    ∃ δ_t R_t : ℝ, 0 < δ_t ∧ 1 < R_t ∧ R_t < R ∧
      ∀ i j k : K5Chart, ∀ w ∈ ft13TripleTube (2 * δ_t) ((R_t + R) / 2) i j k,
        w ∈ k5Overlap k i ∧ w ∈ k5Overlap k j ∧
        k5Transition k i w ∈ supplementTubeOverlap δ R i j ∧
        k5Transition k i w ∈ supplementTubeOverlap δ R i k ∧
        k5Transition k j w ∈ supplementTubeOverlap δ R j k := by
  let R_t : ℝ := (1 + R) / 2
  let R' : ℝ := (R_t + R) / 2
  have h1Rt : 1 < R_t := by simp only [R_t]; linarith
  have hRtR : R_t < R := by simp only [R_t]; linarith
  have h1R' : 1 < R' := by simp only [R']; linarith
  have hR'R : R' < R := by simp only [R']; linarith
  have hR'pos : 0 < R' := lt_trans zero_lt_one h1R'
  have hR'ge1 : 1 ≤ R' := le_of_lt h1R'
  let δ_t : ℝ := δ / (16 * R' ^ 2)
  have hδ_t : 0 < δ_t := div_pos hδ (by positivity)
  have h6lt : 3 * R' ^ 2 * (2 * δ_t) < δ := by
    have : 2 * δ_t * (8 * R' ^ 2) = δ := by simp only [δ_t]; field_simp; ring
    have hpos : 0 < R' ^ 2 * δ_t := by positivity
    linarith
  have hR'2 : 1 ≤ R' ^ 2 := by nlinarith
  have h2δ_lt : 2 * δ_t < δ := by nlinarith
  have h2Rδ_lt : R' * (2 * δ_t) < δ := by nlinarith
  refine ⟨δ_t, R_t, hδ_t, h1Rt, hRtR, fun i j k w hw => ?_⟩
  have hki : w ∈ k5Overlap k i :=
    ⟨fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hR'pos) (hw.2.2.2 (Or.inr h)))),
     fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hR'pos) (hw.2.1.2 (Or.inr h))))⟩
  have hkj : w ∈ k5Overlap k j :=
    ⟨fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hR'pos) (hw.2.2.2 (Or.inl h)))),
     fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hR'pos) (hw.2.1.2 (Or.inl h))))⟩
  have htube : ∀ a : K5Chart, (k.2 ≠ a.2 → R'⁻¹ < ‖w 2‖) → (k.1 ≠ a.1 → R'⁻¹ < ‖w 4‖) →
      k5Transition k a w ∈ k5Tube δ R := by
    intro a ha2 ha4
    have hi2 : k.2 ≠ a.2 → ‖(w 2)⁻¹‖ < R' := fun h => by
      rw [norm_inv]; exact (inv_lt_comm₀ hR'pos (lt_trans (inv_pos.mpr hR'pos) (ha2 h))).mp (ha2 h)
    have hi4 : k.1 ≠ a.1 → ‖(w 4)⁻¹‖ < R' := fun h => by
      rw [norm_inv]; exact (inv_lt_comm₀ hR'pos (lt_trans (inv_pos.mpr hR'pos) (ha4 h))).mp (ha4 h)
    have hdivR : ∀ (u v : ℂ), ‖u‖ < 2 * δ_t → ‖v⁻¹‖ < R' → ‖u / v‖ < R' * (2 * δ_t) := fun u v hu hv => by
      rw [div_eq_mul_inv, norm_mul]
      calc ‖u‖ * ‖v⁻¹‖ < (2 * δ_t) * R' := mul_lt_mul'' hu hv (norm_nonneg _) (norm_nonneg _)
        _ = R' * (2 * δ_t) := mul_comm _ _
    let y : P9Pt := if k.2 = a.2 then w else k5FlipKappa w
    have hy4 : y 4 = w 4 := by by_cases h2 : k.2 = a.2 <;> simp [y, h2, k5FlipKappa]
    have hy_bd : ‖y 0‖ < 2 * δ_t ∧ ‖y 1‖ < 2 * δ_t ∧ ‖y 3‖ < R' * (2 * δ_t) ∧ ‖y 2‖ < R' ∧ ‖y 4‖ < R' := by
      by_cases h2 : k.2 = a.2
      · simp only [y, h2, ↓reduceIte]
        exact ⟨hw.1.1, hw.1.2.1, lt_of_lt_of_le hw.1.2.2.1 (by nlinarith), hw.1.2.2.2.1, hw.1.2.2.2.2⟩
      · simp only [y, h2, ↓reduceIte, k5FlipKappa, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        exact ⟨hw.1.2.1, hw.1.1, hdivR _ _ hw.1.2.2.1 (hi2 h2), hi2 h2, hw.1.2.2.2.2⟩
    unfold k5Transition; dsimp only
    change (if k.1 = a.1 then y else k5FlipPi y) ∈ k5Tube δ R
    by_cases h1 : k.1 = a.1
    · simp only [h1, ↓reduceIte]
      exact ⟨lt_trans hy_bd.1 h2δ_lt, lt_trans hy_bd.2.1 h2δ_lt, lt_trans hy_bd.2.2.1 h2Rδ_lt,
        lt_trans hy_bd.2.2.2.1 hR'R, lt_trans hy_bd.2.2.2.2 hR'R⟩
    · simp only [h1, ↓reduceIte, k5FlipPi, k5Tube, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hy4inv : ‖(y 4)⁻¹‖ < R' := by rw [hy4]; exact hi4 h1
      refine ⟨lt_trans (hdivR _ _ hy_bd.1 hy4inv) h2Rδ_lt,
        lt_trans (hdivR _ _ hy_bd.2.1 hy4inv) h2Rδ_lt, ?_,
        lt_trans hy_bd.2.2.2.1 hR'R, lt_trans hy4inv hR'R⟩
      rw [norm_neg]
      have h1' := norm_add_le (y 0 + y 2 * y 1) (y 4 * y 3)
      have h2' := norm_add_le (y 0) (y 2 * y 1)
      rw [norm_mul] at h1' h2'
      have hm1 : ‖y 2‖ * ‖y 1‖ ≤ R' * (2 * δ_t) :=
        mul_le_mul (le_of_lt hy_bd.2.2.2.1) (le_of_lt hy_bd.2.1) (norm_nonneg _) (le_of_lt hR'pos)
      have hm2 : ‖y 4‖ * ‖y 3‖ ≤ R' * (R' * (2 * δ_t)) :=
        mul_le_mul (le_of_lt hy_bd.2.2.2.2) (le_of_lt hy_bd.2.2.1) (norm_nonneg _) (le_of_lt hR'pos)
      have h3' : ‖y 0‖ + ‖y 2‖ * ‖y 1‖ + ‖y 4‖ * ‖y 3‖ < 3 * R' ^ 2 * (2 * δ_t) := by
        have h0s : ‖y 0‖ < R' ^ 2 * (2 * δ_t) := lt_of_lt_of_le hy_bd.1 (by nlinarith)
        have hRle : R' ≤ R' ^ 2 := by nlinarith [h1R']
        have h1s : ‖y 2‖ * ‖y 1‖ ≤ R' ^ 2 * (2 * δ_t) := by nlinarith [hm1, hRle, hδ_t]
        have h2s : ‖y 4‖ * ‖y 3‖ ≤ R' ^ 2 * (2 * δ_t) := by nlinarith [hm2]
        linarith
      linarith
  have hti : k5Transition k i w ∈ k5Tube δ R := htube i (fun h => hw.2.1.2 (Or.inr h)) (fun h => hw.2.2.2 (Or.inr h))
  have htj : k5Transition k j w ∈ k5Tube δ R := htube j (fun h => hw.2.1.2 (Or.inl h)) (fun h => hw.2.2.2 (Or.inl h))
  have htk : w ∈ k5Tube δ R :=
    ⟨lt_trans hw.1.1 h2δ_lt, lt_trans hw.1.2.1 h2δ_lt, lt_trans hw.1.2.2.1 h2δ_lt,
      lt_trans hw.1.2.2.2.1 hR'R, lt_trans hw.1.2.2.2.2 hR'R⟩
  have hcoc_ij := hCoc.2.2.1 i k j (k5Transition k i w) (hCoc.2.1 k i w hki).1
    (by rw [(hCoc.2.1 k i w hki).2]; exact hkj)
  refine ⟨hki, hkj, ⟨hti, hcoc_ij.1, by rw [← hcoc_ij.2.1, (hCoc.2.1 k i w hki).2]; exact htj⟩,
    ⟨hti, (hCoc.2.1 k i w hki).1, by rw [(hCoc.2.1 k i w hki).2]; exact htk⟩,
    ⟨htj, (hCoc.2.1 k j w hkj).1, by rw [(hCoc.2.1 k j w hkj).2]; exact htk⟩⟩

/-! ## Section 2: Contact Point Residue, Involution, Inversion, All-Pairs, and Composition Jets -/

private theorem d3_residue_generationPointFromLog (N : ℕ) (h : ℕ → P9Pt → ℂ)
    (i j : K5Chart) (z : P9Pt) (q : Fin 5) :
    residue N (generationPointFromLog N h i j z q) = k5Transition i j z q := by
  have hres_act : ∀ (f : P9Pt → JetAlgebra N) (w : P9Pt),
      residue N (generationLogAction N h f w) = 0 := by
    intro f w; unfold generationLogAction
    rw [map_sum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_sum]; refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_range_succ']
  have htail : ∑ n ∈ Finset.range N,
      residue N (algebraMap ℂ _ (((-1 : ℂ) ^ (n + 1)) / ((n + 1).factorial : ℂ)) *
        ((generationLogAction N h)^[n + 1]) (fun w => algebraMap ℂ _ (w q)) (k5Transition i j z)) = 0 :=
    Finset.sum_eq_zero fun n _ => by rw [map_mul, Function.iterate_succ_apply', hres_act, mul_zero]
  rw [htail, zero_add, map_mul, (residue N).commutes, Function.iterate_zero_apply, (residue N).commutes]
  simp

private theorem d3_contact_point_residue_flat (hCoc : T_5_flat_charts_cocycle)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {M : ℕ} {P : GenerationPresentation} {C : GenerationStage M}
    (hInd : ∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (hFC : IsFiniteContactStage C)
    (hFromLog : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog M (C.logCoeff i j) i j z q)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) (hzO : z ∈ k5Overlap i j) :
    (fun q => residue M (C.point i j z q)) = k5Transition i j z := by
  by_cases heq : i = j
  · subst heq; ext q
    rw [(hFC.2.2.1 i).2 z ((hFC.2.1 i i).2 hz) q, (residue M).commutes, (hCoc.1 i z).2.1]; rfl
  · by_cases hi : P.independent i j
    · ext q; rw [hFromLog i j hi z hz q, d3_residue_generationPointFromLog]
    · have hji : P.independent j i := (hInd j i (Ne.symm heq)).mpr hi
      let w : P9Pt := fun q => residue M (C.point i j z q)
      have hwOv : w ∈ C.overlap j i := (hFC.2.2.2.2.2.1 i j z hz).1
      have hcomp_res : ∀ q : Fin 5, k5Transition j i w q = z q := by
        intro q
        have hc := congrArg (residue M) ((hFC.2.2.2.2.2.1 i j z hz).2 q)
        rw [(residue M).commutes] at hc
        have hlhs : residue M (generationPointComp M (C.point j i) (C.point i j) z q) =
            residue M (C.point j i w q) := by
          unfold generationPointComp
          rw [d3_residue_jetTrunc hTrunc, d3_jetLift_zero]
          congr 2; ext s; exact d3_jetLift_zero M _
        rw [hlhs, hFromLog j i hji w hwOv q, d3_residue_generationPointFromLog] at hc
        exact hc
      have hwO : w ∈ k5Overlap j i := by
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · have hz4 : z 4 ≠ 0 := hzO.1 (Ne.symm h1)
          have h4 := hcomp_res 4
          rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
          cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
            simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
              Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h1 h4
          all_goals first | exact absurd rfl h1 | exact fun hw4 => hz4 (by rw [← h4, hw4, inv_zero])
        · have hz2 : z 2 ≠ 0 := hzO.2 (Ne.symm h2)
          have h2' := hcomp_res 2
          rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
          cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
            simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2 h2'
          all_goals first | exact absurd rfl h2 | exact fun hw2 => hz2 (by rw [← h2', hw2, inv_zero])
      have htr_w : k5Transition j i w = z := funext hcomp_res
      have h1 := (hCoc.2.1 j i w hwO).2
      rw [htr_w] at h1; exact h1.symm

private theorem d3_involution_point_eq_id (hOsg : T_holo_osgood) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    {M : ℕ} {U : Set P9Pt} (hU : IsOpen U) (f : P9Pt → Fin 5 → JetAlgebra M)
    (hHol : ∀ q : Fin 5, JetHolomorphicOn M (fun z => f z q) U)
    (hRes : ∀ z ∈ U, (fun q => residue M (f z q)) = z)
    (hInv : ∀ z ∈ U, ∀ q : Fin 5, generationPointComp M f f z q = algebraMap ℂ _ (z q)) :
    ∀ z ∈ U, ∀ q : Fin 5, f z q = algebraMap ℂ _ (z q) := by
  have hcoef : ∀ L ≤ M, ∀ z ∈ U, ∀ q : Fin 5,
      jetCoeff M (f z q) L = if L = 0 then z q else 0 := by
    intro L
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro hLM
      cases L with
      | zero => intro z hz q; simp only [↓reduceIte]; rw [← d3_residue_eq_jetCoeff_zero]; exact congrFun (hRes z hz) q
      | succ l =>
        intro z hz q
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hprev : ∀ m ≤ l, ∀ w ∈ U, ∀ s : Fin 5,
            jetCoeff M (f w s) m = if m = 0 then w s else 0 :=
          fun m hm => ih m (Nat.lt_succ_of_le hm) (by omega)
        have hlift_eq : ∀ w ∈ U, ∀ s : Fin 5, ∀ ε : ℂ,
            jetLift M (f w s) ε = w s + ε ^ (l + 1) *
              ∑ r ∈ Finset.range (M - l), jetCoeff M (f w s) (l + 1 + r) * ε ^ r := by
          intro w hw s ε
          rw [d3_jetLift_eq_sum]
          have hsplit : M + 1 = (l + 1) + (M - l) := by omega
          rw [hsplit, Finset.sum_range_add]
          have hhead : ∑ k ∈ Finset.range (l + 1), jetCoeff M (f w s) k * ε ^ k = w s := by
            rw [Finset.sum_range_succ']
            have hz0 : ∑ k ∈ Finset.range l, jetCoeff M (f w s) (k + 1) * ε ^ (k + 1) = 0 :=
              Finset.sum_eq_zero fun k hk => by
                rw [hprev (k + 1) (by rw [Finset.mem_range] at hk; omega) w hw s]; simp
            rw [hz0, zero_add, hprev 0 (Nat.zero_le l) w hw s]; simp
          rw [hhead, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring
        let g : ℂ → P9Pt := fun ε s => jetLift M (f z s) ε
        have hg0 : g 0 = z := by
          ext s; simp only [g]; rw [hlift_eq z hz s 0, zero_pow (Nat.succ_ne_zero l), zero_mul, add_zero]
        have hg_an : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => g ε s) 0 := fun s => by
          simp_rw [g, d3_jetLift_eq_sum]
          exact d3_an_finset_sum _ _ fun k _ => d3_an_mul analyticAt_const (d3_an_pow_id k 0)
        have hg_cont : ContinuousAt g 0 := (d3_an_pi hg_an).continuousAt
        let S : ℂ → ℂ := fun ε =>
          ∑ r ∈ Finset.range (M - l), jetCoeff M (f z q) (l + 1 + r) * ε ^ r +
          ∑ r ∈ Finset.range (M - l), jetCoeff M (f (g ε) q) (l + 1 + r) * ε ^ r
        have hcomp_ev : (fun ε => jetLift M (f (g ε) q) ε) =ᶠ[𝓝 (0 : ℂ)]
            (fun ε => z q + ε ^ (l + 1) * S ε) := by
          filter_upwards [hg_cont.preimage_mem_nhds (by rw [hg0]; exact hU.mem_nhds hz)] with ε hε
          rw [hlift_eq (g ε) hε q ε]
          change jetLift M (f z q) ε + _ = _
          rw [hlift_eq z hz q ε]; simp only [S]; ring
        have hS_an : AnalyticAt ℂ S 0 :=
          d3_an_add
            (d3_an_finset_sum _ _ fun r _ => d3_an_mul analyticAt_const (d3_an_pow_id r 0))
            (d3_an_finset_sum _ _ fun r hr => d3_an_mul
              (d3_an_comp_of (d3_an_pi hg_an) (by
                rw [hg0]
                exact hOsg P9Pt U _ hU (hHol q (l + 1 + r)) z hz))
              (d3_an_pow_id r 0))
        have hS0 : S 0 = 2 * jetCoeff M (f z q) (l + 1) := by
          have hpos : 0 < M - l := by omega
          have hsum0 : ∀ a : P9Pt, ∑ r ∈ Finset.range (M - l), jetCoeff M (f a q) (l + 1 + r) * (0 : ℂ) ^ r =
              jetCoeff M (f a q) (l + 1) := by
            intro a
            rw [show M - l = (M - l - 1) + 1 by omega, Finset.sum_range_succ']
            have hz0 : ∑ k ∈ Finset.range (M - l - 1), jetCoeff M (f a q) (l + 1 + (k + 1)) * (0 : ℂ) ^ (k + 1) = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
            rw [hz0, zero_add, add_zero, pow_zero, mul_one]
          simp only [S, hg0, hsum0]; ring
        have hc := congrArg (fun a => jetCoeff M a (l + 1)) (hInv z hz q)
        rw [generationPointComp, hTrunc M _ (l + 1), (hBasic M).2.2.2.1 (z q) (l + 1)] at hc
        simp only [hLM, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hc
        rw [d3_ampTaylorCoeff_congr_eq hcomp_ev (l + 1),
          d3_ampTaylorCoeff_add_lin hTrunc hRing hBasic analyticAt_const (d3_an_mul (d3_an_pow_id (l + 1) 0) hS_an) (l + 1),
          d3_ampTaylorCoeff_const hTrunc hRing hBasic (z q) (l + 1),
          d3_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (l + 1) hS_an (l + 1)] at hc
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_refl, Nat.sub_self,
          zero_add, d3_ampTaylorCoeff_zero, hS0] at hc
        have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
        exact (mul_eq_zero.mp hc).resolve_left h2ne
  intro z hz q
  apply (hBasic M).2.2.2.2.2; intro L hLM
  rw [hcoef L hLM z hz q, (hBasic M).2.2.2.1 (z q) L]

/-- Inversion of `ContactNormalJetEq` on `supplementTubeOverlap δ R`: if `f₁ j i` and `f₂ j i`
agree modulo `𝓘_Q^{D + M*(M+1) + 1}` on `supplementTubeOverlap δ R j i` and `f_k j i ∘ f_k i j = id`
modulo `ε^{M+1}`, then `f₁ i j` and `f₂ i j` agree modulo `𝓘_Q^{D + 1}` on `supplementTubeOverlap δ R i j`. -/
private theorem d3_contact_point_inv_jet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M D : ℕ} {δ R : ℝ} (i j : K5Chart)
    (f₁ f₂ : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M)
    (hHol₁ : ∀ a b q, JetHolomorphicOn M (fun z => f₁ a b z q) (supplementTubeOverlap δ R a b))
    (hHol₂ : ∀ a b q, JetHolomorphicOn M (fun z => f₂ a b z q) (supplementTubeOverlap δ R a b))
    (hRes₁ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, (fun q => residue M (f₁ a b z q)) = k5Transition a b z)
    (hRes₂ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, (fun q => residue M (f₂ a b z q)) = k5Transition a b z)
    (hInv₁ : ∀ z ∈ supplementTubeOverlap δ R i j, ∀ q, generationPointComp M (f₁ j i) (f₁ i j) z q = algebraMap ℂ _ (z q))
    (hInv₂ : ∀ z ∈ supplementTubeOverlap δ R i j, ∀ q, generationPointComp M (f₂ j i) (f₂ i j) z q = algebraMap ℂ _ (z q))
    (hJI : ∀ q : Fin 5, ContactNormalJetEq M (D + M * (M + 1)) (supplementTubeOverlap δ R j i)
      (fun z => f₁ j i z q) (fun z => f₂ j i z q)) :
    ∀ q : Fin 5, ContactNormalJetEq M D (supplementTubeOverlap δ R i j)
      (fun z => f₁ i j z q) (fun z => f₂ i j z q) := by
  let U : Set P9Pt := supplementTubeOverlap δ R i j
  let V : Set P9Pt := supplementTubeOverlap δ R j i
  have hUopen : IsOpen U := d3_isOpen_supplementTubeOverlap hCont δ R i j
  have hVopen : IsOpen V := d3_isOpen_supplementTubeOverlap hCont δ R j i
  have hUmap : MapsTo (k5Transition i j) U V := d3_supplementTubeOverlap_swap hCoc δ R i j
  have hLiftAn : ∀ (f : P9Pt → Fin 5 → JetAlgebra M) (W : Set P9Pt), IsOpen W →
      (∀ q, JetHolomorphicOn M (fun z => f z q) W) →
      ∀ q, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => jetLift M (f u.2 q) u.1) (Set.univ ×ˢ W) := by
    intro f W hW hH q u hu
    simp_rw [d3_jetLift_eq_sum]
    exact d3_an_finset_sum _ _ fun k _ => d3_an_mul
      (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.2) (analyticAt_snd (p := u)) (hOsg P9Pt W _ hW (hH q k) u.2 hu.2))
      (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.1) (analyticAt_fst (p := u)) (d3_an_pow_id k u.1))
  have hg1_an := hLiftAn (f₁ j i) V hVopen (hHol₁ j i)
  have hg2_an := hLiftAn (f₂ j i) V hVopen (hHol₂ j i)
  have hy1_an := hLiftAn (f₁ i j) U hUopen (hHol₁ i j)
  have hy2_an := hLiftAn (f₂ i j) U hUopen (hHol₂ i j)
  -- Local proof at each `z₀ ∈ U` by induction on `L ≤ M`
  have hloc : ∀ z₀ ∈ U, ∀ L ≤ M, ∃ W : Set P9Pt, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ∀ l ≤ L, ∀ q : Fin 5, (fun z => jetCoeff M (f₁ i j z q - f₂ i j z q) l) ∈
        k5Ideal W (D + M * (M + 1) - L * (L + 1) + 1) := by
    intro z₀ hz₀ L
    induction L with
    | zero =>
      intro _
      refine ⟨U, hUopen, hz₀, Subset.rfl, fun l hl q => ?_⟩
      have hl0 : l = 0 := by omega
      subst hl0
      refine (hId 5 k5NormalIdx U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hUopen _) fun z hz => ?_
      rw [d3_jetCoeff_sub hBasic, ← d3_residue_eq_jetCoeff_zero, ← d3_residue_eq_jetCoeff_zero,
        congrFun (hRes₁ i j z hz) q, congrFun (hRes₂ i j z hz) q, sub_self]
    | succ l ih =>
      intro hlM
      obtain ⟨Wl, hWlO, hz₀Wl, hWlU, hIH⟩ := ih (by omega)
      let Dl : ℕ := D + M * (M + 1) - l * (l + 1)
      let Dnext : ℕ := D + M * (M + 1) - (l + 1) * (l + 2)
      have hDl_ge : l + 1 ≤ Dl := by
        have h1 : (l + 1) * (l + 2) ≤ M * (M + 1) := Nat.mul_le_mul hlM (by omega)
        have h2 : l * (l + 1) + (l + 1) ≤ (l + 1) * (l + 2) := by nlinarith
        omega
      have hDnext_le : Dnext ≤ Dl - (l + 1) := by
        have h1 : (l + 1) * (l + 2) = l * (l + 1) + 2 * (l + 1) := by ring
        omega
      let Δ : P9Pt → P9Pt := fun z s => jetCoeff M (f₁ i j z s - f₂ i j z s) (l + 1)
      have hΔ_an : ∀ s : Fin 5, AnalyticOnNhd ℂ (fun z => Δ z s) U := fun s z hz => by
        have heq : (fun w => Δ w s) = fun w => jetCoeff M (f₁ i j w s) (l + 1) - jetCoeff M (f₂ i j w s) (l + 1) :=
          funext fun w => d3_jetCoeff_sub hBasic M _ _ (l + 1)
        rw [heq]
        exact d3_an_sub (hOsg P9Pt U _ hUopen (hHol₁ i j s (l + 1)) z hz)
          (hOsg P9Pt U _ hUopen (hHol₂ i j s (l + 1)) z hz)
      let y₁ : ℂ × P9Pt → P9Pt := fun u s => jetLift M (f₁ i j u.2 s) u.1
      let y₂ : ℂ × P9Pt → P9Pt := fun u s => jetLift M (f₂ i j u.2 s) u.1
      let yt : ℂ × P9Pt → P9Pt := fun u s => y₁ u s - u.1 ^ (l + 1) * Δ u.2 s
      have hy0_eq : ∀ z ∈ U, y₁ (0, z) = k5Transition i j z ∧ y₂ (0, z) = k5Transition i j z ∧ yt (0, z) = k5Transition i j z := by
        intro z hz
        have h1 : y₁ (0, z) = k5Transition i j z := by ext s; simp [y₁, d3_jetLift_zero, congrFun (hRes₁ i j z hz) s]
        have h2 : y₂ (0, z) = k5Transition i j z := by ext s; simp [y₂, d3_jetLift_zero, congrFun (hRes₂ i j z hz) s]
        have ht : yt (0, z) = k5Transition i j z := by ext s; simp [yt, zero_pow (Nat.succ_ne_zero l), h1]
        exact ⟨h1, h2, ht⟩
      have hyt_an : ∀ s : Fin 5, AnalyticOnNhd ℂ (fun u => yt u s) (Set.univ ×ˢ U) := fun s u hu =>
        d3_an_sub (hy1_an s u hu) (d3_an_mul (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.1) (analyticAt_fst (p := u)) (d3_an_pow_id (l + 1) u.1))
          (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.2) (analyticAt_snd (p := u)) (hΔ_an s u.2 hu.2)))
      have hc_inV : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), y₁ u ∈ V ∧ yt u ∈ V ∧ y₂ u ∈ V := by
        have h1 := (d3_an_pi (f := y₁) fun s => hy1_an s (0, z₀) ⟨Set.mem_univ _, hz₀⟩).continuousAt.preimage_mem_nhds
          (by rw [(hy0_eq z₀ hz₀).1]; exact hVopen.mem_nhds (hUmap hz₀))
        have h2 := (d3_an_pi (f := yt) fun s => hyt_an s (0, z₀) ⟨Set.mem_univ _, hz₀⟩).continuousAt.preimage_mem_nhds
          (by rw [(hy0_eq z₀ hz₀).2.2]; exact hVopen.mem_nhds (hUmap hz₀))
        have h3 := (d3_an_pi (f := y₂) fun s => hy2_an s (0, z₀) ⟨Set.mem_univ _, hz₀⟩).continuousAt.preimage_mem_nhds
          (by rw [(hy0_eq z₀ hz₀).2.1]; exact hVopen.mem_nhds (hUmap hz₀))
        exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
      obtain ⟨r, hr, hr_ok⟩ := Metric.eventually_nhds_iff_ball.mp (hc_inV.and
        (continuous_snd.continuousAt.preimage_mem_nhds (hWlO.mem_nhds hz₀Wl)))
      let W : Set P9Pt := ball z₀ r
      have hWO : IsOpen W := isOpen_ball
      have hWWl : W ⊆ Wl := fun z hz => (hr_ok (0, z) (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr, Metric.mem_ball.mp hz⟩)).2
      have hWU : W ⊆ U := Subset.trans hWWl hWlU
      have hboxV : ∀ u ∈ ball (0 : ℂ) r ×ˢ W, y₁ u ∈ V ∧ yt u ∈ V ∧ y₂ u ∈ V := fun u hu =>
        (hr_ok u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)).1
      -- (a) `yt` and `y₂` match to order `(l + 1, Dl)` on `W`
      have hyt_jet : ∀ s : Fin 5, ∀ k ≤ l + 1,
          (fun z => ampTaylorCoeff (fun ε => yt (ε, z) s - y₂ (ε, z) s) k) ∈ k5Ideal W (Dl + 1) := by
        intro s k hk
        by_cases hkl : k ≤ l
        · refine (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _
            (d3_ideal_restrict hId hWO hWWl (hIH k hkl s)) fun z hz => ?_
          have hrew : (fun ε => yt (ε, z) s - y₂ (ε, z) s) =
              fun ε => (y₁ (ε, z) s - y₂ (ε, z) s) - ε ^ (l + 1) * Δ z s := funext fun ε => by simp [yt]; ring
          rw [hrew, d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
              (d3_an_sub (d3_an_slice_fst (hy1_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩))
                (d3_an_slice_fst (hy2_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
              (d3_an_mul (d3_an_pow_id (l + 1) 0) analyticAt_const) k,
            d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
              (d3_an_slice_fst (hy1_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩))
              (d3_an_slice_fst (hy2_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)) k]
          dsimp only
          rw [d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k (by omega),
            d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k (by omega),
            d3_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (l + 1) analyticAt_const k,
            d3_jetCoeff_sub hBasic]
          simp [show ¬(l + 1 ≤ k) by omega]
        · have heqk : k = l + 1 := by omega
          subst heqk
          refine (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hWO _) fun z hz => ?_
          have hrew : (fun ε => yt (ε, z) s - y₂ (ε, z) s) =
              fun ε => (y₁ (ε, z) s - y₂ (ε, z) s) - ε ^ (l + 1) * Δ z s := funext fun ε => by simp [yt]; ring
          rw [hrew, d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
              (d3_an_sub (d3_an_slice_fst (hy1_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩))
                (d3_an_slice_fst (hy2_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
              (d3_an_mul (d3_an_pow_id (l + 1) 0) analyticAt_const) (l + 1),
            d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
              (d3_an_slice_fst (hy1_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩))
              (d3_an_slice_fst (hy2_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)) (l + 1)]
          dsimp only
          rw [d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ (l + 1) hlM,
            d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ (l + 1) hlM,
            d3_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (l + 1) analyticAt_const (l + 1)]
          simp [Δ, d3_jetCoeff_sub hBasic, d3_ampTaylorCoeff_zero]
      -- (b) Compose `g₁` / `g₂` with `yt` / `y₂` via Engine Clause 3.2
      have hcomp_yt : ∀ a : Fin 5,
          (fun z => ampTaylorCoeff (fun ε => jetLift M (f₁ j i (yt (ε, z)) a) ε -
            jetLift M (f₂ j i (y₂ (ε, z)) a) ε) (l + 1)) ∈ k5Ideal W (Dnext + 1) := by
        intro a
        have hc := hEng.2.2.1.2 5 5 k5NormalIdx k5NormalIdx W V r (l + 1) Dl
          yt y₂ (fun u => jetLift M (f₁ j i u.2 a) u.1) (fun u => jetLift M (f₂ j i u.2 a) u.1)
          hWO hVopen hr hDl_ge
          (fun s => (hyt_an s).mono (prod_mono (Set.subset_univ _) hWU))
          (fun s => (hy2_an s).mono (prod_mono (Set.subset_univ _) hWU))
          (fun u hu => ⟨(hboxV u hu).2.1, (hboxV u hu).2.2⟩)
          (fun z hz => (hy0_eq z (hWU hz)).2.2.trans (hy0_eq z (hWU hz)).2.1.symm)
          (fun z hz hz0 s hs => by
            rw [(hy0_eq z (hWU hz)).2.2]
            have hsky : k5Transition i j z ∈ k5Sky := hCoc.2.2.2.1 i j z (hWU hz).2.1
              ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
            fin_cases s <;> simp [k5NormalIdx] at hs
            · exact hsky.1
            · exact hsky.2.1
            · exact hsky.2.2)
          hyt_jet
          ((hg1_an a).mono (prod_mono (Set.subset_univ _) Subset.rfl))
          ((hg2_an a).mono (prod_mono (Set.subset_univ _) Subset.rfl))
          (fun k hk => by
            refine (hId 5 k5NormalIdx V hVopen).2.2.2.2.2.2.2.2.2.1 _ _ _
              (hCalc.2.2.2.2.1 5 k5NormalIdx V hVopen _ (Nat.add_le_add_right (Nat.sub_le _ _) 1) (hJI a k (by omega)))
              fun w hw => ?_
            rw [d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
              (d3_an_slice_fst (hg1_an a (0, w) ⟨Set.mem_univ _, hw⟩))
              (d3_an_slice_fst (hg2_an a (0, w) ⟨Set.mem_univ _, hw⟩)) k]
            dsimp only
            rw [d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k (by omega),
              d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k (by omega),
              d3_jetCoeff_sub hBasic])
          (l + 1) le_rfl
        exact hCalc.2.2.2.2.1 5 k5NormalIdx W hWO _ (Nat.add_le_add_right hDnext_le 1) hc
      -- (c) Perturbation between `y₁` and `yt` gives `fderiv (k5Transition j i · a) (k5Transition i j z) (Δ z) ∈ k5Ideal W (Dnext + 1)`
      have hJΔ_mem : ∀ a : Fin 5,
          (fun z => fderiv ℂ (fun w => k5Transition j i w a) (k5Transition i j z) (Δ z)) ∈ k5Ideal W (Dnext + 1) := by
        intro a
        have hneg := (hId 5 k5NormalIdx W hWO).2.2.1 (Dnext + 1) _ _ (d3_ideal_zero hWO _) (hcomp_yt a) |>.2
        refine (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _ hneg fun z hz => ?_
        have hpert := (d3_ampTaylorCoeff_perturb hCalc hTrunc hRing hBasic (Δ z) (Nat.succ_pos l)
          (F := fun u : ℂ × P9Pt => jetLift M (f₁ j i u.2 a) u.1)
          (y := fun ε => yt (ε, z))
          (by rw [(hy0_eq z (hWU hz)).2.2]; exact hg1_an a (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩)
          (d3_an_pi fun s => d3_an_slice_fst (hyt_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩))).2
        have hrew_y1 : (fun ε => yt (ε, z) + ε ^ (l + 1) • Δ z) = fun ε => y₁ (ε, z) := by
          funext ε; ext s; simp [yt, smul_eq_mul]
        dsimp only at hpert
        have hpert_eq : (fun ε => jetLift M (f₁ j i (yt (ε, z) + ε ^ (l + 1) • Δ z) a) ε - jetLift M (f₁ j i (yt (ε, z)) a) ε) =
            fun ε => jetLift M (f₁ j i (y₁ (ε, z)) a) ε - jetLift M (f₁ j i (yt (ε, z)) a) ε := by
          funext ε; rw [congrFun hrew_y1 ε]
        rw [hpert_eq] at hpert
        have h0_nhds : (fun w => jetLift M (f₁ j i w a) 0) =ᶠ[𝓝 (yt (0, z))] (fun w => k5Transition j i w a) := by
          rw [(hy0_eq z (hWU hz)).2.2]
          filter_upwards [hVopen.mem_nhds (hUmap (hWU hz))] with w hw
          rw [d3_jetLift_zero, congrFun (hRes₁ j i w hw) a]
        rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) h0_nhds, (hy0_eq z (hWU hz)).2.2] at hpert
        have hinv1 := congrArg (fun u => jetCoeff M u (l + 1)) (hInv₁ z (hWU hz) a)
        have hinv2 := congrArg (fun u => jetCoeff M u (l + 1)) (hInv₂ z (hWU hz) a)
        rw [generationPointComp, hTrunc M _ (l + 1)] at hinv1 hinv2
        simp only [hlM, ↓reduceIte] at hinv1 hinv2
        have hA1 : AnalyticAt ℂ (fun ε => jetLift M (f₁ j i (y₁ (ε, z)) a) ε) 0 :=
          d3_an_comp_of (g := fun u : ℂ × P9Pt => jetLift M (f₁ j i u.2 a) u.1)
            (analyticAt_id.prod (d3_an_pi fun s => d3_an_slice_fst (hy1_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
            (by change AnalyticAt ℂ _ (0, y₁ (0, z)); rw [(hy0_eq z (hWU hz)).1]; exact hg1_an a (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩)
        have hAt : AnalyticAt ℂ (fun ε => jetLift M (f₁ j i (yt (ε, z)) a) ε) 0 :=
          d3_an_comp_of (g := fun u : ℂ × P9Pt => jetLift M (f₁ j i u.2 a) u.1)
            (analyticAt_id.prod (d3_an_pi fun s => d3_an_slice_fst (hyt_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
            (by change AnalyticAt ℂ _ (0, yt (0, z)); rw [(hy0_eq z (hWU hz)).2.2]; exact hg1_an a (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩)
        have hA2 : AnalyticAt ℂ (fun ε => jetLift M (f₂ j i (y₂ (ε, z)) a) ε) 0 :=
          d3_an_comp_of (g := fun u : ℂ × P9Pt => jetLift M (f₂ j i u.2 a) u.1)
            (analyticAt_id.prod (d3_an_pi fun s => d3_an_slice_fst (hy2_an s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
            (by change AnalyticAt ℂ _ (0, y₂ (0, z)); rw [(hy0_eq z (hWU hz)).2.1]; exact hg2_an a (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩)
        rw [d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hAt (l + 1)] at hpert
        change 0 - ampTaylorCoeff (fun ε => jetLift M (f₁ j i (yt (ε, z)) a) ε - jetLift M (f₂ j i (y₂ (ε, z)) a) ε) (l + 1) = _
        rw [d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hAt hA2 (l + 1), ← hpert]
        have h12 : ampTaylorCoeff (fun ε => jetLift M (f₁ j i (y₁ (ε, z)) a) ε) (l + 1) =
            ampTaylorCoeff (fun ε => jetLift M (f₂ j i (y₂ (ε, z)) a) ε) (l + 1) := hinv1.trans hinv2.symm
        linear_combination -h12
      -- (d) Apply inverse Jacobian `fderiv ℂ (k5Transition i j) z` in coordinates to recover `Δ z q`!
      refine ⟨W, hWO, Metric.mem_ball_self hr, hWU, fun k hk q => ?_⟩
      by_cases hkl : k ≤ l
      · have hleD : Dnext + 1 ≤ Dl + 1 := by
          have : l * (l + 1) ≤ (l + 1) * (l + 2) := by nlinarith
          simp only [Dnext, Dl]; omega
        exact hCalc.2.2.2.2.1 5 k5NormalIdx W hWO _ hleD (d3_ideal_restrict hId hWO hWWl (hIH k hkl q))
      · have heqk : k = l + 1 := by omega
        subst heqk
        have hsum_mem : ∀ s : Finset (Fin 5),
            (fun z => ∑ a ∈ s, k5PD a (fun w => k5Transition i j w q) z *
              fderiv ℂ (fun w => k5Transition j i w a) (k5Transition i j z) (Δ z)) ∈ k5Ideal W (Dnext + 1) := by
          intro s; classical
          induction s using Finset.induction with
          | empty =>
            have hz0 : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal W (Dnext + 1) := d3_ideal_zero hWO (Dnext + 1)
            simpa using hz0
          | @insert a t ha ihs =>
            have hterm_mem : (fun z => k5PD a (fun w => k5Transition i j w q) z *
                fderiv ℂ (fun w => k5Transition j i w a) (k5Transition i j z) (Δ z)) ∈ k5Ideal W (Dnext + 1) := by
              have hpd_an : AnalyticOnNhd ℂ (k5PD a (fun w => k5Transition i j w q)) W :=
                (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.1 _ a
                  (d3_k5Transition_an hCont i j (fun _ hz => (hWU hz).2.1) q)
              have h0m := ((hId 5 k5NormalIdx W hWO).1 _).mpr hpd_an
              have hm := (hId 5 k5NormalIdx W hWO).2.2.2.1 0 (Dnext + 1) _ _ h0m (hJΔ_mem a)
              rw [zero_add] at hm; exact hm
            have heq : (fun z => ∑ x ∈ insert a t, k5PD x (fun w => k5Transition i j w q) z *
                fderiv ℂ (fun w => k5Transition j i w x) (k5Transition i j z) (Δ z)) =
                (fun z => k5PD a (fun w => k5Transition i j w q) z *
                  fderiv ℂ (fun w => k5Transition j i w a) (k5Transition i j z) (Δ z)) +
                (fun z => ∑ x ∈ t, k5PD x (fun w => k5Transition i j w q) z *
                  fderiv ℂ (fun w => k5Transition j i w x) (k5Transition i j z) (Δ z)) :=
              funext fun z => Finset.sum_insert ha
            rw [heq]; exact ((hId 5 k5NormalIdx W hWO).2.2.1 _ _ _ hterm_mem ihs).1
        refine (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum_mem Finset.univ) fun z hz => ?_
        -- Use the reverse composition `k5Transition i j ∘ k5Transition j i = id` at `k5Transition i j z`!
        have hcomp_id2 : (k5Transition i j ∘ k5Transition j i) =ᶠ[𝓝 (k5Transition i j z)] id := by
          filter_upwards [(d3_isOpen_k5Overlap j i).mem_nhds (hCoc.2.1 i j z (hWU hz).2.1).1] with w hw
          exact (hCoc.2.1 j i w hw).2
        have hfd1 : HasFDerivAt (k5Transition i j) (fderiv ℂ (k5Transition i j) z) (k5Transition j i (k5Transition i j z)) := by
          rw [(hCoc.2.1 i j z (hWU hz).2.1).2]; exact (hCont.1 i j z (hWU hz).2.1).1.hasFDerivAt
        have hfd2 := (hCont.1 j i (k5Transition i j z) (hCoc.2.1 i j z (hWU hz).2.1).1).1.hasFDerivAt
        have hchain2 := (hfd1.comp (k5Transition i j z) hfd2).fderiv
        have hid_fd : fderiv ℂ (k5Transition i j ∘ k5Transition j i) (k5Transition i j z) = ContinuousLinearMap.id ℂ P9Pt := by
          rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hcomp_id2, fderiv_id]
        have heval := congrFun (congrArg (fun L : P9Pt →L[ℂ] P9Pt => L (Δ z)) (hchain2.symm.trans hid_fd)) q
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at heval
        have hproj_ij : ∀ v : P9Pt, fderiv ℂ (k5Transition i j) z v q =
            ∑ a : Fin 5, k5PD a (fun w => k5Transition i j w q) z * v a := by
          intro v
          have hpq := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) q).hasFDerivAt.comp z
            (hCont.1 i j z (hWU hz).2.1).1.hasFDerivAt).fderiv
          have h1 : fderiv ℂ (fun w => k5Transition i j w q) z v = fderiv ℂ (k5Transition i j) z v q := by
            change fderiv ℂ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) q) ∘ k5Transition i j) z v = _
            rw [hpq]; rfl
          rw [← h1]
          have hv : v = ∑ a : Fin 5, v a • Pi.single a (1 : ℂ) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
        have hproj_ji : ∀ a : Fin 5, fderiv ℂ (k5Transition j i) (k5Transition i j z) (Δ z) a =
            fderiv ℂ (fun w => k5Transition j i w a) (k5Transition i j z) (Δ z) := by
          intro a
          have hpa := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) a).hasFDerivAt.comp (k5Transition i j z)
            (hCont.1 j i (k5Transition i j z) (hCoc.2.1 i j z (hWU hz).2.1).1).1.hasFDerivAt).fderiv
          change _ = fderiv ℂ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) a) ∘ k5Transition j i) (k5Transition i j z) (Δ z)
          rw [hpa]; rfl
        rw [hproj_ij] at heval
        simp_rw [hproj_ji] at heval
        exact heval
  intro q l hl
  refine (hId 5 k5NormalIdx U hUopen).2.2.2.2.2.2.2.2.2.2.2 (D + 1) _ fun z₀ hz₀ => ?_
  obtain ⟨W, hWO, hz₀W, hWU, hW⟩ := hloc z₀ hz₀ M le_rfl
  have hW' := hW l hl q
  rw [Nat.add_sub_cancel] at hW'
  exact ⟨W, hWO, hz₀W, hWU, hW'⟩

/-- All-pairs contact map jet equality from independent-pair cubic-gauge logarithm jet equality. -/
private theorem d3_contact_all_pairs_jet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD3a : T_5_9_first_lift_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M D : ℕ} {δ R : ℝ} {P : GenerationPresentation}
    (hInd : ∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i))
    (f₁ f₂ : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M)
    (h₁ h₂ : K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hHol₁ : ∀ a b q, JetHolomorphicOn M (fun z => f₁ a b z q) (supplementTubeOverlap δ R a b))
    (hHol₂ : ∀ a b q, JetHolomorphicOn M (fun z => f₂ a b z q) (supplementTubeOverlap δ R a b))
    (hRes₁ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, (fun q => residue M (f₁ a b z q)) = k5Transition a b z)
    (hRes₂ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, (fun q => residue M (f₂ a b z q)) = k5Transition a b z)
    (hInv₁ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, ∀ q, generationPointComp M (f₁ b a) (f₁ a b) z q = algebraMap ℂ _ (z q))
    (hInv₂ : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b, ∀ q, generationPointComp M (f₂ b a) (f₂ a b) z q = algebraMap ℂ _ (z q))
    (hFromLog₁ : ∀ a b, P.independent a b → ∀ z ∈ supplementTubeOverlap δ R a b, ∀ q,
      f₁ a b z q = generationPointFromLog M (h₁ a b) a b z q)
    (hFromLog₂ : ∀ a b, P.independent a b → ∀ z ∈ supplementTubeOverlap δ R a b, ∀ q,
      f₂ a b z q = generationPointFromLog M (h₂ a b) a b z q)
    (hCubic : ∀ a b, P.independent a b → ∀ k < M,
      h₁ a b (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ R b a) ∧
      h₂ a b (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ R b a))
    (hLogJet : ∀ a b, P.independent a b → ∀ k < M,
      (fun w => h₁ a b (k + 1) w - h₂ a b (k + 1) w) ∈
        k5Ideal (supplementTubeOverlap δ R b a) (D + M * (M + 1) + 2)) :
    ∀ a b, ∀ q : Fin 5, ContactNormalJetEq M D (supplementTubeOverlap δ R a b)
      (fun z => f₁ a b z q) (fun z => f₂ a b z q) := by
  have hIndJet : ∀ a b, P.independent a b → ∀ q : Fin 5,
      ContactNormalJetEq M (D + M * (M + 1)) (supplementTubeOverlap δ R a b)
        (fun z => f₁ a b z q) (fun z => f₂ a b z q) := by
    intro a b hab q l hl
    have hU := d3_isOpen_supplementTubeOverlap hCont δ R a b
    have hV := d3_isOpen_supplementTubeOverlap hCont δ R b a
    have hD := hD3a.2.2.2 M (D + M * (M + 1)) a b (supplementTubeOverlap δ R a b) (supplementTubeOverlap δ R b a)
      hU hV (fun _ hz => hz.2.1) (d3_supplementTubeOverlap_swap hCoc δ R a b)
      (h₁ a b) (h₂ a b) (hCubic a b hab) (hLogJet a b hab) q l hl
    exact (hId 5 k5NormalIdx _ hU).2.2.2.2.2.2.2.2.2.1 _ _ _ hD fun z hz => by
      dsimp only; rw [hFromLog₁ a b hab z hz q, hFromLog₂ a b hab z hz q]
  intro a b
  by_cases hab_eq : a = b
  · subst hab_eq
    have hU := d3_isOpen_supplementTubeOverlap hCont δ R a a
    have h1 := d3_involution_point_eq_id hOsg hTrunc hRing hBasic hU (f₁ a a) (hHol₁ a a)
      (fun z hz => by rw [hRes₁ a a z hz, (hCoc.1 a z).2.1]) (hInv₁ a a)
    have h2 := d3_involution_point_eq_id hOsg hTrunc hRing hBasic hU (f₂ a a) (hHol₂ a a)
      (fun z hz => by rw [hRes₂ a a z hz, (hCoc.1 a z).2.1]) (hInv₂ a a)
    intro q l _
    refine (hId 5 k5NormalIdx _ hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hU _) fun z hz => ?_
    dsimp only; rw [h1 z hz q, h2 z hz q, d3_jetCoeff_sub hBasic, sub_self]
  · by_cases hab : P.independent a b
    · intro q l hl
      exact hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ R a b) _
        (by omega) (hIndJet a b hab q l hl)
    · have hba : P.independent b a := (hInd b a (Ne.symm hab_eq)).mpr hab
      exact d3_contact_point_inv_jet hCalc hEng hId hOsg hCoc hCont hTrunc hRing hBasic a b
        f₁ f₂ hHol₁ hHol₂ hRes₁ hRes₂ (hInv₁ a b) (hInv₂ a b) (hIndJet b a hba)

/-- Moving-argument composition jet propagation for `generationPointComp M`. -/
private theorem d3_pointComp_jet
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M D : ℕ} {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (i j : K5Chart)
    (hU_ov : U ⊆ k5Overlap i j) (hUmap : MapsTo (k5Transition i j) U V)
    (f₁ f₂ g₁ g₂ : P9Pt → Fin 5 → JetAlgebra M)
    (hf₁ : ∀ q, JetHolomorphicOn M (fun w => f₁ w q) V)
    (hf₂ : ∀ q, JetHolomorphicOn M (fun w => f₂ w q) V)
    (hg₁ : ∀ q, JetHolomorphicOn M (fun z => g₁ z q) U)
    (hg₂ : ∀ q, JetHolomorphicOn M (fun z => g₂ z q) U)
    (hRes_g : ∀ z ∈ U, (fun q => residue M (g₁ z q)) = k5Transition i j z ∧
      (fun q => residue M (g₂ z q)) = k5Transition i j z)
    (hfJet : ∀ q, ContactNormalJetEq M (D + M) V (fun w => f₁ w q) (fun w => f₂ w q))
    (hgJet : ∀ q, ContactNormalJetEq M (D + M) U (fun z => g₁ z q) (fun z => g₂ z q)) :
    ∀ q : Fin 5, ContactNormalJetEq M D U
      (fun z => generationPointComp M f₁ g₁ z q) (fun z => generationPointComp M f₂ g₂ z q) := by
  have hLiftAn : ∀ (h : P9Pt → Fin 5 → JetAlgebra M) (W : Set P9Pt), IsOpen W →
      (∀ q, JetHolomorphicOn M (fun z => h z q) W) →
      ∀ q, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => jetLift M (h u.2 q) u.1) (Set.univ ×ˢ W) := by
    intro h W hW hH q u hu; simp_rw [d3_jetLift_eq_sum]
    exact d3_an_finset_sum _ _ fun k _ => d3_an_mul
      (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.2) (analyticAt_snd (p := u)) (hOsg P9Pt W _ hW (hH q k) u.2 hu.2))
      (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.1) (analyticAt_fst (p := u)) (d3_an_pow_id k u.1))
  have hF1 := hLiftAn f₁ V hV hf₁
  have hF2 := hLiftAn f₂ V hV hf₂
  have hG1 := hLiftAn g₁ U hU hg₁
  have hG2 := hLiftAn g₂ U hU hg₂
  intro q l hl
  refine (hId 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.2 (D + 1) _ fun z₀ hz₀ => ?_
  let φ₁ : ℂ × P9Pt → P9Pt := fun u s => jetLift M (g₁ u.2 s) u.1
  let φ₂ : ℂ × P9Pt → P9Pt := fun u s => jetLift M (g₂ u.2 s) u.1
  have hφ0 : ∀ z ∈ U, φ₁ (0, z) = k5Transition i j z ∧ φ₂ (0, z) = k5Transition i j z := fun z hz =>
    ⟨by ext s; simp [φ₁, d3_jetLift_zero, congrFun (hRes_g z hz).1 s],
     by ext s; simp [φ₂, d3_jetLift_zero, congrFun (hRes_g z hz).2 s]⟩
  have hEv : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), φ₁ u ∈ V ∧ φ₂ u ∈ V ∧ u.2 ∈ U := by
    have h1 := (d3_an_pi (f := φ₁) fun s => hG1 s (0, z₀) ⟨Set.mem_univ _, hz₀⟩).continuousAt.preimage_mem_nhds
      (by rw [(hφ0 z₀ hz₀).1]; exact hV.mem_nhds (hUmap hz₀))
    have h2 := (d3_an_pi (f := φ₂) fun s => hG2 s (0, z₀) ⟨Set.mem_univ _, hz₀⟩).continuousAt.preimage_mem_nhds
      (by rw [(hφ0 z₀ hz₀).2]; exact hV.mem_nhds (hUmap hz₀))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hz₀)))
  obtain ⟨r, hr, hr_ok⟩ := Metric.eventually_nhds_iff_ball.mp hEv
  let W : Set P9Pt := ball z₀ r
  have hWO : IsOpen W := isOpen_ball
  have hWU : W ⊆ U := fun z hz => (hr_ok (0, z) (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr, Metric.mem_ball.mp hz⟩)).2.2
  have hbox : ∀ u ∈ ball (0 : ℂ) r ×ˢ W, φ₁ u ∈ V ∧ φ₂ u ∈ V := fun u hu => by
    have h := hr_ok u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
    exact ⟨h.1, h.2.1⟩
  have hc := hEng.2.2.1.2 5 5 k5NormalIdx k5NormalIdx W V r M (D + M)
    φ₁ φ₂ (fun u => jetLift M (f₁ u.2 q) u.1) (fun u => jetLift M (f₂ u.2 q) u.1)
    hWO hV hr (Nat.le_add_left M D)
    (fun s => (hG1 s).mono (prod_mono (Set.subset_univ _) hWU))
    (fun s => (hG2 s).mono (prod_mono (Set.subset_univ _) hWU))
    hbox
    (fun z hz => (hφ0 z (hWU hz)).1.trans (hφ0 z (hWU hz)).2.symm)
    (fun z hz hz0 s hs => by
      rw [(hφ0 z (hWU hz)).1]
      have hsky := hCoc.2.2.2.1 i j z (hU_ov (hWU hz)) ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
      fin_cases s <;> simp [k5NormalIdx] at hs
      · exact hsky.1
      · exact hsky.2.1
      · exact hsky.2.2)
    (fun s k hk => (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _
      (d3_ideal_restrict hId hWO hWU (hgJet s k hk)) fun z hz => by
        rw [d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
          (d3_an_slice_fst (hG1 s (0, z) ⟨Set.mem_univ _, hWU hz⟩))
          (d3_an_slice_fst (hG2 s (0, z) ⟨Set.mem_univ _, hWU hz⟩)) k]
        dsimp only
        rw [d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k hk,
          d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k hk,
          d3_jetCoeff_sub hBasic])
    ((hF1 q).mono (prod_mono (Set.subset_univ _) Subset.rfl))
    ((hF2 q).mono (prod_mono (Set.subset_univ _) Subset.rfl))
    (fun k hk => (hId 5 k5NormalIdx V hV).2.2.2.2.2.2.2.2.2.1 _ _ _ (hfJet q k hk) fun w hw => by
      rw [d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (d3_an_slice_fst (hF1 q (0, w) ⟨Set.mem_univ _, hw⟩))
        (d3_an_slice_fst (hF2 q (0, w) ⟨Set.mem_univ _, hw⟩)) k]
      dsimp only
      rw [d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k hk,
        d3_ampTaylorCoeff_jetLift hTrunc hRing hBasic M _ k hk,
        d3_jetCoeff_sub hBasic])
    l hl
  rw [Nat.add_sub_cancel] at hc
  refine ⟨W, hWO, Metric.mem_ball_self hr, hWU,
    (hId 5 k5NormalIdx W hWO).2.2.2.2.2.2.2.2.2.1 _ _ _ hc fun z hz => ?_⟩
  simp only [d3_jetCoeff_sub hBasic, generationPointComp, hTrunc M _ l, hl, ↓reduceIte]
  exact d3_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
    (d3_an_comp_of (g := fun u : ℂ × P9Pt => jetLift M (f₁ u.2 q) u.1)
      (analyticAt_id.prod (d3_an_pi fun s => d3_an_slice_fst (hG1 s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
      (by change AnalyticAt ℂ _ (0, φ₁ (0, z)); rw [(hφ0 z (hWU hz)).1]; exact hF1 q (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩))
    (d3_an_comp_of (g := fun u : ℂ × P9Pt => jetLift M (f₂ u.2 q) u.1)
      (analyticAt_id.prod (d3_an_pi fun s => d3_an_slice_fst (hG2 s (0, z) ⟨Set.mem_univ _, hWU hz⟩)))
      (by change AnalyticAt ℂ _ (0, φ₂ (0, z)); rw [(hφ0 z (hWU hz)).2]; exact hF2 q (0, k5Transition i j z) ⟨Set.mem_univ _, hUmap (hWU hz)⟩)) l

/-! ## Section 3: Trial Defect Cocycle, Boundedness, and `P.repair` Filtration (D2) -/

/-- From `zeroLift.point` agreement modulo `𝓘_Q^{D + M + 1}` on `supplementTubeOverlap δ R`,
`next.trialDefect` is differentiable, uniformly bounded, satisfies `ft13IsK5CocycleOn`, and its
difference lies in `k5Ideal (ft13TripleTube δ_t R_t i j k) (D + 1)`, so D2 yields
`P.repair next₁.trialDefect i j - P.repair next₂.trialDefect i j ∈ k5Ideal (supplementTubeOverlap δ'' r j i) (D + 1)`. -/
private theorem d3_trialDefect_cocycle_and_repair
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hD2 : T_5_9_repair_lift_filtration_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {P : GenerationPresentation} (hP : IsP59RepairPresentation P)
    {N D : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {a₁ a₂ : OriginalInputRep}
    {prev₁ prev₂ : GenerationStage N}
    {next₁ next₂ zl₁ zl₂ : GenerationStage (N + 1)}
    (hOvSub : ∀ i j, supplementTubeOverlap δ R i j ⊆ next₁.overlap i j ∩ next₂.overlap i j)
    (hZL₁ : IsUnrepairedSourceLift P a₁ prev₁ next₁ zl₁)
    (hZL₂ : IsUnrepairedSourceLift P a₂ prev₂ next₂ zl₂)
    (hRep₁ : ∀ i j k, ∀ z ∈ next₁.overlap i j, z ∈ next₁.overlap i k →
      k5Transition i j z ∈ next₁.overlap j k →
      P.repair next₁.trialDefect j k (k5Transition i k z) +
        k5Multiplier j k (k5Transition i j z) * P.repair next₁.trialDefect i j (k5Transition i j z) -
        P.repair next₁.trialDefect i k (k5Transition i k z) = next₁.trialDefect i j k (k5Transition i k z))
    (hRep₂ : ∀ i j k, ∀ z ∈ next₂.overlap i j, z ∈ next₂.overlap i k →
      k5Transition i j z ∈ next₂.overlap j k →
      P.repair next₂.trialDefect j k (k5Transition i k z) +
        k5Multiplier j k (k5Transition i j z) * P.repair next₂.trialDefect i j (k5Transition i j z) -
        P.repair next₂.trialDefect i k (k5Transition i k z) = next₂.trialDefect i j k (k5Transition i k z))
    (hZLHol₁ : ∀ i j q, JetHolomorphicOn (N + 1) (fun z => zl₁.point i j z q) (next₁.overlap i j))
    (hZLHol₂ : ∀ i j q, JetHolomorphicOn (N + 1) (fun z => zl₂.point i j z q) (next₂.overlap i j))
    (hZLRes₁ : ∀ i j, ∀ z ∈ next₁.overlap i j, (fun q => residue (N + 1) (zl₁.point i j z q)) = k5Transition i j z)
    (hZLRes₂ : ∀ i j, ∀ z ∈ next₂.overlap i j, (fun q => residue (N + 1) (zl₂.point i j z q)) = k5Transition i j z)
    (hZLJet : ∀ i j q, ContactNormalJetEq (N + 1) (D + (N + 1)) (supplementTubeOverlap δ R i j)
      (fun z => zl₁.point i j z q) (fun z => zl₂.point i j z q)) :
    ∃ δ'' r : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧ 1 < r ∧ r < R ∧
      ∀ i j : K5Chart,
        (fun z => P.repair next₁.trialDefect i j z - P.repair next₂.trialDefect i j z) ∈
          k5Ideal (supplementTubeOverlap δ'' r j i) (D + 1) := by
  obtain ⟨δ_t, R_t, hδ_t, h1Rt, hRtR, hMap⟩ := d3_tripleTube_maps_to_supplement hCoc hδ hR
  let Rbig : ℝ := (R_t + R) / 2
  have hRtBig : R_t < Rbig := by simp only [Rbig]; linarith
  have h1Rbig : 1 < Rbig := lt_trans h1Rt hRtBig
  have hRtpos : 0 < R_t := lt_trans zero_lt_one h1Rt
  have hRbigpos : 0 < Rbig := lt_trans zero_lt_one h1Rbig
  have hSubBig : ∀ i j k, ft13TripleTube δ_t R_t i j k ⊆ ft13TripleTube (2 * δ_t) Rbig i j k := by
    intro i j k w hw
    have hinv_lt : Rbig⁻¹ < R_t⁻¹ := (inv_lt_inv₀ hRbigpos hRtpos).mpr hRtBig
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2.1], by linarith [hw.1.2.2.1],
        lt_trans hw.1.2.2.2.1 hRtBig, lt_trans hw.1.2.2.2.2 hRtBig⟩,
      ⟨lt_trans hw.2.1.1 hRtBig, fun h => lt_trans hinv_lt (hw.2.1.2 h)⟩,
      ⟨lt_trans hw.2.2.1 hRtBig, fun h => lt_trans hinv_lt (hw.2.2.2 h)⟩⟩
  have hDefEq_all : ∀ (is1 : Bool) (i j k : K5Chart), ∀ u ∈ ft13TripleTube (2 * δ_t) Rbig i j k,
      (if is1 then next₁ else next₂).trialDefect i j k u =
        -k5Alpha u (fun q => jetCoeff (N + 1)
          (generationPointComp (N + 1) ((if is1 then zl₁ else zl₂).point j k)
            ((if is1 then zl₁ else zl₂).point i j) (k5Transition k i u) q -
            (if is1 then zl₁ else zl₂).point i k (k5Transition k i u) q) (N + 1)) := by
    intro is1 i j k u hu
    have hm := hMap i j k u hu
    have hki := (hCoc.2.1 k i u hm.1).2
    have hcoc_jk := hCoc.2.2.1 i k j (k5Transition k i u) (hCoc.2.1 k i u hm.1).1 (by rw [hki]; exact hm.2.1)
    have htr_ij : k5Transition i j (k5Transition k i u) = k5Transition k j u := by
      rw [← hcoc_jk.2.1, hki]
    cases is1
    · simpa [hki] using hZL₂.2.2.2.2.2 i j k (k5Transition k i u) (hOvSub i j hm.2.2.1).2
        (hOvSub i k hm.2.2.2.1).2 (by rw [htr_ij]; exact (hOvSub j k hm.2.2.2.2).2)
    · simpa [hki] using hZL₁.2.2.2.2.2 i j k (k5Transition k i u) (hOvSub i j hm.2.2.1).1
        (hOvSub i k hm.2.2.2.1).1 (by rw [htr_ij]; exact (hOvSub j k hm.2.2.2.2).1)
  -- (1) Analyticity on `ft13TripleTube (2 * δ_t) Rbig`, hence differentiability & uniform bound on `ft13TripleTube δ_t R_t`
  have hAn_and_bd : ∀ (is1 : Bool),
      let next := if is1 then next₁ else next₂
      (∀ i j k, DifferentiableOn ℂ (next.trialDefect i j k) (ft13TripleTube δ_t R_t i j k)) ∧
      ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ i j k, ∀ w ∈ ft13TripleTube δ_t R_t i j k, ‖next.trialDefect i j k w‖ ≤ M0 := by
    intro is1; dsimp only
    let next := if is1 then next₁ else next₂
    have hAnBig : ∀ i j k, AnalyticOnNhd ℂ (next.trialDefect i j k) (ft13TripleTube (2 * δ_t) Rbig i j k) := by
      intro i j k w hw
      let Ubig := ft13TripleTube (2 * δ_t) Rbig i j k
      have hUbigO : IsOpen Ubig := d3_isOpen_ft13TripleTube (2 * δ_t) Rbig i j k
      have hHol : ∀ a b q, JetHolomorphicOn (N + 1) (fun z => (if is1 then zl₁ else zl₂).point a b z q)
          (supplementTubeOverlap δ R a b) := fun a b q l => by
        cases is1
        · exact (hZLHol₂ a b q l).mono fun z hz => (hOvSub a b hz).2
        · exact (hZLHol₁ a b q l).mono fun z hz => (hOvSub a b hz).1
      have hRes : ∀ a b, ∀ z ∈ supplementTubeOverlap δ R a b,
          (fun q => residue (N + 1) ((if is1 then zl₁ else zl₂).point a b z q)) = k5Transition a b z := fun a b z hz => by
        cases is1
        · exact hZLRes₂ a b z (hOvSub a b hz).2
        · exact hZLRes₁ a b z (hOvSub a b hz).1
      have hLiftAn : ∀ a b q, AnalyticOnNhd ℂ
          (fun u : ℂ × P9Pt => jetLift (N + 1) ((if is1 then zl₁ else zl₂).point a b u.2 q) u.1)
          (Set.univ ×ˢ supplementTubeOverlap δ R a b) := fun a b q u hu => by
        simp_rw [d3_jetLift_eq_sum]
        exact d3_an_finset_sum _ _ fun m _ => d3_an_mul
          (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.2) (analyticAt_snd (p := u))
            (hOsg P9Pt _ _ (d3_isOpen_supplementTubeOverlap hCont δ R a b) (hHol a b q m) u.2 hu.2))
          (d3_an_comp_of (f := fun v : ℂ × P9Pt => v.1) (analyticAt_fst (p := u)) (d3_an_pow_id m u.1))
      let x0 := k5Transition k i w
      have hx0_ij : x0 ∈ supplementTubeOverlap δ R i j := (hMap i j k w hw).2.2.1
      have hx0_ik : x0 ∈ supplementTubeOverlap δ R i k := (hMap i j k w hw).2.2.2.1
      have hcoc_jk := hCoc.2.2.1 i k j x0 (hCoc.2.1 k i w (hMap i j k w hw).1).1
        (by rw [(hCoc.2.1 k i w (hMap i j k w hw).1).2]; exact (hMap i j k w hw).2.1)
      have htr_x0 : k5Transition i j x0 ∈ supplementTubeOverlap δ R j k := by
        rw [← hcoc_jk.2.1, (hCoc.2.1 k i w (hMap i j k w hw).1).2]; exact (hMap i j k w hw).2.2.2.2
      have hdisp_an : ∀ q : Fin 5, AnalyticAt ℂ (fun u : P9Pt =>
          jetCoeff (N + 1) (generationPointComp (N + 1) ((if is1 then zl₁ else zl₂).point j k)
            ((if is1 then zl₁ else zl₂).point i j) (k5Transition k i u) q -
            (if is1 then zl₁ else zl₂).point i k (k5Transition k i u) q) (N + 1)) w := by
        intro q
        have hφ_an : AnalyticAt ℂ (fun u : ℂ × P9Pt =>
            (u.1, fun s => jetLift (N + 1) ((if is1 then zl₁ else zl₂).point i j u.2 s) u.1)) (0, x0) :=
          (analyticAt_fst (p := ((0 : ℂ), x0))).prod (d3_an_pi fun s => hLiftAn i j s (0, x0) ⟨Set.mem_univ _, hx0_ij⟩)
        have hφ0 : (fun s => jetLift (N + 1) ((if is1 then zl₁ else zl₂).point i j x0 s) 0) = k5Transition i j x0 := by
          ext s; rw [d3_jetLift_zero, congrFun (hRes i j x0 hx0_ij) s]
        have hJ_an : AnalyticAt ℂ (fun u : ℂ × P9Pt =>
            jetLift (N + 1) ((if is1 then zl₁ else zl₂).point j k
              (fun s => jetLift (N + 1) ((if is1 then zl₁ else zl₂).point i j u.2 s) u.1) q) u.1) (0, x0) :=
          d3_an_comp_of hφ_an (by rw [hφ0]; exact hLiftAn j k q (0, k5Transition i j x0) ⟨Set.mem_univ _, htr_x0⟩)
        obtain ⟨ρ, hρ, hρ_an⟩ := Metric.eventually_nhds_iff_ball.mp hJ_an.eventually_analyticAt
        have hAnBox : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
            jetLift (N + 1) ((if is1 then zl₁ else zl₂).point j k
              (fun s => jetLift (N + 1) ((if is1 then zl₁ else zl₂).point i j u.2 s) u.1) q) u.1)
            (ball 0 ρ ×ˢ ball x0 ρ) := fun u hu => hρ_an u (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
        have hcomp_an : AnalyticAt ℂ (fun x : P9Pt =>
            jetCoeff (N + 1) (generationPointComp (N + 1) ((if is1 then zl₁ else zl₂).point j k)
              ((if is1 then zl₁ else zl₂).point i j) x q) (N + 1)) x0 := by
          refine (d3_anOn_ampTaylorCoeff isOpen_ball hρ hAnBox (N + 1) x0 (Metric.mem_ball_self hρ)).congr
            (Eventually.of_forall fun x => ?_)
          simp only [generationPointComp, hTrunc (N + 1) _ (N + 1), le_refl, ↓reduceIte]
        have hik_an : AnalyticAt ℂ (fun x : P9Pt =>
            jetCoeff (N + 1) ((if is1 then zl₁ else zl₂).point i k x q) (N + 1)) x0 :=
          hOsg P9Pt _ _ (d3_isOpen_supplementTubeOverlap hCont δ R i k) (hHol i k q (N + 1)) x0 hx0_ik
        have hki_an : AnalyticAt ℂ (k5Transition k i) w :=
          d3_an_pi fun s => d3_k5Transition_an hCont k i Subset.rfl s w (hMap i j k w hw).1
        refine (d3_an_comp_of hki_an (d3_an_sub hcomp_an hik_an)).congr (Eventually.of_forall fun u => ?_)
        exact (d3_jetCoeff_sub hBasic (N + 1) _ _ (N + 1)).symm
      have hrhs_an : AnalyticAt ℂ (fun u : P9Pt =>
          -k5Alpha u (fun q => jetCoeff (N + 1)
            (generationPointComp (N + 1) ((if is1 then zl₁ else zl₂).point j k)
              ((if is1 then zl₁ else zl₂).point i j) (k5Transition k i u) q -
              (if is1 then zl₁ else zl₂).point i k (k5Transition k i u) q) (N + 1))) w := by
        unfold k5Alpha
        exact (d3_an_add (d3_an_add (hdisp_an 0) (d3_an_mul (d3_an_proj 2 w) (hdisp_an 1)))
          (d3_an_mul (d3_an_proj 3 w) (hdisp_an 4))).neg
      exact hrhs_an.congr (Filter.Eventually.mono (hUbigO.mem_nhds hw) fun u hu => (hDefEq_all is1 i j k u hu).symm)
    refine ⟨fun i j k w hw => (hAnBig i j k w (hSubBig i j k hw)).differentiableAt.differentiableWithinAt, ?_⟩
    have hbd_one : ∀ t : K5Chart × K5Chart × K5Chart,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ ft13TripleTube δ_t R_t t.1 t.2.1 t.2.2, ‖next.trialDefect t.1 t.2.1 t.2.2 w‖ ≤ C := by
      intro ⟨i, j, k⟩
      let Kt : Set P9Pt :=
        {w | ‖w 0‖ ≤ δ_t ∧ ‖w 1‖ ≤ δ_t ∧ ‖w 3‖ ≤ δ_t ∧ ‖w 2‖ ≤ R_t ∧ ‖w 4‖ ≤ R_t ∧
          (k.swap.1 ≠ j.swap.1 ∨ k.swap.1 ≠ i.swap.1 → R_t⁻¹ ≤ ‖w 2‖) ∧
          (k.swap.2 ≠ j.swap.2 ∨ k.swap.2 ≠ i.swap.2 → R_t⁻¹ ≤ ‖w 4‖)}
      have hKt_comp : IsCompact Kt := by
        have hsub : Kt ⊆ closedBall (0 : P9Pt) (max δ_t R_t) := fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
          intro s; fin_cases s
          · exact le_trans hw.1 (le_max_left _ _)
          · exact le_trans hw.2.1 (le_max_left _ _)
          · exact le_trans hw.2.2.2.1 (le_max_right _ _)
          · exact le_trans hw.2.2.1 (le_max_left _ _)
          · exact le_trans hw.2.2.2.2.1 (le_max_right _ _)
        have hcl : IsClosed Kt := by
          have heq : Kt =
              {w : P9Pt | ‖w 0‖ ≤ δ_t} ∩ ({w : P9Pt | ‖w 1‖ ≤ δ_t} ∩ ({w : P9Pt | ‖w 3‖ ≤ δ_t} ∩
                ({w : P9Pt | ‖w 2‖ ≤ R_t} ∩ ({w : P9Pt | ‖w 4‖ ≤ R_t} ∩
                  ((if k.2 ≠ j.2 ∨ k.2 ≠ i.2 then {w : P9Pt | R_t⁻¹ ≤ ‖w 2‖} else Set.univ) ∩
                   (if k.1 ≠ j.1 ∨ k.1 ≠ i.1 then {w : P9Pt | R_t⁻¹ ≤ ‖w 4‖} else Set.univ)))))) := by
            ext w; by_cases h1 : k.2 ≠ j.2 ∨ k.2 ≠ i.2 <;> by_cases h2 : k.1 ≠ j.1 ∨ k.1 ≠ i.1 <;>
              simp [Kt, h1, h2]
          rw [heq]
          exact (isClosed_le (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
            ((isClosed_le (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
              ((isClosed_le (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
                ((isClosed_le (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
                  ((isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const).inter
                    (IsClosed.inter
                      (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (2 : Fin 5))); exact isClosed_univ)
                      (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5))); exact isClosed_univ))))))
        exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
      have hKt_sub : Kt ⊆ ft13TripleTube (2 * δ_t) Rbig i j k := fun w hw => by
        have hinv_lt : Rbig⁻¹ < R_t⁻¹ := (inv_lt_inv₀ hRbigpos hRtpos).mpr hRtBig
        exact ⟨⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1],
            lt_of_le_of_lt hw.2.2.2.1 hRtBig, lt_of_le_of_lt hw.2.2.2.2.1 hRtBig⟩,
          ⟨lt_of_le_of_lt hw.2.2.2.1 hRtBig, fun h => lt_of_lt_of_le hinv_lt (hw.2.2.2.2.2.1 h)⟩,
          ⟨lt_of_le_of_lt hw.2.2.2.2.1 hRtBig, fun h => lt_of_lt_of_le hinv_lt (hw.2.2.2.2.2.2 h)⟩⟩
      have hTube_Kt : ft13TripleTube δ_t R_t i j k ⊆ Kt := fun w hw =>
        ⟨le_of_lt hw.1.1, le_of_lt hw.1.2.1, le_of_lt hw.1.2.2.1,
         le_of_lt hw.1.2.2.2.1, le_of_lt hw.1.2.2.2.2,
         fun h => le_of_lt (hw.2.1.2 h), fun h => le_of_lt (hw.2.2.2 h)⟩
      obtain ⟨C, hC⟩ := hKt_comp.exists_bound_of_continuousOn
        (fun w hw => (hAnBig i j k w (hKt_sub hw)).continuousAt.continuousWithinAt)
      exact ⟨max 0 C, le_max_left _ _, fun w hw => le_trans (hC w (hTube_Kt hw)) (le_max_right _ _)⟩
    choose C hC0 hCbd using hbd_one
    refine ⟨∑ t : K5Chart × K5Chart × K5Chart, C t, Finset.sum_nonneg fun t _ => hC0 t, fun i j k w hw => ?_⟩
    exact le_trans (hCbd (i, j, k) w hw)
      (Finset.single_le_sum (fun t _ => hC0 t) (Finset.mem_univ (i, j, k)))
  -- (2) Exact 4-term `ft13IsK5CocycleOn δ_t R_t` identity from `hRep₁`/`hRep₂` + `T_5_flat_charts_cocycle`
  have hCoc_def : ∀ (is1 : Bool),
      ft13IsK5CocycleOn δ_t R_t (if is1 then next₁.trialDefect else next₂.trialDefect) := by
    intro is1 i j k l z hij hik hil h1 h2 h3 h4
    have hm1 := hMap j k l (k5Transition i l z) (hSubBig j k l h1)
    have hm2 := hMap i k l (k5Transition i l z) (hSubBig i k l h2)
    have hm3 := hMap i j l (k5Transition i l z) (hSubBig i j l h3)
    have hm4 := hMap i j k (k5Transition i k z) (hSubBig i j k h4)
    have hli : k5Transition l i (k5Transition i l z) = z := (hCoc.2.1 i l z hil).2
    have hki : k5Transition k i (k5Transition i k z) = z := (hCoc.2.1 i k z hik).2
    have hlj : k5Transition l j (k5Transition i l z) = k5Transition i j z := by
      have hc := hCoc.2.2.1 i l j z hil hm3.2.1
      exact hc.2.1
    have hlk : k5Transition l k (k5Transition i l z) = k5Transition i k z := by
      have hc := hCoc.2.2.1 i l k z hil hm2.2.1
      exact hc.2.1
    have hkj : k5Transition k j (k5Transition i k z) = k5Transition i j z := by
      have hc := hCoc.2.2.1 i k j z hik hm4.2.1
      exact hc.2.1
    have h_ij : z ∈ supplementTubeOverlap δ R i j := by rw [← hli]; exact hm3.2.2.1
    have h_ik : z ∈ supplementTubeOverlap δ R i k := by rw [← hli]; exact hm2.2.2.1
    have h_il : z ∈ supplementTubeOverlap δ R i l := by rw [← hli]; exact hm2.2.2.2.1
    have h_jk : k5Transition i j z ∈ supplementTubeOverlap δ R j k := by rw [← hkj]; exact hm4.2.2.2.2
    have h_jl : k5Transition i j z ∈ supplementTubeOverlap δ R j l := by rw [← hlj]; exact hm3.2.2.2.2
    have h_kl : k5Transition i k z ∈ supplementTubeOverlap δ R k l := by rw [← hlk]; exact hm2.2.2.2.2
    have hc_ijk := hCoc.2.2.1 i j k z hij h_jk.2.1
    have hc_ijl := hCoc.2.2.1 i j l z hij h_jl.2.1
    have hc_jkl := hCoc.2.2.1 j k l (k5Transition i j z) h_jk.2.1 (by rw [hc_ijk.2.1]; exact h_kl.2.1)
    have hmul_coc : k5Multiplier k l (k5Transition i k z) * k5Multiplier j k (k5Transition i j z) =
        k5Multiplier j l (k5Transition i j z) := by
      rw [← hc_ijk.2.1]; exact hc_jkl.2.2
    have htr_jkl_l : k5Transition j l (k5Transition i j z) = k5Transition i l z := hc_ijl.2.1
    have htr_jkl_k : k5Transition j k (k5Transition i j z) = k5Transition i k z := hc_ijk.2.1
    cases is1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have e4 := hRep₂ i j k z (hOvSub i j h_ij).2 (hOvSub i k h_ik).2 (hOvSub j k h_jk).2
      have e3 := hRep₂ i j l z (hOvSub i j h_ij).2 (hOvSub i l h_il).2 (hOvSub j l h_jl).2
      have e2 := hRep₂ i k l z (hOvSub i k h_ik).2 (hOvSub i l h_il).2 (hOvSub k l h_kl).2
      have e1 := hRep₂ j k l (k5Transition i j z) (hOvSub j k h_jk).2 (hOvSub j l h_jl).2
        (by rw [htr_jkl_k]; exact (hOvSub k l h_kl).2)
      rw [htr_jkl_l, htr_jkl_k] at e1
      rw [← e1, ← e2, ← e3, ← e4]
      linear_combination -(P.repair next₂.trialDefect i j (k5Transition i j z)) * hmul_coc
    · simp only [↓reduceIte]
      have e4 := hRep₁ i j k z (hOvSub i j h_ij).1 (hOvSub i k h_ik).1 (hOvSub j k h_jk).1
      have e3 := hRep₁ i j l z (hOvSub i j h_ij).1 (hOvSub i l h_il).1 (hOvSub j l h_jl).1
      have e2 := hRep₁ i k l z (hOvSub i k h_ik).1 (hOvSub i l h_il).1 (hOvSub k l h_kl).1
      have e1 := hRep₁ j k l (k5Transition i j z) (hOvSub j k h_jk).1 (hOvSub j l h_jl).1
        (by rw [htr_jkl_k]; exact (hOvSub k l h_kl).1)
      rw [htr_jkl_l, htr_jkl_k] at e1
      rw [← e1, ← e2, ← e3, ← e4]
      linear_combination -(P.repair next₁.trialDefect i j (k5Transition i j z)) * hmul_coc
  -- (3) Ideal membership of `next₁.trialDefect i j k - next₂.trialDefect i j k` on `ft13TripleTube δ_t R_t i j k`
  have hDiff : ∀ i j k : K5Chart,
      (fun w => next₁.trialDefect i j k w - next₂.trialDefect i j k w) ∈
        k5Ideal (ft13TripleTube δ_t R_t i j k) (D + 1) := by
    intro i j k
    let Ut := ft13TripleTube δ_t R_t i j k
    let Vij := supplementTubeOverlap δ R i j
    let Vik := supplementTubeOverlap δ R i k
    let Vjk := supplementTubeOverlap δ R j k
    let Uij : Set P9Pt := Vij ∩ Vik ∩ (k5Transition i j) ⁻¹' Vjk
    have hUtO : IsOpen Ut := d3_isOpen_ft13TripleTube δ_t R_t i j k
    have hVijO : IsOpen Vij := d3_isOpen_supplementTubeOverlap hCont δ R i j
    have hVikO : IsOpen Vik := d3_isOpen_supplementTubeOverlap hCont δ R i k
    have hVjkO : IsOpen Vjk := d3_isOpen_supplementTubeOverlap hCont δ R j k
    have hUijO : IsOpen Uij := by
      rw [isOpen_iff_mem_nhds]; intro z hz
      have hc := (hCont.1 i j z hz.1.1.2.1).1.continuousAt.preimage_mem_nhds (hVjkO.mem_nhds hz.2)
      exact Filter.inter_mem (Filter.inter_mem (hVijO.mem_nhds hz.1.1) (hVikO.mem_nhds hz.1.2)) hc
    have hCompJet := d3_pointComp_jet hEng hId hOsg hCoc hTrunc hRing hBasic hUijO hVjkO i j
      (fun _ hz => hz.1.1.2.1) (fun _ hz => hz.2)
      (zl₁.point j k) (zl₂.point j k) (zl₁.point i j) (zl₂.point i j)
      (fun q l => (hZLHol₁ j k q l).mono fun z hz => (hOvSub j k hz).1)
      (fun q l => (hZLHol₂ j k q l).mono fun z hz => (hOvSub j k hz).2)
      (fun q l => (hZLHol₁ i j q l).mono fun z hz => (hOvSub i j hz.1.1).1)
      (fun q l => (hZLHol₂ i j q l).mono fun z hz => (hOvSub i j hz.1.1).2)
      (fun z hz => ⟨hZLRes₁ i j z (hOvSub i j hz.1.1).1, hZLRes₂ i j z (hOvSub i j hz.1.1).2⟩)
      (hZLJet j k) (fun q l hl => d3_ideal_restrict hId hUijO (fun _ hz => hz.1.1) (hZLJet i j q l hl))
    have hDispUij : ∀ q : Fin 5,
        (fun x => jetCoeff (N + 1) (generationPointComp (N + 1) (zl₁.point j k) (zl₁.point i j) x q - zl₁.point i k x q) (N + 1) -
          jetCoeff (N + 1) (generationPointComp (N + 1) (zl₂.point j k) (zl₂.point i j) x q - zl₂.point i k x q) (N + 1)) ∈
          k5Ideal Uij (D + 1) := by
      intro q
      have hc := hCompJet q (N + 1) le_rfl
      have hik := hCalc.2.2.2.2.1 5 k5NormalIdx Uij hUijO (m := D + 1) (n := D + (N + 1) + 1) _ (by omega)
        (d3_ideal_restrict hId hUijO (fun _ hz => hz.1.2) (hZLJet i k q (N + 1) le_rfl))
      have hsub := ((hId 5 k5NormalIdx Uij hUijO).2.2.1 (D + 1) _ _ hc hik).2
      refine (hId 5 k5NormalIdx Uij hUijO).2.2.2.2.2.2.2.2.2.1 _ _ _ hsub fun x _ => ?_
      dsimp only [Pi.sub_apply]
      simp only [d3_jetCoeff_sub hBasic]; ring
    have hMapUt : MapsTo (k5Transition k i) Ut Uij := fun w hw => by
      have hm := hMap i j k w (hSubBig i j k hw)
      have hki := (hCoc.2.1 k i w hm.1).2
      have hcoc_jk := hCoc.2.2.1 i k j (k5Transition k i w) (hCoc.2.1 k i w hm.1).1 (by rw [hki]; exact hm.2.1)
      exact ⟨⟨hm.2.2.1, hm.2.2.2.1⟩, by show k5Transition i j (k5Transition k i w) ∈ Vjk; rw [← hcoc_jk.2.1, hki]; exact hm.2.2.2.2⟩
    have hDispUt : ∀ q : Fin 5,
        (fun w => jetCoeff (N + 1) (generationPointComp (N + 1) (zl₁.point j k) (zl₁.point i j) (k5Transition k i w) q -
            zl₁.point i k (k5Transition k i w) q) (N + 1) -
          jetCoeff (N + 1) (generationPointComp (N + 1) (zl₂.point j k) (zl₂.point i j) (k5Transition k i w) q -
            zl₂.point i k (k5Transition k i w) q) (N + 1)) ∈ k5Ideal Ut (D + 1) := fun q =>
      hEng.2.2.1.1 5 5 k5NormalIdx k5NormalIdx Ut Uij (k5Transition k i) (D + 1) _ hUtO hUijO
        (fun s => d3_k5Transition_an hCont k i (fun _ hw => (hMap i j k _ (hSubBig i j k hw)).1) s)
        hMapUt (fun w hw hw0 s hs => by
          have hsky := hCoc.2.2.2.1 k i w (hMap i j k w (hSubBig i j k hw)).1
            ⟨hw0 0 (by decide), hw0 1 (by decide), hw0 3 (by decide)⟩
          fin_cases s <;> simp [k5NormalIdx] at hs
          · exact hsky.1
          · exact hsky.2.1
          · exact hsky.2.2)
        (hDispUij q)
    have hw2_0 : (fun w : P9Pt => w 2) ∈ k5Ideal Ut 0 :=
      ((hId 5 k5NormalIdx Ut hUtO).1 _).mpr fun w _ => d3_an_proj 2 w
    have hw3_0 : (fun w : P9Pt => w 3) ∈ k5Ideal Ut 0 :=
      ((hId 5 k5NormalIdx Ut hUtO).1 _).mpr fun w _ => d3_an_proj 3 w
    have h1 := (hId 5 k5NormalIdx Ut hUtO).2.2.2.1 0 (D + 1) _ _ hw2_0 (hDispUt 1)
    have h2 := (hId 5 k5NormalIdx Ut hUtO).2.2.2.1 0 (D + 1) _ _ hw3_0 (hDispUt 4)
    rw [zero_add] at h1 h2
    have hsum1 := ((hId 5 k5NormalIdx Ut hUtO).2.2.1 (D + 1) _ _ (hDispUt 0) h1).1
    have hsum2 := ((hId 5 k5NormalIdx Ut hUtO).2.2.1 (D + 1) _ _ hsum1 h2).1
    have hneg := ((hId 5 k5NormalIdx Ut hUtO).2.2.1 (D + 1) _ _ (d3_ideal_zero hUtO _) hsum2).2
    refine (hId 5 k5NormalIdx Ut hUtO).2.2.2.2.2.2.2.2.2.1 _ _ _ hneg fun w hw => ?_
    have e1 := hDefEq_all true i j k w (hSubBig i j k hw)
    have e2 := hDefEq_all false i j k w (hSubBig i j k hw)
    simp only [↓reduceIte, Bool.false_eq_true, k5Alpha] at e1 e2
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    rw [e1, e2]; ring
  -- (4) Invoke D2.2 on `1 < r < s < R_t` and restrict to `supplementTubeOverlap δ'' r j i`
  let r : ℝ := (1 + R_t) / 2
  let s : ℝ := (r + R_t) / 2
  have h1r : 1 < r := by simp only [r]; linarith
  have hrs : r < s := by simp only [r, s]; linarith
  have hsRt : s < R_t := by simp only [r, s]; linarith
  obtain ⟨δ'', hδ'', hδ''_le, hD2_rep⟩ := (hD2 P hP).2 h1r hrs hsRt hδ_t
  obtain ⟨hDiff1, M1, hM1, hBd1⟩ := hAn_and_bd true
  obtain ⟨hDiff2, M2, hM2, hBd2⟩ := hAn_and_bd false
  -- Use `δf := min δ'' δ` so `δf ≤ δ` and `δf ≤ δ''` trivially without needing `δ_t ≤ δ`!
  let δf : ℝ := min δ'' δ
  have hδf : 0 < δf := lt_min hδ'' hδ
  refine ⟨δf, r, hδf, min_le_right _ _, h1r, lt_trans (lt_trans hrs hsRt) hRtR, fun i j => ?_⟩
  have hRep := hD2_rep hM1 hM2 D next₁.trialDefect next₂.trialDefect
    hDiff1 hDiff2 hBd1 hBd2 (hCoc_def true) (hCoc_def false) hDiff i j
  exact d3_ideal_restrict hId (d3_isOpen_supplementTubeOverlap hCont δf r j i)
    (Subset.trans (d3_supplementTubeOverlap_mono (min_le_left _ _) le_rfl j i)
      (d3_supplement_sub_ft13OverlapTube h1r j i)) hRep

/-! ## Section 4: Stage-Step Auxiliary Helpers (Flat `auxMetric 0`, Trial Curvature/Records, Density Lift & Derivative) -/

private theorem d3_nineDirectionSystem_mulVec_sym (ell : Fin 9 → Index → ℂ)
    (B : Matrix Index Index ℂ) (hB : ∀ a b, B a b = B b a) :
    (∀ j : Fin 9,
      (nineDirectionSystem (fun k => nineSpinEntries (ell k))).mulVec (nineInverseEntries B) j.castSucc =
        dotProduct (ell j) (B.mulVec (ell j))) ∧
    (nineDirectionSystem (fun k => nineSpinEntries (ell k))).mulVec (nineInverseEntries B) (Fin.last 9) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * B a b := by
  have hsym1 : B (1, 0) (0, 0) = B (0, 0) (1, 0) := hB _ _
  have hsym2 : B (0, 1) (0, 0) = B (0, 0) (0, 1) := hB _ _
  have hsym3 : B (1, 1) (0, 0) = B (0, 0) (1, 1) := hB _ _
  have hsym4 : B (0, 1) (1, 0) = B (1, 0) (0, 1) := hB _ _
  have hsym5 : B (1, 1) (1, 0) = B (1, 0) (1, 1) := hB _ _
  have hsym6 : B (1, 1) (0, 1) = B (0, 1) (1, 1) := hB _ _
  have hsum10 : ∀ f : Fin 10 → ℂ, ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hsumIdx : ∀ f : Index → ℂ, ∑ a : Index, f a = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := fun f => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  constructor
  · intro j
    have hrow : nineDirectionSystem (fun k => nineSpinEntries (ell k)) j.castSucc =
        nineQuadRow (nineSpinEntries (ell j)) := by fin_cases j <;> rfl
    rw [Matrix.mulVec, dotProduct, hrow, hsum10, dotProduct, hsumIdx]
    simp only [Matrix.mulVec, dotProduct, hsumIdx]
    change (ell j (0, 0) * ell j (0, 0)) * B (0, 0) (0, 0) +
      (2 * ell j (0, 0) * ell j (1, 0)) * B (0, 0) (1, 0) +
      (2 * ell j (0, 0) * ell j (0, 1)) * B (0, 0) (0, 1) +
      (2 * ell j (0, 0) * ell j (1, 1)) * B (0, 0) (1, 1) +
      (ell j (1, 0) * ell j (1, 0)) * B (1, 0) (1, 0) +
      (2 * ell j (1, 0) * ell j (0, 1)) * B (1, 0) (0, 1) +
      (2 * ell j (1, 0) * ell j (1, 1)) * B (1, 0) (1, 1) +
      (ell j (0, 1) * ell j (0, 1)) * B (0, 1) (0, 1) +
      (2 * ell j (0, 1) * ell j (1, 1)) * B (0, 1) (1, 1) +
      (ell j (1, 1) * ell j (1, 1)) * B (1, 1) (1, 1) = _
    linear_combination
      ell j (0, 0) * ell j (1, 0) * hsym1.symm +
      ell j (0, 0) * ell j (0, 1) * hsym2.symm +
      ell j (0, 0) * ell j (1, 1) * hsym3.symm +
      ell j (1, 0) * ell j (0, 1) * hsym4.symm +
      ell j (1, 0) * ell j (1, 1) * hsym5.symm +
      ell j (0, 1) * ell j (1, 1) * hsym6.symm
  · have hrow : nineDirectionSystem (fun k => nineSpinEntries (ell k)) (Fin.last 9) =
        ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl
    rw [Matrix.mulVec, dotProduct, hrow, hsum10]
    simp_rw [hsumIdx]
    have hη : ∀ a b : Index, FixedTangent.metric a b =
        if (a = (0, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 0)) then 1
        else if (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 1) ∧ b = (1, 0)) then -1 else 0 := by
      intro ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
    simp only [hη]; norm_num
    change 2 * B (0, 0) (1, 1) + -(2 * B (1, 0) (0, 1)) = _
    linear_combination -hsym3 + hsym4

private theorem d3_nineDirectionSystem_flat (hNine : T_5_2_nine_grid_right_inverse) (x : MPt) :
    nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j)) =
      (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) ∧
    ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).det ≠ 0 ∧
    ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).mulVec
      (nineInverseEntries FixedTangent.metric) = nineTraceRhs := by
  have hcov : ∀ j : Fin 9, nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j) =
      fun s => algebraMap ℚ ℂ (nineFlatCovectors j s) := by
    intro j
    have hfd : ∀ (u1 u2 : ℂ) (idx : Index),
        fderiv ℂ (fun y : MPt => ft2FlatScalar (false, false) y ![u1, u2]) x (Pi.single idx 1) =
          if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2 := by
      intro u1 u2 idx
      have hAn : AnalyticAt ℂ (fun y : MPt => ft2FlatScalar (false, false) y ![u1, u2]) x := by
        unfold ft2FlatScalar
        exact d3_an_add (d3_an_add (d3_an_add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) _).analyticAt x)
          (d3_an_mul analyticAt_const ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) _).analyticAt x)))
          (d3_an_mul analyticAt_const ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) _).analyticAt x)))
          (d3_an_mul analyticAt_const ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) _).analyticAt x))
      have hd1 := d3_hasDerivAt_line (v := Pi.single idx (1 : ℂ)) hAn
      have hlin : (fun t : ℂ => ft2FlatScalar (false, false) (x + t • Pi.single idx (1 : ℂ)) ![u1, u2]) =
          (fun t : ℂ => ft2FlatScalar (false, false) x ![u1, u2] +
            t * (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2)) := by
        funext t
        rcases idx with ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [ft2FlatScalar, p1Hat, p1Other] <;> ring
      have hd2 : HasDerivAt (fun t : ℂ => ft2FlatScalar (false, false) x ![u1, u2] +
            t * (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2))
          (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) (ft2FlatScalar (false, false) x ![u1, u2])).add
          ((hasDerivAt_id (0 : ℂ)).mul_const (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2))
        rw [zero_add, one_mul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun hlin t))
    ext s
    fin_cases j <;> fin_cases s <;>
      simp [nineSpinEntries, nineGraphCovectors, nineDirectionGrid, nineFlatCovectors, hfd]
  have hquad_map : ∀ (v : Fin 4 → ℚ) (c : Fin 10),
      nineQuadRow (fun s => algebraMap ℚ ℂ (v s)) c = algebraMap ℚ ℂ (nineQuadRow v c) := by
    intro v c; fin_cases c <;> simp [nineQuadRow, map_mul]
  have hM : nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j)) =
      (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
    ext r c; simp only [hcov, Matrix.map_apply]
    refine Fin.lastCases ?_ (fun j => ?_) r
    · change (![(0 : ℂ), 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) c =
        algebraMap ℚ ℂ ((![(0 : ℚ), 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) c)
      fin_cases c <;> simp
    · have hr1 : nineDirectionSystem (fun k s => algebraMap ℚ ℂ (nineFlatCovectors k s)) j.castSucc c =
          nineQuadRow (fun s => algebraMap ℚ ℂ (nineFlatCovectors j s)) c := by fin_cases j <;> rfl
      have hr2 : nineDirectionSystem nineFlatCovectors j.castSucc c =
          nineQuadRow (nineFlatCovectors j) c := by fin_cases j <;> rfl
      rw [hr1, hr2, hquad_map]
  have hdet : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).det ≠ 0 := by
    have hmul : (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) *
        nineGridDecoder.map (algebraMap ℚ ℂ) = 1 := by
      rw [← Matrix.map_mul, hNine, Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _)]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hmul)
  have htr : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).mulVec
      (nineInverseEntries FixedTangent.metric) = nineTraceRhs := by
    have hsum10 : ∀ f : Fin 10 → ℂ, ∑ k : Fin 10, f k =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hinv_η : nineInverseEntries FixedTangent.metric = ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0] := by
      ext k; fin_cases k <;> norm_num [nineInverseEntries, FixedTangent.metric, FixedTangent.epsilonLower]
    have hdot_η : ∀ row : Fin 10 → ℂ, dotProduct row (nineInverseEntries FixedTangent.metric) = row 3 - row 5 := fun row => by
      rw [hinv_η, dotProduct, hsum10]
      change row 0 * 0 + row 1 * 0 + row 2 * 0 + row 3 * 1 + row 4 * 0 + row 5 * (-1) +
        row 6 * 0 + row 7 * 0 + row 8 * 0 + row 9 * 0 = row 3 - row 5
      ring
    ext r; rw [Matrix.mulVec, hdot_η]
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp only [Matrix.map_apply, nineTraceRhs, Fin.lastCases_last]
      change algebraMap ℚ ℂ (2 : ℚ) - algebraMap ℚ ℂ (-2 : ℚ) = 4; norm_num
    · simp only [Matrix.map_apply, nineTraceRhs, Fin.lastCases_castSucc]
      have hr : ∀ c, nineDirectionSystem nineFlatCovectors j.castSucc c = nineQuadRow (nineFlatCovectors j) c :=
        fun c => by fin_cases j <;> rfl
      rw [hr 3, hr 5]
      change algebraMap ℚ ℂ (2 * (1 : ℚ) * ((nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2)) -
        algebraMap ℚ ℂ (2 * (nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2) = 0
      simp only [map_mul, map_ofNat, map_one]; ring
  exact ⟨hM, hdet, htr⟩

/-- At `ε = 0`, any `SourceStageReadout` with symmetric `rawMetric 0`, `density 0 = 1`, and flat
`graph 0 (false, false)` has `auxMetric 0 x = FixedTangent.metric`. -/
private theorem d3_auxMetric_zero_eq_flat (hNine : T_5_2_nine_grid_right_inverse)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {M : ℕ} {C : GenerationStage M} {R : SourceStageReadout} {rPt R' : ℝ}
    (h1R' : 1 < R') (hrPt_le : rPt ≤ R.pointRadius)
    (hSR : IsSourceStageReadout C R)
    (hSym0 : ∀ x ∈ ball (0 : MPt) rPt, ∀ a b : Index, R.lift.rawMetric 0 x a b = R.lift.rawMetric 0 x b a)
    (hDen0 : ∀ x ∈ ball (0 : MPt) rPt, R.lift.density 0 x = 1)
    (hGr0 : ∀ x ∈ ball (0 : MPt) rPt, ∀ q : K5Dir, ‖q‖ < R' →
      R.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q) :
    ∀ x ∈ ball (0 : MPt) rPt, ∀ a b : Index, R.lift.auxMetric 0 x a b = FixedTangent.metric a b := by
  intro x hx
  have hxR : x ∈ ball (0 : MPt) R.pointRadius := Metric.ball_subset_ball hrPt_le hx
  have hA_det : (R.lift.auxMetric 0 x).det ≠ 0 := (hSR.2.2.1.2.1 x hxR).1
  have hA_sym : ∀ a b : Index, R.lift.auxMetric 0 x a b = R.lift.auxMetric 0 x b a := by
    intro a b
    have h1 := congrArg (residue M) ((hSR.2.2.1.2.2.2.1 x hxR).2 a b)
    have h2 := congrArg (residue M) ((hSR.2.2.1.2.2.2.1 x hxR).2 b a)
    rw [d3_residue_jetTrunc hTrunc, d3_residue_jetTrunc hTrunc, hDen0 x hx, one_pow, one_mul] at h1 h2
    rw [h1, h2, hSym0 x hx a b]
  have hAinv_sym : ∀ a b : Index, (R.lift.auxMetric 0 x)⁻¹ a b = (R.lift.auxMetric 0 x)⁻¹ b a := by
    let A := R.lift.auxMetric 0 x
    have hAt : Aᵀ = A := Matrix.ext fun a b => hA_sym b a
    have htr : (A⁻¹)ᵀ = A⁻¹ := by
      have h1 : A * (A⁻¹)ᵀ = 1 := by
        calc A * (A⁻¹)ᵀ = Aᵀ * (A⁻¹)ᵀ := by rw [hAt]
          _ = (A⁻¹ * A)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det), Matrix.transpose_one]
      have h2 := congrArg (fun X => A⁻¹ * X) h1
      rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det), Matrix.one_mul] at h2
      exact h2
    intro a b; exact congrFun (congrFun htr b) a
  have hcov_eq : ∀ j : Fin 9, nineGraphCovectors (R.lift.graph 0 (false, false)) x j =
      nineGraphCovectors (ft2FlatScalar (false, false)) x j := by
    intro j; ext idx
    have hgn : ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R' := by
      refine lt_of_le_of_lt ?_ h1R'
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; fin_cases j <;> fin_cases s <;> norm_num [nineDirectionGrid]
    have hev : (fun y => R.lift.graph 0 (false, false) y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 x]
        (fun y => ft2FlatScalar (false, false) y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy => hGr0 y hy _ hgn
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single idx 1)) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev)
  have hFlat := d3_nineDirectionSystem_flat hNine x
  have hMul : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).mulVec
      (nineInverseEntries (R.lift.auxMetric 0 x)⁻¹) = nineTraceRhs := by
    rw [← hFlat.1]
    have hsys_eq : (fun j => nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j)) =
        (fun j => nineSpinEntries (nineGraphCovectors (R.lift.graph 0 (false, false)) x j)) :=
      funext fun j => by rw [hcov_eq j]
    rw [hsys_eq]
    have hm := d3_nineDirectionSystem_mulVec_sym (nineGraphCovectors (R.lift.graph 0 (false, false)) x)
      (R.lift.auxMetric 0 x)⁻¹ hAinv_sym
    ext r; refine Fin.lastCases ?_ (fun j => ?_) r
    · rw [hm.2, nineTraceRhs, Fin.lastCases_last]
      have htr := congrArg (residue M) (hSR.2.2.1.2.1 x hxR).2.1
      rw [d3_residue_jetTrunc hTrunc, d3_residue_jetTrunc hTrunc] at htr; exact htr
    · rw [hm.1 j, nineTraceRhs, Fin.lastCases_castSucc]
      have hmem : (nineDirectionGrid (K := ℂ) j).1 ∈ ({-1, 0, 1} : Set ℂ) ∧
          (nineDirectionGrid (K := ℂ) j).2 ∈ ({-1, 0, 1} : Set ℂ) := by
        fin_cases j <;> simp [nineDirectionGrid]
      have h0 := congrArg (residue M) ((hSR.2.2.1.2.1 x hxR).2.2 _ _ hmem.1 hmem.2)
      rw [d3_residue_jetTrunc hTrunc, map_zero] at h0; exact h0
  have hVec : nineInverseEntries (R.lift.auxMetric 0 x)⁻¹ = nineInverseEntries FixedTangent.metric := by
    have h1 := congrArg (fun v => ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ))⁻¹.mulVec v)
      (hMul.trans hFlat.2.2.symm)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hFlat.2.1), Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hAinv_eq : (R.lift.auxMetric 0 x)⁻¹ = FixedTangent.metric := by
    have h0 : (R.lift.auxMetric 0 x)⁻¹ (0, 0) (0, 0) = FixedTangent.metric (0, 0) (0, 0) := congrFun hVec 0
    have h1 : (R.lift.auxMetric 0 x)⁻¹ (0, 0) (1, 0) = FixedTangent.metric (0, 0) (1, 0) := congrFun hVec 1
    have h2 : (R.lift.auxMetric 0 x)⁻¹ (0, 0) (0, 1) = FixedTangent.metric (0, 0) (0, 1) := congrFun hVec 2
    have h3 : (R.lift.auxMetric 0 x)⁻¹ (0, 0) (1, 1) = FixedTangent.metric (0, 0) (1, 1) := congrFun hVec 3
    have h4 : (R.lift.auxMetric 0 x)⁻¹ (1, 0) (1, 0) = FixedTangent.metric (1, 0) (1, 0) := congrFun hVec 4
    have h5 : (R.lift.auxMetric 0 x)⁻¹ (1, 0) (0, 1) = FixedTangent.metric (1, 0) (0, 1) := congrFun hVec 5
    have h6 : (R.lift.auxMetric 0 x)⁻¹ (1, 0) (1, 1) = FixedTangent.metric (1, 0) (1, 1) := congrFun hVec 6
    have h7 : (R.lift.auxMetric 0 x)⁻¹ (0, 1) (0, 1) = FixedTangent.metric (0, 1) (0, 1) := congrFun hVec 7
    have h8 : (R.lift.auxMetric 0 x)⁻¹ (0, 1) (1, 1) = FixedTangent.metric (0, 1) (1, 1) := congrFun hVec 8
    have h9 : (R.lift.auxMetric 0 x)⁻¹ (1, 1) (1, 1) = FixedTangent.metric (1, 1) (1, 1) := congrFun hVec 9
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2
    · exact h0
    · exact h2
    · exact h1
    · exact h3
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h2
    · exact h7
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h5
    · exact h8
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h1
    · exact h5
    · exact h4
    · exact h6
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h3
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h8
    · rw [hAinv_sym, FixedTangent.metric_symmetric]; exact h6
    · exact h9
  have hA_eq : R.lift.auxMetric 0 x = FixedTangent.metric := by
    have h1 := Matrix.mul_nonsing_inv (R.lift.auxMetric 0 x) (isUnit_iff_ne_zero.mpr hA_det)
    rw [hAinv_eq] at h1
    calc R.lift.auxMetric 0 x = R.lift.auxMetric 0 x * (FixedTangent.metric * FixedTangent.metric) := by
          rw [FixedTangent.metric_mul_self, Matrix.mul_one]
      _ = (R.lift.auxMetric 0 x * FixedTangent.metric) * FixedTangent.metric := (Matrix.mul_assoc _ _ _).symm
      _ = FixedTangent.metric := by rw [h1, Matrix.one_mul]
  intro a b; rw [hA_eq]

/-- Pointwise agreement of `generationTraceFreeSchouten` directional Taylor jets and
`germPlusRecord`/`germMinusRecord` components forces equality of `next.trialSchouten`,
`next.opticalClass`, and `next.trialRecord`. -/
private theorem d3_trialSchouten_and_record_eq
    {N D : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {prev₁ prev₂ : GenerationStage N} {next₁ next₂ : GenerationStage (N + 1)}
    {T₁ T₂ : SourceStageReadout}
    (hStep₁ : IsGenerationStep P Λ prev₁ next₁)
    (hStep₂ : IsGenerationStep P Λ prev₂ next₂)
    (hSch₁ : ∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
      MvPolynomial.eval v ((next₁.trialSchouten (r + 2)).1 a₁ b₁) =
        ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
          generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1))
    (hSch₂ : ∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
      MvPolynomial.eval v ((next₂.trialSchouten (r + 2)).1 a₁ b₁) =
        ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
          generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1))
    (hRec₁ : ∀ r a₁ j : ℕ,
      residuePlusComp (r + 2 - 2) (next₁.trialRecord (r + 2)).1 a₁ j =
        ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
          (germPlusRecord (generationEinsteinTrace (T₁.lift.rawMetric ε) 0) (T₁.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
      residueMinusComp (r + 2 - 2) (next₁.trialRecord (r + 2)).2 a₁ j =
        ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
          (germMinusRecord (generationEinsteinTrace (T₁.lift.rawMetric ε) 0) (T₁.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1))
    (hRec₂ : ∀ r a₁ j : ℕ,
      residuePlusComp (r + 2 - 2) (next₂.trialRecord (r + 2)).1 a₁ j =
        ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
          (germPlusRecord (generationEinsteinTrace (T₂.lift.rawMetric ε) 0) (T₂.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
      residueMinusComp (r + 2 - 2) (next₂.trialRecord (r + 2)).2 a₁ j =
        ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
          (germMinusRecord (generationEinsteinTrace (T₂.lift.rawMetric ε) 0) (T₂.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1))
    (hSchEq : ∀ r ≤ D, ∀ a₁ b₁ : Index, ∀ v : MPt,
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (T₁.lift.rawMetric ε) (t • v) a₁ b₁) r) (N + 1) =
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (T₂.lift.rawMetric ε) (t • v) a₁ b₁) r) (N + 1))
    (hRecEq : ∀ r ≤ D, ∀ a₁ j : ℕ,
      ampTaylorCoeff (fun ε => residuePlusComp r
        (germPlusRecord (generationEinsteinTrace (T₁.lift.rawMetric ε) 0) (T₁.lift.rawMetric ε) r) a₁ j) (N + 1) =
      ampTaylorCoeff (fun ε => residuePlusComp r
        (germPlusRecord (generationEinsteinTrace (T₂.lift.rawMetric ε) 0) (T₂.lift.rawMetric ε) r) a₁ j) (N + 1) ∧
      ampTaylorCoeff (fun ε => residueMinusComp r
        (germMinusRecord (generationEinsteinTrace (T₁.lift.rawMetric ε) 0) (T₁.lift.rawMetric ε) r) a₁ j) (N + 1) =
      ampTaylorCoeff (fun ε => residueMinusComp r
        (germMinusRecord (generationEinsteinTrace (T₂.lift.rawMetric ε) 0) (T₂.lift.rawMetric ε) r) a₁ j) (N + 1)) :
    ∀ r ≤ D,
      next₁.opticalClass (r + 2) = next₂.opticalClass (r + 2) ∧
      next₁.trialRecord (r + 2) = next₂.trialRecord (r + 2) := by
  intro r hr
  have hts : next₁.trialSchouten (r + 2) = next₂.trialSchouten (r + 2) := by
    apply Subtype.ext; funext a₁ b₁
    apply MvPolynomial.funext; intro v
    rw [hSch₁ r a₁ b₁ v, hSch₂ r a₁ b₁ v]
    simpa only [Nat.add_sub_cancel] using hSchEq r hr a₁ b₁ v
  refine ⟨by rw [hStep₁.2.2.2.2.1 (r + 2) (by omega), hStep₂.2.2.2.2.1 (r + 2) (by omega), hts], ?_⟩
  apply Prod.ext
  · apply Spinor.mixedComponent_ext (R := ℂ); intro a₁ j
    have hEqP : ∀ m₁ m₂ : ℕ, residuePlusComp (r + 2 - 2) (next₁.trialRecord (r + 2)).1 m₁ m₂ =
        residuePlusComp (r + 2 - 2) (next₂.trialRecord (r + 2)).1 m₁ m₂ := fun m₁ m₂ => by
      rw [(hRec₁ r m₁ m₂).1, (hRec₂ r m₁ m₂).1, Nat.add_sub_cancel]
      exact (hRecEq r hr m₁ m₂).1
    have hp := hEqP a₁.val j.val
    have ha : a₁.val ≤ r + 4 := Nat.lt_succ_iff.mp a₁.isLt
    have hj : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
    simpa [residuePlusComp, Nat.add_sub_cancel, ha, hj] using hp
  · apply Spinor.mixedComponent_ext (R := ℂ); intro a₁ j
    have hEqM : ∀ m₁ m₂ : ℕ, residueMinusComp (r + 2 - 2) (next₁.trialRecord (r + 2)).2 m₁ m₂ =
        residueMinusComp (r + 2 - 2) (next₂.trialRecord (r + 2)).2 m₁ m₂ := fun m₁ m₂ => by
      rw [(hRec₁ r m₁ m₂).2, (hRec₂ r m₁ m₂).2, Nat.add_sub_cancel]
      exact (hRecEq r hr m₁ m₂).2
    have hm := hEqM a₁.val j.val
    have ha : a₁.val ≤ r := Nat.lt_succ_iff.mp a₁.isLt
    have hj : j.val ≤ r + 4 := Nat.lt_succ_iff.mp j.isLt
    simpa [residueMinusComp, Nat.add_sub_cancel, ha, hj] using hm

/-- Lift `SpatialJetEqAtMarkV2 N D` of `prev.density` to `SpatialJetEqAtMarkV2 (N + 1) D` of `trial.density`. -/
private theorem d3_trial_density_jet_eq (hLift : T_5_jet_lift) (hBasic : T_5_jet_coeff_basic)
    {N D : ℕ} {rPt : ℝ} (hrPt : 0 < rPt)
    {prev₁ prev₂ : GenerationStage N} {tr₁ tr₂ : GenerationStage (N + 1)}
    (htr₁ : ∀ x ∈ ball (0 : MPt) rPt, tr₁.density x = jetCoeffLift N (prev₁.density x))
    (htr₂ : ∀ x ∈ ball (0 : MPt) rPt, tr₂.density x = jetCoeffLift N (prev₂.density x))
    (hPrev : SpatialJetEqAtMarkV2 N D prev₁.density prev₂.density) :
    SpatialJetEqAtMarkV2 (N + 1) D tr₁.density tr₂.density := by
  have heq₁ : ∀ l ≤ N + 1, (fun x => jetCoeff (N + 1) (tr₁.density x) l) =ᶠ[𝓝 (0 : MPt)]
      (fun x => if l ≤ N then jetCoeff N (prev₁.density x) l else 0) := by
    intro l _
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
    rw [htr₁ x hx, (hLift N).2.1]
    by_cases hle : l ≤ N
    · simp [hle]
    · simp only [hle, ↓reduceIte]; exact (hBasic N).2.2.1 _ l (by omega)
  have heq₂ : ∀ l ≤ N + 1, (fun x => jetCoeff (N + 1) (tr₂.density x) l) =ᶠ[𝓝 (0 : MPt)]
      (fun x => if l ≤ N then jetCoeff N (prev₂.density x) l else 0) := by
    intro l _
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
    rw [htr₂ x hx, (hLift N).2.1]
    by_cases hle : l ≤ N
    · simp [hle]
    · simp only [hle, ↓reduceIte]; exact (hBasic N).2.2.1 _ l (by omega)
  constructor
  · intro l hl
    by_cases hle : l ≤ N
    · exact ⟨(hPrev.1 l hle).1.congr ((heq₁ l hl).mono fun x hx => by simpa [hle] using hx.symm),
        (hPrev.1 l hle).2.congr ((heq₂ l hl).mono fun x hx => by simpa [hle] using hx.symm)⟩
    · exact ⟨(analyticAt_const (v := (0 : ℂ))).congr ((heq₁ l hl).mono fun x hx => by simpa [hle] using hx.symm),
        (analyticAt_const (v := (0 : ℂ))).congr ((heq₂ l hl).mono fun x hx => by simpa [hle] using hx.symm)⟩
  · intro l hl m hm
    rw [((heq₁ l hl).iteratedFDeriv ℂ m).eq_of_nhds, ((heq₂ l hl).iteratedFDeriv ℂ m).eq_of_nhds]
    by_cases hle : l ≤ N
    · simpa [hle] using hPrev.2 l hle m hm
    · simp [hle]

/-- First-order spatial jet equality of `prev.density` implies exact equality of
`generationJetDerivative (N + 1) next.density 0 v` for all `v : MPt`. -/
private theorem d3_next_density_deriv_eq (hBasic : T_5_jet_coeff_basic) (hTrunc : T_6_jet_coeff_trunc_formula)
    {N : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {prev₁ prev₂ : GenerationStage N} {next₁ next₂ bc₁ bc₂ : GenerationStage (N + 1)}
    {K₁ K₂ : SourceStageReadout}
    (hStep₁ : IsGenerationStep P Λ prev₁ next₁) (hStep₂ : IsGenerationStep P Λ prev₂ next₂)
    (hSR₁ : IsSourceStageReadout bc₁ K₁) (hSR₂ : IsSourceStageReadout bc₂ K₂)
    (hbc₁ : next₁.densityBeforeConstantCorrection = bc₁.density)
    (hbc₂ : next₂.densityBeforeConstantCorrection = bc₂.density)
    (hder₁ : ∀ v : MPt, generationJetDerivative (N + 1) bc₁.density 0 v =
      jetCoeffLift N (generationJetDerivative N prev₁.density 0 v))
    (hder₂ : ∀ v : MPt, generationJetDerivative (N + 1) bc₂.density 0 v =
      jetCoeffLift N (generationJetDerivative N prev₂.density 0 v))
    (hPrev1 : SpatialJetEqAtMarkV2 N 1 prev₁.density prev₂.density) :
    ∀ v : MPt, generationJetDerivative (N + 1) next₁.density 0 v =
      generationJetDerivative (N + 1) next₂.density 0 v := by
  have hquad0 : ∀ c : ℂ, HasFDerivAt (fun x : MPt => c * metricPair FixedTangent.metric x x) (0 : MPt →L[ℂ] ℂ) 0 := by
    intro c
    have hmp : ∀ x : MPt, metricPair FixedTangent.metric x x =
        ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (x a * x b) := fun x => by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hmp]
    have hpair : ∀ a b : Index, HasFDerivAt (fun x : MPt => x a * x b) (0 : MPt →L[ℂ] ℂ) 0 := fun a b => by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt (x := (0 : MPt))).mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt (x := (0 : MPt)))
      have h0 : ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a) (0 : MPt)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b +
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b) (0 : MPt)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a = (0 : MPt →L[ℂ] ℂ) := by
        ext v; simp
      rw [h0] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hsum_fin : ∀ {ι : Type} (s : Finset ι) (f : ι → MPt → ℂ),
        (∀ i ∈ s, HasFDerivAt (f i) (0 : MPt →L[ℂ] ℂ) 0) →
        HasFDerivAt (fun x : MPt => ∑ i ∈ s, f i x) (0 : MPt →L[ℂ] ℂ) 0 := by
      intro ι s f hf; classical
      induction s using Finset.induction with
      | empty => simpa using hasFDerivAt_const (0 : ℂ) (0 : MPt)
      | @insert a t ha ih =>
        have heq : (fun x : MPt => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
          funext fun x => Finset.sum_insert ha
        rw [heq]
        have h2 := (hf a (Finset.mem_insert_self a t)).fun_add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        rw [add_zero] at h2; exact h2
    have hsum : HasFDerivAt (fun x : MPt => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (x a * x b)) (0 : MPt →L[ℂ] ℂ) 0 :=
      hsum_fin (ι := Index) Finset.univ _ fun a _ => hsum_fin (ι := Index) Finset.univ _ fun b _ => by
        have h1 := (hpair a b).const_mul (FixedTangent.metric a b)
        have h0 : FixedTangent.metric a b • (0 : MPt →L[ℂ] ℂ) = 0 := by ext v; simp
        rw [h0] at h1; exact h1
    have h2 := hsum.const_mul c
    have h0 : c • (0 : MPt →L[ℂ] ℂ) = 0 := by ext v; simp
    rw [h0] at h2; exact h2
  have hbc_diff : ∀ (bc : GenerationStage (N + 1)) (K : SourceStageReadout),
      IsSourceStageReadout bc K → ∀ l ≤ N + 1, DifferentiableAt ℂ (fun x => jetCoeff (N + 1) (bc.density x) l) 0 := by
    intro bc K hSR l hl
    have hAn0 := (hSR.2.2.2.1 0 (Metric.mem_ball_self hSR.1)).1
    obtain ⟨η, hη, hη_an⟩ := Metric.eventually_nhds_iff_ball.mp hAn0.eventually_analyticAt
    let r0 := min η K.pointRadius
    have hr0 : 0 < r0 := lt_min hη hSR.1
    have hAnBox : AnalyticOnNhd ℂ (fun u : ℂ × MPt => K.lift.density u.1 u.2) (ball 0 r0 ×ˢ ball 0 r0) := fun u hu =>
      hη_an u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)
    have hA := d3_anOn_ampTaylorCoeff isOpen_ball hr0 hAnBox l 0 (Metric.mem_ball_self hr0)
    have hev : (fun x => ampTaylorCoeff (fun ε => K.lift.density ε x) l) =ᶠ[𝓝 (0 : MPt)]
        (fun x => jetCoeff (N + 1) (bc.density x) l) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)] with x hx
      rw [(hSR.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (min_le_right _ _) hx)).1, hTrunc (N + 1) _ l]
      simp [hl]
    exact (hA.congr hev).differentiableAt
  have hnext_eq_bc : ∀ (prev : GenerationStage N) (next bc : GenerationStage (N + 1)) (K : SourceStageReadout),
      IsGenerationStep P Λ prev next → IsSourceStageReadout bc K →
      next.densityBeforeConstantCorrection = bc.density →
      ∀ v : MPt, generationJetDerivative (N + 1) next.density 0 v = generationJetDerivative (N + 1) bc.density 0 v := by
    intro prev next bc K hStep hSR hbc v
    unfold generationJetDerivative
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlN : l ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    congr 2
    let c : ℂ := ((if N = 0 then Λ else 0) - next.scalarBeforeConstantCorrection) / 12
    have hcoeff_eq : (fun y => jetCoeff (N + 1) (next.density y) l) =
        fun y => jetCoeff (N + 1) (bc.density y) l +
          (if l = N + 1 then c * metricPair FixedTangent.metric y y else 0) := by
      funext y
      rw [hStep.2.2.2.2.2.2 y, hbc, (hBasic (N + 1)).1]
      have hrw : highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) (c * metricPair FixedTangent.metric y y) =
          (c * metricPair FixedTangent.metric y y) • parameter (N + 1) ^ (N + 1) := by
        rw [highestGenerator, Algebra.smul_def, mul_comm]
      rw [hrw, (hBasic (N + 1)).2.1, (hBasic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl]
      by_cases heq : l = N + 1 <;> simp [heq]
    rw [hcoeff_eq]
    by_cases heq : l = N + 1
    · simp only [heq, ↓reduceIte]
      have hadd := ((hbc_diff bc K hSR (N + 1) le_rfl).hasFDerivAt.add (hquad0 c)).fderiv
      rw [add_zero] at hadd; exact congrArg (fun L : MPt →L[ℂ] ℂ => L v) hadd
    · simp only [heq, ↓reduceIte, add_zero]
  intro v
  rw [hnext_eq_bc prev₁ next₁ bc₁ K₁ hStep₁ hSR₁ hbc₁ v,
    hnext_eq_bc prev₂ next₂ bc₂ K₂ hStep₂ hSR₂ hbc₂ v, hder₁ v, hder₂ v]
  congr 1
  unfold generationJetDerivative
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  congr 2
  have h1 := congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => MPt) ℂ => T (fun _ => v))
    (hPrev1.2 l hlN 1 le_rfl)
  simpa [iteratedFDeriv_one_apply] using h1

/-! ## Section 5: Stage-`N` Induction and Final Assembly (`S_5_9_stage_prefix_determination_v1_v1`) -/

/-- Core inductive invariant at stage `N` and transverse jet order `D`: agreement of independent
logarithm coefficients modulo `k5Ideal (supplementTubeOverlap δ R j i) (D + 1)` and agreement
of selected densities via `SpatialJetEqAtMarkV2 N D`. -/
private def D3StageCore (P : GenerationPresentation) (N D : ℕ)
    (C₁ C₂ : GenerationStage N) : Prop :=
  (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
    (∀ i j, supplementTubeOverlap δ R i j ⊆ C₁.overlap i j ∩ C₂.overlap i j) ∧
    ∀ i j, P.independent i j → ∀ k < N,
      (fun z => C₁.logCoeff i j (k + 1) z - C₂.logCoeff i j (k + 1) z) ∈
        k5Ideal (supplementTubeOverlap δ R j i) (D + 1)) ∧
  SpatialJetEqAtMarkV2 N D C₁.density C₂.density

/-- Induction on `N` proving `D3StageCore P N D (E₁.stage N 0) (E₂.stage N 0)` for all `(N, D)`. -/
private theorem d3_stage_core_ind
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hD2 : T_5_9_repair_lift_filtration_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD3a : T_5_9_first_lift_prefix_v1)
    (hGr : T_5_9_stage_graph_prefix_v1)
    (hMC : T_5_9_stage_metric_curv_prefix_v1)
    (hDen : T_5_9_stage_density_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hLift : T_5_jet_lift)
    (hNine : T_5_2_nine_grid_right_inverse)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (P : GenerationPresentation) (hP : IsP59RepairPresentation P) :
    ∀ N D : ℕ, ∃ R_in : ℕ,
      ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
        IsOriginalInput a₁ → IsOriginalInput a₂ →
        (∀ r ≤ R_in, generationPlus a₁ r = generationPlus a₂ r ∧
          generationMinus a₁ r = generationMinus a₂ r) →
        ∀ (E₁ E₂ : Sec5ExecutionTranscript 0),
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₁) E₁ →
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₂) E₂ →
          D3StageCore P N D (E₁.stage N 0) (E₂.stage N 0) := by
  intro N
  induction N with
  | zero =>
    intro D
    refine ⟨0, fun Λ a₁ a₂ _ _ _ E₁ E₂ hE₁ hE₂ => ?_⟩
    obtain ⟨δ₁, R₁, hδ₁, h1R₁, _, hOv₁⟩ := d3_finite_contact_has_tube_overlap (hE₁.1.1.1.2.2.2 0 (Set.mem_univ _) |>.1 0)
    obtain ⟨δ₂, R₂, hδ₂, h1R₂, _, hOv₂⟩ := d3_finite_contact_has_tube_overlap (hE₂.1.1.1.2.2.2 0 (Set.mem_univ _) |>.1 0)
    refine ⟨⟨min δ₁ δ₂, min R₁ R₂, lt_min hδ₁ hδ₂, lt_min h1R₁ h1R₂,
      fun i j z hz => ⟨hOv₁ i j (d3_supplementTubeOverlap_mono (min_le_left _ _) (min_le_left _ _) i j hz),
        hOv₂ i j (d3_supplementTubeOverlap_mono (min_le_right _ _) (min_le_right _ _) i j hz)⟩,
      fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩, ?_⟩
    have hd1 : (E₁.stage 0 0).density = fun _ => 1 := funext (hE₁.1.1.1.2.2.2 0 (Set.mem_univ _) |>.2.2.1)
    have hd2 : (E₂.stage 0 0).density = fun _ => 1 := funext (hE₂.1.1.1.2.2.2 0 (Set.mem_univ _) |>.2.2.1)
    rw [hd1, hd2]
    exact ⟨fun l _ => ⟨analyticAt_const, analyticAt_const⟩, fun _ _ _ _ => rfl⟩
  | succ N ih =>
    intro D
    -- Compute all uniform jet-loss budgets backwards from `(N + 1, D)`
    obtain ⟨D_aux, hDen_step⟩ := hDen (N + 1) D
    obtain ⟨D_gr, hMC_next⟩ := hMC (N + 1) D_aux
    obtain ⟨D_pt, hGr_next⟩ := hGr (N + 1) D_gr
    let D_log_next : ℕ := max D (D_pt + (N + 1) * (N + 2) + 1)
    obtain ⟨D_tr_mc, hMC_tr⟩ := hMC (N + 1) D_log_next
    obtain ⟨D_tr_pt, hGr_tr⟩ := hGr (N + 1) D_tr_mc
    let D_tr_log : ℕ := D_tr_pt + (N + 1) * (N + 2) + 1
    let D_log_all : ℕ := max D_log_next D_tr_log
    let D_zl_log : ℕ := D_log_all + (N + 1) + (N + 1) * (N + 2) + 1
    let D_prev : ℕ := max D_zl_log (max D_tr_mc 1)
    obtain ⟨R_prev, hIH⟩ := ih D_prev
    refine ⟨max R_prev D_zl_log, fun Λ a₁ a₂ ha₁ ha₂ hAgree E₁ E₂ hE₁ hE₂ => ?_⟩
    have hCorePrev := hIH Λ a₁ a₂ ha₁ ha₂ (fun r hr => hAgree r (le_trans hr (le_max_left _ _))) E₁ E₂ hE₁ hE₂
    -- Unpack transcript clauses for `E₁, E₂` at `p = 0` and stage `N`
    let prev₁ := E₁.stage N 0; let prev₂ := E₂.stage N 0
    let next₁ := E₁.stage (N + 1) 0; let next₂ := E₂.stage (N + 1) 0
    let zl₁ := E₁.zeroLift N 0; let zl₂ := E₂.zeroLift N 0
    let tr₁ := E₁.trial N 0; let tr₂ := E₂.trial N 0
    let bc₁ := E₁.beforeConstant N 0; let bc₂ := E₂.beforeConstant N 0
    let R₁ := E₁.readout (N + 1) 0; let R₂ := E₂.readout (N + 1) 0
    let T₁ := E₁.trialReadout N 0; let T₂ := E₂.trialReadout N 0
    let K₁ := E₁.beforeConstantReadout N 0; let K₂ := E₂.beforeConstantReadout N 0
    have hInd : ∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i) := hE₁.1.1.1.2.2.1
    have hExec₁ := hE₁.1.1.1.2.2.2 0 (Set.mem_univ _)
    have hExec₂ := hE₂.1.1.1.2.2.2 0 (Set.mem_univ _)
    have hTr₁ := hE₁.1.1.2 0 (Set.mem_univ _) N
    have hTr₂ := hE₂.1.1.2 0 (Set.mem_univ _) N
    have hAn₁ := hE₁.2.1 0 (Set.mem_univ _)
    have hAn₂ := hE₂.2.1 0 (Set.mem_univ _)
    have hMk₁ := hE₁.2.2.1 0 (Set.mem_univ _)
    have hMk₂ := hE₂.2.2.1 0 (Set.mem_univ _)
    have hSup₁ := hE₁.2.2.2.1
    have hSup₂ := hE₂.2.2.2.1
    have hFix₁ := hE₁.2.2.2.2 0 (Set.mem_univ _)
    have hFix₂ := hE₂.2.2.2.2 0 (Set.mem_univ _)
    have hStep₁ : IsGenerationStep P Λ prev₁ next₁ := hExec₁.2.2.2.2.2.2.2 N
    have hStep₂ : IsGenerationStep P Λ prev₂ next₂ := hExec₂.2.2.2.2.2.2.2 N
    -- Step A: Common overlap tube `supplementTubeOverlap δ0 R0` inside `next₁.overlap ∩ next₂.overlap`
    -- (and inside `prev` tube + `p59FirstLiftLog` tube when `N = 0`)
    obtain ⟨δ_p, R_p, hδ_p, h1R_p, hOv_p, hLogPrev⟩ := hCorePrev.1
    obtain ⟨δ_n1, R_n1, hδ_n1, h1R_n1, _, hOv_n1⟩ := d3_finite_contact_has_tube_overlap (hExec₁.1 (N + 1))
    obtain ⟨δ_n2, R_n2, hδ_n2, h1R_n2, _, hOv_n2⟩ := d3_finite_contact_has_tube_overlap (hExec₂.1 (N + 1))
    obtain ⟨δ_fl, R_fl, hδ_fl, h1R_fl, hFirstLift⟩ := hD3a.2.2.1 D_zl_log a₁ a₂ ha₁ ha₂
      (fun r hr => hAgree r (le_trans hr (le_max_right _ _)))
    let δ0 := min (min δ_p δ_fl) (min δ_n1 δ_n2)
    let R0 := min (min R_p R_fl) (min R_n1 R_n2)
    have hδ0 : 0 < δ0 := lt_min (lt_min hδ_p hδ_fl) (lt_min hδ_n1 hδ_n2)
    have h1R0 : 1 < R0 := lt_min (lt_min h1R_p h1R_fl) (lt_min h1R_n1 h1R_n2)
    have hOv0 : ∀ i j, supplementTubeOverlap δ0 R0 i j ⊆ next₁.overlap i j ∩ next₂.overlap i j := fun i j z hz =>
      ⟨hOv_n1 i j (d3_supplementTubeOverlap_mono (le_trans (min_le_right _ _) (min_le_left _ _))
          (le_trans (min_le_right _ _) (min_le_left _ _)) i j hz),
       hOv_n2 i j (d3_supplementTubeOverlap_mono (le_trans (min_le_right _ _) (min_le_right _ _))
          (le_trans (min_le_right _ _) (min_le_right _ _)) i j hz)⟩
    have hSub_p : ∀ i j, supplementTubeOverlap δ0 R0 i j ⊆ supplementTubeOverlap δ_p R_p i j := fun i j =>
      d3_supplementTubeOverlap_mono (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_left _ _) (min_le_left _ _)) i j
    have hSub_fl : ∀ i j, supplementTubeOverlap δ0 R0 i j ⊆ supplementTubeOverlap δ_fl R_fl i j := fun i j =>
      d3_supplementTubeOverlap_mono (le_trans (min_le_left _ _) (min_le_right _ _))
        (le_trans (min_le_left _ _) (min_le_right _ _)) i j
    -- Step B: `zl.logCoeff` cubic gauge & jet agreement modulo `D_zl_log + 1`, hence `zl.point` & `P.repair`!
    have hZL_cubic : ∀ i j, P.independent i j → ∀ k < N + 1,
        zl₁.logCoeff i j (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ0 R0 j i) ∧
        zl₂.logCoeff i j (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ0 R0 j i) := by
      intro i j hij k hk
      have hOji := d3_isOpen_supplementTubeOverlap hCont δ0 R0 j i
      by_cases hkN : k < N
      · constructor
        · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _
            (d3_ideal_restrict hId hOji (fun z hz => hStep₁.1 j i (hOv0 j i hz).1) (hExec₁.2.2.2.2.2.2.1 N i j (k + 1)))
            fun z hz => ((hTr₁.2.2.1.2.1 i j hij z (hOv0 j i hz).1).2 (k + 1) (by omega)).symm
        · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _
            (d3_ideal_restrict hId hOji (fun z hz => hStep₂.1 j i (hOv0 j i hz).2) (hExec₂.2.2.2.2.2.2.1 N i j (k + 1)))
            fun z hz => ((hTr₂.2.2.1.2.1 i j hij z (hOv0 j i hz).2).2 (k + 1) (by omega)).symm
      · have heq : k = N := by omega
        subst k
        by_cases hN0 : N = 0
        · subst hN0
          exact ⟨d3_ideal_restrict hId hOji (fun z hz => (hOv0 j i hz).1) (hSup₁.2 0 (Set.mem_univ _) i j hij),
            d3_ideal_restrict hId hOji (fun z hz => (hOv0 j i hz).2) (hSup₂.2 0 (Set.mem_univ _) i j hij)⟩
        · constructor
          · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hOji 3)
              fun z hz => ((hTr₁.2.2.1.2.1 i j hij z (hOv0 j i hz).1).1 hN0).symm
          · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hOji 3)
              fun z hz => ((hTr₂.2.2.1.2.1 i j hij z (hOv0 j i hz).2).1 hN0).symm
    have hZL_logJet : ∀ i j, P.independent i j → ∀ k < N + 1,
        (fun z => zl₁.logCoeff i j (k + 1) z - zl₂.logCoeff i j (k + 1) z) ∈
          k5Ideal (supplementTubeOverlap δ0 R0 j i) (D_zl_log + 1) := by
      intro i j hij k hk
      have hOji := d3_isOpen_supplementTubeOverlap hCont δ0 R0 j i
      by_cases hkN : k < N
      · have h1 := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_zl_log + 1) (n := D_prev + 1) _ (by simp only [D_prev]; omega)
          (d3_ideal_restrict hId hOji (hSub_p j i) (hLogPrev i j hij k hkN))
        refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun z hz => ?_
        rw [(hTr₁.2.2.1.2.1 i j hij z (hOv0 j i hz).1).2 (k + 1) (by omega),
          (hTr₂.2.2.1.2.1 i j hij z (hOv0 j i hz).2).2 (k + 1) (by omega)]
      · have heq : k = N := by omega
        subst k
        by_cases hN0 : N = 0
        · subst hN0
          have h1 := d3_ideal_restrict hId hOji (hSub_fl j i) (hFirstLift i j)
          refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun z hz => ?_
          dsimp only [zl₁, zl₂]
          rw [hFix₁.1 i j hij z (hOv0 j i hz).1, hFix₂.1 i j hij z (hOv0 j i hz).2]; rfl
        · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3_ideal_zero hOji _) fun z hz => ?_
          rw [(hTr₁.2.2.1.2.1 i j hij z (hOv0 j i hz).1).1 hN0,
            (hTr₂.2.2.1.2.1 i j hij z (hOv0 j i hz).2).1 hN0, sub_self]
    have hZL_ptJet : ∀ i j q, ContactNormalJetEq (N + 1) (D_log_all + (N + 1)) (supplementTubeOverlap δ0 R0 i j)
        (fun z => zl₁.point i j z q) (fun z => zl₂.point i j z q) :=
      d3_contact_all_pairs_jet hCalc hEng hD3a hId hOsg hCoc hCont hTrunc hRing hBasic hInd
        zl₁.point zl₂.point zl₁.logCoeff zl₂.logCoeff
        (fun a b q l => ((hFix₁.2 N).2.2.1 a b |>.1 q l).mono fun z hz => (hOv0 a b hz).1)
        (fun a b q l => ((hFix₂.2 N).2.2.1 a b |>.1 q l).mono fun z hz => (hOv0 a b hz).2)
        (fun a b z hz => (hFix₁.2 N).2.2.1 a b |>.2 z (hOv0 a b hz).1)
        (fun a b z hz => (hFix₂.2 N).2.2.1 a b |>.2 z (hOv0 a b hz).2)
        (fun a b z hz q => hTr₁.2.2.1.2.2.2.2.1 a b z (hOv0 a b hz).1 q)
        (fun a b z hz q => hTr₂.2.2.1.2.2.2.2.1 a b z (hOv0 a b hz).2 q)
        (fun a b hab z hz q => hTr₁.2.2.1.2.2.2.1 a b hab z (hOv0 a b hz).1 q)
        (fun a b hab z hz q => hTr₂.2.2.1.2.2.2.1 a b hab z (hOv0 a b hz).2 q)
        hZL_cubic
        (fun a b hab k hk => hZL_logJet a b hab k hk)
    obtain ⟨δ_rep, R_rep, hδ_rep, hδ_rep_le, h1R_rep, hR_rep_lt, hRepJet⟩ :=
      d3_trialDefect_cocycle_and_repair hCalc hD2 hEng hId hOsg hCoc hCont hTrunc hRing hBasic hP hδ0 h1R0
        hOv0 hTr₁.2.2.1 hTr₂.2.2.1 hTr₁.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.1
        (fun i j q => ((hFix₁.2 N).2.2.1 i j).1 q) (fun i j q => ((hFix₂.2 N).2.2.1 i j).1 q)
        (fun i j => ((hFix₁.2 N).2.2.1 i j).2) (fun i j => ((hFix₂.2 N).2.2.1 i j).2) hZL_ptJet
    have hSub_rep0 : ∀ i j, supplementTubeOverlap δ_rep R_rep i j ⊆ supplementTubeOverlap δ0 R0 i j := fun i j =>
      d3_supplementTubeOverlap_mono hδ_rep_le (le_of_lt hR_rep_lt) i j
    have hOv_rep : ∀ i j, supplementTubeOverlap δ_rep R_rep i j ⊆ next₁.overlap i j ∩ next₂.overlap i j :=
      fun i j => Subset.trans (hSub_rep0 i j) (hOv0 i j)
    -- Step C: `trial.logCoeff` → `trial.point` → `trial.graph` → `trial.rawMetric` → `trialSchouten` & `trialRecord`
    have hTr_logJet : ∀ i j, P.independent i j → ∀ k < N + 1,
        (fun z => tr₁.logCoeff i j (k + 1) z - tr₂.logCoeff i j (k + 1) z) ∈
          k5Ideal (supplementTubeOverlap δ_rep R_rep j i) (D_log_all + 1) := by
      intro i j hij k hk
      have hOji := d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep j i
      by_cases hkN : k < N
      · have h1 := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_log_all + 1) (n := D_prev + 1) _ (by simp only [D_prev, D_zl_log]; omega)
          (d3_ideal_restrict hId hOji (Subset.trans (hSub_rep0 j i) (hSub_p j i)) (hLogPrev i j hij k hkN))
        refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun z hz => ?_
        rw [(hTr₁.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).1).2 (k + 1) (by omega),
          (hTr₂.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).2).2 (k + 1) (by omega)]
      · have heq : k = N := by omega
        subst k
        have hzl := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_log_all + 1) (n := D_zl_log + 1) _ (by simp only [D_zl_log]; omega)
          (d3_ideal_restrict hId hOji (hSub_rep0 j i) (hZL_logJet i j hij N (Nat.lt_succ_self N)))
        have hsub := ((hId 5 k5NormalIdx _ hOji).2.2.1 (D_log_all + 1) _ _ hzl (hRepJet i j)).2
        refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ hsub fun z hz => ?_
        rw [(hTr₁.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).1).1,
          (hTr₂.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).2).1]
        dsimp only [Pi.sub_apply, zl₁, zl₂, next₁, next₂]; ring
    have hTr_cubic : ∀ i j, P.independent i j → ∀ k < N + 1,
        tr₁.logCoeff i j (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ_rep R_rep j i) ∧
        tr₂.logCoeff i j (k + 1) ∈ k5CubicGauge (supplementTubeOverlap δ_rep R_rep j i) := by
      intro i j hij k hk
      have hOji := d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep j i
      by_cases hkN : k < N
      · constructor
        · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _
            (d3_ideal_restrict hId hOji (fun z hz => hStep₁.1 j i (hOv_rep j i hz).1) (hExec₁.2.2.2.2.2.2.1 N i j (k + 1)))
            fun z hz => ((hTr₁.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).1).2 (k + 1) (by omega)).symm
        · refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _
            (d3_ideal_restrict hId hOji (fun z hz => hStep₂.1 j i (hOv_rep j i hz).2) (hExec₂.2.2.2.2.2.2.1 N i j (k + 1)))
            fun z hz => ((hTr₂.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).2).2 (k + 1) (by omega)).symm
      · have heq : k = N := by omega
        subst k
        constructor
        · have h1 := d3_ideal_restrict hId hOji (hSub_rep0 j i) (hZL_cubic i j hij N (Nat.lt_succ_self N)).1
          have h2 := d3_ideal_restrict hId hOji (fun z hz => (hOv_rep j i hz).1) (hTr₁.2.2.2.2.2.2.1 i j)
          exact (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ (((hId 5 k5NormalIdx _ hOji).2.2.1 3 _ _ h1 h2).2)
            fun z hz => ((hTr₁.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).1).1).symm
        · have h1 := d3_ideal_restrict hId hOji (hSub_rep0 j i) (hZL_cubic i j hij N (Nat.lt_succ_self N)).2
          have h2 := d3_ideal_restrict hId hOji (fun z hz => (hOv_rep j i hz).2) (hTr₂.2.2.2.2.2.2.1 i j)
          exact (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ (((hId 5 k5NormalIdx _ hOji).2.2.1 3 _ _ h1 h2).2)
            fun z hz => ((hTr₂.2.2.2.2.2.2.2.2.1 i j hij z (hOv_rep j i hz).2).1).symm
    have hOv_tr : ∀ i j, supplementTubeOverlap δ_rep R_rep i j ⊆ tr₁.overlap i j ∩ tr₂.overlap i j := fun i j z hz =>
      ⟨hTr₁.2.2.2.2.2.1 i j (hOv_rep i j hz).1, hTr₂.2.2.2.2.2.1 i j (hOv_rep i j hz).2⟩
    have hTr_res : ∀ i j, ∀ z ∈ supplementTubeOverlap δ_rep R_rep i j,
        (fun q => residue (N + 1) (tr₁.point i j z q)) = k5Transition i j z ∧
        (fun q => residue (N + 1) (tr₂.point i j z q)) = k5Transition i j z := fun i j z hz =>
      ⟨d3_contact_point_residue_flat hCoc hTrunc hInd hTr₁.2.2.2.1 hTr₁.2.2.2.2.2.2.2.2.2.1 i j z (hOv_tr i j hz).1 hz.2.1,
       d3_contact_point_residue_flat hCoc hTrunc hInd hTr₂.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.1 i j z (hOv_tr i j hz).2 hz.2.1⟩
    have hTr_ptJet : ∀ i j q, ContactNormalJetEq (N + 1) D_tr_pt (supplementTubeOverlap δ_rep R_rep i j)
        (fun z => tr₁.point i j z q) (fun z => tr₂.point i j z q) :=
      d3_contact_all_pairs_jet hCalc hEng hD3a hId hOsg hCoc hCont hTrunc hRing hBasic hInd
        tr₁.point tr₂.point tr₁.logCoeff tr₂.logCoeff
        (fun a b q l => (hTr₁.2.2.2.1.2.2.2.2.1 a b q l).mono fun z hz => (hOv_tr a b hz).1)
        (fun a b q l => (hTr₂.2.2.2.1.2.2.2.2.1 a b q l).mono fun z hz => (hOv_tr a b hz).2)
        (fun a b z hz => (hTr_res a b z hz).1) (fun a b z hz => (hTr_res a b z hz).2)
        (fun a b z hz q => (hTr₁.2.2.2.1.2.2.2.2.2.1 a b z (hOv_tr a b hz).1).2 q)
        (fun a b z hz q => (hTr₂.2.2.2.1.2.2.2.2.2.1 a b z (hOv_tr a b hz).2).2 q)
        (fun a b hab z hz q => hTr₁.2.2.2.2.2.2.2.2.2.1 a b hab z (hOv_tr a b hz).1 q)
        (fun a b hab z hz q => hTr₂.2.2.2.2.2.2.2.2.2.1 a b hab z (hOv_tr a b hz).2 q)
        hTr_cubic
        (fun a b hab k hk => hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep b a)
          (m := D_tr_pt + (N + 1) * (N + 2) + 2) (n := D_log_all + 1) _ (by simp only [D_log_all, D_tr_log]; omega) (hTr_logJet a b hab k hk))
    obtain ⟨rε_tr, rPt_tr0, R'_tr, hrε_tr, hrPt_tr0, h1R'_tr, hrPt_tr0_le, hR'_tr_le, hTrGr_an, _⟩ :=
      hGr_tr tr₁ tr₂ T₁ T₂ δ_rep R_rep hδ_rep h1R_rep hTr₁.2.2.2.1 hTr₂.2.2.2.1
        hTr₁.2.2.2.2.1 hTr₂.2.2.2.2.1 (hAn₁ N).2.1 (hAn₂ N).2.1 hOv_tr hTr_res
        (hFix₁.2 N).2.1 (hFix₂.2 N).2.1 hTr_ptJet
    -- Shrink `rPt_tr` so `prev.density` residue = 1 holds on `ball 0 rPt_tr`
    let rPt_tr := min rPt_tr0 (min (E₁.readout N 0).pointRadius (E₂.readout N 0).pointRadius)
    have hrPt_tr : 0 < rPt_tr := lt_min hrPt_tr0 (lt_min (hTr₁.1.1.1) (hTr₂.1.1.1))
    have hTrGr_id : ∀ l ≤ N + 1,
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          T₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
          T₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
        k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
          {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_tr) ∧ ‖w 4‖ < R'_tr ∧ ‖w 5‖ < R'_tr}
          (D_tr_mc + 1) := fun l hl => by
      have hUopen : IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_tr) ∧ ‖w 4‖ < R'_tr ∧ ‖w 5‖ < R'_tr} := by
        have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_tr} := by
          rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_tr} =
              ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ < rPt_tr} by ext; simp]
          exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
        exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
      exact d3_ideal_restrict hId hUopen
        (U := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_tr0) ∧ ‖w 4‖ < R'_tr ∧ ‖w 5‖ < R'_tr})
        (fun w hw => ⟨fun k => lt_of_lt_of_le (hw.1 k) (min_le_left _ _), hw.2.1, hw.2.2⟩)
        ((hTrGr_an (false, false)).2.2 l hl)
    have hTrFlat : ∀ x ∈ ball (0 : MPt) rPt_tr,
        T₁.lift.density 0 x = 1 ∧ T₂.lift.density 0 x = 1 ∧
        ∀ q : K5Dir, ‖q‖ < R'_tr →
          T₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
          T₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q := by
      intro x hx
      have hxT1 : x ∈ ball (0 : MPt) T₁.pointRadius :=
        Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_tr0_le (min_le_left _ _))) hx
      have hxT2 : x ∈ ball (0 : MPt) T₂.pointRadius :=
        Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_tr0_le (min_le_right _ _))) hx
      have hxP1 : x ∈ ball (0 : MPt) (E₁.readout N 0).pointRadius :=
        Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hx
      have hxP2 : x ∈ ball (0 : MPt) (E₂.readout N 0).pointRadius :=
        Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hx
      have hd1 : T₁.lift.density 0 x = 1 := by
        have h := congrArg (residue (N + 1)) (hTr₁.2.2.2.2.1.2.2.1.2.2.2.1 x hxT1).1
        rw [d3_residue_jetTrunc hTrunc, hTr₁.2.2.2.2.2.2.2.2.2.2.2.1 x hxT1] at h
        have hr : residue (N + 1) (jetCoeffLift N (prev₁.density x)) = residue N (prev₁.density x) := by
          rw [d3_residue_eq_jetCoeff_zero, d3_residue_eq_jetCoeff_zero]; exact (hLift N).2.1 (prev₁.density x) 0
        rw [hr, (hFix₁.2 N).1 x hxP1 |>.1] at h; exact h.symm
      have hd2 : T₂.lift.density 0 x = 1 := by
        have h := congrArg (residue (N + 1)) (hTr₂.2.2.2.2.1.2.2.1.2.2.2.1 x hxT2).1
        rw [d3_residue_jetTrunc hTrunc, hTr₂.2.2.2.2.2.2.2.2.2.2.2.1 x hxT2] at h
        have hr : residue (N + 1) (jetCoeffLift N (prev₂.density x)) = residue N (prev₂.density x) := by
          rw [d3_residue_eq_jetCoeff_zero, d3_residue_eq_jetCoeff_zero]; exact (hLift N).2.1 (prev₂.density x) 0
        rw [hr, (hFix₂.2 N).1 x hxP2 |>.1] at h; exact h.symm
      refine ⟨hd1, hd2, fun q hq => ?_⟩
      have hg1 := congrArg (residue (N + 1)) (hTr₁.2.2.2.2.1.2.2.1.1 (false, false) x hxT1 q (lt_of_lt_of_le hq (le_trans hR'_tr_le (min_le_left _ _))))
      have hg2 := congrArg (residue (N + 1)) (hTr₂.2.2.2.2.1.2.2.1.1 (false, false) x hxT2 q (lt_of_lt_of_le hq (le_trans hR'_tr_le (min_le_right _ _))))
      rw [d3_residue_jetTrunc hTrunc, ((hFix₁.2 N).2.1 x hxT1).1 (false, false) q (lt_of_lt_of_le hq (le_trans hR'_tr_le (min_le_left _ _)))] at hg1
      rw [d3_residue_jetTrunc hTrunc, ((hFix₂.2 N).2.1 x hxT2).1 (false, false) q (lt_of_lt_of_le hq (le_trans hR'_tr_le (min_le_right _ _)))] at hg2
      exact ⟨hg1.symm, hg2.symm⟩
    have hTrSym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
        T₁.lift.rawMetric q.1 q.2 a b = T₁.lift.rawMetric q.1 q.2 b a ∧
        T₂.lift.rawMetric q.1 q.2 a b = T₂.lift.rawMetric q.1 q.2 b a := by
      filter_upwards [(hSup₁.1 0 (Set.mem_univ _) N).2.1, (hSup₂.1 0 (Set.mem_univ _) N).2.1] with q h1 h2 a b
      exact ⟨h1 a b, h2 a b⟩
    obtain ⟨_, _, _, _, _, _, hTrMC_den⟩ := hMC_tr tr₁ tr₂ T₁ T₂ rε_tr rPt_tr R'_tr hrε_tr hrPt_tr h1R'_tr
      (le_trans (min_le_left _ _) hrPt_tr0_le) hR'_tr_le hTr₁.2.2.2.2.1 hTr₂.2.2.2.2.1
      (hAn₁ N).2.1 (hAn₂ N).2.1 hTrSym hTrFlat hTrGr_id
    have hTrDenJet : SpatialJetEqAtMarkV2 (N + 1) D_tr_mc tr₁.density tr₂.density :=
      d3_trial_density_jet_eq hLift hBasic hrPt_tr
        (fun x hx => hTr₁.2.2.2.2.2.2.2.2.2.2.2.1 x (Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_tr0_le (min_le_left _ _))) hx))
        (fun x hx => hTr₂.2.2.2.2.2.2.2.2.2.2.2.1 x (Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_tr0_le (min_le_right _ _))) hx))
        ⟨hCorePrev.2.1, fun l hl m hm => hCorePrev.2.2 l hl m (le_trans hm (le_trans (le_max_left _ _) (le_max_right _ _)))⟩
    obtain ⟨_, _, hSchEq_tr, hRecEq_tr⟩ := hTrMC_den hTrDenJet
    have hOptRec := d3_trialSchouten_and_record_eq hStep₁ hStep₂
      hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.1
      hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun r hr a b v => hSchEq_tr r hr a b v (N + 1) le_rfl)
      (fun r hr a j => hRecEq_tr r hr a j (N + 1) le_rfl)
    -- Step D: Combine S-4 `HasSum` tail (D3a.2.1) + `hTr_logJet` → `next.logCoeff` jet agreement modulo `D_log_next + 1`!
    have hNext_logJet : ∀ i j, P.independent i j → ∀ k < N + 1,
        (fun z => next₁.logCoeff i j (k + 1) z - next₂.logCoeff i j (k + 1) z) ∈
          k5Ideal (supplementTubeOverlap δ_rep R_rep j i) (D_log_next + 1) := by
      intro i j hij k hk
      have hOji := d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep j i
      by_cases hkN : k < N
      · have h1 := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_log_next + 1) (n := D_prev + 1) _
          (by simp only [D_prev, D_zl_log, D_log_all]; omega)
          (d3_ideal_restrict hId hOji (Subset.trans (hSub_rep0 j i) (hSub_p j i)) (hLogPrev i j hij k hkN))
        refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun z hz => ?_
        rw [hStep₁.2.2.1 i j hij z (hOv_rep j i hz).1 (k + 1) (by omega),
          hStep₂.2.2.1 i j hij z (hOv_rep j i hz).2 (k + 1) (by omega)]
      · have heq : k = N := by omega
        subst k
        let c₁ : (r : ℕ) → D5C (r + 2) := fun r =>
          -d5L (r + 2) (next₁.opticalClass (r + 2)) + d5Iota (r + 2)
            ((if N = 0 then (generationPlus a₁ (r + 2 - 2), generationMinus a₁ (r + 2 - 2)) else 0) - next₁.trialRecord (r + 2))
        let c₂ : (r : ℕ) → D5C (r + 2) := fun r =>
          -d5L (r + 2) (next₂.opticalClass (r + 2)) + d5Iota (r + 2)
            ((if N = 0 then (generationPlus a₂ (r + 2 - 2), generationMinus a₂ (r + 2 - 2)) else 0) - next₂.trialRecord (r + 2))
        have hc_eq : ∀ r < D_log_next, c₁ r = c₂ r := fun r hr => by
          have hr_le : r ≤ D_log_next := le_of_lt hr
          have ha_eq := hAgree (r + 2 - 2) (le_trans (by omega : r + 2 - 2 ≤ D_log_next) (by simp only [D_zl_log, D_log_all]; omega))
          simp only [c₁, c₂, (hOptRec r hr_le).1, (hOptRec r hr_le).2, ha_eq.1, ha_eq.2]
        have hF1_an : AnalyticOnNhd ℂ (fun w => next₁.logCoeff i j (N + 1) w - tr₁.logCoeff i j (N + 1) w)
            (supplementTubeOverlap δ_rep R_rep j i) := fun w hw =>
          d3_an_sub
            (d3_ideal_analytic hCalc hId hOji (d3_ideal_restrict hId hOji (fun z hz => (hOv_rep j i hz).1)
              (hExec₁.2.2.2.2.2.2.1 (N + 1) i j (N + 1))) w hw)
            (d3_ideal_analytic hCalc hId hOji (hTr_cubic i j hij N (Nat.lt_succ_self N)).1 w hw)
        have hF2_an : AnalyticOnNhd ℂ (fun w => next₂.logCoeff i j (N + 1) w - tr₂.logCoeff i j (N + 1) w)
            (supplementTubeOverlap δ_rep R_rep j i) := fun w hw =>
          d3_an_sub
            (d3_ideal_analytic hCalc hId hOji (d3_ideal_restrict hId hOji (fun z hz => (hOv_rep j i hz).2)
              (hExec₂.2.2.2.2.2.2.1 (N + 1) i j (N + 1))) w hw)
            (d3_ideal_analytic hCalc hId hOji (hTr_cubic i j hij N (Nat.lt_succ_self N)).2 w hw)
        have hS4 := hD3a.2.1 P hP D_log_next i j (supplementTubeOverlap δ_rep R_rep j i) hOji c₁ c₂
          (fun w => next₁.logCoeff i j (N + 1) w - tr₁.logCoeff i j (N + 1) w)
          (fun w => next₂.logCoeff i j (N + 1) w - tr₂.logCoeff i j (N + 1) w)
          hF1_an hF2_an hc_eq
          (fun w hw => hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij w (hOv_rep j i hw).1)
          (fun w hw => hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij w (hOv_rep j i hw).2)
        have hS4' := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_log_next + 1) (n := D_log_next + 3) _ (by omega) hS4
        have hTr' := hCalc.2.2.2.2.1 5 k5NormalIdx _ hOji (m := D_log_next + 1) (n := D_log_all + 1) _ (by simp only [D_log_all]; omega)
          (hTr_logJet i j hij N (Nat.lt_succ_self N))
        have hadd := ((hId 5 k5NormalIdx _ hOji).2.2.1 (D_log_next + 1) _ _ hS4' hTr').1
        refine (hId 5 k5NormalIdx _ hOji).2.2.2.2.2.2.2.2.2.1 _ _ _ hadd fun w _ => by
          dsimp only [Pi.add_apply]; ring
    -- Step E: `next.logCoeff` → `next.point` → `next.graph` → `next.auxMetric` → `next.density`!
    have hNext_res : ∀ i j, ∀ z ∈ supplementTubeOverlap δ_rep R_rep i j,
        (fun q => residue (N + 1) (next₁.point i j z q)) = k5Transition i j z ∧
        (fun q => residue (N + 1) (next₂.point i j z q)) = k5Transition i j z := fun i j z hz =>
      ⟨d3_contact_point_residue_flat hCoc hTrunc hInd (hExec₁.1 (N + 1)) (hExec₁.2.2.2.2.2.1 (N + 1)) i j z (hOv_rep i j hz).1 hz.2.1,
       d3_contact_point_residue_flat hCoc hTrunc hInd (hExec₂.1 (N + 1)) (hExec₂.2.2.2.2.2.1 (N + 1)) i j z (hOv_rep i j hz).2 hz.2.1⟩
    have hNext_ptJet : ∀ i j q, ContactNormalJetEq (N + 1) D_pt (supplementTubeOverlap δ_rep R_rep i j)
        (fun z => next₁.point i j z q) (fun z => next₂.point i j z q) :=
      d3_contact_all_pairs_jet hCalc hEng hD3a hId hOsg hCoc hCont hTrunc hRing hBasic hInd
        next₁.point next₂.point next₁.logCoeff next₂.logCoeff
        (fun a b q l => ((hExec₁.1 (N + 1)).2.2.2.2.1 a b q l).mono fun z hz => (hOv_rep a b hz).1)
        (fun a b q l => ((hExec₂.1 (N + 1)).2.2.2.2.1 a b q l).mono fun z hz => (hOv_rep a b hz).2)
        (fun a b z hz => (hNext_res a b z hz).1) (fun a b z hz => (hNext_res a b z hz).2)
        (fun a b z hz q => ((hExec₁.1 (N + 1)).2.2.2.2.2.1 a b z (hOv_rep a b hz).1).2 q)
        (fun a b z hz q => ((hExec₂.1 (N + 1)).2.2.2.2.2.1 a b z (hOv_rep a b hz).2).2 q)
        (fun a b hab z hz q => hExec₁.2.2.2.2.2.1 (N + 1) a b hab z (hOv_rep a b hz).1 q)
        (fun a b hab z hz q => hExec₂.2.2.2.2.2.1 (N + 1) a b hab z (hOv_rep a b hz).2 q)
        (fun a b _ k _ => ⟨d3_ideal_restrict hId (d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep b a)
            (fun z hz => (hOv_rep b a hz).1) (hExec₁.2.2.2.2.2.2.1 (N + 1) a b (k + 1)),
          d3_ideal_restrict hId (d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep b a)
            (fun z hz => (hOv_rep b a hz).2) (hExec₂.2.2.2.2.2.2.1 (N + 1) a b (k + 1))⟩)
        (fun a b hab k hk => hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep b a)
          (m := D_pt + (N + 1) * (N + 2) + 2) (n := D_log_next + 1) _ (by simp only [D_log_next]; omega) (hNext_logJet a b hab k hk))
    obtain ⟨rε_n, rPt_n, R'_n, hrε_n, hrPt_n, h1R'_n, hrPt_n_le, hR'_n_le, hNextGr_an, _⟩ :=
      hGr_next next₁ next₂ R₁ R₂ δ_rep R_rep hδ_rep h1R_rep (hExec₁.1 (N + 1)) (hExec₂.1 (N + 1))
        hTr₁.2.1.1 hTr₂.2.1.1 (hAn₁ (N + 1)).1 (hAn₂ (N + 1)).1 hOv_rep hNext_res
        (fun x hx => (hFix₁.2 (N + 1)).1 x hx |>.2) (fun x hx => (hFix₂.2 (N + 1)).1 x hx |>.2) hNext_ptJet
    have hNextFlat : ∀ x ∈ ball (0 : MPt) rPt_n,
        R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
        ∀ q : K5Dir, ‖q‖ < R'_n →
          R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
          R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q := by
      intro x hx
      have hx1 : x ∈ ball (0 : MPt) R₁.pointRadius := Metric.ball_subset_ball (le_trans hrPt_n_le (min_le_left _ _)) hx
      have hx2 : x ∈ ball (0 : MPt) R₂.pointRadius := Metric.ball_subset_ball (le_trans hrPt_n_le (min_le_right _ _)) hx
      have hd1 := congrArg (residue (N + 1)) (hTr₁.2.1.1.2.2.1.2.2.2.1 x hx1).1
      have hd2 := congrArg (residue (N + 1)) (hTr₂.2.1.1.2.2.1.2.2.2.1 x hx2).1
      rw [d3_residue_jetTrunc hTrunc, ((hFix₁.2 (N + 1)).1 x hx1).1] at hd1
      rw [d3_residue_jetTrunc hTrunc, ((hFix₂.2 (N + 1)).1 x hx2).1] at hd2
      refine ⟨hd1.symm, hd2.symm, fun q hq => ?_⟩
      have hq1 : ‖q‖ < R₁.directionRadius := lt_of_lt_of_le hq (le_trans hR'_n_le (min_le_left _ _))
      have hq2 : ‖q‖ < R₂.directionRadius := lt_of_lt_of_le hq (le_trans hR'_n_le (min_le_right _ _))
      have hg1 := congrArg (residue (N + 1)) (hTr₁.2.1.1.2.2.1.1 (false, false) x hx1 q hq1)
      have hg2 := congrArg (residue (N + 1)) (hTr₂.2.1.1.2.2.1.1 (false, false) x hx2 q hq2)
      rw [d3_residue_jetTrunc hTrunc, ((hFix₁.2 (N + 1)).1 x hx1).2.1 (false, false) q hq1] at hg1
      rw [d3_residue_jetTrunc hTrunc, ((hFix₂.2 (N + 1)).1 x hx2).2.1 (false, false) q hq2] at hg2
      exact ⟨hg1.symm, hg2.symm⟩
    have hNextSym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
        R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
        R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a := by
      filter_upwards [(hMk₁ (N + 1)).1, (hMk₂ (N + 1)).1] with q h1 h2 a b
      exact ⟨h1 a b, h2 a b⟩
    obtain ⟨rε_a, rPt_a0, hrε_a, hrPt_a0, hrPt_a0_le, hAux_n, _⟩ :=
      hMC_next next₁ next₂ R₁ R₂ rε_n rPt_n R'_n hrε_n hrPt_n h1R'_n hrPt_n_le hR'_n_le
        hTr₁.2.1.1 hTr₂.2.1.1 (hAn₁ (N + 1)).1 (hAn₂ (N + 1)).1 hNextSym hNextFlat (hNextGr_an (false, false)).2.2
    obtain ⟨r_sym, hr_sym, hSym_ball⟩ := Metric.eventually_nhds_iff_ball.mp hNextSym
    let rPt_a := min rPt_a0 r_sym
    have hrPt_a : 0 < rPt_a := lt_min hrPt_a0 hr_sym
    have hAux0_1 : ∀ x ∈ ball (0 : MPt) rPt_a, ∀ a b : Index, R₁.lift.auxMetric 0 x a b = FixedTangent.metric a b :=
      d3_auxMetric_zero_eq_flat hNine hTrunc h1R'_n (le_trans (min_le_left _ _) (le_trans hrPt_a0_le (le_trans hrPt_n_le (min_le_left _ _))))
        hTr₁.2.1.1
        (fun x hx a b => (hSym_ball (0, x) (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr_sym, Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx)⟩) a b).1)
        (fun x hx => (hNextFlat x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt_a0_le) hx)).1)
        (fun x hx q hq => ((hNextFlat x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt_a0_le) hx)).2.2 q hq).1)
    have hAux0_2 : ∀ x ∈ ball (0 : MPt) rPt_a, ∀ a b : Index, R₂.lift.auxMetric 0 x a b = FixedTangent.metric a b :=
      d3_auxMetric_zero_eq_flat hNine hTrunc h1R'_n (le_trans (min_le_left _ _) (le_trans hrPt_a0_le (le_trans hrPt_n_le (min_le_right _ _))))
        hTr₂.2.1.1
        (fun x hx a b => (hSym_ball (0, x) (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr_sym, Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx)⟩) a b).2)
        (fun x hx => (hNextFlat x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt_a0_le) hx)).2.1)
        (fun x hx q hq => ((hNextFlat x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt_a0_le) hx)).2.2 q hq).2)
    have hNextDer := d3_next_density_deriv_eq hBasic hTrunc hStep₁ hStep₂
      hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hTr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨hCorePrev.2.1, fun l hl m hm => hCorePrev.2.2 l hl m (le_trans hm (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    have hNextDen := hDen_step Λ a₁ a₂ next₁ next₂ R₁ R₂ rε_a rPt_a hrε_a hrPt_a
      (le_trans (min_le_left _ _) (le_trans hrPt_a0_le hrPt_n_le))
      hTr₁.2.1 hTr₂.2.1 (hAn₁ (N + 1)).1 (hAn₂ (N + 1)).1 hNextSym
      (fun x hx => ⟨((hFix₁.2 (N + 1)).1 x (Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_a0_le (le_trans hrPt_n_le (min_le_left _ _)))) hx)).1,
        ((hFix₂.2 (N + 1)).1 x (Metric.ball_subset_ball (le_trans (min_le_left _ _) (le_trans hrPt_a0_le (le_trans hrPt_n_le (min_le_right _ _)))) hx)).1⟩)
      hNextDer
      (fun a b => ⟨(hAux_n a b).1.mono (prod_mono Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))),
        (hAux_n a b).2.1.mono (prod_mono Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))),
        fun x hx => ⟨hAux0_1 x hx a b, hAux0_2 x hx a b⟩,
        fun l hl => d3_ideal_restrict hId isOpen_ball (Metric.ball_subset_ball (min_le_left _ _)) ((hAux_n a b).2.2 l hl)⟩)
    refine ⟨⟨δ_rep, R_rep, hδ_rep, h1R_rep, hOv_rep, fun i j hij k hk => ?_⟩, hNextDen⟩
    exact hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ_rep R_rep j i)
      (n := D_log_next + 1) _ (by simp only [D_log_next]; omega) (hNext_logJet i j hij k hk)

/-- Post-step converting `D3StageCore` at stage `N` to full `StageTransverseJetEqV2 N d`. -/
private theorem d3_core_to_stageTransverseJetEq
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD3a : T_5_9_first_lift_prefix_v1)
    (hGr : T_5_9_stage_graph_prefix_v1)
    (hMC : T_5_9_stage_metric_curv_prefix_v1)
    (hCauchy : T_5_9_stage_cauchy_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hOsg : T_holo_osgood)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hNine : T_5_2_nine_grid_right_inverse)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (P : GenerationPresentation) (N d : ℕ) :
    ∃ D_need : ℕ,
      ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep) (E₁ E₂ : Sec5ExecutionTranscript 0),
        HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₁) E₁ →
        HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₂) E₂ →
        D3StageCore P N D_need (E₁.stage N 0) (E₂.stage N 0) →
        StageTransverseJetEqV2 N d (E₁.stage N 0) (E₂.stage N 0) := by
  obtain ⟨D_c, hCauchy_step⟩ := hCauchy N d
  obtain ⟨D_mc, hMC_step⟩ := hMC N D_c
  let D_gr : ℕ := max d (max D_c D_mc)
  obtain ⟨D_pt0, hGr_step⟩ := hGr N D_gr
  let D_pt : ℕ := max d D_pt0
  let D_need : ℕ := max (max d D_c) (D_pt + N * (N + 1) + 1)
  refine ⟨D_need, fun Λ a₁ a₂ E₁ E₂ hE₁ hE₂ hCore => ?_⟩
  let C₁ := E₁.stage N 0; let C₂ := E₂.stage N 0
  let R₁ := E₁.readout N 0; let R₂ := E₂.readout N 0
  have hInd : ∀ i j, i ≠ j → (P.independent i j ↔ ¬ P.independent j i) := hE₁.1.1.1.2.2.1
  have hExec₁ := hE₁.1.1.1.2.2.2 0 (Set.mem_univ _)
  have hExec₂ := hE₂.1.1.1.2.2.2 0 (Set.mem_univ _)
  have hStrict₁ := hE₁.1.2 0 (Set.mem_univ _) N
  have hStrict₂ := hE₂.1.2 0 (Set.mem_univ _) N
  have hAn₁ := (hE₁.2.1 0 (Set.mem_univ _) N).1
  have hAn₂ := (hE₂.2.1 0 (Set.mem_univ _) N).1
  have hMk₁ := hE₁.2.2.1 0 (Set.mem_univ _) N
  have hMk₂ := hE₂.2.2.1 0 (Set.mem_univ _) N
  have hFix₁ := hE₁.2.2.2.2 0 (Set.mem_univ _) |>.2 N
  have hFix₂ := hE₂.2.2.2.2 0 (Set.mem_univ _) |>.2 N
  obtain ⟨δ, R, hδ, h1R, hOvSub, hLogJet⟩ := hCore.1
  have hPtRes : ∀ i j, ∀ z ∈ supplementTubeOverlap δ R i j,
      (fun q => residue N (C₁.point i j z q)) = k5Transition i j z ∧
      (fun q => residue N (C₂.point i j z q)) = k5Transition i j z := fun i j z hz =>
    ⟨d3_contact_point_residue_flat hCoc hTrunc hInd (hExec₁.1 N) (hExec₁.2.2.2.2.2.1 N) i j z (hOvSub i j hz).1 hz.2.1,
     d3_contact_point_residue_flat hCoc hTrunc hInd (hExec₂.1 N) (hExec₂.2.2.2.2.2.1 N) i j z (hOvSub i j hz).2 hz.2.1⟩
  have hPtJet : ∀ i j q, ContactNormalJetEq N D_pt (supplementTubeOverlap δ R i j)
      (fun z => C₁.point i j z q) (fun z => C₂.point i j z q) :=
    d3_contact_all_pairs_jet hCalc hEng hD3a hId hOsg hCoc hCont hTrunc hRing hBasic hInd
      C₁.point C₂.point C₁.logCoeff C₂.logCoeff
      (fun a b q l => ((hExec₁.1 N).2.2.2.2.1 a b q l).mono fun z hz => (hOvSub a b hz).1)
      (fun a b q l => ((hExec₂.1 N).2.2.2.2.1 a b q l).mono fun z hz => (hOvSub a b hz).2)
      (fun a b z hz => (hPtRes a b z hz).1) (fun a b z hz => (hPtRes a b z hz).2)
      (fun a b z hz q => ((hExec₁.1 N).2.2.2.2.2.1 a b z (hOvSub a b hz).1).2 q)
      (fun a b z hz q => ((hExec₂.1 N).2.2.2.2.2.1 a b z (hOvSub a b hz).2).2 q)
      (fun a b hab z hz q => hExec₁.2.2.2.2.2.1 N a b hab z (hOvSub a b hz).1 q)
      (fun a b hab z hz q => hExec₂.2.2.2.2.2.1 N a b hab z (hOvSub a b hz).2 q)
      (fun a b _ k _ => ⟨d3_ideal_restrict hId (d3_isOpen_supplementTubeOverlap hCont δ R b a)
          (fun z hz => (hOvSub b a hz).1) (hExec₁.2.2.2.2.2.2.1 N a b (k + 1)),
        d3_ideal_restrict hId (d3_isOpen_supplementTubeOverlap hCont δ R b a)
          (fun z hz => (hOvSub b a hz).2) (hExec₂.2.2.2.2.2.2.1 N a b (k + 1))⟩)
      (fun a b hab k hk => hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ R b a)
        (n := D_need + 1) _ (by simp only [D_need]; omega) (hLogJet a b hab k hk))
  obtain ⟨rε, rPt, R', hrε, hrPt, h1R', hrPt_le, hR'_le, hGrAn, hGrSp⟩ :=
    hGr_step C₁ C₂ R₁ R₂ δ R hδ h1R (hExec₁.1 N) (hExec₂.1 N)
      hStrict₁.1.1.1 hStrict₂.1.1.1 hAn₁ hAn₂ hOvSub hPtRes
      (fun x hx => (hFix₁.1 x hx).2) (fun x hx => (hFix₂.1 x hx).2)
      (fun i j q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ R i j)
        (n := D_pt + 1) _ (by simp only [D_pt]; omega) (hPtJet i j q l hl))
  have hFlatAll : ∀ x ∈ ball (0 : MPt) rPt,
      R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
      ∀ i (q : K5Dir), ‖q‖ < R' →
        R₁.lift.graph 0 i x q = ft2FlatScalar i x q ∧
        R₂.lift.graph 0 i x q = ft2FlatScalar i x q := by
    intro x hx
    have hx1 : x ∈ ball (0 : MPt) R₁.pointRadius := Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hx
    have hx2 : x ∈ ball (0 : MPt) R₂.pointRadius := Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hx
    have hd1 := congrArg (residue N) (hStrict₁.1.1.1.2.2.1.2.2.2.1 x hx1).1
    have hd2 := congrArg (residue N) (hStrict₂.1.1.1.2.2.1.2.2.2.1 x hx2).1
    rw [d3_residue_jetTrunc hTrunc, (hFix₁.1 x hx1).1] at hd1
    rw [d3_residue_jetTrunc hTrunc, (hFix₂.1 x hx2).1] at hd2
    refine ⟨hd1.symm, hd2.symm, fun i q hq => ?_⟩
    have hq1 : ‖q‖ < R₁.directionRadius := lt_of_lt_of_le hq (le_trans hR'_le (min_le_left _ _))
    have hq2 : ‖q‖ < R₂.directionRadius := lt_of_lt_of_le hq (le_trans hR'_le (min_le_right _ _))
    have hg1 := congrArg (residue N) (hStrict₁.1.1.1.2.2.1.1 i x hx1 q hq1)
    have hg2 := congrArg (residue N) (hStrict₂.1.1.1.2.2.1.1 i x hx2 q hq2)
    rw [d3_residue_jetTrunc hTrunc, (hFix₁.1 x hx1).2.1 i q hq1] at hg1
    rw [d3_residue_jetTrunc hTrunc, (hFix₂.1 x hx2).2.1 i q hq2] at hg2
    exact ⟨hg1.symm, hg2.symm⟩
  have hSym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
      R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
      R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a := by
    filter_upwards [hMk₁.1, hMk₂.1] with q h1 h2 a b; exact ⟨h1 a b, h2 a b⟩
  have hU6_open : ∀ r : ℝ, IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} := fun r => by
    have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r} := by
      rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r} =
          ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ < r} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
  obtain ⟨rε', rPt'0, hrε', hrPt'0, hrPt'0_le, hAuxAn, _⟩ :=
    hMC_step C₁ C₂ R₁ R₂ rε rPt R' hrε hrPt h1R' hrPt_le hR'_le
      hStrict₁.1.1.1 hStrict₂.1.1.1 hAn₁ hAn₂ hSym
      (fun x hx => ⟨(hFlatAll x hx).1, (hFlatAll x hx).2.1, fun q hq => (hFlatAll x hx).2.2 (false, false) q hq⟩)
      (fun l hl => hCalc.2.2.2.2.1 6 {0, 1, 2, 3} _ (hU6_open rPt) (n := D_gr + 1) _ (by simp only [D_gr]; omega) ((hGrAn (false, false)).2.2 l hl))
  obtain ⟨r_sym, hr_sym, hSym_ball⟩ := Metric.eventually_nhds_iff_ball.mp hSym
  let rPt' := min rPt'0 r_sym
  have hrPt' : 0 < rPt' := lt_min hrPt'0 hr_sym
  have hAux0_1 : ∀ x ∈ ball (0 : MPt) rPt', ∀ a b : Index, R₁.lift.auxMetric 0 x a b = FixedTangent.metric a b :=
    d3_auxMetric_zero_eq_flat hNine hTrunc h1R' (le_trans (min_le_left _ _) (le_trans hrPt'0_le (le_trans hrPt_le (min_le_left _ _))))
      hStrict₁.1.1.1
      (fun x hx a b => (hSym_ball (0, x) (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr_sym, Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx)⟩) a b).1)
      (fun x hx => (hFlatAll x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt'0_le) hx)).1)
      (fun x hx q hq => ((hFlatAll x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt'0_le) hx)).2.2 (false, false) q hq).1)
  have hAux0_2 : ∀ x ∈ ball (0 : MPt) rPt', ∀ a b : Index, R₂.lift.auxMetric 0 x a b = FixedTangent.metric a b :=
    d3_auxMetric_zero_eq_flat hNine hTrunc h1R' (le_trans (min_le_left _ _) (le_trans hrPt'0_le (le_trans hrPt_le (min_le_right _ _))))
      hStrict₂.1.1.1
      (fun x hx a b => (hSym_ball (0, x) (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr_sym, Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hx)⟩) a b).2)
      (fun x hx => (hFlatAll x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt'0_le) hx)).2.1)
      (fun x hx q hq => ((hFlatAll x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt'0_le) hx)).2.2 (false, false) q hq).2)
  have hRay0₁ : ∀ i, ∀ z ∈ C₁.chart i, (0 : ℂ) ∈ R₁.rayDomain i z := fun i z hz =>
    (hStrict₁.1.1.2.2.1 i z hz).2.2.1
  have hRay0₂ : ∀ i, ∀ z ∈ C₂.chart i, (0 : ℂ) ∈ R₂.rayDomain i z := fun i z hz =>
    (hStrict₂.1.1.2.2.1 i z hz).2.2.1
  obtain ⟨δ', R'', hδ', h1R'', hTubeSub, hCauchyJet⟩ :=
    hCauchy_step C₁ C₂ R₁ R₂ rε' rPt' R' hrε' hrPt' h1R'
      (le_trans (min_le_left _ _) (le_trans hrPt'0_le hrPt_le)) hR'_le
      (hExec₁.1 N) (hExec₂.1 N) hStrict₁.1.1.1 hStrict₂.1.1.1 hAn₁ hAn₂
      (fun x hx => hFlatAll x (Metric.ball_subset_ball (le_trans (min_le_left _ _) hrPt'0_le) hx))
      hRay0₁ hRay0₂ hFix₁.2.2.2 hFix₂.2.2.2
      (fun i l hl => hCalc.2.2.2.2.1 6 {0, 1, 2, 3} _ (hU6_open rPt') (m := D_c + 1) (n := D_gr + 1) _ (by simp only [D_gr]; omega)
        (d3_ideal_restrict hId (hU6_open rPt')
          (U := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'})
          (fun w hw => ⟨fun k => lt_of_lt_of_le (hw.1 k) (le_trans (min_le_left _ _) hrPt'0_le), hw.2.1, hw.2.2⟩)
          ((hGrAn i).2.2 l hl)))
      (fun a b => ⟨(hAuxAn a b).1.mono (prod_mono Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))),
        (hAuxAn a b).2.1.mono (prod_mono Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))),
        fun x hx => ⟨hAux0_1 x hx a b, hAux0_2 x hx a b⟩,
        fun l hl => d3_ideal_restrict hId isOpen_ball (Metric.ball_subset_ball (min_le_left _ _)) ((hAuxAn a b).2.2 l hl)⟩)
      ⟨hCore.2.1, fun l hl m hm => hCore.2.2 l hl m (le_trans hm (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
  let δ_fin := min δ δ'
  let R_fin := min R (min R' R'')
  refine ⟨δ_fin, R_fin, lt_min hδ hδ', lt_min h1R (lt_min h1R' h1R''),
    fun i => Subset.trans (d3_k5Tube_mono (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (hTubeSub i),
    fun i j => ⟨supplementTubeOverlap δ R i j, d3_isOpen_supplementTubeOverlap hCont δ R i j,
      d3_compactModelSkyOverlap_sub_supplement hδ h1R i j, hOvSub i j,
      fun q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx _ (d3_isOpen_supplementTubeOverlap hCont δ R i j)
        (n := D_pt + 1) _ (by simp only [D_pt]; omega) (hPtJet i j q l hl)⟩,
    fun i q hq => by
      have hq' := hGrSp i q (lt_of_lt_of_le hq (le_trans (min_le_right _ _) (min_le_left _ _)))
      exact ⟨hq'.1, fun l hl m hm => hq'.2 l hl m (le_trans hm (le_max_left _ _))⟩,
    ⟨hCore.2.1, fun l hl m hm => hCore.2.2 l hl m (le_trans hm (le_trans (le_max_left _ _) (le_max_left _ _)))⟩,
    fun i s l hl => d3_ideal_restrict hId (d3_isOpen_k5Tube δ_fin R_fin)
      (d3_k5Tube_mono (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (hCauchyJet i s l hl)⟩

theorem S_5_9_stage_prefix_determination_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hD2 : T_5_9_repair_lift_filtration_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD3a : T_5_9_first_lift_prefix_v1)
    (hGr : T_5_9_stage_graph_prefix_v1)
    (hMC : T_5_9_stage_metric_curv_prefix_v1)
    (hDen : T_5_9_stage_density_prefix_v1)
    (hCauchy : T_5_9_stage_cauchy_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hCoc : T_5_flat_charts_cocycle)
    (hCont : T_5_flat_charts_contact)
    (hLift : T_5_jet_lift)
    (hNine : T_5_2_nine_grid_right_inverse)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hOsg : T_holo_osgood) :
    T_5_9_stage_prefix_determination_v1 := by
  intro P hP N d
  obtain ⟨D_need, hPost⟩ := d3_core_to_stageTransverseJetEq hCalc hEng hD3a hGr hMC hCauchy
    hId hOsg hCoc hCont hNine hTrunc hRing hBasic P N d
  obtain ⟨R_in, hInd⟩ := d3_stage_core_ind hCalc hD2 hEng hD3a hGr hMC hDen
    hId hOsg hCoc hCont hLift hNine hTrunc hRing hBasic P hP N D_need
  exact ⟨R_in, fun Λ a₁ a₂ ha₁ ha₂ hAgree E₁ E₂ hE₁ hE₂ =>
    hPost Λ a₁ a₂ E₁ E₂ hE₁ hE₂ (hInd Λ a₁ a₂ ha₁ ha₂ hAgree E₁ E₂ hE₁ hE₂)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
