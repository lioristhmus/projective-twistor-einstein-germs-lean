module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_weyl_gevrey_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_ops_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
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
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_f_6_tube_transport_v1` (`S_f_6_tube_transport_v1_v1`)

Stage-1 proof of commutator-ODE uniqueness, `f4IsAnalyticLocalOpMap` differentiation,
skew-lift family analyticity, arbitrary-endpoint tube transport, reverse classical flow,
difference-quotient family analyticity, and relative joint holomorphy.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

/-! ### Part A: Directional Derivatives, Commutator-ODE Uniqueness, and Family Calculus -/

private def s6DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s6DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s6DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s6DY_eq (i : Fin 3) : f1DY i = s6DirD (s6DirY i) := rfl
private theorem s6DP_eq (i : Fin 3) : f1DP i = s6DirD (s6DirP i) := rfl

private theorem s6Ball_star {R : ℝ} (hR : 0 < R) : f4IsStarTimeDom (Metric.ball (0 : ℂ) R) :=
  ⟨Metric.isOpen_ball, Metric.mem_ball_self hR, fun t ht σ hσ => by
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    calc σ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg t)
      _ = ‖t‖ := one_mul _
      _ < R := ht⟩

private theorem s6Comp_ana {α β γ : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β] [NormedAddCommGroup γ] [NormedSpace ℂ γ]
    {f : α → β} {g : β → γ} {x : α} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun y => g (f y)) x := hg.comp hf

private theorem s6HasDerivAt_pi {f : ℂ → F1Coord} {f' : F1Coord} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun τ => f τ i) (f' i) t) : HasDerivAt f f' t := by
  have hf : HasFDerivAt f (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) t :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have h1 := hf.hasDerivAt
  have hEq : (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) (1 : ℂ) = f' := by
    ext i; simp
  rwa [hEq] at h1

private theorem s6Star_preconnected {D : Set ℂ} (hD : f4IsStarTimeDom D) : IsPreconnected D := by
  intro U V hU hV hDUV ⟨a, haD, haU⟩ ⟨b, hbD, hbV⟩
  have hSeg : ∀ t ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((s : ℂ) * t) ∈ D := fun t ht s hs => hD.2.2 t ht s hs
  have hImg_pre : ∀ t ∈ D, IsPreconnected ((fun s : ℝ => (s : ℂ) * t) '' Set.Icc (0 : ℝ) 1) := fun t _ =>
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
  rcases hDUV hD.2.1 with h0U | h0V
  · have hsub : (fun s : ℝ => (s : ℂ) * b) '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨s, hs, rfl⟩; exact hDUV (hSeg b hbD s hs)
    obtain ⟨z, ⟨s, hs, rfl⟩, hzUV⟩ := hImg_pre b hbD U V hU hV hsub
      ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, h0U⟩
      ⟨b, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, hbV⟩
    exact ⟨(s : ℂ) * b, hSeg b hbD s hs, hzUV⟩
  · have hsub : (fun s : ℝ => (s : ℂ) * a) '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨s, hs, rfl⟩; exact hDUV (hSeg a haD s hs)
    obtain ⟨z, ⟨s, hs, rfl⟩, hzUV⟩ := hImg_pre a haD U V hU hV hsub
      ⟨a, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, haU⟩
      ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, h0V⟩
    exact ⟨(s : ℂ) * a, hSeg a haD s hs, hzUV⟩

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

private theorem s6DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s6DirD v f) (s6DirD v g) U := fun _ hq =>
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) hfg))

private theorem s6DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s6DirD v)^[n] f) ((s6DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (s6DirD_congr v hU hfg) hq

private theorem s6IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s6DirD_iter_congr (s6DirY 2) (α 2) hU
    (s6DirD_iter_congr (s6DirY 1) (α 1) hU (s6DirD_iter_congr (s6DirY 0) (α 0) hU hfg))

private theorem s6IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s6DirD_iter_congr (s6DirP 2) (β 2) hU
    (s6DirD_iter_congr (s6DirP 1) (β 1) hU (s6DirD_iter_congr (s6DirP 0) (β 0) hU hfg))

private theorem s6DirD_zero (v : F1PhasePt) (q : F1PhasePt) : s6DirD v (fun _ => (0 : ℂ)) q = 0 := by
  unfold s6DirD; rw [fderiv_const_apply]; rfl

private theorem s6DirD_iter_zero (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, (s6DirD v)^[n] (fun _ => (0 : ℂ)) q = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]
    rw [s6DirD_iter_congr v n hU (fun w _ => s6DirD_zero v w) hq]; exact ih q hq

private theorem s6IterY_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterY α (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterY; simp only [s6DY_eq]
  rw [s6DirD_iter_congr (s6DirY 2) (α 2) hU (fun w hw =>
        (s6DirD_iter_congr (s6DirY 1) (α 1) hU (fun z hz => s6DirD_iter_zero (s6DirY 0) (α 0) hU z hz) hw).trans
          (s6DirD_iter_zero (s6DirY 1) (α 1) hU w hw)) hq]
  exact s6DirD_iter_zero (s6DirY 2) (α 2) hU q hq

private theorem s6IterP_zero (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterP β (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterP; simp only [s6DP_eq]
  rw [s6DirD_iter_congr (s6DirP 2) (β 2) hU (fun w hw =>
        (s6DirD_iter_congr (s6DirP 1) (β 1) hU (fun z hz => s6DirD_iter_zero (s6DirP 0) (β 0) hU z hz) hw).trans
          (s6DirD_iter_zero (s6DirP 1) (β 1) hU w hw)) hq]
  exact s6DirD_iter_zero (s6DirP 2) (β 2) hU q hq

private theorem s6Deriv_dirD_comm (v : F1PhasePt) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => s6DirD v (fun z => F (τ, z)) q)
        (s6DirD v (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
  intro a ha q hq
  let u1 : ℂ × F1PhasePt := (1, 0)
  let u2 : ℂ × F1PhasePt := (0, v)
  have hsym : fderiv ℂ (fun x => fderiv ℂ F x u2) (a, q) u1 =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    have h2 : ContDiffAt ℂ 2 F (a, q) := (hF (a, q) ⟨ha, hq⟩).contDiffAt.of_le le_top
    have hEq := h2.isSymmSndFDerivAt (by simp) u1 u2
    have hA : fderiv ℂ (fun x => fderiv ℂ F x u2) (a, q) u1 = fderiv ℂ (fderiv ℂ F) (a, q) u1 u2 := by
      have hcomp := (ContinuousLinearMap.apply ℂ ℂ u2).hasFDerivAt.comp (f := fderiv ℂ F) (a, q)
        (hF (a, q) ⟨ha, hq⟩).fderiv.differentiableAt.hasFDerivAt
      exact congrArg (fun L : (ℂ × F1PhasePt) →L[ℂ] ℂ => L u1) hcomp.fderiv
    have hB : fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 = fderiv ℂ (fderiv ℂ F) (a, q) u2 u1 := by
      have hcomp := (ContinuousLinearMap.apply ℂ ℂ u1).hasFDerivAt.comp (f := fderiv ℂ F) (a, q)
        (hF (a, q) ⟨ha, hq⟩).fderiv.differentiableAt.hasFDerivAt
      exact congrArg (fun L : (ℂ × F1PhasePt) →L[ℂ] ℂ => L u2) hcomp.fderiv
    rw [hA, hB, hEq]
  have h1 : ∀ τ ∈ D, ∀ z ∈ U, s6DirD v (fun w => F (τ, w)) z = fderiv ℂ F (τ, z) u2 := by
    intro τ hτ z hz
    let ι : F1PhasePt → ℂ × F1PhasePt := fun w => (τ, w)
    have hcomp := (hF (τ, z) ⟨hτ, hz⟩).differentiableAt.hasFDerivAt.comp (f := ι) z
      ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    unfold s6DirD; change fderiv ℂ (F ∘ ι) z v = _; rw [hcomp.fderiv]; rfl
  have h2 : ∀ z ∈ U, deriv (fun τ => F (τ, z)) a = fderiv ℂ F (a, z) u1 := by
    intro z hz
    let ι : ℂ → ℂ × F1PhasePt := fun τ => (τ, z)
    have hι : HasDerivAt ι u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a z)
    exact ((hF (a, z) ⟨ha, hz⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt a hι).deriv
  have hRHS : s6DirD v (fun z => deriv (fun τ => F (τ, z)) a) q =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    rw [s6DirD_congr v hU h2 hq]
    let ι : F1PhasePt → ℂ × F1PhasePt := fun z => (a, z)
    have hana : AnalyticAt ℂ (fun x => fderiv ℂ F x u1) (a, q) :=
      ((ContinuousLinearMap.apply ℂ ℂ u1).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
    have hcomp := hana.differentiableAt.hasFDerivAt.comp (f := ι) q
      ((hasFDerivAt_const a q).prodMk (hasFDerivAt_id q))
    unfold s6DirD; change fderiv ℂ ((fun x => fderiv ℂ F x u1) ∘ ι) q v = _; rw [hcomp.fderiv]; rfl
  rw [hRHS, ← hsym]
  have hana2 : AnalyticAt ℂ (fun x => fderiv ℂ F x u2) (a, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ u2).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
  have hι : HasDerivAt (fun τ : ℂ => (τ, q)) u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a q)
  have hd := hana2.differentiableAt.hasFDerivAt.comp_hasDerivAt a hι
  refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => h1 τ hτ q hq)

private theorem s6JointDeriv_analyticOnNhd {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1)
      (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) := by
    intro x hx
    have hι : HasDerivAt (fun τ : ℂ => (τ, x.2)) (1, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    exact ((hF x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hι).deriv
  have hAna : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s6Deriv_dirD_iter_comm (v : F1PhasePt) (m : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => (s6DirD v)^[m] (fun z => F (τ, z)) q)
        ((s6DirD v)^[m] (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
  induction m generalizing F with
  | zero =>
    intro a ha q hq
    exact ((hF (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  | succ m ih =>
    intro a ha q hq
    simp only [Function.iterate_succ_apply]
    have h1 := ih (s6JointDirD_analyticOnNhd v hD hU hF) a ha q hq
    have hEq : Set.EqOn (fun z => deriv (fun τ => s6DirD v (fun w => F (τ, w)) z) a)
        (fun z => s6DirD v (fun w => deriv (fun τ => F (τ, w)) a) z) U := fun z hz =>
      (s6Deriv_dirD_comm v hD hU hF a ha z hz).deriv
    rwa [s6DirD_iter_congr v m hU hEq hq] at h1

private theorem s6HasDerivAt_iterY (α : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterY α (fun z => F (τ, z)) q) (f1IterY α F' q) a := by
  intro q hq
  have h0 := s6JointDirD_iter_analyticOnNhd (s6DirY 0) (α 0) hD hU hF
  have h1 := s6JointDirD_iter_analyticOnNhd (s6DirY 1) (α 1) hD hU h0
  have hd2 := s6Deriv_dirD_iter_comm (s6DirY 2) (α 2) hD hU h1 a ha q hq
  have hEq1 : Set.EqOn (fun z => deriv (fun τ => (s6DirD (s6DirY 1))^[α 1] (fun w => (s6DirD (s6DirY 0))^[α 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (s6DirD (s6DirY 1))^[α 1] (fun w => (s6DirD (s6DirY 0))^[α 0] F' w) z) U := fun z hz => by
    have hstep1 := (s6Deriv_dirD_iter_comm (s6DirY 1) (α 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine s6DirD_iter_congr (s6DirY 1) (α 1) hU (fun w hw => ?_) hz
    rw [(s6Deriv_dirD_iter_comm (s6DirY 0) (α 0) hD hU hF a ha w hw).deriv]
    exact s6DirD_iter_congr (s6DirY 0) (α 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterY; simp only [s6DY_eq]
  rwa [s6DirD_iter_congr (s6DirY 2) (α 2) hU hEq1 hq] at hd2

private theorem s6HasDerivAt_iterP (β : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterP β (fun z => F (τ, z)) q) (f1IterP β F' q) a := by
  intro q hq
  have h0 := s6JointDirD_iter_analyticOnNhd (s6DirP 0) (β 0) hD hU hF
  have h1 := s6JointDirD_iter_analyticOnNhd (s6DirP 1) (β 1) hD hU h0
  have hd2 := s6Deriv_dirD_iter_comm (s6DirP 2) (β 2) hD hU h1 a ha q hq
  have hEq1 : Set.EqOn (fun z => deriv (fun τ => (s6DirD (s6DirP 1))^[β 1] (fun w => (s6DirD (s6DirP 0))^[β 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (s6DirD (s6DirP 1))^[β 1] (fun w => (s6DirD (s6DirP 0))^[β 0] F' w) z) U := fun z hz => by
    have hstep1 := (s6Deriv_dirD_iter_comm (s6DirP 1) (β 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine s6DirD_iter_congr (s6DirP 1) (β 1) hU (fun w hw => ?_) hz
    rw [(s6Deriv_dirD_iter_comm (s6DirP 0) (β 0) hD hU hF a ha w hw).deriv]
    exact s6DirD_iter_congr (s6DirP 0) (β 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterP; simp only [s6DP_eq]
  rwa [s6DirD_iter_congr (s6DirP 2) (β 2) hU hEq1 hq] at hd2

/-- Product rule for `HasDerivAt` of `f1ZProd m n (F τ) (G τ)`. -/
private theorem s6HasDerivAt_ZProd {D : Set ℂ} {U : Set F1PhasePt} {m n : ℤ}
    {F G : ℂ → F1ZSym} {F' G' : F1ZSym} {a : ℂ} (ha : a ∈ D)
    (hF : f4FamilyIsFormalAnalytic m D U F) (hG : f4FamilyIsFormalAnalytic n D U G)
    (hdF : ∀ d : ℤ, d ≤ m → ∀ q ∈ U, HasDerivAt (fun τ => F τ d q.1 q.2) (F' d q.1 q.2) a)
    (hdG : ∀ d : ℤ, d ≤ n → ∀ q ∈ U, HasDerivAt (fun τ => G τ d q.1 q.2) (G' d q.1 q.2) a) :
    ∀ d : ℤ, d ≤ m + n → ∀ q ∈ U,
      HasDerivAt (fun τ => f1ZProd m n (F τ) (G τ) d q.1 q.2)
        (f1ZProd m n F' (G a) d q.1 q.2 + f1ZProd m n (F a) G' d q.1 q.2) a := by
  intro d hd q hq
  have hD := hF.1; have hU := hF.2.1
  set k := (m + n - d).toNat
  have hfun : (fun τ => f1ZProd m n (F τ) (G τ) d q.1 q.2) =
      fun τ => ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
          ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F τ (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G τ (n - (s : ℤ)) z.1 z.2) q := by
    ext τ; unfold f1ZProd f1OfDrop f1DropProd f1MultiSum f1ToDrop f1Piece
    rw [ite_eq_left hd]
  rw [hfun]
  have hsum : HasDerivAt (fun τ => ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
          ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F τ (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G τ (n - (s : ℤ)) z.1 z.2) q)
      (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
          (((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F' (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G a (n - (s : ℤ)) z.1 z.2) q +
          ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F a (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G' (n - (s : ℤ)) z.1 z.2) q)) a := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
      HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
    set α := ![a0, a1, k - r - s - a0 - a1]
    have hP := s6HasDerivAt_iterP α hD hU (hF.2.2.2.2 r).1 ha
      (fun z hz => hdF (m - (r : ℤ)) (by omega) z hz) q hq
    have hY := s6HasDerivAt_iterY α hD hU (hG.2.2.2.2 s).1 ha
      (fun z hz => hdG (n - (s : ℤ)) (by omega) z hz) q hq
    have hmul := (hP.const_mul ((f1MultiFact α : ℂ))⁻¹).mul hY
    exact hmul
  have hRHS : (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
          (((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F' (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G a (n - (s : ℤ)) z.1 z.2) q +
          ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => F a (m - (r : ℤ)) z.1 z.2) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => G' (n - (s : ℤ)) z.1 z.2) q)) =
      f1ZProd m n F' (G a) d q.1 q.2 + f1ZProd m n (F a) G' d q.1 q.2 := by
    simp only [Finset.sum_add_distrib]
    unfold f1ZProd f1OfDrop f1DropProd f1MultiSum f1ToDrop f1Piece
    simp only [hd, ↓reduceIte]; rfl
  rwa [hRHS] at hsum

/-- Adjoint derivative rule for `HasDerivAt` of `f1ZAdjoint m (F τ)`. -/
private theorem s6HasDerivAt_ZAdjoint {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ}
    {F : ℂ → F1ZSym} {F' : F1ZSym} {a : ℂ} (ha : a ∈ D)
    (hF : f4FamilyIsFormalAnalytic m D U F)
    (hdF : ∀ d : ℤ, d ≤ m → ∀ q ∈ U, HasDerivAt (fun τ => F τ d q.1 q.2) (F' d q.1 q.2) a) :
    ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
      HasDerivAt (fun τ => f1ZAdjoint m (F τ) d q.1 q.2) (f1ZAdjoint m F' d q.1 q.2) a := by
  intro d hd q hq
  have hD := hF.1; have hU := hF.2.1; have hUc := hF.2.2.1
  let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
    (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
      (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
        (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have hFneg : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1NegMom (fun z => F x.1 (m - (r : ℤ)) z.1 z.2) x.2) (D ×ˢ U) :=
    fun r x hx => ((hF.2.2.2.2 r).1 (Lneg x) ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
  set k := (m - d).toNat
  have hfun : (fun τ => f1ZAdjoint m (F τ) d q.1 q.2) =
      fun τ => ∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
        ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1]
            (f1IterY ![a0, a1, k - r - a0 - a1] (fun z => f1NegMom (fun w => F τ (m - (r : ℤ)) w.1 w.2) z)) q := by
    ext τ; unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum f1ToDrop f1Piece
    rw [ite_eq_left hd]
  rw [hfun]
  have hsum : HasDerivAt (fun τ => ∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
        ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1]
            (f1IterY ![a0, a1, k - r - a0 - a1] (fun z => f1NegMom (fun w => F τ (m - (r : ℤ)) w.1 w.2) z)) q)
      (∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
        ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1]
            (f1IterY ![a0, a1, k - r - a0 - a1] (fun z => f1NegMom (fun w => F' (m - (r : ℤ)) w.1 w.2) z)) q) a := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
    set α := ![a0, a1, k - r - a0 - a1]
    have hdNeg : ∀ z ∈ U, HasDerivAt (fun τ => f1NegMom (fun w => F τ (m - (r : ℤ)) w.1 w.2) z)
        (f1NegMom (fun w => F' (m - (r : ℤ)) w.1 w.2) z) a := fun z hz =>
      hdF (m - (r : ℤ)) (by omega) (z.1, -z.2) (by simpa using hUc z hz (-1) (by norm_num))
    have hdY := fun z hz => s6HasDerivAt_iterY α hD hU (hFneg r) ha hdNeg z hz
    have hdP := s6HasDerivAt_iterP α hD hU (s6JointIterY_analyticOnNhd α hD hU (hFneg r)) ha hdY q hq
    exact hdP.const_mul ((f1MultiFact α : ℂ))⁻¹
  convert hsum using 1
  unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum f1ToDrop f1Piece
  rw [ite_eq_left hd]

private theorem s6JointIteratedDeriv_analyticOnNhd (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => iteratedDeriv n (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  induction n generalizing F with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ n ih =>
    have hEq : (fun x : ℂ × F1PhasePt => iteratedDeriv (n + 1) (fun τ => F (τ, x.2)) x.1) =
        fun x => iteratedDeriv n (fun τ => deriv (fun s => F (s, x.2)) τ) x.1 := by
      ext x; exact congrFun (iteratedDeriv_succ' (f := fun τ => F (τ, x.2))) x.1
    rw [hEq]; exact ih (s6JointDeriv_analyticOnNhd hD hU hF)

private theorem s6IteratedDeriv_dirD_comm (v : F1PhasePt) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => s6DirD v (fun z => F (τ, z)) q) a =
        s6DirD v (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  induction n generalizing F with
  | zero => intro _ _ _ _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro a ha q hq
    rw [iteratedDeriv_succ']
    have hev : deriv (fun τ => s6DirD v (fun z => F (τ, z)) q) =ᶠ[𝓝 a]
        fun τ => s6DirD v (fun z => deriv (fun s => F (s, z)) τ) q :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => (s6Deriv_dirD_comm v hD hU hF τ hτ q hq).deriv
    rw [hev.iteratedDeriv_eq n, ih (s6JointDeriv_analyticOnNhd hD hU hF) a ha q hq]
    exact s6DirD_congr v hU (fun z _ => (congrFun (iteratedDeriv_succ' (f := fun τ => F (τ, z))) a).symm) hq

private theorem s6IteratedDeriv_dirD_iter_comm (v : F1PhasePt) (m n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => (s6DirD v)^[m] (fun z => F (τ, z)) q) a =
        (s6DirD v)^[m] (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  induction m generalizing F with
  | zero => intro _ _ _ _; rfl
  | succ m ih =>
    intro a ha q hq
    simp only [Function.iterate_succ_apply]
    rw [ih (s6JointDirD_analyticOnNhd v hD hU hF) a ha q hq]
    exact s6DirD_iter_congr v m hU (fun z hz => s6IteratedDeriv_dirD_comm v n hD hU hF a ha z hz) hq

private theorem s6IteratedDeriv_iterY_comm (α : Fin 3 → ℕ) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => f1IterY α (fun z => F (τ, z)) q) a =
        f1IterY α (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  intro a ha q hq
  unfold f1IterY; simp only [s6DY_eq]
  have h0 := s6JointDirD_iter_analyticOnNhd (s6DirY 0) (α 0) hD hU hF
  have h1 := s6JointDirD_iter_analyticOnNhd (s6DirY 1) (α 1) hD hU h0
  rw [s6IteratedDeriv_dirD_iter_comm (s6DirY 2) (α 2) n hD hU h1 a ha q hq]
  exact s6DirD_iter_congr (s6DirY 2) (α 2) hU (fun w hw =>
    (s6IteratedDeriv_dirD_iter_comm (s6DirY 1) (α 1) n hD hU h0 a ha w hw).trans
      (s6DirD_iter_congr (s6DirY 1) (α 1) hU
        (fun z hz => s6IteratedDeriv_dirD_iter_comm (s6DirY 0) (α 0) n hD hU hF a ha z hz) hw)) hq

private theorem s6IteratedDeriv_iterP_comm (β : Fin 3 → ℕ) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => f1IterP β (fun z => F (τ, z)) q) a =
        f1IterP β (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  intro a ha q hq
  unfold f1IterP; simp only [s6DP_eq]
  have h0 := s6JointDirD_iter_analyticOnNhd (s6DirP 0) (β 0) hD hU hF
  have h1 := s6JointDirD_iter_analyticOnNhd (s6DirP 1) (β 1) hD hU h0
  rw [s6IteratedDeriv_dirD_iter_comm (s6DirP 2) (β 2) n hD hU h1 a ha q hq]
  exact s6DirD_iter_congr (s6DirP 2) (β 2) hU (fun w hw =>
    (s6IteratedDeriv_dirD_iter_comm (s6DirP 1) (β 1) n hD hU h0 a ha w hw).trans
      (s6DirD_iter_congr (s6DirP 1) (β 1) hU
        (fun z hz => s6IteratedDeriv_dirD_iter_comm (s6DirP 0) (β 0) n hD hU hF a ha z hz) hw)) hq

private theorem s6IteratedDeriv_mul {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (n : ℕ) :
    iteratedDeriv n (fun τ => f τ * g τ) a =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j f a * iteratedDeriv (n - j) g a := by
  have h := iteratedDeriv_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top) (n := n)
  change iteratedDeriv n (f * g) a = _
  simpa [mul_assoc] using h

private theorem s6Eq_zero_on_ball_of_iteratedDeriv_zero {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (h0 : ∀ n : ℕ, iteratedDeriv n f 0 = 0) :
    ∀ a ∈ Metric.ball (0 : ℂ) R, f a = 0 := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    have hp := (hf 0 (Metric.mem_ball_self hR)).hasFPowerSeriesAt
    have hq : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ))) 0 := by
      have h0s := (analyticAt_const (v := (0 : ℂ)) (x := (0 : ℂ))).hasFPowerSeriesAt
      have hcoeff : (fun n : ℕ => iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 / (n.factorial : ℂ)) =
          fun _ => (0 : ℂ) := by
        funext n; cases n <;> simp
      rw [hcoeff] at h0s; exact h0s
    have hpeq : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) =
        FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ)) := by
      congr 1; funext n; rw [h0 n, zero_div]
    rw [hpeq] at hp
    filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with y hyf hy0
    exact hyf.unique hy0
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  intro a ha
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre (Metric.mem_ball_self hR) hev ha

private theorem s6IteratedDeriv_finset_sum {ι : Type} (s : Finset ι) (n : ℕ) (a0 : ℂ)
    (G : ι → ℂ → ℂ) (hG : ∀ i ∈ s, AnalyticAt ℂ (G i) a0) :
    iteratedDeriv n (fun τ => ∑ i ∈ s, G i τ) a0 = ∑ i ∈ s, iteratedDeriv n (G i) a0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; cases n <;> simp
  | insert a t ha iht =>
    have ht_ana : AnalyticAt ℂ (fun τ => ∑ i ∈ t, G i τ) a0 :=
      Finset.analyticAt_fun_sum t fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hfa : AnalyticAt ℂ (G a) a0 := hG a (Finset.mem_insert_self a t)
    have hadd : (fun τ => ∑ i ∈ insert a t, G i τ) = fun τ => G a τ + ∑ i ∈ t, G i τ :=
      funext fun τ => Finset.sum_insert ha
    rw [hadd, iteratedDeriv_fun_add (hfa.contDiffAt.of_le le_top) (ht_ana.contDiffAt.of_le le_top),
        iht (fun i hi => hG i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Analytic Commutator-ODE Uniqueness on ANY Open Set `W`**:
If `Δ : ℂ → F1ZSym` is formally analytic on `ball 0 R_a × W`, vanishes at `a = 0`, and solves
`∂_a Δ(a) = [K(a), Δ(a)]` for ANY formally analytic order-`≤ 1` family `K`, then `Δ ≡ 0` on
`ball 0 R_a × W`. -/
private theorem s6CommODE_unique_analytic {R_a : ℝ} (hRa : 0 < R_a) {W : Set F1PhasePt}
    {m : ℤ} {K Δ : ℂ → F1ZSym}
    (hK : f4FamilyIsFormalAnalytic 1 (Metric.ball (0 : ℂ) R_a) W K)
    (hΔ : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W Δ)
    (h0 : f1ZEqOn W (Δ 0) f1ZZero)
    (hODE : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
      HasDerivAt (fun τ => Δ τ d q.1 q.2) (f1ZComm 1 m (K a) (Δ a) d q.1 q.2) a) :
    ∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn W (Δ a) f1ZZero := by
  have hD : IsOpen (Metric.ball (0 : ℂ) R_a) := Metric.isOpen_ball
  have hW : IsOpen W := hΔ.2.1
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hK_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => K x.1 (1 - r) x.2.1 x.2.2)
      (Metric.ball 0 R_a ×ˢ W) := fun r => (hK.2.2.2.2 r).1
  have hΔ_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Δ x.1 (m - r) x.2.1 x.2.2)
      (Metric.ball 0 R_a ×ˢ W) := fun r => (hΔ.2.2.2.2 r).1
  have hAllZero : ∀ n : ℕ, ∀ r : ℕ, ∀ q ∈ W,
      iteratedDeriv n (fun τ => Δ τ (m - r) q.1 q.2) 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => intro r q hq; rw [iteratedDeriv_zero]; exact h0 (m - r) q hq
      | succ n =>
        intro r q hq
        rw [iteratedDeriv_succ']
        have hev : deriv (fun τ => Δ τ (m - r) q.1 q.2) =ᶠ[𝓝 (0 : ℂ)]
            fun τ => f1ZComm 1 m (K τ) (Δ τ) (m - r) q.1 q.2 :=
          Filter.eventually_of_mem (hD.mem_nhds h0D) fun τ hτ => (hODE τ hτ (m - r) (by omega) q hq).deriv
        rw [hev.iteratedDeriv_eq n]
        have hP1_ana : AnalyticAt ℂ (fun τ => f1ZProd 1 m (K τ) (Δ τ) (m - r) q.1 q.2) 0 := by
          have hEq : (fun τ => f1ZProd 1 m (K τ) (Δ τ) (m - r) q.1 q.2) =
              fun τ => ∑ a ∈ Finset.range (r + 2), ∑ b ∈ Finset.range (r + 2 - a),
                f1MultiSum (r + 1 - a - b) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (fun z => K τ (1 - a) z.1 z.2) q *
                    f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q := by
            ext τ
            unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1Piece
            rw [ite_eq_left (by omega : m - r ≤ 1 + m), show (1 + m - (m - r)).toNat = r + 1 by omega]
          rw [hEq]
          refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
          unfold f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          exact (analyticAt_const.mul
            ((s6JointIterP_analyticOnNhd _ hD hW (hK_ana a) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))).mul
            ((s6JointIterY_analyticOnNhd _ hD hW (hΔ_ana b) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
        have hP2_ana : AnalyticAt ℂ (fun τ => f1ZProd m 1 (Δ τ) (K τ) (m - r) q.1 q.2) 0 := by
          have hEq : (fun τ => f1ZProd m 1 (Δ τ) (K τ) (m - r) q.1 q.2) =
              fun τ => ∑ a ∈ Finset.range (r + 2), ∑ b ∈ Finset.range (r + 2 - a),
                f1MultiSum (r + 1 - a - b) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q *
                    f1IterY α (fun z => K τ (1 - b) z.1 z.2) q := by
            ext τ
            unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1Piece
            rw [ite_eq_left (by omega : m - r ≤ m + 1), show (m + 1 - (m - r)).toNat = r + 1 by omega]
          rw [hEq]
          refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
          unfold f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          exact (analyticAt_const.mul
            ((s6JointIterP_analyticOnNhd _ hD hW (hΔ_ana a) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))).mul
            ((s6JointIterY_analyticOnNhd _ hD hW (hK_ana b) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
        have hProd1 : iteratedDeriv n (fun τ => f1ZProd 1 m (K τ) (Δ τ) (m - r) q.1 q.2) 0 = 0 := by
          have hEq : (fun τ => f1ZProd 1 m (K τ) (Δ τ) (m - r) q.1 q.2) =
              fun τ => ∑ a ∈ Finset.range (r + 2), ∑ b ∈ Finset.range (r + 2 - a),
                f1MultiSum (r + 1 - a - b) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (fun z => K τ (1 - a) z.1 z.2) q *
                    f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q := by
            ext τ
            unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1Piece
            rw [ite_eq_left (by omega : m - r ≤ 1 + m), show (1 + m - (m - r)).toNat = r + 1 by omega]
          rw [hEq]
          have hterm_ana : ∀ (a b : ℕ) (α : Fin 3 → ℕ),
              AnalyticAt ℂ (fun τ => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => K τ (1 - a) z.1 z.2) q *
                f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q) 0 := fun a b α =>
            (analyticAt_const.mul
              ((s6JointIterP_analyticOnNhd α hD hW (hK_ana a) (0, q) ⟨h0D, hq⟩).comp
                (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))).mul
              ((s6JointIterY_analyticOnNhd α hD hW (hΔ_ana b) (0, q) ⟨h0D, hq⟩).comp
                (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
          have hS1 : ∀ a ∈ Finset.range (r + 2), AnalyticAt ℂ (fun τ => ∑ b ∈ Finset.range (r + 2 - a),
              f1MultiSum (r + 1 - a - b) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => K τ (1 - a) z.1 z.2) q *
                f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q) 0 := fun a _ =>
            Finset.analyticAt_fun_sum _ fun b _ => by
              unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _
          rw [s6IteratedDeriv_finset_sum _ n 0 _ hS1]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hS2 : ∀ b ∈ Finset.range (r + 2 - a), AnalyticAt ℂ (fun τ =>
              f1MultiSum (r + 1 - a - b) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => K τ (1 - a) z.1 z.2) q *
                f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q) 0 := fun b _ => by
            unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _
          rw [s6IteratedDeriv_finset_sum _ n 0 _ hS2]
          refine Finset.sum_eq_zero fun b _ => ?_
          unfold f1MultiSum
          rw [s6IteratedDeriv_finset_sum _ n 0 _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _]
          refine Finset.sum_eq_zero fun a0 _ => ?_
          rw [s6IteratedDeriv_finset_sum _ n 0 _ fun a1 _ => hterm_ana a b _]
          refine Finset.sum_eq_zero fun a1 _ => ?_
          set α : Fin 3 → ℕ := ![a0, a1, r + 1 - a - b - a0 - a1]
          have hA : AnalyticAt ℂ (fun τ => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun z => K τ (1 - a) z.1 z.2) q) 0 :=
            analyticAt_const.mul ((s6JointIterP_analyticOnNhd α hD hW (hK_ana a) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
          have hB : AnalyticAt ℂ (fun τ => f1IterY α (fun z => Δ τ (m - b) z.1 z.2) q) 0 :=
            (s6JointIterY_analyticOnNhd α hD hW (hΔ_ana b) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
          rw [s6IteratedDeriv_mul hA hB n]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [s6IteratedDeriv_iterY_comm α (n - j) hD hW (hΔ_ana b) 0 h0D q hq,
              s6IterY_congr α hW (fun z hz => ih (n - j) (by omega) b z hz) hq,
              s6IterY_zero α hW q hq, mul_zero]
        have hProd2 : iteratedDeriv n (fun τ => f1ZProd m 1 (Δ τ) (K τ) (m - r) q.1 q.2) 0 = 0 := by
          have hEq : (fun τ => f1ZProd m 1 (Δ τ) (K τ) (m - r) q.1 q.2) =
              fun τ => ∑ a ∈ Finset.range (r + 2), ∑ b ∈ Finset.range (r + 2 - a),
                f1MultiSum (r + 1 - a - b) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q *
                    f1IterY α (fun z => K τ (1 - b) z.1 z.2) q := by
            ext τ
            unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1Piece
            rw [ite_eq_left (by omega : m - r ≤ m + 1), show (m + 1 - (m - r)).toNat = r + 1 by omega]
          rw [hEq]
          have hterm_ana : ∀ (a b : ℕ) (α : Fin 3 → ℕ),
              AnalyticAt ℂ (fun τ => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q *
                f1IterY α (fun z => K τ (1 - b) z.1 z.2) q) 0 := fun a b α =>
            (analyticAt_const.mul
              ((s6JointIterP_analyticOnNhd α hD hW (hΔ_ana a) (0, q) ⟨h0D, hq⟩).comp
                (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))).mul
              ((s6JointIterY_analyticOnNhd α hD hW (hK_ana b) (0, q) ⟨h0D, hq⟩).comp
                (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
          have hS1 : ∀ a ∈ Finset.range (r + 2), AnalyticAt ℂ (fun τ => ∑ b ∈ Finset.range (r + 2 - a),
              f1MultiSum (r + 1 - a - b) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q *
                f1IterY α (fun z => K τ (1 - b) z.1 z.2) q) 0 := fun a _ =>
            Finset.analyticAt_fun_sum _ fun b _ => by
              unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _
          rw [s6IteratedDeriv_finset_sum _ n 0 _ hS1]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hS2 : ∀ b ∈ Finset.range (r + 2 - a), AnalyticAt ℂ (fun τ =>
              f1MultiSum (r + 1 - a - b) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q *
                f1IterY α (fun z => K τ (1 - b) z.1 z.2) q) 0 := fun b _ => by
            unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _
          rw [s6IteratedDeriv_finset_sum _ n 0 _ hS2]
          refine Finset.sum_eq_zero fun b _ => ?_
          unfold f1MultiSum
          rw [s6IteratedDeriv_finset_sum _ n 0 _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => hterm_ana a b _]
          refine Finset.sum_eq_zero fun a0 _ => ?_
          rw [s6IteratedDeriv_finset_sum _ n 0 _ fun a1 _ => hterm_ana a b _]
          refine Finset.sum_eq_zero fun a1 _ => ?_
          set α : Fin 3 → ℕ := ![a0, a1, r + 1 - a - b - a0 - a1]
          have hA : AnalyticAt ℂ (fun τ => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q) 0 :=
            analyticAt_const.mul ((s6JointIterP_analyticOnNhd α hD hW (hΔ_ana a) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const))
          have hB : AnalyticAt ℂ (fun τ => f1IterY α (fun z => K τ (1 - b) z.1 z.2) q) 0 :=
            (s6JointIterY_analyticOnNhd α hD hW (hK_ana b) (0, q) ⟨h0D, hq⟩).comp
              (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
          rw [s6IteratedDeriv_mul hA hB n]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hA0 : iteratedDeriv j (fun τ => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun z => Δ τ (m - a) z.1 z.2) q) 0 = 0 := by
            rw [iteratedDeriv_const_mul_field,
                s6IteratedDeriv_iterP_comm α j hD hW (hΔ_ana a) 0 h0D q hq,
                s6IterP_congr α hW (fun z hz => ih j (by omega) a z hz) hq,
                s6IterP_zero α hW q hq, mul_zero]
          rw [hA0, mul_zero, zero_mul]
        have hComm_eq : (fun τ => f1ZComm 1 m (K τ) (Δ τ) (m - r) q.1 q.2) =
            fun τ => f1ZProd 1 m (K τ) (Δ τ) (m - r) q.1 q.2 - f1ZProd m 1 (Δ τ) (K τ) (m - r) q.1 q.2 := rfl
        rw [hComm_eq, iteratedDeriv_fun_sub (hP1_ana.contDiffAt.of_le le_top) (hP2_ana.contDiffAt.of_le le_top),
            hProd1, hProd2, sub_self]
  intro a ha d q hq
  by_cases hdm : d ≤ m
  · set r : ℕ := (m - d).toNat
    have hdr : d = m - (r : ℤ) := by omega
    rw [hdr]
    have hslice : AnalyticOnNhd ℂ (fun τ => Δ τ (m - r) q.1 q.2) (Metric.ball 0 R_a) := fun τ hτ =>
      (hΔ_ana r (τ, q) ⟨hτ, hq⟩).comp (f := fun s : ℂ => (s, q)) (analyticAt_id.prod analyticAt_const)
    exact s6Eq_zero_on_ball_of_iteratedDeriv_zero hRa hslice (fun n => hAllZero n r q hq) a ha
  · exact hΔ.2.2.2.1 a ha d (by omega) q hq

/-! ### Family Operations, Difference-Quotient Holomorphy, and `f4IsAnalyticLocalOpMap` Differentiation -/

/-- Helper: restrict a `f4FamilyIsAnalytic` family to an open parameter subset and conic open spatial subset. -/
private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

/-- Helper: pullback a `f4FamilyIsAnalytic` family along an analytic parameter map `g : Ω' → Ω`. -/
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

/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

/-- Helper: constant family `fun _ => P` is `f4FamilyIsAnalytic`. -/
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

/-- Helper: `f4FamilyIsAnalytic` congruence under pointwise `f1ZEqOn U`. -/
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

/-- Helper: zero family `fun _ => f1ZZero` is `f4FamilyIsAnalytic m`. -/
private theorem s6Family_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f4FamilyIsAnalytic m Ω U (fun _ => f1ZZero) :=
  ⟨⟨hΩ, hU, hUc, fun _ _ _ _ _ _ => rfl,
    fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ _ _ => by simp [f1ZPiece, f1ZZero]⟩⟩,
   fun _ _ _ _ _ _ => ⟨0, 1, le_rfl, one_pos, fun _ _ => ⟨le_rfl, one_pos, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩⟩

/-- Helper: `f4FamilyIsAnalytic` is closed under `f1ZAdd`, `f1ZSmul`, `f1ZSub`. -/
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

/-- Helper: drop an analytic family from order `m` to `m' ≤ m` when it lies in `f1InFiltration m'`. -/
private theorem s6Family_of_filtration {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m m' : ℤ} (hm : m' ≤ m) {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFil : ∀ x ∈ Ω, f1InFiltration m' U (F x)) :
    f4FamilyIsAnalytic m' Ω U F := by
  set shift : ℕ := (m - m').toNat
  have hshift : m - (shift : ℤ) = m' := by omega
  have hfac : ∀ r : ℕ, ((r + shift).factorial : ℝ) ≤ (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ) := by
    intro r
    have h1 : (r + shift).choose r ≤ 2 ^ (r + shift) := Nat.choose_le_two_pow (r + shift) r
    have h2 : (r + shift).choose r * r.factorial * shift.factorial = (r + shift).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r shift)
      simpa [Nat.add_sub_cancel_left] using this
    calc ((r + shift).factorial : ℝ)
        = ((r + shift).choose r : ℝ) * (r.factorial : ℝ) * (shift.factorial : ℝ) := by exact_mod_cast h2.symm
      _ ≤ (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)) (by positivity)
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1, hFil, fun r => ?_⟩, fun S K hS hSsub hK hKsub => ?_⟩
  · have hEq : m' - (r : ℤ) = m - ((r + shift : ℕ) : ℤ) := by omega
    rw [hEq]; exact hF.1.2.2.2.2 (r + shift)
  · obtain ⟨M, A, h1⟩ := hF.2 S K hS hSsub hK hKsub
    have hM := h1.1; have hA := h1.2.1
    refine ⟨M * (2 * A) ^ shift * (shift.factorial : ℝ), 2 * A, by positivity, by positivity, fun x hx =>
      ⟨by positivity, by positivity, fun r q hq => ?_⟩⟩
    have hEq : m' - (r : ℤ) = m - ((r + shift : ℕ) : ℤ) := by omega
    change ‖F x (m' - (r : ℤ)) q.1 q.2‖ ≤ _
    rw [hEq]
    calc ‖F x (m - ((r + shift : ℕ) : ℤ)) q.1 q.2‖
        ≤ M * A ^ (r + shift) * ((r + shift).factorial : ℝ) := (h1.2.2 x hx).2.2 (r + shift) q hq
      _ ≤ M * A ^ (r + shift) * ((2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hfac r) (by positivity)
      _ = M * (2 * A) ^ shift * (shift.factorial : ℝ) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_add, pow_add, mul_pow, mul_pow]; ring

/-- Helper: difference quotient `G(a) = ∫_0^1 P'(a0 + t (a - a0)) dt` of a holomorphic family
with derivative `P'` is itself `f4FamilyIsAnalytic` on `Metric.ball a0 (r / 2)`! -/
private theorem s6DiffQuot_family (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv) {a0 : ℂ} {r : ℝ} (hr : 0 < r)
    {U : Set F1PhasePt} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m (Metric.ball a0 r) U P)
    (hP' : f4FamilyIsAnalytic m (Metric.ball a0 r) U P')
    (hd : ∀ a ∈ Metric.ball a0 r, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
      HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    let G : ℂ → F1ZSym := fun a d y p =>
      if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
    f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) U G ∧
    (∀ a ∈ Metric.ball a0 (r / 2), f1ZEqOn U (f1ZSub (P a) (P a0)) (f1ZSmul (a - a0) (G a))) := by
  intro G
  have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  have hmem : ∀ a ∈ Metric.ball a0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      a0 + (t : ℂ) * (a - a0) ∈ Metric.ball a0 r := by
    intro a ha t ht
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖a - a0‖ ≤ 1 * ‖a - a0‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖a - a0‖ := one_mul _
      _ < r / 2 := ha
      _ < r := half_lt_self hr
  -- FTC identity: `G a d q.1 q.2 = ∫ t in (0:ℝ)..1, P' (a0 + t*(a - a0)) d q.1 q.2` for all `d ≤ m`, `a ∈ ball a0 (r/2)`, `q ∈ U`:
  have hG_int : ∀ a ∈ Metric.ball a0 (r / 2), ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
      G a d q.1 q.2 = ∫ t in (0 : ℝ)..1, P' (a0 + (t : ℂ) * (a - a0)) d q.1 q.2 := by
    intro a ha d hdq q hq
    set k := (m - d).toNat
    have hdk : d = m - (k : ℤ) := by omega
    by_cases ha0 : a = a0
    · subst ha0; simp [G]
    · have hsub : a - a0 ≠ 0 := sub_ne_zero.mpr ha0
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => P (a0 + (u : ℂ) * (a - a0)) d q.1 q.2)
            ((a - a0) * P' (a0 + (t : ℂ) * (a - a0)) d q.1 q.2) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1 := hd (a0 + (t : ℂ) * (a - a0)) (hmem a ha t ht) d hdq q hq
        have h2 : HasDerivAt (fun u : ℝ => a0 + (u : ℂ) * (a - a0)) (a - a0) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (a - a0)).const_add a0
        have hcomp := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
        rw [show ((ContinuousLinearMap.toSpanSingleton ℂ (P' (a0 + (t : ℂ) * (a - a0)) d q.1 q.2)).restrictScalars ℝ) (a - a0) =
            (a - a0) * P' (a0 + (t : ℂ) * (a - a0)) d q.1 q.2 from smul_eq_mul _ _] at hcomp
        exact hcomp
      have hcont : ContinuousOn (fun t : ℝ => (a - a0) * P' (a0 + (t : ℂ) * (a - a0)) d q.1 q.2) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]; intro t ht
        have hana := (hP'.1.2.2.2.2 k).1 (a0 + (t : ℂ) * (a - a0), q) ⟨hmem a ha t ht, hq⟩
        have hct : ContinuousAt (fun u : ℝ => (a0 + (u : ℂ) * (a - a0), q)) t :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.prodMk continuousAt_const
        have h2 := (hana.continuousAt.comp (f := fun u : ℝ => (a0 + (u : ℂ) * (a - a0), q)) hct).const_mul (a - a0)
        rw [hdk]; exact h2.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at hftc
      rw [intervalIntegral.integral_const_mul] at hftc
      unfold G; rw [ite_eq_right ha0, ← hftc, ← mul_assoc, inv_mul_cancel₀ hsub, one_mul]
  -- Joint analyticity of `(a, q) ↦ G a (m - k) q.1 q.2` via `hInt` + `hOsg`:
  have hG_ana : ∀ k : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => G x.1 (m - (k : ℤ)) x.2.1 x.2.2)
      (Metric.ball a0 (r / 2) ×ˢ U) := by
    intro k
    have hopen : IsOpen (Metric.ball a0 (r / 2) ×ˢ U) := Metric.isOpen_ball.prod hU
    let Φ : (ℂ × F1PhasePt) → ℝ → ℂ := fun x t => P' (a0 + (t : ℂ) * (x.1 - a0)) (m - (k : ℤ)) x.2.1 x.2.2
    have hcont : ContinuousOn (fun p : (ℂ × F1PhasePt) × ℝ => Φ p.1 p.2) ((Metric.ball a0 (r / 2) ×ˢ U) ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun p : (ℂ × F1PhasePt) × ℝ => (a0 + (p.2 : ℂ) * (p.1.1 - a0), p.1.2))
          ((Metric.ball a0 (r / 2) ×ˢ U) ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul ((continuous_fst.comp continuous_fst).sub continuous_const))).prodMk
          (continuous_snd.comp continuous_fst)).continuousOn
      exact (hP'.1.2.2.2.2 k).1.continuousOn.comp hmap fun p hp => ⟨hmem p.1.1 hp.1.1 p.2 hp.2, hp.1.2⟩
    have hdiff_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun x => Φ x t) (Metric.ball a0 (r / 2) ×ˢ U) := by
      intro t ht x hx
      have hmap : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => (a0 + (t : ℂ) * (y.1 - a0), y.2)) x :=
        (analyticAt_const.add (analyticAt_const.mul (analyticAt_fst.sub analyticAt_const))).prod analyticAt_snd
      exact (s6Comp_ana hmap ((hP'.1.2.2.2.2 k).1 _ ⟨hmem x.1 hx.1 t ht, hx.2⟩)).differentiableAt.differentiableWithinAt
    have hIntDiff := (hInt (ℂ × F1PhasePt) (Metric.ball a0 (r / 2) ×ˢ U) Φ 0 1 hopen zero_le_one hcont hdiff_s).1
    have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => G x.1 (m - (k : ℤ)) x.2.1 x.2.2)
        (fun x => ∫ t in (0 : ℝ)..1, Φ x t) (Metric.ball a0 (r / 2) ×ˢ U) :=
      fun x hx => hG_int x.1 hx.1 (m - (k : ℤ)) (by omega) x.2 hx.2
    exact hOsg (ℂ × F1PhasePt) (Metric.ball a0 (r / 2) ×ˢ U) _ hopen (hIntDiff.congr hEq)
  refine ⟨⟨⟨Metric.isOpen_ball, hU, hUc, fun a ha d hdq q hq => by
      unfold G; split_ifs
      · exact hP'.1.2.2.2.1 a0 (Metric.mem_ball_self hr) d hdq q hq
      · rw [hP.1.2.2.2.1 a (Metric.ball_subset_ball (half_le_self hr.le) ha) d hdq q hq,
            hP.1.2.2.2.1 a0 (Metric.mem_ball_self hr) d hdq q hq, sub_self, mul_zero],
    fun k => ⟨hG_ana k, fun a ha q hq c hc => by
      dsimp only [f1ZPiece, G]; split_ifs
      · exact (hP'.1.2.2.2.2 k).2 a0 (Metric.mem_ball_self hr) q hq c hc
      · have h1 := (hP.1.2.2.2.2 k).2 a (Metric.ball_subset_ball (half_le_self hr.le) ha) q hq c hc
        have h2 := (hP.1.2.2.2.2 k).2 a0 (Metric.mem_ball_self hr) q hq c hc
        dsimp only [f1ZPiece] at h1 h2; rw [h1, h2]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩,
    fun a _ d q _ => by
      unfold f1ZSub f1ZSmul G
      by_cases ha0 : a = a0
      · subst ha0; simp
      · rw [ite_eq_right ha0, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ha0), one_mul]⟩
  -- Uniform Gevrey-1 bound on `S × K` from `hP'` on compact `S' := {a0 + t*(a - a0) | t ∈ [0,1], a ∈ S}`:
  let φ : ℝ × ℂ → ℂ := fun p => a0 + (p.1 : ℂ) * (p.2 - a0)
  have hφ_cont : Continuous φ := continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_snd.sub continuous_const))
  have hS'_comp : IsCompact (φ '' (Set.Icc (0 : ℝ) 1 ×ˢ S)) := (isCompact_Icc.prod hS).image hφ_cont
  have hS'_sub : φ '' (Set.Icc (0 : ℝ) 1 ×ˢ S) ⊆ Metric.ball a0 r := by
    rintro _ ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩; exact hmem a (hSsub ha) t ht
  obtain ⟨M, A, hG'⟩ := hP'.2 _ K hS'_comp hS'_sub hK hKsub
  refine ⟨M, A, hG'.1, hG'.2.1, fun a ha => ⟨hG'.1, hG'.2.1, fun k q hq => ?_⟩⟩
  change ‖G a (m - (k : ℤ)) q.1 q.2‖ ≤ _
  rw [hG_int a (hSsub ha) (m - (k : ℤ)) (by omega) q (hKsub hq)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * A ^ k * (k.factorial : ℝ)) fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (hG'.2.2 (φ (t, a)) ⟨(t, a), ⟨Set.Ioc_subset_Icc_self ht, ha⟩, rfl⟩).2.2 k q hq
  simpa [f1ToDrop, φ] using hle

/-- Complex parameter derivative commutes with any `f4IsAnalyticLocalOpMap`! -/
private theorem s6AnalyticLocalOpMap_hasDerivAt (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv)
    {D_src D_tgt : Set F1PhasePt} {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hMap : f4IsAnalyticLocalOpMap D_src D_tgt φ0 E0)
    {D : Set ℂ} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D D_src P) (hP' : f4FamilyIsAnalytic m D D_src P')
    (hd : ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_src, HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
      HasDerivAt (fun τ => φ0 (P τ) d q.1 q.2) (φ0 (P' a) d q.1 q.2) a := by
  intro a0 ha0 d hdq q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hP.1.1 a0 ha0
  have hP_b := s6Family_restrict hP Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  have hP'_b := s6Family_restrict hP' Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  obtain ⟨hG_fam, hG_eq⟩ := s6DiffQuot_family hOsg hInt hr hP_b hP'_b (fun a ha => hd a (hball ha))
  set G : ℂ → F1ZSym := fun a d y p =>
    if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
  have hφG_fam : f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) D_tgt (fun a => φ0 (G a)) :=
    hMap.2 ℂ (Metric.ball a0 (r / 2)) m G hG_fam
  set k := (m - d).toNat
  have hdk : d = m - (k : ℤ) := by omega
  have hcont : ContinuousAt (fun a : ℂ => φ0 (G a) d q.1 q.2) a0 := by
    rw [hdk]
    exact ((hφG_fam.1.2.2.2.2 k).1 (a0, q) ⟨Metric.mem_ball_self (half_pos hr), hq⟩).comp
      (f := fun a : ℂ => (a, q)) (analyticAt_id.prod analyticAt_const) |>.continuousAt
  have hGa0 : G a0 = P' a0 := by ext e y p; simp [G]
  have hlim : Filter.Tendsto (fun a : ℂ => (a - a0)⁻¹ * (φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have h1 : Filter.Tendsto (fun a : ℂ => φ0 (G a) d q.1 q.2) (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
      rw [← hGa0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))),
      self_mem_nhdsWithin] with a ha hne
    have hlin : φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2 = (a - a0) * φ0 (G a) d q.1 q.2 := by
      have hSub : f1ZEqOn D_src (f1ZAdd (P a) (f1ZSmul (-1) (P a0))) (f1ZSmul (a - a0) (G a)) := fun e z hz => by
        have h0 := hG_eq a ha e z hz
        unfold f1ZSub f1ZSmul at h0; unfold f1ZAdd f1ZSmul; linear_combination h0
      have hφ1 := hMap.1.1 _ _ hSub d q hq
      rw [hMap.1.2.2.1 (P a) (f1ZSmul (-1) (P a0)) d q hq] at hφ1
      dsimp only [f1ZAdd] at hφ1
      rw [hMap.1.2.2.2.1 (-1) (P a0) d q hq,
          hMap.1.2.2.2.1 (a - a0) (G a) d q hq] at hφ1
      unfold f1ZSmul at hφ1; linear_combination hφ1
    rw [hlin, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomp : Filter.Tendsto (fun t : ℂ => t⁻¹ * (φ0 (P (a0 + t)) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] 0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have hmap_t : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_⟩
      · have hc : ContinuousAt (fun t : ℂ => a0 + t) 0 := continuousAt_const.add continuousAt_id
        have ht0 : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝 (0 : ℂ)) (𝓝 a0) := by simpa using hc.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      · intro heq; exact ht (by simpa using heq)
    exact (hlim.comp hmap_t).congr fun t => by simp [Function.comp, add_sub_cancel_left]
  simpa [smul_eq_mul] using hcomp

/-! ### Part B: Skew Lift Family, Reverse Classical Flow, and Sub-Source Transport Engine -/

/-- `B_fwd = f1OfDrop 1 (f1SkewLift H)` is `f4FamilyIsAnalytic 1`, has principal symbol `H`,
and is skew-adjoint on `U_big`. -/
private theorem s6SkewLift_family (hF1 : T_f_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    {H : E → F1PhasePt → ℂ}
    (hH_ana : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => H x.1 x.2) (Ω ×ˢ U))
    (hH_hom : ∀ x ∈ Ω, f1IsHomog 1 U (H x)) :
    let B : E → F1ZSym := fun x => f1OfDrop 1 (f1SkewLift (H x))
    f4FamilyIsAnalytic 1 Ω U B ∧
    (∀ x ∈ Ω, ∀ q ∈ U, f1Principal 1 (B x) q = H x q) ∧
    (∀ x ∈ Ω, f1ZEqOn U (f1ZAdjoint 1 (B x)) (f1ZSmul (-1) (B x))) := by
  intro B
  have h3a := hF1.2.2.2.1
  have h3b := hF1.2.2.2.2.1
  have hH_pt : ∀ x ∈ Ω, AnalyticOnNhd ℂ (H x) U := fun x hx q hq =>
    (hH_ana (x, q) ⟨hx, hq⟩).comp (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id)
  let Lneg : E × F1PhasePt →L[ℂ] E × F1PhasePt :=
    (ContinuousLinearMap.fst ℂ E F1PhasePt).prod
      (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
        (ContinuousLinearMap.snd ℂ E F1PhasePt))
  have hHneg : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1NegMom (H x.1) x.2) (Ω ×ˢ U) :=
    fun x hx => (hH_ana (Lneg x) ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
  refine ⟨⟨⟨hΩ, hU, hUc, fun _ _ d hd _ _ => by unfold B f1OfDrop; rw [ite_eq_right (by omega)],
    fun r => ⟨?_, fun x hx => ?_⟩⟩, fun S K hS hSsub hK hKsub => ?_⟩,
    fun x hx q hq => by
      unfold f1Principal B f1OfDrop; rw [ite_eq_left le_rfl, show (1 - 1 : ℤ).toNat = 0 by rfl]
      exact (h3a U (H x) hU hUc (hH_pt x hx) (hH_hom x hx)).2.1 q hq,
    fun x hx d q hq => by
      have hEq : f1ToDrop 1 (B x) = f1SkewLift (H x) := by
        ext r y p; unfold f1ToDrop B f1OfDrop
        rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
      unfold f1ZAdjoint f1ZSmul
      rw [hEq]
      unfold B f1OfDrop
      by_cases hd : d ≤ 1
      · rw [ite_eq_left hd, ite_eq_left hd, (h3a U (H x) hU hUc (hH_pt x hx) (hH_hom x hx)).2.2 (1 - d).toNat q hq]; ring
      · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]⟩
  · -- Joint analyticity of `(x, q) ↦ B x (1 - r) q.1 q.2`:
    have hEq : (fun x : E × F1PhasePt => B x.1 (1 - (r : ℤ)) x.2.1 x.2.2) =
        fun x => (1 / 2 : ℂ) * ((if r = 0 then H x.1 x.2 else 0) -
          f1MultiSum r fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (H x.1))) x.2) := by
      ext x; unfold B f1OfDrop f1SkewLift f1DropQ0 f1DropAdjoint f1Piece
      rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
      congr 2; rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, ↓reduceIte]
      · intro j _ hj0; unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only
        have hz : f1NegMom (fun q => if j = 0 then H x.1 (q.1, q.2) else 0) = fun _ => 0 := by
          ext z; simp [f1NegMom, hj0]
        rw [hz, show f1IterY _ (fun _ => (0 : ℂ)) = fun _ => 0 from funext fun w => s6IterY_zero _ isOpen_univ w trivial,
            s6IterP_zero _ isOpen_univ (x.2.1, x.2.2) trivial, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
    rw [hEq]
    intro x hx
    refine analyticAt_const.mul (AnalyticAt.sub ?hQ0 ?hAdj)
    · by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]; exact hH_ana x hx
      · simp only [hr0, ↓reduceIte]; exact analyticAt_const
    · unfold f1MultiSum
      refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      exact analyticAt_const.mul (s6JointIterP_analyticOnNhd _ hΩ hU (s6JointIterY_analyticOnNhd _ hΩ hU hHneg) x hx)
  · have hEq : f1ZPiece (B x) (1 - (r : ℤ)) = f1Piece (f1SkewLift (H x)) r := by
      ext q; unfold f1ZPiece f1Piece B f1OfDrop
      rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
    rw [hEq]; exact ((h3a U (H x) hU hUc (hH_pt x hx) (hH_hom x hx)).1.2.2.1 r).2
  · -- Uniform Gevrey-1 bound from `hF1` Clause 3b (`h3b`):
    by_cases hne : (S ×ˢ K).Nonempty
    · have hKne : K.Nonempty := ⟨hne.some.2, hne.some_mem.2⟩
      have hdis : ∀ q ∈ K, ∃ ρ > 0, Metric.closedBall q ρ ⊆ U := fun q hq => by
        obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.mp hU q (hKsub hq)
        exact ⟨r0 / 2, half_pos hr0, fun z hz =>
          hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))⟩
      choose r_of hr_pos hr_sub using hdis
      have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (r_of q.1 q.2 / 2) := fun q hq =>
        Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos q hq))⟩
      obtain ⟨t, htcov⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (r_of q.1 q.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have htne : t.Nonempty := by
        obtain ⟨q0, hq0⟩ := hKne
        have hmem := htcov hq0; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨q1, hq1t, _⟩; exact ⟨q1, hq1t⟩
      let ρ : ℝ := (t.image fun q : K => r_of q.1 q.2 / 2).min' (htne.image _)
      have hρ_pos : 0 < ρ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (t.image fun q : K => r_of q.1 q.2 / 2) (htne.image _)) with ⟨q1, _, hq1⟩
        dsimp only [ρ]; rw [← hq1]; exact half_pos (hr_pos q1.1 q1.2)
      have hthick : f4Thicken K ρ ρ ⊆ U := by
        rintro z ⟨q, hqK, hz1, hz2⟩
        have hmem := htcov hqK; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨q1, hq1t, hq_ball⟩
        have hρ_le : ρ ≤ r_of q1.1 q1.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q1, hq1t, rfl⟩)
        have hzq : dist z q ≤ ρ := by rw [Prod.dist_eq]; exact max_le hz1 hz2
        have hqq1 : dist q q1.1 < r_of q1.1 q1.2 / 2 := Metric.mem_ball.mp hq_ball
        exact hr_sub q1.1 q1.2 (Metric.mem_closedBall.mpr (by linarith [dist_triangle z q q1.1]))
      have hTh_comp : IsCompact (f4Thicken K ρ ρ) := by
        have hEqTh : f4Thicken K ρ ρ =
            (fun p : F1PhasePt × F1PhasePt => (p.1.1 + p.2.1, p.1.2 + p.2.2)) ''
              (K ×ˢ (Metric.closedBall (0 : F1Coord) ρ ×ˢ Metric.closedBall (0 : F1Coord) ρ)) := by
          ext z; constructor
          · rintro ⟨q, hqK, hz1, hz2⟩
            refine ⟨(q, (z.1 - q.1, z.2 - q.2)), ⟨hqK, ?_, ?_⟩, by ext i <;> simp⟩
            · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hz1
            · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hz2
          · rintro ⟨⟨q, u, v⟩, ⟨hqK, hu, hv⟩, rfl⟩
            refine ⟨q, hqK, ?_, ?_⟩
            · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left] using hu
            · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left] using hv
        rw [hEqTh]
        refine (hK.prod ((isCompact_closedBall (0 : F1Coord) ρ).prod (isCompact_closedBall (0 : F1Coord) ρ))).image ?_
        exact (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)))
      obtain ⟨M0, hM0⟩ := (hS.prod hTh_comp).exists_bound_of_continuousOn
        (hH_ana.continuousOn.mono (Set.prod_mono hSsub hthick))
      set M : ℝ := max 0 M0
      have hM_nn : 0 ≤ M := le_max_left 0 M0
      have hcb_sub : ∀ q ∈ K, Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ f4Thicken K ρ ρ :=
        fun q hq z hz => ⟨q, hq, Metric.mem_closedBall.mp hz.1, Metric.mem_closedBall.mp hz.2⟩
      have hGev := h3b E S U K H ρ ρ M hU hUc hρ_pos hρ_pos hM_nn
        (fun x hx => ⟨hH_pt x (hSsub hx), hH_hom x (hSsub hx)⟩)
        (fun q hq => (hcb_sub q hq).trans hthick)
        (fun x hx q hq z hz => le_trans (hM0 (x, z) ⟨hx, hcb_sub q hq hz⟩) (le_max_right 0 M0))
      refine ⟨M, 3 / (ρ * ρ), hGev.1, hGev.2.1, fun x hx => ⟨hGev.1, hGev.2.1, fun r q hq => ?_⟩⟩
      have hB_eq : f1ToDrop 1 (B x) r q.1 q.2 = f1SkewLift (H x) r q.1 q.2 := by
        unfold f1ToDrop B f1OfDrop
        rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
      have h0 := (hGev.2.2 x hx).2.2 r q hq
      dsimp only at h0 ⊢; rwa [← hB_eq] at h0
    · refine ⟨0, 1, le_rfl, one_pos, fun x hx => ⟨le_rfl, one_pos, fun r q hq => absurd ⟨(x, q), ⟨hx, hq⟩⟩ hne⟩⟩

/-- Compact subset of an open set in `F1PhasePt` admits a uniform polydisc thickening inside it,
and every polydisc thickening of a compact set is compact. -/
private theorem s6Compact_thicken {U K : Set F1PhasePt} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ f4Thicken K ρ ρ ⊆ U := by
  by_cases hKne : K.Nonempty
  · have hdis : ∀ q ∈ K, ∃ ρ > 0, Metric.closedBall q ρ ⊆ U := fun q hq => by
      obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
      exact ⟨r0 / 2, half_pos hr0, fun z hz =>
        hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))⟩
    choose r_of hr_pos hr_sub using hdis
    have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (r_of q.1 q.2 / 2) := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos q hq))⟩
    obtain ⟨t, htcov⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (r_of q.1 q.2 / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have htne : t.Nonempty := by
      obtain ⟨q0, hq0⟩ := hKne
      have hmem := htcov hq0; simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨q1, hq1t, _⟩; exact ⟨q1, hq1t⟩
    let ρ : ℝ := (t.image fun q : K => r_of q.1 q.2 / 2).min' (htne.image _)
    have hρ_pos : 0 < ρ := by
      rcases Finset.mem_image.mp (Finset.min'_mem (t.image fun q : K => r_of q.1 q.2 / 2) (htne.image _)) with ⟨q1, _, hq1⟩
      dsimp only [ρ]; rw [← hq1]; exact half_pos (hr_pos q1.1 q1.2)
    refine ⟨ρ, hρ_pos, ?_⟩
    rintro z ⟨q, hqK, hz1, hz2⟩
    have hmem := htcov hqK; simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨q1, hq1t, hq_ball⟩
    have hρ_le : ρ ≤ r_of q1.1 q1.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q1, hq1t, rfl⟩)
    have hzq : dist z q ≤ ρ := by rw [Prod.dist_eq]; exact max_le hz1 hz2
    have hqq1 : dist q q1.1 < r_of q1.1 q1.2 / 2 := Metric.mem_ball.mp hq_ball
    exact hr_sub q1.1 q1.2 (Metric.mem_closedBall.mpr (by linarith [dist_triangle z q q1.1]))
  · exact ⟨1, one_pos, fun z ⟨q, hq, _⟩ => absurd ⟨q, hq⟩ hKne⟩

private theorem s6IsCompact_thicken {K : Set F1PhasePt} (hK : IsCompact K) (rY rP : ℝ) :
    IsCompact (f4Thicken K rY rP) := by
  have hEqTh : f4Thicken K rY rP =
      (fun p : F1PhasePt × F1PhasePt => (p.1.1 + p.2.1, p.1.2 + p.2.2)) ''
        (K ×ˢ (Metric.closedBall (0 : F1Coord) rY ×ˢ Metric.closedBall (0 : F1Coord) rP)) := by
    ext z; constructor
    · rintro ⟨q, hqK, hz1, hz2⟩
      refine ⟨(q, (z.1 - q.1, z.2 - q.2)), ⟨hqK, ?_, ?_⟩, by ext i <;> simp⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hz1
      · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hz2
    · rintro ⟨⟨q, u, v⟩, ⟨hqK, hu, hv⟩, rfl⟩
      refine ⟨q, hqK, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left] using hu
      · simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left] using hv
  rw [hEqTh]
  exact (hK.prod ((isCompact_closedBall (0 : F1Coord) rY).prod (isCompact_closedBall (0 : F1Coord) rP))).image
    (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)))

/-- Conic open neighborhood of `w0 ∈ U_src ∩ U_big` mapped into `U_src` by `Φ t μ0` for `‖t‖ < ρ`. -/
private theorem s6Conic_nbhd_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    {μ0 : E} (hμ0 : μ0 ∈ Ω_μ) {w0 : F1PhasePt} (hw0_src : w0 ∈ U_src) (hw0_big : w0 ∈ U_big) :
    ∃ (ρ : ℝ) (W0 : Set F1PhasePt),
      0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ D_t ∧
      IsOpen W0 ∧ f1IsConic W0 ∧ w0 ∈ W0 ∧ W0 ⊆ U_src ∧ W0 ⊆ U_big ∧
      (∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ q ∈ W0, Φ t μ0 q ∈ U_src) := by
  have hΦ_ana_0 : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Φ x.1 μ0 x.2) (0, w0) :=
    s6Comp_ana (f := fun x : ℂ × F1PhasePt => (x.1, μ0, x.2)) (g := fun z : ℂ × E × F1PhasePt => Φ z.1 z.2.1 z.2.2)
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
      (hFlow.2.2.2.2.2.2.2.2.2.2.2.1 (0, μ0, w0) ⟨hFlow.1.2.1, hμ0, hw0_big⟩)
  have hΦ_cont : ContinuousAt (fun x : ℂ × F1PhasePt => Φ x.1 μ0 x.2) (0, w0) := hΦ_ana_0.continuousAt
  have h0_mem : Φ 0 μ0 w0 ∈ U_src := by rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 w0 hw0_big]; exact hw0_src
  have hnhds : ∀ᶠ x : ℂ × F1PhasePt in 𝓝 ((0 : ℂ), w0),
      x.1 ∈ D_t ∧ x.2 ∈ U_src ∧ x.2 ∈ U_big ∧ Φ x.1 μ0 x.2 ∈ U_src := by
    have h1 := hFlow.1.1.mem_nhds hFlow.1.2.1
    have h2 := hFlow.2.2.1.mem_nhds hw0_src
    have h3 := hFlow.2.2.2.2.2.2.1.mem_nhds hw0_big
    have h4 := hΦ_cont.preimage_mem_nhds (hFlow.2.2.1.mem_nhds h0_mem)
    rw [nhds_prod_eq] at h4 ⊢
    have h123 : ∀ᶠ x : ℂ × F1PhasePt in 𝓝 (0 : ℂ) ×ˢ 𝓝 w0, x.1 ∈ D_t ∧ x.2 ∈ U_src ∧ x.2 ∈ U_big :=
      Filter.eventually_prod_iff.mpr ⟨_, h1, _, Filter.inter_mem h2 h3, fun {_} ht {_} hq => ⟨ht, hq.1, hq.2⟩⟩
    exact (h123.and h4).mono fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let B : Set F1PhasePt := Metric.ball w0 r
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c q => (q.1, c • q.2)
  let W0 : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c.1 '' B
  have hscale_open : ∀ c : ℂ, c ≠ 0 → IsOpen (scale c '' B) := fun c hc => by
    have hEq : scale c '' B = (scale c⁻¹) ⁻¹' B := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simp [scale, inv_smul_smul₀ hc, hw]
      · intro hz; exact ⟨scale c⁻¹ z, hz, by simp [scale, smul_inv_smul₀ hc]⟩
    rw [hEq, Metric.isOpen_iff]
    intro q hq
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (scale c⁻¹ q) hq
    have hM_pos : 0 < max (1 : ℝ) ‖c⁻¹‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨ε / max (1 : ℝ) ‖c⁻¹‖, div_pos hε hM_pos, fun w hw => hball_ε ?_⟩
    rw [Metric.mem_ball] at hw ⊢
    change dist (w.1, c⁻¹ • w.2) (q.1, c⁻¹ • q.2) < ε
    rw [Prod.dist_eq] at hw ⊢
    have h1 : dist w.1 q.1 < ε := by
      calc dist w.1 q.1 ≤ max (dist w.1 q.1) (dist w.2 q.2) := le_max_left _ _
        _ < ε / max 1 ‖c⁻¹‖ := hw
        _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le zero_lt_one (le_max_left _ _)
        _ = ε := div_one ε
    have h2 : dist (c⁻¹ • w.2) (c⁻¹ • q.2) < ε := by
      rw [dist_smul₀]
      calc ‖c⁻¹‖ * dist w.2 q.2 ≤ max 1 ‖c⁻¹‖ * max (dist w.1 q.1) (dist w.2 q.2) :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg hM_pos.le
        _ < max 1 ‖c⁻¹‖ * (ε / max 1 ‖c⁻¹‖) := mul_lt_mul_of_pos_left hw hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    exact max_lt h1 h2
  refine ⟨r, W0, hr, fun t ht => ?_, isOpen_iUnion fun c => hscale_open c.1 c.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hball (y := (t, w0)) (by rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp ht) hr)).1
  · rintro q ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩ lam hlam
    refine Set.mem_iUnion.mpr ⟨⟨lam * c, mul_ne_zero hlam hc⟩, w, hw, ?_⟩
    simp [scale, mul_smul]
  · refine Set.mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, w0, Metric.mem_ball_self hr, by simp [scale]⟩
  · rintro _ ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩
    have hw_src : w ∈ U_src := (hball (y := (0, w)) (by rw [Prod.dist_eq, dist_self]; exact max_lt hr (Metric.mem_ball.mp hw))).2.1
    exact hFlow.2.2.2.1 w hw_src c hc
  · rintro _ ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩
    have hw_big : w ∈ U_big := (hball (y := (0, w)) (by rw [Prod.dist_eq, dist_self]; exact max_lt hr (Metric.mem_ball.mp hw))).2.2.1
    exact hFlow.2.2.2.2.2.2.2.1 w hw_big c hc
  · rintro t ht _ ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩
    have hres := hball (y := (t, w)) (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp ht) (Metric.mem_ball.mp hw))
    rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t hres.1 μ0 hμ0 w hres.2.2.1 c hc]
    exact hFlow.2.2.2.1 _ hres.2.2.2 c hc

/-- Analyticity of parametric interval integrals `x ↦ ∫ s in (0:ℝ)..1, F (s, x)` via
differentiation under the integral sign and Osgood (`hOsg`). -/
private theorem s6ParamIntegral_analyticOnNhd (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {F : ℝ × E → ℂ}
    (hF : ∀ x0 ∈ U, ∃ r > 0, Metric.ball x0 r ⊆ U ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x => F (s, x)) (Metric.ball x0 r)) ∧
      ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Metric.ball x0 r)) :
    AnalyticOnNhd ℂ (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) U := by
  have hDiff : DifferentiableOn ℂ (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) U := by
    intro x0 hx0
    obtain ⟨r, hr, _, hF_ana, hF_cont⟩ := hF x0 hx0
    have hcont : ContinuousOn (fun p : E × ℝ => F (p.2, p.1)) (Metric.ball x0 r ×ˢ Set.Icc (0 : ℝ) 1) :=
      hF_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩
    have hdiff_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun x => F (s, x)) (Metric.ball x0 r) :=
      fun s hs x hx => (hF_ana s hs x hx).differentiableAt.differentiableWithinAt
    have hD := (hInt E (Metric.ball x0 r) (fun x s => F (s, x)) 0 1 Metric.isOpen_ball zero_le_one hcont hdiff_s).1
    exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt
  exact hOsg E U (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) hU hDiff

/-- Joint holomorphy of `f4WeylInteract` on `D_t ×ˢ Ω_μ ×ˢ U_src` for ANY classical tube flow with
`U_tgt = ∅`. -/
private theorem s6WeylInteract_analytic (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) :
    ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt =>
        f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
          (P x.2.1) x.1 r x.2.2.1 x.2.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_src) := by
  have hDom_open : IsOpen (D_t ×ˢ Ω_μ ×ˢ U_src) := hFlow.1.1.prod (hFlow.2.1.prod hFlow.2.2.1)
  have hΦ_ana := hFlow.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ_ana := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Prove by induction on `n` that for all `k : ℕ`, `f4WeylInteractPrefix ... n` is jointly analytic:
  have hPref : ∀ n k : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt =>
        f4WeylInteractPrefix (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
          (P x.2.1) n x.1 k x.2.2.1 x.2.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_src) := by
    intro n
    induction n with
    | zero =>
      intro k
      by_cases hk : k = 0
      · subst hk; intro x hx
        exact (hP 0 (x.2.1, x.2.2) ⟨hx.2.1, hx.2.2⟩).comp (f := fun y : ℂ × E × F1PhasePt => (y.2.1, y.2.2))
          ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_snd.comp analyticAt_snd))
      · intro x _; simpa [f4WeylInteractPrefix, hk] using (analyticAt_const (v := (0 : ℂ)) (x := x))
    | succ n ih =>
      intro k
      by_cases hkn : k ≤ n
      · intro x hx
        simpa [f4WeylInteractPrefix, hkn] using ih k x hx
      · by_cases hk1 : k = n + 1
        · subst hk1
          have hEq : (fun x : ℂ × E × F1PhasePt =>
                f4WeylInteractPrefix (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
                  (P x.2.1) (n + 1) x.1 (n + 1) x.2.2.1 x.2.2.2) =
              fun x => P x.2.1 (n + 1) x.2.2.1 x.2.2.2 +
                ∫ s in (0 : ℝ)..1,
                  x.1 * ∑ Δ ∈ Finset.Icc 1 (n + 1),
                    f4ConjDropOp (B ((s : ℂ) * x.1) x.2.1) (Φ ((s : ℂ) * x.1) x.2.1) (Ψ ((s : ℂ) * x.1) x.2.1) Δ
                      (f1Piece (f4WeylInteractPrefix (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
                        (P x.2.1) n ((s : ℂ) * x.1)) (n + 1 - Δ)) x.2.2 := by
            ext x; conv_lhs => unfold f4WeylInteractPrefix
            dsimp only; rw [ite_eq_right (by omega : ¬ n + 1 ≤ n), ite_eq_left rfl]
          rw [hEq]
          refine AnalyticOnNhd.add (fun x hx => s6Comp_ana (f := fun y : ℂ × E × F1PhasePt => (y.2.1, y.2.2))
            ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_snd.comp analyticAt_snd))
            (hP (n + 1) (x.2.1, x.2.2) ⟨hx.2.1, hx.2.2⟩)) ?_
          -- Apply `s6ParamIntegral_analyticOnNhd` to the integral term!
          -- First show that `(σ, t, μ, z) ↦ ...` is jointly analytic on the complex open set `Ω_c := {(σ, t, μ, z) | σ*t ∈ D_t ∧ μ ∈ Ω_μ ∧ z ∈ U_src}`!
          let Ω_c : Set (ℂ × ℂ × E × F1PhasePt) :=
            {p | p.1 * p.2.1 ∈ D_t ∧ p.2.2.1 ∈ Ω_μ ∧ p.2.2.2 ∈ U_src}
          have hΩc_open : IsOpen Ω_c :=
            (hFlow.1.1.preimage (continuous_fst.mul (continuous_fst.comp continuous_snd))).inter
              ((hFlow.2.1.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
                (hFlow.2.2.1.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))))
          let G : ℂ × ℂ × E × F1PhasePt → ℂ := fun p =>
            p.2.1 * ∑ Δ ∈ Finset.Icc 1 (n + 1),
              f4ConjDropOp (B (p.1 * p.2.1) p.2.2.1) (Φ (p.1 * p.2.1) p.2.2.1) (Ψ (p.1 * p.2.1) p.2.2.1) Δ
                (f1Piece (f4WeylInteractPrefix (fun τ => B τ p.2.2.1) (fun τ => Φ τ p.2.2.1) (fun τ => Ψ τ p.2.2.1)
                  (P p.2.2.1) n (p.1 * p.2.1)) (n + 1 - Δ)) p.2.2.2
          have hG_ana : AnalyticOnNhd ℂ G Ω_c := by
            intro p0 hp0
            -- Work locally near `(p0.1, p0.2.1, p0.2.2.1, w0)` where `w0 := Ψ (p0.1 * p0.2.1) p0.2.2.1 p0.2.2.2 ∈ U_big`:
            set w0 : F1PhasePt := Ψ (p0.1 * p0.2.1) p0.2.2.1 p0.2.2.2
            have hw0_big : w0 ∈ U_big := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hp0.1 _ hp0.2.1 _ hp0.2.2).1
            have hΦw0 : Φ (p0.1 * p0.2.1) p0.2.2.1 w0 = p0.2.2.2 :=
              (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hp0.1 _ hp0.2.1 _ hp0.2.2).2
            -- Pick open balls around `(p0.1, p0.2.1, p0.2.2.1)` and `w0` where `Φ (σ*t) μ w ∈ U_src`:
            let Φc : (ℂ × ℂ × E) × F1PhasePt → F1PhasePt := fun y => Φ (y.1.1 * y.1.2.1) y.1.2.2 y.2
            have hΦc_ana_at : AnalyticAt ℂ Φc ((p0.1, p0.2.1, p0.2.2.1), w0) :=
              s6Comp_ana (f := fun y : (ℂ × ℂ × E) × F1PhasePt => (y.1.1 * y.1.2.1, y.1.2.2, y.2))
                (g := fun z : ℂ × E × F1PhasePt => Φ z.1 z.2.1 z.2.2)
                (((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
                  ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
                (hΦ_ana (p0.1 * p0.2.1, p0.2.2.1, w0) ⟨hp0.1, hp0.2.1, hw0_big⟩)
            have hnb : ∀ᶠ y : (ℂ × ℂ × E) × F1PhasePt in 𝓝 ((p0.1, p0.2.1, p0.2.2.1), w0),
                y.1.1 * y.1.2.1 ∈ D_t ∧ y.1.2.2 ∈ Ω_μ ∧ y.2 ∈ U_big ∧ Φc y ∈ U_src := by
              have h1 : {z : ℂ × ℂ × E | z.1 * z.2.1 ∈ D_t} ∈ 𝓝 (p0.1, p0.2.1, p0.2.2.1) :=
                (hFlow.1.1.preimage (continuous_fst.mul (continuous_fst.comp continuous_snd))).mem_nhds hp0.1
              have h2 : {z : ℂ × ℂ × E | z.2.2 ∈ Ω_μ} ∈ 𝓝 (p0.1, p0.2.1, p0.2.2.1) :=
                (hFlow.2.1.preimage (continuous_snd.comp continuous_snd)).mem_nhds hp0.2.1
              have h3 := hFlow.2.2.2.2.2.2.1.mem_nhds hw0_big
              have hΦc_mem : Φc ((p0.1, p0.2.1, p0.2.2.1), w0) ∈ U_src := by
                change Φ (p0.1 * p0.2.1) p0.2.2.1 w0 ∈ U_src; rw [hΦw0]; exact hp0.2.2
              have h4 := hΦc_ana_at.continuousAt.preimage_mem_nhds (hFlow.2.2.1.mem_nhds hΦc_mem)
              rw [nhds_prod_eq] at h4 ⊢
              have h123 : ∀ᶠ y : (ℂ × ℂ × E) × F1PhasePt in 𝓝 (p0.1, p0.2.1, p0.2.2.1) ×ˢ 𝓝 w0,
                  y.1.1 * y.1.2.1 ∈ D_t ∧ y.1.2.2 ∈ Ω_μ ∧ y.2 ∈ U_big :=
                Filter.eventually_prod_iff.mpr ⟨_, Filter.inter_mem h1 h2, _, h3, fun {_} ha {_} hb => ⟨ha.1, ha.2, hb⟩⟩
              exact (h123.and h4).mono fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
            obtain ⟨r0, hr0, hball0⟩ := Metric.eventually_nhds_iff.mp hnb
            set Ω_p : Set (ℂ × ℂ × E) := Metric.ball (p0.1, p0.2.1, p0.2.2.1) r0
            set W_b : Set F1PhasePt := Metric.ball w0 r0
            have hΩp_open : IsOpen Ω_p := Metric.isOpen_ball
            have hWb_open : IsOpen W_b := Metric.isOpen_ball
            have hmem0 : ∀ y ∈ Ω_p ×ˢ W_b, y.1.1 * y.1.2.1 ∈ D_t ∧ y.1.2.2 ∈ Ω_μ ∧ y.2 ∈ U_big ∧ Φc y ∈ U_src :=
              fun y hy => hball0 (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy.1) (Metric.mem_ball.mp hy.2))
            -- Map `p = (σ, t, μ, z) ↦ ((σ, t, μ), Ψ (σ*t) μ z)` is analytic at `p0` and maps `p0` into `Ω_p ×ˢ W_b`:
            let M : ℂ × ℂ × E × F1PhasePt → (ℂ × ℂ × E) × F1PhasePt :=
              fun p => ((p.1, p.2.1, p.2.2.1), Ψ (p.1 * p.2.1) p.2.2.1 p.2.2.2)
            have hM_ana : AnalyticAt ℂ M p0 := by
              have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ × E × F1PhasePt => (p.1, p.2.1, p.2.2.1)) p0 :=
                analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
              have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ × E × F1PhasePt => Ψ (p.1 * p.2.1) p.2.2.1 p.2.2.2) p0 :=
                s6Comp_ana (f := fun p : ℂ × ℂ × E × F1PhasePt => (p.1 * p.2.1, p.2.2.1, p.2.2.2))
                  ((analyticAt_fst.mul (analyticAt_fst.comp analyticAt_snd)).prod
                    ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).prod
                      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
                  (hΨ_ana (p0.1 * p0.2.1, p0.2.2.1, p0.2.2.2) ⟨hp0.1, hp0.2.1, hp0.2.2⟩)
              exact h1.prod h2
            have hMp0 : M p0 ∈ Ω_p ×ˢ W_b := ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩
            refine (analyticAt_fst.comp analyticAt_snd).mul ?_
            refine Finset.analyticAt_fun_sum _ fun Δ _ => ?_
            unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f4WeylCommCoeff
            refine Finset.analyticAt_fun_sum _ fun l _ =>
              Finset.analyticAt_fun_sum _ fun a _ =>
              Finset.analyticAt_fun_sum _ fun a0 _ =>
              Finset.analyticAt_fun_sum _ fun a1 _ =>
              Finset.analyticAt_fun_sum _ fun b0 _ =>
              Finset.analyticAt_fun_sum _ fun b1 _ => ?_
            -- Each summand is a function of `M p`, analytic on `Ω_p ×ˢ W_b`:
            have hB_loc : AnalyticOnNhd ℂ (fun y : (ℂ × ℂ × E) × F1PhasePt => B (y.1.1 * y.1.2.1) y.1.2.2 l y.2.1 y.2.2) (Ω_p ×ˢ W_b) :=
              fun y hy =>
                s6Comp_ana (f := fun y : (ℂ × ℂ × E) × F1PhasePt => (y.1.1 * y.1.2.1, y.1.2.2, y.2))
                  (((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
                    ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
                  (hB l (y.1.1 * y.1.2.1, y.1.2.2, y.2) ⟨(hmem0 y hy).1, (hmem0 y hy).2.1, (hmem0 y hy).2.2.1⟩)
            have hF_loc : AnalyticOnNhd ℂ
                (fun y : (ℂ × ℂ × E) × F1PhasePt =>
                  f1Piece (f4WeylInteractPrefix (fun τ => B τ y.1.2.2) (fun τ => Φ τ y.1.2.2) (fun τ => Ψ τ y.1.2.2)
                    (P y.1.2.2) n (y.1.1 * y.1.2.1)) (n + 1 - Δ) (Φc y)) (Ω_p ×ˢ W_b) := fun y hy => by
              have hΦc_y : AnalyticAt ℂ Φc y :=
                s6Comp_ana (f := fun y : (ℂ × ℂ × E) × F1PhasePt => (y.1.1 * y.1.2.1, y.1.2.2, y.2))
                  (((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
                    ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
                  (hΦ_ana (y.1.1 * y.1.2.1, y.1.2.2, y.2) ⟨(hmem0 y hy).1, (hmem0 y hy).2.1, (hmem0 y hy).2.2.1⟩)
              exact s6Comp_ana (f := fun y : (ℂ × ℂ × E) × F1PhasePt => (y.1.1 * y.1.2.1, y.1.2.2, Φc y))
                (((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
                  ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod hΦc_y))
                (ih (n + 1 - Δ) (y.1.1 * y.1.2.1, y.1.2.2, Φc y) ⟨(hmem0 y hy).1, (hmem0 y hy).2.1, (hmem0 y hy).2.2.2⟩)
            have hC1 : AnalyticAt ℂ (fun p =>
                (if (f4MultiLen ![a0, a1, a - a0 - a1] + f4MultiLen ![b0, b1, Δ + 1 - l - a - b0 - b1]) % 2 = 1 then
                  2 * ((1 / 2 : ℂ) ^ f4MultiLen ![a0, a1, a - a0 - a1] *
                    (-(1 / 2 : ℂ)) ^ f4MultiLen ![b0, b1, Δ + 1 - l - a - b0 - b1] *
                    ((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ) * (f1MultiFact ![b0, b1, Δ + 1 - l - a - b0 - b1] : ℂ))⁻¹) *
                    f1IterP ![a0, a1, a - a0 - a1] (f1IterY ![b0, b1, Δ + 1 - l - a - b0 - b1] (f1Piece (B (p.1 * p.2.1) p.2.2.1) l))
                      (Ψ (p.1 * p.2.1) p.2.2.1 p.2.2.2)
                else 0)) p0 := by
              split_ifs
              · exact analyticAt_const.mul
                  (s6Comp_ana (f := M) hM_ana
                    (s6JointIterP_analyticOnNhd ![a0, a1, a - a0 - a1] hΩp_open hWb_open
                      (s6JointIterY_analyticOnNhd ![b0, b1, Δ + 1 - l - a - b0 - b1] hΩp_open hWb_open hB_loc) (M p0) hMp0))
              · exact analyticAt_const
            have hC2 : AnalyticAt ℂ (fun p =>
                f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1]
                  (fun q => f1Piece (f4WeylInteractPrefix (fun τ => B τ p.2.2.1) (fun τ => Φ τ p.2.2.1) (fun τ => Ψ τ p.2.2.1)
                    (P p.2.2.1) n (p.1 * p.2.1)) (n + 1 - Δ) (Φ (p.1 * p.2.1) p.2.2.1 q))
                  (Ψ (p.1 * p.2.1) p.2.2.1 p.2.2.2)) p0 := by
              unfold f4IterYP
              exact s6Comp_ana (f := M) hM_ana
                (s6JointIterP_analyticOnNhd ![b0, b1, Δ + 1 - l - a - b0 - b1] hΩp_open hWb_open
                  (s6JointIterY_analyticOnNhd ![a0, a1, a - a0 - a1] hΩp_open hWb_open hF_loc) (M p0) hMp0)
            exact hC1.mul hC2
          refine s6ParamIntegral_analyticOnNhd hOsg hInt hDom_open (F := fun q => G ((q.1 : ℂ), q.2)) ?_
          intro x0 hx0
          have hK_Icc : IsCompact ((fun s : ℝ => (s : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
            isCompact_Icc.image Complex.continuous_ofReal
          have hsub_c : ((fun s : ℝ => (s : ℂ)) '' Set.Icc (0 : ℝ) 1) ×ˢ ({x0} : Set (ℂ × E × F1PhasePt)) ⊆ Ω_c := by
            rintro ⟨_, z⟩ ⟨⟨s, hs, rfl⟩, hz⟩
            dsimp only at hz; rw [Set.mem_singleton_iff.mp hz]
            exact ⟨hFlow.1.2.2 x0.1 hx0.1 s hs, hx0.2.1, hx0.2.2⟩
          obtain ⟨V1, V2, hV1, hV2, hsub1, hsub2, hprod⟩ :=
            generalized_tube_lemma hK_Icc isCompact_singleton hΩc_open hsub_c
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV2.inter hDom_open) x0 ⟨hsub2 rfl, hx0⟩
          refine ⟨r, hr, fun y hy => (hball hy).2, ?_, ?_⟩
          · intro s hs y hy
            have hmem : ((s : ℂ), y) ∈ Ω_c := hprod ⟨hsub1 ⟨s, hs, rfl⟩, (hball hy).1⟩
            exact s6Comp_ana (f := fun z => ((s : ℂ), z)) (analyticAt_const.prod analyticAt_id) (hG_ana ((s : ℂ), y) hmem)
          · exact hG_ana.continuousOn.comp (Complex.continuous_ofReal.prodMap continuous_id).continuousOn
              fun p hp => hprod ⟨hsub1 ⟨p.1, hp.1, rfl⟩, (hball hp.2).1⟩
        · intro x _; simpa [f4WeylInteractPrefix, hkn, hk1] using (analyticAt_const (v := (0 : ℂ)) (x := x))
  exact fun r => hPref r r

/-- Joint holomorphy of `f4NormalTransportZ` on the open endpoint relation
`Ω_rel := {(t, μ, q) ∈ D_t ×ˢ Ω_μ ×ˢ U_big | Φ t μ q ∈ U_src}` for a `(t, μ)`-independent or
parameter-dependent family `P`. -/
private theorem s6NormalTransportZ_rel_analytic (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    {B : ℂ → E → F1ZSym}
    (hB : f4FamilyIsFormalAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    {m : ℤ} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω_μ U_src P) :
    let Ω_rel : Set (ℂ × E × F1PhasePt) := {x | x.1 ∈ D_t ∧ x.2.1 ∈ Ω_μ ∧ x.2.2 ∈ U_big ∧ Φ x.1 x.2.1 x.2.2 ∈ U_src}
    IsOpen Ω_rel ∧
    ∀ d : ℤ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt =>
        f4NormalTransportZ (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
          m (P x.2.1) x.1 d x.2.2.1 x.2.2.2) Ω_rel := by
  intro Ω_rel
  have hΦ_ana := hFlow.2.2.2.2.2.2.2.2.2.2.2.1
  have hDom_open : IsOpen (D_t ×ˢ Ω_μ ×ˢ U_big) := hFlow.1.1.prod (hFlow.2.1.prod hFlow.2.2.2.2.2.2.1)
  have hΩrel_open : IsOpen Ω_rel := by
    have h1 : IsOpen ((D_t ×ˢ Ω_μ ×ˢ U_big) ∩ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) ⁻¹' U_src) :=
      hΦ_ana.continuousOn.isOpen_inter_preimage hDom_open hFlow.2.2.1
    simpa [Ω_rel, Set.inter_def, Set.mem_prod, and_assoc] using h1
  -- Normal-to-Weyl of `B` and `P` are jointly analytic:
  have hBW : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => f1NormalToWeyl (f1ToDrop 1 (B x.1 x.2.1)) l x.2.2.1 x.2.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l x hx
    unfold f1NormalToWeyl f1DropWeylConv f1MultiSum f1ToDrop f1Piece
    refine Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => analyticAt_const.mul ?_
    have hB_l : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => B y.1.1 y.1.2 (1 - (j : ℤ)) y.2.1 y.2.2)
        ((D_t ×ˢ Ω_μ) ×ˢ U_big) := (hB.2.2.2.2 j).1
    have hJ := s6JointIterP_analyticOnNhd ![a0, a1, l - j - a0 - a1] (hFlow.1.1.prod hFlow.2.1) hFlow.2.2.2.2.2.2.1
      (s6JointIterY_analyticOnNhd ![a0, a1, l - j - a0 - a1] (hFlow.1.1.prod hFlow.2.1) hFlow.2.2.2.2.2.2.1 hB_l)
    exact s6Comp_ana (f := fun y : ℂ × E × F1PhasePt => ((y.1, y.2.1), y.2.2))
      ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd))
      (hJ ((x.1, x.2.1), x.2.2) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
  have hPW : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × F1PhasePt => f1NormalToWeyl (f1ToDrop m (P x.1)) r x.2.1 x.2.2) (Ω_μ ×ˢ U_src) := by
    intro r x hx
    unfold f1NormalToWeyl f1DropWeylConv f1MultiSum f1ToDrop f1Piece
    refine Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => analyticAt_const.mul ?_
    exact s6JointIterP_analyticOnNhd ![a0, a1, r - j - a0 - a1] hFlow.2.1 hFlow.2.2.1
      (s6JointIterY_analyticOnNhd ![a0, a1, r - j - a0 - a1] hFlow.2.1 hFlow.2.2.1 (hP.2.2.2.2 j).1) x hx
  have hV_ana := s6WeylInteract_analytic hOsg hInt hFlow
    (B := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ)))
    (P := fun μ => f1NormalToWeyl (f1ToDrop m (P μ))) hBW hPW
  have hQW_ana : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt =>
        f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ x.2.1)))
          (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (f1NormalToWeyl (f1ToDrop m (P x.2.1))) x.1 r x.2.2.1 x.2.2.2)
      Ω_rel := fun r x hx =>
    s6Comp_ana (f := fun y : ℂ × E × F1PhasePt => (y.1, y.2.1, Φ y.1 y.2.1 y.2.2))
      (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
        (hΦ_ana x ⟨hx.1, hx.2.1, hx.2.2.1⟩)))
      (hV_ana r (x.1, x.2.1, Φ x.1 x.2.1 x.2.2) ⟨hx.1, hx.2.1, hx.2.2.2⟩)
  refine ⟨hΩrel_open, fun d x0 hx0 => ?_⟩
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · simp only [hdm, ↓reduceIte]
    have hmem_prod : ((x0.1, x0.2.1), x0.2.2) ∈ {y : (ℂ × E) × F1PhasePt | (y.1.1, y.1.2, y.2) ∈ Ω_rel} := hx0
    have hopen_prod : IsOpen {y : (ℂ × E) × F1PhasePt | (y.1.1, y.1.2, y.2) ∈ Ω_rel} :=
      hΩrel_open.preimage ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hopen_prod ((x0.1, x0.2.1), x0.2.2) hmem_prod
    set Ω_p : Set (ℂ × E) := Metric.ball (x0.1, x0.2.1) r0
    set W_q : Set F1PhasePt := Metric.ball x0.2.2 r0
    have hsub : ∀ y ∈ Ω_p ×ˢ W_q, (y.1.1, y.1.2, y.2) ∈ Ω_rel := fun y hy =>
      hball (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy.1) (Metric.mem_ball.mp hy.2)))
    unfold f4NormalTransportDrop f1WeylToNormal f1DropWeylConv f1MultiSum
    refine Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => analyticAt_const.mul ?_
    have hQ_loc : AnalyticOnNhd ℂ
        (fun y : (ℂ × E) × F1PhasePt =>
          f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ y.1.2)))
            (fun τ => Φ τ y.1.2) (fun τ => Ψ τ y.1.2) (f1NormalToWeyl (f1ToDrop m (P y.1.2)))
            y.1.1 j y.2.1 y.2.2) (Ω_p ×ˢ W_q) := fun y hy =>
      s6Comp_ana (f := fun z : (ℂ × E) × F1PhasePt => (z.1.1, z.1.2, z.2))
        ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (hQW_ana j (y.1.1, y.1.2, y.2) (hsub y hy))
    exact s6Comp_ana (f := fun y : ℂ × E × F1PhasePt => ((y.1, y.2.1), y.2.2))
      ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd))
      (s6JointIterP_analyticOnNhd _ Metric.isOpen_ball Metric.isOpen_ball
        (s6JointIterY_analyticOnNhd _ Metric.isOpen_ball Metric.isOpen_ball hQ_loc)
        ((x0.1, x0.2.1), x0.2.2) ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩)
  · simp only [hdm, ↓reduceIte]; exact analyticAt_const

/-- Helper: propagate any analytic identity on `D_t` from a neighborhood of `0` via `s6Star_preconnected`. -/
private theorem s6Star_eq_zero_of_eventually {D_t : Set ℂ} (hD : f4IsStarTimeDom D_t)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D_t) (h0 : f =ᶠ[𝓝 (0 : ℂ)] fun _ => 0) :
    ∀ t ∈ D_t, f t = 0 :=
  fun _ ht => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (s6Star_preconnected hD) hD.2.1 h0 ht

/-- Helper: promote local `f4FamilyIsAnalytic` on an open parameter cover to global `f4FamilyIsAnalytic`. -/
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

/-- Helper: complex `a`-derivative of a 1-parameter `f4FamilyIsAnalytic` family is again
`f4FamilyIsAnalytic` (via Cauchy's derivative bound on compact circles). -/
private theorem s6Family_deriv {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D U P) :
    f4FamilyIsAnalytic m D U (fun a d y p => deriv (fun τ => P τ d y p) a) := by
  have hD := hP.1.1; have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  refine ⟨⟨hD, hU, hUc, fun a ha d hd q hq => ?_, fun r => ⟨?_, fun a ha q hq c hc => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · dsimp only
    have hev : (fun τ => P τ d q.1 q.2) =ᶠ[𝓝 a] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => hP.1.2.2.2.1 τ hτ d hd q hq
    rw [hev.deriv_eq]; simp
  · exact s6JointDeriv_analyticOnNhd hD hU (hP.1.2.2.2.2 r).1
  · dsimp only [f1ZPiece]
    have hev : (fun τ => P τ (m - (r : ℤ)) q.1 (c • q.2)) =ᶠ[𝓝 a]
        fun τ => c ^ (m - (r : ℤ)) * P τ (m - (r : ℤ)) q.1 q.2 :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => (hP.1.2.2.2.2 r).2 τ hτ q hq c hc
    have hdiff : DifferentiableAt ℂ (fun τ => P τ (m - (r : ℤ)) q.1 q.2) a :=
      (((hP.1.2.2.2.2 r).1 (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
        (analyticAt_id.prod analyticAt_const)).differentiableAt
    rw [hev.deriv_eq, (hdiff.hasDerivAt.const_mul (c ^ (m - (r : ℤ)))).deriv]
  · by_cases hSne : S.Nonempty
    · have hdis : ∀ s ∈ S, ∃ ρ > 0, Metric.closedBall s ρ ⊆ D := fun s hs => by
        obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.mp hD s (hSsub hs)
        exact ⟨r0 / 2, half_pos hr0, fun z hz =>
          hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))⟩
      choose r_of hr_pos hr_sub using hdis
      have hcov : S ⊆ ⋃ s : S, Metric.ball s.1 (r_of s.1 s.2 / 2) := fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos s hs))⟩
      obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun s : S => Metric.ball s.1 (r_of s.1 s.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have htne : t.Nonempty := by
        obtain ⟨s0, hs0⟩ := hSne
        have hmem := htcov hs0; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, _⟩; exact ⟨s1, hs1t⟩
      let ρ : ℝ := (t.image fun s : S => r_of s.1 s.2 / 2).min' (htne.image _)
      have hρ_pos : 0 < ρ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (t.image fun s : S => r_of s.1 s.2 / 2) (htne.image _)) with ⟨s1, _, hs1⟩
        dsimp only [ρ]; rw [← hs1]; exact half_pos (hr_pos s1.1 s1.2)
      set S_th : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (S ×ˢ Metric.closedBall (0 : ℂ) ρ)
      have hSth_comp : IsCompact S_th := (hS.prod (isCompact_closedBall 0 ρ)).image continuous_add
      have hSth_sub : S_th ⊆ D := by
        rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, hs_ball⟩
        have hρ_le : ρ ≤ r_of s1.1 s1.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s1, hs1t, rfl⟩)
        have h1 : dist (s + u) s ≤ ρ := by simpa [dist_eq_norm, add_sub_cancel_left] using Metric.mem_closedBall.mp hu
        have h2 : dist s s1.1 < r_of s1.1 s1.2 / 2 := Metric.mem_ball.mp hs_ball
        exact hr_sub s1.1 s1.2 (Metric.mem_closedBall.mpr (by linarith [dist_triangle (s + u) s s1.1]))
      obtain ⟨M, A, hG⟩ := hP.2 S_th K hSth_comp hSth_sub hK hKsub
      refine ⟨M / ρ, A, div_nonneg hG.1 hρ_pos.le, hG.2.1, fun s hs =>
        ⟨div_nonneg hG.1 hρ_pos.le, hG.2.1, fun r q hq => ?_⟩⟩
      let f : ℂ → ℂ := fun τ => P τ (m - (r : ℤ)) q.1 q.2
      have hcb_Sth : Metric.closedBall s ρ ⊆ S_th := fun z hz =>
        ⟨(s, z - s), ⟨hs, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz⟩, by ring⟩
      have hdiff : DiffContOnCl ℂ f (Metric.ball s ρ) := by
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have hzD : z ∈ D := hSth_sub (hcb_Sth (Metric.ball_subset_closedBall hz))
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
        · rw [closure_ball s hρ_pos.ne'] at hz
          have hzD : z ∈ D := hSth_sub (hcb_Sth hz)
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt
      have hnorm := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hρ_pos hdiff
        (C := M * A ^ r * (r.factorial : ℝ)) fun z hz =>
          (hG.2.2 z (hcb_Sth (Metric.sphere_subset_closedBall hz))).2.2 r q hq
      change ‖deriv f s‖ ≤ (M / ρ) * A ^ r * (r.factorial : ℝ)
      rw [← iteratedDeriv_one]
      calc ‖iteratedDeriv 1 f s‖
          ≤ (1 : ℕ).factorial * (M * A ^ r * (r.factorial : ℝ)) / ρ ^ 1 := hnorm
        _ = (M / ρ) * A ^ r * (r.factorial : ℝ) := by simp [div_eq_mul_inv]; ring
    · refine ⟨0, 1, le_rfl, one_pos, fun s hs => absurd ⟨s, hs⟩ hSne⟩

/-- **Unified Endpoint Tube Transport Theorem** (handles BOTH forward sub-source tubes and reverse
classical flows with `U_tgt = ∅`!):
1. `(a)` Joint holomorphy, homogeneity, and uniform Gevrey-1 bounds of `Q_t(P(μ))` on ANY open
   `Ω_p ⊆ D_t ×ˢ Ω_μ` and open conic `W_tgt ⊆ U_big` with `Φ t μ (W_tgt) ⊆ U_src`.
2. `(a')` Pointwise `f1ZIsAnalytic m W_tgt (Q m μ0 P t0)` for fixed `(t0, μ0)` with `Φ t0 μ0 (W_tgt) ⊆ U_src`.
3. `(b)` Pointwise filtration consistency, unitality, linearity, multiplicativity, adjoint preservation,
   principal symbol `f4ClassicalPullback (Φ t μ)`, and evolution ODE at ANY endpoint `(t0, μ0, q0)`
   with `Φ t0 μ0 q0 ∈ U_src`. -/
private theorem s6TubeTransport_endpoint (hBds : T_f_4_weyl_gevrey_bounds_v1) (hOps : T_f_4_transport_ops_v1) (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    (hLeftInv : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, Φ t μ q ∈ U_src → Ψ t μ (Φ t μ q) = q)
    {B : ℂ → E → F1ZSym}
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    (hBpr : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) :
    let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
    -- (a) Endpoint analytic family preservation along ANY analytic parameter map `(τ, g) : Ω' → D_t ×ˢ Ω_μ`:
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
      (m : ℤ) (Ω' : Set E') (τ : E' → ℂ) (g : E' → E) (W_tgt : Set F1PhasePt) (P : E → F1ZSym),
      IsOpen Ω' → AnalyticOnNhd ℂ τ Ω' → AnalyticOnNhd ℂ g Ω' →
      (∀ y ∈ Ω', τ y ∈ D_t ∧ g y ∈ Ω_μ) →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
      (∀ y ∈ Ω', ∀ q ∈ W_tgt, Φ (τ y) (g y) q ∈ U_src) →
      f4FamilyIsAnalytic m Ω_μ U_src P →
      f4FamilyIsAnalytic m Ω' W_tgt (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
    -- (a') Fixed-parameter endpoint analyticity on `W_tgt`:
    (∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (W_tgt : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ0 ∈ Ω_μ →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
      (∀ q ∈ W_tgt, Φ t0 μ0 q ∈ U_src) →
      f1ZIsAnalytic m U_src P →
      f1ZIsAnalytic m W_tgt (Q m μ0 P t0)) ∧
    -- (b) Pointwise algebraic, filtration, adjoint, principal-symbol, and ODE laws at any endpoint:
    (∀ (t0 : ℂ) (μ0 : E) (q0 : F1PhasePt),
      t0 ∈ D_t → μ0 ∈ Ω_μ → q0 ∈ U_big → Φ t0 μ0 q0 ∈ U_src →
      (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m U_src P →
        ∀ d : ℤ, Q m' μ0 P t0 d q0.1 q0.2 = Q m μ0 P t0 d q0.1 q0.2) ∧
      (∀ d : ℤ, Q 0 μ0 f1ZOne t0 d q0.1 q0.2 = f1ZOne d q0.1 q0.2) ∧
      (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic m U_src P2 →
        (∀ d : ℤ, Q m μ0 (f1ZAdd P1 P2) t0 d q0.1 q0.2 = f1ZAdd (Q m μ0 P1 t0) (Q m μ0 P2 t0) d q0.1 q0.2) ∧
        (∀ d : ℤ, Q m μ0 (f1ZSmul c P1) t0 d q0.1 q0.2 = f1ZSmul c (Q m μ0 P1 t0) d q0.1 q0.2)) ∧
      (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic n U_src P2 →
        ∀ d : ℤ, Q (m + n) μ0 (f1ZProd m n P1 P2) t0 d q0.1 q0.2 =
          f1ZProd m n (Q m μ0 P1 t0) (Q n μ0 P2 t0) d q0.1 q0.2) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
        (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ0)) (f1ZSmul (-1) (B τ μ0))) →
        ∀ d : ℤ, Q m μ0 (f1ZAdjoint m P) t0 d q0.1 q0.2 = f1ZAdjoint m (Q m μ0 P t0) d q0.1 q0.2) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
        f1Principal m (Q m μ0 P t0) q0 = f4ClassicalPullback (Φ t0 μ0) (f1Principal m P) q0) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
        ∀ d : ℤ, d ≤ m →
          HasDerivAt (fun τ => Q m μ0 P τ d q0.1 q0.2)
            (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0)) := by
  intro Q
  have hΦ_ana := hFlow.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ_ana := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ_src := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSub_of_μ : ∀ μ0 ∈ Ω_μ, U_src ⊆ U_big := fun μ0 hμ0 w hw => by
    have h1 := (hΨ_src 0 hFlow.1.2.1 μ0 hμ0 w hw).1
    rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 w hw] at h1
  have hThick_add : ∀ (K : Set F1PhasePt) (r1 r2 : ℝ),
      f4Thicken (f4Thicken K r1 r1) r2 r2 ⊆ f4Thicken K (r1 + r2) (r1 + r2) := by
    rintro K r1 r2 z ⟨w, ⟨q, hqK, hw1, hw2⟩, hz1, hz2⟩
    exact ⟨q, hqK,
      (dist_triangle z.1 w.1 q.1).trans (by linarith [Metric.mem_closedBall.mp hz1, Metric.mem_closedBall.mp hw1]),
      (dist_triangle z.2 w.2 q.2).trans (by linarith [Metric.mem_closedBall.mp hz2, Metric.mem_closedBall.mp hw2])⟩
  -- Local `T_f_4` Clause 6 package on `(ball 0 ρ, W0)` around `w0 ∈ U_src` for fixed `μ0 ∈ Ω_μ`:
  have hLocalF4 : ∀ (μ0 : E), μ0 ∈ Ω_μ → ∀ (w0 : F1PhasePt), w0 ∈ U_src →
      ∃ (ρ : ℝ) (W0 : Set F1PhasePt),
        0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ D_t ∧
        IsOpen W0 ∧ f1IsConic W0 ∧ w0 ∈ W0 ∧ W0 ⊆ U_src ∧ W0 ⊆ U_big ∧
        f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) ρ) (Set.univ : Set Unit) U_src W0 U_big
          (fun t _ => H t μ0) (fun t _ => Φ t μ0) (fun t _ => Ψ t μ0) ∧
        f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) ρ ×ˢ (Set.univ : Set Unit)) U_big (fun x => B x.1 μ0) := by
    intro μ0 hμ0 w0 hw0
    obtain ⟨ρ, W0, hρ, hball_sub, hW0_o, hW0_c, hw0_W0, hW0_src, hW0_big, hW0_map⟩ :=
      s6Conic_nbhd_flow hFlow hμ0 hw0 (hSub_of_μ μ0 hμ0 hw0)
    refine ⟨ρ, W0, hρ, hball_sub, hW0_o, hW0_c, hw0_W0, hW0_src, hW0_big, ?_, ?_⟩
    · refine ⟨s6Ball_star hρ, isOpen_univ, hFlow.2.2.1, hFlow.2.2.2.1, hW0_o, hW0_c,
        hFlow.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.1, hW0_big, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (y.1, μ0, y.2.2))
          (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
          (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1, μ0, x.2.2) ⟨hball_sub hx.1, hμ0, hx.2.2⟩)
      · exact fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.1 t (hball_sub ht) μ0 hμ0
      · intro x hx
        exact s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (y.1, μ0, y.2.2))
          (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
          (hΦ_ana (x.1, μ0, x.2.2) ⟨hball_sub hx.1, hμ0, hx.2.2⟩)
      · intro x hx
        exact s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (y.1, μ0, y.2.2))
          (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
          (hΨ_ana (x.1, μ0, x.2.2) ⟨hball_sub hx.1, hμ0, hx.2.2⟩)
      · intro t ht _ _ q hq
        exact ⟨hW0_map t ht q hq, hLeftInv t (hball_sub ht) μ0 hμ0 q (hW0_big hq) (hW0_map t ht q hq)⟩
      · exact fun t ht _ _ z hz => hΨ_src t (hball_sub ht) μ0 hμ0 z hz
      · exact fun _ _ q hq => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 q hq
      · exact fun _ _ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 z hz
      · exact fun t ht _ _ q hq c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (hball_sub ht) μ0 hμ0 q hq c hc
      · exact fun t ht _ _ z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (hball_sub ht) μ0 hμ0 z hz c hc
      · exact fun t ht _ _ q hq i => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t (hball_sub ht) μ0 hμ0 q hq i
    · refine s6Family_comp hB (Metric.isOpen_ball.prod isOpen_univ)
        (fun x _ => analyticAt_fst.prod analyticAt_const) (fun x hx => ⟨hball_sub hx.1, hμ0⟩)
  -- Helper 1: Homogeneity of `Q m μ0 P t0 (m - r)` at any endpoint `(t0, μ0, q0)`:
  have hHom_pt : ∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (P : F1ZSym) (q0 : F1PhasePt) (r : ℕ) (c : ℂ),
      t0 ∈ D_t → μ0 ∈ Ω_μ → q0 ∈ U_big → Φ t0 μ0 q0 ∈ U_src → c ≠ 0 →
      f1ZIsAnalytic m U_src P →
      Q m μ0 P t0 (m - (r : ℤ)) q0.1 (c • q0.2) = c ^ (m - (r : ℤ)) * Q m μ0 P t0 (m - (r : ℤ)) q0.1 q0.2 := by
    intro m t0 μ0 P q0 r c ht0 hμ0 hq0 hw0 hc hP
    set w0 : F1PhasePt := Φ t0 μ0 q0
    have hq0_eq : Ψ t0 μ0 w0 = q0 := hLeftInv t0 ht0 μ0 hμ0 q0 hq0 hw0
    have hP_fam : f4FamilyIsAnalytic m Ω_μ U_src (fun _ => P) := s6Family_const hFlow.2.1 hP
    obtain ⟨_, hQ_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 hP_fam.1
    obtain ⟨ρ, W0, hρ, hball_sub, hW0_o, hW0_c, hw0_W0, _, _, hFlow0, hB0⟩ := hLocalF4 μ0 hμ0 w0 hw0
    have hF4_0 := hOps Unit (Metric.ball (0 : ℂ) ρ) Set.univ U_src W0 U_big
      (fun t _ => H t μ0) (fun t _ => Φ t μ0) (fun t _ => Ψ t μ0) (fun t _ => B t μ0)
      hFlow0 hB0 (fun t ht _ _ q hq => hBpr t (hball_sub ht) μ0 hμ0 q hq)
    have hQ0_fam := (hF4_0.2.1 m (fun _ => P) (s6Family_const isOpen_univ hP)).1
    let g : ℂ → ℂ := fun t =>
      Q m μ0 P t (m - (r : ℤ)) (Ψ t μ0 w0).1 (c • (Ψ t μ0 w0).2) -
        c ^ (m - (r : ℤ)) * Q m μ0 P t (m - (r : ℤ)) (Ψ t μ0 w0).1 (Ψ t μ0 w0).2
    have hg_ana : AnalyticOnNhd ℂ g D_t := by
      intro t ht
      have hΨt : AnalyticAt ℂ (fun τ => Ψ τ μ0 w0) t :=
        s6Comp_ana (f := fun τ : ℂ => (τ, μ0, w0))
          (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
          (hΨ_ana (t, μ0, w0) ⟨ht, hμ0, hw0⟩)
      have hΨtc : AnalyticAt ℂ (fun τ => Ψ τ μ0 (w0.1, c • w0.2)) t :=
        s6Comp_ana (f := fun τ : ℂ => (τ, μ0, (w0.1, c • w0.2)))
          (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
          (hΨ_ana (t, μ0, (w0.1, c • w0.2)) ⟨ht, hμ0, hFlow.2.2.2.1 w0 hw0 c hc⟩)
      have hmem1 : (t, μ0, Ψ t μ0 w0) ∈ {x : ℂ × E × F1PhasePt | x.1 ∈ D_t ∧ x.2.1 ∈ Ω_μ ∧ x.2.2 ∈ U_big ∧ Φ x.1 x.2.1 x.2.2 ∈ U_src} :=
        ⟨ht, hμ0, (hΨ_src t ht μ0 hμ0 w0 hw0).1, by rw [(hΨ_src t ht μ0 hμ0 w0 hw0).2]; exact hw0⟩
      have hmem2 : (t, μ0, Ψ t μ0 (w0.1, c • w0.2)) ∈ {x : ℂ × E × F1PhasePt | x.1 ∈ D_t ∧ x.2.1 ∈ Ω_μ ∧ x.2.2 ∈ U_big ∧ Φ x.1 x.2.1 x.2.2 ∈ U_src} :=
        ⟨ht, hμ0, (hΨ_src t ht μ0 hμ0 _ (hFlow.2.2.2.1 w0 hw0 c hc)).1,
          by rw [(hΨ_src t ht μ0 hμ0 _ (hFlow.2.2.2.1 w0 hw0 c hc)).2]; exact hFlow.2.2.2.1 w0 hw0 c hc⟩
      have ha1 : AnalyticAt ℂ (fun τ => Q m μ0 P τ (m - (r : ℤ)) (Ψ τ μ0 w0).1 (Ψ τ μ0 w0).2) t :=
        s6Comp_ana (f := fun τ : ℂ => (τ, μ0, Ψ τ μ0 w0))
          (analyticAt_id.prod (analyticAt_const.prod hΨt)) (hQ_rel (m - (r : ℤ)) _ hmem1)
      have ha2 : AnalyticAt ℂ (fun τ => Q m μ0 P τ (m - (r : ℤ)) (Ψ τ μ0 (w0.1, c • w0.2)).1 (Ψ τ μ0 (w0.1, c • w0.2)).2) t :=
        s6Comp_ana (f := fun τ : ℂ => (τ, μ0, Ψ τ μ0 (w0.1, c • w0.2)))
          (analyticAt_id.prod (analyticAt_const.prod hΨtc)) (hQ_rel (m - (r : ℤ)) _ hmem2)
      have hEq_c : (fun τ => Q m μ0 P τ (m - (r : ℤ)) (Ψ τ μ0 w0).1 (c • (Ψ τ μ0 w0).2)) =ᶠ[𝓝 t]
          fun τ => Q m μ0 P τ (m - (r : ℤ)) (Ψ τ μ0 (w0.1, c • w0.2)).1 (Ψ τ μ0 (w0.1, c • w0.2)).2 :=
        Filter.eventually_of_mem (hFlow.1.1.mem_nhds ht) fun τ hτ => by
          dsimp only; rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ μ0 hμ0 w0 hw0 c hc]
      exact (ha2.congr hEq_c.symm).sub (analyticAt_const.mul ha1)
    have hg0 : g =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      have hΨ0 : ContinuousAt (fun τ => Ψ τ μ0 w0) 0 :=
        (s6Comp_ana (f := fun τ : ℂ => (τ, μ0, w0))
          (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
          (hΨ_ana (0, μ0, w0) ⟨hFlow.1.2.1, hμ0, hw0⟩)).continuousAt
      have hnb1 : Metric.ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
      have hnb2 := hΨ0.preimage_mem_nhds (hW0_o.mem_nhds (by rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 w0 hw0]; exact hw0_W0))
      filter_upwards [hnb1, hnb2] with t ht hΨW
      have hh := (hQ0_fam.1.2.2.2.2 r).2 (t, ()) ⟨ht, trivial⟩ (Ψ t μ0 w0) hΨW c hc
      unfold g; unfold f1ZPiece at hh; dsimp only [Q] at hh ⊢; rw [hh, sub_self]
    have hgt0 := s6Star_eq_zero_of_eventually hFlow.1 hg_ana hg0 t0 ht0
    unfold g at hgt0; rw [hq0_eq] at hgt0; exact sub_eq_zero.mp hgt0
  -- Helper 2: Uniform Gevrey-1 bound on ANY compact `S_p ⊆ D_t ×ˢ Ω_μ` and compact `K ⊆ U_big`
  -- with open `W_tgt ⊆ U_big`, `K ⊆ W_tgt`, and `∀ x ∈ S_p, ∀ w ∈ W_tgt, Φ x.1 x.2 w ∈ U_src`:
  have hGev_compact : ∀ (m : ℤ) (S_p : Set (ℂ × E)) (W_tgt K : Set F1PhasePt) (P : E → F1ZSym),
      IsCompact S_p → S_p ⊆ D_t ×ˢ Ω_μ →
      IsOpen W_tgt → W_tgt ⊆ U_big → IsCompact K → K ⊆ W_tgt →
      (∀ x ∈ S_p, ∀ w ∈ W_tgt, Φ x.1 x.2 w ∈ U_src) →
      f4FamilyIsAnalytic m Ω_μ U_src P →
      ∃ M A : ℝ, f1DropHasUniformGevrey S_p K (fun x => f1ToDrop m (Q m x.2 (P x.2) x.1)) M A := by
    intro m S_p W_tgt K P hSp hSp_sub hWtgt hWtgt_big hK hKW hMap hP
    by_cases hne : (S_p ×ˢ K).Nonempty
    · obtain ⟨rW, hrW, hK'_sub⟩ := s6Compact_thicken hWtgt hK hKW
      set K' : Set F1PhasePt := f4Thicken K rW rW
      have hK'_comp : IsCompact K' := s6IsCompact_thicken hK rW rW
      -- Star-shaped compact time set `S_t ⊆ D_t` and compact parameter set `S ⊆ Ω_μ`:
      set S_t0 : Set ℂ := Prod.fst '' S_p
      set S_t : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ S_t0)
      set S : Set E := Prod.snd '' S_p
      have hSt_comp : IsCompact S_t :=
        (isCompact_Icc.prod (hSp.image continuous_fst)).image
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
      have hSt_sub : S_t ⊆ D_t := by
        rintro _ ⟨⟨σ, t⟩, ⟨hσ, ⟨⟨t', μ'⟩, hmem, rfl⟩⟩, rfl⟩
        exact hFlow.1.2.2 t' (hSp_sub hmem).1 σ hσ
      have hSt_star : ∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t := by
        rintro _ ⟨⟨σ1, t1⟩, ⟨hσ1, ht1⟩, rfl⟩ σ2 hσ2
        refine ⟨(σ2 * σ1, t1), ⟨⟨mul_nonneg hσ2.1 hσ1.1, by nlinarith [hσ1.1, hσ1.2, hσ2.1, hσ2.2]⟩, ht1⟩, ?_⟩
        push_cast; ring
      have hS_comp : IsCompact S := hSp.image continuous_snd
      have hS_sub : S ⊆ Ω_μ := fun _ ⟨x, hx, hEq⟩ => hEq ▸ (hSp_sub hx).2
      obtain ⟨T0, hT0⟩ := hSt_comp.exists_bound_of_continuousOn continuousOn_id
      set T : ℝ := max 0 T0
      have hT_nn : 0 ≤ T := le_max_left 0 T0
      have hSt_T : ∀ t ∈ S_t, ‖t‖ ≤ T := fun t ht => le_trans (hT0 t ht) (le_max_right 0 T0)
      -- Compact `K_src := Φ(S_p ×ˢ K') ⊆ U_src`:
      let Φp : (ℂ × E) × F1PhasePt → F1PhasePt := fun y => Φ y.1.1 y.1.2 y.2
      have hΦp_cont : ContinuousOn Φp (S_p ×ˢ K') := by
        have h1 : ContinuousOn (fun y : (ℂ × E) × F1PhasePt => (y.1.1, y.1.2, y.2)) (S_p ×ˢ K') :=
          ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        exact hΦ_ana.continuousOn.comp h1 fun y hy => ⟨(hSp_sub hy.1).1, (hSp_sub hy.1).2, hWtgt_big (hK'_sub hy.2)⟩
      set K_src : Set F1PhasePt := Φp '' (S_p ×ˢ K')
      have hKsrc_comp : IsCompact K_src := (hSp.prod hK'_comp).image_of_continuousOn hΦp_cont
      have hKsrc_sub : K_src ⊆ U_src := by rintro _ ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩; exact hMap x hx w (hK'_sub hw)
      obtain ⟨δ0, hδ0, hKsrc_th⟩ := s6Compact_thicken hFlow.2.2.1 hKsrc_comp hKsrc_sub
      set δ : ℝ := δ0 / 2
      have hδ_pos : 0 < δ := half_pos hδ0
      have hKsrc_δ : f4Thicken K_src δ δ ⊆ U_src :=
        (fun z ⟨q, hq, hz1, hz2⟩ => hKsrc_th ⟨q, hq, le_trans hz1 (half_le_self hδ0.le), le_trans hz2 (half_le_self hδ0.le)⟩)
      have hKsrc_2δ : f4Thicken (f4Thicken K_src δ δ) δ δ ⊆ U_src :=
        (hThick_add K_src δ δ).trans (by rw [add_halves]; exact hKsrc_th)
      -- Compact `K_big := Ψ((S_t ×ˢ S) ×ˢ f4Thicken K_src δ δ) ⊆ U_big`:
      let Ψp : (ℂ × E) × F1PhasePt → F1PhasePt := fun y => Ψ y.1.1 y.1.2 y.2
      have hΨp_cont : ContinuousOn Ψp ((S_t ×ˢ S) ×ˢ f4Thicken K_src δ δ) := by
        have h1 : ContinuousOn (fun y : (ℂ × E) × F1PhasePt => (y.1.1, y.1.2, y.2)) ((S_t ×ˢ S) ×ˢ f4Thicken K_src δ δ) :=
          ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        exact hΨ_ana.continuousOn.comp h1 fun y hy => ⟨hSt_sub hy.1.1, hS_sub hy.1.2, hKsrc_δ hy.2⟩
      set K_big : Set F1PhasePt := Ψp '' ((S_t ×ˢ S) ×ˢ f4Thicken K_src δ δ)
      have hKbig_comp : IsCompact K_big := ((hSt_comp.prod hS_comp).prod (s6IsCompact_thicken hKsrc_comp δ δ)).image_of_continuousOn hΨp_cont
      have hKbig_sub : K_big ⊆ U_big := by
        rintro _ ⟨⟨⟨t, μ⟩, z⟩, ⟨⟨ht, hμ⟩, hz⟩, rfl⟩; exact (hΨ_src t (hSt_sub ht) μ (hS_sub hμ) z (hKsrc_δ hz)).1
      obtain ⟨ρ0, hρ0, hKbig_th⟩ := s6Compact_thicken hFlow.2.2.2.2.2.2.1 hKbig_comp hKbig_sub
      set ρ : ℝ := ρ0 / 2
      have hρ_pos : 0 < ρ := half_pos hρ0
      have hKbig_ρ : f4Thicken K_big ρ ρ ⊆ U_big :=
        fun z ⟨q, hq, hz1, hz2⟩ => hKbig_th ⟨q, hq, le_trans hz1 (half_le_self hρ0.le), le_trans hz2 (half_le_self hρ0.le)⟩
      have hKbig_2ρ : f4Thicken (f4Thicken K_big ρ ρ) ρ ρ ⊆ U_big :=
        (hThick_add K_big ρ ρ).trans (by rw [add_halves]; exact hKbig_th)
      -- Uniform bound `M_Φ` on `‖(Φ t μ w).1 - (Φ t μ (Ψ t μ z)).1‖` and `.2`:
      have hΦb_cont : ContinuousOn Φp ((S_t ×ˢ S) ×ˢ f4Thicken K_big ρ ρ) := by
        have h1 : ContinuousOn (fun y : (ℂ × E) × F1PhasePt => (y.1.1, y.1.2, y.2)) ((S_t ×ˢ S) ×ˢ f4Thicken K_big ρ ρ) :=
          ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        exact hΦ_ana.continuousOn.comp h1 fun y hy => ⟨hSt_sub hy.1.1, hS_sub hy.1.2, hKbig_ρ hy.2⟩
      obtain ⟨CΦ, hCΦ⟩ := ((hSt_comp.prod hS_comp).prod (s6IsCompact_thicken hKbig_comp ρ ρ)).exists_bound_of_continuousOn hΦb_cont
      set M_Φ : ℝ := max 0 (2 * CΦ)
      have hMΦ_nn : 0 ≤ M_Φ := le_max_left 0 _
      have hBuf : f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ ρ M_Φ := by
        refine ⟨hT_nn, hSt_sub, hSt_T, hSt_star, hS_sub, hδ_pos, hρ_pos, hρ_pos, hMΦ_nn,
          hKsrc_δ, hKbig_ρ, hKbig_ρ, fun t ht μ hμ z hz => ⟨⟨((t, μ), z), ⟨⟨ht, hμ⟩, hz⟩, rfl⟩, fun w hw => ?_⟩⟩
        have hΨ_in : Ψ t μ z ∈ f4Thicken K_big ρ ρ :=
          ⟨Ψ t μ z, ⟨((t, μ), z), ⟨⟨ht, hμ⟩, hz⟩, rfl⟩, Metric.mem_closedBall_self hρ_pos.le, Metric.mem_closedBall_self hρ_pos.le⟩
        have hw_in : w ∈ f4Thicken K_big ρ ρ := ⟨Ψ t μ z, ⟨((t, μ), z), ⟨⟨ht, hμ⟩, hz⟩, rfl⟩, hw⟩
        have hb1 := hCΦ ((t, μ), w) ⟨⟨ht, hμ⟩, hw_in⟩
        have hb2 := hCΦ ((t, μ), Ψ t μ z) ⟨⟨ht, hμ⟩, hΨ_in⟩
        constructor
        · calc ‖(Φ t μ w).1 - (Φ t μ (Ψ t μ z)).1‖
              ≤ ‖(Φ t μ w).1‖ + ‖(Φ t μ (Ψ t μ z)).1‖ := norm_sub_le _ _
            _ ≤ ‖Φp ((t, μ), w)‖ + ‖Φp ((t, μ), Ψ t μ z)‖ := add_le_add (norm_fst_le _) (norm_fst_le _)
            _ ≤ CΦ + CΦ := add_le_add hb1 hb2
            _ ≤ M_Φ := le_trans (by linarith) (le_max_right 0 (2 * CΦ))
        · calc ‖(Φ t μ w).2 - (Φ t μ (Ψ t μ z)).2‖
              ≤ ‖(Φ t μ w).2‖ + ‖(Φ t μ (Ψ t μ z)).2‖ := norm_sub_le _ _
            _ ≤ ‖Φp ((t, μ), w)‖ + ‖Φp ((t, μ), Ψ t μ z)‖ := add_le_add (norm_snd_le _) (norm_snd_le _)
            _ ≤ CΦ + CΦ := add_le_add hb1 hb2
            _ ≤ M_Φ := le_trans (by linarith) (le_max_right 0 (2 * CΦ))
      -- Normal-to-Weyl uniform Gevrey bounds on `B` and `P` via `hBds.1.2`:
      obtain ⟨M_B, A_B, hGB0⟩ := hB.2 (S_t ×ˢ S) (f4Thicken K_big ρ0 ρ0)
        (hSt_comp.prod hS_comp) (Set.prod_mono hSt_sub hS_sub) (s6IsCompact_thicken hKbig_comp ρ0 ρ0) hKbig_th
      have hGB_th : f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken (f4Thicken K_big ρ ρ) ρ ρ)
          (fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) M_B A_B :=
        ⟨hGB0.1, hGB0.2.1, fun x hx => ⟨hGB0.1, hGB0.2.1, fun l q hq =>
          (hGB0.2.2 x hx).2.2 l q (by
            have := hThick_add K_big ρ ρ hq; rwa [add_halves] at this)⟩⟩
      have hGB_W := (hBds.1.2 (ℂ × E) (S_t ×ˢ S) U_big (f4Thicken K_big ρ ρ)
        (fun x => f1ToDrop 1 (B x.1 x.2)) ρ ρ M_B A_B hFlow.2.2.2.2.2.2.1 hρ_pos hρ_pos hKbig_2ρ
        (fun x hx l q hq => ((hB.1.2.2.2.2 l).1 (x, q) ⟨⟨hSt_sub hx.1, hS_sub hx.2⟩, hq⟩).comp
          (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id)) hGB_th).2
      obtain ⟨M_P, A_P, hGP0⟩ := hP.2 S (f4Thicken K_src δ0 δ0) hS_comp hS_sub (s6IsCompact_thicken hKsrc_comp δ0 δ0) hKsrc_th
      have hGP_th : f1DropHasUniformGevrey S (f4Thicken (f4Thicken K_src δ δ) δ δ)
          (fun μ => f1ToDrop m (P μ)) M_P A_P :=
        ⟨hGP0.1, hGP0.2.1, fun μ hμ => ⟨hGP0.1, hGP0.2.1, fun r q hq =>
          (hGP0.2.2 μ hμ).2.2 r q (by
            have := hThick_add K_src δ δ hq; rwa [add_halves] at this)⟩⟩
      have hGP_W := (hBds.1.2 E S U_src (f4Thicken K_src δ δ)
        (fun μ => f1ToDrop m (P μ)) δ δ M_P A_P hFlow.2.2.1 hδ_pos hδ_pos hKsrc_2δ
        (fun μ hμ r q hq => ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hS_sub hμ, hq⟩).comp
          (f := fun z : F1PhasePt => (μ, z)) (analyticAt_const.prod analyticAt_id)) hGP_th).2
      -- Joint analyticity of NormalToWeyl B and P for `hBds.2.2.2.2.1` (Clause 5):
      have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun x : ℂ × E × F1PhasePt => f1NormalToWeyl (f1ToDrop 1 (B x.1 x.2.1)) l x.2.2.1 x.2.2.2)
          (D_t ×ˢ Ω_μ ×ˢ U_big) := fun l x hx => by
        unfold f1NormalToWeyl f1DropWeylConv f1MultiSum f1ToDrop f1Piece
        refine Finset.analyticAt_fun_sum _ fun j _ =>
          Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => analyticAt_const.mul ?_
        exact s6Comp_ana (f := fun y : ℂ × E × F1PhasePt => ((y.1, y.2.1), y.2.2))
          ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd))
          (s6JointIterP_analyticOnNhd _ (hFlow.1.1.prod hFlow.2.1) hFlow.2.2.2.2.2.2.1
            (s6JointIterY_analyticOnNhd _ (hFlow.1.1.prod hFlow.2.1) hFlow.2.2.2.2.2.2.1 (hB.1.2.2.2.2 j).1)
            ((x.1, x.2.1), x.2.2) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
      have hPW_ana : ∀ r : ℕ, AnalyticOnNhd ℂ
          (fun x : E × F1PhasePt => f1NormalToWeyl (f1ToDrop m (P x.1)) r x.2.1 x.2.2) (Ω_μ ×ˢ U_src) := fun r x hx => by
        unfold f1NormalToWeyl f1DropWeylConv f1MultiSum f1ToDrop f1Piece
        refine Finset.analyticAt_fun_sum _ fun j _ =>
          Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => analyticAt_const.mul ?_
        exact s6JointIterP_analyticOnNhd _ hFlow.2.1 hFlow.2.2.1
          (s6JointIterY_analyticOnNhd _ hFlow.2.1 hFlow.2.2.1 (hP.1.2.2.2.2 j).1) x hx
      -- Clause 5 (`hBds.2.2.2.2.1`) gives Weyl Gevrey-1 bound on `K_src`, hence on `K'` for `f4WeylTransport`:
      have hC5 := hBds.2.2.2.2.1 E D_t S_t T Ω_μ S U_src ∅ U_big K_src K_big H Φ Ψ
        (fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ)))
        (fun μ => f1NormalToWeyl (f1ToDrop m (P μ)))
        δ ρ ρ M_Φ M_B (A_B + 3 / (2 * ρ * ρ)) M_P (A_P + 3 / (2 * δ * δ))
        hFlow hBuf hBW_ana hPW_ana hGB_W hGP_W
      set C_1 : ℝ := max 1 ((A_B + 3 / (2 * ρ * ρ)) + 72 * max 1 (6 * M_Φ) / (ρ * ρ))
      set D_c : ℝ := C_1 * max 1 (Real.exp 1 / δ)
      set A_out : ℝ := f4FlowOutputBase (A_P + 3 / (2 * δ * δ)) D_c M_B T
      have hAout_pos : 0 < A_out := by
        unfold A_out f4FlowOutputBase
        have hC1_pos : 0 < C_1 := lt_of_lt_of_le one_pos (le_max_left 1 _)
        have hDc_pos : 0 < D_c := mul_pos hC1_pos (lt_of_lt_of_le one_pos (le_max_left 1 _))
        have hAP_pos : 0 < A_P + 3 / (2 * δ * δ) := add_pos hGP0.2.1 (by positivity)
        have hMB_nn : 0 ≤ M_B := hGB0.1
        positivity
      have hQW_gev : f1DropHasUniformGevrey S_p (f4Thicken K rW rW)
          (fun x : ℂ × E => f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ x.2)))
            (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) (f1NormalToWeyl (f1ToDrop m (P x.2))) x.1)
          M_P A_out := by
        refine ⟨hGP0.1, hAout_pos, fun x hx => ⟨hGP0.1, hAout_pos, fun r w hw => ?_⟩⟩
        have hxt : x.1 ∈ S_t := ⟨(1, x.1), ⟨⟨zero_le_one, le_rfl⟩, ⟨x, hx, rfl⟩⟩, by simp⟩
        have hxμ : x.2 ∈ S := ⟨x, hx, rfl⟩
        have hΦw : Φ x.1 x.2 w ∈ K_src := ⟨(x, w), ⟨hx, hw⟩, rfl⟩
        have h0 := hC5 x.1 hxt x.2 hxμ (Φ x.1 x.2 w) hΦw r
        dsimp only [f4WeylTransport]; linarith
      have hV_ana := s6WeylInteract_analytic hOsg hInt hFlow
        (B := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ)))
        (P := fun μ => f1NormalToWeyl (f1ToDrop m (P μ))) hBW_ana hPW_ana
      have hQW_ana : ∀ x ∈ S_p, ∀ r : ℕ, AnalyticOnNhd ℂ
          (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ x.2)))
            (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) (f1NormalToWeyl (f1ToDrop m (P x.2))) x.1) r) W_tgt :=
        fun x hx r w hw =>
          (hV_ana r (x.1, x.2, Φ x.1 x.2 w) ⟨(hSp_sub hx).1, (hSp_sub hx).2, hMap x hx w hw⟩).comp
            (f := fun z : F1PhasePt => (x.1, x.2, Φ x.1 x.2 z))
            (analyticAt_const.prod (analyticAt_const.prod
              ((hΦ_ana (x.1, x.2, w) ⟨(hSp_sub hx).1, (hSp_sub hx).2, hWtgt_big hw⟩).comp
                (f := fun z : F1PhasePt => (x.1, x.2, z)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))))
      -- Weyl-to-Normal via `hBds.1.2`:
      have hN_gev := (hBds.1.2 (ℂ × E) S_p W_tgt K _ rW rW M_P A_out hWtgt hrW hrW hK'_sub hQW_ana hQW_gev).1
      refine ⟨M_P, A_out + 3 / (2 * rW * rW), hN_gev.1, hN_gev.2.1, fun x hx => ⟨hN_gev.1, hN_gev.2.1, fun r q hq => ?_⟩⟩
      have hEq : f1ToDrop m (Q m x.2 (P x.2) x.1) r q.1 q.2 =
          f1WeylToNormal (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ x.2)))
            (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) (f1NormalToWeyl (f1ToDrop m (P x.2))) x.1) r q.1 q.2 := by
        unfold f1ToDrop Q f4NormalTransportZ f1OfDrop f4NormalTransportDrop
        rw [ite_eq_left (by omega : m - (r : ℤ) ≤ m), show (m - (m - (r : ℤ))).toNat = r by omega]; rfl
      dsimp only; rw [hEq]; exact (hN_gev.2.2 x hx).2.2 r q hq
    · exact ⟨0, 1, le_rfl, one_pos, fun x hx => ⟨le_rfl, one_pos, fun r q hq => absurd ⟨(x, q), ⟨hx, hq⟩⟩ hne⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Endpoint analytic family preservation along `(τ, g) : Ω' → D_t ×ˢ Ω_μ`:
    intro E' _ _ m Ω' τ g W_tgt P hΩ' hτ_ana hg_ana hMap_p hWtgt hWtgt_c hWtgt_big hMap hP
    obtain ⟨_, hQ_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 hP.1
    refine ⟨⟨hΩ', hWtgt, hWtgt_c, fun y _ d hd _ _ => by dsimp only [Q, f4NormalTransportZ, f1OfDrop]; rw [ite_eq_right (by omega)],
      fun r => ⟨fun y hy => ?_, fun y hy q hq c hc => ?_⟩⟩, fun S' K hS' hS'_sub hK hKW => ?_⟩
    · exact (hQ_rel (m - (r : ℤ)) (τ y.1, g y.1, y.2)
        ⟨(hMap_p y.1 hy.1).1, (hMap_p y.1 hy.1).2, hWtgt_big hy.2, hMap y.1 hy.1 y.2 hy.2⟩).comp
        (f := fun z : E' × F1PhasePt => (τ z.1, g z.1, z.2))
        (((hτ_ana y.1 hy.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt y)).prod
          (((hg_ana y.1 hy.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt y)).prod
            ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt y)))
    · exact hHom_pt m (τ y) (g y) (P (g y)) q r c (hMap_p y hy).1 (hMap_p y hy).2 (hWtgt_big hq) (hMap y hy q hq) hc
        (s6Family_eval hP (hMap_p y hy).2)
    · have hcont : ContinuousOn (fun y : E' => (τ y, g y)) S' := fun y hy =>
        ((hτ_ana y (hS'_sub hy)).continuousAt.prodMk (hg_ana y (hS'_sub hy)).continuousAt).continuousWithinAt
      set S_p : Set (ℂ × E) := (fun y => (τ y, g y)) '' S'
      obtain ⟨M, A, hG⟩ := hGev_compact m S_p W_tgt K P (hS'.image_of_continuousOn hcont)
        (by rintro _ ⟨y, hy, rfl⟩; exact hMap_p y (hS'_sub hy)) hWtgt hWtgt_big hK hKW
        (by rintro _ ⟨y, hy, rfl⟩ w hw; exact hMap y (hS'_sub hy) w hw) hP
      exact ⟨M, A, hG.1, hG.2.1, fun y hy => hG.2.2 (τ y, g y) ⟨y, hy, rfl⟩⟩
  · -- (a') Fixed-parameter endpoint analyticity on `W_tgt`:
    intro m t0 μ0 W_tgt P ht0 hμ0 hWtgt hWtgt_c hWtgt_big hMap hP
    have hP_fam : f4FamilyIsAnalytic m Ω_μ U_src (fun _ => P) := s6Family_const hFlow.2.1 hP
    obtain ⟨_, hQ_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 hP_fam.1
    refine ⟨fun d hd _ _ => by unfold Q f4NormalTransportZ f1OfDrop; rw [ite_eq_right (by omega)],
      hWtgt, hWtgt_c, fun r => ⟨fun q hq => ?_, fun q hq c hc => ?_⟩, fun K hK hKW => ?_⟩
    · have hEq : f1Piece (f1ToDrop m (Q m μ0 P t0)) r = fun z => Q m μ0 P t0 (m - (r : ℤ)) z.1 z.2 := rfl
      rw [hEq]
      exact (hQ_rel (m - (r : ℤ)) (t0, μ0, q) ⟨ht0, hμ0, hWtgt_big hq, hMap q hq⟩).comp
        (f := fun z : F1PhasePt => (t0, μ0, z)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    · exact hHom_pt m t0 μ0 P q r c ht0 hμ0 (hWtgt_big hq) (hMap q hq) hc hP
    · obtain ⟨M, A, hG⟩ := hGev_compact m {(t0, μ0)} W_tgt K (fun _ => P)
        isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht0, hμ0⟩) hWtgt hWtgt_big hK hKW
        (fun x hx w hw => by rw [Set.mem_singleton_iff.mp hx]; exact hMap w hw) hP_fam
      exact ⟨M, A, hG.2.2 (t0, μ0) rfl⟩
  · -- (b) All 7 pointwise laws at `(t0, μ0, q0)` with `w0 := Φ t0 μ0 q0 ∈ U_src` via `s6Star_eq_zero_of_eventually`:
    intro t0 μ0 q0 ht0 hμ0 hq0 hw0
    set w0 : F1PhasePt := Φ t0 μ0 q0
    have hq0_eq : Ψ t0 μ0 w0 = q0 := hLeftInv t0 ht0 μ0 hμ0 q0 hq0 hw0
    obtain ⟨ρ, W0, hρ, hball_sub, hW0_o, hW0_c, hw0_W0, _, _, hFlow0, hB0⟩ := hLocalF4 μ0 hμ0 w0 hw0
    have hF4_0 := hOps Unit (Metric.ball (0 : ℂ) ρ) Set.univ U_src W0 U_big
      (fun t _ => H t μ0) (fun t _ => Φ t μ0) (fun t _ => Ψ t μ0) (fun t _ => B t μ0)
      hFlow0 hB0 (fun t ht _ _ q hq => hBpr t (hball_sub ht) μ0 hμ0 q hq)
    have hNear0 : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t ∈ Metric.ball (0 : ℂ) ρ ∧ Ψ t μ0 w0 ∈ W0 := by
      have hΨ0 : ContinuousAt (fun τ => Ψ τ μ0 w0) 0 :=
        (s6Comp_ana (f := fun τ : ℂ => (τ, μ0, w0))
          (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
          (hΨ_ana (0, μ0, w0) ⟨hFlow.1.2.1, hμ0, hw0⟩)).continuousAt
      exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
        (hΨ0.preimage_mem_nhds (hW0_o.mem_nhds (by rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 w0 hw0]; exact hw0_W0)))
    let Ω_s : Set (ℂ × F1PhasePt) := {x | x.1 ∈ D_t ∧ x.2 ∈ U_big ∧ Φ x.1 μ0 x.2 ∈ U_src}
    have hΩs_open : IsOpen Ω_s := by
      have h1 : IsOpen ((D_t ×ˢ U_big) ∩ (fun x : ℂ × F1PhasePt => Φ x.1 μ0 x.2) ⁻¹' U_src) :=
        ((hΦ_ana.continuousOn.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
          fun x hx => ⟨hx.1, hμ0, hx.2⟩)).isOpen_inter_preimage (hFlow.1.1.prod hFlow.2.2.2.2.2.2.1) hFlow.2.2.1
      simpa [Ω_s, Set.inter_def, Set.mem_prod, and_assoc] using h1
    have hQ_slice : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
        ∀ d : ℤ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Q m μ0 P x.1 d x.2.1 x.2.2) Ω_s := by
      intro m P hP d x hx
      obtain ⟨_, hQ_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 (s6Family_const hFlow.2.1 hP).1
      exact s6Comp_ana (f := fun y : ℂ × F1PhasePt => (y.1, μ0, y.2))
        (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
        (hQ_rel d (x.1, μ0, x.2) ⟨hx.1, hμ0, hx.2.1, hx.2.2⟩)
    have hΨ_mem_s : ∀ t ∈ D_t, (t, Ψ t μ0 w0) ∈ Ω_s := fun t ht =>
      ⟨ht, (hΨ_src t ht μ0 hμ0 w0 hw0).1, by rw [(hΨ_src t ht μ0 hμ0 w0 hw0).2]; exact hw0⟩
    have hΨ_ana_t : ∀ t ∈ D_t, AnalyticAt ℂ (fun τ => Ψ τ μ0 w0) t := fun t ht =>
      s6Comp_ana (f := fun τ : ℂ => (τ, μ0, w0))
        (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
        (hΨ_ana (t, μ0, w0) ⟨ht, hμ0, hw0⟩)
    -- Local analyticity of `t ↦ Q m μ0 P t d (Ψ t μ0 w0)` along `D_t`:
    have hQ_path : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
        ∀ d : ℤ, AnalyticOnNhd ℂ (fun t => Q m μ0 P t d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t :=
      fun m P hP d t ht => s6Comp_ana (f := fun τ : ℂ => (τ, Ψ τ μ0 w0))
        (analyticAt_id.prod (hΨ_ana_t t ht)) (hQ_slice m P hP d (t, Ψ t μ0 w0) (hΨ_mem_s t ht))
    -- Local analyticity of `t ↦ f1ZProd m n (F t) (G t) d (Ψ t μ0 w0)` whenever `F, G` are analytic on `Ω_s`:
    have hProd_path : ∀ (m n : ℤ) (F G : ℂ → F1ZSym),
        (∀ d : ℤ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => F x.1 d x.2.1 x.2.2) Ω_s) →
        (∀ d : ℤ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => G x.1 d x.2.1 x.2.2) Ω_s) →
        ∀ d : ℤ, AnalyticOnNhd ℂ (fun t => f1ZProd m n (F t) (G t) d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t := by
      intro m n F G hF hG d t1 ht1
      unfold f1ZProd f1OfDrop
      by_cases hdm : d ≤ m + n
      · simp only [hdm, ↓reduceIte]; unfold f1DropProd f1MultiSum f1ToDrop f1Piece
        obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hΩs_open (t1, Ψ t1 μ0 w0) (hΨ_mem_s t1 ht1)
        set Bt := Metric.ball t1 r0; set Bq := Metric.ball (Ψ t1 μ0 w0) r0
        have hsub : Bt ×ˢ Bq ⊆ Ω_s := fun y hy =>
          hball (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy.1) (Metric.mem_ball.mp hy.2)))
        refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
          Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
        set α : Fin 3 → ℕ := ![a0, a2, (m + n - d).toNat - a1 - b1 - a0 - a2]
        have h1 := s6Comp_ana (f := fun t : ℂ => (t, Ψ t μ0 w0)) (analyticAt_id.prod (hΨ_ana_t t1 ht1))
          (s6JointIterP_analyticOnNhd α Metric.isOpen_ball Metric.isOpen_ball
            (fun y hy => hF (m - (a1 : ℤ)) y (hsub hy)) (t1, Ψ t1 μ0 w0) ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩)
        have h2 := s6Comp_ana (f := fun t : ℂ => (t, Ψ t μ0 w0)) (analyticAt_id.prod (hΨ_ana_t t1 ht1))
          (s6JointIterY_analyticOnNhd α Metric.isOpen_ball Metric.isOpen_ball
            (fun y hy => hG (n - (b1 : ℤ)) y (hsub hy)) (t1, Ψ t1 μ0 w0) ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩)
        exact (analyticAt_const.mul h1).mul h2
      · simp only [hdm, ↓reduceIte]; exact analyticAt_const
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (b1) Filtration consistency:
      intro m m' P hmm' hP d
      have hP' : f1ZIsAnalytic m' U_src P := by
        -- Lift `P` from order `m` to `m' ≥ m`:
        set shift : ℕ := (m' - m).toNat
        refine ⟨fun e he q hq => hP.1 e (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
        · by_cases hrs : r < shift
          · have heq : f1Piece (f1ToDrop m' P) r = fun q => P (m' - (r : ℤ)) q.1 q.2 := rfl
            have hz : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => 0) U_src := fun q hq => hP.1 _ (by omega) q hq
            exact ⟨fun q hq => (analyticAt_const (v := (0 : ℂ)) (x := q)).congr (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz' => (hz hz').symm),
              fun q hq c hc => by rw [hz (hP.2.2.1 q hq c hc), hz hq, mul_zero]⟩
          · have hEq : m' - (r : ℤ) = m - ((r - shift : ℕ) : ℤ) := by omega
            have hEqf : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - shift) := by
              ext q; unfold f1Piece f1ToDrop; rw [hEq]
            rw [hEqf, hEq]; exact hP.2.2.2.1 (r - shift)
        · obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
          have hM_nn : 0 ≤ M := hG.1
          have hA_nn : 0 ≤ max (1 : ℝ) A := le_trans zero_le_one (le_max_left 1 A)
          refine ⟨M, max 1 A, hM_nn, lt_of_lt_of_le one_pos (le_max_left 1 A), fun r q hq => ?_⟩
          by_cases hrs : r < shift
          · change ‖P (m' - (r : ℤ)) q.1 q.2‖ ≤ _; rw [hP.1 _ (by omega) q (hKU hq), norm_zero]; positivity
          · change ‖P (m' - (r : ℤ)) q.1 q.2‖ ≤ _
            rw [show m' - (r : ℤ) = m - ((r - shift : ℕ) : ℤ) by omega]
            have h1 := hG.2.2 (r - shift) q hq
            have hA : A ^ (r - shift) ≤ (max 1 A) ^ r :=
              (pow_le_pow_left₀ hG.2.1.le (le_max_right 1 A) _).trans
                (pow_le_pow_right₀ (le_max_left 1 A) (Nat.sub_le r shift))
            have hfac : ((r - shift).factorial : ℝ) ≤ (r.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (Nat.sub_le r shift)
            calc ‖P (m - ((r - shift : ℕ) : ℤ)) q.1 q.2‖
                ≤ M * A ^ (r - shift) * ((r - shift).factorial : ℝ) := h1
              _ ≤ M * (max 1 A) ^ r * (r.factorial : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hA hG.1) hfac (by positivity) (by positivity)
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hQ_path m' P hP' d t ht).sub (hQ_path m P hP d t ht))
        (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr (hF4_0.2.2.1 m m' t () P ht trivial hmm' hP d (Ψ t μ0 w0) hΨW))
        t0 ht0
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b2) Unitality:
      intro d
      have hOne : f1ZIsAnalytic 0 U_src f1ZOne :=
        ⟨fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega)],
         hFlow.2.2.1, hFlow.2.2.2.1,
         fun r => by
           have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
             ext q; unfold f1Piece f1ToDrop f1ZOne f1OfDrop f1DropOne
             rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
           rw [hEq]
           refine ⟨fun _ _ => analyticAt_const, fun q _ c hc => ?_⟩
           split_ifs with hr
           · subst hr; simp
           · simp,
         fun K _ _ => ⟨1, 1, zero_le_one, one_pos, fun r q _ => by
           unfold f1ToDrop f1ZOne f1OfDrop f1DropOne
           rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
           split_ifs <;> simp [Nat.one_le_iff_ne_zero, Nat.factorial_ne_zero]⟩⟩
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hQ_path 0 f1ZOne hOne d t ht).sub (by
          have hEq : (fun τ => f1ZOne d (Ψ τ μ0 w0).1 (Ψ τ μ0 w0).2) = fun _ => f1ZOne d q0.1 q0.2 := by
            ext τ; unfold f1ZOne f1OfDrop f1DropOne; rfl
          rw [hEq]; exact analyticAt_const))
        (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr (hF4_0.2.2.2.1 t () ht trivial d (Ψ t μ0 w0) hΨW))
        t0 ht0
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b3) Linearity (add & smul):
      intro m c P1 P2 hP1 hP2
      have hAdd : f1ZIsAnalytic m U_src (f1ZAdd P1 P2) :=
        s6Family_eval (s6Family_add (s6Family_const hFlow.2.1 hP1) (s6Family_const hFlow.2.1 hP2)) hμ0
      have hSmul : f1ZIsAnalytic m U_src (f1ZSmul c P1) :=
        s6Family_eval (s6Family_smul c (s6Family_const hFlow.2.1 hP1)) hμ0
      refine ⟨fun d => ?_, fun d => ?_⟩
      · have hres := s6Star_eq_zero_of_eventually hFlow.1
          (fun t ht => (hQ_path m (f1ZAdd P1 P2) hAdd d t ht).sub
            ((hQ_path m P1 hP1 d t ht).add (hQ_path m P2 hP2 d t ht)))
          (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr ((hF4_0.2.2.2.2.1 m t () c P1 P2 ht trivial hP1 hP2).1 d (Ψ t μ0 w0) hΨW))
          t0 ht0
        dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
      · have hres := s6Star_eq_zero_of_eventually hFlow.1
          (fun t ht => (hQ_path m (f1ZSmul c P1) hSmul d t ht).sub
            (analyticAt_const.mul (hQ_path m P1 hP1 d t ht)))
          (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr ((hF4_0.2.2.2.2.1 m t () c P1 P2 ht trivial hP1 hP2).2 d (Ψ t μ0 w0) hΨW))
          t0 ht0
        dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b4) Multiplicativity:
      intro m n P1 P2 hP1 hP2 d
      -- Note: `f1ZProd m n P1 P2` is analytic on `U_src`? Wait: we only know `hP1, hP2`!
      -- Wait: `s6TubeTransport_endpoint` doesn't take `hF1`! Check if `Q (m+n)` needs `f1ZIsAnalytic (m+n) U_src (f1ZProd m n P1 P2)`:
      -- `s6NormalTransportZ_rel_analytic` ONLY needs `f4FamilyIsFormalAnalytic (m+n) Ω_μ U_src (fun _ => f1ZProd m n P1 P2)`!
      have hProd_fa : f4FamilyIsFormalAnalytic (m + n) Ω_μ U_src (fun _ => f1ZProd m n P1 P2) := by
        refine ⟨hFlow.2.1, hFlow.2.2.1, hFlow.2.2.2.1,
          fun _ _ e he _ _ => by unfold f1ZProd f1OfDrop; dsimp only; rw [ite_eq_right (by omega)], fun r => ⟨fun x hx => ?_, fun _ _ q hq lam hlam => ?_⟩⟩
        · unfold f1ZProd f1OfDrop; simp only [show m + n - (r : ℤ) ≤ m + n by omega, ↓reduceIte,
            show (m + n - (m + n - (r : ℤ))).toNat = r by omega]
          unfold f1DropProd f1MultiSum f1ToDrop f1Piece
          refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
            Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
          set α : Fin 3 → ℕ := ![a0, a2, r - a1 - b1 - a0 - a2]
          have h1 := s6JointIterP_analyticOnNhd α hFlow.2.1 hFlow.2.2.1
            (fun y hy => ((hP1.2.2.2.1 a1).1 y.2 hy.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt y)) x hx
          have h2 := s6JointIterY_analyticOnNhd α hFlow.2.1 hFlow.2.2.1
            (fun y hy => ((hP2.2.2.2.1 b1).1 y.2 hy.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt y)) x hx
          exact (analyticAt_const.mul h1).mul h2
        · -- Homogeneity of `f1ZProd m n P1 P2 (m + n - r)` follows from `hF4_0`? No, prove directly via scaling `M`!
          have hHom_Y : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ f U_src → f1IsHomog d0 U_src f → f1IsHomog d0 U_src (f1IterY α f) := by
            intro α d0 f hf hfh
            have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog d1 U_src (s6DirD (s6DirY s0) g) := fun s0 d1 g hg hgh z hz c hc => by
              let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
              have hcomp := (hg (M z) (by simpa [M] using hFlow.2.2.2.1 z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
              have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (hFlow.2.2.1.mem_nhds hz) fun w hw => hgh w hw c hc)
              simpa [M, s6DirD, s6DirY] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirY s0)) (hcomp.unique h2)
            have hDY_it : ∀ (s0 : Fin 3) (k : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog d1 U_src ((s6DirD (s6DirY s0))^[k] g) := fun s0 k => by
              induction k with
              | zero => intro _ _ _ h; exact h
              | succ k ihk => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihk d1 _ (fun z hz =>
                  ((ContinuousLinearMap.apply ℂ ℂ (s6DirY s0)).analyticAt _).comp (hg z hz).fderiv) (hDY s0 d1 g hg hgh)
            have hA : ∀ (s0 : Fin 3) (k : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → AnalyticOnNhd ℂ ((s6DirD (s6DirY s0))^[k] g) U_src :=
              fun s0 k => by
                induction k with
                | zero => intro _ h; exact h
                | succ k ihk => intro g hg; rw [Function.iterate_succ_apply]; exact ihk _ fun z hz =>
                    ((ContinuousLinearMap.apply ℂ ℂ (s6DirY s0)).analyticAt _).comp (hg z hz).fderiv
            exact hDY_it 2 (α 2) d0 _ (hA 1 (α 1) _ (hA 0 (α 0) _ hf))
              (hDY_it 1 (α 1) d0 _ (hA 0 (α 0) _ hf) (hDY_it 0 (α 0) d0 f hf hfh))
          have hHom_P : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ f U_src → f1IsHomog d0 U_src f →
              f1IsHomog (d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) U_src (f1IterP α f) := by
            intro α d0 f hf hfh
            have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog (d1 - 1) U_src (s6DirD (s6DirP s0) g) := fun s0 d1 g hg hgh z hz c hc => by
              let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
              have hcomp := (hg (M z) (by simpa [M] using hFlow.2.2.2.1 z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
              have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (hFlow.2.2.1.mem_nhds hz) fun w hw => hgh w hw c hc)
              have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirP s0)) (hcomp.unique h2)
              have hMv : M (s6DirP s0) = c • s6DirP s0 := by ext i <;> simp [M, s6DirP]
              simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
              rw [show c ^ d1 = c * c ^ (d1 - 1) by rw [zpow_sub_one₀ hc]; field_simp [hc], mul_assoc] at hv
              exact mul_left_cancel₀ hc (by simpa [s6DirD, M] using hv)
            have hA : ∀ (s0 : Fin 3) (k : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → AnalyticOnNhd ℂ ((s6DirD (s6DirP s0))^[k] g) U_src :=
              fun s0 k => by
                induction k with
                | zero => intro _ h; exact h
                | succ k ihk => intro g hg; rw [Function.iterate_succ_apply]; exact ihk _ fun z hz =>
                    ((ContinuousLinearMap.apply ℂ ℂ (s6DirP s0)).analyticAt _).comp (hg z hz).fderiv
            have hDP_it : ∀ (s0 : Fin 3) (k : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog (d1 - (k : ℤ)) U_src ((s6DirD (s6DirP s0))^[k] g) := fun s0 k => by
              induction k with
              | zero => intro _ _ _ h; simpa using h
              | succ k ihk =>
                intro d1 g hg hgh; rw [Function.iterate_succ_apply]
                have h := ihk (d1 - 1) _ (hA s0 1 g hg) (hDP s0 d1 g hg hgh)
                simpa only [Function.iterate_one, show d1 - 1 - (k : ℤ) = d1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring] using h
            have hres := hDP_it 2 (α 2) (d0 - (α 0 : ℤ) - (α 1 : ℤ)) _
              (hA 1 (α 1) _ (hA 0 (α 0) _ hf))
              (hDP_it 1 (α 1) (d0 - (α 0 : ℤ)) _ (hA 0 (α 0) _ hf) (hDP_it 0 (α 0) d0 f hf hfh))
            unfold f1IterP; simp only [s6DP_eq]
            simpa only [show d0 - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ) by push_cast; ring] using hres
          unfold f1ZPiece f1ZProd f1OfDrop; simp only [show m + n - (r : ℤ) ≤ m + n by omega, ↓reduceIte,
            show (m + n - (m + n - (r : ℤ))).toNat = r by omega]
          unfold f1DropProd f1MultiSum
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 hb1 => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 ha2 => ?_
          have ha1' := Finset.mem_range.mp ha1; have hb1' := Finset.mem_range.mp hb1
          have ha0' := Finset.mem_range.mp ha0; have ha2' := Finset.mem_range.mp ha2
          set α : Fin 3 → ℕ := ![a0, a2, r - a1 - b1 - a0 - a2]
          have h1 := hHom_P α (m - (a1 : ℤ)) _ (hP1.2.2.2.1 a1).1 (hP1.2.2.2.1 a1).2 q hq lam hlam
          have h2 := hHom_Y α (n - (b1 : ℤ)) _ (hP2.2.2.2.1 b1).1 (hP2.2.2.2.1 b1).2 q hq lam hlam
          dsimp only; rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
            show (q.1, q.2) = q from rfl, h1, h2]
          have hexp : lam ^ (m - (a1 : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * lam ^ (n - (b1 : ℤ)) = lam ^ (m + n - (r : ℤ)) := by
            rw [← zpow_add₀ hlam]; congr 1
            simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          calc _ = ((f1MultiFact α : ℂ))⁻¹ * (lam ^ (m - (a1 : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * lam ^ (n - (b1 : ℤ))) *
                f1IterP α (f1Piece (f1ToDrop m P1) a1) q * f1IterY α (f1Piece (f1ToDrop n P2) b1) q := by ring
            _ = _ := by rw [hexp]; ring
      obtain ⟨_, hQ_prod_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 hProd_fa
      have hLHS_ana : AnalyticOnNhd ℂ (fun t => Q (m + n) μ0 (f1ZProd m n P1 P2) t d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t :=
        fun t ht => s6Comp_ana (f := fun τ : ℂ => (τ, μ0, Ψ τ μ0 w0))
          (analyticAt_id.prod (analyticAt_const.prod (hΨ_ana_t t ht)))
          (hQ_prod_rel d (t, μ0, Ψ t μ0 w0) ⟨ht, hμ0, (hΨ_mem_s t ht).2.1, (hΨ_mem_s t ht).2.2⟩)
      have hRHS_ana : AnalyticOnNhd ℂ (fun t => f1ZProd m n (Q m μ0 P1 t) (Q n μ0 P2 t) d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t :=
        hProd_path m n (fun t => Q m μ0 P1 t) (fun t => Q n μ0 P2 t) (hQ_slice m P1 hP1) (hQ_slice n P2 hP2) d
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hLHS_ana t ht).sub (hRHS_ana t ht))
        (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr (hF4_0.2.2.2.2.2.1 m n t () P1 P2 ht trivial hP1 hP2 d (Ψ t μ0 w0) hΨW))
        t0 ht0
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b5) Adjoint preservation:
      intro m P hP hBskew d
      have hAdj_fa : f4FamilyIsFormalAnalytic m Ω_μ U_src (fun _ => f1ZAdjoint m P) := by
        let Lneg : E × F1PhasePt →L[ℂ] E × F1PhasePt :=
          (ContinuousLinearMap.fst ℂ E F1PhasePt).prod
            (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
              (ContinuousLinearMap.snd ℂ E F1PhasePt))
        refine ⟨hFlow.2.1, hFlow.2.2.1, hFlow.2.2.2.1,
          fun _ _ e he _ _ => by unfold f1ZAdjoint f1OfDrop; dsimp only; rw [ite_eq_right (by omega)],
          fun r => ⟨fun x hx => ?_, fun _ _ q hq lam hlam => ?_⟩⟩
        · unfold f1ZAdjoint f1OfDrop; simp only [show m - (r : ℤ) ≤ m by omega, ↓reduceIte,
            show (m - (m - (r : ℤ))).toNat = r by omega]
          unfold f1DropAdjoint f1MultiSum f1ToDrop f1Piece
          refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
            Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          have hFneg : AnalyticOnNhd ℂ (fun y : E × F1PhasePt => f1NegMom (f1Piece (f1ToDrop m P) b) y.2) (Ω_μ ×ˢ U_src) :=
            fun y hy => s6Comp_ana (f := fun z : E × F1PhasePt => (z.2.1, -z.2.2))
              (((ContinuousLinearMap.snd ℂ E F1PhasePt).comp Lneg).analyticAt y)
              ((hP.2.2.2.1 b).1 (y.2.1, -y.2.2) (by simpa using hFlow.2.2.2.1 y.2 hy.2 (-1) (by norm_num)))
          exact analyticAt_const.mul (s6JointIterP_analyticOnNhd ![a0, a1, r - b - a0 - a1] hFlow.2.1 hFlow.2.2.1
            (s6JointIterY_analyticOnNhd ![a0, a1, r - b - a0 - a1] hFlow.2.1 hFlow.2.2.1 hFneg) x hx)
        · -- Homogeneity of `f1ZAdjoint m P (m - r)`:
          have hHom_Y : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ f U_src → f1IsHomog d0 U_src f → f1IsHomog d0 U_src (f1IterY α f) := by
            intro α d0 f hf hfh
            have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog d1 U_src (s6DirD (s6DirY s0) g) := fun s0 d1 g hg hgh z hz c hc => by
              let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
              have hcomp := (hg (M z) (by simpa [M] using hFlow.2.2.2.1 z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
              have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (hFlow.2.2.1.mem_nhds hz) fun w hw => hgh w hw c hc)
              simpa [M, s6DirD, s6DirY] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirY s0)) (hcomp.unique h2)
            have hA : ∀ (s0 : Fin 3) (k : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → AnalyticOnNhd ℂ ((s6DirD (s6DirY s0))^[k] g) U_src :=
              fun s0 k => by
                induction k with
                | zero => intro _ h; exact h
                | succ k ihk => intro g hg; rw [Function.iterate_succ_apply]; exact ihk _ fun z hz =>
                    ((ContinuousLinearMap.apply ℂ ℂ (s6DirY s0)).analyticAt _).comp (hg z hz).fderiv
            have hDY_it : ∀ (s0 : Fin 3) (k : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog d1 U_src ((s6DirD (s6DirY s0))^[k] g) := fun s0 k => by
              induction k with
              | zero => intro _ _ _ h; exact h
              | succ k ihk => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihk d1 _ (hA s0 1 g hg) (hDY s0 d1 g hg hgh)
            exact hDY_it 2 (α 2) d0 _ (hA 1 (α 1) _ (hA 0 (α 0) _ hf))
              (hDY_it 1 (α 1) d0 _ (hA 0 (α 0) _ hf) (hDY_it 0 (α 0) d0 f hf hfh))
          have hHom_P : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ f U_src → f1IsHomog d0 U_src f →
              f1IsHomog (d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) U_src (f1IterP α f) := by
            intro α d0 f hf hfh
            have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog (d1 - 1) U_src (s6DirD (s6DirP s0) g) := fun s0 d1 g hg hgh z hz c hc => by
              let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
              have hcomp := (hg (M z) (by simpa [M] using hFlow.2.2.2.1 z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
              have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (hFlow.2.2.1.mem_nhds hz) fun w hw => hgh w hw c hc)
              have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirP s0)) (hcomp.unique h2)
              have hMv : M (s6DirP s0) = c • s6DirP s0 := by ext i <;> simp [M, s6DirP]
              simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
              rw [show c ^ d1 = c * c ^ (d1 - 1) by rw [zpow_sub_one₀ hc]; field_simp [hc], mul_assoc] at hv
              exact mul_left_cancel₀ hc (by simpa [s6DirD, M] using hv)
            have hA : ∀ (s0 : Fin 3) (k : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → AnalyticOnNhd ℂ ((s6DirD (s6DirP s0))^[k] g) U_src :=
              fun s0 k => by
                induction k with
                | zero => intro _ h; exact h
                | succ k ihk => intro g hg; rw [Function.iterate_succ_apply]; exact ihk _ fun z hz =>
                    ((ContinuousLinearMap.apply ℂ ℂ (s6DirP s0)).analyticAt _).comp (hg z hz).fderiv
            have hDP_it : ∀ (s0 : Fin 3) (k : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U_src → f1IsHomog d1 U_src g →
                f1IsHomog (d1 - (k : ℤ)) U_src ((s6DirD (s6DirP s0))^[k] g) := fun s0 k => by
              induction k with
              | zero => intro _ _ _ h; simpa using h
              | succ k ihk =>
                intro d1 g hg hgh; rw [Function.iterate_succ_apply]
                have h := ihk (d1 - 1) _ (hA s0 1 g hg) (hDP s0 d1 g hg hgh)
                simpa only [Function.iterate_one, show d1 - 1 - (k : ℤ) = d1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring] using h
            have hres := hDP_it 2 (α 2) (d0 - (α 0 : ℤ) - (α 1 : ℤ)) _
              (hA 1 (α 1) _ (hA 0 (α 0) _ hf))
              (hDP_it 1 (α 1) (d0 - (α 0 : ℤ)) _ (hA 0 (α 0) _ hf) (hDP_it 0 (α 0) d0 f hf hfh))
            unfold f1IterP; simp only [s6DP_eq]
            simpa only [show d0 - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ) by push_cast; ring] using hres
          unfold f1ZPiece f1ZAdjoint f1OfDrop; simp only [show m - (r : ℤ) ≤ m by omega, ↓reduceIte,
            show (m - (m - (r : ℤ))).toNat = r by omega]
          unfold f1DropAdjoint f1MultiSum
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
          have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
          set α : Fin 3 → ℕ := ![a0, a1, r - b - a0 - a1]
          have hNeg_a : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) b)) U_src := fun z hz => by
            let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
            exact ((hP.2.2.2.1 b).1 (M z) (by simpa [M] using hFlow.2.2.2.1 z hz (-1) (by norm_num))).comp (M.analyticAt z)
          have hNeg_h : f1IsHomog (m - (b : ℤ)) U_src (f1NegMom (f1Piece (f1ToDrop m P) b)) := fun z hz c hc => by
            have h1 := (hP.2.2.2.1 b).2 (z.1, -z.2) (by simpa using hFlow.2.2.2.1 z hz (-1) (by norm_num)) c hc
            simpa [f1NegMom, smul_neg] using h1
          have hYA : AnalyticOnNhd ℂ (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) b))) U_src := fun z hz =>
            (s6JointIterY_analyticOnNhd α isOpen_univ hFlow.2.2.1 (fun y hy => (hNeg_a y.2 hy.2).comp ((ContinuousLinearMap.snd ℂ Unit F1PhasePt).analyticAt y)) ((), z) ⟨trivial, hz⟩).comp
              (f := fun v : F1PhasePt => ((), v)) (analyticAt_const.prod analyticAt_id)
          have hh := hHom_P α (m - (b : ℤ)) _ hYA (hHom_Y α (m - (b : ℤ)) _ hNeg_a hNeg_h) q hq lam hlam
          have hdeg : m - (b : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ) = m - (r : ℤ) := by
            simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          rw [hdeg] at hh; dsimp only; rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
            show (q.1, q.2) = q from rfl, hh]; ring
      obtain ⟨_, hQ_adj_rel⟩ := s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB.1 hAdj_fa
      have hLHS_ana : AnalyticOnNhd ℂ (fun t => Q m μ0 (f1ZAdjoint m P) t d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t :=
        fun t ht => s6Comp_ana (f := fun τ : ℂ => (τ, μ0, Ψ τ μ0 w0))
          (analyticAt_id.prod (analyticAt_const.prod (hΨ_ana_t t ht)))
          (hQ_adj_rel d (t, μ0, Ψ t μ0 w0) ⟨ht, hμ0, (hΨ_mem_s t ht).2.1, (hΨ_mem_s t ht).2.2⟩)
      have hRHS_ana : AnalyticOnNhd ℂ (fun t => f1ZAdjoint m (Q m μ0 P t) d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t := by
        intro t1 ht1
        unfold f1ZAdjoint f1OfDrop
        by_cases hdm : d ≤ m
        · simp only [hdm, ↓reduceIte]; unfold f1DropAdjoint f1MultiSum f1ToDrop f1Piece
          obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hΩs_open (t1, Ψ t1 μ0 w0) (hΨ_mem_s t1 ht1)
          set Bt := Metric.ball t1 r0; set Bq := Metric.ball (Ψ t1 μ0 w0) r0
          have hsub : Bt ×ˢ Bq ⊆ Ω_s := fun y hy =>
            hball (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy.1) (Metric.mem_ball.mp hy.2)))
          let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
            (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
              (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
                (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
          refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
            Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          have hFneg : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => f1NegMom (fun z => Q m μ0 P y.1 (m - (b : ℤ)) z.1 z.2) y.2) (Bt ×ˢ Bq) := by
            intro y hy
            have hys := hsub hy
            have hneg_mem : Lneg y ∈ Ω_s := by
              refine ⟨hys.1, by simpa [Lneg] using hFlow.2.2.2.2.2.2.2.1 y.2 hys.2.1 (-1) (by norm_num), ?_⟩
              have h1 := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.1 hys.1 μ0 hμ0 y.2 hys.2.1 (-1) (by norm_num)
              have hLneg : Lneg y = (y.1, (y.2.1, -y.2.2)) := rfl
              rw [hLneg]; dsimp only
              rw [show (y.2.1, -y.2.2) = (y.2.1, (-1 : ℂ) • y.2.2) by simp, h1]
              exact hFlow.2.2.2.1 _ hys.2.2 (-1) (by norm_num)
            exact s6Comp_ana (f := fun z : ℂ × F1PhasePt => (z.1, z.2.1, -z.2.2)) (Lneg.analyticAt y)
              (hQ_slice m P hP (m - (b : ℤ)) (Lneg y) hneg_mem)
          exact analyticAt_const.mul (s6Comp_ana (f := fun t : ℂ => (t, Ψ t μ0 w0)) (analyticAt_id.prod (hΨ_ana_t t1 ht1))
            (s6JointIterP_analyticOnNhd ![a0, a1, (m - d).toNat - b - a0 - a1] Metric.isOpen_ball Metric.isOpen_ball
              (s6JointIterY_analyticOnNhd ![a0, a1, (m - d).toNat - b - a0 - a1] Metric.isOpen_ball Metric.isOpen_ball hFneg)
              (t1, Ψ t1 μ0 w0) ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩))
        · simp only [hdm, ↓reduceIte]; exact analyticAt_const
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hLHS_ana t ht).sub (hRHS_ana t ht))
        (hNear0.mono fun t ⟨ht, hΨW⟩ => sub_eq_zero.mpr
          (hF4_0.2.2.2.2.2.2 m t () P ht trivial hP (fun τ hτ => hBskew τ (hball_sub hτ)) d (Ψ t μ0 w0) hΨW))
        t0 ht0
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b6) Principal symbol `f4ClassicalPullback (Φ t0 μ0) (f1Principal m P) q0`:
      intro m P hP
      have hRHS_const : ∀ t ∈ D_t, f4ClassicalPullback (Φ t μ0) (f1Principal m P) (Ψ t μ0 w0) = f1Principal m P w0 :=
        fun t ht => by unfold f4ClassicalPullback; rw [(hΨ_src t ht μ0 hμ0 w0 hw0).2]
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hQ_path m P hP m t ht).sub analyticAt_const)
        (hNear0.mono fun t ⟨ht, hΨW⟩ => by
          have h1 := (hF4_0.2.1 m (fun _ => P) (s6Family_const isOpen_univ hP)).2.2.1 t ht () trivial (Ψ t μ0 w0) hΨW
          rw [hRHS_const t (hball_sub ht)] at h1; exact sub_eq_zero.mpr h1)
        t0 ht0
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hres; rw [hq0_eq] at hres; exact sub_eq_zero.mp hres
    · -- (b7) Evolution ODE at `(t0, μ0, q0)`:
      intro m P hP d hdm
      have hDer_path : AnalyticOnNhd ℂ (fun t => deriv (fun τ => Q m μ0 P τ d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) t) D_t := by
        intro t1 ht1
        obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hΩs_open (t1, Ψ t1 μ0 w0) (hΨ_mem_s t1 ht1)
        set Bt := Metric.ball t1 r0; set Bq := Metric.ball (Ψ t1 μ0 w0) r0
        have hsub : Bt ×ˢ Bq ⊆ Ω_s := fun y hy =>
          hball (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy.1) (Metric.mem_ball.mp hy.2)))
        exact s6Comp_ana (f := fun t : ℂ => (t, Ψ t μ0 w0)) (analyticAt_id.prod (hΨ_ana_t t1 ht1))
          (s6JointDeriv_analyticOnNhd Metric.isOpen_ball Metric.isOpen_ball
            (fun y hy => hQ_slice m P hP d y (hsub hy)) (t1, Ψ t1 μ0 w0)
            ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩)
      have hB_slice : ∀ e : ℤ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => B x.1 μ0 e x.2.1 x.2.2) Ω_s := fun e x hx => by
        by_cases he : e ≤ 1
        · set l := (1 - e).toNat; have hel : e = 1 - (l : ℤ) := by omega
          rw [hel]
          exact ((hB.1.2.2.2.2 l).1 ((x.1, μ0), x.2) ⟨⟨hx.1, hμ0⟩, hx.2.1⟩).comp
            (f := fun y : ℂ × F1PhasePt => ((y.1, μ0), y.2))
            ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
        · exact (analyticAt_const (v := (0 : ℂ)) (x := x)).congr
            (Filter.eventually_of_mem (hΩs_open.mem_nhds hx) fun y hy => (hB.1.2.2.2.1 (y.1, μ0) ⟨hy.1, hμ0⟩ e (by omega) y.2 hy.2.1).symm)
      have hComm_path : AnalyticOnNhd ℂ (fun t => f1ZComm 1 m (B t μ0) (Q m μ0 P t) d (Ψ t μ0 w0).1 (Ψ t μ0 w0).2) D_t :=
        fun t ht => (hProd_path 1 m (fun τ => B τ μ0) (fun τ => Q m μ0 P τ) hB_slice (hQ_slice m P hP) d t ht).sub
          (hProd_path m 1 (fun τ => Q m μ0 P τ) (fun τ => B τ μ0) (hQ_slice m P hP) hB_slice d t ht)
      have hres := s6Star_eq_zero_of_eventually hFlow.1
        (fun t ht => (hDer_path t ht).sub (hComm_path t ht))
        (hNear0.mono fun t ⟨ht, hΨW⟩ => by
          have hd := (hF4_0.2.1 m (fun _ => P) (s6Family_const isOpen_univ hP)).2.2.2 t ht () trivial d hdm (Ψ t μ0 w0) hΨW
          exact sub_eq_zero.mpr hd.deriv)
        t0 ht0
      dsimp only [Pi.sub_apply] at hres; rw [hq0_eq] at hres
      have hDiff : DifferentiableAt ℂ (fun τ => Q m μ0 P τ d q0.1 q0.2) t0 :=
        (s6Comp_ana (f := fun τ : ℂ => (τ, q0)) (analyticAt_id.prod analyticAt_const)
          (hQ_slice m P hP d (t0, q0) ⟨ht0, hq0, hw0⟩)).differentiableAt
      rw [← sub_eq_zero.mp hres]; exact hDiff.hasDerivAt

/-- Chain rule for Poisson derivation: `∂_t [f (Φ t q)] = {H t, f ∘ Φ t}(q)`. -/
private theorem s6HasDerivAt_comp_poisson
    {H : F1PhasePt → ℂ} {Φ : ℂ → F1PhasePt → F1PhasePt} {f : F1PhasePt → ℂ} {t : ℂ} {q : F1PhasePt}
    (hΦ_q : AnalyticAt ℂ (Φ t) q) (hf : AnalyticAt ℂ f (Φ t q))
    (hODE : ∀ i : Fin 3,
      HasDerivAt (fun τ => (Φ τ q).1 i) (f1Poisson H (fun w => (Φ t w).1 i) q) t ∧
      HasDerivAt (fun τ => (Φ τ q).2 i) (f1Poisson H (fun w => (Φ t w).2 i) q) t) :
    HasDerivAt (fun τ => f (Φ τ q)) (f1Poisson H (fun w => f (Φ t w)) q) t := by
  have hDecomp : ∀ (L : F1PhasePt →L[ℂ] ℂ) (u : F1PhasePt),
      L u = ∑ i : Fin 3, (u.1 i * L (s6DirY i) + u.2 i * L (s6DirP i)) := fun L u => by
    have hu : u = ∑ i : Fin 3, (u.1 i • s6DirY i + u.2 i • s6DirP i) := by
      ext j
      · rw [Prod.fst_sum]; simp [s6DirY, s6DirP, Pi.single_apply]
      · rw [Prod.snd_sum]; simp [s6DirY, s6DirP, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  let u_t : F1PhasePt := (fun i => f1Poisson H (fun w => (Φ t w).1 i) q, fun i => f1Poisson H (fun w => (Φ t w).2 i) q)
  have hΦ_d : HasDerivAt (fun τ => Φ τ q) u_t t :=
    (s6HasDerivAt_pi fun i => (hODE i).1).prodMk (s6HasDerivAt_pi fun i => (hODE i).2)
  have hcomp : HasDerivAt (fun τ => f (Φ τ q)) ((fderiv ℂ f (Φ t q)) u_t) t :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hΦ_d
  convert hcomp using 1
  rw [hDecomp (fderiv ℂ f (Φ t q)) u_t]
  -- Expand `f1Poisson H (f ∘ Φ t) q` via chain rule `fderiv (f ∘ Φ t) q v = fderiv f (Φ t q) (fderiv (Φ t) q v)`:
  have hDir : ∀ v : F1PhasePt,
      s6DirD v (fun w => f (Φ t w)) q =
        ∑ i : Fin 3, (s6DirD v (fun w => (Φ t w).1 i) q * f1DY i f (Φ t q) +
          s6DirD v (fun w => (Φ t w).2 i) q * f1DP i f (Φ t q)) := fun v => by
    have hc := (hf.differentiableAt.hasFDerivAt.comp q hΦ_q.differentiableAt.hasFDerivAt).fderiv
    unfold s6DirD; change fderiv ℂ (f ∘ Φ t) q v = _; rw [hc, ContinuousLinearMap.comp_apply]
    rw [hDecomp (fderiv ℂ f (Φ t q)) (fderiv ℂ (Φ t) q v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fderiv ℂ (Φ t) q v).1 i = s6DirD v (fun w => (Φ t w).1 i) q := by
      have hp := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_q.differentiableAt.hasFDerivAt
      exact (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hp.fderiv).symm
    have h2 : (fderiv ℂ (Φ t) q v).2 i = s6DirD v (fun w => (Φ t w).2 i) q := by
      have hp := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_q.differentiableAt.hasFDerivAt
      exact (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hp.fderiv).symm
    rw [h1, h2]; rfl
  unfold u_t; unfold f1Poisson
  simp only [s6DY_eq, s6DP_eq, hDir]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold s6DirD; ring

/-- Open star-shaped time neighborhood of the segment `[0, a0]` inside `Metric.ball 0 R_a`
such that `a ∈ Metric.ball a0 δ_a` and `s ∈ D_s` imply `a - s ∈ Metric.ball 0 R_a` and `a ∈ D_s`. -/
private def s6RevTimeDom (R_a : ℝ) (a0 : ℂ) : Set ℂ :=
  {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * a0‖ < (R_a - ‖a0‖) / 2}

private theorem s6RevTimeDom_props {R_a : ℝ} {a0 : ℂ} (ha0 : a0 ∈ Metric.ball (0 : ℂ) R_a) :
    let δ_a : ℝ := (R_a - ‖a0‖) / 4
    let D_s : Set ℂ := s6RevTimeDom R_a a0
    0 < δ_a ∧ f4IsStarTimeDom D_s ∧ Metric.ball a0 δ_a ⊆ Metric.ball (0 : ℂ) R_a ∧
    Metric.ball a0 δ_a ⊆ D_s ∧
    ∀ a ∈ Metric.ball a0 δ_a, ∀ s ∈ D_s, a - s ∈ Metric.ball (0 : ℂ) R_a := by
  intro δ_a D_s
  have hlt : ‖a0‖ < R_a := by simpa [Metric.mem_ball, dist_zero_right] using ha0
  have hδ : 0 < δ_a := by dsimp only [δ_a]; linarith
  have hEq : D_s = ⋃ σ : {σ : ℝ // σ ∈ Set.Icc (0 : ℝ) 1}, Metric.ball ((σ.1 : ℂ) * a0) ((R_a - ‖a0‖) / 2) := by
    ext s; simp [D_s, s6RevTimeDom, Metric.mem_ball, dist_eq_norm]
  refine ⟨hδ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hEq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp; linarith⟩
  · rintro s ⟨σ, hσ, hs⟩ lam hlam
    refine ⟨lam * σ, ⟨mul_nonneg hlam.1 hσ.1, by nlinarith [hlam.1, hlam.2, hσ.1, hσ.2]⟩, ?_⟩
    have hEq1 : (lam : ℂ) * s - ((lam * σ : ℝ) : ℂ) * a0 = (lam : ℂ) * (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.1]
    calc lam * ‖s - (σ : ℂ) * a0‖ ≤ 1 * ‖s - (σ : ℂ) * a0‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
      _ = ‖s - (σ : ℂ) * a0‖ := one_mul _
      _ < (R_a - ‖a0‖) / 2 := hs
  · intro a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    calc ‖a‖ = ‖a0 + (a - a0)‖ := by ring_nf
      _ ≤ ‖a0‖ + ‖a - a0‖ := norm_add_le _ _
      _ < ‖a0‖ + δ_a := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith
  · intro a ha
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simp only [Complex.ofReal_one, one_mul]; dsimp only [δ_a] at ha; linarith
  · rintro a ha s ⟨σ, hσ, hs⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    have hEq1 : a - s = (((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1]
    have h1 : ‖((1 - σ : ℝ) : ℂ) * a0‖ ≤ ‖a0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ.2])]
      calc (1 - σ) * ‖a0‖ ≤ 1 * ‖a0‖ := mul_le_mul_of_nonneg_right (by linarith [hσ.1]) (norm_nonneg _)
        _ = ‖a0‖ := one_mul _
    calc ‖(((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0)‖
        ≤ ‖((1 - σ : ℝ) : ℂ) * a0 + (a - a0)‖ + ‖s - (σ : ℂ) * a0‖ := norm_sub_le _ _
      _ ≤ (‖((1 - σ : ℝ) : ℂ) * a0‖ + ‖a - a0‖) + ‖s - (σ : ℂ) * a0‖ := by linarith [norm_add_le (((1 - σ : ℝ) : ℂ) * a0) (a - a0)]
      _ < (‖a0‖ + δ_a) + (R_a - ‖a0‖) / 2 := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith

/-- Reverse classical tube flow on `D_s = s6RevTimeDom R_a a0`, parameter domain `ball a0 δ_a ×ˢ Ω_μ`,
source `U_src_rev`, ambient `O_mid`, together with the `hLeftInv` property on `O_mid`. -/
private theorem s6RevFlow_isClassicalTubeFlow
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {O_big O_src_big O_src O_mid O_tgt U_src_rev : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlowBig : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src_big O_mid O_big H Φ Ψ)
    (hFlow : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src O_tgt O_big H Φ Ψ)
    (hSrcMid : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ O_src, Ψ a μ z ∈ O_mid)
    (hUsrc_o : IsOpen U_src_rev) (hUsrc_c : f1IsConic U_src_rev)
    (hUsrc_sub : U_src_rev ⊆ O_mid)
    (hUsrc_map : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src_rev, Φ a μ z ∈ O_src)
    {a0 : ℂ} (ha0 : a0 ∈ Metric.ball (0 : ℂ) R_a) :
    let δ_a : ℝ := (R_a - ‖a0‖) / 4
    let D_s : Set ℂ := s6RevTimeDom R_a a0
    let H_rev : ℂ → (ℂ × E) → F1PhasePt → ℂ := fun s x q => -(H (x.1 - s) x.2 q)
    let Φ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x q =>
      f4RevPhi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s q
    let Ψ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x z =>
      f4RevPsi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s z
    f4IsClassicalTubeFlow D_s (Metric.ball a0 δ_a ×ˢ Ω_μ) U_src_rev ∅ O_mid H_rev Φ_rev Ψ_rev ∧
    (∀ s ∈ D_s, ∀ x ∈ Metric.ball a0 δ_a ×ˢ Ω_μ, ∀ q ∈ O_mid,
      Φ_rev s x q ∈ U_src_rev → Ψ_rev s x (Φ_rev s x q) = q) := by
  intro δ_a D_s H_rev Φ_rev Ψ_rev
  obtain ⟨_, hDs_star, hba_sub, _, hsub_ball⟩ := s6RevTimeDom_props ha0
  have hOmid_big : O_mid ⊆ O_big := hFlowBig.2.2.2.2.2.2.2.2.1
  have hOsrc_big : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ O_mid,
      Φ a μ q ∈ O_src_big ∧ Ψ a μ (Φ a μ q) = q :=
    fun a ha μ hμ q hq => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ q hq
  have hΨ_big_inv : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ O_src_big,
      Ψ a μ z ∈ O_big ∧ Φ a μ (Ψ a μ z) = z :=
    fun a ha μ hμ z hz => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z hz
  refine ⟨⟨hDs_star, Metric.isOpen_ball.prod hFlowBig.2.1, hUsrc_o, hUsrc_c, isOpen_empty,
    fun _ h => h.elim, hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1, Set.empty_subset _,
    ?_, ?_, ?_, ?_, fun _ _ _ _ _ h => h.elim, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- H_rev analytic:
    intro x hx
    exact (s6Comp_ana (f := fun y : ℂ × (ℂ × E) × F1PhasePt => (y.2.1.1 - y.1, y.2.1.2, y.2.2))
      (((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).sub analyticAt_fst).prod
        ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
      (hFlowBig.2.2.2.2.2.2.2.2.2.1 (x.2.1.1 - x.1, x.2.1.2, x.2.2)
        ⟨hsub_ball x.2.1.1 hx.2.1.1 x.1 hx.1, hx.2.1.2, hOmid_big hx.2.2⟩)).neg
  · -- H_rev homogeneous of degree 1:
    intro s hs x hx q hq c hc
    unfold H_rev; rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.1 (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q (hOmid_big hq) c hc]; ring
  · -- Φ_rev analytic:
    intro x hx
    have hΦ1 : AnalyticAt ℂ (fun y : ℂ × (ℂ × E) × F1PhasePt => Φ (y.2.1.1 - y.1) y.2.1.2 y.2.2) x :=
      s6Comp_ana (f := fun y : ℂ × (ℂ × E) × F1PhasePt => (y.2.1.1 - y.1, y.2.1.2, y.2.2))
        (((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).sub analyticAt_fst).prod
          ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.2.1.1 - x.1, x.2.1.2, x.2.2)
          ⟨hsub_ball x.2.1.1 hx.2.1.1 x.1 hx.1, hx.2.1.2, hOmid_big hx.2.2⟩)
    exact s6Comp_ana (f := fun y : ℂ × (ℂ × E) × F1PhasePt => (y.2.1.1, y.2.1.2, Φ (y.2.1.1 - y.1) y.2.1.2 y.2.2))
      ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod hΦ1))
      (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.2.1.1, x.2.1.2, Φ (x.2.1.1 - x.1) x.2.1.2 x.2.2)
        ⟨hba_sub hx.2.1.1, hx.2.1.2, (hOsrc_big _ (hsub_ball x.2.1.1 hx.2.1.1 x.1 hx.1) _ hx.2.1.2 _ hx.2.2).1⟩)
  · -- Ψ_rev analytic:
    intro x hx
    have hΦ1 : AnalyticAt ℂ (fun y : ℂ × (ℂ × E) × F1PhasePt => Φ y.2.1.1 y.2.1.2 y.2.2) x :=
      s6Comp_ana (f := fun y : ℂ × (ℂ × E) × F1PhasePt => (y.2.1.1, y.2.1.2, y.2.2))
        ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).prod
          ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.2.1.1, x.2.1.2, x.2.2)
          ⟨hba_sub hx.2.1.1, hx.2.1.2, hOmid_big (hUsrc_sub hx.2.2)⟩)
    exact s6Comp_ana (f := fun y : ℂ × (ℂ × E) × F1PhasePt => (y.2.1.1 - y.1, y.2.1.2, Φ y.2.1.1 y.2.1.2 y.2.2))
      (((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).sub analyticAt_fst).prod
        ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod hΦ1))
      (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.2.1.1 - x.1, x.2.1.2, Φ x.2.1.1 x.2.1.2 x.2.2)
        ⟨hsub_ball x.2.1.1 hx.2.1.1 x.1 hx.1, hx.2.1.2, hUsrc_map x.2.1.1 (hba_sub hx.2.1.1) x.2.1.2 hx.2.1.2 x.2.2 hx.2.2⟩)
  · -- `Ψ_rev s x z ∈ O_mid ∧ Φ_rev s x (Ψ_rev s x z) = z`:
    intro s hs x hx z hz
    have hΦz : Φ x.1 x.2 z ∈ O_src := hUsrc_map x.1 (hba_sub hx.1) x.2 hx.2 z hz
    have hΨ_in : Ψ (x.1 - s) x.2 (Φ x.1 x.2 z) ∈ O_mid :=
      hSrcMid (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 (Φ x.1 x.2 z) hΦz
    refine ⟨hΨ_in, ?_⟩
    unfold Φ_rev Ψ_rev f4RevPhi f4RevPsi; dsimp only
    rw [(hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 (Φ x.1 x.2 z) hΦz).2,
      (hOsrc_big x.1 (hba_sub hx.1) x.2 hx.2 z (hUsrc_sub hz)).2]
  · -- `Φ_rev 0 x q = q`:
    intro x hx q hq
    unfold Φ_rev f4RevPhi; rw [sub_zero]; exact (hOsrc_big x.1 (hba_sub hx.1) x.2 hx.2 q hq).2
  · -- `Ψ_rev 0 x z = z`:
    intro x hx z hz
    unfold Ψ_rev f4RevPsi; rw [sub_zero]; exact (hOsrc_big x.1 (hba_sub hx.1) x.2 hx.2 z (hUsrc_sub hz)).2
  · -- `Φ_rev` conic equivariance:
    intro s hs x hx q hq c hc
    unfold Φ_rev f4RevPhi; dsimp only
    rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q (hOmid_big hq) c hc,
      hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1 (hba_sub hx.1) x.2 hx.2 _
        (hOsrc_big (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q hq).1 c hc]
  · -- `Ψ_rev` conic equivariance:
    intro s hs x hx z hz c hc
    unfold Ψ_rev f4RevPsi; dsimp only
    rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1 (hba_sub hx.1) x.2 hx.2 z (hOmid_big (hUsrc_sub hz)) c hc,
      hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 _
        (hUsrc_map x.1 (hba_sub hx.1) x.2 hx.2 z hz) c hc]
  · -- `Φ_rev` Hamiltonian ODE `∂_s Φ_rev = {-H(a - s), Φ_rev}`:
    intro s hs x hx q hq i
    have has : x.1 - s ∈ Metric.ball (0 : ℂ) R_a := hsub_ball x.1 hx.1 s hs
    have hΦq_src : Φ (x.1 - s) x.2 q ∈ O_src_big := (hOsrc_big (x.1 - s) has x.2 hx.2 q hq).1
    have hΦ_an_q : AnalyticAt ℂ (Φ (x.1 - s) x.2) q :=
      s6Comp_ana (f := fun z : F1PhasePt => (x.1 - s, x.2, z))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1 - s, x.2, q) ⟨has, hx.2, hOmid_big hq⟩)
    have hΨ_an : AnalyticAt ℂ (Ψ x.1 x.2) (Φ (x.1 - s) x.2 q) :=
      s6Comp_ana (f := fun z : F1PhasePt => (x.1, x.2, z))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, x.2, Φ (x.1 - s) x.2 q) ⟨hba_sub hx.1, hx.2, hΦq_src⟩)
    have hneg_d : HasDerivAt (fun τ : ℂ => x.1 - τ) (-1) s := (hasDerivAt_id s).const_sub x.1
    have hNegP : ∀ g : F1PhasePt → ℂ, f1Poisson (H_rev s x) g q = -f1Poisson (H (x.1 - s) x.2) g q := fun g => by
      unfold f1Poisson H_rev
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      have hdp : f1DP j (fun w => -(H (x.1 - s) x.2 w)) q = -f1DP j (H (x.1 - s) x.2) q := by
        unfold f1DP; change (fderiv ℂ (-(H (x.1 - s) x.2)) q) _ = _; rw [fderiv_neg]; rfl
      have hdy : f1DY j (fun w => -(H (x.1 - s) x.2 w)) q = -f1DY j (H (x.1 - s) x.2) q := by
        unfold f1DY; change (fderiv ℂ (-(H (x.1 - s) x.2)) q) _ = _; rw [fderiv_neg]; rfl
      rw [hdp, hdy]; ring
    constructor
    · have hf : AnalyticAt ℂ (fun w => (Ψ x.1 x.2 w).1 i) (Φ (x.1 - s) x.2 q) :=
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
      have hd1 := s6HasDerivAt_comp_poisson (H := H (x.1 - s) x.2) (Φ := fun τ => Φ τ x.2) (t := x.1 - s)
        hΦ_an_q hf (fun j => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (x.1 - s) has x.2 hx.2 q (hOmid_big hq) j)
      have hd2 : HasDerivAt (fun τ => (Φ_rev τ x q).1 i)
          (f1Poisson (H (x.1 - s) x.2) (fun w => (Ψ x.1 x.2 (Φ (x.1 - s) x.2 w)).1 i) q * -1) s := hd1.comp s hneg_d
      rw [hNegP, show -f1Poisson (H (x.1 - s) x.2) (fun w => (Φ_rev s x w).1 i) q =
          f1Poisson (H (x.1 - s) x.2) (fun w => (Ψ x.1 x.2 (Φ (x.1 - s) x.2 w)).1 i) q * -1 by
        unfold Φ_rev f4RevPhi; ring]
      exact hd2
    · have hf : AnalyticAt ℂ (fun w => (Ψ x.1 x.2 w).2 i) (Φ (x.1 - s) x.2 q) :=
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
      have hd1 := s6HasDerivAt_comp_poisson (H := H (x.1 - s) x.2) (Φ := fun τ => Φ τ x.2) (t := x.1 - s)
        hΦ_an_q hf (fun j => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (x.1 - s) has x.2 hx.2 q (hOmid_big hq) j)
      have hd2 : HasDerivAt (fun τ => (Φ_rev τ x q).2 i)
          (f1Poisson (H (x.1 - s) x.2) (fun w => (Ψ x.1 x.2 (Φ (x.1 - s) x.2 w)).2 i) q * -1) s := hd1.comp s hneg_d
      rw [hNegP, show -f1Poisson (H (x.1 - s) x.2) (fun w => (Φ_rev s x w).2 i) q =
          f1Poisson (H (x.1 - s) x.2) (fun w => (Ψ x.1 x.2 (Φ (x.1 - s) x.2 w)).2 i) q * -1 by
        unfold Φ_rev f4RevPhi; ring]
      exact hd2
  · -- `hLeftInv` on `O_mid`:
    intro s hs x hx q hq _
    unfold Ψ_rev Φ_rev f4RevPsi f4RevPhi; dsimp only
    have hΦ_src := (hOsrc_big (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q hq).1
    rw [(hΨ_big_inv x.1 (hba_sub hx.1) x.2 hx.2 _ hΦ_src).2,
      (hOsrc_big (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q hq).2]


/-- Main theorem: `T_f_6_tube_transport_v1`. -/
theorem S_f_6_tube_transport_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBds : T_f_4_weyl_gevrey_bounds_v1) (hOps : T_f_4_transport_ops_v1)
    (hOsg : T_holo_osgood) (hInt : T_holo_interval_integral_fderiv) :
    T_f_6_tube_transport_v1 :=
  ⟨fun _ _ _ _ _ hRa hK hΔ h0 hODE => s6CommODE_unique_analytic hRa hK hΔ h0 hODE,
   fun _ _ _ _ _ _ _ _ hMap hP hP' hd => s6AnalyticLocalOpMap_hasDerivAt hOsg hInt hMap hP hP' hd,
   fun _ _ _ _ _ _ hΩ hU hUc hH_ana hH_hom => s6SkewLift_family hF1 hΩ hU hUc hH_ana hH_hom,
   fun _ _ _ _ _ _ _ _ _ _ _ _ hFlow hLeftInv hB hBpr =>
     s6TubeTransport_endpoint hBds hOps hOsg hInt hFlow hLeftInv hB hBpr,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFlowBig hFlow hSrcMid hUo hUc hUsub hUmap ha0 =>
     s6RevFlow_isClassicalTubeFlow hFlowBig hFlow hSrcMid hUo hUc hUsub hUmap ha0,
   fun _ _ _ _ _ _ hr hP hP' hd => s6DiffQuot_family hOsg hInt hr hP hP' hd,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFlow hB hP =>
     s6NormalTransportZ_rel_analytic hOsg hInt hFlow hB hP⟩

end ProjectiveTwistorEinsteinGerms.Cards
