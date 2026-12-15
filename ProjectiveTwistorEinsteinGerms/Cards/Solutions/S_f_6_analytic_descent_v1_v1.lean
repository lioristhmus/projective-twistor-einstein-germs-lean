module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_edge_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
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
# Proof of Theorem F.6 (`S_f_6_analytic_descent_v1_v1`)

Stage-1 proof of `T_f_6_analytic_descent_v1` (Clauses 1–2) from `T_f_1_local_model_v1`,
`T_f_4_analytic_transport_and_unit_v1`, `T_f_6_tube_transport_v1`, and `T_f_6_edge_engine_v1`.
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


private theorem s6CommODE_unique_analytic (hTT : T_f_6_tube_transport_v1) {R_a : ℝ} (hRa : 0 < R_a) {W : Set F1PhasePt}
    {m : ℤ} {K Δ : ℂ → F1ZSym}
    (hK : f4FamilyIsFormalAnalytic 1 (Metric.ball (0 : ℂ) R_a) W K)
    (hΔ : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W Δ)
    (h0 : f1ZEqOn W (Δ 0) f1ZZero)
    (hODE : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
      HasDerivAt (fun τ => Δ τ d q.1 q.2) (f1ZComm 1 m (K a) (Δ a) d q.1 q.2) a) :
    ∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn W (Δ a) f1ZZero :=
  hTT.1 R_a W m K Δ hRa hK hΔ h0 hODE

private theorem s6SkewLift_family (hTT : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    {H : E → F1PhasePt → ℂ}
    (hH_ana : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => H x.1 x.2) (Ω ×ˢ U))
    (hH_hom : ∀ x ∈ Ω, f1IsHomog 1 U (H x)) :
    let B : E → F1ZSym := fun x => f1OfDrop 1 (f1SkewLift (H x))
    f4FamilyIsAnalytic 1 Ω U B ∧
    (∀ x ∈ Ω, ∀ q ∈ U, f1Principal 1 (B x) q = H x q) ∧
    (∀ x ∈ Ω, f1ZEqOn U (f1ZAdjoint 1 (B x)) (f1ZSmul (-1) (B x))) :=
  hTT.2.2.1 E Ω U H hΩ hU hUc hH_ana hH_hom


private theorem s6ZAnalytic_restrict {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hsub : U' ⊆ U) :
    f1ZIsAnalytic m U' P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hU'o, hU'c,
   fun r => ⟨fun q hq => (hP.2.2.2.1 r).1 q (hsub hq), fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKU' => hP.2.2.2.2 K hK (hKU'.trans hsub)⟩

private theorem s6LocalOpMap_mono_tgt {V W W' : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap V W φ0 E0) (hW'o : IsOpen W') (hW'c : f1IsConic W') (hsub : W' ⊆ W) :
    f1IsLocalOpMap V W' φ0 E0 :=
  ⟨fun P Q hPQ d q hq => h.1 P Q hPQ d q (hsub hq),
   fun d q hq => h.2.1 d q (hsub hq),
   fun P Q d q hq => h.2.2.1 P Q d q (hsub hq),
   fun c P d q hq => h.2.2.2.1 c P d q (hsub hq),
   fun m P hP => ⟨s6ZAnalytic_restrict (h.2.2.2.2.1 m P hP).1 hW'o hW'c hsub,
     fun q hq => (h.2.2.2.2.1 m P hP).2 q (hsub hq)⟩,
   fun m n P Q hP hQ d q hq => h.2.2.2.2.2.1 m n P Q hP hQ d q (hsub hq),
   fun m P hP d q hq => h.2.2.2.2.2.2 m P hP d q (hsub hq)⟩

private theorem s6LocalOpMap_mono_src {V V' W : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap V W φ0 E0) (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ V') :
    f1IsLocalOpMap V' W φ0 E0 :=
  ⟨fun P Q hPQ => h.1 P Q (fun d q hq => hPQ d q (hsub hq)),
   h.2.1, h.2.2.1, h.2.2.2.1,
   fun m P hP => h.2.2.2.2.1 m P (s6ZAnalytic_restrict hP hVo hVc hsub),
   fun m n P Q hP hQ => h.2.2.2.2.2.1 m n P Q
     (s6ZAnalytic_restrict hP hVo hVc hsub) (s6ZAnalytic_restrict hQ hVo hVc hsub),
   fun m P hP => h.2.2.2.2.2.2 m P (s6ZAnalytic_restrict hP hVo hVc hsub)⟩

private theorem s6AnaLocalOpMap_mono_tgt {V W W' : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f4IsAnalyticLocalOpMap V W φ0 E0) (hW'o : IsOpen W') (hW'c : f1IsConic W') (hsub : W' ⊆ W) :
    f4IsAnalyticLocalOpMap V W' φ0 E0 :=
  ⟨s6LocalOpMap_mono_tgt h.1 hW'o hW'c hsub,
   fun E _ _ Ω m P hP => s6Family_restrict (h.2 E Ω m P hP) hP.1.1 Set.Subset.rfl hW'o hW'c hsub⟩

private theorem s6EdgeCompat_mono_tgt {ι E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {O_src O_tgt : ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    {i j : ι} {V_src W_tgt W_tgt' : Set F1PhasePt}
    (h : f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt)
    (hW'o : IsOpen W_tgt') (hW'c : f1IsConic W_tgt') (hsub : W_tgt' ⊆ W_tgt) :
    f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt' := by
  unfold f4EdgeDomainCompat at h ⊢
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte] at h ⊢
    exact s6AnaLocalOpMap_mono_tgt h hW'o hW'c hsub
  · by_cases hfwd : isFwd i j = true
    · simp only [hij, hfwd, ↓reduceIte] at h ⊢
      obtain ⟨W_mid, h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨W_mid, h1, h2, h3, hsub.trans h4, h5, fun a ha μ hμ q hq => h6 a ha μ hμ q (hsub hq)⟩
    · simp only [hij, hfwd, ↓reduceIte] at h ⊢
      obtain ⟨W_mid, h1, h2, h3, h4, h5⟩ := h
      exact ⟨W_mid, h1, h2, h3, s6AnaLocalOpMap_mono_tgt h4 hW'o hW'c hsub, h5⟩

private theorem s6EdgeCompat_ref_localOpMap {ι E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {U : ι → Set F1PhasePt}
    {O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt}
    {O3_par O3 : ι → ι → ι → Set F1PhasePt} {O4 : ι → ι → ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {H : ι → ι → ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ)
    {i j : ι} {V_src W_tgt : Set F1PhasePt} {μ : E} (hμ : μ ∈ Ω_μ)
    (hWo : IsOpen W_tgt) (hWc : f1IsConic W_tgt)
    (hComp : f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt) :
    f1IsLocalOpMap V_src W_tgt (φ0 i j) (E0 i j) := by
  have hRa : 0 < R_a := by linarith [hFam.1]
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hAntisym := hFam.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  unfold f4EdgeDomainCompat at hComp
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hComp
    exact hComp.1
  · by_cases hfwd : isFwd i j = true
    · simp only [hij, hfwd, ↓reduceIte] at hComp
      obtain ⟨W_mid, _, _, _, hW_tgt, hLoc, hΦ_mem⟩ := hComp
      obtain ⟨_, hFlow2, _, _⟩ := hFlows i j hfwd
      obtain ⟨_, _, _, _, _, _, _, _, hTgtBig, _, _, _, _, _, _, hΦ0, _⟩ := hFlow2
      have hsub : W_tgt ⊆ W_mid := fun q hq => by
        have h1 := hΦ_mem 0 h0ball μ hμ q hq
        rw [hΦ0 μ hμ q (hTgtBig (hW_tgt hq))] at h1
        exact h1
      exact s6LocalOpMap_mono_tgt hLoc.1 hWo hWc hsub
    · simp only [hij, hfwd, ↓reduceIte] at hComp
      have hfwd_ji : isFwd j i = true := by
        have h1 := hAntisym i j hij; cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
      obtain ⟨W_mid, hMo, hMc, hM_tgt, hLoc, hΨ_mem⟩ := hComp
      obtain ⟨_, hFlow2, _, _⟩ := hFlows j i hfwd_ji
      obtain ⟨_, _, _, _, _, _, _, _, hTgtBig, _, _, _, _, hΦΨ, _, hΦ0, _⟩ := hFlow2
      have hsub : W_mid ⊆ V_src := fun q hq => by
        have h1 := (hΨ_mem 0 h0ball μ hμ q hq).1
        have hΨ0 := (hΦΨ 0 h0ball μ hμ q (hM_tgt hq)).2
        rw [hΦ0 μ hμ q (hTgtBig (hM_tgt hq))] at hΨ0
        rwa [hΨ0] at h1
      exact s6LocalOpMap_mono_src hLoc.1 hMo hMc hsub

private theorem s6EdgeEngine (hEE : T_f_6_edge_engine_v1)
    {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {U : ι → Set F1PhasePt}
    {O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt}
    {O3_par O3 : ι → ι → ι → Set F1PhasePt} {O4 : ι → ι → ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {H : ι → ι → ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ)
    (i j : ι) {V_src W_tgt : Set F1PhasePt}
    (hVsrc_o : IsOpen V_src) (hVsrc_c : f1IsConic V_src)
    (hWtgt_o : IsOpen W_tgt) (hWtgt_c : f1IsConic W_tgt)
    (hComp : f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt) :
    let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v a μ => f1OfDrop 1 (f1SkewLift (H u v a μ))
    let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v a μ =>
      f4OrientedOverlapMap isFwd φ0 (fun x y τ => B_fwd x y τ μ)
        (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
    let B_act : ι → ι → ℂ → E → F1ZSym := fun u v a μ =>
      f4OrientedGen isFwd φ0 (fun x y τ => B_fwd x y τ μ)
        (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
    let E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun u v a μ =>
      f4OrientedClassicalAction isFwd E0 (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
    f4IsEdgeTransportMap R_a Ω_μ V_src W_tgt (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
  hEE.1 ι E R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ
    i j V_src W_tgt hFam hVsrc_o hVsrc_c hWtgt_o hWtgt_c hComp

private theorem s6EdgeInv_fwd (hEE : T_f_6_edge_engine_v1)
    {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {U : ι → Set F1PhasePt}
    {O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt}
    {O3_par O3 : ι → ι → ι → Set F1PhasePt} {O4 : ι → ι → ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {H : ι → ι → ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ)
    {i j : ι} (hij : i ≠ j) (hfwd : isFwd i j = true)
    {m : ℤ} {a : ℂ} {μ : E} (ha : a ∈ Metric.ball (0 : ℂ) R_a) (hμ : μ ∈ Ω_μ)
    {P : F1ZSym} (hP : f1ZIsAnalytic m (O_big i j) P) :
    let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v τ μ' => f1OfDrop 1 (f1SkewLift (H u v τ μ'))
    let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v τ μ' =>
      f4OrientedOverlapMap isFwd φ0 (fun x y s => B_fwd x y s μ')
        (fun x y s => Φ x y s μ') (fun x y s => Ψ x y s μ') u v τ
    f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P :=
  hEE.2.1 ι E R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ
    i j m a μ P hFam hij hfwd ha hμ hP

private theorem s6EdgeInv (hEE : T_f_6_edge_engine_v1)
    {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {U : ι → Set F1PhasePt}
    {O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt}
    {O3_par O3 : ι → ι → ι → Set F1PhasePt} {O4 : ι → ι → ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {H : ι → ι → ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ)
    (i j : ι) {m : ℤ} {a : ℂ} {μ : E} (ha : a ∈ Metric.ball (0 : ℂ) R_a) (hμ : μ ∈ Ω_μ)
    {P : F1ZSym} (hP : f1ZIsAnalytic m (U i) P) :
    let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v τ μ' => f1OfDrop 1 (f1SkewLift (H u v τ μ'))
    let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v τ μ' =>
      f4OrientedOverlapMap isFwd φ0 (fun x y s => B_fwd x y s μ')
        (fun x y s => Φ x y s μ') (fun x y s => Ψ x y s μ') u v τ
    f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P :=
  hEE.2.2 ι E R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ
    i j m a μ P hFam ha hμ hP

private theorem s6FirstUnitClass_prod {W : Set F1PhasePt} (hWo : IsOpen W) {P Q : F1ZSym}
    (hP : f1FirstUnitClass W P) (hQ : f1FirstUnitClass W Q) :
    f1FirstUnitClass W (f1ZProd 0 0 P Q) ∧
    ∀ q ∈ W, f1UnitLog (f1ZProd 0 0 P Q) q = f1UnitLog P q + f1UnitLog Q q := by
  refine ⟨⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)], fun q hq => by
    unfold f1ZProd f1OfDrop
    simp only [show (0 : ℤ) ≤ 0 + 0 by omega, ↓reduceIte, show ((0 : ℤ) + 0 - 0).toNat = 0 by rfl]
    unfold f1DropProd f1MultiSum f1ToDrop f1Piece f1IterP f1IterY f1MultiFact
    simp [hP.2 q hq, hQ.2 q hq]⟩, fun q hq => ?_⟩
  have hDP1 : ∀ i : Fin 3, f1DP i (fun z => P 0 z.1 z.2) q = 0 := fun i => by
    rw [s6DP_eq, s6DirD_congr (s6DirP i) hWo (fun z hz => hP.2 z hz) hq]
    unfold s6DirD; rw [fderiv_const_apply]; rfl
  unfold f1UnitLog f1Principal f1ZProd f1OfDrop
  rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0 + 0), show ((0 : ℤ) + 0 - (-1)).toNat = 1 by rfl]
  unfold f1DropProd f1MultiSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, Nat.add_sub_cancel_left]
  have h00 : f1Piece (f1ToDrop 0 P) 0 q = 1 := hP.2 q hq
  have hQ0 : f1Piece (f1ToDrop 0 Q) 0 q = 1 := hQ.2 q hq
  have hP1 : f1Piece (f1ToDrop 0 P) 1 q = P (-1) q.1 q.2 := rfl
  have hQ1 : f1Piece (f1ToDrop 0 Q) 1 q = Q (-1) q.1 q.2 := rfl
  have hA1 : f1IterP ![0, 0, 1] (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
    change f1DP 2 (fun z => P 0 z.1 z.2) q = 0; exact hDP1 2
  have hA2 : f1IterP ![0, 1, 0] (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
    change f1DP 1 (fun z => P 0 z.1 z.2) q = 0; exact hDP1 1
  have hA3 : f1IterP ![1, 0, 0] (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
    change f1DP 0 (fun z => P 0 z.1 z.2) q = 0; exact hDP1 0
  have hI0 : ∀ f : F1PhasePt → ℂ, f1IterP ![0, 0, 0] f q = f q ∧ f1IterY ![0, 0, 0] f q = f q :=
    fun _ => ⟨rfl, rfl⟩
  have hF0 : (f1MultiFact ![0, 0, 0] : ℂ) = 1 := by unfold f1MultiFact; simp
  simp only [hA1, hA2, hA3, (hI0 _).1, (hI0 _).2, hF0, h00, hQ0, hP1, hQ1,
    inv_one, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]
  ring

/-- Coordinate symbol `f1ZCoordY s` is `f1ZIsAnalytic 0 U` on any conic open `U`. -/
private theorem s6CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd _ _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)], hU, hUc, fun r => ?_, fun K hK _ => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY s)) r = fun q => if r = 0 then q.1 s else 0 := by
      ext q; unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    rw [hEq]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ c hc => by simp⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
      (((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous.continuousOn)
    refine ⟨max 0 M0, 1, le_max_left 0 M0, one_pos, fun r q hq => ?_⟩
    unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
    rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (hM0 q hq) (le_max_right 0 M0)
    · simp only [hr, ↓reduceIte, norm_zero]; positivity

/-- Helper: formal analyticity of `f1ZProd` of two formal-analytic families on any conic open `W`. -/
private theorem s6Prod_FA {R_a : ℝ} {m1 m2 : ℤ} {W : Set F1PhasePt} {F G : ℂ → F1ZSym}
    (hF : f4FamilyIsFormalAnalytic m1 (Metric.ball (0 : ℂ) R_a) W F)
    (hG : f4FamilyIsFormalAnalytic m2 (Metric.ball (0 : ℂ) R_a) W G) :
    f4FamilyIsFormalAnalytic (m1 + m2) (Metric.ball (0 : ℂ) R_a) W (fun τ => f1ZProd m1 m2 (F τ) (G τ)) := by
  have hWo := hF.2.1; have hWc := hF.2.2.1
  refine ⟨Metric.isOpen_ball, hWo, hWc, fun _ _ e he _ _ => by unfold f1ZProd f1OfDrop; dsimp only; rw [ite_eq_right (by omega)],
    fun r => ⟨fun x hx => ?_, fun τ hτ q hq lam hlam => ?_⟩⟩
  · unfold f1ZProd f1OfDrop; simp only [show m1 + m2 - (r : ℤ) ≤ m1 + m2 by omega, ↓reduceIte,
      show (m1 + m2 - (m1 + m2 - (r : ℤ))).toNat = r by omega]
    unfold f1DropProd f1MultiSum f1ToDrop f1Piece
    refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
    set α : Fin 3 → ℕ := ![a0, a2, r - a1 - b1 - a0 - a2]
    exact (analyticAt_const.mul (s6JointIterP_analyticOnNhd α Metric.isOpen_ball hWo (hF.2.2.2.2 a1).1 x hx)).mul
      (s6JointIterY_analyticOnNhd α Metric.isOpen_ball hWo (hG.2.2.2.2 b1).1 x hx)
  · have hFA_eval : ∀ (m' : ℤ) (H' : ℂ → F1ZSym), f4FamilyIsFormalAnalytic m' (Metric.ball (0 : ℂ) R_a) W H' →
        ∀ l, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m' (H' τ)) l) W ∧ f1IsHomog (m' - (l : ℤ)) W (f1Piece (f1ToDrop m' (H' τ)) l) :=
      fun m' H' hH' l => ⟨fun z hz => ((hH'.2.2.2.2 l).1 (τ, z) ⟨hτ, hz⟩).comp (f := fun v : F1PhasePt => (τ, v)) (analyticAt_const.prod analyticAt_id),
        (hH'.2.2.2.2 l).2 τ hτ⟩
    have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → f1IsHomog d1 W g →
        f1IsHomog d1 W (s6DirD (s6DirY s0) g) := fun s0 d1 g hg hgh z hz c hc => by
      let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
      have hcomp := (hg (M z) (by simpa [M] using hWc z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
      have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWo.mem_nhds hz) fun w hw => hgh w hw c hc)
      simpa [M, s6DirD, s6DirY] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirY s0)) (hcomp.unique h2)
    have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → f1IsHomog d1 W g →
        f1IsHomog (d1 - 1) W (s6DirD (s6DirP s0) g) := fun s0 d1 g hg hgh z hz c hc => by
      let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
      have hcomp := (hg (M z) (by simpa [M] using hWc z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
      have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWo.mem_nhds hz) fun w hw => hgh w hw c hc)
      have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s6DirP s0)) (hcomp.unique h2)
      have hMv : M (s6DirP s0) = c • s6DirP s0 := by ext i' <;> simp [M, s6DirP]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
      rw [show c ^ d1 = c * c ^ (d1 - 1) by rw [zpow_sub_one₀ hc]; field_simp [hc], mul_assoc] at hv
      exact mul_left_cancel₀ hc (by simpa [s6DirD, M] using hv)
    have hAY : ∀ (s0 : Fin 3) (l : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → AnalyticOnNhd ℂ ((s6DirD (s6DirY s0))^[l] g) W :=
      fun s0 l => by induction l with
      | zero => intro _ h; exact h
      | succ l ihl => intro g hg; rw [Function.iterate_succ_apply]; exact ihl _ fun z hz =>
          ((ContinuousLinearMap.apply ℂ ℂ (s6DirY s0)).analyticAt _).comp (hg z hz).fderiv
    have hAP : ∀ (s0 : Fin 3) (l : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → AnalyticOnNhd ℂ ((s6DirD (s6DirP s0))^[l] g) W :=
      fun s0 l => by induction l with
      | zero => intro _ h; exact h
      | succ l ihl => intro g hg; rw [Function.iterate_succ_apply]; exact ihl _ fun z hz =>
          ((ContinuousLinearMap.apply ℂ ℂ (s6DirP s0)).analyticAt _).comp (hg z hz).fderiv
    have hDY_it : ∀ (s0 : Fin 3) (l : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → f1IsHomog d1 W g →
        f1IsHomog d1 W ((s6DirD (s6DirY s0))^[l] g) := fun s0 l => by induction l with
      | zero => intro _ _ _ h; exact h
      | succ l ihl => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihl d1 _ (hAY s0 1 g hg) (hDY s0 d1 g hg hgh)
    have hDP_it : ∀ (s0 : Fin 3) (l : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g W → f1IsHomog d1 W g →
        f1IsHomog (d1 - (l : ℤ)) W ((s6DirD (s6DirP s0))^[l] g) := fun s0 l => by induction l with
      | zero => intro _ _ _ h; simpa using h
      | succ l ihl =>
        intro d1 g hg hgh; rw [Function.iterate_succ_apply]
        have h := ihl (d1 - 1) (s6DirD (s6DirP s0) g) (hAP s0 1 g hg) (hDP s0 d1 g hg hgh)
        simpa only [show d1 - 1 - (l : ℤ) = d1 - ((l + 1 : ℕ) : ℤ) by push_cast; ring] using h
    unfold f1ZPiece f1ZProd f1OfDrop; simp only [show m1 + m2 - (r : ℤ) ≤ m1 + m2 by omega, ↓reduceIte,
      show (m1 + m2 - (m1 + m2 - (r : ℤ))).toNat = r by omega]
    unfold f1DropProd f1MultiSum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 hb1 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 ha2 => ?_
    have ha1' := Finset.mem_range.mp ha1; have hb1' := Finset.mem_range.mp hb1
    have ha0' := Finset.mem_range.mp ha0; have ha2' := Finset.mem_range.mp ha2
    set α : Fin 3 → ℕ := ![a0, a2, r - a1 - b1 - a0 - a2]
    have hF1' := hFA_eval m1 F hF a1; have hG1' := hFA_eval m2 G hG b1
    have hP1 := hDP_it 2 (α 2) (m1 - (a1 : ℤ) - (α 0 : ℤ) - (α 1 : ℤ)) _ (hAP 1 (α 1) _ (hAP 0 (α 0) _ hF1'.1))
      (hDP_it 1 (α 1) (m1 - (a1 : ℤ) - (α 0 : ℤ)) _ (hAP 0 (α 0) _ hF1'.1) (hDP_it 0 (α 0) (m1 - (a1 : ℤ)) _ hF1'.1 hF1'.2)) q hq lam hlam
    have hY1 := hDY_it 2 (α 2) (m2 - (b1 : ℤ)) _ (hAY 1 (α 1) _ (hAY 0 (α 0) _ hG1'.1))
      (hDY_it 1 (α 1) (m2 - (b1 : ℤ)) _ (hAY 0 (α 0) _ hG1'.1) (hDY_it 0 (α 0) (m2 - (b1 : ℤ)) _ hG1'.1 hG1'.2)) q hq lam hlam
    dsimp only; unfold f1IterP f1IterY; simp only [s6DP_eq, s6DY_eq]
    rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
      show (q.1, q.2) = q from rfl, hP1, hY1]
    have hexp : lam ^ (m1 - (a1 : ℤ) - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ)) * lam ^ (m2 - (b1 : ℤ)) = lam ^ (m1 + m2 - (r : ℤ)) := by
      rw [← zpow_add₀ hlam]; congr 1
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    set cP := (s6DirD (s6DirP 2))^[α 2] ((s6DirD (s6DirP 1))^[α 1] ((s6DirD (s6DirP 0))^[α 0] (f1Piece (f1ToDrop m1 (F τ)) a1))) q
    set cY := (s6DirD (s6DirY 2))^[α 2] ((s6DirD (s6DirY 1))^[α 1] ((s6DirD (s6DirY 0))^[α 0] (f1Piece (f1ToDrop m2 (G τ)) b1))) q
    calc ((f1MultiFact α : ℂ))⁻¹ * (lam ^ (m1 - (a1 : ℤ) - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ)) * cP) * (lam ^ (m2 - (b1 : ℤ)) * cY)
        = ((f1MultiFact α : ℂ))⁻¹ * (lam ^ (m1 - (a1 : ℤ) - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ)) * lam ^ (m2 - (b1 : ℤ))) * cP * cY := by ring
      _ = lam ^ (m1 + m2 - (r : ℤ)) * (((f1MultiFact α : ℂ))⁻¹ * cP * cY) := by rw [hexp]; ring

/-- Helper: rewrite `f1ZSub P Q` as `f1ZAdd P (f1ZSmul (-1) Q)`. -/
private lemma s6Sub_eq_add_neg (P Q : F1ZSym) : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
  ext _ _ _; unfold f1ZSub f1ZAdd f1ZSmul; ring

private lemma s6ZAdd_apply (P Q : F1ZSym) (d : ℤ) (y p : F1Coord) : f1ZAdd P Q d y p = P d y p + Q d y p := rfl
private lemma s6ZSmul_apply (c : ℂ) (P : F1ZSym) (d : ℤ) (y p : F1Coord) : f1ZSmul c P d y p = c * P d y p := rfl
private lemma s6ZSub_apply (P Q : F1ZSym) (d : ℤ) (y p : F1Coord) : f1ZSub P Q d y p = P d y p - Q d y p := rfl

private lemma s6ZAssoc (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} {m n l mn nl : ℤ}
    {P Q R : F1ZSym} (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic n W Q) (hR : f1ZIsAnalytic l W R)
    (d : ℤ) (q : F1PhasePt) (hq : q ∈ W)
    (h1 : m + n = mn := by rfl) (h2 : n + l = nl := by rfl) :
    f1ZProd mn l (f1ZProd m n P Q) R d q.1 q.2 = f1ZProd m nl P (f1ZProd n l Q R) d q.1 q.2 := by
  subst h1; subst h2; have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2; exact hZP.2.2.1 W m n l P Q R hP hQ hR d q hq

/-- Helper: algebraic recombination of `Linv' ∘ R + Linv ∘ R' = [B_il, Linv ∘ R - 1]` for quadruple ODE. -/
private theorem s6Quad_combine (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} (hWo : IsOpen W) (hWc : f1IsConic W)
    {A Bil Linv Linv' R R' : F1ZSym}
    (hA_A : f1ZIsAnalytic 1 W A) (hBil_A : f1ZIsAnalytic 1 W Bil)
    (hLinv_A : f1ZIsAnalytic 0 W Linv) (hLinv'_A : f1ZIsAnalytic 0 W Linv')
    (hR_A : f1ZIsAnalytic 0 W R) (hR'_A : f1ZIsAnalytic 0 W R')
    (hLinv'_eq : f1ZEqOn W Linv' (f1ZSub (f1ZProd 1 0 Bil Linv) (f1ZProd 0 1 Linv A)))
    (hR'_eq : f1ZEqOn W R' (f1ZSub (f1ZProd 1 0 A R) (f1ZProd 0 1 R Bil)))
    (d : ℤ) (q : F1PhasePt) (hq : q ∈ W) :
    f1ZProd 0 0 Linv' R d q.1 q.2 + f1ZProd 0 0 Linv R' d q.1 q.2 =
      f1ZComm 1 0 Bil (f1ZSub (f1ZProd 0 0 Linv R) f1ZOne) d q.1 q.2 := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hBilLi_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 Bil Linv) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hBil_A hLinv_A; rwa [add_zero] at this
  have hLiA_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 Linv A) := by have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hLinv_A hA_A; rwa [zero_add] at this
  have hAR_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 A R) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hA_A hR_A; rwa [add_zero] at this
  have hRBil_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 R Bil) := by have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hR_A hBil_A; rwa [zero_add] at this
  have hD1 : f1ZProd 0 0 Linv' R d q.1 q.2 = f1ZProd 1 0 Bil (f1ZProd 0 0 Linv R) d q.1 q.2 -
      f1ZProd 0 1 Linv (f1ZProd 1 0 A R) d q.1 q.2 := by
    rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 1 0 0 (by omega) le_rfl _ _ hLinv'_A.1 hR_A.1 d q hq,
      hZP.1 W hWo 1 0 _ _ _ _ hLinv'_eq (fun _ _ _ => rfl) d q hq, s6Sub_eq_add_neg,
      hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hBilLi_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hLiA_A).2.2.2.1 r).1) d q hq]
    rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.1 1 0 W hWo (-1) _ _ (fun r => (hLiA_A.2.2.2.1 r).1) d q hq,
      s6ZSmul_apply, s6ZAssoc (mn := 1) (nl := 0) hF1 hBil_A hLinv_A hR_A d q hq,
      s6ZAssoc (mn := 1) (nl := 1) hF1 hLinv_A hA_A hR_A d q hq]; ring
  have hD2 : f1ZProd 0 0 Linv R' d q.1 q.2 = f1ZProd 0 1 Linv (f1ZProd 1 0 A R) d q.1 q.2 -
      f1ZProd 0 1 (f1ZProd 0 0 Linv R) Bil d q.1 q.2 := by
    rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 0 0 1 le_rfl (by omega) _ _ hLinv_A.1 hR'_A.1 d q hq,
      hZP.1 W hWo 0 1 _ _ _ _ (fun _ _ _ => rfl) hR'_eq d q hq, s6Sub_eq_add_neg,
      hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hAR_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hRBil_A).2.2.2.1 r).1) d q hq]
    rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.2.1 0 1 W hWo (-1) _ _ (fun r => (hRBil_A.2.2.2.1 r).1) d q hq,
      s6ZSmul_apply, ← s6ZAssoc (mn := 0) (nl := 1) hF1 hLinv_A hR_A hBil_A d q hq]; ring
  have hComm_1 : f1ZComm 1 0 Bil (f1ZProd 0 0 Linv R) d q.1 q.2 = f1ZComm 1 0 Bil (f1ZSub (f1ZProd 0 0 Linv R) f1ZOne) d q.1 q.2 := by
    have hLR_A : f1ZIsAnalytic 0 W (f1ZProd 0 0 Linv R) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hLinv_A hR_A; rwa [add_zero] at this
    have h1_A := hZA.2.1 W hWo hWc
    have hΔeq : f1ZSub (f1ZProd 0 0 Linv R) f1ZOne = f1ZAdd (f1ZProd 0 0 Linv R) (f1ZSmul (-1) f1ZOne) := by
      ext _ _ _; unfold f1ZSub f1ZAdd f1ZSmul; ring
    rw [hΔeq]; unfold f1ZComm f1ZSub
    rw [hZP.2.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hLR_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 0 (-1) _ h1_A).2.2.2.1 r).1) d q hq,
      hZP.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hLR_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 0 (-1) _ h1_A).2.2.2.1 r).1) d q hq]
    unfold f1ZAdd
    rw [hZP.2.2.2.2.2.2.2.2.1 1 0 W hWo (-1) _ _ (fun r => (h1_A.2.2.2.1 r).1) d q hq,
      hZP.2.2.2.2.2.2.2.1 0 1 W hWo (-1) _ _ (fun r => (h1_A.2.2.2.1 r).1) d q hq]
    unfold f1ZSmul
    rw [hZP.2.2.2.2.1 W 1 _ hBil_A d q hq, hZP.2.2.2.1 W 1 _ hBil_A d q hq]; ring
  rw [← hComm_1]; unfold f1ZComm f1ZSub; rw [hD1, hD2]; ring


/-- Helper: Clause (1) of Theorem F.6 (analytic relative coherent descent, triple generator,
Lemma F.5 triple units, quadruple coherence, `𝒰₁` action, and Prop 5.7 affine transport). -/
private theorem s6Clause1 (hF1 : T_f_1_local_model_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hTT : T_f_6_tube_transport_v1) (hEE : T_f_6_edge_engine_v1)
    (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
    (U : ι → Set F1PhasePt)
    (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
    (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ) :
    let B_fwd : ι → ι → ℂ → E → F1ZSym := fun i j a μ => f1OfDrop 1 (f1SkewLift (H i j a μ))
    let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j a μ =>
      f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ)
        (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
    let B_act : ι → ι → ℂ → E → F1ZSym := fun i j a μ =>
      f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ)
        (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
    let E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i j a μ =>
      f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j a
    let D_tr : ι → ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j k a μ m =>
      f4TripleAuto (φ i j a μ m) (φ j k a μ m) (φ k i a μ m)
    let R_tr : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ =>
      f4TripleGen (φ i j a μ 1) (φ j k a μ 1) (φ k i a μ 1)
        (B_act i j a μ) (B_act j k a μ) (B_act i k a μ)
    let C : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ =>
      f4NegUnitZ (fun τ => R_tr i j k τ μ) a
    (∀ i j,
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O_par i j) (fun x : ℂ × E => B_act i j x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_act i j a μ)) (f1ZSmul (-1) (B_act i j a μ))) ∧
      (i ≠ j → isFwd i j = true → ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        B_act j i a μ = f4ReverseGen (φ j i a μ 1) (B_act i j a μ))) ∧
    (∀ i j k,
      f4FamilyIsAnalytic (-1) (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O3 i j k) (fun x : ℂ × E => R_tr i j k x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O3 i j k) (f1ZAdjoint (-1) (R_tr i j k a μ)) (f1ZSmul (-1) (R_tr i j k a μ))) ∧
      (∀ m : ℤ, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ P : F1ZSym,
        f1ZIsAnalytic m (U i) P →
        (∀ q ∈ O3 i j k, f1Principal m (D_tr i j k a μ m P) q = f1Principal m P q) ∧
        (∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
          HasDerivAt (fun τ => D_tr i j k τ μ m P d q.1 q.2)
            (f1ZComm (-1) m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2) a))) ∧
    ((1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧
      f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl) ∧
    (∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym,
      f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧
      ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q) ∧
    (∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
      ∀ (Φ_c : P9Pt → P9Pt) (c_c : P9Pt → ℂˣ) (a_c τ_j : P9Pt → ℂ) (G H_g : F1ZSym),
      (∀ f : F1PhasePt → ℂ, ∀ q ∈ O i j,
        E_cl i j a μ f q = f (f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q)) →
      (∀ q ∈ O i j, f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q ∈ U j) →
      f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      (∀ z ∈ U j, f1UnitLog G z = f1InvHomLift τ_j z) →
      f1ZIsAnalytic 0 (O i j) H_g → f1FirstUnitClass (O i j) H_g →
      (∀ z ∈ O i j, f1UnitLog H_g z = f1InvHomLift a_c z) →
      f1FirstUnitClass (O i j) (f1ZProd 0 0 H_g (φ i j a μ 0 G)) ∧
      ∀ q ∈ O i j,
        f1UnitLog (φ i j a μ 0 G) q =
          (q.2 0)⁻¹ * ((c_c (f1PhaseToContact q) : ℂ) * τ_j (Φ_c (f1PhaseToContact q))) ∧
        f1UnitLog (f1ZProd 0 0 H_g (φ i j a μ 0 G)) q =
          f1InvHomLift
            (fun x => (p57AffineMap Φ_c (fun z => (c_c z)⁻¹) a_c (x, τ_j (Φ_c x))).2) q) := by
  intro B_fwd φ B_act E_cl D_tr R_tr C
  have hRa1 : 1 < R_a := hFam.1
  have hRa : 0 < R_a := by linarith
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hΩμ : IsOpen Ω_μ := hFam.2.1
  have hAntisym := hFam.2.2.1
  have hDiag := hFam.2.2.2.1
  have hAtlas := hFam.2.2.2.2.1
  have hUsec := hFam.2.2.2.2.2.1
  have hOpens := hFam.2.2.2.2.2.2.1
  have hO3par := hFam.2.2.2.2.2.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  have hComp_Upar := hFam.2.2.2.2.2.2.2.2.2.1
  have hComp_O := hFam.2.2.2.2.2.2.2.2.2.2.1
  have hComp_O3par := hFam.2.2.2.2.2.2.2.2.2.2.2.1
  have hComp_O3_cyc := hFam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hComp_O4 := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRefTripleId := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRefCocycle_Opar := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hClCocycle := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hOpar_open : ∀ i j, IsOpen (O_par i j) := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpar_conic : ∀ i j, f1IsConic (O_par i j) := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpar_sub_tgt : ∀ i j, O_par i j ⊆ O_tgt i j := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_sub_Opar : ∀ i j, O i j ⊆ O_par i j := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hOpar_sub_big : ∀ i j, O_par i j ⊆ O_big i j := fun i j =>
    (hOpar_sub_tgt i j).trans ((hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hOpens i j).2.2.2.2.2.2.2.2.2.2.1)
  have hOpar_sub_U : ∀ i j, O_par i j ⊆ U i := fun i j => (hOpar_sub_big i j).trans (hOpens i j).2.2.1
  have hComp_U : ∀ i j, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (U j) (O i j) :=
    fun i j => s6EdgeCompat_mono_tgt (hComp_Upar i j) (hAtlas.2.1 i j).1 (hAtlas.2.1 i j).2.1 (hO_sub_Opar i j)
  have hComp_O3 : ∀ i j k, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O j k) (O3 i j k) :=
    fun i j k => s6EdgeCompat_mono_tgt (hComp_O3par i j k) (hAtlas.2.2.1 i j k).1 (hAtlas.2.2.1 i j k).2.1 (hO3par i j k).2.2.2.2
  -- Edge engine instantiations for all acyclic compatibility levels:
  have hEng_Upar : ∀ i j, f4IsEdgeTransportMap R_a Ω_μ (U j) (O_par i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j => s6EdgeEngine hEE hFam i j (hAtlas.1 j).1 (hAtlas.1 j).2 (hOpar_open i j) (hOpar_conic i j) (hComp_Upar i j)
  have hEng_U : ∀ i j, f4IsEdgeTransportMap R_a Ω_μ (U j) (O i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j => s6EdgeEngine hEE hFam i j (hAtlas.1 j).1 (hAtlas.1 j).2 (hAtlas.2.1 i j).1 (hAtlas.2.1 i j).2.1 (hComp_U i j)
  have hEng_O : ∀ i j, f4IsEdgeTransportMap R_a Ω_μ (O_par j i) (O i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j => s6EdgeEngine hEE hFam i j (hOpar_open j i) (hOpar_conic j i) (hAtlas.2.1 i j).1 (hAtlas.2.1 i j).2.1 (hComp_O i j)
  have hEng_O3par : ∀ i j k, f4IsEdgeTransportMap R_a Ω_μ (O j k) (O3_par i j k) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j k => s6EdgeEngine hEE hFam i j (hAtlas.2.1 j k).1 (hAtlas.2.1 j k).2.1 (hO3par i j k).1 (hO3par i j k).2.1 (hComp_O3par i j k)
  have hEng_O3 : ∀ i j k, f4IsEdgeTransportMap R_a Ω_μ (O j k) (O3 i j k) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j k => s6EdgeEngine hEE hFam i j (hAtlas.2.1 j k).1 (hAtlas.2.1 j k).2.1 (hAtlas.2.2.1 i j k).1 (hAtlas.2.2.1 i j k).2.1 (hComp_O3 i j k)
  have hEng_O3c : ∀ i j k, f4IsEdgeTransportMap R_a Ω_μ (O3_par j k i) (O3 i j k) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j k => s6EdgeEngine hEE hFam i j (hO3par j k i).1 (hO3par j k i).2.1 (hAtlas.2.2.1 i j k).1 (hAtlas.2.2.1 i j k).2.1 (hComp_O3_cyc i j k)
  have hEng_O4 : ∀ i j k l, f4IsEdgeTransportMap R_a Ω_μ (O3 j k l) (O4 i j k l) (φ0 i j) (φ i j) (B_act i j) (E_cl i j) :=
    fun i j k l => s6EdgeEngine hEE hFam i j (hAtlas.2.2.1 j k l).1 (hAtlas.2.2.1 j k l).2.1 (hAtlas.2.2.2.1 i j k l).1 (hAtlas.2.2.2.1 i j k l).2.1 (hComp_O4 i j k l)
  -- Helper: `B_fwd i j` analytic & skew on `O_big i j` whenever `isFwd i j = true`:
  have hBfwd_sk : ∀ i j, isFwd i j = true →
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O_big i j) (fun x : ℂ × E => B_fwd i j x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O_big i j) (f1ZAdjoint 1 (B_fwd i j a μ)) (f1ZSmul (-1) (B_fwd i j a μ))) := by
    intro i j hfwd
    obtain ⟨_, hFlow, _, _⟩ := hFlows i j hfwd
    have hO_ij := hOpens i j
    have hsk := s6SkewLift_family hTT (Metric.isOpen_ball.prod hΩμ) hO_ij.1 hO_ij.2.1
      (H := fun x : ℂ × E => H i j x.1 x.2)
      (fun x hx => s6Comp_ana (f := fun y : (ℂ × E) × F1PhasePt => (y.1.1, y.1.2, y.2))
        ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩))
      (fun x hx => hFlow.2.2.2.2.2.2.2.2.2.2.1 x.1 hx.1 x.2 hx.2)
    exact ⟨hsk.1, fun a ha μ hμ => hsk.2.2 (a, μ) ⟨ha, hμ⟩⟩
  -- Helper: `f4EdgeDomainCompat ... i j (O_big j i) (O_par i j)` whenever `i ≠ j` and `isFwd i j = false`:
  have hComp_Obig_par : ∀ i j, i ≠ j → isFwd i j = false →
      f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O_big j i) (O_par i j) := by
    intro i j hij hfwd
    have hc := hComp_Upar i j
    unfold f4EdgeDomainCompat at hc ⊢; simp only [hij, hfwd, ↓reduceIte] at hc ⊢
    obtain ⟨W_mid, h1, h2, h3, h4, h5⟩ := hc
    have hO_ji := hOpens j i
    exact ⟨W_mid, h1, h2, h3, h4, fun a ha μ hμ q hq =>
      ⟨hO_ji.2.2.2.2.2.2.2.2.2.2.1 (hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h5 a ha μ hμ q hq).2), (h5 a ha μ hμ q hq).2⟩⟩
  -- **CLAUSE 1a**: `B_act i j` analytic & skew on `O_par i j` + literal reverse generator!
  have h1a : ∀ i j,
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O_par i j) (fun x : ℂ × E => B_act i j x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_act i j a μ)) (f1ZSmul (-1) (B_act i j a μ))) ∧
      (i ≠ j → isFwd i j = true → ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        B_act j i a μ = f4ReverseGen (φ j i a μ 1) (B_act i j a μ)) := by
    intro i j
    refine ⟨?_, ?_, ?_⟩
    · by_cases hij : i = j
      · have hEq : (fun x : ℂ × E => B_act i j x.1 x.2) = fun _ => f1ZZero := by
          ext x d y p; unfold B_act f4OrientedGen; simp only [hij, ↓reduceIte]
        rw [hEq]; exact s6Family_zero (Metric.isOpen_ball.prod hΩμ) (hOpar_open i j) (hOpar_conic i j)
      · by_cases hfwd : isFwd i j = true
        · have hEq : (fun x : ℂ × E => B_act i j x.1 x.2) = fun x => B_fwd i j x.1 x.2 := by
            ext x d y p; unfold B_act f4OrientedGen; simp only [hij, hfwd, ↓reduceIte]
          rw [hEq]
          exact s6Family_restrict (hBfwd_sk i j hfwd).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl
            (hOpar_open i j) (hOpar_conic i j) (hOpar_sub_big i j)
        · have hfwd_ji : isFwd j i = true := by
            have h1 := hAntisym i j hij; cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
          have hEq : (fun x : ℂ × E => B_act i j x.1 x.2) = fun x => f1ZSmul (-1) (φ i j x.1 x.2 1 (B_fwd j i x.1 x.2)) := by
            ext x d y p; unfold B_act f4OrientedGen f4ReverseGen φ; simp only [hij, hfwd, ↓reduceIte]; rfl
          rw [hEq]
          have hEng_B := s6EdgeEngine hEE hFam i j (hOpens j i).1 (hOpens j i).2.1
            (hOpar_open i j) (hOpar_conic i j) (hComp_Obig_par i j hij (Bool.eq_false_iff.mpr hfwd))
          exact s6Family_smul (-1) (hEng_B.1 1 _ (hBfwd_sk j i hfwd_ji).1)
    · intro a ha μ hμ
      by_cases hij : i = j
      · have hEq : B_act i j a μ = f1ZZero := by ext d y p; unfold B_act f4OrientedGen; simp only [hij, ↓reduceIte]
        rw [hEq]; intro d q hq
        have h1 := hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 (O_par i j) (hOpar_open i j) (hOpar_conic i j) 0 f1ZZero
          (fun _ _ _ => analyticAt_const) d q hq
        have hZ : f1ZSmul (0 : ℂ) f1ZZero = f1ZZero := by ext _ _ _; simp [f1ZSmul, f1ZZero]
        rw [hZ] at h1; rw [h1]; simp [f1ZSmul, f1ZZero]
      · by_cases hfwd : isFwd i j = true
        · have hEq : B_act i j a μ = B_fwd i j a μ := by ext d y p; unfold B_act f4OrientedGen; simp only [hij, hfwd, ↓reduceIte]
          rw [hEq]
          exact fun d q hq => (hBfwd_sk i j hfwd).2 a ha μ hμ d q (hOpar_sub_big i j hq)
        · have hfwd_ji : isFwd j i = true := by
            have h1 := hAntisym i j hij; cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
          have hEq : B_act i j a μ = f1ZSmul (-1) (φ i j a μ 1 (B_fwd j i a μ)) := by
            ext d y p; unfold B_act f4OrientedGen f4ReverseGen φ; simp only [hij, hfwd, ↓reduceIte]; rfl
          rw [hEq]
          have hEng_B := s6EdgeEngine hEE hFam i j (hOpens j i).1 (hOpens j i).2.1
            (hOpar_open i j) (hOpar_conic i j) (hComp_Obig_par i j hij (Bool.eq_false_iff.mpr hfwd))
          have hB_ji_A : f1ZIsAnalytic 1 (O_big j i) (B_fwd j i a μ) := s6Family_eval (hBfwd_sk j i hfwd_ji).1 (x := (a, μ)) ⟨ha, hμ⟩
          have hφB_A : f1ZIsAnalytic 1 (O_par i j) (φ i j a μ 1 (B_fwd j i a μ)) := (hEng_B.2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hB_ji_A
          intro d q hq
          rw [hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 (O_par i j) (hOpar_open i j) (hOpar_conic i j) (-1) _ (fun r => (hφB_A.2.2.2.1 r).1) d q hq]
          unfold f1ZSmul
          rw [← (hEng_B.2.2 a μ ha hμ).2.2.2.2.2.1 1 _ hB_ji_A d q hq,
            (hEng_B.2.2 a μ ha hμ).1 1 _ _ ((hBfwd_sk j i hfwd_ji).2 a ha μ hμ) d q hq,
            ((hEng_B.2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hB_ji_A hB_ji_A).2 d q hq]
          unfold f1ZSmul; ring
    · intro hij hfwd a ha μ hμ
      have hfwd_ji : isFwd j i = false := by
        have h1 := hAntisym i j hij; rw [hfwd] at h1; cases h2 : isFwd j i <;> simp [h2] at h1 ⊢
      ext d y p; unfold B_act f4OrientedGen φ; simp only [Ne.symm hij, hfwd_ji, hij, hfwd, ↓reduceIte]; rfl
  -- Helper: restriction of `h1a` from `O_par i j` to `O i j`:
  have h1a_O : ∀ i j,
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O i j) (fun x : ℂ × E => B_act i j x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O i j) (f1ZAdjoint 1 (B_act i j a μ)) (f1ZSmul (-1) (B_act i j a μ))) :=
    fun i j => ⟨s6Family_restrict (h1a i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl
      (hAtlas.2.1 i j).1 (hAtlas.2.1 i j).2.1 (hO_sub_Opar i j),
      fun a ha μ hμ d q hq => (h1a i j).2.1 a ha μ hμ d q (hO_sub_Opar i j hq)⟩
  -- Helper: `B_act k i = -φ k i (B_act i k)` on `O k i` for ALL `i, k`!
  have hB_rev_all : ∀ i k, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
      f1ZEqOn (O k i) (B_act k i a μ) (f1ZSmul (-1) (φ k i a μ 1 (B_act i k a μ))) := by
    intro i k a ha μ hμ
    by_cases hik : i = k
    · subst hik
      have hB0 : B_act i i a μ = f1ZZero := by ext d y p; unfold B_act f4OrientedGen; simp
      rw [hB0]; intro d q hq
      have hz : f1ZEqOn (O_par i i) f1ZZero (f1ZSmul (0 : ℂ) f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
      dsimp only [f1ZSmul]
      rw [show φ i i a μ 1 f1ZZero d q.1 q.2 = φ i i a μ 1 (f1ZSmul (0 : ℂ) f1ZOne) d q.1 q.2 from
            (hEng_O i i).2.2 a μ ha hμ |>.1 1 _ _ hz d q hq,
        ((hEng_O i i).2.2 a μ ha hμ |>.2.2.2.1 1 0 _ _
          (hZA.2.2.1 (O_par i i) 0 1 (by omega) f1ZOne (hZA.2.1 (O_par i i) (hOpar_open i i) (hOpar_conic i i)))
          (hZA.2.2.1 (O_par i i) 0 1 (by omega) f1ZOne (hZA.2.1 (O_par i i) (hOpar_open i i) (hOpar_conic i i)))).2 d q hq]
      simp [f1ZSmul, f1ZZero]
    · by_cases hfwd : isFwd i k = true
      · intro d q hq; rw [(h1a i k).2.2 hik hfwd a ha μ hμ]; rfl
      · have hfwd_ki : isFwd k i = true := by
          have h1 := hAntisym i k hik; cases h2 : isFwd k i <;> simp [h2, hfwd] at h1 ⊢
        have hBik : B_act i k a μ = f1ZSmul (-1) (φ i k a μ 1 (B_fwd k i a μ)) := by
          ext d y p; unfold B_act f4OrientedGen f4ReverseGen φ; simp only [hik, hfwd, ↓reduceIte]; rfl
        have hBki : B_act k i a μ = B_fwd k i a μ := by
          ext d y p; unfold B_act f4OrientedGen; simp only [Ne.symm hik, hfwd_ki, ↓reduceIte]
        have hEng_ik_B := s6EdgeEngine hEE hFam i k (hOpens k i).1 (hOpens k i).2.1
          (hOpar_open i k) (hOpar_conic i k) (hComp_Obig_par i k hik (Bool.eq_false_iff.mpr hfwd))
        have hφ_ik_A : f1ZIsAnalytic 1 (O_par i k) (φ i k a μ 1 (B_fwd k i a μ)) :=
          (hEng_ik_B.2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ (s6Family_eval (hBfwd_sk k i hfwd_ki).1 (x := (a, μ)) ⟨ha, hμ⟩)
        have hInv_ki : f1ZEqOn (O k i) (φ k i a μ 1 (φ i k a μ 1 (B_fwd k i a μ))) (B_fwd k i a μ) :=
          s6EdgeInv_fwd hEE hFam (Ne.symm hik) hfwd_ki ha hμ (s6Family_eval (hBfwd_sk k i hfwd_ki).1 (x := (a, μ)) ⟨ha, hμ⟩)
        intro d q hq
        unfold f1ZSmul
        rw [hBik, ((hEng_O k i).2.2 a μ ha hμ |>.2.2.2.1 1 (-1) _ _ hφ_ik_A hφ_ik_A).2 d q hq]
        unfold f1ZSmul; rw [hInv_ki d q hq, hBki]; ring
  -- Helper: `D_tr i j k` ODE on `O3 i j k` for ANY `P` analytic on `O_par i k` (hence also for `P` analytic on `U i`)!
  have hDtr_ode_Opar : ∀ i j k m μ P, μ ∈ Ω_μ → f1ZIsAnalytic m (O_par i k) P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun a => D_tr i j k a μ m P) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
        HasDerivAt (fun τ => D_tr i j k τ μ m P d q.1 q.2)
          (f1ZComm 1 m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2) a) := by
    intro i j k m μ P hμ hP
    have hP_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O_par i k) (fun _ => P) := s6Family_const Metric.isOpen_ball hP
    have hX1 := (hEng_O k i).2.1 m μ (fun _ => P) hμ hP_fam
    have hX2 := (hEng_O3par j k i).2.1 m μ (fun a => φ k i a μ m P) hμ hX1.1
    have hX3 := (hEng_O3c i j k).2.1 m μ (fun a => φ j k a μ m (φ k i a μ m P)) hμ hX2.1
    refine ⟨hX3.1, fun a ha d hdm q hq => ?_⟩
    have hd3 := hX3.2.2 a ha d hdm q hq
    -- Evaluate `deriv (fun τ => φ j k τ μ m (φ k i τ μ m P)) a` on `O3_par j k i`:
    set X1 : ℂ → F1ZSym := fun τ => φ k i τ μ m P
    set X2 : ℂ → F1ZSym := fun τ => φ j k τ μ m (X1 τ)
    have hBki_A : f1ZIsAnalytic 1 (O k i) (B_act k i a μ) := s6Family_eval (h1a_O k i).1 (x := (a, μ)) ⟨ha, hμ⟩
    have hX1a_A : f1ZIsAnalytic m (O k i) (X1 a) := s6Family_eval hX1.1 ha
    have hX2a_A : f1ZIsAnalytic m (O3_par j k i) (X2 a) := s6Family_eval hX2.1 ha
    have hX1'_eq : f1ZEqOn (O k i) (fun e y p => deriv (fun τ => X1 τ e y p) a) (f1ZComm 1 m (B_act k i a μ) (X1 a)) := by
      intro e z hz
      by_cases hem : e ≤ m
      · have hd1 := hX1.2.2 a ha e hem z hz
        have hd0 : (fun e' y' p' => deriv (fun _ : ℂ => P e' y' p') a) = f1ZZero := by ext _ _ _; simp [f1ZZero]
        rw [hd0] at hd1
        have hφ0 : φ k i a μ m f1ZZero e z.1 z.2 = 0 := by
          have hz0 : f1ZEqOn (O_par i k) f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
          rw [((hEng_O k i).2.2 a μ ha hμ).1 m _ _ hz0 e z hz,
            (((hEng_O k i).2.2 a μ ha hμ).2.2.2.1 m 0 P P hP hP).2 e z hz]; simp [f1ZSmul]
        rw [hφ0, add_zero] at hd1; exact hd1.deriv
      · dsimp only
        have hev : (fun τ => X1 τ e z.1 z.2) =ᶠ[𝓝 a] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) fun τ hτ => hX1.1.1.2.2.2.1 τ hτ e (by omega) z hz
        rw [hev.deriv_eq, deriv_const]
        exact ((hZA.2.2.2.2.2.2.2.2.2.2 (O k i) 1 m _ _ hBki_A hX1a_A).1 e (by omega) z hz).symm
    have hBjk_3 : f1ZIsAnalytic 1 (O3_par j k i) (B_act j k a μ) :=
      s6Family_eval (s6Family_restrict (h1a j k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl
        (hO3par j k i).1 (hO3par j k i).2.1 (hO3par j k i).2.2.1) (x := (a, μ)) ⟨ha, hμ⟩
    have hφBki_3 : f1ZIsAnalytic 1 (O3_par j k i) (φ j k a μ 1 (B_act k i a μ)) :=
      ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hBki_A
    have hSum_3 : f1ZIsAnalytic 1 (O3_par j k i) (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) :=
      hZA.2.2.2.1 (O3_par j k i) 1 _ _ hBjk_3 hφBki_3
    have hX2'_eq : f1ZEqOn (O3_par j k i) (fun e y p => deriv (fun τ => X2 τ e y p) a)
        (f1ZComm 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a)) := by
      intro e z hz
      by_cases hem : e ≤ m
      · dsimp only [X2, X1]; rw [(hX2.2.2 a ha e hem z hz).deriv, ((hEng_O3par j k i).2.2 a μ ha hμ).1 m _ _ hX1'_eq e z hz]
        have hComm_k : φ j k a μ m (f1ZComm 1 m (B_act k i a μ) (X1 a)) e z.1 z.2 =
            f1ZComm 1 m (φ j k a μ 1 (B_act k i a μ)) (X2 a) e z.1 z.2 := by
          have hC_A : f1ZIsAnalytic m (O k i) (f1ZComm 1 m (B_act k i a μ) (X1 a)) := by
            have h1 := hZA.2.2.2.2.2.2.2.2.2.2 (O k i) 1 m _ _ hBki_A hX1a_A
            simpa only [show (1 : ℤ) + m - 1 = m by omega] using h1
          have hEqC : f1ZComm 1 m (B_act k i a μ) (X1 a) =
              f1ZAdd (f1ZProd 1 m (B_act k i a μ) (X1 a)) (f1ZSmul (-1) (f1ZProd m 1 (X1 a) (B_act k i a μ))) := by
            ext _ _ _; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
          have hP1A := hZA.2.2.2.2.2.2.2.1 (O k i) 1 m _ _ hBki_A hX1a_A
          have hP2A : f1ZIsAnalytic (1 + m) (O k i) (f1ZProd m 1 (X1 a) (B_act k i a μ)) := by
            have := hZA.2.2.2.2.2.2.2.1 (O k i) m 1 _ _ hX1a_A hBki_A; rwa [add_comm] at this
          rw [← ((hEng_O3par j k i).2.2 a μ ha hμ).2.1 m (1 + m) _ (by omega) hC_A e z hz, hEqC,
            (((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.1 (1 + m) (-1) _ _ hP1A (hZA.2.2.2.2.1 (O k i) (1 + m) (-1) _ hP2A)).1 e z hz]
          unfold f1ZAdd
          rw [(((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.1 (1 + m) (-1) _ _ hP2A hP2A).2 e z hz,
            ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.1 1 m _ _ hBki_A hX1a_A e z hz]
          have hSw : φ j k a μ (1 + m) (f1ZProd m 1 (X1 a) (B_act k i a μ)) e z.1 z.2 =
              f1ZProd m 1 (X2 a) (φ j k a μ 1 (B_act k i a μ)) e z.1 z.2 := by
            have h1 := ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.1 m 1 _ _ hX1a_A hBki_A e z hz
            rwa [add_comm] at h1
          unfold f1ZComm f1ZSub f1ZSmul; rw [hSw]; dsimp only [X2]; ring
        rw [hComm_k]
        unfold f1ZComm f1ZSub
        rw [hZP.2.2.2.2.2.1 1 m (O3_par j k i) (hO3par j k i).1 _ _ _ (fun r => (hBjk_3.2.2.2.1 r).1) (fun r => (hφBki_3.2.2.2.1 r).1) e z hz,
          hZP.2.2.2.2.2.2.1 m 1 (O3_par j k i) (hO3par j k i).1 _ _ _ (fun r => (hBjk_3.2.2.2.1 r).1) (fun r => (hφBki_3.2.2.2.1 r).1) e z hz]
        unfold f1ZAdd; ring
      · have hev : (fun τ => X2 τ e z.1 z.2) =ᶠ[𝓝 a] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) fun τ hτ => hX2.1.1.2.2.2.1 τ hτ e (by omega) z hz
        dsimp only; rw [hev.deriv_eq, deriv_const]
        exact ((hZA.2.2.2.2.2.2.2.2.2.2 (O3_par j k i) 1 m _ _ hSum_3 hX2a_A).1 e (by omega) z hz).symm
    have hRHS_eq : f1ZComm 1 m (B_act i j a μ) (D_tr i j k a μ m P) d q.1 q.2 +
        φ i j a μ m (fun e y p => deriv (fun τ => X2 τ e y p) a) d q.1 q.2 =
        f1ZComm 1 m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2 := by
      rw [((hEng_O3c i j k).2.2 a μ ha hμ).1 m _ _ hX2'_eq d q hq]
      have hComm_i : φ i j a μ m (f1ZComm 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a)) d q.1 q.2 =
          f1ZComm 1 m (φ i j a μ 1 (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))) (D_tr i j k a μ m P) d q.1 q.2 := by
        have hC_A : f1ZIsAnalytic m (O3_par j k i) (f1ZComm 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a)) := by
          have h1 := hZA.2.2.2.2.2.2.2.2.2.2 (O3_par j k i) 1 m _ _ hSum_3 hX2a_A
          simpa only [show (1 : ℤ) + m - 1 = m by omega] using h1
        have hEqC : f1ZComm 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a) =
            f1ZAdd (f1ZProd 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a))
              (f1ZSmul (-1) (f1ZProd m 1 (X2 a) (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))))) := by
          ext _ _ _; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
        have hP1A := hZA.2.2.2.2.2.2.2.1 (O3_par j k i) 1 m _ _ hSum_3 hX2a_A
        have hP2A : f1ZIsAnalytic (1 + m) (O3_par j k i) (f1ZProd m 1 (X2 a) (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))) := by
          have := hZA.2.2.2.2.2.2.2.1 (O3_par j k i) m 1 _ _ hX2a_A hSum_3; rwa [add_comm] at this
        rw [← ((hEng_O3c i j k).2.2 a μ ha hμ).2.1 m (1 + m) _ (by omega) hC_A d q hq, hEqC,
          (((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.1 (1 + m) (-1) _ _ hP1A (hZA.2.2.2.2.1 (O3_par j k i) (1 + m) (-1) _ hP2A)).1 d q hq]
        change φ i j a μ (1 + m) (f1ZProd 1 m (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) (X2 a)) d q.1 q.2 +
            φ i j a μ (1 + m) (f1ZSmul (-1) (f1ZProd m 1 (X2 a) (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))))) d q.1 q.2 = _
        rw [(((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.1 (1 + m) (-1) _ _ hP2A hP2A).2 d q hq,
          ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.1 1 m _ _ hSum_3 hX2a_A d q hq]
        have hSw : φ i j a μ (1 + m) (f1ZProd m 1 (X2 a) (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))) d q.1 q.2 =
            f1ZProd m 1 (D_tr i j k a μ m P) (φ i j a μ 1 (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))) d q.1 q.2 := by
          have h1 := ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.1 m 1 _ _ hX2a_A hSum_3 d q hq
          rwa [add_comm] at h1
        unfold f1ZComm f1ZSub f1ZSmul; rw [hSw]; dsimp only [D_tr, f4TripleAuto, X2, X1]; ring
      rw [hComm_i]
      have hGen_eq : f1ZEqOn (O3 i j k)
          (f1ZAdd (B_act i j a μ) (φ i j a μ 1 (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))))
          (R_tr i j k a μ) := by
        intro e z hz
        change B_act i j a μ e z.1 z.2 + φ i j a μ 1 (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ))) e z.1 z.2 =
          f1ZSub (f1ZAdd (B_act i j a μ) (φ i j a μ 1 (B_act j k a μ))) (φ i j a μ 1 (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ)))) e z.1 z.2
        rw [(((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hBjk_3 hφBki_3).1 e z hz]
        unfold f1ZAdd f1ZSub
        have hBik_A : f1ZIsAnalytic 1 (O_par i k) (B_act i k a μ) := s6Family_eval (h1a i k).1 (x := (a, μ)) ⟨ha, hμ⟩
        have hφki_Bik : f1ZIsAnalytic 1 (O k i) (φ k i a μ 1 (B_act i k a μ)) :=
          ((hEng_O k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hBik_A
        have h1 : f1ZEqOn (O3_par j k i) (φ j k a μ 1 (B_act k i a μ)) (f1ZSmul (-1) (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ)))) := fun e' w hw => by
          rw [((hEng_O3par j k i).2.2 a μ ha hμ).1 1 _ _ (hB_rev_all i k a ha μ hμ) e' w hw,
            (((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hφki_Bik hφki_Bik).2 e' w hw]
        have hφjk_A : f1ZIsAnalytic 1 (O3_par j k i) (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ))) :=
          ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hφki_Bik
        rw [((hEng_O3c i j k).2.2 a μ ha hμ).1 1 _ _ h1 e z hz,
          (((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hφjk_A hφjk_A).2 e z hz]
        unfold f1ZSmul; ring
      have hBij_3 : f1ZIsAnalytic 1 (O3 i j k) (B_act i j a μ) :=
        s6Family_eval (s6Family_restrict (h1a_O i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl
          (hAtlas.2.2.1 i j k).1 (hAtlas.2.2.1 i j k).2.1 (hAtlas.2.2.1 i j k).2.2.1) (x := (a, μ)) ⟨ha, hμ⟩
      have hφSum_3 : f1ZIsAnalytic 1 (O3 i j k) (φ i j a μ 1 (f1ZAdd (B_act j k a μ) (φ j k a μ 1 (B_act k i a μ)))) :=
        ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hSum_3
      unfold f1ZComm f1ZSub
      rw [← hZP.1 (O3 i j k) (hAtlas.2.2.1 i j k).1 1 m _ _ _ _ hGen_eq (fun _ _ _ => rfl) d q hq,
        ← hZP.1 (O3 i j k) (hAtlas.2.2.1 i j k).1 m 1 _ _ _ _ (fun _ _ _ => rfl) hGen_eq d q hq,
        hZP.2.2.2.2.2.1 1 m (O3 i j k) (hAtlas.2.2.1 i j k).1 _ _ _ (fun r => (hBij_3.2.2.2.1 r).1) (fun r => (hφSum_3.2.2.2.1 r).1) d q hq,
        hZP.2.2.2.2.2.2.1 m 1 (O3 i j k) (hAtlas.2.2.1 i j k).1 _ _ _ (fun r => (hBij_3.2.2.2.1 r).1) (fun r => (hφSum_3.2.2.2.1 r).1) d q hq]
      unfold f1ZAdd; ring
    rw [← hRHS_eq]; exact hd3
  -- Helper: Principal symbol of `D_tr i j k a μ m P` equals `f1Principal m P` on `O3 i j k`!
  have hDtr_pr : ∀ i j k m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (U i) P →
      ∀ q ∈ O3 i j k, f1Principal m (D_tr i j k a μ m P) q = f1Principal m P q := by
    intro i j k m a μ P ha hμ hP q hq
    have hX1_par : f1ZIsAnalytic m (O_par k i) (φ k i a μ m P) := ((hEng_Upar k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 m P hP
    have hX1_A : f1ZIsAnalytic m (O k i) (φ k i a μ m P) := ((hEng_U k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 m P hP
    have hX2_A : f1ZIsAnalytic m (O3_par j k i) (φ j k a μ m (φ k i a μ m P)) := ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 m _ hX1_A
    have hf_ana : AnalyticOnNhd ℂ (f1Principal m (φ k i a μ m P)) (O_par k i) := by
      have hEq : f1Piece (f1ToDrop m (φ k i a μ m P)) 0 = f1Principal m (φ k i a μ m P) := by
        ext w; simp [f1Piece, f1ToDrop, f1Principal]
      exact hEq ▸ (hX1_par.2.2.2.1 0).1
    let S : F1ZSym := fun d y p => if d = m then E_cl j k a μ (f1Principal m (φ k i a μ m P)) (y, p) else φ j k a μ m (φ k i a μ m P) d y p
    have hS_eq : f1ZEqOn (O3_par j k i) (φ j k a μ m (φ k i a μ m P)) S := fun d z hz => by
      dsimp only [S]; split_ifs with hd
      · rw [hd]; exact ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.2.1 m _ hX1_A z hz
      · rfl
    have hS_A : f1ZIsAnalytic m (O3_par j k i) S := hZA.2.2.2.2.2.2.2.2.2.1 (O3_par j k i) m _ S hX2_A hS_eq
    have hpr_S : f1Principal m S = E_cl j k a μ (f1Principal m (φ k i a μ m P)) := by ext w; simp [f1Principal, S]
    have h2 : f1Principal m (D_tr i j k a μ m P) q = E_cl i j a μ (E_cl j k a μ (f1Principal m (φ k i a μ m P))) q := by
      unfold D_tr f4TripleAuto f1Principal
      rw [((hEng_O3c i j k).2.2 a μ ha hμ).1 m _ S hS_eq m q hq]
      have h3 := ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.2.2.1 m S hS_A q hq
      rwa [hpr_S] at h3
    have hcc : E_cl i j a μ (E_cl j k a μ (f1Principal m (φ k i a μ m P))) q =
        E_cl i k a μ (f1Principal m (φ k i a μ m P)) q :=
      hClCocycle i j k a ha μ hμ q hq _ hf_ana
    rw [h2, hcc]
    have h4 := ((hEng_O i k).2.2 a μ ha hμ).2.2.2.2.2.2.1 m (φ k i a μ m P) hX1_par q ((hAtlas.2.2.1 i j k).2.2.2 hq)
    rw [← h4]
    exact s6EdgeInv hEE hFam i k ha hμ hP m q ((hAtlas.2.2.1 i j k).2.2.2 hq)
  -- **CLAUSE 1b**: `R_tr i j k` has order `≤ -1`, is skew-adjoint, and drives `D_tr i j k`!
  have h1b : ∀ i j k,
      f4FamilyIsAnalytic (-1) (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O3 i j k) (fun x : ℂ × E => R_tr i j k x.1 x.2) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O3 i j k) (f1ZAdjoint (-1) (R_tr i j k a μ)) (f1ZSmul (-1) (R_tr i j k a μ))) ∧
      (∀ m : ℤ, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ P : F1ZSym,
        f1ZIsAnalytic m (U i) P →
        (∀ q ∈ O3 i j k, f1Principal m (D_tr i j k a μ m P) q = f1Principal m P q) ∧
        (∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
          HasDerivAt (fun τ => D_tr i j k τ μ m P d q.1 q.2)
            (f1ZComm (-1) m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2) a)) := by
    intro i j k
    have hO3 := hAtlas.2.2.1 i j k
    -- First: `R_tr i j k` is `f4FamilyIsAnalytic 1` and skew-adjoint of order `1` on `O3 i j k`:
    have hR1_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O3 i j k) (fun x : ℂ × E => R_tr i j k x.1 x.2) := by
      have hT1 := s6Family_restrict (h1a_O i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hO3.1 hO3.2.1 hO3.2.2.1
      have hT2 := (hEng_O3 i j k).1 1 _ (h1a_O j k).1
      have hT3 := (hEng_O3c i j k).1 1 _ ((hEng_O3par j k i).1 1 _ ((hEng_O k i).1 1 _ (h1a i k).1))
      exact s6Family_sub (s6Family_add hT1 hT2) hT3
    have hR1_skew : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
        f1ZEqOn (O3 i j k) (f1ZAdjoint 1 (R_tr i j k a μ)) (f1ZSmul (-1) (R_tr i j k a μ)) := by
      intro a ha μ hμ
      have hB1_A : f1ZIsAnalytic 1 (O3 i j k) (B_act i j a μ) :=
        s6Family_eval (s6Family_restrict (h1a_O i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hO3.1 hO3.2.1 hO3.2.2.1) (x := (a, μ)) ⟨ha, hμ⟩
      have hB2_A : f1ZIsAnalytic 1 (O3 i j k) (φ i j a μ 1 (B_act j k a μ)) :=
        ((hEng_O3 i j k).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ (s6Family_eval (h1a_O j k).1 (x := (a, μ)) ⟨ha, hμ⟩)
      have hBik_A : f1ZIsAnalytic 1 (O_par i k) (B_act i k a μ) := s6Family_eval (h1a i k).1 (x := (a, μ)) ⟨ha, hμ⟩
      have hφki_B : f1ZIsAnalytic 1 (O k i) (φ k i a μ 1 (B_act i k a μ)) := ((hEng_O k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hBik_A
      have hφjk_B : f1ZIsAnalytic 1 (O3_par j k i) (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ))) :=
        ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hφki_B
      have hB3_A : f1ZIsAnalytic 1 (O3 i j k) (D_tr i j k a μ 1 (B_act i k a μ)) :=
        ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.2.2.2 1 _ hφjk_B
      have hS1 : f1ZEqOn (O3 i j k) (f1ZAdjoint 1 (B_act i j a μ)) (f1ZSmul (-1) (B_act i j a μ)) :=
        fun d q hq => (h1a_O i j).2 a ha μ hμ d q (hO3.2.2.1 hq)
      have hS2 : f1ZEqOn (O3 i j k) (f1ZAdjoint 1 (φ i j a μ 1 (B_act j k a μ))) (f1ZSmul (-1) (φ i j a μ 1 (B_act j k a μ))) := fun d q hq => by
        rw [← ((hEng_O3 i j k).2.2 a μ ha hμ).2.2.2.2.2.1 1 _ (s6Family_eval (h1a_O j k).1 (x := (a, μ)) ⟨ha, hμ⟩) d q hq,
          ((hEng_O3 i j k).2.2 a μ ha hμ).1 1 _ _ ((h1a_O j k).2 a ha μ hμ) d q hq,
          (((hEng_O3 i j k).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ (s6Family_eval (h1a_O j k).1 (x := (a, μ)) ⟨ha, hμ⟩) (s6Family_eval (h1a_O j k).1 (x := (a, μ)) ⟨ha, hμ⟩)).2 d q hq]
      have hS3 : f1ZEqOn (O3 i j k) (f1ZAdjoint 1 (D_tr i j k a μ 1 (B_act i k a μ))) (f1ZSmul (-1) (D_tr i j k a μ 1 (B_act i k a μ))) := fun d q hq => by
        unfold D_tr f4TripleAuto
        have hSk_ki : f1ZEqOn (O k i) (f1ZAdjoint 1 (φ k i a μ 1 (B_act i k a μ))) (f1ZSmul (-1) (φ k i a μ 1 (B_act i k a μ))) := fun e w hw => by
          rw [← ((hEng_O k i).2.2 a μ ha hμ).2.2.2.2.2.1 1 _ hBik_A e w hw,
            ((hEng_O k i).2.2 a μ ha hμ).1 1 _ _ ((h1a i k).2.1 a ha μ hμ) e w hw,
            (((hEng_O k i).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hBik_A hBik_A).2 e w hw]
        have hSk_jk : f1ZEqOn (O3_par j k i) (f1ZAdjoint 1 (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ))))
            (f1ZSmul (-1) (φ j k a μ 1 (φ k i a μ 1 (B_act i k a μ)))) := fun e w hw => by
          rw [← ((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.2.2.1 1 _ hφki_B e w hw,
            ((hEng_O3par j k i).2.2 a μ ha hμ).1 1 _ _ hSk_ki e w hw,
            (((hEng_O3par j k i).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hφki_B hφki_B).2 e w hw]
        rw [← ((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.2.2.1 1 _ hφjk_B d q hq,
          ((hEng_O3c i j k).2.2 a μ ha hμ).1 1 _ _ hSk_jk d q hq,
          (((hEng_O3c i j k).2.2 a μ ha hμ).2.2.2.1 1 (-1) _ _ hφjk_B hφjk_B).2 d q hq]
      intro d q hq
      have hReq : R_tr i j k a μ = f1ZAdd (f1ZAdd (B_act i j a μ) (φ i j a μ 1 (B_act j k a μ))) (f1ZSmul (-1) (D_tr i j k a μ 1 (B_act i k a μ))) := by
        ext _ _ _; unfold R_tr f4TripleGen f1ZSub f1ZAdd f1ZSmul D_tr; ring
      rw [hReq, hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 1 (O3 i j k) hO3.1 hO3.2.1 _ _
          (fun r => ((hZA.2.2.2.1 (O3 i j k) 1 _ _ hB1_A hB2_A).2.2.2.1 r).1)
          (fun r => ((hZA.2.2.2.2.1 (O3 i j k) 1 (-1) _ hB3_A).2.2.2.1 r).1) d q hq]
      change f1ZAdjoint 1 (f1ZAdd (B_act i j a μ) (φ i j a μ 1 (B_act j k a μ))) d q.1 q.2 +
          f1ZAdjoint 1 (f1ZSmul (-1) (D_tr i j k a μ 1 (B_act i k a μ))) d q.1 q.2 = _
      rw [hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 1 (O3 i j k) hO3.1 hO3.2.1 _ _ (fun r => (hB1_A.2.2.2.1 r).1) (fun r => (hB2_A.2.2.2.1 r).1) d q hq,
        hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 (O3 i j k) hO3.1 hO3.2.1 (-1) _ (fun r => (hB3_A.2.2.2.1 r).1) d q hq]
      unfold f1ZAdd f1ZSmul; rw [hS1 d q hq, hS2 d q hq, hS3 d q hq]; unfold f1ZSmul; ring
    -- Prove `f1InFiltration (-1) (O3 i j k) (R_tr i j k a μ)`!
    have hR_fil : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, f1InFiltration (-1) (O3 i j k) (R_tr i j k a μ) := by
      intro a ha μ hμ
      have hR1_A : f1ZIsAnalytic 1 (O3 i j k) (R_tr i j k a μ) := s6Family_eval hR1_fam (x := (a, μ)) ⟨ha, hμ⟩
      -- (i) `R_tr 1 = 0` via `D_tr (y_s) = y_s` + Euler homogeneity identity!
      have hR_top : ∀ q ∈ O3 i j k, R_tr i j k a μ 1 q.1 q.2 = 0 := by
        have hDP0 : ∀ s : Fin 3, ∀ q ∈ O3 i j k, f1DP s (f1Principal 1 (R_tr i j k a μ)) q = 0 := by
          intro s q hq
          have hYs_Ui := s6CoordY_isAnalytic (hAtlas.1 i).1 (hAtlas.1 i).2 s
          have hYs_Opar := s6CoordY_isAnalytic (hOpar_open i k) (hOpar_conic i k) s
          have hd := (hDtr_ode_Opar i j k 0 μ (f1ZCoordY s) hμ hYs_Opar).2 a ha 0 le_rfl q hq
          have hConst : (fun τ => D_tr i j k τ μ 0 (f1ZCoordY s) 0 q.1 q.2) =ᶠ[𝓝 a] fun _ => q.1 s :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) fun τ hτ => by
              have h1 := hDtr_pr i j k 0 τ μ (f1ZCoordY s) hτ hμ hYs_Ui q hq
              simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h1
          have hd0 : HasDerivAt (fun τ => D_tr i j k τ μ 0 (f1ZCoordY s) 0 q.1 q.2) 0 a :=
            (hasDerivAt_const a (q.1 s)).congr_of_eventuallyEq hConst
          have hC0 : f1ZComm 1 0 (R_tr i j k a μ) (D_tr i j k a μ 0 (f1ZCoordY s)) 0 q.1 q.2 = 0 := hd.unique hd0
          have hPois := (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 (O3 i j k) 1 0 (R_tr i j k a μ) (D_tr i j k a μ 0 (f1ZCoordY s))).2 q hq
          have hEqPr : Set.EqOn (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) (fun w => w.1 s) (O3 i j k) := fun w hw => by
            have h1 := hDtr_pr i j k 0 a μ (f1ZCoordY s) ha hμ hYs_Ui w hw
            simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h1
          have hPois_ys : f1Poisson (f1Principal 1 (R_tr i j k a μ)) (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) q =
              f1DP s (f1Principal 1 (R_tr i j k a μ)) q := by
            unfold f1Poisson
            rw [Finset.sum_eq_single s]
            · have hdy : f1DY s (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) q = 1 := by
                rw [s6DY_eq, s6DirD_congr _ hO3.1 hEqPr hq]
                have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s) ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
                  ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
                unfold s6DirD; rw [hL.fderiv]; simp [s6DirY]
              have hdp : f1DP s (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) q = 0 := by
                rw [s6DP_eq, s6DirD_congr _ hO3.1 hEqPr hq]
                have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s) ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
                  ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
                unfold s6DirD; rw [hL.fderiv]; simp [s6DirP]
              rw [hdy, hdp]; ring
            · intro r _ hrs
              have hdy : f1DY r (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) q = 0 := by
                rw [s6DY_eq, s6DirD_congr _ hO3.1 hEqPr hq]
                have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s) ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
                  ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
                unfold s6DirD; rw [hL.fderiv]; simp [s6DirY, Pi.single_eq_of_ne (Ne.symm hrs)]
              have hdp : f1DP r (f1Principal 0 (D_tr i j k a μ 0 (f1ZCoordY s))) q = 0 := by
                rw [s6DP_eq, s6DirD_congr _ hO3.1 hEqPr hq]
                have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s) ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
                  ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
                unfold s6DirD; rw [hL.fderiv]; simp [s6DirP]
              rw [hdy, hdp]; ring
            · intro hnot; exact absurd (Finset.mem_univ s) hnot
          have h10 : (1 : ℤ) + 0 - 1 = 0 := by omega
          rw [h10] at hPois
          rw [← hPois_ys, ← hPois]; exact hC0
        intro q hq
        have hEqPrR : f1Piece (f1ToDrop 1 (R_tr i j k a μ)) 0 = f1Principal 1 (R_tr i j k a μ) := by
          ext w; simp [f1Piece, f1ToDrop, f1Principal]
        have hEul := hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.1 1 (O3 i j k) hO3.2.1 (f1Principal 1 (R_tr i j k a μ))
          (hEqPrR ▸ (hR1_A.2.2.2.1 0).1) (hEqPrR ▸ (hR1_A.2.2.2.1 0).2) q hq
        have hSum0 : ∑ s : Fin 3, q.2 s * f1DP s (f1Principal 1 (R_tr i j k a μ)) q = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hDP0 s q hq, mul_zero]
        rw [hSum0] at hEul; simpa [f1Principal] using hEul.symm
      -- (ii) `R_tr 0 = 0` from skew-adjointness at order `0`:
      have hR_fil0 : f1InFiltration 0 (O3 i j k) (R_tr i j k a μ) := fun d hd q hq => by
        by_cases hd1 : d = 1
        · subst hd1; exact hR_top q hq
        · exact hR1_A.1 d (by omega) q hq
      have hR_zero : ∀ q ∈ O3 i j k, R_tr i j k a μ 0 q.1 q.2 = 0 := by
        intro q hq
        have hOrd := hF1.2.2.2.2.2.2.2.2.2.1.2.1 (O3 i j k) hO3.1 hO3.2.1 0 1 (by omega) (R_tr i j k a μ) hR_fil0 0 q hq
        have hSk := hR1_skew a ha μ hμ 0 q hq
        have hR0_A : f1ZIsAnalytic 0 (O3 i j k) (R_tr i j k a μ) :=
          s6Family_eval (x := ()) (s6Family_of_filtration (by omega : (0 : ℤ) ≤ 1)
            (s6Family_const isOpen_univ hR1_A) (fun _ _ => hR_fil0)) trivial
        have hPr0 := (hF1.2.2.1 (O3 i j k) 0 0 (f1ToDrop 0 (R_tr i j k a μ)) (f1ToDrop 0 (R_tr i j k a μ)) hR0_A.2 hR0_A.2).2.2.2.2.1 q hq
        have hAdj0 : f1ZAdjoint 0 (R_tr i j k a μ) 0 q.1 q.2 = R_tr i j k a μ 0 q.1 q.2 := by
          unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
          simpa [f1ToDrop] using hPr0
        rw [hOrd, hAdj0] at hSk; unfold f1ZSmul at hSk
        have h2 : (2 : ℂ) * R_tr i j k a μ 0 q.1 q.2 = 0 := by linear_combination hSk
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      intro d hd q hq
      by_cases hd0 : d = 0
      · subst hd0; exact hR_zero q hq
      · exact hR_fil0 d (by omega) q hq
    refine ⟨s6Family_of_filtration (by omega : (-1 : ℤ) ≤ 1) hR1_fam (fun x hx => hR_fil x.1 hx.1 x.2 hx.2),
      fun a ha μ hμ d q hq => by
        rw [← hF1.2.2.2.2.2.2.2.2.2.1.2.1 (O3 i j k) hO3.1 hO3.2.1 (-1) 1 (by omega) (R_tr i j k a μ) (hR_fil a ha μ hμ) d q hq]
        exact hR1_skew a ha μ hμ d q hq,
      fun m a ha μ hμ P hP => ⟨hDtr_pr i j k m a μ P ha hμ hP, fun d hdm q hq => ?_⟩⟩
    have hP_Opar : f1ZIsAnalytic m (O_par i k) P :=
      s6ZAnalytic_restrict hP (hOpar_open i k) (hOpar_conic i k) (hOpar_sub_U i k)
    have hd := (hDtr_ode_Opar i j k m μ P hμ hP_Opar).2 a ha d hdm q hq
    have hD_fil : f1InFiltration m (O3 i j k) (D_tr i j k a μ m P) := (hDtr_ode_Opar i j k m μ P hμ hP_Opar).1.1.2.2.2.1 a ha
    have hComm_eq : f1ZComm 1 m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2 =
        f1ZComm (-1) m (R_tr i j k a μ) (D_tr i j k a μ m P) d q.1 q.2 := by
      unfold f1ZComm f1ZSub
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 (-1) 1 m m (by omega) le_rfl _ _ (hR_fil a ha μ hμ) hD_fil d q hq,
        hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 m m (-1) 1 le_rfl (by omega) _ _ hD_fil (hR_fil a ha μ hμ) d q hq]
    rwa [hComm_eq] at hd
  -- **Lemma F.5** applied to `R_tr i j k` gives `C i j k` (properties + ODE + unitarity)!
  have hF5 := fun i j k => hF4.2.2.2.2.2.2.2.1.2.1 E (Metric.ball (0 : ℂ) R_a) Ω_μ (O3 i j k) (R_tr i j k)
    (s6Ball_star hRa) (h1b i j k).1
  have hC_unit : ∀ i j k, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
      f1FirstUnitClass (O3 i j k) (C i j k a μ) ∧
      f1ZEqOn (O3 i j k) (f1ZAdjoint 0 (C i j k a μ)) (f4NegUnitInvZ (fun τ => R_tr i j k τ μ) a) ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C i j k a μ)) (C i j k a μ)) f1ZOne ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C i j k a μ) (f1ZAdjoint 0 (C i j k a μ))) f1ZOne := by
    intro i j k a ha μ hμ
    have h5 := hF5 i j k
    have hU := h5.2.2.2.2.2.2 μ hμ (fun τ hτ => (h1b i j k).2.1 τ hτ μ hμ) a ha
    exact ⟨(h5.2.2.1 a ha μ hμ).1, hU.1, hU.2.1, hU.2.2⟩
  -- Helper: `D_tr i j k a μ m Q = C_{ijk}(a) ∘ Q ∘ C_{ijk}(a)^*` on `O3 i j k` for ANY `f1ZIsAnalytic m (O_par i k) Q`!
  have hDtr_eq_AdC : ∀ i j k m a μ Q, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (O_par i k) Q →
      f1ZEqOn (O3 i j k) (D_tr i j k a μ m Q)
        (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) Q) (f1ZAdjoint 0 (C i j k a μ))) := by
    intro i j k m a μ Q ha hμ hQ
    have hO3 := hAtlas.2.2.1 i j k
    have h5 := hF5 i j k
    set L : ℂ → F1ZSym := fun τ => D_tr i j k τ μ m Q
    set Binv : ℂ → F1ZSym := fun τ => f4NegUnitInvZ (fun s => R_tr i j k s μ) τ
    set R : ℂ → F1ZSym := fun τ => f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) Q) (Binv τ)
    have hL_fam := (hDtr_ode_Opar i j k m μ Q hμ hQ).1
    have hC_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun τ => C i j k τ μ) :=
      s6Family_comp (F := fun x : ℂ × E => C i j k x.1 x.2) (g := fun τ : ℂ => (τ, μ))
        h5.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    have hBinv_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k) Binv :=
      s6Family_comp (F := fun x : ℂ × E => f4NegUnitInvZ (fun s => R_tr i j k s x.2) x.1) (g := fun τ : ℂ => (τ, μ))
        h5.2.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    have hQ_O3 : f1ZIsAnalytic m (O3 i j k) Q :=
      s6ZAnalytic_restrict hQ hO3.1 hO3.2.1 (hO3.2.2.2.trans (hO_sub_Opar i k))
    have hQ_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun _ => Q) := s6Family_const Metric.isOpen_ball hQ_O3
    have hCQ_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun τ => f1ZProd 0 m (C i j k τ μ) Q) := by
      have h := s6Prod_FA hC_fam.1 hQ_fam.1; rwa [zero_add] at h
    have hR_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k) R := by
      have h := s6Prod_FA hCQ_FA hBinv_fam.1; rwa [add_zero] at h
    have hΔ_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun τ => f1ZSub (L τ) (R τ)) :=
      ⟨Metric.isOpen_ball, hO3.1, hO3.2.1,
       fun τ hτ d hd q hq => by
         unfold f1ZSub; dsimp only [L]
         rw [show D_tr i j k τ μ m Q d q.1 q.2 = 0 from hL_fam.1.2.2.2.1 τ hτ d hd q hq, hR_FA.2.2.2.1 τ hτ d hd q hq, sub_self],
       fun r => ⟨fun x hx => ((hL_fam.1.2.2.2.2 r).1 x hx).sub ((hR_FA.2.2.2.2 r).1 x hx),
         fun τ hτ q hq c hc => by
           unfold f1ZPiece f1ZSub; dsimp only [L]
           rw [show D_tr i j k τ μ m Q (m - (r : ℤ)) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * D_tr i j k τ μ m Q (m - (r : ℤ)) q.1 q.2 from
               (hL_fam.1.2.2.2.2 r).2 τ hτ q hq c hc,
             show R τ (m - (r : ℤ)) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * R τ (m - (r : ℤ)) q.1 q.2 from
               (hR_FA.2.2.2.2 r).2 τ hτ q hq c hc]; ring⟩⟩
    -- Initial value `L 0 = Q = R 0` on `O3 i j k` (acyclic, via `hRefTripleId`!):
    have hInit : f1ZEqOn (O3 i j k) (f1ZSub (L 0) (R 0)) f1ZZero := by
      have hLoc_ij := s6EdgeCompat_ref_localOpMap hFam hμ hO3.1 hO3.2.1 (hComp_O3_cyc i j k)
      have hLoc_jk := s6EdgeCompat_ref_localOpMap hFam hμ (hO3par j k i).1 (hO3par j k i).2.1 (hComp_O3par j k i)
      have hL0 : f1ZEqOn (O3 i j k) (L 0) Q := fun d q hq => by
        unfold L D_tr f4TripleAuto
        have h1 := ((hEng_O3c i j k).2.1 m μ (fun τ => φ j k τ μ m (φ k i τ μ m Q)) hμ
          ((hEng_O3par j k i).2.1 m μ (fun τ => φ k i τ μ m Q) hμ
            ((hEng_O k i).2.1 m μ (fun _ => Q) hμ (s6Family_const Metric.isOpen_ball hQ)).1).1).2.1 d q hq
        have h2 := ((hEng_O3par j k i).2.1 m μ (fun τ => φ k i τ μ m Q) hμ
          ((hEng_O k i).2.1 m μ (fun _ => Q) hμ (s6Family_const Metric.isOpen_ball hQ)).1).2.1
        have h3 := ((hEng_O k i).2.1 m μ (fun _ => Q) hμ (s6Family_const Metric.isOpen_ball hQ)).2.1
        rw [h1, hLoc_ij.1 _ _ h2 d q hq, hLoc_ij.1 _ _ (hLoc_jk.1 _ _ h3) d q hq,
          hRefTripleId i j k m Q hQ d q hq]
      have hR0 : f1ZEqOn (O3 i j k) (R 0) Q := fun d q hq => by
        unfold R
        rw [hZP.1 (O3 i j k) hO3.1 m 0 _ Q _ f1ZOne
            (fun e z hz => (hZP.1 (O3 i j k) hO3.1 0 m _ f1ZOne Q Q (h5.2.2.2.1 μ hμ).1 (fun _ _ _ => rfl) e z hz).trans
              (hZP.2.2.2.1 (O3 i j k) m Q hQ_O3 e z hz))
            (h5.2.2.2.1 μ hμ).2 d q hq,
          hZP.2.2.2.2.1 (O3 i j k) m Q hQ_O3 d q hq]
      intro d q hq; unfold f1ZSub f1ZZero; rw [hL0 d q hq, hR0 d q hq, sub_self]
    -- ODE: `∂_a (L - R) = [R_tr, L - R]` on `O3 i j k`:
    have hODE : ∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
        HasDerivAt (fun s => f1ZSub (L s) (R s) d q.1 q.2) (f1ZComm 1 m (R_tr i j k τ μ) (f1ZSub (L τ) (R τ)) d q.1 q.2) τ := by
      intro τ hτ d hdm q hq
      have hRtr_A : f1ZIsAnalytic (-1) (O3 i j k) (R_tr i j k τ μ) := s6Family_eval (h1b i j k).1 (x := (τ, μ)) ⟨hτ, hμ⟩
      have hRtr_1A : f1ZIsAnalytic 1 (O3 i j k) (R_tr i j k τ μ) := hZA.2.2.1 (O3 i j k) (-1) 1 (by omega) _ hRtr_A
      have hC_A : f1ZIsAnalytic 0 (O3 i j k) (C i j k τ μ) := s6Family_eval hC_fam hτ
      have hB_A : f1ZIsAnalytic 0 (O3 i j k) (Binv τ) := s6Family_eval hBinv_fam hτ
      have hCQ_A : f1ZIsAnalytic m (O3 i j k) (f1ZProd 0 m (C i j k τ μ) Q) := by
        have := hZA.2.2.2.2.2.2.2.1 (O3 i j k) 0 m _ _ hC_A hQ_O3; rwa [zero_add] at this
      have hR_A : f1ZIsAnalytic m (O3 i j k) (R τ) := by
        have := hZA.2.2.2.2.2.2.2.1 (O3 i j k) m 0 _ _ hCQ_A hB_A; rwa [add_zero] at this
      have hdL := (hDtr_ode_Opar i j k m μ Q hμ hQ).2 τ hτ d hdm q hq
      have hdCQ : ∀ e : ℤ, e ≤ m → ∀ z ∈ O3 i j k,
          HasDerivAt (fun s => f1ZProd 0 m (C i j k s μ) Q e z.1 z.2)
            (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) Q e z.1 z.2) τ := fun e hem z hz => by
        have h1 := s6HasDerivAt_ZProd (G' := f1ZZero) hτ hC_fam.1 hQ_fam.1
          (fun e' he' w hw => (h5.2.2.2.2.1 τ hτ μ hμ e' he' w hw).1)
          (fun e' _ w _ => hasDerivAt_const τ (Q e' w.1 w.2)) e (by omega) z hz
        have h0 : f1ZProd 0 m (C i j k τ μ) f1ZZero e z.1 z.2 = 0 := by
          have h2 := hZP.2.2.2.2.2.2.2.2.1 0 m (O3 i j k) hO3.1 (0 : ℂ) (C i j k τ μ) f1ZZero (fun _ _ _ => analyticAt_const) e z hz
          have hZ : f1ZSmul (0 : ℂ) f1ZZero = f1ZZero := by ext _ _ _; simp [f1ZSmul, f1ZZero]
          rw [hZ] at h2; rw [h2]; simp [f1ZSmul]
        simpa only [h0, add_zero] using h1
      have hdR_raw := s6HasDerivAt_ZProd (G' := fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p))
        hτ hCQ_FA hBinv_fam.1 hdCQ
        (fun e he w hw => (h5.2.2.2.2.1 τ hτ μ hμ e he w hw).2) d (by omega) q hq
      -- Simplify `∂_a R = R_tr ∘ R - R ∘ R_tr = [R_tr, R]` via associativity + order-independence!
      have hdR_eq : f1ZProd m 0 (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) Q) (Binv τ) d q.1 q.2 +
          f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) Q) (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) d q.1 q.2 =
          f1ZComm 1 m (R_tr i j k τ μ) (R τ) d q.1 q.2 := by
        have hRC_A := hZA.2.2.2.2.2.2.2.1 (O3 i j k) (-1) 0 _ _ hRtr_A hC_A
        have hBR_A := hZA.2.2.2.2.2.2.2.1 (O3 i j k) 0 (-1) _ _ hB_A hRtr_A
        have hT1 : f1ZProd m 0 (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) Q) (Binv τ) d q.1 q.2 =
            f1ZProd 1 m (R_tr i j k τ μ) (R τ) d q.1 q.2 := by
          have h1 : f1ZEqOn (O3 i j k) (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) Q)
              (f1ZProd (-1) m (R_tr i j k τ μ) (f1ZProd 0 m (C i j k τ μ) Q)) := fun e z hz => by
            rw [hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 (-1 + 0) 0 m m (by omega) le_rfl _ _ hRC_A.1 hQ_O3.1 e z hz,
              hZP.2.2.1 (O3 i j k) (-1) 0 m _ _ _ hRtr_A hC_A hQ_O3 e z hz, zero_add]
          rw [hZP.1 (O3 i j k) hO3.1 m 0 _ _ _ _ h1 (fun _ _ _ => rfl) d q hq,
            hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 (-1 + m) m 0 0 (by omega) le_rfl _ _
              (hZA.2.2.2.2.2.2.2.1 (O3 i j k) (-1) m _ _ hRtr_A hCQ_A).1 hB_A.1 d q hq,
            hZP.2.2.1 (O3 i j k) (-1) m 0 _ _ _ hRtr_A hCQ_A hB_A d q hq, add_zero,
            ← hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 (-1) 1 m m (by omega) le_rfl _ _ hRtr_A.1 hR_A.1 d q hq]
        have hT2 : f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) Q) (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) d q.1 q.2 =
            -f1ZProd m 1 (R τ) (R_tr i j k τ μ) d q.1 q.2 := by
          have hNeg : (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) = f1ZSmul (-1) (f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ)) := by
            ext _ _ _; unfold f1ZSmul; ring
          rw [hNeg, hZP.2.2.2.2.2.2.2.2.1 m 0 (O3 i j k) hO3.1 (-1) _ _
              (fun r => ((hZA.2.2.1 (O3 i j k) (0 + -1) 0 (by omega) _ hBR_A).2.2.2.1 r).1) d q hq]
          unfold f1ZSmul
          rw [hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 m m (0 + -1) 0 le_rfl (by omega) _ _ hCQ_A.1 hBR_A.1 d q hq,
            ← hZP.2.2.1 (O3 i j k) m 0 (-1) _ _ _ hCQ_A hB_A hRtr_A d q hq, add_zero,
            ← hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 i j k) hO3.1 m m (-1) 1 le_rfl (by omega) _ _ hR_A.1 hRtr_A.1 d q hq]; ring
        rw [hT1, hT2]; unfold f1ZComm f1ZSub; ring
      rw [hdR_eq] at hdR_raw
      have hSub_comm : f1ZComm 1 m (R_tr i j k τ μ) (L τ) d q.1 q.2 - f1ZComm 1 m (R_tr i j k τ μ) (R τ) d q.1 q.2 =
          f1ZComm 1 m (R_tr i j k τ μ) (f1ZSub (L τ) (R τ)) d q.1 q.2 := by
        have hEq : f1ZSub (L τ) (R τ) = f1ZAdd (L τ) (f1ZSmul (-1) (R τ)) := by ext _ _ _; unfold f1ZSub f1ZAdd f1ZSmul; ring
        have hL_A := s6Family_eval hL_fam hτ
        rw [hEq]; unfold f1ZComm f1ZSub; rw [
          hZP.2.2.2.2.2.2.1 1 m (O3 i j k) hO3.1 _ _ _ (fun r => (hL_A.2.2.2.1 r).1)
            (fun r => ((hZA.2.2.2.2.1 (O3 i j k) m (-1) _ hR_A).2.2.2.1 r).1) d q hq,
          hZP.2.2.2.2.2.1 m 1 (O3 i j k) hO3.1 _ _ _ (fun r => (hL_A.2.2.2.1 r).1)
            (fun r => ((hZA.2.2.2.2.1 (O3 i j k) m (-1) _ hR_A).2.2.2.1 r).1) d q hq]
        unfold f1ZAdd
        rw [hZP.2.2.2.2.2.2.2.2.1 1 m (O3 i j k) hO3.1 (-1) _ _ (fun r => (hR_A.2.2.2.1 r).1) d q hq,
          hZP.2.2.2.2.2.2.2.1 m 1 (O3 i j k) hO3.1 (-1) _ _ (fun r => (hR_A.2.2.2.1 r).1) d q hq]
        unfold f1ZSmul; ring
      rw [← hSub_comm]; exact hdL.sub hdR_raw
    have hRtr_1_FA : f4FamilyIsFormalAnalytic 1 (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun τ => R_tr i j k τ μ) := by
      have h1 : f4FamilyIsAnalytic (-1) (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun τ => R_tr i j k τ μ) :=
        s6Family_comp (F := fun x : ℂ × E => R_tr i j k x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          (h1b i j k).1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
      -- Lift formal analyticity from `-1` to `1`:
      refine ⟨Metric.isOpen_ball, hO3.1, hO3.2.1, fun τ hτ d hd q hq => h1.1.2.2.2.1 τ hτ d (by omega) q hq, fun r => ?_⟩
      by_cases hr : r < 2
      · have h0 : Set.EqOn (fun x : ℂ × F1PhasePt => R_tr i j k x.1 μ (1 - (r : ℤ)) x.2.1 x.2.2) (fun _ => 0) (Metric.ball 0 R_a ×ˢ O3 i j k) :=
          fun x hx => h1.1.2.2.2.1 x.1 hx.1 (1 - (r : ℤ)) (by omega) x.2 hx.2
        exact ⟨fun x hx => (analyticAt_const (v := (0 : ℂ)) (x := x)).congr
            (Filter.eventually_of_mem ((Metric.isOpen_ball.prod hO3.1).mem_nhds hx) fun y hy => (h0 hy).symm),
          fun τ hτ q hq c hc => by
            unfold f1ZPiece; dsimp only
            rw [show R_tr i j k τ μ (1 - (r : ℤ)) q.1 (c • q.2) = 0 from h1.1.2.2.2.1 τ hτ _ (by omega) _ (hO3.2.1 q hq c hc),
              show R_tr i j k τ μ (1 - (r : ℤ)) q.1 q.2 = 0 from h1.1.2.2.2.1 τ hτ _ (by omega) q hq, mul_zero]⟩
      · have hEq : (1 : ℤ) - (r : ℤ) = (-1 : ℤ) - ((r - 2 : ℕ) : ℤ) := by omega
        rw [hEq]; exact h1.1.2.2.2.2 (r - 2)
    have hZero := s6CommODE_unique_analytic hTT hRa hRtr_1_FA hΔ_FA hInit hODE a ha
    intro d q hq
    have h1 := sub_eq_zero.mp (hZero d q hq)
    change L a d q.1 q.2 = _; rw [h1]
    exact hZP.1 (O3 i j k) hO3.1 m 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => ((hC_unit i j k a ha μ hμ).2.1 e z hz).symm) d q hq
  -- Helper: Unified triple identity on `W ⊆ O3 i j k` (used for both `O3 i j k` on `U k` and `O4 i j k l` on `O k l`!):
  have hTriple_gen : ∀ (i j k : ι) (W : Set F1PhasePt) (m : ℤ) (a : ℂ) (μ : E) (P : F1ZSym),
      IsOpen W → f1IsConic W → W ⊆ O3 i j k →
      (f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W (fun τ => φ i j τ μ m (φ j k τ μ m P)) ∧
        f1ZEqOn W (φ i j 0 μ m (φ j k 0 μ m P)) (φ0 i k P) ∧
        (∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
          HasDerivAt (fun s => φ i j s μ m (φ j k s μ m P) d q.1 q.2)
            (f1ZComm 1 m (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (φ i j τ μ m (φ j k τ μ m P)) d q.1 q.2) τ)) →
      (f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W (fun τ => φ i k τ μ m P) ∧
        f1ZEqOn W (φ i k 0 μ m P) (φ0 i k P) ∧
        (∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
          HasDerivAt (fun s => φ i k s μ m P d q.1 q.2)
            (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P) d q.1 q.2) τ)) →
      a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
      f1ZEqOn W (φ i j a μ m (φ j k a μ m P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P)) (f1ZAdjoint 0 (C i j k a μ))) := by
    intro i j k W m a μ P hWo hWc hW3 hLHS_pkg hIK_pkg ha hμ
    have hO3 := hAtlas.2.2.1 i j k
    have h5 := hF5 i j k
    obtain ⟨hL_fam, hL0, hL_ode⟩ := hLHS_pkg
    obtain ⟨hIK_fam, hIK0, hIK_ode⟩ := hIK_pkg
    set L : ℂ → F1ZSym := fun τ => φ i j τ μ m (φ j k τ μ m P)
    set Binv : ℂ → F1ZSym := fun τ => f4NegUnitInvZ (fun s => R_tr i j k s μ) τ
    set R : ℂ → F1ZSym := fun τ => f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (Binv τ)
    set K : ℂ → F1ZSym := fun τ => f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))
    have hC_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W (fun τ => C i j k τ μ) :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => C i j k x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          h5.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW3
    have hBinv_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Binv :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => f4NegUnitInvZ (fun s => R_tr i j k s x.2) x.1) (g := fun τ : ℂ => (τ, μ))
          h5.2.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW3
    have hK_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) W K :=
      s6Family_add
        (s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => B_act i j x.1 x.2) (g := fun τ : ℂ => (τ, μ))
            (h1a_O i j).1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
          Metric.isOpen_ball Set.Subset.rfl hWo hWc (hW3.trans hO3.2.2.1))
        (s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => φ i j x.1 x.2 1 (B_act j k x.1 x.2)) (g := fun τ : ℂ => (τ, μ))
            ((hEng_O3 i j k).1 1 _ (h1a_O j k).1) Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
          Metric.isOpen_ball Set.Subset.rfl hWo hWc hW3)
    have hCI_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W (fun τ => f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) := by
      have h := s6Prod_FA hC_fam.1 hIK_fam.1; rwa [zero_add] at h
    have hR_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W R := by
      have h := s6Prod_FA hCI_FA hBinv_fam.1; rwa [add_zero] at h
    have hΔ_FA : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W (fun τ => f1ZSub (L τ) (R τ)) :=
      ⟨Metric.isOpen_ball, hWo, hWc,
       fun τ hτ d hd q hq => by
         unfold f1ZSub; dsimp only
         rw [show L τ d q.1 q.2 = 0 from hL_fam.1.2.2.2.1 τ hτ d hd q hq,
           show R τ d q.1 q.2 = 0 from hR_FA.2.2.2.1 τ hτ d hd q hq, sub_self],
       fun r => ⟨fun x hx => ((hL_fam.1.2.2.2.2 r).1 x hx).sub ((hR_FA.2.2.2.2 r).1 x hx),
         fun τ hτ q hq c hc => by
           unfold f1ZPiece f1ZSub; dsimp only
           rw [show L τ (m - (r : ℤ)) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * L τ (m - (r : ℤ)) q.1 q.2 from
               (hL_fam.1.2.2.2.2 r).2 τ hτ q hq c hc,
             show R τ (m - (r : ℤ)) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * R τ (m - (r : ℤ)) q.1 q.2 from
               (hR_FA.2.2.2.2 r).2 τ hτ q hq c hc]; ring⟩⟩
    have hInit : f1ZEqOn W (f1ZSub (L 0) (R 0)) f1ZZero := fun d q hq => by
      have hIK0_A := s6Family_eval hIK_fam h0ball
      have hR0 : R 0 d q.1 q.2 = φ0 i k P d q.1 q.2 := by
        unfold R
        rw [hZP.1 W hWo m 0 _ (φ i k 0 μ m P) _ f1ZOne
            (fun e z hz => (hZP.1 W hWo 0 m _ f1ZOne _ _ (fun e' w hw => (h5.2.2.2.1 μ hμ).1 e' w (hW3 hw)) (fun _ _ _ => rfl) e z hz).trans
              (hZP.2.2.2.1 W m _ hIK0_A e z hz))
            (fun e z hz => (h5.2.2.2.1 μ hμ).2 e z (hW3 hz)) d q hq,
          hZP.2.2.2.2.1 W m _ hIK0_A d q hq, hIK0 d q hq]
      unfold f1ZSub f1ZZero; rw [show L 0 d q.1 q.2 = φ0 i k P d q.1 q.2 from hL0 d q hq, hR0, sub_self]
    have hODE : ∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
        HasDerivAt (fun s => f1ZSub (L s) (R s) d q.1 q.2) (f1ZComm 1 m (K τ) (f1ZSub (L τ) (R τ)) d q.1 q.2) τ := by
      intro τ hτ d hdm q hq
      have hRtr_A : f1ZIsAnalytic (-1) W (R_tr i j k τ μ) :=
        s6Family_eval (s6Family_restrict (h1b i j k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW3) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hRtr_1A : f1ZIsAnalytic 1 W (R_tr i j k τ μ) := hZA.2.2.1 W (-1) 1 (by omega) _ hRtr_A
      have hC_A : f1ZIsAnalytic 0 W (C i j k τ μ) := s6Family_eval hC_fam hτ
      have hB_A : f1ZIsAnalytic 0 W (Binv τ) := s6Family_eval hBinv_fam hτ
      have hIK_A : f1ZIsAnalytic m W (φ i k τ μ m P) := s6Family_eval hIK_fam hτ
      have hBik_A : f1ZIsAnalytic 1 W (B_act i k τ μ) :=
        s6Family_eval (s6Family_restrict (h1a_O i k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc (hW3.trans hO3.2.2.2)) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hCI_A : f1ZIsAnalytic m W (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) := by
        have := hZA.2.2.2.2.2.2.2.1 W 0 m _ _ hC_A hIK_A; rwa [zero_add] at this
      have hR_A : f1ZIsAnalytic m W (R τ) := by
        have := hZA.2.2.2.2.2.2.2.1 W m 0 _ _ hCI_A hB_A; rwa [add_zero] at this
      have hGen_id : f1ZEqOn W (f1ZAdd (R_tr i j k τ μ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ))) (K τ) := by
        have hD_Bik := hDtr_eq_AdC i j k 1 τ μ (B_act i k τ μ) hτ hμ (s6Family_eval (h1a i k).1 (x := (τ, μ)) ⟨hτ, hμ⟩)
        intro e z hz
        unfold f1ZAdd R_tr f4TripleGen K f1ZSub
        have h1 := hD_Bik e z (hW3 hz)
        have h2 := hZP.1 W hWo 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) _ _
          (fun _ _ _ => rfl) (fun e' w hw => (hC_unit i j k τ hτ μ hμ).2.1 e' w (hW3 hw)) e z hz
        unfold D_tr at h1; rw [h1, h2]; ring
      have hdCI : ∀ e : ℤ, e ≤ m → ∀ z ∈ W,
          HasDerivAt (fun s => f1ZProd 0 m (C i j k s μ) (φ i k s μ m P) e z.1 z.2)
            (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P) e z.1 z.2 +
             f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P)) e z.1 z.2) τ := fun e hem z hz =>
        s6HasDerivAt_ZProd hτ hC_fam.1 hIK_fam.1
          (fun e' he' w hw => (h5.2.2.2.2.1 τ hτ μ hμ e' he' w (hW3 hw)).1)
          (fun e' he' w hw => hIK_ode τ hτ e' he' w hw) e (by omega) z hz
      have hdR_raw := s6HasDerivAt_ZProd
        (F' := fun e y p => f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P) e y p +
          f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P)) e y p)
        (G' := fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p))
        hτ hCI_FA hBinv_fam.1 hdCI
        (fun e he w hw => (h5.2.2.2.2.1 τ hτ μ hμ e he w (hW3 hw)).2) d (by omega) q hq
      have hCBik_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) := by
        have h1 : f1ZIsAnalytic 1 W (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC_A hBik_A; rwa [zero_add] at this
        have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ h1 hB_A; rwa [add_zero] at this
      have hBC_1 : f1ZEqOn W (f1ZProd 0 0 (Binv τ) (C i j k τ μ)) f1ZOne := fun e z hz => (h5.2.2.1 τ hτ μ hμ).2.2.1 e z (hW3 hz)
      have hdR_eq : f1ZProd m 0
            (fun e y p => f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P) e y p +
              f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P)) e y p) (Binv τ) d q.1 q.2 +
          f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) d q.1 q.2 =
          f1ZComm 1 m (K τ) (R τ) d q.1 q.2 := by
        have hRC_A := hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRtr_A hC_A
        have hBR_A := hZA.2.2.2.2.2.2.2.1 W 0 (-1) _ _ hB_A hRtr_A
        have hComm_IK_A : f1ZIsAnalytic m W (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P)) := by
          have := hZA.2.2.2.2.2.2.2.2.2.2 W 1 m _ _ hBik_A hIK_A; simpa only [show (1 : ℤ) + m - 1 = m by omega] using this
        have hTermA_A : f1ZIsAnalytic m W (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 m _ _ (hZA.2.2.1 W (-1 + 0) 0 (by omega) _ hRC_A) hIK_A; rwa [zero_add] at this
        have hTermB_A : f1ZIsAnalytic m W (f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P))) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 m _ _ hC_A hComm_IK_A; rwa [zero_add] at this
        change f1ZProd m 0 (f1ZAdd (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P))
            (f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P)))) (Binv τ) d q.1 q.2 + _ = _
        rw [hZP.2.2.2.2.2.1 m 0 W hWo _ _ _ (fun r => (hTermA_A.2.2.2.1 r).1) (fun r => (hTermB_A.2.2.2.1 r).1) d q hq]
        unfold f1ZAdd
        have hT1 : f1ZProd m 0 (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P)) (Binv τ) d q.1 q.2 =
            f1ZProd 1 m (R_tr i j k τ μ) (R τ) d q.1 q.2 := by
          have h1 : f1ZEqOn W (f1ZProd 0 m (f1ZProd (-1) 0 (R_tr i j k τ μ) (C i j k τ μ)) (φ i k τ μ m P))
              (f1ZProd (-1) m (R_tr i j k τ μ) (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P))) := fun e z hz => by
            rw [hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo (-1 + 0) 0 m m (by omega) le_rfl _ _ hRC_A.1 hIK_A.1 e z hz,
              hZP.2.2.1 W (-1) 0 m _ _ _ hRtr_A hC_A hIK_A e z hz, zero_add]
          rw [hZP.1 W hWo m 0 _ _ _ _ h1 (fun _ _ _ => rfl) d q hq,
            hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo (-1 + m) m 0 0 (by omega) le_rfl _ _ (hZA.2.2.2.2.2.2.2.1 W (-1) m _ _ hRtr_A hCI_A).1 hB_A.1 d q hq,
            hZP.2.2.1 W (-1) m 0 _ _ _ hRtr_A hCI_A hB_A d q hq, add_zero,
            ← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo (-1) 1 m m (by omega) le_rfl _ _ hRtr_A.1 hR_A.1 d q hq]
        have hT2 : f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) d q.1 q.2 =
            -f1ZProd m 1 (R τ) (R_tr i j k τ μ) d q.1 q.2 := by
          have hNeg : (fun e y p => -(f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ) e y p)) = f1ZSmul (-1) (f1ZProd 0 (-1) (Binv τ) (R_tr i j k τ μ)) := by
            ext _ _ _; unfold f1ZSmul; ring
          rw [hNeg, hZP.2.2.2.2.2.2.2.2.1 m 0 W hWo (-1) _ _ (fun r => ((hZA.2.2.1 W (0 + -1) 0 (by omega) _ hBR_A).2.2.2.1 r).1) d q hq]
          unfold f1ZSmul
          rw [hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo m m (0 + -1) 0 le_rfl (by omega) _ _ hCI_A.1 hBR_A.1 d q hq,
            ← hZP.2.2.1 W m 0 (-1) _ _ _ hCI_A hB_A hRtr_A d q hq, add_zero,
            ← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo m m (-1) 1 le_rfl (by omega) _ _ hR_A.1 hRtr_A.1 d q hq]; ring
        have hT3 : f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P))) (Binv τ) d q.1 q.2 =
            f1ZComm 1 m (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) (R τ) d q.1 q.2 := by
          have hBP_A := hZA.2.2.2.2.2.2.2.1 W 1 m _ _ hBik_A hIK_A
          have hPB_A : f1ZIsAnalytic (1 + m) W (f1ZProd m 1 (φ i k τ μ m P) (B_act i k τ μ)) := by
            have := hZA.2.2.2.2.2.2.2.1 W m 1 _ _ hIK_A hBik_A; rwa [add_comm] at this
          have hCBik_01 : f1ZIsAnalytic 1 W (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) := by
            have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC_A hBik_A; rwa [zero_add] at this
          have hEqC : f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P) =
              f1ZAdd (f1ZProd 1 m (B_act i k τ μ) (φ i k τ μ m P)) (f1ZSmul (-1) (f1ZProd m 1 (φ i k τ μ m P) (B_act i k τ μ))) := by
            ext _ _ _; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
          have hLHS_exp : f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (f1ZComm 1 m (B_act i k τ μ) (φ i k τ μ m P))) (Binv τ) d q.1 q.2 =
              f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) (C i j k τ μ) (f1ZProd 1 m (B_act i k τ μ) (φ i k τ μ m P))) (Binv τ) d q.1 q.2 -
              f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) (C i j k τ μ) (f1ZProd m 1 (φ i k τ μ m P) (B_act i k τ μ))) (Binv τ) d q.1 q.2 := by
            rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo m (1 + m) 0 0 (by omega) le_rfl _ _ hTermB_A.1 hB_A.1 d q hq,
              hZP.1 W hWo (1 + m) 0 _ _ _ _
                (fun e z hz => (hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 0 m (1 + m) le_rfl (by omega) _ _ hC_A.1 hComm_IK_A.1 e z hz).symm)
                (fun _ _ _ => rfl) d q hq,
              hEqC,
              hZP.1 W hWo (1 + m) 0 _ _ _ _
                (hZP.2.2.2.2.2.2.1 0 (1 + m) W hWo _ _ _ (fun r => (hBP_A.2.2.2.1 r).1)
                  (fun r => ((hZA.2.2.2.2.1 W (1 + m) (-1) _ hPB_A).2.2.2.1 r).1))
                (fun _ _ _ => rfl) d q hq,
              hZP.2.2.2.2.2.1 (1 + m) 0 W hWo _ _ _
                (fun r => ((by have := hZA.2.2.2.2.2.2.2.1 W 0 (1 + m) _ _ hC_A hBP_A; rwa [zero_add] at this : f1ZIsAnalytic (1 + m) W _).2.2.2.1 r).1)
                (fun r => ((by have := hZA.2.2.2.2.2.2.2.1 W 0 (1 + m) _ _ hC_A (hZA.2.2.2.2.1 W (1 + m) (-1) _ hPB_A); rwa [zero_add] at this : f1ZIsAnalytic (1 + m) W _).2.2.2.1 r).1) d q hq]
            unfold f1ZAdd
            rw [hZP.1 W hWo (1 + m) 0 _ _ _ _ (hZP.2.2.2.2.2.2.2.2.1 0 (1 + m) W hWo (-1) _ _ (fun r => (hPB_A.2.2.2.1 r).1)) (fun _ _ _ => rfl) d q hq,
              hZP.2.2.2.2.2.2.2.1 (1 + m) 0 W hWo (-1) _ _
                (fun r => ((by have := hZA.2.2.2.2.2.2.2.1 W 0 (1 + m) _ _ hC_A hPB_A; rwa [zero_add] at this : f1ZIsAnalytic (1 + m) W _).2.2.2.1 r).1) d q hq]
            unfold f1ZSmul; ring
          have hP1_eq : f1ZProd 1 m (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) (R τ) d q.1 q.2 =
              f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) (C i j k τ μ) (f1ZProd 1 m (B_act i k τ μ) (φ i k τ μ m P))) (Binv τ) d q.1 q.2 := by
            rw [show f1ZProd 1 m (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) (R τ) d q.1 q.2 =
                f1ZProd (1 + 0) m (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) (R τ) d q.1 q.2 by rfl,
              hZP.2.2.1 W 1 0 m _ _ _ hCBik_01 hB_A hR_A d q hq]
            have hMid : f1ZEqOn W (f1ZProd 0 m (Binv τ) (R τ)) (f1ZProd m 0 (φ i k τ μ m P) (Binv τ)) := fun e z hz => by
              unfold R
              rw [show f1ZProd 0 m (Binv τ) (f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (Binv τ)) e z.1 z.2 =
                  f1ZProd 0 (m + 0) (Binv τ) (f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (Binv τ)) e z.1 z.2 by rw [add_zero],
                ← hZP.2.2.1 W 0 m 0 _ _ _ hB_A hCI_A hB_A e z hz,
                hZP.1 W hWo (0 + m) 0 _ _ _ _
                  (fun e' w hw => by
                    rw [show f1ZProd 0 m (Binv τ) (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) e' w.1 w.2 =
                        f1ZProd 0 (0 + m) (Binv τ) (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) e' w.1 w.2 by rw [zero_add],
                      ← hZP.2.2.1 W 0 0 m _ _ _ hB_A hC_A hIK_A e' w hw,
                      hZP.1 W hWo (0 + 0) m _ f1ZOne _ _ hBC_1 (fun _ _ _ => rfl) e' w hw, zero_add,
                      hZP.2.2.2.1 W m _ hIK_A e' w hw])
                  (fun _ _ _ => rfl) e z hz, zero_add]
            rw [show f1ZProd 1 (0 + m) (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (f1ZProd 0 m (Binv τ) (R τ)) d q.1 q.2 =
                f1ZProd 1 m (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (f1ZProd 0 m (Binv τ) (R τ)) d q.1 q.2 by rw [zero_add],
              hZP.1 W hWo 1 m _ _ _ _ (fun _ _ _ => rfl) hMid d q hq,
              show f1ZProd 1 m (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (f1ZProd m 0 (φ i k τ μ m P) (Binv τ)) d q.1 q.2 =
                f1ZProd 1 (m + 0) (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (f1ZProd m 0 (φ i k τ μ m P) (Binv τ)) d q.1 q.2 by rw [add_zero],
              ← hZP.2.2.1 W 1 m 0 _ _ _ hCBik_01 hIK_A hB_A d q hq,
              hZP.1 W hWo (1 + m) 0 _ _ _ _
                (fun e z hz => by
                  rw [show f1ZProd 1 m (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (φ i k τ μ m P) e z.1 z.2 =
                      f1ZProd (0 + 1) m (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (φ i k τ μ m P) e z.1 z.2 by rw [zero_add],
                    hZP.2.2.1 W 0 1 m _ _ _ hC_A hBik_A hIK_A e z hz])
                (fun _ _ _ => rfl) d q hq]
          have hP2_eq : f1ZProd m 1 (R τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) d q.1 q.2 =
              f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) (C i j k τ μ) (f1ZProd m 1 (φ i k τ μ m P) (B_act i k τ μ))) (Binv τ) d q.1 q.2 := by
            unfold R
            rw [show f1ZProd m 1 (f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (Binv τ))
                  (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) d q.1 q.2 =
                f1ZProd (m + 0) 1 (f1ZProd m 0 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (Binv τ))
                  (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) d q.1 q.2 by rw [add_zero],
              hZP.2.2.1 W m 0 1 _ _ _ hCI_A hB_A hCBik_A d q hq]
            have hMid : f1ZEqOn W (f1ZProd 0 1 (Binv τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)))
                (f1ZProd 1 0 (B_act i k τ μ) (Binv τ)) := fun e z hz => by
              rw [show f1ZProd 0 1 (Binv τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) e z.1 z.2 =
                  f1ZProd 0 (1 + 0) (Binv τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ)) e z.1 z.2 by rw [add_zero],
                ← hZP.2.2.1 W 0 1 0 _ _ _ hB_A hCBik_01 hB_A e z hz,
                hZP.1 W hWo (0 + 1) 0 _ _ _ _
                  (fun e' w hw => by
                    rw [show f1ZProd 0 1 (Binv τ) (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) e' w.1 w.2 =
                        f1ZProd 0 (0 + 1) (Binv τ) (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) e' w.1 w.2 by rw [zero_add],
                      ← hZP.2.2.1 W 0 0 1 _ _ _ hB_A hC_A hBik_A e' w hw,
                      hZP.1 W hWo (0 + 0) 1 _ f1ZOne _ _ hBC_1 (fun _ _ _ => rfl) e' w hw, zero_add,
                      hZP.2.2.2.1 W 1 _ hBik_A e' w hw])
                  (fun _ _ _ => rfl) e z hz, zero_add]
            rw [show f1ZProd m (0 + 1) (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P))
                  (f1ZProd 0 1 (Binv τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ))) d q.1 q.2 =
                f1ZProd m 1 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P))
                  (f1ZProd 0 1 (Binv τ) (f1ZProd 1 0 (f1ZProd 0 1 (C i j k τ μ) (B_act i k τ μ)) (Binv τ))) d q.1 q.2 by rw [zero_add],
              hZP.1 W hWo m 1 _ _ _ _ (fun _ _ _ => rfl) hMid d q hq,
              show f1ZProd m 1 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (f1ZProd 1 0 (B_act i k τ μ) (Binv τ)) d q.1 q.2 =
                f1ZProd m (1 + 0) (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (f1ZProd 1 0 (B_act i k τ μ) (Binv τ)) d q.1 q.2 by rw [add_zero],
              ← hZP.2.2.1 W m 1 0 _ _ _ hCI_A hBik_A hB_A d q hq]
            have hSw : f1ZProd (m + 1) 0 (f1ZProd m 1 (f1ZProd 0 m (C i j k τ μ) (φ i k τ μ m P)) (B_act i k τ μ)) (Binv τ) d q.1 q.2 =
                f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) (C i j k τ μ) (f1ZProd m 1 (φ i k τ μ m P) (B_act i k τ μ))) (Binv τ) d q.1 q.2 := by
              have h1 := hZP.2.2.1 W 0 m 1 _ _ _ hC_A hIK_A hBik_A
              rw [show m + 1 = 1 + m by omega] at h1 ⊢
              exact hZP.1 W hWo (1 + m) 0 _ _ _ _ (fun e z hz => by simpa [add_comm] using h1 e z hz) (fun _ _ _ => rfl) d q hq
            exact hSw
          rw [hLHS_exp]; unfold f1ZComm f1ZSub; rw [hP1_eq, hP2_eq]
        rw [hT1, hT2, hT3]
        unfold f1ZComm f1ZSub
        rw [← hZP.1 W hWo 1 m _ _ _ _ hGen_id (fun _ _ _ => rfl) d q hq,
          ← hZP.1 W hWo m 1 _ _ _ _ (fun _ _ _ => rfl) hGen_id d q hq,
          hZP.2.2.2.2.2.1 1 m W hWo _ _ _ (fun r => (hRtr_1A.2.2.2.1 r).1) (fun r => (hCBik_A.2.2.2.1 r).1) d q hq,
          hZP.2.2.2.2.2.2.1 m 1 W hWo _ _ _ (fun r => (hRtr_1A.2.2.2.1 r).1) (fun r => (hCBik_A.2.2.2.1 r).1) d q hq]
        unfold f1ZAdd; ring
      rw [hdR_eq] at hdR_raw
      have hSub_comm : f1ZComm 1 m (K τ) (L τ) d q.1 q.2 - f1ZComm 1 m (K τ) (R τ) d q.1 q.2 =
          f1ZComm 1 m (K τ) (f1ZSub (L τ) (R τ)) d q.1 q.2 := by
        have hEq : f1ZSub (L τ) (R τ) = f1ZAdd (L τ) (f1ZSmul (-1) (R τ)) := by ext _ _ _; unfold f1ZSub f1ZAdd f1ZSmul; ring
        have hL_A := s6Family_eval hL_fam hτ
        rw [hEq]; unfold f1ZComm f1ZSub; rw [
          hZP.2.2.2.2.2.2.1 1 m W hWo _ _ _ (fun r => (hL_A.2.2.2.1 r).1)
            (fun r => ((hZA.2.2.2.2.1 W m (-1) _ hR_A).2.2.2.1 r).1) d q hq,
          hZP.2.2.2.2.2.1 m 1 W hWo _ _ _ (fun r => (hL_A.2.2.2.1 r).1)
            (fun r => ((hZA.2.2.2.2.1 W m (-1) _ hR_A).2.2.2.1 r).1) d q hq]
        unfold f1ZAdd
        rw [hZP.2.2.2.2.2.2.2.2.1 1 m W hWo (-1) _ _ (fun r => (hR_A.2.2.2.1 r).1) d q hq,
          hZP.2.2.2.2.2.2.2.1 m 1 W hWo (-1) _ _ (fun r => (hR_A.2.2.2.1 r).1) d q hq]
        unfold f1ZSmul; ring
      rw [← hSub_comm]; exact (hL_ode τ hτ d hdm q hq).sub hdR_raw
    have hZero := s6CommODE_unique_analytic hTT hRa hK_fam.1 hΔ_FA hInit hODE a ha
    intro d q hq
    have h1 := sub_eq_zero.mp (hZero d q hq)
    change L a d q.1 q.2 = _; rw [h1]
    exact hZP.1 W hWo m 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => ((hC_unit i j k a ha μ hμ).2.1 e z (hW3 hz)).symm) d q hq
  -- Helper: Composite ODE package for `φ i j ∘ φ j k` on `W_out` (reused for `O3`, `O3/O_par`, and `O4`!):
  have hComp_pkg : ∀ (i j k : ι) (V W_mid W_out : Set F1PhasePt) (m : ℤ) (μ : E) (P : F1ZSym),
      IsOpen V → f1IsConic V → IsOpen W_mid → f1IsConic W_mid → IsOpen W_out → f1IsConic W_out →
      W_mid ⊆ O_par j k → W_out ⊆ O3 i j k →
      f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ j k V W_mid →
      f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j W_mid W_out →
      f1ZEqOn W_out (φ0 i j (φ0 j k P)) (φ0 i k P) →
      f1IsLocalOpMap W_mid W_out (φ0 i j) (E0 i j) →
      μ ∈ Ω_μ → f1ZIsAnalytic m V P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_out (fun τ => φ i j τ μ m (φ j k τ μ m P)) ∧
      f1ZEqOn W_out (φ i j 0 μ m (φ j k 0 μ m P)) (φ0 i k P) ∧
      (∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_out,
        HasDerivAt (fun s => φ i j s μ m (φ j k s μ m P) d q.1 q.2)
          (f1ZComm 1 m (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (φ i j τ μ m (φ j k τ μ m P)) d q.1 q.2) τ) := by
    intro i j k V W_mid W_out m μ P hVo hVc hMo hMc hWo hWc hM_jk hW3 hC_jk hC_ij hφ0_coc hφ0_loc hμ hP
    have hE1 := s6EdgeEngine hEE hFam j k hVo hVc hMo hMc hC_jk
    have hE2 := s6EdgeEngine hEE hFam i j hMo hMc hWo hWc hC_ij
    have h1 := hE1.2.1 m μ (fun _ => P) hμ (s6Family_const Metric.isOpen_ball hP)
    have h2 := hE2.2.1 m μ (fun τ => φ j k τ μ m P) hμ h1.1
    refine ⟨h2.1, fun d q hq => (h2.2.1 d q hq).trans ((hφ0_loc.1 _ _ h1.2.1 d q hq).trans (hφ0_coc d q hq)), fun τ hτ d hdm q hq => ?_⟩
    have hd2 := h2.2.2 τ hτ d hdm q hq
    set X1 : ℂ → F1ZSym := fun s => φ j k s μ m P
    have hX1'_eq : f1ZEqOn W_mid (fun e y p => deriv (fun s => X1 s e y p) τ) (f1ZComm 1 m (B_act j k τ μ) (X1 τ)) := by
      intro e z hz
      by_cases hem : e ≤ m
      · have hd1 := h1.2.2 τ hτ e hem z hz
        have hd0 : (fun e' y' p' => deriv (fun _ : ℂ => P e' y' p') τ) = f1ZZero := by ext _ _ _; simp [f1ZZero]
        rw [hd0] at hd1
        have hφ0z : φ j k τ μ m f1ZZero e z.1 z.2 = 0 := by
          have hz0 : f1ZEqOn V f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
          have hEq1 : φ j k τ μ m f1ZZero e z.1 z.2 = φ j k τ μ m (f1ZSmul (0 : ℂ) P) e z.1 z.2 := (hE1.2.2 τ μ hτ hμ).1 m _ _ hz0 e z hz
          have hEq2 : φ j k τ μ m (f1ZSmul (0 : ℂ) P) e z.1 z.2 = f1ZSmul (0 : ℂ) (φ j k τ μ m P) e z.1 z.2 := ((hE1.2.2 τ μ hτ hμ).2.2.2.1 m 0 P P hP hP).2 e z hz
          rw [hEq1, hEq2]; simp [f1ZSmul]
        have hd1' : HasDerivAt (fun s => X1 s e z.1 z.2) (f1ZComm 1 m (B_act j k τ μ) (X1 τ) e z.1 z.2 + φ j k τ μ m f1ZZero e z.1 z.2) τ := hd1
        rw [hφ0z, add_zero] at hd1'; exact hd1'.deriv
      · have hev : (fun s => X1 s e z.1 z.2) =ᶠ[𝓝 τ] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun s hs => h1.1.1.2.2.2.1 s hs e (by omega) z hz
        dsimp only; rw [hev.deriv_eq, deriv_const]; exact ((hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 W_mid 1 m _ _).1 e (by omega) z hz).symm
    have hBjk_M : f1ZIsAnalytic 1 W_mid (B_act j k τ μ) :=
      s6Family_eval (s6Family_restrict (h1a j k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hMo hMc hM_jk) (x := (τ, μ)) ⟨hτ, hμ⟩
    have hX1_M : f1ZIsAnalytic m W_mid (X1 τ) := s6Family_eval h1.1 hτ
    have hComm_eq : φ i j τ μ m (fun e y p => deriv (fun s => X1 s e y p) τ) d q.1 q.2 =
        f1ZComm 1 m (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ m (X1 τ)) d q.1 q.2 := by
      have hE2_m : φ i j τ μ m (fun e y p => deriv (fun s => X1 s e y p) τ) d q.1 q.2 =
          φ i j τ μ m (f1ZComm 1 m (B_act j k τ μ) (X1 τ)) d q.1 q.2 := (hE2.2.2 τ μ hτ hμ).1 m _ _ hX1'_eq d q hq
      have hCA : f1ZIsAnalytic m W_mid (f1ZComm 1 m (B_act j k τ μ) (X1 τ)) := by
        have := hZA.2.2.2.2.2.2.2.2.2.2 W_mid 1 m _ _ hBjk_M hX1_M; simpa only [show (1 : ℤ) + m - 1 = m by omega] using this
      have hEqC : f1ZComm 1 m (B_act j k τ μ) (X1 τ) =
          f1ZAdd (f1ZProd 1 m (B_act j k τ μ) (X1 τ)) (f1ZSmul (-1) (f1ZProd m 1 (X1 τ) (B_act j k τ μ))) := by
        ext _ _ _; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
      have hP1A := hZA.2.2.2.2.2.2.2.1 W_mid 1 m _ _ hBjk_M hX1_M
      have hP2A : f1ZIsAnalytic (1 + m) W_mid (f1ZProd m 1 (X1 τ) (B_act j k τ μ)) := by
        have := hZA.2.2.2.2.2.2.2.1 W_mid m 1 _ _ hX1_M hBjk_M; rwa [add_comm] at this
      have hE2_up : φ i j τ μ (1 + m) (f1ZComm 1 m (B_act j k τ μ) (X1 τ)) d q.1 q.2 =
          φ i j τ μ m (f1ZComm 1 m (B_act j k τ μ) (X1 τ)) d q.1 q.2 := (hE2.2.2 τ μ hτ hμ).2.1 m (1 + m) _ (by omega) hCA d q hq
      have hE2_add : φ i j τ μ (1 + m) (f1ZAdd (f1ZProd 1 m (B_act j k τ μ) (X1 τ)) (f1ZSmul (-1) (f1ZProd m 1 (X1 τ) (B_act j k τ μ)))) d q.1 q.2 =
          f1ZAdd (φ i j τ μ (1 + m) (f1ZProd 1 m (B_act j k τ μ) (X1 τ))) (φ i j τ μ (1 + m) (f1ZSmul (-1) (f1ZProd m 1 (X1 τ) (B_act j k τ μ)))) d q.1 q.2 :=
        ((hE2.2.2 τ μ hτ hμ).2.2.2.1 (1 + m) (-1) _ _ hP1A (hZA.2.2.2.2.1 W_mid (1 + m) (-1) _ hP2A)).1 d q hq
      have hE2_sm : φ i j τ μ (1 + m) (f1ZSmul (-1) (f1ZProd m 1 (X1 τ) (B_act j k τ μ))) d q.1 q.2 =
          f1ZSmul (-1) (φ i j τ μ (1 + m) (f1ZProd m 1 (X1 τ) (B_act j k τ μ))) d q.1 q.2 :=
        ((hE2.2.2 τ μ hτ hμ).2.2.2.1 (1 + m) (-1) _ _ hP2A hP2A).2 d q hq
      have hE2_p1 : φ i j τ μ (1 + m) (f1ZProd 1 m (B_act j k τ μ) (X1 τ)) d q.1 q.2 =
          f1ZProd 1 m (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ m (X1 τ)) d q.1 q.2 :=
        (hE2.2.2 τ μ hτ hμ).2.2.2.2.1 1 m _ _ hBjk_M hX1_M d q hq
      rw [hE2_m, ← hE2_up, hEqC, hE2_add]
      unfold f1ZAdd
      rw [hE2_sm, hE2_p1]
      have hSw : φ i j τ μ (1 + m) (f1ZProd m 1 (X1 τ) (B_act j k τ μ)) d q.1 q.2 =
          f1ZProd m 1 (φ i j τ μ m (X1 τ)) (φ i j τ μ 1 (B_act j k τ μ)) d q.1 q.2 := by
        have h := (hE2.2.2 τ μ hτ hμ).2.2.2.2.1 m 1 _ _ hX1_M hBjk_M d q hq; rwa [add_comm] at h
      unfold f1ZComm f1ZSub f1ZSmul; rw [hSw]; ring
    have hBij_W : f1ZIsAnalytic 1 W_out (B_act i j τ μ) :=
      s6Family_eval (s6Family_restrict (h1a_O i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc (hW3.trans (hAtlas.2.2.1 i j k).2.2.1)) (x := (τ, μ)) ⟨hτ, hμ⟩
    have hφBjk_W : f1ZIsAnalytic 1 W_out (φ i j τ μ 1 (B_act j k τ μ)) := (hE2.2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBjk_M
    have hAdd_comm : f1ZComm 1 m (B_act i j τ μ) (φ i j τ μ m (X1 τ)) d q.1 q.2 +
        f1ZComm 1 m (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ m (X1 τ)) d q.1 q.2 =
        f1ZComm 1 m (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (φ i j τ μ m (X1 τ)) d q.1 q.2 := by
      unfold f1ZComm f1ZSub
      rw [hZP.2.2.2.2.2.1 1 m W_out hWo _ _ _ (fun r => (hBij_W.2.2.2.1 r).1) (fun r => (hφBjk_W.2.2.2.1 r).1) d q hq,
        hZP.2.2.2.2.2.2.1 m 1 W_out hWo _ _ _ (fun r => (hBij_W.2.2.2.1 r).1) (fun r => (hφBjk_W.2.2.2.1 r).1) d q hq]
      unfold f1ZAdd; ring
    have hd2' : HasDerivAt (fun s => φ i j s μ m (φ j k s μ m P) d q.1 q.2)
        (f1ZComm 1 m (B_act i j τ μ) (φ i j τ μ m (X1 τ)) d q.1 q.2 +
          φ i j τ μ m (fun e y p => deriv (fun s => X1 s e y p) τ) d q.1 q.2) τ := hd2
    rw [hComm_eq, hAdd_comm] at hd2'; exact hd2'
  -- Instantiate `hTriple_gen` on `O3 i j k` (for `U k`) AND on `O4 i j k l` (for `O k l`)!
  have hTriple_O3 : ∀ i j k m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (U k) P →
      f1ZEqOn (O3 i j k) (φ i j a μ m (φ j k a μ m P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P)) (f1ZAdjoint 0 (C i j k a μ))) := by
    intro i j k m a μ P ha hμ hP
    have hO3 := hAtlas.2.2.1 i j k
    have hLHS := hComp_pkg i j k (U k) (O j k) (O3 i j k) m μ P
      (hAtlas.1 k).1 (hAtlas.1 k).2 (hAtlas.2.1 j k).1 (hAtlas.2.1 j k).2.1 hO3.1 hO3.2.1 (hO_sub_Opar j k) Set.Subset.rfl
      (hComp_U j k) (hComp_O3 i j k) (hAtlas.2.2.2.2.2.2.2.2.1 i j k m P hP) (hAtlas.2.2.2.2.2.1 i j k) hμ hP
    have hIK_raw := (hEng_U i k).2.1 m μ (fun _ => P) hμ (s6Family_const Metric.isOpen_ball hP)
    refine hTriple_gen i j k (O3 i j k) m a μ P hO3.1 hO3.2.1 Set.Subset.rfl hLHS
      ⟨s6Family_restrict hIK_raw.1 Metric.isOpen_ball Set.Subset.rfl hO3.1 hO3.2.1 hO3.2.2.2,
       fun d q hq => hIK_raw.2.1 d q (hO3.2.2.2 hq), fun τ hτ d hdm q hq => ?_⟩ ha hμ
    have hd := hIK_raw.2.2 τ hτ d hdm q (hO3.2.2.2 hq)
    have hd0 : (fun e' y' p' => deriv (fun _ : ℂ => P e' y' p') τ) = f1ZZero := by ext _ _ _; simp [f1ZZero]
    rw [hd0] at hd
    have hφ0z : φ i k τ μ m f1ZZero d q.1 q.2 = 0 := by
      have hz0 : f1ZEqOn (U k) f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
      rw [((hEng_U i k).2.2 τ μ hτ hμ).1 m _ _ hz0 d q (hO3.2.2.2 hq),
        (((hEng_U i k).2.2 τ μ hτ hμ).2.2.2.1 m 0 P P hP hP).2 d q (hO3.2.2.2 hq)]; simp [f1ZSmul]
    rwa [hφ0z, add_zero] at hd
  have hTriple_O3_Opar : ∀ i j k m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (O_par k i) P →
      f1ZEqOn (O3 i j k) (φ i j a μ m (φ j k a μ m P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P)) (f1ZAdjoint 0 (C i j k a μ))) := by
    intro i j k m a μ P ha hμ hP
    have hO3 := hAtlas.2.2.1 i j k
    have hP_Oki : f1ZIsAnalytic m (O k i) P :=
      s6ZAnalytic_restrict hP (hAtlas.2.1 k i).1 (hAtlas.2.1 k i).2.1 (hO_sub_Opar k i)
    have hLoc_ij := s6EdgeCompat_ref_localOpMap hFam hμ hO3.1 hO3.2.1 (hComp_O3_cyc i j k)
    have hLHS := hComp_pkg i j k (O k i) (O3_par j k i) (O3 i j k) m μ P
      (hAtlas.2.1 k i).1 (hAtlas.2.1 k i).2.1 (hO3par j k i).1 (hO3par j k i).2.1 hO3.1 hO3.2.1
      (hO3par j k i).2.2.1 Set.Subset.rfl (hComp_O3par j k i) (hComp_O3_cyc i j k)
      (hRefCocycle_Opar i j k m P hP) hLoc_ij hμ hP_Oki
    have hIK_raw := (hEng_O i k).2.1 m μ (fun _ => P) hμ (s6Family_const Metric.isOpen_ball hP)
    refine hTriple_gen i j k (O3 i j k) m a μ P hO3.1 hO3.2.1 Set.Subset.rfl hLHS
      ⟨s6Family_restrict hIK_raw.1 Metric.isOpen_ball Set.Subset.rfl hO3.1 hO3.2.1 hO3.2.2.2,
       fun d q hq => hIK_raw.2.1 d q (hO3.2.2.2 hq), fun τ hτ d hdm q hq => ?_⟩ ha hμ
    have hd := hIK_raw.2.2 τ hτ d hdm q (hO3.2.2.2 hq)
    have hd0 : (fun e' y' p' => deriv (fun _ : ℂ => P e' y' p') τ) = f1ZZero := by ext _ _ _; simp [f1ZZero]
    rw [hd0] at hd
    have hφ0z : φ i k τ μ m f1ZZero d q.1 q.2 = 0 := by
      have hz0 : f1ZEqOn (O_par k i) f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
      rw [((hEng_O i k).2.2 τ μ hτ hμ).1 m _ _ hz0 d q (hO3.2.2.2 hq),
        (((hEng_O i k).2.2 τ μ hτ hμ).2.2.2.1 m 0 P P hP hP).2 d q (hO3.2.2.2 hq)]; simp [f1ZSmul]
    rwa [hφ0z, add_zero] at hd
  have hTriple_O4 : ∀ i j k l m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (O k l) P →
      f1ZEqOn (O4 i j k l) (φ i j a μ m (φ j k a μ m P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P)) (f1ZAdjoint 0 (C i j k a μ))) := by
    intro i j k l m a μ P ha hμ hP
    have hO4 := hAtlas.2.2.2.1 i j k l
    have hLHS := hComp_pkg i j k (O k l) (O3 j k l) (O4 i j k l) m μ P
      (hAtlas.2.1 k l).1 (hAtlas.2.1 k l).2.1 (hAtlas.2.2.1 j k l).1 (hAtlas.2.2.1 j k l).2.1 hO4.1 hO4.2.1
      ((hAtlas.2.2.1 j k l).2.2.1.trans (hO_sub_Opar j k)) hO4.2.2.1 (hComp_O3 j k l) (hComp_O4 i j k l)
      (hAtlas.2.2.2.2.2.2.2.2.2.1 i j k l m P hP) (hAtlas.2.2.2.2.2.2.1 i j k l) hμ hP
    have hIK_raw := (hEng_O3 i k l).2.1 m μ (fun _ => P) hμ (s6Family_const Metric.isOpen_ball hP)
    refine hTriple_gen i j k (O4 i j k l) m a μ P hO4.1 hO4.2.1 hO4.2.2.1 hLHS
      ⟨s6Family_restrict hIK_raw.1 Metric.isOpen_ball Set.Subset.rfl hO4.1 hO4.2.1 hO4.2.2.2.1,
       fun d q hq => hIK_raw.2.1 d q (hO4.2.2.2.1 hq), fun τ hτ d hdm q hq => ?_⟩ ha hμ
    have hd := hIK_raw.2.2 τ hτ d hdm q (hO4.2.2.2.1 hq)
    have hd0 : (fun e' y' p' => deriv (fun _ : ℂ => P e' y' p') τ) = f1ZZero := by ext _ _ _; simp [f1ZZero]
    rw [hd0] at hd
    have hφ0z : φ i k τ μ m f1ZZero d q.1 q.2 = 0 := by
      have hz0 : f1ZEqOn (O k l) f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
      rw [((hEng_O3 i k l).2.2 τ μ hτ hμ).1 m _ _ hz0 d q (hO4.2.2.2.1 hq),
        (((hEng_O3 i k l).2.2 τ μ hτ hμ).2.2.2.1 m 0 P P hP hP).2 d q (hO4.2.2.2.1 hq)]; simp [f1ZSmul]
    rwa [hφ0z, add_zero] at hd
  -- **QUADRUPLE COHERENCE** on `O4 i j k l`: `C_{ijk} ∘ C_{ikl} = φ_{ij}(C_{jkl}) ∘ C_{ijl}`!
  have hQuad : ∀ i j k l a μ, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
      f1ZEqOn (O4 i j k l)
        (f1ZProd 0 0 (C i j k a μ) (C i k l a μ))
        (f1ZProd 0 0 (φ i j a μ 0 (C j k l a μ)) (C i j l a μ)) := by
    intro i j k l a μ ha hμ
    set W := O4 i j k l
    have hO4 := hAtlas.2.2.2.1 i j k l
    have hWo : IsOpen W := hO4.1; have hWc : f1IsConic W := hO4.2.1
    have hW_ijk : W ⊆ O3 i j k := hO4.2.2.1
    have hW_ikl : W ⊆ O3 i k l := hO4.2.2.2.1
    have hW_ijl : W ⊆ O3 i j l := hO4.2.2.2.2
    have hW_ij : W ⊆ O i j := hW_ijk.trans (hAtlas.2.2.1 i j k).2.2.1
    have hW_ik : W ⊆ O i k := hW_ijk.trans (hAtlas.2.2.1 i j k).2.2.2
    have hW_il : W ⊆ O i l := hW_ijl.trans (hAtlas.2.2.1 i j l).2.2.2
    have h5_ijk := hF5 i j k; have h5_ikl := hF5 i k l; have h5_ijl := hF5 i j l; have h5_jkl := hF5 j k l
    set Cijk : ℂ → F1ZSym := fun τ => C i j k τ μ
    set Cikl : ℂ → F1ZSym := fun τ => C i k l τ μ
    set Cijl : ℂ → F1ZSym := fun τ => C i j l τ μ
    set Cjkl : ℂ → F1ZSym := fun τ => C j k l τ μ
    set Binv_ijk : ℂ → F1ZSym := fun τ => f4NegUnitInvZ (fun s => R_tr i j k s μ) τ
    set Binv_ikl : ℂ → F1ZSym := fun τ => f4NegUnitInvZ (fun s => R_tr i k l s μ) τ
    set φCjkl : ℂ → F1ZSym := fun τ => φ i j τ μ 0 (Cjkl τ)
    set L : ℂ → F1ZSym := fun τ => f1ZProd 0 0 (Cijk τ) (Cikl τ)
    set Linv : ℂ → F1ZSym := fun τ => f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)
    set R : ℂ → F1ZSym := fun τ => f1ZProd 0 0 (φCjkl τ) (Cijl τ)
    set Δ : ℂ → F1ZSym := fun τ => f1ZSub (f1ZProd 0 0 (Linv τ) (R τ)) f1ZOne
    have hCijk_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Cijk :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => C i j k x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          h5_ijk.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_ijk
    have hCikl_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Cikl :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => C i k l x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          h5_ikl.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_ikl
    have hCijl_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Cijl :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => C i j l x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          h5_ijl.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_ijl
    have hCjkl_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 j k l) Cjkl :=
      s6Family_comp (F := fun x : ℂ × E => C j k l x.1 x.2) (g := fun τ : ℂ => (τ, μ))
        h5_jkl.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    have hBinv_ijk_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Binv_ijk :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => f4NegUnitInvZ (fun s => R_tr i j k s x.2) x.1) (g := fun τ : ℂ => (τ, μ))
          h5_ijk.2.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_ijk
    have hBinv_ikl_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Binv_ikl :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => f4NegUnitInvZ (fun s => R_tr i k l s x.2) x.1) (g := fun τ : ℂ => (τ, μ))
          h5_ikl.2.1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_ikl
    have hφCjkl_pkg := (hEng_O4 i j k l).2.1 0 μ Cjkl hμ hCjkl_fam
    have hBil_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) W (fun τ => B_act i l τ μ) :=
      s6Family_restrict (s6Family_comp (F := fun x : ℂ × E => B_act i l x.1 x.2) (g := fun τ : ℂ => (τ, μ))
          (h1a_O i l).1 Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩))
        Metric.isOpen_ball Set.Subset.rfl hWo hWc hW_il
    have hL_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) W L := by
      have h := s6Prod_FA hCijk_fam.1 hCikl_fam.1; rwa [add_zero] at h
    have hLinv_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Linv := by
      have h := s6Prod_FA hBinv_ikl_fam.1 hBinv_ijk_fam.1; rwa [add_zero] at h
    have hR_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) W R := by
      have h := s6Prod_FA hφCjkl_pkg.1.1 hCijl_fam.1; rwa [add_zero] at h
    have hLR_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) W (fun τ => f1ZProd 0 0 (Linv τ) (R τ)) := by
      have h := s6Prod_FA hLinv_FA hR_FA; rwa [add_zero] at h
    have hΔ_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) W Δ :=
      ⟨Metric.isOpen_ball, hWo, hWc,
       fun τ hτ d hd q hq => by
         unfold Δ f1ZSub
         rw [show f1ZProd 0 0 (Linv τ) (R τ) d q.1 q.2 = 0 from hLR_FA.2.2.2.1 τ hτ d hd q hq, (hZA.2.1 W hWo hWc).1 d hd q hq, sub_self],
       fun r => ⟨fun x hx => ((hLR_FA.2.2.2.2 r).1 x hx).sub (((hZA.2.1 W hWo hWc).2.2.2.1 r).1 x.2 hx.2 |>.comp analyticAt_snd),
         fun τ hτ q hq c hc => by
           unfold f1ZPiece Δ f1ZSub; dsimp only
           rw [show f1ZProd 0 0 (Linv τ) (R τ) (0 - (r : ℤ)) q.1 (c • q.2) = c ^ (0 - (r : ℤ)) * f1ZProd 0 0 (Linv τ) (R τ) (0 - (r : ℤ)) q.1 q.2 from (hLR_FA.2.2.2.2 r).2 τ hτ q hq c hc,
             show f1ZOne (0 - (r : ℤ)) q.1 (c • q.2) = c ^ (0 - (r : ℤ)) * f1ZOne (0 - (r : ℤ)) q.1 q.2 from ((hZA.2.1 W hWo hWc).2.2.2.1 r).2 q hq c hc]
           ring⟩⟩
    -- Inverse laws `Linv τ ∘ L τ = 1` and `L τ ∘ Linv τ = 1` on `W`:
    have hLLinv : ∀ τ ∈ Metric.ball (0 : ℂ) R_a,
        f1ZEqOn W (f1ZProd 0 0 (Linv τ) (L τ)) f1ZOne ∧ f1ZEqOn W (f1ZProd 0 0 (L τ) (Linv τ)) f1ZOne := by
      intro τ hτ
      have hC1 := s6Family_eval hCijk_fam hτ; have hC2 := s6Family_eval hCikl_fam hτ
      have hB1 := s6Family_eval hBinv_ijk_fam hτ; have hB2 := s6Family_eval hBinv_ikl_fam hτ
      have hL_A : f1ZIsAnalytic 0 W (L τ) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hC1 hC2; rwa [add_zero] at this
      have hBi_A : f1ZIsAnalytic 0 W (Linv τ) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hB2 hB1; rwa [add_zero] at this
      refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
      · unfold Linv L
        rw [show f1ZProd 0 0 (f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)) (f1ZProd 0 0 (Cijk τ) (Cikl τ)) d q.1 q.2 =
            f1ZProd (0 + 0) 0 (f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)) (f1ZProd 0 0 (Cijk τ) (Cikl τ)) d q.1 q.2 by rfl,
          hZP.2.2.1 W 0 0 0 _ _ _ hB2 hB1 hL_A d q hq, zero_add,
          hZP.1 W hWo 0 0 _ _ _ (Cikl τ) (fun _ _ _ => rfl)
            (fun e z hz => by
              rw [show f1ZProd 0 0 (Binv_ijk τ) (L τ) e z.1 z.2 =
                  f1ZProd 0 (0 + 0) (Binv_ijk τ) (f1ZProd 0 0 (Cijk τ) (Cikl τ)) e z.1 z.2 from rfl,
                ← hZP.2.2.1 W 0 0 0 _ _ _ hB1 hC1 hC2 e z hz, zero_add,
                hZP.1 W hWo 0 0 _ f1ZOne _ _ (fun e' w hw => (h5_ijk.2.2.1 τ hτ μ hμ).2.2.1 e' w (hW_ijk hw)) (fun _ _ _ => rfl) e z hz,
                hZP.2.2.2.1 W 0 _ hC2 e z hz]) d q hq]
        exact (h5_ikl.2.2.1 τ hτ μ hμ).2.2.1 d q (hW_ikl hq)
      · unfold L Linv
        rw [show f1ZProd 0 0 (f1ZProd 0 0 (Cijk τ) (Cikl τ)) (f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)) d q.1 q.2 =
            f1ZProd (0 + 0) 0 (f1ZProd 0 0 (Cijk τ) (Cikl τ)) (f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)) d q.1 q.2 by rfl,
          hZP.2.2.1 W 0 0 0 _ _ _ hC1 hC2 hBi_A d q hq, zero_add,
          hZP.1 W hWo 0 0 _ _ _ (Binv_ijk τ) (fun _ _ _ => rfl)
            (fun e z hz => by
              rw [show f1ZProd 0 0 (Cikl τ) (Linv τ) e z.1 z.2 =
                  f1ZProd 0 (0 + 0) (Cikl τ) (f1ZProd 0 0 (Binv_ikl τ) (Binv_ijk τ)) e z.1 z.2 from rfl,
                ← hZP.2.2.1 W 0 0 0 _ _ _ hC2 hB2 hB1 e z hz, zero_add,
                hZP.1 W hWo 0 0 _ f1ZOne _ _ (fun e' w hw => (h5_ikl.2.2.1 τ hτ μ hμ).2.2.2 e' w (hW_ikl hw)) (fun _ _ _ => rfl) e z hz,
                hZP.2.2.2.1 W 0 _ hB1 e z hz]) d q hq]
        exact (h5_ijk.2.2.1 τ hτ μ hμ).2.2.2 d q (hW_ijk hq)
    -- Initial value `Δ(0) = 0` on `W`:
    have hΔ_init : f1ZEqOn W (Δ 0) f1ZZero := fun d q hq => by
      have h1_A := hZA.2.1 W hWo hWc
      have hφ0_1 : f1ZEqOn W (φCjkl 0) f1ZOne := fun e z hz => by
        unfold φCjkl
        rw [hφCjkl_pkg.2.1 e z hz, (hAtlas.2.2.2.2.2.2.1 i j k l).1 _ f1ZOne (h5_jkl.2.2.2.1 μ hμ).1 e z hz,
          (hAtlas.2.2.2.2.2.2.1 i j k l).2.1 e z hz]
      have hR0 : f1ZEqOn W (R 0) f1ZOne := fun e z hz =>
        (hZP.1 W hWo 0 0 _ f1ZOne _ f1ZOne hφ0_1 (fun e' w hw => (h5_ijl.2.2.2.1 μ hμ).1 e' w (hW_ijl hw)) e z hz).trans
          (hZP.2.2.2.1 W 0 f1ZOne h1_A e z hz)
      have hBi0 : f1ZEqOn W (Linv 0) f1ZOne := fun e z hz =>
        (hZP.1 W hWo 0 0 _ f1ZOne _ f1ZOne (fun e' w hw => (h5_ikl.2.2.2.1 μ hμ).2 e' w (hW_ikl hw))
          (fun e' w hw => (h5_ijk.2.2.2.1 μ hμ).2 e' w (hW_ijk hw)) e z hz).trans (hZP.2.2.2.1 W 0 f1ZOne h1_A e z hz)
      unfold Δ f1ZSub f1ZZero
      rw [hZP.1 W hWo 0 0 _ f1ZOne _ f1ZOne hBi0 hR0 d q hq, hZP.2.2.2.1 W 0 f1ZOne h1_A d q hq, sub_self]
    -- ODE `∂_a Δ = [B_act i l, Δ]` on `W`:
    have hΔ_ode : ∀ τ ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ W,
        HasDerivAt (fun s => Δ s d q.1 q.2) (f1ZComm 1 0 (B_act i l τ μ) (Δ τ) d q.1 q.2) τ := by
      intro τ hτ d hd0 q hq
      have hC1 := s6Family_eval hCijk_fam hτ; have hC2 := s6Family_eval hCikl_fam hτ
      have hC3 := s6Family_eval hCijl_fam hτ; have hC4 := s6Family_eval hCjkl_fam hτ
      have hB1 := s6Family_eval hBinv_ijk_fam hτ; have hB2 := s6Family_eval hBinv_ikl_fam hτ
      have hφC4 := s6Family_eval hφCjkl_pkg.1 hτ
      have hL_A : f1ZIsAnalytic 0 W (L τ) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hC1 hC2; rwa [add_zero] at this
      have hLinv_A : f1ZIsAnalytic 0 W (Linv τ) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hB2 hB1; rwa [add_zero] at this
      have hR_A : f1ZIsAnalytic 0 W (R τ) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hφC4 hC3; rwa [add_zero] at this
      have hBij_A : f1ZIsAnalytic 1 W (B_act i j τ μ) :=
        s6Family_eval (s6Family_restrict (h1a_O i j).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW_ij) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hBik_A : f1ZIsAnalytic 1 W (B_act i k τ μ) :=
        s6Family_eval (s6Family_restrict (h1a_O i k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW_ik) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hBil_A : f1ZIsAnalytic 1 W (B_act i l τ μ) := s6Family_eval hBil_fam hτ
      have hBjk_3 : f1ZIsAnalytic 1 (O3 j k l) (B_act j k τ μ) :=
        s6Family_eval (s6Family_restrict (h1a_O j k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl (hAtlas.2.2.1 j k l).1 (hAtlas.2.2.1 j k l).2.1 (hAtlas.2.2.1 j k l).2.2.1) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hBkl_O : f1ZIsAnalytic 1 (O k l) (B_act k l τ μ) := s6Family_eval (h1a_O k l).1 (x := (τ, μ)) ⟨hτ, hμ⟩
      have hBjl_3 : f1ZIsAnalytic 1 (O3 j k l) (B_act j l τ μ) :=
        s6Family_eval (s6Family_restrict (h1a_O j l).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl (hAtlas.2.2.1 j k l).1 (hAtlas.2.2.1 j k l).2.1 (hAtlas.2.2.1 j k l).2.2.2) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hφBjk_W : f1ZIsAnalytic 1 W (φ i j τ μ 1 (B_act j k τ μ)) := ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBjk_3
      have hφjkBkl_3 : f1ZIsAnalytic 1 (O3 j k l) (φ j k τ μ 1 (B_act k l τ μ)) := ((hEng_O3 j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBkl_O
      have hφ2Bkl_W : f1ZIsAnalytic 1 W (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ))) := ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hφjkBkl_3
      have hφikBkl_W : f1ZIsAnalytic 1 W (φ i k τ μ 1 (B_act k l τ μ)) :=
        s6Family_eval (s6Family_restrict (s6Family_const hΩμ (((hEng_O3 i k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBkl_O)) hΩμ Set.Subset.rfl hWo hWc hW_ikl) hμ
      have hφBjl_W : f1ZIsAnalytic 1 W (φ i j τ μ 1 (B_act j l τ μ)) := ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBjl_3
      have hRijk_A : f1ZIsAnalytic (-1) W (R_tr i j k τ μ) :=
        s6Family_eval (s6Family_restrict (h1b i j k).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW_ijk) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hRikl_A : f1ZIsAnalytic (-1) W (R_tr i k l τ μ) :=
        s6Family_eval (s6Family_restrict (h1b i k l).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW_ikl) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hRijl_A : f1ZIsAnalytic (-1) W (R_tr i j l τ μ) :=
        s6Family_eval (s6Family_restrict (h1b i j l).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hWo hWc hW_ijl) (x := (τ, μ)) ⟨hτ, hμ⟩
      have hRjkl_3 : f1ZIsAnalytic (-1) (O3 j k l) (R_tr j k l τ μ) := s6Family_eval (h1b j k l).1 (x := (τ, μ)) ⟨hτ, hμ⟩
      -- Common left generator `A := B_ij + φ_ij(B_jk) + φ_ij(φ_jk(B_kl))` on `W`:
      set A : F1ZSym := f1ZAdd (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ)))
      have hA_A : f1ZIsAnalytic 1 W A := hZA.2.2.2.1 W 1 _ _ (hZA.2.2.2.1 W 1 _ _ hBij_A hφBjk_W) hφ2Bkl_W
      -- Helper: `R_{u v w} ∘ C_{u v w} = (B_{u v} + φ_{u v}(B_{v w})) ∘ C_{u v w} - C_{u v w} ∘ B_{u w}` on `O3 u v w`!
      have hRC_id : ∀ (u v w : ι), f1ZEqOn (O3 u v w)
          (f1ZProd (-1) 0 (R_tr u v w τ μ) (C u v w τ μ))
          (f1ZSub (f1ZProd 1 0 (f1ZAdd (B_act u v τ μ) (φ u v τ μ 1 (B_act v w τ μ))) (C u v w τ μ))
            (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ))) := by
        intro u v w e z hz
        have hO3' := hAtlas.2.2.1 u v w
        have hR' := s6Family_eval (h1b u v w).1 (x := (τ, μ)) ⟨hτ, hμ⟩
        have hC' := s6Family_eval (hF5 u v w).1 (x := (τ, μ)) ⟨hτ, hμ⟩
        have hBuv := s6Family_eval (s6Family_restrict (h1a_O u v).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hO3'.1 hO3'.2.1 hO3'.2.2.1) (x := (τ, μ)) ⟨hτ, hμ⟩
        have hBvw := s6Family_eval (h1a_O v w).1 (x := (τ, μ)) ⟨hτ, hμ⟩
        have hBuw := s6Family_eval (s6Family_restrict (h1a_O u w).1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl hO3'.1 hO3'.2.1 hO3'.2.2.2) (x := (τ, μ)) ⟨hτ, hμ⟩
        have hφBvw := ((hEng_O3 u v w).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 1 _ hBvw
        have hS1 := hZA.2.2.2.1 (O3 u v w) 1 _ _ hBuv hφBvw
        have hD_Buw := hDtr_eq_AdC u v w 1 τ μ (B_act u w τ μ) hτ hμ (s6Family_eval (h1a u w).1 (x := (τ, μ)) ⟨hτ, hμ⟩)
        have hCB_A : f1ZIsAnalytic 1 (O3 u v w) (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ)) := by
          have := hZA.2.2.2.2.2.2.2.1 (O3 u v w) 0 1 _ _ hC' hBuw; rwa [zero_add] at this
        have hCadj_A := hZA.2.2.2.2.2.2.2.2.1 (O3 u v w) 0 _ hC'
        have hD_A : f1ZIsAnalytic 1 (O3 u v w) (f1ZProd 1 0 (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ)) (f1ZAdjoint 0 (C u v w τ μ))) := by
          have := hZA.2.2.2.2.2.2.2.1 (O3 u v w) 1 0 _ _ hCB_A hCadj_A; rwa [add_zero] at this
        have hReq : f1ZEqOn (O3 u v w) (R_tr u v w τ μ)
            (f1ZAdd (f1ZAdd (B_act u v τ μ) (φ u v τ μ 1 (B_act v w τ μ)))
              (f1ZSmul (-1) (f1ZProd 1 0 (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ)) (f1ZAdjoint 0 (C u v w τ μ))))) := fun e' x hx => by
          unfold D_tr at hD_Buw; unfold R_tr f4TripleGen f1ZSub f1ZAdd f1ZSmul; rw [hD_Buw e' x hx]; ring
        rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 (O3 u v w) hO3'.1 (-1) 1 0 0 (by omega) le_rfl _ _ hR'.1 hC'.1 e z hz,
          hZP.1 (O3 u v w) hO3'.1 1 0 _ _ _ _ hReq (fun _ _ _ => rfl) e z hz,
          hZP.2.2.2.2.2.1 1 0 (O3 u v w) hO3'.1 _ _ _ (fun r => (hS1.2.2.2.1 r).1)
            (fun r => ((hZA.2.2.2.2.1 (O3 u v w) 1 (-1) _ hD_A).2.2.2.1 r).1) e z hz]
        unfold f1ZAdd f1ZSub
        rw [hZP.2.2.2.2.2.2.2.1 1 0 (O3 u v w) hO3'.1 (-1) _ _ (fun r => (hD_A.2.2.2.1 r).1) e z hz]
        unfold f1ZSmul
        rw [show f1ZProd 1 0 (f1ZProd 1 0 (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ)) (f1ZAdjoint 0 (C u v w τ μ))) (C u v w τ μ) e z.1 z.2 =
            f1ZProd (1 + 0) 0 (f1ZProd 1 0 (f1ZProd 0 1 (C u v w τ μ) (B_act u w τ μ)) (f1ZAdjoint 0 (C u v w τ μ))) (C u v w τ μ) e z.1 z.2 by rfl,
          hZP.2.2.1 (O3 u v w) 1 0 0 _ _ _ hCB_A hCadj_A hC' e z hz,
          hZP.1 (O3 u v w) hO3'.1 1 (0 + 0) _ _ _ f1ZOne (fun _ _ _ => rfl) (hC_unit u v w τ hτ μ hμ).2.2.1 e z hz,
          add_zero, hZP.2.2.2.2.1 (O3 u v w) 1 _ hCB_A e z hz]; ring
      -- (i) Compute `L' = ∂_a L = A ∘ L - L ∘ B_il` on `W` (using `hTriple_O4` on `B_act k l`!):
      set L' : F1ZSym := fun e y p => f1ZProd 0 0 (f1ZProd (-1) 0 (R_tr i j k τ μ) (Cijk τ)) (Cikl τ) e y p +
        f1ZProd 0 0 (Cijk τ) (f1ZProd (-1) 0 (R_tr i k l τ μ) (Cikl τ)) e y p
      have hdL : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W, HasDerivAt (fun s => L s e z.1 z.2) (L' e z.1 z.2) τ := fun e he z hz =>
        s6HasDerivAt_ZProd hτ hCijk_fam.1 hCikl_fam.1
          (fun e' he' w hw => (h5_ijk.2.2.2.2.1 τ hτ μ hμ e' he' w (hW_ijk hw)).1)
          (fun e' he' w hw => (h5_ikl.2.2.2.2.1 τ hτ μ hμ e' he' w (hW_ikl hw)).1) e (by omega) z hz
      have hL'_A : f1ZIsAnalytic 0 W L' := hZA.2.2.2.1 W 0 _ _
        (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ (hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRijk_A hC1)) hC2; rwa [add_zero] at this)
        (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hC1 (hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRikl_A hC2)); rwa [add_zero] at this)
      have hL'_eq : f1ZEqOn W L' (f1ZSub (f1ZProd 1 0 A (L τ)) (f1ZProd 0 1 (L τ) (B_act i l τ μ))) := by
        intro e z hz
        have hRC1_A : f1ZIsAnalytic 0 W (f1ZProd (-1) 0 (R_tr i j k τ μ) (Cijk τ)) :=
          hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRijk_A hC1)
        have hRC2_A : f1ZIsAnalytic 0 W (f1ZProd (-1) 0 (R_tr i k l τ μ) (Cikl τ)) :=
          hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRikl_A hC2)
        have hS1 := hZA.2.2.2.1 W 1 _ _ hBij_A hφBjk_W
        have hS2 := hZA.2.2.2.1 W 1 _ _ hBik_A hφikBkl_W
        have hS1C1_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (Cijk τ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hS1 hC1; rwa [add_zero] at this
        have hC1Bik_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (Cijk τ) (B_act i k τ μ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC1 hBik_A; rwa [zero_add] at this
        have hS2C2_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (f1ZAdd (B_act i k τ μ) (φ i k τ μ 1 (B_act k l τ μ))) (Cikl τ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hS2 hC2; rwa [add_zero] at this
        have hC2Bil_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (Cikl τ) (B_act i l τ μ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC2 hBil_A; rwa [zero_add] at this
        have hT1 : f1ZProd 0 0 (f1ZProd (-1) 0 (R_tr i j k τ μ) (Cijk τ)) (Cikl τ) e z.1 z.2 =
            f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (L τ) e z.1 z.2 -
            f1ZProd 1 0 (f1ZProd 0 1 (Cijk τ) (B_act i k τ μ)) (Cikl τ) e z.1 z.2 := by
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 1 0 0 (by omega) le_rfl _ _ hRC1_A.1 hC2.1 e z hz,
            hZP.1 W hWo 1 0 _ _ _ _ (fun e' w hw => hRC_id i j k e' w (hW_ijk hw)) (fun _ _ _ => rfl) e z hz, s6Sub_eq_add_neg,
            hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hS1C1_A.2.2.2.1 r).1)
              (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hC1Bik_A).2.2.2.1 r).1) e z hz]
          rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.1 1 0 W hWo (-1) _ _ (fun r => (hC1Bik_A.2.2.2.1 r).1) e z hz,
            s6ZSmul_apply, s6ZAssoc (mn := 1) (nl := 0) hF1 hS1 hC1 hC2 e z hz]; unfold L; ring
        have hT2 : f1ZProd 0 0 (Cijk τ) (f1ZProd (-1) 0 (R_tr i k l τ μ) (Cikl τ)) e z.1 z.2 =
            f1ZProd 1 0 (f1ZProd 0 1 (Cijk τ) (B_act i k τ μ)) (Cikl τ) e z.1 z.2 +
            f1ZProd 1 0 (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ))) (L τ) e z.1 z.2 -
            f1ZProd 0 1 (L τ) (B_act i l τ μ) e z.1 z.2 := by
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 0 0 1 le_rfl (by omega) _ _ hC1.1 hRC2_A.1 e z hz,
            hZP.1 W hWo 0 1 _ _ _ _ (fun _ _ _ => rfl) (fun e' w hw => hRC_id i k l e' w (hW_ikl hw)) e z hz, s6Sub_eq_add_neg,
            hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hS2C2_A.2.2.2.1 r).1)
              (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hC2Bil_A).2.2.2.1 r).1) e z hz]
          rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.2.1 0 1 W hWo (-1) _ _ (fun r => (hC2Bil_A.2.2.2.1 r).1) e z hz, s6ZSmul_apply]
          have hP2a : f1ZProd 0 1 (Cijk τ) (f1ZProd 1 0 (f1ZAdd (B_act i k τ μ) (φ i k τ μ 1 (B_act k l τ μ))) (Cikl τ)) e z.1 z.2 =
              f1ZProd 1 0 (f1ZProd 0 1 (Cijk τ) (B_act i k τ μ)) (Cikl τ) e z.1 z.2 +
              f1ZProd 1 0 (f1ZProd 0 1 (Cijk τ) (φ i k τ μ 1 (B_act k l τ μ))) (Cikl τ) e z.1 z.2 := by
            rw [← s6ZAssoc (mn := 1) (nl := 1) hF1 hC1 hS2 hC2 e z hz,
              hZP.1 W hWo 1 0 _ _ _ _
                (hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hBik_A.2.2.2.1 r).1) (fun r => (hφikBkl_W.2.2.2.1 r).1))
                (fun _ _ _ => rfl) e z hz,
              hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hC1Bik_A.2.2.2.1 r).1)
                (fun r => ((by have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC1 hφikBkl_W; rwa [zero_add] at this : f1ZIsAnalytic 1 W _).2.2.2.1 r).1) e z hz]
            rfl
          -- Identify `C_ijk ∘ φ_ik(B_kl) ∘ C_ikl = φ_ij(φ_jk(B_kl)) ∘ (C_ijk ∘ C_ikl)` via `hTriple_O4`!
          have hP2b : f1ZProd 1 0 (f1ZProd 0 1 (Cijk τ) (φ i k τ μ 1 (B_act k l τ μ))) (Cikl τ) e z.1 z.2 =
              f1ZProd 1 0 (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ))) (L τ) e z.1 z.2 := by
            have hT4 := hTriple_O4 i j k l 1 τ μ (B_act k l τ μ) hτ hμ hBkl_O
            have hCadj_A := hZA.2.2.2.2.2.2.2.2.1 W 0 _ hC1
            have hC1φ_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (Cijk τ) (φ i k τ μ 1 (B_act k l τ μ))) := by
              have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC1 hφikBkl_W; rwa [zero_add] at this
            rw [hZP.1 W hWo 1 0 _ _ _ _ hT4 (fun _ _ _ => rfl) e z hz,
              s6ZAssoc (mn := 1) (nl := 0) hF1 hC1φ_A hCadj_A hL_A e z hz]
            exact hZP.1 W hWo 1 0 _ _ _ _ (fun _ _ _ => rfl)
              (fun e' w hw => (by
                unfold L
                rw [← s6ZAssoc (mn := 0) (nl := 0) hF1 hCadj_A hC1 hC2 e' w hw,
                  hZP.1 W hWo 0 0 _ f1ZOne _ _ (fun e'' u hu => (hC_unit i j k τ hτ μ hμ).2.2.1 e'' u (hW_ijk hu)) (fun _ _ _ => rfl) e' w hw,
                  hZP.2.2.2.1 W 0 _ hC2 e' w hw] : f1ZProd 0 0 (f1ZAdjoint 0 (Cijk τ)) (L τ) e' w.1 w.2 = Cikl τ e' w.1 w.2).symm) e z hz
          have hP2c : f1ZProd 0 1 (Cijk τ) (f1ZProd 0 1 (Cikl τ) (B_act i l τ μ)) e z.1 z.2 = f1ZProd 0 1 (L τ) (B_act i l τ μ) e z.1 z.2 :=
            (s6ZAssoc (mn := 0) (nl := 1) hF1 hC1 hC2 hBil_A e z hz).symm
          rw [hP2a, hP2b, hP2c]; ring
        unfold L' f1ZSub; rw [hT1, hT2]
        have hA_dist : f1ZProd 1 0 A (L τ) e z.1 z.2 =
            f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j k τ μ))) (L τ) e z.1 z.2 +
            f1ZProd 1 0 (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ))) (L τ) e z.1 z.2 :=
          hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hS1.2.2.2.1 r).1) (fun r => (hφ2Bkl_W.2.2.2.1 r).1) e z hz
        rw [hA_dist]; ring
      -- (ii) Compute `R' = ∂_a R = A ∘ R - R ∘ B_il` on `W`:
      have hdφC4 : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W,
          HasDerivAt (fun s => φCjkl s e z.1 z.2)
            (f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ) e z.1 z.2 +
             φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) e z.1 z.2) τ := by
        intro e he z hz
        have hd := hφCjkl_pkg.2.2 τ hτ e he z hz
        have hC4'_eq : f1ZEqOn (O3 j k l) (fun e' y' p' => deriv (fun s => Cjkl s e' y' p') τ)
            (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) := by
          intro e' x hx
          by_cases he0 : e' ≤ 0
          · exact (h5_jkl.2.2.2.2.1 τ hτ μ hμ e' he0 x hx).1.deriv
          · have hev : (fun s => Cjkl s e' x.1 x.2) =ᶠ[𝓝 τ] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun s hs => hCjkl_fam.1.2.2.2.1 s hs e' (by omega) x hx
            dsimp only; rw [hev.deriv_eq, deriv_const]; unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega : ¬ e' ≤ -1 + 0)]
        rw [((hEng_O4 i j k l).2.2 τ μ hτ hμ).1 0 _ _ hC4'_eq e z hz] at hd; exact hd
      set R' : F1ZSym := fun e y p =>
        f1ZProd 0 0 (fun e' y' p' => f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ) e' y' p' +
          φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) e' y' p') (Cijl τ) e y p +
        f1ZProd 0 0 (φCjkl τ) (f1ZProd (-1) 0 (R_tr i j l τ μ) (Cijl τ)) e y p
      have hdR : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W, HasDerivAt (fun s => R s e z.1 z.2) (R' e z.1 z.2) τ := fun e he z hz =>
        s6HasDerivAt_ZProd hτ hφCjkl_pkg.1.1 hCijl_fam.1 hdφC4
          (fun e' he' w hw => (h5_ijl.2.2.2.2.1 τ hτ μ hμ e' he' w (hW_ijl hw)).1) e (by omega) z hz
      have hR'_eq : f1ZEqOn W R' (f1ZSub (f1ZProd 1 0 A (R τ)) (f1ZProd 0 1 (R τ) (B_act i l τ μ))) := by
        intro e z hz
        have hRC4_3 : f1ZIsAnalytic 0 (O3 j k l) (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) :=
          hZA.2.2.1 (O3 j k l) (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 (O3 j k l) (-1) 0 _ _ hRjkl_3 hC4)
        have hφRC4_W : f1ZIsAnalytic 0 W (φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ))) :=
          ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 0 _ hRC4_3
        have hComm_W : f1ZIsAnalytic 0 W (f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ)) := by
          have := hZA.2.2.2.2.2.2.2.2.2.2 W 1 0 _ _ hBij_A hφC4; simpa only [show (1 : ℤ) + 0 - 1 = 0 by omega] using this
        have hRC3_A : f1ZIsAnalytic 0 W (f1ZProd (-1) 0 (R_tr i j l τ μ) (Cijl τ)) :=
          hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRijl_A hC3)
        -- Identify `φ_ij(R_jkl ∘ C_jkl) = (φ_ij(B_jk) + φ_ij(φ_jk(B_kl))) ∘ φ_ij(C_jkl) - φ_ij(C_jkl) ∘ φ_ij(B_jl)` on `W`:
        have hφRC4_id : f1ZEqOn W (φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)))
            (f1ZSub (f1ZProd 1 0 (f1ZAdd (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ)))) (φCjkl τ))
              (f1ZProd 0 1 (φCjkl τ) (φ i j τ μ 1 (B_act j l τ μ)))) := by
          intro e' x hx
          have hS3 := hZA.2.2.2.1 (O3 j k l) 1 _ _ hBjk_3 hφjkBkl_3
          have hS3C4 : f1ZIsAnalytic 1 (O3 j k l) (f1ZProd 1 0 (f1ZAdd (B_act j k τ μ) (φ j k τ μ 1 (B_act k l τ μ))) (Cjkl τ)) := by
            have := hZA.2.2.2.2.2.2.2.1 (O3 j k l) 1 0 _ _ hS3 hC4; rwa [add_zero] at this
          have hC4Bjl : f1ZIsAnalytic 1 (O3 j k l) (f1ZProd 0 1 (Cjkl τ) (B_act j l τ μ)) := by
            have := hZA.2.2.2.2.2.2.2.1 (O3 j k l) 0 1 _ _ hC4 hBjl_3; rwa [zero_add] at this
          rw [← ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.1 0 1 _ (by omega) hRC4_3 e' x hx,
            ((hEng_O4 i j k l).2.2 τ μ hτ hμ).1 1 _ _ (hRC_id j k l) e' x hx, s6Sub_eq_add_neg,
            (((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.1 1 (-1) _ _ hS3C4 (hZA.2.2.2.2.1 (O3 j k l) 1 (-1) _ hC4Bjl)).1 e' x hx]
          have hM1 := ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.1 1 0 _ _ hS3 hC4 e' x hx
          rw [add_zero] at hM1
          have hM2 := ((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.1 0 1 _ _ hC4 hBjl_3 e' x hx
          rw [zero_add] at hM2
          rw [s6ZAdd_apply, s6ZSub_apply,
            (((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.1 1 (-1) _ _ hC4Bjl hC4Bjl).2 e' x hx,
            s6ZSmul_apply, hM1, hM2,
            hZP.1 W hWo 1 0 _ _ _ _ ((((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.1 1 1 _ _ hBjk_3 hφjkBkl_3).1) (fun _ _ _ => rfl) e' x hx]
          unfold φCjkl; ring
        -- Combine `[B_ij, φ_ij(C_jkl)] + φ_ij(R_jkl ∘ C_jkl) = A ∘ φ_ij(C_jkl) - φ_ij(C_jkl) ∘ (B_ij + φ_ij(B_jl))`:
        have hLeft_id : f1ZEqOn W (fun e' y' p' => f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ) e' y' p' +
            φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) e' y' p')
            (f1ZSub (f1ZProd 1 0 A (φCjkl τ)) (f1ZProd 0 1 (φCjkl τ) (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ))))) := by
          intro e' x hx
          dsimp only; rw [hφRC4_id e' x hx]
          have hS4 := hZA.2.2.2.1 W 1 _ _ hφBjk_W hφ2Bkl_W
          have hA_prod : f1ZProd 1 0 A (φCjkl τ) e' x.1 x.2 =
              f1ZProd 1 0 (B_act i j τ μ) (φCjkl τ) e' x.1 x.2 +
              f1ZProd 1 0 (f1ZAdd (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ)))) (φCjkl τ) e' x.1 x.2 := by
            have hAeq : A = f1ZAdd (B_act i j τ μ) (f1ZAdd (φ i j τ μ 1 (B_act j k τ μ)) (φ i j τ μ 1 (φ j k τ μ 1 (B_act k l τ μ)))) := by
              ext _ _ _; unfold A f1ZAdd; ring
            rw [hAeq, hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hBij_A.2.2.2.1 r).1) (fun r => (hS4.2.2.2.1 r).1) e' x hx]; rfl
          have hB_prod : f1ZProd 0 1 (φCjkl τ) (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ))) e' x.1 x.2 =
              f1ZProd 0 1 (φCjkl τ) (B_act i j τ μ) e' x.1 x.2 + f1ZProd 0 1 (φCjkl τ) (φ i j τ μ 1 (B_act j l τ μ)) e' x.1 x.2 :=
            hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hBij_A.2.2.2.1 r).1) (fun r => (hφBjl_W.2.2.2.1 r).1) e' x hx
          unfold f1ZComm f1ZSub; rw [hA_prod, hB_prod]; ring
        have hSjl := hZA.2.2.2.1 W 1 _ _ hBij_A hφBjl_W
        have hAφ_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 A (φCjkl τ)) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hA_A hφC4; rwa [add_zero] at this
        have hφSjl_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (φCjkl τ) (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ)))) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hφC4 hSjl; rwa [zero_add] at this
        have hSjlC3_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ))) (Cijl τ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hSjl hC3; rwa [add_zero] at this
        have hC3Bil_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (Cijl τ) (B_act i l τ μ)) := by
          have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hC3 hBil_A; rwa [zero_add] at this
        have hR1 : f1ZProd 0 0 (fun e' y' p' => f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ) e' y' p' +
              φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) e' y' p') (Cijl τ) e z.1 z.2 =
            f1ZProd 1 0 A (R τ) e z.1 z.2 - f1ZProd 0 1 (φCjkl τ) (f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ))) (Cijl τ)) e z.1 z.2 := by
          have hLsum_fil : f1InFiltration 0 W (fun e' y' p' => f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ) e' y' p' +
              φ i j τ μ 0 (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) e' y' p') := (hZA.2.2.2.1 W 0 _ _ hComm_W hφRC4_W).1
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 1 0 0 (by omega) le_rfl _ _ hLsum_fil hC3.1 e z hz,
            hZP.1 W hWo 1 0 _ _ _ _ hLeft_id (fun _ _ _ => rfl) e z hz, s6Sub_eq_add_neg,
            hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hAφ_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hφSjl_A).2.2.2.1 r).1) e z hz]
          rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.1 1 0 W hWo (-1) _ _ (fun r => (hφSjl_A.2.2.2.1 r).1) e z hz,
            s6ZSmul_apply, s6ZAssoc (mn := 1) (nl := 0) hF1 hA_A hφC4 hC3 e z hz,
            s6ZAssoc (mn := 1) (nl := 1) hF1 hφC4 hSjl hC3 e z hz]; unfold R; ring
        have hR2 : f1ZProd 0 0 (φCjkl τ) (f1ZProd (-1) 0 (R_tr i j l τ μ) (Cijl τ)) e z.1 z.2 =
            f1ZProd 0 1 (φCjkl τ) (f1ZProd 1 0 (f1ZAdd (B_act i j τ μ) (φ i j τ μ 1 (B_act j l τ μ))) (Cijl τ)) e z.1 z.2 -
            f1ZProd 0 1 (R τ) (B_act i l τ μ) e z.1 z.2 := by
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 0 0 1 le_rfl (by omega) _ _ hφC4.1 hRC3_A.1 e z hz,
            hZP.1 W hWo 0 1 _ _ _ _ (fun _ _ _ => rfl) (fun e' w hw => hRC_id i j l e' w (hW_ijl hw)) e z hz, s6Sub_eq_add_neg,
            hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hSjlC3_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hC3Bil_A).2.2.2.1 r).1) e z hz]
          rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.2.1 0 1 W hWo (-1) _ _ (fun r => (hC3Bil_A.2.2.2.1 r).1) e z hz,
            s6ZSmul_apply, ← s6ZAssoc (mn := 0) (nl := 1) hF1 hφC4 hC3 hBil_A e z hz]; unfold R; ring
        unfold R' f1ZSub; rw [hR1, hR2]; ring
      -- (iii) Differentiate `Linv ∘ L = 1` to get `Linv' = B_il ∘ Linv - Linv ∘ A`, then differentiate `Δ = Linv ∘ R - 1`!
      set Linv' : F1ZSym := fun e y p =>
        f1ZProd 0 0 (fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ikl τ) (R_tr i k l τ μ) e' y' p')) (Binv_ijk τ) e y p +
        f1ZProd 0 0 (Binv_ikl τ) (fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ijk τ) (R_tr i j k τ μ) e' y' p')) e y p
      have hdLinv : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W, HasDerivAt (fun s => Linv s e z.1 z.2) (Linv' e z.1 z.2) τ := fun e he z hz =>
        s6HasDerivAt_ZProd
          (F' := fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ikl τ) (R_tr i k l τ μ) e' y' p'))
          (G' := fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ijk τ) (R_tr i j k τ μ) e' y' p'))
          hτ hBinv_ikl_fam.1 hBinv_ijk_fam.1
          (fun e' he' w hw => (h5_ikl.2.2.2.2.1 τ hτ μ hμ e' he' w (hW_ikl hw)).2)
          (fun e' he' w hw => (h5_ijk.2.2.2.2.1 τ hτ μ hμ e' he' w (hW_ijk hw)).2) e (by omega) z hz
      have hLinv'_A : f1ZIsAnalytic 0 W Linv' := by
        have h1 : f1ZIsAnalytic 0 W (fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ikl τ) (R_tr i k l τ μ) e' y' p')) := by
          have h := hZA.2.2.2.2.1 W 0 (-1) _ (hZA.2.2.1 W (0 + -1) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W 0 (-1) _ _ hB2 hRikl_A))
          exact hZA.2.2.2.2.2.2.2.2.2.1 W 0 _ _ h fun _ _ _ => by unfold f1ZSmul; ring
        have h2 : f1ZIsAnalytic 0 W (fun e' y' p' => -(f1ZProd 0 (-1) (Binv_ijk τ) (R_tr i j k τ μ) e' y' p')) := by
          have h := hZA.2.2.2.2.1 W 0 (-1) _ (hZA.2.2.1 W (0 + -1) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W 0 (-1) _ _ hB1 hRijk_A))
          exact hZA.2.2.2.2.2.2.2.2.2.1 W 0 _ _ h fun _ _ _ => by unfold f1ZSmul; ring
        exact hZA.2.2.2.1 W 0 _ _
          (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ h1 hB1; rwa [add_zero] at this)
          (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hB2 h2; rwa [add_zero] at this)
      have hLinv'_eq : f1ZEqOn W Linv' (f1ZSub (f1ZProd 1 0 (B_act i l τ μ) (Linv τ)) (f1ZProd 0 1 (Linv τ) A)) := by
        have hSum0 : f1ZEqOn W (f1ZAdd (f1ZProd 0 0 Linv' (L τ)) (f1ZProd 0 0 (Linv τ) L')) f1ZZero := by
          intro e z hz
          by_cases he0 : e ≤ 0
          · have hd1 := s6HasDerivAt_ZProd hτ hLinv_FA hL_FA hdLinv hdL e (by omega) z hz
            have hConst : (fun s => f1ZProd 0 0 (Linv s) (L s) e z.1 z.2) =ᶠ[𝓝 τ] fun _ => f1ZOne e z.1 z.2 :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun s hs => (hLLinv s hs).1 e z hz
            exact hd1.unique ((hasDerivAt_const τ (f1ZOne e z.1 z.2)).congr_of_eventuallyEq hConst)
          · unfold f1ZAdd f1ZZero f1ZProd f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0 + 0), ite_eq_right (by omega : ¬ e ≤ 0 + 0), add_zero]
        -- Multiply `Linv' ∘ L + Linv ∘ L' = 0` on the right by `Linv`, using `L ∘ Linv = 1` and `hL'_eq`!
        have hP0_eq : f1ZEqOn W (f1ZProd 0 0 (f1ZAdd (f1ZProd 0 0 Linv' (L τ)) (f1ZProd 0 0 (Linv τ) L')) (Linv τ)) f1ZZero := fun e z hz => by
          rw [hZP.1 W hWo 0 0 _ f1ZZero _ _ hSum0 (fun _ _ _ => rfl) e z hz]
          have hz0 : f1ZZero = f1ZSmul (0 : ℂ) f1ZOne := by ext _ _ _; simp [f1ZZero, f1ZSmul]
          rw [hz0, hZP.2.2.2.2.2.2.2.1 0 0 W hWo 0 f1ZOne _ (fun r => ((hZA.2.1 W hWo hWc).2.2.2.1 r).1) e z hz]; simp [f1ZSmul]
        have hLL1_A : f1ZIsAnalytic 0 W (f1ZProd 0 0 Linv' (L τ)) := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hLinv'_A hL_A; rwa [add_zero] at this
        have hLL2_A : f1ZIsAnalytic 0 W (f1ZProd 0 0 (Linv τ) L') := by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hLinv_A hL'_A; rwa [add_zero] at this
        intro e z hz
        have h0 := hP0_eq e z hz
        rw [hZP.2.2.2.2.2.1 0 0 W hWo _ _ _ (fun r => (hLL1_A.2.2.2.1 r).1) (fun r => (hLL2_A.2.2.2.1 r).1) e z hz] at h0
        unfold f1ZAdd f1ZZero at h0
        have hPart1 : f1ZProd 0 0 (f1ZProd 0 0 Linv' (L τ)) (Linv τ) e z.1 z.2 = Linv' e z.1 z.2 := by
          rw [s6ZAssoc (mn := 0) (nl := 0) hF1 hLinv'_A hL_A hLinv_A e z hz,
            hZP.1 W hWo 0 0 _ _ _ f1ZOne (fun _ _ _ => rfl) (hLLinv τ hτ).2 e z hz,
            hZP.2.2.2.2.1 W 0 _ hLinv'_A e z hz]
        have hPart2 : f1ZProd 0 0 (f1ZProd 0 0 (Linv τ) L') (Linv τ) e z.1 z.2 =
            f1ZProd 0 1 (Linv τ) A e z.1 z.2 - f1ZProd 1 0 (B_act i l τ μ) (Linv τ) e z.1 z.2 := by
          have hAL_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 A (L τ)) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hA_A hL_A; rwa [add_zero] at this
          have hLB_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (L τ) (B_act i l τ μ)) := by have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hL_A hBil_A; rwa [zero_add] at this
          have hMid : f1ZEqOn W (f1ZProd 0 0 (Linv τ) L') (f1ZSub (f1ZProd 1 0 (f1ZProd 0 1 (Linv τ) A) (L τ)) (f1ZProd 1 0 (B_act i l τ μ) f1ZOne)) := fun e' x hx => by
            rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 0 0 1 le_rfl (by omega) _ _ hLinv_A.1 hL'_A.1 e' x hx,
              hZP.1 W hWo 0 1 _ _ _ _ (fun _ _ _ => rfl) hL'_eq e' x hx, s6Sub_eq_add_neg,
              hZP.2.2.2.2.2.2.1 0 1 W hWo _ _ _ (fun r => (hAL_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hLB_A).2.2.2.1 r).1) e' x hx]
            rw [s6ZAdd_apply, s6ZSub_apply,
              hZP.2.2.2.2.2.2.2.2.1 0 1 W hWo (-1) _ _ (fun r => (hLB_A.2.2.2.1 r).1) e' x hx, s6ZSmul_apply,
              ← s6ZAssoc (mn := 1) (nl := 1) hF1 hLinv_A hA_A hL_A e' x hx,
              ← s6ZAssoc (mn := 0) (nl := 1) hF1 hLinv_A hL_A hBil_A e' x hx,
              hZP.1 W hWo 0 1 _ f1ZOne _ _ (hLLinv τ hτ).1 (fun _ _ _ => rfl) e' x hx,
              hZP.2.2.2.1 W 1 _ hBil_A e' x hx, hZP.2.2.2.2.1 W 1 _ hBil_A e' x hx]; ring
          have hLiA_A : f1ZIsAnalytic 1 W (f1ZProd 0 1 (Linv τ) A) := by have := hZA.2.2.2.2.2.2.2.1 W 0 1 _ _ hLinv_A hA_A; rwa [zero_add] at this
          have hLiAL_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (f1ZProd 0 1 (Linv τ) A) (L τ)) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hLiA_A hL_A; rwa [add_zero] at this
          have hBil1_A : f1ZIsAnalytic 1 W (f1ZProd 1 0 (B_act i l τ μ) f1ZOne) := by have := hZA.2.2.2.2.2.2.2.1 W 1 0 _ _ hBil_A (hZA.2.1 W hWo hWc); rwa [add_zero] at this
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W hWo 0 1 0 0 (by omega) le_rfl _ _ hLL2_A.1 hLinv_A.1 e z hz,
            hZP.1 W hWo 1 0 _ _ _ _ hMid (fun _ _ _ => rfl) e z hz, s6Sub_eq_add_neg,
            hZP.2.2.2.2.2.1 1 0 W hWo _ _ _ (fun r => (hLiAL_A.2.2.2.1 r).1) (fun r => ((hZA.2.2.2.2.1 W 1 (-1) _ hBil1_A).2.2.2.1 r).1) e z hz]
          rw [s6ZAdd_apply, hZP.2.2.2.2.2.2.2.1 1 0 W hWo (-1) _ _ (fun r => (hBil1_A.2.2.2.1 r).1) e z hz,
            s6ZSmul_apply, s6ZAssoc (mn := 1) (nl := 0) hF1 hLiA_A hL_A hLinv_A e z hz,
            hZP.1 W hWo 1 0 _ _ _ f1ZOne (fun _ _ _ => rfl) (hLLinv τ hτ).2 e z hz,
            hZP.2.2.2.2.1 W 1 _ hLiA_A e z hz,
            hZP.1 W hWo 1 0 _ (B_act i l τ μ) _ _ (hZP.2.2.2.2.1 W 1 _ hBil_A) (fun _ _ _ => rfl) e z hz]; ring
        rw [hPart1, hPart2] at h0; unfold f1ZSub; linear_combination h0
      -- Now differentiate `Δ = Linv ∘ R - 1`:
      have hdΔ_raw := (s6HasDerivAt_ZProd hτ hLinv_FA hR_FA hdLinv hdR d (by omega) q hq).sub (hasDerivAt_const τ (f1ZOne d q.1 q.2))
      rw [sub_zero] at hdΔ_raw
      have hR'_A : f1ZIsAnalytic 0 W R' := by
        have hRC4_3 : f1ZIsAnalytic 0 (O3 j k l) (f1ZProd (-1) 0 (R_tr j k l τ μ) (Cjkl τ)) :=
          hZA.2.2.1 (O3 j k l) (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 (O3 j k l) (-1) 0 _ _ hRjkl_3 hC4)
        have hComm_W : f1ZIsAnalytic 0 W (f1ZComm 1 0 (B_act i j τ μ) (φCjkl τ)) := by
          have := hZA.2.2.2.2.2.2.2.2.2.2 W 1 0 _ _ hBij_A hφC4; simpa only [show (1 : ℤ) + 0 - 1 = 0 by omega] using this
        have h1 := hZA.2.2.2.1 W 0 _ _ hComm_W (((hEng_O4 i j k l).2.2 τ μ hτ hμ).2.2.2.2.2.2.2 0 _ hRC4_3)
        have h2 := hZA.2.2.1 W (-1 + 0) 0 (by omega) _ (hZA.2.2.2.2.2.2.2.1 W (-1) 0 _ _ hRijl_A hC3)
        exact hZA.2.2.2.1 W 0 _ _
          (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ h1 hC3; rwa [add_zero] at this)
          (by have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hφC4 h2; rwa [add_zero] at this)
      have hTot : f1ZProd 0 0 Linv' (R τ) d q.1 q.2 + f1ZProd 0 0 (Linv τ) R' d q.1 q.2 = f1ZComm 1 0 (B_act i l τ μ) (Δ τ) d q.1 q.2 :=
        s6Quad_combine hF1 hWo hWc hA_A hBil_A hLinv_A hLinv'_A hR_A hR'_A hLinv'_eq hR'_eq d q hq
      rwa [hTot] at hdΔ_raw
    -- Apply uniqueness of commutator ODE `∂_a Δ = [B_act i l, Δ]`, `Δ(0) = 0` ⇒ `Δ(a) = 0` ⇒ `L(a) = R(a)`!
    have hZero := s6CommODE_unique_analytic hTT hRa hBil_fam.1 hΔ_FA hΔ_init hΔ_ode a ha
    have hLiR_1 : f1ZEqOn W (f1ZProd 0 0 (Linv a) (R a)) f1ZOne := fun d q hq => sub_eq_zero.mp (hZero d q hq)
    have hLa_A : f1ZIsAnalytic 0 W (L a) := by
      have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ (s6Family_eval hCijk_fam ha) (s6Family_eval hCikl_fam ha); rwa [add_zero] at this
    have hLia_A : f1ZIsAnalytic 0 W (Linv a) := by
      have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ (s6Family_eval hBinv_ikl_fam ha) (s6Family_eval hBinv_ijk_fam ha); rwa [add_zero] at this
    have hRa_A : f1ZIsAnalytic 0 W (R a) := by
      have := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ (s6Family_eval hφCjkl_pkg.1 ha) (s6Family_eval hCijl_fam ha); rwa [add_zero] at this
    intro d q hq
    calc L a d q.1 q.2 = f1ZProd 0 0 (L a) f1ZOne d q.1 q.2 := (hZP.2.2.2.2.1 W 0 _ hLa_A d q hq).symm
      _ = f1ZProd 0 0 (L a) (f1ZProd 0 0 (Linv a) (R a)) d q.1 q.2 :=
            hZP.1 W hWo 0 0 _ _ f1ZOne _ (fun _ _ _ => rfl) (fun e z hz => (hLiR_1 e z hz).symm) d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (L a) (Linv a)) (R a) d q.1 q.2 := (s6ZAssoc (mn := 0) (nl := 0) hF1 hLa_A hLia_A hRa_A d q hq).symm
      _ = f1ZProd 0 0 f1ZOne (R a) d q.1 q.2 := hZP.1 W hWo 0 0 _ f1ZOne _ _ (hLLinv a ha).2 (fun _ _ _ => rfl) d q hq
      _ = R a d q.1 q.2 := hZP.2.2.2.1 W 0 _ hRa_A d q hq
  -- **CLAUSE 1c**: Assemble `1 ∈ Metric.ball 0 R_a ∧ f4IsAnalyticRelativeDescent` (full edge exports)!
  have h1c : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧
      f4IsAnalyticRelativeDescent R_a Ω_μ U O_par O O3_par O3 O4 φ0 φ B_act C E_cl :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hRa1, hRa1, hΩμ,
      hEng_Upar, hEng_U, hEng_O, hEng_O3par, hEng_O3c, hEng_O4,
      fun i j m a μ P ha hμ hP => s6EdgeInv hEE hFam i j ha hμ hP,
      fun i j k => ⟨(hF5 i j k).1, fun a ha μ hμ => ⟨(hC_unit i j k a ha μ hμ).1,
        (hC_unit i j k a ha μ hμ).2.2.1, (hC_unit i j k a ha μ hμ).2.2.2⟩, fun μ hμ => ((hF5 i j k).2.2.2.1 μ hμ).1⟩,
      hTriple_O3, hTriple_O3_Opar, hQuad⟩
  -- **CLAUSE 1d (part 1)**: Exact induced action on `𝒰₁` (`f1FirstUnitClass` + `f1UnitLog`)!
  have h1d1 : ∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ G : F1ZSym,
      f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      f1FirstUnitClass (O i j) (φ i j a μ 0 G) ∧
      ∀ q ∈ O i j, f1UnitLog (φ i j a μ 0 G) q = E_cl i j a μ (f1UnitLog G) q := by
    intro i j a ha μ hμ G hG hG1U
    set G0 : F1ZSym := f1ZSub G f1ZOne
    have hG0_0A : f1ZIsAnalytic 0 (U j) G0 := hZA.2.2.2.2.2.1 (U j) 0 _ _ hG (hZA.2.1 (U j) (hAtlas.1 j).1 (hAtlas.1 j).2)
    have hG0_fil : f1InFiltration (-1) (U j) G0 := fun d hd q hq => by
      by_cases hd0 : d = 0
      · subst hd0; unfold G0 f1ZSub; rw [hG1U.2 q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]
      · exact hG0_0A.1 d (by omega) q hq
    have hG0_M1 : f1ZIsAnalytic (-1) (U j) G0 :=
      s6Family_eval (x := ()) (s6Family_of_filtration (by omega : (-1 : ℤ) ≤ 0) (s6Family_const isOpen_univ hG0_0A) (fun _ _ => hG0_fil)) trivial
    have hG_eq : G = f1ZAdd f1ZOne G0 := by ext _ _ _; unfold G0 f1ZSub f1ZAdd; ring
    have hφG_split : f1ZEqOn (O i j) (φ i j a μ 0 G) (f1ZAdd f1ZOne (φ i j a μ (-1) G0)) := fun d q hq => by
      rw [hG_eq, (((hEng_U i j).2.2 a μ ha hμ).2.2.2.1 0 1 f1ZOne G0 (hZA.2.1 (U j) (hAtlas.1 j).1 (hAtlas.1 j).2) hG0_0A).1 d q hq]
      unfold f1ZAdd
      rw [((hEng_U i j).2.2 a μ ha hμ).2.2.1 d q hq, ((hEng_U i j).2.2 a μ ha hμ).2.1 (-1) 0 G0 (by omega) hG0_M1 d q hq]
    have hφG0_M1 : f1ZIsAnalytic (-1) (O i j) (φ i j a μ (-1) G0) := ((hEng_U i j).2.2 a μ ha hμ).2.2.2.2.2.2.2 (-1) G0 hG0_M1
    refine ⟨⟨(((hEng_U i j).2.2 a μ ha hμ).2.2.2.2.2.2.2 0 G hG).1, fun q hq => by
      rw [hφG_split 0 q hq]; unfold f1ZAdd; rw [hφG0_M1.1 0 (by omega) q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]⟩, fun q hq => ?_⟩
    unfold f1UnitLog f1Principal; rw [hφG_split (-1) q hq]; unfold f1ZAdd
    rw [show f1ZOne (-1) q.1 q.2 = 0 by simp [f1ZOne, f1OfDrop, f1DropOne], zero_add]
    have hPr := ((hEng_U i j).2.2 a μ ha hμ).2.2.2.2.2.2.1 (-1) G0 hG0_M1 q hq
    have hEqP : f1Principal (-1) G0 = fun z => G (-1) z.1 z.2 := by
      ext z; unfold f1Principal G0 f1ZSub; simp [f1ZOne, f1OfDrop, f1DropOne]
    rw [hEqP] at hPr; exact hPr
  -- **CLAUSE 1d (part 2)**: Direct Proposition 5.7 calibrated affine transport on `φ i j a μ 0 G`!
  have h1d2 : ∀ i j, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
      ∀ (Φ_c : P9Pt → P9Pt) (c_c : P9Pt → ℂˣ) (a_c τ_j : P9Pt → ℂ) (G H_g : F1ZSym),
      (∀ f : F1PhasePt → ℂ, ∀ q ∈ O i j,
        E_cl i j a μ f q = f (f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q)) →
      (∀ q ∈ O i j, f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q ∈ U j) →
      f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      (∀ z ∈ U j, f1UnitLog G z = f1InvHomLift τ_j z) →
      f1ZIsAnalytic 0 (O i j) H_g → f1FirstUnitClass (O i j) H_g →
      (∀ z ∈ O i j, f1UnitLog H_g z = f1InvHomLift a_c z) →
      f1FirstUnitClass (O i j) (f1ZProd 0 0 H_g (φ i j a μ 0 G)) ∧
      ∀ q ∈ O i j,
        f1UnitLog (φ i j a μ 0 G) q =
          (q.2 0)⁻¹ * ((c_c (f1PhaseToContact q) : ℂ) * τ_j (Φ_c (f1PhaseToContact q))) ∧
        f1UnitLog (f1ZProd 0 0 H_g (φ i j a μ 0 G)) q =
          f1InvHomLift
            (fun x => (p57AffineMap Φ_c (fun z => (c_c z)⁻¹) a_c (x, τ_j (Φ_c x))).2) q := by
    intro i j a ha μ hμ Φ_c c_c a_c τ_j G H_g hE hMap hG hG1 hGlog _ hHg1 hHglog
    have hφG := h1d1 i j a ha μ hμ G hG hG1
    have hProd := s6FirstUnitClass_prod (hAtlas.2.1 i j).1 hHg1 hφG.1
    refine ⟨hProd.1, fun q hq => ?_⟩
    have hq0 : q.2 0 ≠ 0 := hUsec i ((hAtlas.2.1 i j).2.2 hq)
    have ht : ((c_c (f1PhaseToContact q) : ℂ))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero (c_c _).ne_zero) hq0
    have hProj : f1PhaseToContact (f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q) = Φ_c (f1PhaseToContact q) := by
      unfold f1ContactSymplect f1PhaseToContact f1ContactToPhase
      ext k; fin_cases k
      · rfl
      · rfl
      · exact mul_div_cancel_left₀ _ ht
      · exact mul_div_cancel_left₀ _ ht
      · rfl
    have hLog_φG : f1UnitLog (φ i j a μ 0 G) q =
        (q.2 0)⁻¹ * ((c_c (f1PhaseToContact q) : ℂ) * τ_j (Φ_c (f1PhaseToContact q))) := by
      rw [hφG.2 q hq, hE (f1UnitLog G) q hq, hGlog _ (hMap q hq)]
      unfold f1InvHomLift
      rw [hProj]
      have hScale : ((f1ContactSymplect Φ_c (fun x => (c_c x : ℂ)) q).2 0)⁻¹ =
          (q.2 0)⁻¹ * (c_c (f1PhaseToContact q) : ℂ) := by
        change (((c_c (f1PhaseToContact q) : ℂ))⁻¹ * q.2 0)⁻¹ = _
        rw [mul_inv_rev, inv_inv]
      rw [hScale, mul_assoc]
    refine ⟨hLog_φG, ?_⟩
    rw [hProd.2 q hq, hHglog q hq, hLog_φG]
    unfold f1InvHomLift p57AffineMap
    simp only [inv_inv]
    ring
  exact ⟨h1a, h1b, h1c, h1d1, h1d2⟩



/-- Bounded conic contact tube `B(r) = {q : q.2 0 ≠ 0, ‖q.1 i‖ < r, ‖q.2 (succ k) / q.2 0‖ < r}`. -/
private def s6BddTube (r : ℝ) : Set F1PhasePt :=
  {q : F1PhasePt | q.2 0 ≠ 0 ∧ (∀ i : Fin 3, ‖q.1 i‖ < r) ∧
    (∀ k : Fin 2, ‖q.2 (Fin.succ k) / q.2 0‖ < r)}

private theorem s6BddTube_open (r : ℝ) : IsOpen (s6BddTube r) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have h0 : ∀ᶠ w : F1PhasePt in 𝓝 q, w.2 0 ≠ 0 :=
    (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hq.1
  have h1 : ∀ i : Fin 3, ∀ᶠ w : F1PhasePt in 𝓝 q, ‖w.1 i‖ < r := fun i =>
    (isOpen_lt (continuous_norm.comp ((continuous_apply i).comp continuous_fst)) continuous_const).mem_nhds (hq.2.1 i)
  have h2 : ∀ k : Fin 2, ∀ᶠ w : F1PhasePt in 𝓝 q, ‖w.2 (Fin.succ k) / w.2 0‖ < r := fun k => by
    have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 (Fin.succ k) / w.2 0‖) q :=
      (((continuous_apply (Fin.succ k)).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hq.1).norm
    exact hc.eventually (gt_mem_nhds (hq.2.2 k))
  have h1all : ∀ᶠ w : F1PhasePt in 𝓝 q, ∀ i : Fin 3, ‖w.1 i‖ < r :=
    Filter.eventually_all.mpr h1
  have h2all : ∀ᶠ w : F1PhasePt in 𝓝 q, ∀ k : Fin 2, ‖w.2 (Fin.succ k) / w.2 0‖ < r :=
    Filter.eventually_all.mpr h2
  filter_upwards [h0, h1all, h2all] with w hw0 hw1 hw2
  exact ⟨hw0, hw1, hw2⟩

private theorem s6BddTube_conic (r : ℝ) : f1IsConic (s6BddTube r) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, fun k => ?_⟩
  change ‖(c * q.2 (Fin.succ k)) / (c * q.2 0)‖ < r
  rw [mul_div_mul_left _ _ hc]
  exact hq.2.2 k

private theorem s6BddTube_mono {r1 r2 : ℝ} (hr : r1 ≤ r2) : s6BddTube r1 ⊆ s6BddTube r2 :=
  fun _ hq => ⟨hq.1, fun i => lt_of_lt_of_le (hq.2.1 i) hr, fun k => lt_of_lt_of_le (hq.2.2 k) hr⟩

private theorem s6AnaLocalOpMap_id_sub {V W : Set F1PhasePt}
    (hWo : IsOpen W) (hWc : f1IsConic W) (hsub : W ⊆ V) :
    f4IsAnalyticLocalOpMap V W id id :=
  ⟨⟨fun _ _ h d q hq => h d q (hsub hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ hP => ⟨s6ZAnalytic_restrict hP hWo hWc hsub, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
   fun _ _ _ _ _ _ hP => s6Family_restrict hP hP.1.1 Set.Subset.rfl hWo hWc hsub⟩

/-- Clause (2) of Theorem F.6: Explicitly bounded nontrivial 3-chart (`Fin 3`) witness on
bounded conic tubes (`‖f1PhaseToContact q k‖ < 60`, `R_a = 2 > 1`, `Ω_μ = ball 0 (3/2)`). -/
private theorem s6Clause2
    (hF1 : T_f_1_local_model_v1) (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hTT : T_f_6_tube_transport_v1) (hEE : T_f_6_edge_engine_v1) :
    ∃ (R_a : ℝ) (Ω_μ : Set ℂ) (isFwd : Fin 3 → Fin 3 → Bool)
      (U : Fin 3 → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : Fin 3 → Fin 3 → Set F1PhasePt)
      (O3_par O3 : Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt)
      (O4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt)
      (φ0 : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (E0 : Fin 3 → Fin 3 → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → ℂ)
      (Φ Ψ : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → F1PhasePt),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ ∧
      (∀ i, ∀ q ∈ U i, ∀ k : Fin 5, ‖f1PhaseToContact q k‖ < 60) ∧
      (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a ∧ (1 : ℂ) ∈ Ω_μ ∧
      (∃ q ∈ O4 0 1 2 0,
        H 0 1 1 1 q ≠ 0 ∧
        f4OrientedOverlapMap isFwd φ0
          (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
          (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
          0 1 1 0 (f1ZCoordY 0) 0 q.1 q.2 ≠ q.1 0) ∧
      (∃ q ∈ O4 0 1 2 0,
        H 1 2 1 1 q ≠ 0 ∧
        f4OrientedOverlapMap isFwd φ0
          (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
          (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
          1 2 1 0 (f1ZCoordY 1) 0 q.1 q.2 ≠ q.1 1) := by
  let R_a : ℝ := 2
  let Ω_μ : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  let isFwd : Fin 3 → Fin 3 → Bool := fun i j => decide (i < j)
  let U : Fin 3 → Set F1PhasePt := fun _ => s6BddTube 60
  let O_big : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 56
  let O_src_big : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 52
  let O_mid : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 48
  let O_src : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 44
  let O_tgt : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 40
  let O_par : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 30
  let O : Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ => s6BddTube 24
  let O3_par : Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ _ => s6BddTube 18
  let O3 : Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ _ => s6BddTube 12
  let O4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Set F1PhasePt := fun _ _ _ _ => s6BddTube 6
  let φ0 : Fin 3 → Fin 3 → F1ZSym → F1ZSym := fun _ _ => id
  let E0 : Fin 3 → Fin 3 → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun _ _ => id
  let e : Fin 3 → F1Coord := fun k s => if s.val < k.val then 1 else 0
  let v : Fin 3 → Fin 3 → F1Coord := fun i j => e j - e i
  let H : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → ℂ := fun i j _ μ q =>
    if i < j then μ * ∑ s : Fin 3, v i j s * q.2 s else 0
  let Φ : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → F1PhasePt := fun i j a μ q =>
    if i < j then (q.1 + (a * μ) • v i j, q.2) else q
  let Ψ : Fin 3 → Fin 3 → ℂ → ℂ → F1PhasePt → F1PhasePt := fun i j a μ q =>
    if i < j then (q.1 - (a * μ) • v i j, q.2) else q
  have hv_le1 : ∀ (i j : Fin 3) (s : Fin 3), i < j → ‖v i j s‖ ≤ 1 := by
    intro i j s hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (fin_cases s <;> simp [v, e])
  have hShift_lt3 : ∀ (i j : Fin 3) (a μ : ℂ) (s : Fin 3),
      i < j → a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → ‖((a * μ) • v i j) s‖ < 3 := by
    intro i j a μ s hij ha hμ
    rw [Metric.mem_ball, dist_zero_right] at ha hμ
    have hmul : ‖a‖ * ‖μ‖ < 3 := by
      have h1 : ‖a‖ * ‖μ‖ < 2 * (3 / 2) := mul_lt_mul'' ha hμ (norm_nonneg a) (norm_nonneg μ)
      linarith
    calc ‖((a * μ) • v i j) s‖ = ‖a‖ * ‖μ‖ * ‖v i j s‖ := by simp [Pi.smul_apply]
      _ ≤ ‖a‖ * ‖μ‖ * 1 := mul_le_mul_of_nonneg_left (hv_le1 i j s hij) (mul_nonneg (norm_nonneg a) (norm_nonneg μ))
      _ = ‖a‖ * ‖μ‖ := mul_one _
      _ < 3 := hmul
  have hΦ_tube : ∀ (i j : Fin 3) (r1 r2 : ℝ) (a μ : ℂ) (q : F1PhasePt),
      i < j → r1 + 3 ≤ r2 → a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → q ∈ s6BddTube r1 →
      Φ i j a μ q ∈ s6BddTube r2 := by
    intro i j r1 r2 a μ q hij hr ha hμ hq
    simp only [Φ, hij, ↓reduceIte]
    refine ⟨hq.1, fun s => ?_, fun k => lt_of_lt_of_le (hq.2.2 k) (by linarith)⟩
    have h1 := hq.2.1 s
    have h2 := hShift_lt3 i j a μ s hij ha hμ
    calc ‖(q.1 + (a * μ) • v i j) s‖ ≤ ‖q.1 s‖ + ‖((a * μ) • v i j) s‖ := norm_add_le _ _
      _ < r1 + 3 := add_lt_add h1 h2
      _ ≤ r2 := hr
  have hΨ_tube : ∀ (i j : Fin 3) (r1 r2 : ℝ) (a μ : ℂ) (q : F1PhasePt),
      i < j → r1 + 3 ≤ r2 → a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → q ∈ s6BddTube r1 →
      Ψ i j a μ q ∈ s6BddTube r2 := by
    intro i j r1 r2 a μ q hij hr ha hμ hq
    simp only [Ψ, hij, ↓reduceIte]
    refine ⟨hq.1, fun s => ?_, fun k => lt_of_lt_of_le (hq.2.2 k) (by linarith)⟩
    have h1 := hq.2.1 s
    have h2 := hShift_lt3 i j a μ s hij ha hμ
    calc ‖(q.1 - (a * μ) • v i j) s‖ ≤ ‖q.1 s‖ + ‖((a * μ) • v i j) s‖ := norm_sub_le _ _
      _ < r1 + 3 := add_lt_add h1 h2
      _ ≤ r2 := hr
  have hAtlas : f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 :=
    ⟨fun _ => ⟨s6BddTube_open 60, s6BddTube_conic 60⟩,
     fun _ _ => ⟨s6BddTube_open 24, s6BddTube_conic 24, s6BddTube_mono (by norm_num)⟩,
     fun _ _ _ => ⟨s6BddTube_open 12, s6BddTube_conic 12, s6BddTube_mono (by norm_num), s6BddTube_mono (by norm_num)⟩,
     fun _ _ _ _ => ⟨s6BddTube_open 6, s6BddTube_conic 6, s6BddTube_mono (by norm_num), s6BddTube_mono (by norm_num), s6BddTube_mono (by norm_num)⟩,
     fun _ _ => (s6AnaLocalOpMap_id_sub (s6BddTube_open 24) (s6BddTube_conic 24) (s6BddTube_mono (by norm_num))).1,
     fun _ _ _ => (s6AnaLocalOpMap_id_sub (s6BddTube_open 12) (s6BddTube_conic 12) (s6BddTube_mono (by norm_num))).1,
     fun _ _ _ _ => (s6AnaLocalOpMap_id_sub (s6BddTube_open 6) (s6BddTube_conic 6) (s6BddTube_mono (by norm_num))).1,
     fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  have hFlow_gen : ∀ (i j : Fin 3) (r_src r_tgt r_big : ℝ), i < j →
      r_tgt ≤ r_big → r_tgt + 3 ≤ r_src → r_src + 3 ≤ r_big →
      f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ
        (s6BddTube r_src) (s6BddTube r_tgt) (s6BddTube r_big) (H i j) (Φ i j) (Ψ i j) := by
    intro i j r_src r_tgt r_big hij htb hts hsb
    have hH_eq : (fun x : ℂ × ℂ × F1PhasePt => H i j x.1 x.2.1 x.2.2) =
        fun x => x.2.1 * ∑ s : Fin 3, v i j s * x.2.2.2 s := by ext x; simp [H, hij]
    have hΦ_eq : (fun x : ℂ × ℂ × F1PhasePt => Φ i j x.1 x.2.1 x.2.2) =
        fun x => (x.2.2.1 + (x.1 * x.2.1) • v i j, x.2.2.2) := by funext x; simp [Φ, hij]
    have hΨ_eq : (fun x : ℂ × ℂ × F1PhasePt => Ψ i j x.1 x.2.1 x.2.2) =
        fun x => (x.2.2.1 - (x.1 * x.2.1) • v i j, x.2.2.2) := by funext x; simp [Ψ, hij]
    refine ⟨s6Ball_star (by norm_num : (0 : ℝ) < R_a), Metric.isOpen_ball,
      s6BddTube_open r_src, s6BddTube_conic r_src, s6BddTube_open r_tgt, s6BddTube_conic r_tgt,
      s6BddTube_open r_big, s6BddTube_conic r_big, s6BddTube_mono htb, ?_, ?_, ?_, ?_,
      fun a ha μ hμ q hq => ⟨hΦ_tube i j r_tgt r_src a μ q hij hts ha hμ hq, by simp [Φ, Ψ, hij]⟩,
      fun a ha μ hμ z hz => ⟨hΨ_tube i j r_src r_big a μ z hij hsb ha hμ hz, by simp [Φ, Ψ, hij]⟩,
      fun _ _ _ _ => by simp [Φ, hij], fun _ _ _ _ => by simp [Ψ, hij],
      fun _ _ _ _ _ _ _ _ => by simp [Φ, hij], fun _ _ _ _ _ _ _ _ => by simp [Ψ, hij], ?_⟩
    · rw [hH_eq]; intro x _
      refine (analyticAt_fst.comp analyticAt_snd).mul (Finset.analyticAt_fun_sum _ fun s _ => ?_)
      exact analyticAt_const.mul (s6Comp_ana (f := fun y : ℂ × ℂ × F1PhasePt => y.2.2)
        (analyticAt_snd.comp analyticAt_snd)
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt x.2.2))
    · intro _ _ μ _ q _ c _
      simp only [H, hij, ↓reduceIte, Pi.smul_apply, smul_eq_mul, zpow_one]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    · rw [hΦ_eq]; intro x _
      exact ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).add
        ((analyticAt_fst.mul (analyticAt_fst.comp analyticAt_snd)).smul analyticAt_const)).prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
    · rw [hΨ_eq]; intro x _
      exact ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).sub
        ((analyticAt_fst.mul (analyticAt_fst.comp analyticAt_snd)).smul analyticAt_const)).prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
    · intro t _ μ _ q _ s
      let LH : F1PhasePt →L[ℂ] ℂ :=
        ∑ r : Fin 3, (μ * v i j r) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) r).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      have hH_fderiv : HasFDerivAt (H i j t μ) LH q := by
        have hEq : H i j t μ = fun w => LH w := by
          ext w
          simp only [H, hij, ↓reduceIte, LH, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hEq]; exact LH.hasFDerivAt
      have hDP_H : ∀ r : Fin 3, f1DP r (H i j t μ) q = μ * v i j r := fun r => by
        rw [s6DP_eq]; unfold s6DirD; rw [hH_fderiv.fderiv]
        simp only [LH, s6DirP, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [Pi.single_eq_of_ne hr']
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      have hDY_H : ∀ r : Fin 3, f1DY r (H i j t μ) q = 0 := fun r => by
        rw [s6DY_eq]; unfold s6DirD; rw [hH_fderiv.fderiv]
        simp [LH, s6DirY]
      refine ⟨?_, ?_⟩
      · have hPois1 : f1Poisson (H i j t μ) (fun w => (Φ i j t μ w).1 s) q = μ * v i j s := by
          unfold f1Poisson
          have hDY_Φ : ∀ r : Fin 3, f1DY r (fun w => (Φ i j t μ w).1 s) q = if r = s then 1 else 0 := fun r => by
            have hEq : (fun w => (Φ i j t μ w).1 s) = fun w => w.1 s + ((t * μ) • v i j) s := funext fun w => by simp [Φ, hij]
            rw [hEq, s6DY_eq]; unfold s6DirD
            have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s + ((t * μ) • v i j) s)
                ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
              (((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt).add_const _
            rw [hL.fderiv]
            by_cases hrs : r = s
            · subst hrs; simp [s6DirY]
            · simp [hrs, s6DirY]
          simp only [hDP_H, hDY_H, hDY_Φ, zero_mul, sub_zero]
          rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [hrs]
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
        rw [hPois1]
        have hEq : (fun τ => (Φ i j τ μ q).1 s) = fun τ => q.1 s + (τ * μ) * v i j s := by
          ext τ; simp [Φ, hij]
        rw [hEq]
        simpa [mul_assoc] using (((hasDerivAt_id t).mul_const μ).mul_const (v i j s)).const_add (q.1 s)
      · have hPois2 : f1Poisson (H i j t μ) (fun w => (Φ i j t μ w).2 s) q = 0 := by
          unfold f1Poisson; refine Finset.sum_eq_zero fun r _ => ?_
          have hDY_Φ2 : f1DY r (fun w => (Φ i j t μ w).2 s) q = 0 := by
            have hEq : (fun w => (Φ i j t μ w).2 s) = fun w => w.2 s := funext fun w => by simp [Φ, hij]
            rw [hEq, s6DY_eq]; unfold s6DirD
            have hL : HasFDerivAt (fun w : F1PhasePt => w.2 s)
                ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
              ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
            rw [hL.fderiv]; simp [s6DirY]
          rw [hDY_Φ2, hDY_H r]; ring
        rw [hPois2]
        have hEq : (fun τ => (Φ i j τ μ q).2 s) = fun _ => q.2 s := funext fun _ => by simp [Φ, hij]
        rw [hEq]; exact hasDerivAt_const t (q.2 s)
  have hEdgeComp : ∀ (i j : Fin 3) (r_src r_tgt : ℝ),
      r_tgt + 3 ≤ r_src → r_tgt + 3 ≤ 40 →
      f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (s6BddTube r_src) (s6BddTube r_tgt) := by
    intro i j r_src r_tgt h1 h2
    unfold f4EdgeDomainCompat
    split_ifs with hij hfwd
    · exact s6AnaLocalOpMap_id_sub (s6BddTube_open r_tgt) (s6BddTube_conic r_tgt) (s6BddTube_mono (by linarith))
    · have hlt : i < j := of_decide_eq_true hfwd
      exact ⟨s6BddTube (r_tgt + 3), s6BddTube_open _, s6BddTube_conic _,
        s6BddTube_mono (by linarith), s6BddTube_mono (by linarith),
        s6AnaLocalOpMap_id_sub (s6BddTube_open _) (s6BddTube_conic _) (s6BddTube_mono h1),
        fun a ha μ hμ q hq => hΦ_tube i j r_tgt (r_tgt + 3) a μ q hlt le_rfl ha hμ hq⟩
    · have hji : j < i := by
        have hnot : ¬ i < j := fun h => hfwd (decide_eq_true h)
        exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hij)
      exact ⟨s6BddTube r_tgt, s6BddTube_open _, s6BddTube_conic _, s6BddTube_mono (by linarith),
        s6AnaLocalOpMap_id_sub (s6BddTube_open _) (s6BddTube_conic _) Set.Subset.rfl,
        fun a ha μ hμ q hq => ⟨hΨ_tube j i r_tgt r_src a μ q hji h1 ha hμ hq,
          hΨ_tube j i r_tgt 40 a μ q hji h2 ha hμ hq⟩⟩
  have hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ := by
    refine ⟨by norm_num, Metric.isOpen_ball,
      fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [isFwd],
      fun i => by simp [isFwd], hAtlas, fun _ _ hq => hq.1,
      fun _ _ => ⟨s6BddTube_open 56, s6BddTube_conic 56, s6BddTube_mono (by norm_num),
        s6BddTube_open 52, s6BddTube_conic 52,
        s6BddTube_open 44, s6BddTube_conic 44, s6BddTube_mono (by norm_num),
        s6BddTube_open 48, s6BddTube_conic 48, s6BddTube_mono (by norm_num),
        s6BddTube_open 40, s6BddTube_conic 40, s6BddTube_mono (by norm_num),
        s6BddTube_open 30, s6BddTube_conic 30, s6BddTube_mono (by norm_num),
        s6BddTube_mono (by norm_num)⟩,
      fun _ _ _ => ⟨s6BddTube_open 18, s6BddTube_conic 18,
        s6BddTube_mono (by norm_num), s6BddTube_mono (by norm_num), s6BddTube_mono (by norm_num)⟩,
      fun i j hfwd => by
        have hij : i < j := of_decide_eq_true hfwd
        refine ⟨hFlow_gen i j 52 48 56 hij (by norm_num) (by norm_num) (by norm_num),
          hFlow_gen i j 44 40 56 hij (by norm_num) (by norm_num) (by norm_num),
          fun a ha μ hμ z hz => hΨ_tube i j 44 48 a μ z hij (by norm_num) ha hμ hz,
          fun a ha σ hσ μ hμ q hq => ?_⟩
        have hτ : (((1 - σ : ℝ) : ℂ) * a) ∈ Metric.ball (0 : ℂ) R_a := by
          have hstar := s6Ball_star (by norm_num : (0 : ℝ) < R_a)
          exact hstar.2.2 a ha (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
        exact hΨ_tube i j 33 40 a μ _ hij (by norm_num) ha hμ
          (hΦ_tube i j 30 33 _ μ q hij (by norm_num) hτ hμ hq),
      fun i j => hEdgeComp i j 60 30 (by norm_num) (by norm_num),
      fun i j => hEdgeComp i j 30 24 (by norm_num) (by norm_num),
      fun i j _ => hEdgeComp i j 24 18 (by norm_num) (by norm_num),
      fun i j _ => hEdgeComp i j 18 12 (by norm_num) (by norm_num),
      fun i j _ _ => hEdgeComp i j 12 6 (by norm_num) (by norm_num),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ => rfl,
      fun i j k a _ μ _ q _ f _ => ?_⟩
    have hEcl_eval : ∀ (u w : Fin 3) (g : F1PhasePt → ℂ) (z : F1PhasePt),
        f4OrientedClassicalAction isFwd E0 (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u w a g z =
          g (z.1 + (a * μ) • (e w - e u), z.2) := by
      intro u w g z
      unfold f4OrientedClassicalAction f4ClassicalPullback
      split_ifs with huw hfwd
      · subst huw; simp [E0]
      · have hlt : u < w := of_decide_eq_true hfwd
        simp [E0, Φ, hlt, v]
      · have hwu : w < u := by
          have hnot : ¬ u < w := fun h => hfwd (decide_eq_true h)
          exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm huw)
        simp only [E0, Ψ, hwu, ↓reduceIte, v]
        exact congrArg g (Prod.ext (funext fun s => by simp [Pi.sub_apply, Pi.add_apply]; ring) rfl)
    rw [hEcl_eval i j, hEcl_eval j k, hEcl_eval i k]
    exact congrArg f (Prod.ext (funext fun s => by simp [Pi.add_apply, Pi.sub_apply]; ring) rfl)
  have hCl1 := s6Clause1 hF1 hF4 hTT hEE (Fin 3) ℂ R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
    O3_par O3 O4 φ0 E0 H Φ Ψ hFam
  have h1a_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := by simp [R_a, Metric.mem_ball]
  have h1μ_mem : (1 : ℂ) ∈ Ω_μ := by simp [Ω_μ, Metric.mem_ball]; norm_num
  let q0 : F1PhasePt := (0, ![1, 0, 0])
  let q1 : F1PhasePt := (0, ![1, 1, 0])
  have hq0_mem : q0 ∈ O4 0 1 2 0 := by
    refine ⟨by simp [q0], fun i => by simp [q0], fun k => ?_⟩
    fin_cases k <;> simp [q0]
  have hq1_mem : q1 ∈ O4 0 1 2 0 := by
    refine ⟨by simp [q1], fun i => by simp [q1], fun k => ?_⟩
    fin_cases k <;> simp [q1]
  refine ⟨R_a, Ω_μ, isFwd, U, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    φ0, E0, H, Φ, Ψ, hFam, fun _ q hq k => ?_, h1a_mem, h1μ_mem, ⟨q0, hq0_mem, ?_, ?_⟩, ⟨q1, hq1_mem, ?_, ?_⟩⟩
  · fin_cases k
    · exact hq.2.1 0
    · exact hq.2.1 1
    · exact hq.2.2 0
    · exact hq.2.2 1
    · exact hq.2.1 2
  · simp [H, v, e, q0, Fin.sum_univ_three]
  · have hPr := ((hCl1.2.2.1.2.2.2.2.1 0 1).2.2 1 1 h1a_mem h1μ_mem).2.2.2.2.2.2.1 0 (f1ZCoordY 0)
      (s6CoordY_isAnalytic (s6BddTube_open 60) (s6BddTube_conic 60) 0) q0 (s6BddTube_mono (by norm_num) hq0_mem)
    have hPr_eval : f4OrientedOverlapMap isFwd φ0
        (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
        (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
        0 1 1 0 (f1ZCoordY 0) 0 q0.1 q0.2 = 1 := by
      simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0, f4OrientedClassicalAction, f4ClassicalPullback,
        isFwd, E0, Φ, v, e, q0] using hPr
    rw [hPr_eval]; simp [q0]
  · simp [H, v, e, q1, Fin.sum_univ_three]
  · have hPr := ((hCl1.2.2.1.2.2.2.2.1 1 2).2.2 1 1 h1a_mem h1μ_mem).2.2.2.2.2.2.1 0 (f1ZCoordY 1)
      (s6CoordY_isAnalytic (s6BddTube_open 60) (s6BddTube_conic 60) 1) q1 (s6BddTube_mono (by norm_num) hq1_mem)
    have hPr_eval : f4OrientedOverlapMap isFwd φ0
        (fun u v τ => f1OfDrop 1 (f1SkewLift (H u v τ 1)))
        (fun u v τ => Φ u v τ 1) (fun u v τ => Ψ u v τ 1)
        1 2 1 0 (f1ZCoordY 1) 0 q1.1 q1.2 = 1 := by
      simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0, f4OrientedClassicalAction, f4ClassicalPullback,
        isFwd, E0, Φ, v, e, q1] using hPr
    rw [hPr_eval]; simp [q1]

/-- Main theorem: `T_f_6_analytic_descent_v1` (Theorem F.6, Clauses 1–2). -/
theorem S_f_6_analytic_descent_v1_v1
    (hF1 : T_f_1_local_model_v1) (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hTT : T_f_6_tube_transport_v1) (hEE : T_f_6_edge_engine_v1) :
    T_f_6_analytic_descent_v1 :=
  ⟨s6Clause1 hF1 hF4 hTT hEE, s6Clause2 hF1 hF4 hTT hEE⟩

end ProjectiveTwistorEinsteinGerms.Cards
