module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_edge_engine_v1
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
# Proof of `T_f_6_edge_engine_v1` (`S_f_6_edge_engine_v1_v1`)

Stage-1 proof of the unified oriented edge transport engine and two-sided inverse laws
from `T_f_1_local_model_v1` and `T_f_6_tube_transport_v1`.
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


private theorem s6AnalyticLocalOpMap_hasDerivAt (hTT : T_f_6_tube_transport_v1)
    {D_src D_tgt : Set F1PhasePt} {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hMap : f4IsAnalyticLocalOpMap D_src D_tgt φ0 E0)
    {D : Set ℂ} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D D_src P) (hP' : f4FamilyIsAnalytic m D D_src P')
    (hd : ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_src, HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
      HasDerivAt (fun τ => φ0 (P τ) d q.1 q.2) (φ0 (P' a) d q.1 q.2) a :=
  hTT.2.1 D_src D_tgt φ0 E0 D m P P' hMap hP hP' hd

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

private theorem s6TubeTransport_endpoint (hTT : T_f_6_tube_transport_v1)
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
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
      (m : ℤ) (Ω' : Set E') (τ : E' → ℂ) (g : E' → E) (W_tgt : Set F1PhasePt) (P : E → F1ZSym),
      IsOpen Ω' → AnalyticOnNhd ℂ τ Ω' → AnalyticOnNhd ℂ g Ω' →
      (∀ y ∈ Ω', τ y ∈ D_t ∧ g y ∈ Ω_μ) →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
      (∀ y ∈ Ω', ∀ q ∈ W_tgt, Φ (τ y) (g y) q ∈ U_src) →
      f4FamilyIsAnalytic m Ω_μ U_src P →
      f4FamilyIsAnalytic m Ω' W_tgt (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
    (∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (W_tgt : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ0 ∈ Ω_μ →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
      (∀ q ∈ W_tgt, Φ t0 μ0 q ∈ U_src) →
      f1ZIsAnalytic m U_src P →
      f1ZIsAnalytic m W_tgt (Q m μ0 P t0)) ∧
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
            (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0)) :=
  hTT.2.2.2.1 E D_t Ω_μ U_src U_big H Φ Ψ B hFlow hLeftInv hB hBpr

private theorem s6RevFlow_isClassicalTubeFlow (hTT : T_f_6_tube_transport_v1)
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
      Φ_rev s x q ∈ U_src_rev → Ψ_rev s x (Φ_rev s x q) = q) :=
  hTT.2.2.2.2.1 E R_a Ω_μ O_big O_src_big O_src O_mid O_tgt U_src_rev H Φ Ψ a0
    hFlowBig hFlow hSrcMid hUsrc_o hUsrc_c hUsrc_sub hUsrc_map ha0

private theorem s6DiffQuot_family (hTT : T_f_6_tube_transport_v1) {a0 : ℂ} {r : ℝ} (hr : 0 < r)
    {U : Set F1PhasePt} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m (Metric.ball a0 r) U P)
    (hP' : f4FamilyIsAnalytic m (Metric.ball a0 r) U P')
    (hd : ∀ a ∈ Metric.ball a0 r, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
      HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    let G : ℂ → F1ZSym := fun a d y p =>
      if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
    f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) U G ∧
    (∀ a ∈ Metric.ball a0 (r / 2), f1ZEqOn U (f1ZSub (P a) (P a0)) (f1ZSmul (a - a0) (G a))) :=
  hTT.2.2.2.2.2.1 a0 r U m P P' hr hP hP' hd

private theorem s6NormalTransportZ_rel_analytic (hTT : T_f_6_tube_transport_v1)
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
          m (P x.2.1) x.1 d x.2.2.1 x.2.2.2) Ω_rel :=
  hTT.2.2.2.2.2.2 E D_t Ω_μ U_src U_big H Φ Ψ B m P hFlow hB hP

/-! ### Part C: Unified Edge Engine, Two-Sided Inverse, Triple Coherence, and Quadruple Coherence -/

/-- Helper: `f4NormalTransportZ` at `t = 0` equals `P` on `W_tgt ⊆ U_src` whenever `Φ 0 = id` on `W_tgt`. -/
private theorem s6NormalTransportZ_zero (hF1 : T_f_1_local_model_v1)
    {U_src W_tgt : Set F1PhasePt} (hWtgt : IsOpen W_tgt) (hWtgt_c : f1IsConic W_tgt)
    (hSub : W_tgt ⊆ U_src)
    {B : ℂ → F1ZSym} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ0 : ∀ q ∈ W_tgt, Φ 0 q = q)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U_src P) :
    f1ZEqOn W_tgt (f4NormalTransportZ B Φ Ψ m P 0) P := by
  have hP_W : f1ZIsAnalytic m W_tgt P :=
    ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hWtgt, hWtgt_c,
     fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
     fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hSub)⟩
  have hInt0 : ∀ (BW : ℂ → F1DropSym) (PW : F1DropSym) (n k : ℕ) (q : F1PhasePt),
      f4WeylInteractPrefix BW Φ Ψ PW n 0 k q.1 q.2 = if k ≤ n then PW k q.1 q.2 else 0 := by
    intro BW PW n
    induction n with
    | zero => intro k q; unfold f4WeylInteractPrefix; by_cases hk : k = 0 <;> simp [hk]
    | succ n ih =>
      intro k q; unfold f4WeylInteractPrefix; dsimp only
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, ite_eq_left (by omega : k ≤ n + 1), ih k q, ite_eq_left hkn]
      · by_cases hk1 : k = n + 1
        · subst hk1; simp [hkn]
        · rw [ite_eq_right hkn, ite_eq_right hk1, ite_eq_right (by omega : ¬ k ≤ n + 1)]
  intro d q hq
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · rw [ite_eq_left hdm]
    unfold f4NormalTransportDrop
    set k : ℕ := (m - d).toNat
    have hdk : m - (k : ℤ) = d := by omega
    have hWT_eq : ∀ r : ℕ, Set.EqOn
        (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) r)
        (f1Piece (f1NormalToWeyl (f1ToDrop m P)) r) W_tgt := fun r w hw => by
      unfold f1Piece f4WeylTransport f4WeylInteract
      rw [hΦ0 w hw, hInt0 _ _ r r w, ite_eq_left le_rfl]
    have hEqW : f1WeylToNormal (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) k q.1 q.2 =
        f1WeylToNormal (f1NormalToWeyl (f1ToDrop m P)) k q.1 q.2 := by
      unfold f1WeylToNormal f1DropWeylConv
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      exact congrArg ((1 / 2 : ℂ) ^ (k - r) * ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ * ·)
        (s6IterP_congr _ hWtgt (s6IterY_congr _ hWtgt (hWT_eq r)) hq)
    rw [hEqW, (hF1.2.2.1 W_tgt m m (f1ToDrop m P) (f1ToDrop m P) hP_W.2 hP_W.2).2.2.2.2.2.2.1 k q hq]
    unfold f1ToDrop; rw [hdk]
  · rw [ite_eq_right hdm]; exact (hP.1 d (by omega) q (hSub hq)).symm

/-- Helper: `f4NormalTransportZ` respects `f1ZEqOn U_src P P'` on any open `W_tgt ⊆ U_big` mapped into `U_src`. -/
private theorem s6NormalTransportZ_congr {D_t : Set ℂ} (hD : f4IsStarTimeDom D_t)
    {U_src W_tgt U_big : Set F1PhasePt} (hUsrc : IsOpen U_src) (hWtgt : IsOpen W_tgt) (hUbig : IsOpen U_big)
    {B : ℂ → F1ZSym} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ_cont : ∀ τ ∈ D_t, ContinuousOn (Φ τ) U_big)
    (hΨ_map : ∀ τ ∈ D_t, ∀ z ∈ U_src, Ψ τ z ∈ U_big ∧ Φ τ (Ψ τ z) = z)
    {t : ℂ} (ht : t ∈ D_t) (hMap : ∀ q ∈ W_tgt, Φ t q ∈ U_src) (_hWbig : W_tgt ⊆ U_big)
    {m : ℤ} {P P' : F1ZSym} (hEq : f1ZEqOn U_src P P') :
    f1ZEqOn W_tgt (f4NormalTransportZ B Φ Ψ m P t) (f4NormalTransportZ B Φ Ψ m P' t) := by
  have hNW : ∀ r : ℕ, Set.EqOn (f1Piece (f1NormalToWeyl (f1ToDrop m P)) r)
      (f1Piece (f1NormalToWeyl (f1ToDrop m P')) r) U_src := fun r z hz => by
    unfold f1Piece f1NormalToWeyl f1DropWeylConv
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only
    exact congrArg ((-(1 / 2 : ℂ)) ^ (r - j) * ((f1MultiFact ![a0, a1, r - j - a0 - a1] : ℂ))⁻¹ * ·)
      (s6IterP_congr _ hUsrc (s6IterY_congr _ hUsrc (fun w hw => hEq (m - (j : ℤ)) w hw)) hz)
  set BW : ℂ → F1DropSym := fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))
  have hPref : ∀ n : ℕ, ∀ τ ∈ D_t, ∀ k : ℕ, ∀ z ∈ U_src,
      f4WeylInteractPrefix BW Φ Ψ (f1NormalToWeyl (f1ToDrop m P)) n τ k z.1 z.2 =
      f4WeylInteractPrefix BW Φ Ψ (f1NormalToWeyl (f1ToDrop m P')) n τ k z.1 z.2 := by
    intro n
    induction n with
    | zero =>
      intro τ _ k z hz; unfold f4WeylInteractPrefix
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]; exact hNW 0 hz
      · simp [hk]
    | succ n ih =>
      intro τ hτ k z hz; unfold f4WeylInteractPrefix; dsimp only
      by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte]; exact ih τ hτ k z hz
      · by_cases hk1 : k = n + 1
        · subst hk1; simp only [hkn, ↓reduceIte]
          have hnw := hNW (n + 1) hz; dsimp only [f1Piece] at hnw
          rw [hnw]; refine congrArg (f1NormalToWeyl (f1ToDrop m P') (n + 1) z.1 z.2 + ·) ?_
          refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [Set.uIcc_of_le zero_le_one] at hσ
          have hστ : (σ : ℂ) * τ ∈ D_t := hD.2.2 τ hτ σ hσ
          refine congrArg (τ * ·) ?_; refine Finset.sum_congr rfl fun Δ _ => ?_
          unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
          unfold f1MultiSum
          refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
            Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
          dsimp only
          refine congrArg (f4WeylCommCoeff (BW ((σ : ℂ) * τ)) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ ((σ : ℂ) * τ) (z.1, z.2)) * ·) ?_
          have hΨz := hΨ_map ((σ : ℂ) * τ) hστ z hz
          set V : Set F1PhasePt := U_big ∩ (Φ ((σ : ℂ) * τ)) ⁻¹' U_src
          have hV_open : IsOpen V := (hΦ_cont _ hστ).isOpen_inter_preimage hUbig hUsrc
          have hΨz_V : Ψ ((σ : ℂ) * τ) z ∈ V := ⟨hΨz.1, by simp [hΨz.2, hz]⟩
          unfold f4IterYP
          exact s6IterP_congr _ hV_open (s6IterY_congr _ hV_open fun w hw =>
            ih ((σ : ℂ) * τ) hστ (n + 1 - Δ) (Φ ((σ : ℂ) * τ) w) hw.2) hΨz_V
        · simp [hkn, hk1]
  intro d q hq
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · rw [ite_eq_left hdm, ite_eq_left hdm]
    unfold f4NormalTransportDrop f1WeylToNormal f1DropWeylConv
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only
    exact congrArg ((1 / 2 : ℂ) ^ ((m - d).toNat - r) * ((f1MultiFact ![a0, a1, (m - d).toNat - r - a0 - a1] : ℂ))⁻¹ * ·)
      (s6IterP_congr _ hWtgt (s6IterY_congr _ hWtgt fun w hw =>
        hPref r t ht r (Φ t w) (hMap w hw)) hq)
  · rw [ite_eq_right hdm, ite_eq_right hdm]

/-- Helper: conic open neighborhood around `z0 ∈ W_a` mapped into conic open `W_b` by conic-equivariant
analytic `Φ` for `a` near `a0`. -/
private theorem s6Conic_nbhd_map {D_a : Set ℂ} {U_big W_a W_b : Set F1PhasePt}
    (hDa : IsOpen D_a) (hWa_o : IsOpen W_a) (hWa_c : f1IsConic W_a) (hWa_sub : W_a ⊆ U_big)
    (hWb_o : IsOpen W_b) (hWb_c : f1IsConic W_b)
    {Φ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ_ana : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (D_a ×ˢ U_big))
    (hΦ_c : ∀ a ∈ D_a, ∀ q ∈ U_big, ∀ c : ℂ, c ≠ 0 → Φ a (q.1, c • q.2) = ((Φ a q).1, c • (Φ a q).2))
    {a0 : ℂ} {z0 : F1PhasePt} (ha0 : a0 ∈ D_a) (hz0 : z0 ∈ W_a) (hΦ0 : Φ a0 z0 ∈ W_b) :
    ∃ (δ : ℝ) (W_z : Set F1PhasePt),
      0 < δ ∧ Metric.ball a0 δ ⊆ D_a ∧ IsOpen W_z ∧ f1IsConic W_z ∧ z0 ∈ W_z ∧ W_z ⊆ W_a ∧
      ∀ a ∈ Metric.ball a0 δ, ∀ z ∈ W_z, Φ a z ∈ W_b := by
  have hnb : ∀ᶠ x : ℂ × F1PhasePt in 𝓝 (a0, z0), x.1 ∈ D_a ∧ x.2 ∈ W_a ∧ Φ x.1 x.2 ∈ W_b := by
    have h1 := hDa.mem_nhds ha0
    have h2 := hWa_o.mem_nhds hz0
    have h3 := (hΦ_ana (a0, z0) ⟨ha0, hWa_sub hz0⟩).continuousAt.preimage_mem_nhds (hWb_o.mem_nhds hΦ0)
    rw [nhds_prod_eq] at h3 ⊢
    have h12 : ∀ᶠ x : ℂ × F1PhasePt in 𝓝 a0 ×ˢ 𝓝 z0, x.1 ∈ D_a ∧ x.2 ∈ W_a :=
      Filter.eventually_prod_iff.mpr ⟨_, h1, _, h2, fun {_} ha {_} hz => ⟨ha, hz⟩⟩
    exact (h12.and h3).mono fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c q => (q.1, c • q.2)
  let W_z : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c.1 '' Metric.ball z0 r
  have hscale_open : ∀ c : ℂ, c ≠ 0 → IsOpen (scale c '' Metric.ball z0 r) := fun c hc => by
    have hEq : scale c '' Metric.ball z0 r = (scale c⁻¹) ⁻¹' Metric.ball z0 r := by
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
  refine ⟨r, W_z, hr, fun a ha => ?_, isOpen_iUnion fun c => hscale_open c.1 c.2, ?_, ?_, ?_, ?_⟩
  · exact (hball (y := (a, z0)) (by rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp ha) hr)).1
  · rintro q ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩ lam hlam
    exact Set.mem_iUnion.mpr ⟨⟨lam * c, mul_ne_zero hlam hc⟩, w, hw, by simp [scale, mul_smul]⟩
  · exact Set.mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, z0, Metric.mem_ball_self hr, by simp [scale]⟩
  · rintro _ ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩
    have hw_a : w ∈ W_a := (hball (y := (a0, w)) (by rw [Prod.dist_eq, dist_self]; exact max_lt hr (Metric.mem_ball.mp hw))).2.1
    exact hWa_c w hw_a c hc
  · rintro a ha _ ⟨_, ⟨⟨c, hc⟩, rfl⟩, w, hw, rfl⟩
    have hres := hball (y := (a, w)) (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hw))
    rw [hΦ_c a hres.1 w (hWa_sub hres.2.1) c hc]
    exact hWb_c _ hres.2.2 c hc

/-- **Reverse Transport Engine & Leibniz ODE**:
For a forward classical tube flow `(Φ, Ψ)` on `(O_src_big, O_mid, O_big)` & `(O_src, O_tgt, O_big)`
with skew-adjoint `B_fwd` and `W_mid ⊆ O_tgt` satisfying `Ψ a μ (W_mid) ⊆ V_src ∩ O_tgt`:
proves analytic family preservation, initial value `id`, all algebraic/principal-symbol laws,
sheaf-local left-inverse of forward transport, and the full Leibniz evolution ODE on `W_mid`. -/
private theorem s6RevTransport_leibniz_ode (hF1 : T_f_1_local_model_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hTT : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {R_a : ℝ} (hRa : 0 < R_a) {Ω_μ : Set E}
    {O_big O_src_big O_src O_mid O_tgt V_src W_mid : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlowBig : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src_big O_mid O_big H Φ Ψ)
    (hFlow : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src O_tgt O_big H Φ Ψ)
    (hSrcMid : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ O_src, Ψ a μ z ∈ O_mid)
    (hOtgt_Omid : O_tgt ⊆ O_mid)
    (hVsrc_o : IsOpen V_src) (hVsrc_c : f1IsConic V_src)
    (hWmid_o : IsOpen W_mid) (hWmid_c : f1IsConic W_mid) (hWmid_sub : W_mid ⊆ O_tgt)
    (hWmid_map : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ W_mid, Ψ a μ q ∈ V_src ∧ Ψ a μ q ∈ O_tgt)
    {B_fwd : ℂ → E → F1ZSym}
    (hB : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) O_big (fun x : ℂ × E => B_fwd x.1 x.2))
    (hBpr : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ O_big, f1Principal 1 (B_fwd a μ) q = H a μ q)
    (hBskew : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, f1ZEqOn O_big (f1ZAdjoint 1 (B_fwd a μ)) (f1ZSmul (-1) (B_fwd a μ))) :
    let Q_rev : ℂ → E → ℤ → F1ZSym → F1ZSym := fun a μ m P =>
      f4NormalTransportZ (fun s => f1ZSmul (-1) (B_fwd (a - s) μ))
        (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a)
        (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a) m P a
    let R_B : ℂ → E → F1ZSym := fun a μ => Q_rev a μ 1 (B_fwd a μ)
    -- (1) Family preservation:
    (∀ (m : ℤ) (P : (ℂ × E) → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) V_src P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) W_mid (fun x => Q_rev x.1 x.2 m (P x))) ∧
    -- (2) Pointwise morphism & initial-value laws:
    (∀ (a : ℂ) (μ : E), a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
      (∀ (m : ℤ) (P1 P2 : F1ZSym), f1ZEqOn V_src P1 P2 → f1ZEqOn W_mid (Q_rev a μ m P1) (Q_rev a μ m P2)) ∧
      (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V_src P →
        f1ZEqOn W_mid (Q_rev a μ m' P) (Q_rev a μ m P)) ∧
      f1ZEqOn W_mid (Q_rev a μ 0 f1ZOne) f1ZOne ∧
      (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic m V_src P2 →
        f1ZEqOn W_mid (Q_rev a μ m (f1ZAdd P1 P2)) (f1ZAdd (Q_rev a μ m P1) (Q_rev a μ m P2)) ∧
        f1ZEqOn W_mid (Q_rev a μ m (f1ZSmul c P1)) (f1ZSmul c (Q_rev a μ m P1))) ∧
      (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic n V_src P2 →
        f1ZEqOn W_mid (Q_rev a μ (m + n) (f1ZProd m n P1 P2)) (f1ZProd m n (Q_rev a μ m P1) (Q_rev a μ n P2))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        f1ZEqOn W_mid (Q_rev a μ m (f1ZAdjoint m P)) (f1ZAdjoint m (Q_rev a μ m P))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        ∀ q ∈ W_mid, f1Principal m (Q_rev a μ m P) q = f4ClassicalPullback (Ψ a μ) (f1Principal m P) q) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P → f1ZIsAnalytic m W_mid (Q_rev a μ m P))) ∧
    (∀ (μ : E) (m : ℤ) (P : F1ZSym), μ ∈ Ω_μ → f1ZIsAnalytic m V_src P → f1ZEqOn W_mid (Q_rev 0 μ m P) P) ∧
    -- (3) Fixed-`μ` Leibniz ODE on `W_mid`:
    (∀ (μ : E) (m : ℤ) (P : ℂ → F1ZSym), μ ∈ Ω_μ →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) V_src P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_mid (fun a => Q_rev a μ m (P a)) ∧
      ∀ a0 ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q0 ∈ W_mid,
        HasDerivAt (fun τ => Q_rev τ μ m (P τ) d q0.1 q0.2)
          (f1ZComm 1 m (f1ZSmul (-1) (R_B a0 μ)) (Q_rev a0 μ m (P a0)) d q0.1 q0.2 +
            Q_rev a0 μ m (fun e y p => deriv (fun τ => P τ e y p) a0) d q0.1 q0.2) a0) := by
  intro Q_rev R_B
  have hOmid_big : O_mid ⊆ O_big := hFlowBig.2.2.2.2.2.2.2.2.1
  have hWmid_Omid : W_mid ⊆ O_mid := hWmid_sub.trans hOtgt_Omid
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  -- `U_src_rev := V_src ∩ O_tgt`:
  set U_src_rev : Set F1PhasePt := V_src ∩ O_tgt
  have hUsrc_o : IsOpen U_src_rev := hVsrc_o.inter hFlow.2.2.2.2.1
  have hUsrc_c : f1IsConic U_src_rev := fun q hq c hc => ⟨hVsrc_c q hq.1 c hc, hFlow.2.2.2.2.2.1 q hq.2 c hc⟩
  have hUsrc_Omid : U_src_rev ⊆ O_mid := fun _ h => hOtgt_Omid h.2
  have hUsrc_Osrc : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src_rev, Φ a μ z ∈ O_src :=
    fun a ha μ hμ z hz => (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z hz.2).1
  -- Local reverse transport package at any `a0 ∈ ball 0 R_a`:
  have hRevPkg : ∀ a0 ∈ Metric.ball (0 : ℂ) R_a,
      let δ_a : ℝ := (R_a - ‖a0‖) / 4
      let D_s : Set ℂ := s6RevTimeDom R_a a0
      let B_rev : ℂ → (ℂ × E) → F1ZSym := fun s x => f1ZSmul (-1) (B_fwd (x.1 - s) x.2)
      let H_rev : ℂ → (ℂ × E) → F1PhasePt → ℂ := fun s x q => -(H (x.1 - s) x.2 q)
      let Φ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x q => f4RevPhi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s q
      let Ψ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x z => f4RevPsi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s z
      f4IsClassicalTubeFlow D_s (Metric.ball a0 δ_a ×ˢ Ω_μ) U_src_rev ∅ O_mid H_rev Φ_rev Ψ_rev ∧
      (∀ s ∈ D_s, ∀ x ∈ Metric.ball a0 δ_a ×ˢ Ω_μ, ∀ q ∈ O_mid, Φ_rev s x q ∈ U_src_rev → Ψ_rev s x (Φ_rev s x q) = q) ∧
      f4FamilyIsAnalytic 1 (D_s ×ˢ (Metric.ball a0 δ_a ×ˢ Ω_μ)) O_mid (fun y => B_rev y.1 y.2) ∧
      (∀ s ∈ D_s, ∀ x ∈ Metric.ball a0 δ_a ×ˢ Ω_μ, ∀ q ∈ O_mid, f1Principal 1 (B_rev s x) q = H_rev s x q) := by
    intro a0 ha0 δ_a D_s B_rev H_rev Φ_rev Ψ_rev
    obtain ⟨_, hDs_star, _, _, hsub_ball⟩ := s6RevTimeDom_props ha0
    obtain ⟨hRF, hRL⟩ := s6RevFlow_isClassicalTubeFlow hTT hFlowBig hFlow hSrcMid hUsrc_o hUsrc_c hUsrc_Omid hUsrc_Osrc ha0
    refine ⟨hRF, hRL, ?_, ?_⟩
    · refine s6Family_smul (-1) (s6Family_comp
        (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 hOmid_big)
        (hDs_star.1.prod (Metric.isOpen_ball.prod hFlow.2.1))
        (fun y _ => ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd))
        (fun y hy => ⟨hsub_ball y.2.1 hy.2.1 y.1 hy.1, hy.2.2⟩))
    · intro s hs x hx q hq
      have hp := hBpr (x.1 - s) (hsub_ball x.1 hx.1 s hs) x.2 hx.2 q (hOmid_big hq)
      unfold f1Principal at hp; unfold f1Principal B_rev H_rev f1ZSmul
      rw [hp]; ring
  -- Part (1): Family preservation via `s6Family_of_local_cover`:
  have hPart1 : ∀ (m : ℤ) (P : (ℂ × E) → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) V_src P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) W_mid (fun x => Q_rev x.1 x.2 m (P x)) := by
    intro m P hP
    refine s6Family_of_local_cover (Metric.isOpen_ball.prod hFlow.2.1) hWmid_o hWmid_c fun x0 hx0 => ?_
    obtain ⟨hδ, _, hba_sub, hba_Ds, _⟩ := s6RevTimeDom_props hx0.1
    set δ_a : ℝ := (R_a - ‖x0.1‖) / 4
    obtain ⟨hRF, hRL, hBrev, hBrev_pr⟩ := hRevPkg x0.1 hx0.1
    have hEnd := s6TubeTransport_endpoint hTT hRF hRL hBrev hBrev_pr
    have hP_loc : f4FamilyIsAnalytic m (Metric.ball x0.1 δ_a ×ˢ Ω_μ) U_src_rev P :=
      s6Family_restrict hP (Metric.isOpen_ball.prod hFlow.2.1) (Set.prod_mono hba_sub Set.Subset.rfl)
        hUsrc_o hUsrc_c (fun _ h => h.1)
    refine ⟨Metric.ball x0.1 δ_a ×ˢ Ω_μ, Metric.isOpen_ball.prod hFlow.2.1, ⟨Metric.mem_ball_self hδ, hx0.2⟩,
      Set.prod_mono hba_sub Set.Subset.rfl, ?_⟩
    exact hEnd.1 (ℂ × E) m (Metric.ball x0.1 δ_a ×ˢ Ω_μ) Prod.fst id W_mid P
      (Metric.isOpen_ball.prod hFlow.2.1) (fun _ _ => analyticAt_fst) (fun _ _ => analyticAt_id)
      (fun x hx => ⟨hba_Ds hx.1, hx⟩) hWmid_o hWmid_c hWmid_Omid
      (fun x hx q hq => by
        unfold f4RevPhi; dsimp only [id]; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2 hx.2 q (hOmid_big (hWmid_Omid hq))]
        exact hWmid_map x.1 (hba_sub hx.1) x.2 hx.2 q hq) hP_loc
  -- Part (2): Pointwise morphism laws & initial value at `a = 0`:
  have hPart2 : ∀ (a : ℂ) (μ : E), a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
      (∀ (m : ℤ) (P1 P2 : F1ZSym), f1ZEqOn V_src P1 P2 → f1ZEqOn W_mid (Q_rev a μ m P1) (Q_rev a μ m P2)) ∧
      (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V_src P →
        f1ZEqOn W_mid (Q_rev a μ m' P) (Q_rev a μ m P)) ∧
      f1ZEqOn W_mid (Q_rev a μ 0 f1ZOne) f1ZOne ∧
      (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic m V_src P2 →
        f1ZEqOn W_mid (Q_rev a μ m (f1ZAdd P1 P2)) (f1ZAdd (Q_rev a μ m P1) (Q_rev a μ m P2)) ∧
        f1ZEqOn W_mid (Q_rev a μ m (f1ZSmul c P1)) (f1ZSmul c (Q_rev a μ m P1))) ∧
      (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic n V_src P2 →
        f1ZEqOn W_mid (Q_rev a μ (m + n) (f1ZProd m n P1 P2)) (f1ZProd m n (Q_rev a μ m P1) (Q_rev a μ n P2))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        f1ZEqOn W_mid (Q_rev a μ m (f1ZAdjoint m P)) (f1ZAdjoint m (Q_rev a μ m P))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        ∀ q ∈ W_mid, f1Principal m (Q_rev a μ m P) q = f4ClassicalPullback (Ψ a μ) (f1Principal m P) q) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P → f1ZIsAnalytic m W_mid (Q_rev a μ m P)) := by
    intro a μ ha hμ
    obtain ⟨hδ, hDs_star, hba_sub, hba_Ds, hsub_ball⟩ := s6RevTimeDom_props ha
    obtain ⟨hRF, hRL, hBrev, hBrev_pr⟩ := hRevPkg a ha
    have hEnd := s6TubeTransport_endpoint hTT hRF hRL hBrev hBrev_pr
    have ha_Ds : a ∈ s6RevTimeDom R_a a := hba_Ds (Metric.mem_ball_self hδ)
    have hx_mem : (a, μ) ∈ Metric.ball a ((R_a - ‖a‖) / 4) ×ˢ Ω_μ := ⟨Metric.mem_ball_self hδ, hμ⟩
    have hΦrev_a : ∀ q ∈ W_mid, f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a a q = Ψ a μ q := fun q hq => by
      unfold f4RevPhi; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big (hWmid_Omid hq))]
    have hRestr_P : ∀ {m : ℤ} {P : F1ZSym}, f1ZIsAnalytic m V_src P → f1ZIsAnalytic m U_src_rev P := fun hP =>
      s6Family_eval (s6Family_restrict (s6Family_const hFlow.2.1 hP) hFlow.2.1 Set.Subset.rfl hUsrc_o hUsrc_c (fun _ h => h.1)) hμ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m P1 P2 hEq
      exact s6NormalTransportZ_congr hDs_star hUsrc_o hWmid_o hFlowBig.2.2.2.2.1
        (fun τ hτ => (hRF.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun q hq => ⟨hτ, hx_mem, hq⟩))
        (fun τ hτ z hz => hRF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ (a, μ) hx_mem z hz)
        ha_Ds (fun q hq => by change f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a a q ∈ U_src_rev; rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq) hWmid_Omid
        (fun d z hz => hEq d z hz.1)
    · intro m m' P hmm' hP d q hq
      exact (hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).1
        m m' P hmm' (hRestr_P hP) d
    · intro d q hq
      exact (hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.1 d
    · intro m c P1 P2 hP1 hP2
      refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
      · exact ((hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.2.1
          m c P1 P2 (hRestr_P hP1) (hRestr_P hP2)).1 d
      · exact ((hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.2.1
          m c P1 P2 (hRestr_P hP1) (hRestr_P hP2)).2 d
    · intro m n P1 P2 hP1 hP2 d q hq
      exact (hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.2.2.1
        m n P1 P2 (hRestr_P hP1) (hRestr_P hP2) d
    · intro m P hP d q hq
      refine (hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.2.2.2.1
        m P (hRestr_P hP) (fun τ hτ e z hz => ?_) d
      have h1 := hBskew (a - τ) (hsub_ball a (Metric.mem_ball_self hδ) τ hτ) μ hμ e z (hOmid_big hz)
      have h2 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 O_big hFlow.2.2.2.2.2.2.1 hFlow.2.2.2.2.2.2.2.1
        (-1) (B_fwd (a - τ) μ)
        (fun r w hw => ((hB.1.2.2.2.2 r).1 (((a - τ), μ), w) ⟨⟨hsub_ball a (Metric.mem_ball_self hδ) τ hτ, hμ⟩, hw⟩).comp
          (f := fun u : F1PhasePt => (((a - τ), μ), u)) (analyticAt_const.prod analyticAt_id)) e z (hOmid_big hz)
      rw [h2]; unfold f1ZSmul at h1 ⊢; rw [h1]
    · intro m P hP q hq
      have h1 := (hEnd.2.2 a (a, μ) q ha_Ds hx_mem (hWmid_Omid hq) (by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq)).2.2.2.2.2.1
        m P (hRestr_P hP)
      simpa only [f4ClassicalPullback, hΦrev_a q hq] using h1
    · intro m P hP
      exact hEnd.2.1 m a (a, μ) W_mid P ha_Ds hx_mem hWmid_o hWmid_c hWmid_Omid
        (fun q hq => by rw [hΦrev_a q hq]; exact hWmid_map a ha μ hμ q hq) (hRestr_P hP)
  have hAtZero : ∀ (μ : E) (m : ℤ) (P : F1ZSym), μ ∈ Ω_μ → f1ZIsAnalytic m V_src P → f1ZEqOn W_mid (Q_rev 0 μ m P) P := by
    intro μ m P hμ hP
    have hWmid_Vsrc : W_mid ⊆ V_src := fun q hq => by
      have h1 := (hWmid_map 0 h0ball μ hμ q hq).1
      rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (by
        have := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 h0ball μ hμ q (hWmid_sub hq)).1
        rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big (hWmid_Omid hq))] at this)] at h1
    exact s6NormalTransportZ_zero hF1 hWmid_o hWmid_c hWmid_Vsrc
      (fun q hq => by
        unfold f4RevPhi; dsimp only; rw [sub_zero]
        exact (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 h0ball μ hμ q (hWmid_Omid hq)).2) hP
  -- Part (3): Fixed-`μ` Leibniz ODE on `W_mid`!
  refine ⟨hPart1, hPart2, hAtZero, ?_⟩
  intro μ m P hμ hP
  have hR_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_mid (fun a => Q_rev a μ m (P a)) := by
    have hP2 : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) V_src (fun x : ℂ × E => P x.1) :=
      s6Family_comp hP (Metric.isOpen_ball.prod hFlow.2.1) (fun _ _ => analyticAt_fst) (fun x hx => hx.1)
    exact s6Family_comp (F := fun x : ℂ × E => Q_rev x.1 x.2 m (P x.1)) (g := fun a : ℂ => (a, μ))
      (hPart1 m _ hP2) Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_const)
      (fun a ha => ⟨ha, hμ⟩)
  refine ⟨hR_fam, ?_⟩
  set R : ℂ → F1ZSym := fun a => Q_rev a μ m (P a)
  set P' : ℂ → F1ZSym := fun a d y p => deriv (fun τ => P τ d y p) a
  set R' : ℂ → F1ZSym := fun a d y p => deriv (fun τ => R τ d y p) a
  have hP'_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) V_src P' := s6Family_deriv hP
  have hR'_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_mid R' := s6Family_deriv hR_fam
  have hWmid_Osrc : W_mid ⊆ O_src := fun q hq => by
    have h1 := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 h0ball μ hμ q (hWmid_sub hq)).1
    rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big (hWmid_Omid hq))] at h1
  -- Forward tube flow `(ball 0 R_a, Unit, W_mid, ∅, O_mid)` with `hLeftInv`!
  have hFwd_Wmid : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Set.univ : Set Unit) W_mid ∅ O_mid
      (fun t _ => H t μ) (fun t _ => Φ t μ) (fun t _ => Ψ t μ) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R_a, ∀ _ : Unit, ∀ q ∈ O_mid, Φ t μ q ∈ W_mid → Ψ t μ (Φ t μ q) = q) := by
    refine ⟨⟨s6Ball_star hRa, isOpen_univ, hWmid_o, hWmid_c, isOpen_empty, fun _ h => h.elim,
      hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1, Set.empty_subset _,
      fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlowBig.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hOmid_big hx.2.2⟩),
      fun t ht _ _ q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q (hOmid_big hq) c hc,
      fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hOmid_big hx.2.2⟩),
      fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hWmid_Osrc hx.2.2⟩),
      fun _ _ _ _ _ h => h.elim,
      fun t ht _ _ z hz => ⟨hSrcMid t ht μ hμ z (hWmid_Osrc hz), (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hWmid_Osrc hz)).2⟩,
      fun _ _ q hq => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big hq),
      fun _ _ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ z (hWmid_Osrc hz),
      fun t ht _ _ q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q (hOmid_big hq) c hc,
      fun t ht _ _ z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hWmid_Osrc hz) c hc,
      fun t ht _ _ q hq i => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ q (hOmid_big hq) i⟩,
      fun t ht _ q hq _ => (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q hq).2⟩
  -- Left-inverse of forward transport on `W_mid` at `(a0, q0)`:
  have hQrev_Qfwd_id : ∀ (a0 : ℂ) (q0 : F1PhasePt) (Y : F1ZSym),
      a0 ∈ Metric.ball (0 : ℂ) R_a → q0 ∈ W_mid → f1ZIsAnalytic m W_mid Y →
      ∀ d : ℤ, Q_rev a0 μ m (f4NormalTransportZ (fun τ => B_fwd τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m Y a0) d q0.1 q0.2 =
        Y d q0.1 q0.2 := by
    intro a0 q0 Y ha0 hq0 hY d
    set Q_fwd : ℂ → F1ZSym := fun t => f4NormalTransportZ (fun τ => B_fwd τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m Y t
    have hB_mid : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ (Set.univ : Set Unit)) O_mid (fun x => B_fwd x.1 μ) :=
      s6Family_comp (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 hOmid_big)
        (Metric.isOpen_ball.prod isOpen_univ) (fun _ _ => analyticAt_fst.prod analyticAt_const) (fun x hx => ⟨hx.1, hμ⟩)
    have hFwd_end := s6TubeTransport_endpoint hTT hFwd_Wmid.1 (fun t ht u _ q hq hΦ => hFwd_Wmid.2 t ht u q hq hΦ) hB_mid
      (fun t ht _ _ q hq => hBpr t ht μ hμ q (hOmid_big hq))
    -- Analyticity of `t ↦ Q_rev t μ m (Q_fwd t) d q0.1 q0.2` on `ball 0 R_a`:
    have hAna_t : AnalyticOnNhd ℂ (fun t => Q_rev t μ m (Q_fwd t) d q0.1 q0.2) (Metric.ball (0 : ℂ) R_a) := by
      intro t1 ht1
      set z1 : F1PhasePt := Ψ t1 μ q0
      have hz1_O : z1 ∈ O_tgt := (hWmid_map t1 ht1 μ hμ q0 hq0).2
      have hΦz1 : Φ t1 μ z1 = q0 := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 ht1 μ hμ q0 (hWmid_Osrc hq0)).2
      obtain ⟨δ1, W_z, hδ1, hball1, hWz_o, hWz_c, hz1_Wz, hWz_sub, hWz_map⟩ :=
        s6Conic_nbhd_map Metric.isOpen_ball hFlow.2.2.2.2.1 hFlow.2.2.2.2.2.1 (hOtgt_Omid.trans hOmid_big) hWmid_o hWmid_c
          (fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
            (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2) ⟨hx.1, hμ, hx.2⟩))
          (fun a ha q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ q hq c hc)
          ht1 hz1_O (by rw [hΦz1]; exact hq0)
      have hX_fam : f4FamilyIsAnalytic m (Metric.ball t1 δ1) W_z Q_fwd :=
        hFwd_end.1 ℂ m (Metric.ball t1 δ1) id (fun _ => ()) W_z (fun _ => Y)
          Metric.isOpen_ball (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const)
          (fun t ht => ⟨hball1 ht, trivial⟩) hWz_o hWz_c (hWz_sub.trans hOtgt_Omid) hWz_map (s6Family_const isOpen_univ hY)
      -- Reverse flow on `D_s = s6RevTimeDom R_a t1`, parameter `t ∈ ball t1 δ2`, source `W_z ⊆ O_tgt`:
      obtain ⟨hδ_t, hDs_star, hba_sub, hba_Ds, hsub_ball⟩ := s6RevTimeDom_props ht1
      set δ2 : ℝ := min δ1 ((R_a - ‖t1‖) / 4)
      have hδ2 : 0 < δ2 := lt_min hδ1 hδ_t
      have hWz_Osrc : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ _ : Unit, ∀ z ∈ W_z, Φ a μ z ∈ O_src :=
        fun a ha _ z hz => (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z (hWz_sub hz)).1
      have hFlowBig_1 : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Set.univ : Set Unit) O_src_big O_mid O_big
          (fun t _ => H t μ) (fun t _ => Φ t μ) (fun t _ => Ψ t μ) :=
        ⟨s6Ball_star hRa, isOpen_univ, hFlowBig.2.2.1, hFlowBig.2.2.2.1, hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1,
         hFlowBig.2.2.2.2.2.2.1, hFlowBig.2.2.2.2.2.2.2.1, hOmid_big,
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlowBig.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
         fun _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ⟩
      have hFlow_1 : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Set.univ : Set Unit) O_src O_tgt O_big
          (fun t _ => H t μ) (fun t _ => Φ t μ) (fun t _ => Ψ t μ) :=
        ⟨s6Ball_star hRa, isOpen_univ, hFlow.2.2.1, hFlow.2.2.2.1, hFlow.2.2.2.2.1, hFlow.2.2.2.2.2.1,
         hFlow.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.1,
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
         fun _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
         fun t ht _ _ => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ⟩
      obtain ⟨hRF1, _⟩ := s6RevFlow_isClassicalTubeFlow hTT hFlowBig_1 hFlow_1 (fun a ha _ _ => hSrcMid a ha μ hμ)
        hWz_o hWz_c (hWz_sub.trans hOtgt_Omid) (fun a ha u _ z hz => hWz_Osrc a ha u z hz) ht1
      -- Restrict `hRF1` parameter domain from `ball t1 ((R_a - ‖t1‖)/4) ×ˢ Set.univ` to `ball t1 δ2 ×ˢ Set.univ`:
      have hRF2 : f4IsClassicalTubeFlow (s6RevTimeDom R_a t1) (Metric.ball t1 δ2 ×ˢ (Set.univ : Set Unit)) W_z ∅ O_mid
          (fun s x q => -(H (x.1 - s) μ q))
          (fun s x q => f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) x.1 s q)
          (fun s x z => f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) x.1 s z) :=
        ⟨hRF1.1, Metric.isOpen_ball.prod isOpen_univ, hRF1.2.2.1, hRF1.2.2.2.1, hRF1.2.2.2.2.1, hRF1.2.2.2.2.2.1,
         hRF1.2.2.2.2.2.2.1, hRF1.2.2.2.2.2.2.2.1, hRF1.2.2.2.2.2.2.2.2.1,
         hRF1.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.Subset.rfl) Set.Subset.rfl)),
         fun s hs x hx => hRF1.2.2.2.2.2.2.2.2.2.2.1 s hs x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         hRF1.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.Subset.rfl) Set.Subset.rfl)),
         hRF1.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.Subset.rfl) Set.Subset.rfl)),
         fun _ _ _ _ _ h => h.elim,
         fun s hs x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         fun x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         fun x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         fun s hs x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         fun s hs x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩,
         fun s hs x hx => hRF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs x ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩⟩
      have hBrev2 : f4FamilyIsAnalytic 1 (s6RevTimeDom R_a t1 ×ˢ (Metric.ball t1 δ2 ×ˢ (Set.univ : Set Unit))) O_mid
          (fun y => f1ZSmul (-1) (B_fwd (y.2.1 - y.1) μ)) :=
        s6Family_smul (-1) (s6Family_comp
          (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 hOmid_big)
          (hDs_star.1.prod (Metric.isOpen_ball.prod isOpen_univ))
          (fun _ _ => ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst).prod analyticAt_const)
          (fun y hy => ⟨hsub_ball y.2.1 (Metric.ball_subset_ball (min_le_right _ _) hy.2.1) y.1 hy.1, hμ⟩))
      have hX2 : f4FamilyIsAnalytic m (Metric.ball t1 δ2 ×ˢ (Set.univ : Set Unit)) W_z (fun x => Q_fwd x.1) :=
        s6Family_comp hX_fam (Metric.isOpen_ball.prod isOpen_univ) (fun _ _ => analyticAt_fst)
          (fun x hx => Metric.ball_subset_ball (min_le_left _ _) hx.1)
      obtain ⟨_, hRel⟩ := s6NormalTransportZ_rel_analytic hTT hRF2 (B := fun s x => f1ZSmul (-1) (B_fwd (x.1 - s) μ)) hBrev2.1 hX2.1
      have hmem1 : (t1, (t1, ()), q0) ∈ {x : ℂ × (ℂ × Unit) × F1PhasePt |
          x.1 ∈ s6RevTimeDom R_a t1 ∧ x.2.1 ∈ Metric.ball t1 δ2 ×ˢ (Set.univ : Set Unit) ∧
          x.2.2 ∈ O_mid ∧ f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) x.2.1.1 x.1 x.2.2 ∈ W_z} :=
        ⟨hba_Ds (Metric.mem_ball_self hδ_t), ⟨Metric.mem_ball_self hδ2, trivial⟩, hWmid_Omid hq0,
         by unfold f4RevPhi; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q0 (hOmid_big (hWmid_Omid hq0))]; exact hz1_Wz⟩
      exact (hRel d _ hmem1).comp (f := fun t : ℂ => (t, (t, ()), q0))
        (analyticAt_id.prod ((analyticAt_id.prod analyticAt_const).prod analyticAt_const))
    -- Near `t = 0`, `T_f_4` Clause 6e(1) gives `Q_rev t μ m (Q_fwd t) d q0.1 q0.2 = Y d q0.1 q0.2`:
    have hNear0 : (fun t => Q_rev t μ m (Q_fwd t) d q0.1 q0.2 - Y d q0.1 q0.2) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      obtain ⟨ρ1, W1, hρ1, hball1, hW1_o, hW1_c, hq0_W1, hW1_src, hW1_big, hW1_map⟩ :=
        s6Conic_nbhd_flow hFwd_Wmid.1 (μ0 := ()) trivial hq0 (hWmid_Omid hq0)
      obtain ⟨ρ2, W2, hρ2, hball2, hW2_o, hW2_c, hq0_W2, hW2_sub, hW2_map⟩ :=
        s6Conic_nbhd_map Metric.isOpen_ball hWmid_o hWmid_c hWmid_Osrc hW1_o hW1_c
          (fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
            (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2) ⟨hball1 hx.1, hμ, hx.2⟩))
          (fun a ha z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (hball1 ha) μ hμ z hz c hc)
          (Metric.mem_ball_self hρ1) hq0
          (by rw [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q0 (hWmid_Osrc hq0)]; exact hq0_W1)
      have hFlow_loc : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) ρ1) (Set.univ : Set Unit) W_mid W1 O_mid
          (fun t _ => H t μ) (fun t _ => Φ t μ) (fun t _ => Ψ t μ) :=
        ⟨s6Ball_star hρ1, isOpen_univ, hWmid_o, hWmid_c, hW1_o, hW1_c, hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1, hW1_big,
         hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono hball1 Set.Subset.rfl),
         fun t ht => hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.1 t (hball1 ht),
         hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono hball1 Set.Subset.rfl),
         hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono hball1 Set.Subset.rfl),
         fun t ht _ _ q hq => ⟨hW1_map t ht q hq, hFwd_Wmid.2 t (hball1 ht) () q (hW1_big hq) (hW1_map t ht q hq)⟩,
         fun t ht => hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (hball1 ht),
         hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun t ht => hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (hball1 ht),
         fun t ht => hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (hball1 ht),
         fun t ht => hFwd_Wmid.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t (hball1 ht)⟩
      have hB_loc : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) ρ1 ×ˢ (Set.univ : Set Unit)) O_mid (fun x => B_fwd x.1 μ) :=
        s6Family_restrict hB_mid (Metric.isOpen_ball.prod isOpen_univ) (Set.prod_mono hball1 Set.Subset.rfl)
          hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 Set.Subset.rfl
      have hF4_loc := hF4.2.2.2.2.2.1 Unit (Metric.ball (0 : ℂ) ρ1) Set.univ W_mid W1 O_mid
        (fun t _ => H t μ) (fun t _ => Φ t μ) (fun t _ => Ψ t μ) (fun t _ => B_fwd t μ)
        hFlow_loc hB_loc (fun t ht _ _ q hq => hBpr t (hball1 ht) μ hμ q (hOmid_big hq))
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ2)] with t ht
      have hinv := hF4_loc.2.2.2.2.2.2.2.2.1 m t () W2 Y (hball2 ht) trivial hW2_o hW2_c hW2_sub (hW2_map t ht) hY d q0 hq0_W2
      exact sub_eq_zero.mpr hinv
    exact sub_eq_zero.mp (s6Star_eq_zero_of_eventually (s6Ball_star hRa) (fun t ht => (hAna_t t ht).sub analyticAt_const) hNear0 a0 ha0)
  -- Now prove the Leibniz ODE at any `(a0, d, q0)`:
  intro a0 ha0 d hdm q0 hq0
  set z0 : F1PhasePt := Ψ a0 μ q0
  have hz0_U : z0 ∈ U_src_rev := hWmid_map a0 ha0 μ hμ q0 hq0
  have hΦz0 : Φ a0 μ z0 = q0 := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 ha0 μ hμ q0 (hWmid_Osrc hq0)).2
  obtain ⟨δ, W_z0, hδ, hball_δ, hWz0_o, hWz0_c, hz0_Wz0, hWz0_sub, hWz0_map⟩ :=
    s6Conic_nbhd_map Metric.isOpen_ball hUsrc_o hUsrc_c (hUsrc_Omid.trans hOmid_big) hWmid_o hWmid_c
      (fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2) ⟨hx.1, hμ, hx.2⟩))
      (fun a ha q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ q hq c hc)
      ha0 hz0_U (by rw [hΦz0]; exact hq0)
  -- Step 1: On `W_z0` for all `a ∈ ball a0 δ`, `Q_fwd(a)(R(a)) = P(a)` by `T_f_4` Clause 6e(2) on `(O_src, U_src_rev, O_big)`!
  have hFlow_Usrc : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src U_src_rev O_big H Φ Ψ :=
    ⟨hFlow.1, hFlow.2.1, hFlow.2.2.1, hFlow.2.2.2.1, hUsrc_o, hUsrc_c, hFlow.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.1,
     fun _ h => hFlow.2.2.2.2.2.2.2.2.1 h.2, hFlow.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.1,
     hFlow.2.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
     fun t ht μ' hμ' q hq => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ' hμ' q hq.2,
     hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hF4_U := hF4.2.2.2.2.2.1 E (Metric.ball (0 : ℂ) R_a) Ω_μ O_src U_src_rev O_big H Φ Ψ B_fwd hFlow_Usrc hB hBpr
  have hQfwd_R : ∀ a ∈ Metric.ball a0 δ,
      f1ZEqOn W_z0 (f4NormalTransportZ (fun τ => B_fwd τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m (R a) a) (P a) :=
    fun a ha => hF4_U.2.2.2.2.2.2.2.2.2 m a μ W_mid W_z0 (P a) (hball_δ ha) hμ hWmid_o hWmid_c hWmid_Osrc
      hWz0_o hWz0_c hWz0_sub (hWmid_map a (hball_δ ha) μ hμ) (hWz0_map a ha)
      (s6Family_eval (s6Family_restrict hP Metric.isOpen_ball Set.Subset.rfl hUsrc_o hUsrc_c (fun _ h => h.1)) (hball_δ ha))
  -- Step 2: 2-variable transport `F(s, t) := Q_fwd(s)(R(t))` is jointly analytic on `(ball a0 δ ×ˢ ball a0 δ) ×ˢ W_z0`!
  have hFlow_2 : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Metric.ball a0 δ) W_mid ∅ O_mid
      (fun s _ => H s μ) (fun s _ => Φ s μ) (fun s _ => Ψ s μ) :=
    ⟨s6Ball_star hRa, Metric.isOpen_ball, hWmid_o, hWmid_c, isOpen_empty, fun _ h => h.elim,
     hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1, Set.empty_subset _,
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlowBig.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hOmid_big hx.2.2⟩),
     fun t ht _ _ q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q (hOmid_big hq) c hc,
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hOmid_big hx.2.2⟩),
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hWmid_Osrc hx.2.2⟩),
     fun _ _ _ _ _ h => h.elim,
     fun t ht _ _ z hz => ⟨hSrcMid t ht μ hμ z (hWmid_Osrc hz), (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hWmid_Osrc hz)).2⟩,
     fun _ _ q hq => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big hq),
     fun _ _ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ z (hWmid_Osrc hz),
     fun t ht _ _ q hq c hc => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q (hOmid_big hq) c hc,
     fun t ht _ _ z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ z (hWmid_Osrc hz) c hc,
     fun t ht _ _ q hq i => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ q (hOmid_big hq) i⟩
  have hB_2 : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Metric.ball a0 δ) O_mid (fun x => B_fwd x.1 μ) :=
    s6Family_comp (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 hOmid_big)
      (Metric.isOpen_ball.prod Metric.isOpen_ball) (fun _ _ => analyticAt_fst.prod analyticAt_const) (fun x hx => ⟨hx.1, hμ⟩)
  have hEnd2 := s6TubeTransport_endpoint hTT hFlow_2
    (fun t ht _ _ q hq _ => (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q hq).2) hB_2
    (fun t ht _ _ q hq => hBpr t ht μ hμ q (hOmid_big hq))
  set Q_fwd_m : ℂ → F1ZSym → F1ZSym := fun s X =>
    f4NormalTransportZ (fun τ => B_fwd τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m X s
  have hF_fam : f4FamilyIsAnalytic m (Metric.ball a0 δ ×ˢ Metric.ball a0 δ) W_z0 (fun x : ℂ × ℂ => Q_fwd_m x.1 (R x.2)) :=
    hEnd2.1 (ℂ × ℂ) m (Metric.ball a0 δ ×ˢ Metric.ball a0 δ) Prod.fst Prod.snd W_z0 R
      (Metric.isOpen_ball.prod Metric.isOpen_ball) (fun _ _ => analyticAt_fst) (fun _ _ => analyticAt_snd)
      (fun x hx => ⟨hball_δ hx.1, hx.2⟩) hWz0_o hWz0_c (hWz0_sub.trans hUsrc_Omid) (fun x hx z hz => hWz0_map x.1 hx.1 z hz)
      (s6Family_restrict hR_fam Metric.isOpen_ball hball_δ hWmid_o hWmid_c Set.Subset.rfl)
  -- Step 3: On `W_z0`, `Q_fwd_m a0 (R' a0) = P' a0 - [B_fwd a0 μ, P a0]` by 2-variable differentiation at `(a0, a0)`!
  have hDiff_R := s6DiffQuot_family hTT hδ
    (s6Family_restrict hR_fam Metric.isOpen_ball hball_δ hWmid_o hWmid_c Set.Subset.rfl)
    (s6Family_restrict hR'_fam Metric.isOpen_ball hball_δ hWmid_o hWmid_c Set.Subset.rfl)
    (fun a ha e he q hq =>
      (((hR_fam.1.2.2.2.2 (m - e).toNat).1 (a, q) ⟨hball_δ ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
        (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt |> fun h => by
          have hme : m - ((m - e).toNat : ℤ) = e := by omega
          simpa only [Function.comp_def, hme] using h)
  set G_R : ℂ → F1ZSym := fun a e y p => if a = a0 then R' a0 e y p else (a - a0)⁻¹ * (R a e y p - R a0 e y p)
  have hFlow_G : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Metric.ball a0 (δ / 2)) W_mid ∅ O_mid
      (fun s _ => H s μ) (fun s _ => Φ s μ) (fun s _ => Ψ s μ) :=
    ⟨hFlow_2.1, Metric.isOpen_ball, hFlow_2.2.2.1, hFlow_2.2.2.2.1, hFlow_2.2.2.2.2.1, hFlow_2.2.2.2.2.2.1,
     hFlow_2.2.2.2.2.2.2.1, hFlow_2.2.2.2.2.2.2.2.1, hFlow_2.2.2.2.2.2.2.2.2.1,
     hFlow_2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Metric.ball_subset_ball (half_le_self hδ.le)) Set.Subset.rfl)),
     fun t ht a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.1 t ht a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     hFlow_2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Metric.ball_subset_ball (half_le_self hδ.le)) Set.Subset.rfl)),
     hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Metric.ball_subset_ball (half_le_self hδ.le)) Set.Subset.rfl)),
     fun _ _ _ _ _ h => h.elim,
     fun t ht a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     fun a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     fun a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     fun t ht a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     fun t ht a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht a (Metric.ball_subset_ball (half_le_self hδ.le) ha),
     fun t ht a ha => hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht a (Metric.ball_subset_ball (half_le_self hδ.le) ha)⟩
  have hB_G : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Metric.ball a0 (δ / 2)) O_mid (fun x => B_fwd x.1 μ) :=
    s6Family_restrict hB_2 (Metric.isOpen_ball.prod Metric.isOpen_ball)
      (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (half_le_self hδ.le))) hFlowBig.2.2.2.2.1 hFlowBig.2.2.2.2.2.1 Set.Subset.rfl
  have hEndG := s6TubeTransport_endpoint hTT hFlow_G
    (fun t ht _ _ q hq _ => (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q hq).2) hB_G
    (fun t ht _ _ q hq => hBpr t ht μ hμ q (hOmid_big hq))
  have hQG_fam : f4FamilyIsAnalytic m (Metric.ball a0 (δ / 2)) W_z0 (fun t => Q_fwd_m a0 (G_R t)) :=
    hEndG.1 ℂ m (Metric.ball a0 (δ / 2)) (fun _ => a0) id W_z0 G_R
      Metric.isOpen_ball (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id)
      (fun t ht => ⟨ha0, ht⟩) hWz0_o hWz0_c (hWz0_sub.trans hUsrc_Omid)
      (fun _ _ z hz => hWz0_map a0 (Metric.mem_ball_self hδ) z hz) hDiff_R.1
  have hQfwd_R'_eq : f1ZEqOn W_z0 (Q_fwd_m a0 (R' a0)) (f1ZSub (P' a0) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) := by
    intro e z hz
    by_cases hem : e ≤ m
    · set k : ℕ := (m - e).toNat
      have hmk : m - (k : ℤ) = e := by omega
      -- Partial derivative of `F(s, t) = Q_fwd_m s (R t)` in `t` at `(a0, a0)` is `Q_fwd_m a0 (R' a0) e z.1 z.2`:
      have hd_t : HasDerivAt (fun t => Q_fwd_m a0 (R t) e z.1 z.2) (Q_fwd_m a0 (R' a0) e z.1 z.2) a0 := by
        have hcont : ContinuousAt (fun t : ℂ => Q_fwd_m a0 (G_R t) e z.1 z.2) a0 := by
          rw [← hmk]
          exact (((hQG_fam.1.2.2.2.2 k).1 (a0, z) ⟨Metric.mem_ball_self (half_pos hδ), hz⟩).comp
            (f := fun t : ℂ => (t, z)) (analyticAt_id.prod analyticAt_const)).continuousAt
        have hGa0 : G_R a0 = R' a0 := by ext e' y' p'; simp [G_R]
        have hlim : Filter.Tendsto (fun t : ℂ => (t - a0)⁻¹ * (Q_fwd_m a0 (R t) e z.1 z.2 - Q_fwd_m a0 (R a0) e z.1 z.2))
            (𝓝[≠] a0) (𝓝 (Q_fwd_m a0 (R' a0) e z.1 z.2)) := by
          have h1 : Filter.Tendsto (fun t : ℂ => Q_fwd_m a0 (G_R t) e z.1 z.2) (𝓝[≠] a0) (𝓝 (Q_fwd_m a0 (R' a0) e z.1 z.2)) := by
            rw [← hGa0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ))),
            self_mem_nhdsWithin] with t ht hne
          have ht_δ : t ∈ Metric.ball a0 δ := Metric.ball_subset_ball (half_le_self hδ.le) ht
          have hSub_eq : f1ZEqOn W_mid (f1ZAdd (R t) (f1ZSmul (-1) (R a0))) (f1ZSmul (t - a0) (G_R t)) := fun e' w hw => by
            have h := hDiff_R.2 t ht e' w hw; unfold f1ZSub f1ZSmul at h; unfold f1ZAdd f1ZSmul; linear_combination h
          have hQ_congr := s6NormalTransportZ_congr (B := fun τ => B_fwd τ μ) (Φ := fun τ => Φ τ μ) (m := m) (s6Ball_star hRa) hWmid_o hWz0_o hFlowBig.2.2.2.2.1
            (fun τ hτ => by
              have hc := hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
                (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
                (fun w hw => ⟨hτ, hμ, hOmid_big hw⟩)
              simpa only [Function.comp_def, id_eq] using hc)
            (fun τ hτ w hw => ⟨hSrcMid τ hτ μ hμ w (hWmid_Osrc hw), (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ μ hμ w (hWmid_Osrc hw)).2⟩)
            ha0 (hWz0_map a0 (Metric.mem_ball_self hδ)) (hWz0_sub.trans hUsrc_Omid) hSub_eq e z hz
          have hEnd_pt := hEnd2.2.2 a0 a0 z ha0 (Metric.mem_ball_self hδ) (hUsrc_Omid (hWz0_sub hz))
            (hWz0_map a0 (Metric.mem_ball_self hδ) z hz)
          have hRt_A := s6Family_eval hR_fam (hball_δ ht_δ)
          have hRa0_A := s6Family_eval hR_fam ha0
          have hGt_A := s6Family_eval hDiff_R.1 ht
          have hlin1 := (hEnd_pt.2.2.1 m (-1) (R t) (f1ZSmul (-1) (R a0)) hRt_A (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid m (-1) (R a0) hRa0_A)).1 e
          have hlin2 := (hEnd_pt.2.2.1 m (-1) (R a0) (R a0) hRa0_A hRa0_A).2 e
          have hlin3 := (hEnd_pt.2.2.1 m (t - a0) (G_R t) (G_R t) hGt_A hGt_A).2 e
          dsimp only at hlin1 hlin2 hlin3
          rw [hlin1] at hQ_congr
          unfold f1ZAdd at hQ_congr
          rw [hlin2, hlin3] at hQ_congr
          unfold f1ZSmul at hQ_congr
          have hEq : Q_fwd_m a0 (R t) e z.1 z.2 - Q_fwd_m a0 (R a0) e z.1 z.2 = (t - a0) * Q_fwd_m a0 (G_R t) e z.1 z.2 := by linear_combination hQ_congr
          rw [hEq, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hmap_t : Filter.Tendsto (fun u : ℂ => a0 + u) (𝓝[≠] 0) (𝓝[≠] a0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => by
            have hu0 : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
            exact Set.mem_compl_singleton_iff.mpr (by simpa using hu0)⟩
          have hc : ContinuousAt (fun u : ℂ => a0 + u) 0 := continuousAt_const.add continuousAt_id
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hcomp_lim : Filter.Tendsto (fun u : ℂ => ((a0 + u) - a0)⁻¹ * (Q_fwd_m a0 (R (a0 + u)) e z.1 z.2 - Q_fwd_m a0 (R a0) e z.1 z.2))
            (𝓝[≠] 0) (𝓝 (Q_fwd_m a0 (R' a0) e z.1 z.2)) := hlim.comp hmap_t
        simpa only [add_sub_cancel_left, smul_eq_mul] using hcomp_lim
      -- Partial derivative of `F(s, t)` in `s` at `(a0, a0)` is `[B_fwd a0 μ, P a0] e z.1 z.2`:
      have hd_s : HasDerivAt (fun s => Q_fwd_m s (R a0) e z.1 z.2) (f1ZComm 1 m (B_fwd a0 μ) (P a0) e z.1 z.2) a0 := by
        have h1 := (hEnd2.2.2 a0 a0 z ha0 (Metric.mem_ball_self hδ) (hUsrc_Omid (hWz0_sub hz))
          (hWz0_map a0 (Metric.mem_ball_self hδ) z hz)).2.2.2.2.2.2 m (R a0) (s6Family_eval hR_fam ha0) e hem
        have hC_eq : f1ZComm 1 m (B_fwd a0 μ) (Q_fwd_m a0 (R a0)) e z.1 z.2 = f1ZComm 1 m (B_fwd a0 μ) (P a0) e z.1 z.2 := by
          unfold f1ZComm f1ZSub
          rw [hF1.2.2.2.2.2.2.2.2.2.2.2.1 W_z0 hWz0_o 1 m (B_fwd a0 μ) (B_fwd a0 μ) _ _ (fun _ _ _ => rfl) (hQfwd_R a0 (Metric.mem_ball_self hδ)) e z hz,
            hF1.2.2.2.2.2.2.2.2.2.2.2.1 W_z0 hWz0_o m 1 _ _ (B_fwd a0 μ) (B_fwd a0 μ) (hQfwd_R a0 (Metric.mem_ball_self hδ)) (fun _ _ _ => rfl) e z hz]
        rwa [hC_eq] at h1
      -- Combine via 2-variable chain rule on `f(s, t) := Q_fwd_m s (R t) e z.1 z.2`:
      let f : ℂ × ℂ → ℂ := fun p => Q_fwd_m p.1 (R p.2) e z.1 z.2
      have hf_diff : DifferentiableAt ℂ f (a0, a0) := by
        have hana : AnalyticAt ℂ f (a0, a0) := by
          have h1 := ((hF_fam.1.2.2.2.2 k).1 ((a0, a0), z) ⟨⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩, hz⟩).comp
            (f := fun p : ℂ × ℂ => (p, z)) (analyticAt_id.prod analyticAt_const)
          simpa only [Function.comp_def, hmk] using h1
        exact hana.differentiableAt
      have hid : HasFDerivAt (fun x : ℂ => x) (ContinuousLinearMap.id ℂ ℂ) a0 := hasFDerivAt_id a0
      have hcst : HasFDerivAt (fun _ : ℂ => a0) (0 : ℂ →L[ℂ] ℂ) a0 := hasFDerivAt_const a0 a0
      have hdiag : HasDerivAt (fun a => f (a, a)) (fderiv ℂ f (a0, a0) (1, 1)) a0 :=
        (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (x, x)) a0 (hid.prodMk hid)).hasDerivAt
      have h10 : fderiv ℂ f (a0, a0) (1, 0) = f1ZComm 1 m (B_fwd a0 μ) (P a0) e z.1 z.2 :=
        (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (x, a0)) a0 (hid.prodMk hcst)).hasDerivAt.unique hd_s
      have h01 : fderiv ℂ f (a0, a0) (0, 1) = Q_fwd_m a0 (R' a0) e z.1 z.2 :=
        (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (a0, x)) a0 (hcst.prodMk hid)).hasDerivAt.unique hd_t
      have hsum : fderiv ℂ f (a0, a0) (1, 1) = f1ZComm 1 m (B_fwd a0 μ) (P a0) e z.1 z.2 + Q_fwd_m a0 (R' a0) e z.1 z.2 := by
        rw [show ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_add, h10, h01]
      have hdiag_P : HasDerivAt (fun a => f (a, a)) (P' a0 e z.1 z.2) a0 := by
        have hP_diff : HasDerivAt (fun a => P a e z.1 z.2) (P' a0 e z.1 z.2) a0 := by
          have hana := ((hP.1.2.2.2.2 k).1 (a0, z) ⟨ha0, (hWz0_sub hz).1⟩).comp
            (f := fun τ : ℂ => (τ, z)) (analyticAt_id.prod analyticAt_const)
          simpa only [Function.comp_def, hmk] using hana.differentiableAt.hasDerivAt
        exact hP_diff.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
          fun a ha => hQfwd_R a ha e z hz)
      have hEq_sum := hdiag.unique hdiag_P
      rw [hsum] at hEq_sum; unfold f1ZSub; linear_combination hEq_sum
    · have h1 : Q_fwd_m a0 (R' a0) e z.1 z.2 = 0 := by unfold Q_fwd_m f4NormalTransportZ f1OfDrop; rw [ite_eq_right hem]
      have h2 : P' a0 e z.1 z.2 = 0 := hP'_fam.1.2.2.2.1 a0 ha0 e (by omega) z (hWz0_sub hz).1
      have h3 : f1ZComm 1 m (B_fwd a0 μ) (P a0) e z.1 z.2 = 0 :=
        (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 W_z0 1 m (B_fwd a0 μ) (P a0)).1 e (by omega) z hz
      unfold f1ZSub; rw [h1, h2, h3, sub_zero]
  -- Step 4: Apply `Q_rev a0` at `q0 ∈ W_mid` using `U_src := W_z0` (where both sides are analytic & equal!)!
  obtain ⟨hδ_a, hDs_star, hba_sub, hba_Ds, hsub_ball⟩ := s6RevTimeDom_props ha0
  have hWz0_Osrc : ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ' ∈ Ω_μ, ∀ z ∈ W_z0, Φ a μ' z ∈ O_src :=
    fun a ha μ' hμ' z hz => (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ' hμ' z (hWz0_sub hz).2).1
  obtain ⟨hRF_z, hRL_z⟩ := s6RevFlow_isClassicalTubeFlow hTT hFlowBig hFlow hSrcMid hWz0_o hWz0_c (hWz0_sub.trans hUsrc_Omid) hWz0_Osrc ha0
  have hBrev_z : f4FamilyIsAnalytic 1 (s6RevTimeDom R_a a0 ×ˢ (Metric.ball a0 ((R_a - ‖a0‖) / 4) ×ˢ Ω_μ)) O_mid
      (fun y => f1ZSmul (-1) (B_fwd (y.2.1 - y.1) y.2.2)) :=
    (hRevPkg a0 ha0).2.2.1
  have hEnd_z := s6TubeTransport_endpoint hTT hRF_z hRL_z hBrev_z (hRevPkg a0 ha0).2.2.2
  have ha0_Ds : a0 ∈ s6RevTimeDom R_a a0 := hba_Ds (Metric.mem_ball_self hδ_a)
  have hx0_mem : (a0, μ) ∈ Metric.ball a0 ((R_a - ‖a0‖) / 4) ×ˢ Ω_μ := ⟨Metric.mem_ball_self hδ_a, hμ⟩
  have hΦrev_q0 : f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a0 a0 q0 = z0 := by
    unfold f4RevPhi z0; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q0 (hOmid_big (hWmid_Omid hq0))]
  -- Open neighborhood `W_q0` of `q0` inside `W_mid` mapped by `Ψ a0 μ` into `W_z0` (for `s6NormalTransportZ_congr`):
  obtain ⟨δ_q0, W_q0, hδq0, _, hWq0_o, _, hq0_Wq0, hWq0_sub, hWq0_map⟩ :=
    s6Conic_nbhd_map Metric.isOpen_ball hWmid_o hWmid_c hWmid_Osrc hWz0_o hWz0_c
      (fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
        (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2) ⟨hx.1, hμ, hx.2⟩))
      (fun a ha z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z hz c hc)
      ha0 hq0 hz0_Wz0
  have hStep4_congr : Q_rev a0 μ m (Q_fwd_m a0 (R' a0)) d q0.1 q0.2 =
      Q_rev a0 μ m (f1ZSub (P' a0) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) d q0.1 q0.2 :=
    s6NormalTransportZ_congr (Φ := fun s => f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) a0 s) hDs_star hWz0_o hWq0_o hFlowBig.2.2.2.2.1
      (fun τ hτ => by
        have hc := hRF_z.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          (fun w hw => ⟨hτ, hx0_mem, hw⟩)
        simpa only [Function.comp_def, id_eq] using hc)
      (fun τ hτ z hz => hRF_z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ (a0, μ) hx0_mem z hz)
      ha0_Ds (fun w hw => by
        unfold f4RevPhi; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ w (hOmid_big (hWmid_Omid (hWq0_sub hw)))]
        exact hWq0_map a0 (Metric.mem_ball_self hδq0) w hw)
      (hWq0_sub.trans hWmid_Omid) hQfwd_R'_eq d q0 hq0_Wq0
  -- Expand `Q_rev a0 μ m (P' a0 - [B_fwd a0 μ, P a0])` at `q0` using `hEnd_z.2.2`:
  have hPt_z := hEnd_z.2.2 a0 (a0, μ) q0 ha0_Ds hx0_mem (hWmid_Omid hq0) (by rw [hΦrev_q0]; exact hz0_Wz0)
  have hP'_Wz : f1ZIsAnalytic m W_z0 (P' a0) :=
    s6Family_eval (s6Family_restrict hP'_fam Metric.isOpen_ball Set.Subset.rfl hWz0_o hWz0_c (fun _ h => (hWz0_sub h).1)) ha0
  have hP_Wz : f1ZIsAnalytic m W_z0 (P a0) :=
    s6Family_eval (s6Family_restrict hP Metric.isOpen_ball Set.Subset.rfl hWz0_o hWz0_c (fun _ h => (hWz0_sub h).1)) ha0
  have hB_Wz : f1ZIsAnalytic 1 W_z0 (B_fwd a0 μ) :=
    s6Family_eval (x := (a0, μ)) (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl hWz0_o hWz0_c
      (fun _ h => hOmid_big (hUsrc_Omid (hWz0_sub h)))) ⟨ha0, hμ⟩
  have hC_Wz : f1ZIsAnalytic m W_z0 (f1ZComm 1 m (B_fwd a0 μ) (P a0)) := by
    have h1 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 W_z0 1 m (B_fwd a0 μ) (P a0) hB_Wz hP_Wz
    simpa only [show (1 : ℤ) + m - 1 = m by omega] using h1
  have hNegC_Wz : f1ZIsAnalytic m W_z0 (f1ZSmul (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) :=
    hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_z0 m (-1) _ hC_Wz
  have hSub_eq_add : f1ZSub (P' a0) (f1ZComm 1 m (B_fwd a0 μ) (P a0)) =
      f1ZAdd (P' a0) (f1ZSmul (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) := by
    ext e y p; unfold f1ZSub f1ZAdd f1ZSmul; ring
  have hComm_eq_add : f1ZComm 1 m (B_fwd a0 μ) (P a0) =
      f1ZAdd (f1ZProd 1 m (B_fwd a0 μ) (P a0)) (f1ZSmul (-1) (f1ZProd m 1 (P a0) (B_fwd a0 μ))) := by
    ext e y p; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
  have hBP_Wz : f1ZIsAnalytic (1 + m) W_z0 (f1ZProd 1 m (B_fwd a0 μ) (P a0)) :=
    hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W_z0 1 m _ _ hB_Wz hP_Wz
  have hPB_Wz : f1ZIsAnalytic (1 + m) W_z0 (f1ZProd m 1 (P a0) (B_fwd a0 μ)) := by
    have h1 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W_z0 m 1 _ _ hP_Wz hB_Wz
    rwa [add_comm] at h1
  have hExpand : Q_rev a0 μ m (f1ZSub (P' a0) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) d q0.1 q0.2 =
      f1ZComm 1 m (f1ZSmul (-1) (R_B a0 μ)) (R a0) d q0.1 q0.2 + Q_rev a0 μ m (P' a0) d q0.1 q0.2 := by
    have hL1 : Q_rev a0 μ m (f1ZAdd (P' a0) (f1ZSmul (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0)))) d q0.1 q0.2 =
        f1ZAdd (Q_rev a0 μ m (P' a0)) (Q_rev a0 μ m (f1ZSmul (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0)))) d q0.1 q0.2 :=
      (hPt_z.2.2.1 m (-1) (P' a0) _ hP'_Wz hNegC_Wz).1 d
    have hL2 : Q_rev a0 μ m (f1ZSmul (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0))) d q0.1 q0.2 =
        f1ZSmul (-1) (Q_rev a0 μ m (f1ZComm 1 m (B_fwd a0 μ) (P a0))) d q0.1 q0.2 :=
      (hPt_z.2.2.1 m (-1) (f1ZComm 1 m (B_fwd a0 μ) (P a0)) _ hC_Wz hC_Wz).2 d
    have hL3 : Q_rev a0 μ (1 + m) (f1ZComm 1 m (B_fwd a0 μ) (P a0)) d q0.1 q0.2 =
        Q_rev a0 μ m (f1ZComm 1 m (B_fwd a0 μ) (P a0)) d q0.1 q0.2 :=
      hPt_z.1 m (1 + m) (f1ZComm 1 m (B_fwd a0 μ) (P a0)) (by omega) hC_Wz d
    have hL4 : Q_rev a0 μ (1 + m) (f1ZAdd (f1ZProd 1 m (B_fwd a0 μ) (P a0)) (f1ZSmul (-1) (f1ZProd m 1 (P a0) (B_fwd a0 μ)))) d q0.1 q0.2 =
        f1ZAdd (Q_rev a0 μ (1 + m) (f1ZProd 1 m (B_fwd a0 μ) (P a0))) (Q_rev a0 μ (1 + m) (f1ZSmul (-1) (f1ZProd m 1 (P a0) (B_fwd a0 μ)))) d q0.1 q0.2 :=
      (hPt_z.2.2.1 (1 + m) (-1) _ _ hBP_Wz (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_z0 (1 + m) (-1) _ hPB_Wz)).1 d
    have hL5 : Q_rev a0 μ (1 + m) (f1ZSmul (-1) (f1ZProd m 1 (P a0) (B_fwd a0 μ))) d q0.1 q0.2 =
        f1ZSmul (-1) (Q_rev a0 μ (1 + m) (f1ZProd m 1 (P a0) (B_fwd a0 μ))) d q0.1 q0.2 :=
      (hPt_z.2.2.1 (1 + m) (-1) _ _ hPB_Wz hPB_Wz).2 d
    have hL6 : Q_rev a0 μ (1 + m) (f1ZProd 1 m (B_fwd a0 μ) (P a0)) d q0.1 q0.2 =
        f1ZProd 1 m (R_B a0 μ) (R a0) d q0.1 q0.2 :=
      hPt_z.2.2.2.1 1 m (B_fwd a0 μ) (P a0) hB_Wz hP_Wz d
    rw [hSub_eq_add, hL1]; unfold f1ZAdd; rw [hL2]; unfold f1ZSmul; rw [← hL3, hComm_eq_add, hL4]; unfold f1ZAdd; rw [hL5]; unfold f1ZSmul; rw [hL6]
    have hPB_q0 : Q_rev a0 μ (1 + m) (f1ZProd m 1 (P a0) (B_fwd a0 μ)) d q0.1 q0.2 =
        f1ZProd m 1 (R a0) (R_B a0 μ) d q0.1 q0.2 := by
      have h1 := hPt_z.2.2.2.1 m 1 (P a0) (B_fwd a0 μ) hP_Wz hB_Wz d
      have h2 : Q_rev a0 μ (m + 1) (f1ZProd m 1 (P a0) (B_fwd a0 μ)) = Q_rev a0 μ (1 + m) (f1ZProd m 1 (P a0) (B_fwd a0 μ)) := by
        rw [add_comm]
      rw [← h2]; exact h1
    rw [hPB_q0]
    -- Rewrite `f1ZComm 1 m (f1ZSmul (-1) (R_B a0 μ)) (R a0)` using `hF1` scalar linearity of `f1ZProd` on `W_mid`!
    have hRB_Wmid : f1ZIsAnalytic 1 W_mid (R_B a0 μ) := by
      have hRF_B := s6RevFlow_isClassicalTubeFlow hTT hFlowBig hFlow hSrcMid hFlow.2.2.2.2.1 hFlow.2.2.2.2.2.1 hOtgt_Omid
        (fun a ha μ' hμ' z hz => (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ' hμ' z hz).1) ha0
      have hEnd_B := s6TubeTransport_endpoint hTT hRF_B.1 hRF_B.2 hBrev_z (hRevPkg a0 ha0).2.2.2
      exact hEnd_B.2.1 1 a0 (a0, μ) W_mid (B_fwd a0 μ) ha0_Ds hx0_mem hWmid_o hWmid_c hWmid_Omid
        (fun q hq => by
          unfold f4RevPhi; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hOmid_big (hWmid_Omid hq))]
          exact (hWmid_map a0 ha0 μ hμ q hq).2)
        (s6Family_eval (x := (a0, μ)) (s6Family_restrict hB (Metric.isOpen_ball.prod hFlow.2.1) Set.Subset.rfl
          hFlow.2.2.2.2.1 hFlow.2.2.2.2.2.1 (hOtgt_Omid.trans hOmid_big)) ⟨ha0, hμ⟩)
    have h1 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 m W_mid hWmid_o (-1) (R_B a0 μ) (R a0)
      (fun r => (hRB_Wmid.2.2.2.1 r).1) d q0 hq0
    have h2 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m 1 W_mid hWmid_o (-1) (R a0) (R_B a0 μ)
      (fun r => (hRB_Wmid.2.2.2.1 r).1) d q0 hq0
    change _ = f1ZProd 1 m (f1ZSmul (-1) (R_B a0 μ)) (R a0) d q0.1 q0.2 -
      f1ZProd m 1 (R a0) (f1ZSmul (-1) (R_B a0 μ)) d q0.1 q0.2 + Q_rev a0 μ m (P' a0) d q0.1 q0.2
    rw [h1, h2]; unfold f1ZSmul; ring
  have hR'_eq : R' a0 d q0.1 q0.2 =
      f1ZComm 1 m (f1ZSmul (-1) (R_B a0 μ)) (R a0) d q0.1 q0.2 + Q_rev a0 μ m (P' a0) d q0.1 q0.2 := by
    rw [← hQrev_Qfwd_id a0 q0 (R' a0) ha0 hq0 (s6Family_eval hR'_fam ha0) d, hStep4_congr, hExpand]
  have hDiff : DifferentiableAt ℂ (fun τ => R τ d q0.1 q0.2) a0 := by
    have h1 := ((hR_fam.1.2.2.2.2 (m - d).toNat).1 (a0, q0) ⟨ha0, hq0⟩).comp
      (f := fun τ : ℂ => (τ, q0)) (analyticAt_id.prod analyticAt_const)
    have hmd : m - ((m - d).toNat : ℤ) = d := by omega
    simpa only [Function.comp_def, hmd] using h1.differentiableAt
  rw [← hR'_eq]; exact hDiff.hasDerivAt

/-- **Unified Oriented Edge Engine** (all three orientations: `i = j`, forward `isFwd i j = true`,
and reverse `isFwd i j = false`): for ANY `f4EdgeDomainCompat` pair `(V_src, W_tgt)`, provides
joint family preservation, initial value `φ0 i j`, Leibniz evolution ODE with generator `B_act i j`,
and all pointwise algebra/filtration/adjoint/principal-symbol laws. -/
private theorem s6EdgeEngine (hF1 : T_f_1_local_model_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hTT : T_f_6_tube_transport_v1)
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
    -- (1) Joint family preservation:
    (∀ (m : ℤ) (P : (ℂ × E) → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) V_src P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) W_tgt (fun x => φ i j x.1 x.2 m (P x))) ∧
    -- (2) Fixed-`μ` 1-parameter family preservation, initial value `φ0 i j`, and Leibniz ODE:
    (∀ (m : ℤ) (μ : E) (P : ℂ → F1ZSym), μ ∈ Ω_μ →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) V_src P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_tgt (fun a => φ i j a μ m (P a)) ∧
      f1ZEqOn W_tgt (φ i j 0 μ m (P 0)) (φ0 i j (P 0)) ∧
      ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_tgt,
        HasDerivAt (fun τ => φ i j τ μ m (P τ) d q.1 q.2)
          (f1ZComm 1 m (B_act i j a μ) (φ i j a μ m (P a)) d q.1 q.2 +
            φ i j a μ m (fun e y p => deriv (fun τ => P τ e y p) a) d q.1 q.2) a) ∧
    -- (3) Pointwise morphism laws for any `a ∈ ball 0 R_a`, `μ ∈ Ω_μ`:
    (∀ (a : ℂ) (μ : E), a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
      (∀ (m : ℤ) (P1 P2 : F1ZSym), f1ZEqOn V_src P1 P2 → f1ZEqOn W_tgt (φ i j a μ m P1) (φ i j a μ m P2)) ∧
      (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V_src P →
        f1ZEqOn W_tgt (φ i j a μ m' P) (φ i j a μ m P)) ∧
      f1ZEqOn W_tgt (φ i j a μ 0 f1ZOne) f1ZOne ∧
      (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic m V_src P2 →
        f1ZEqOn W_tgt (φ i j a μ m (f1ZAdd P1 P2)) (f1ZAdd (φ i j a μ m P1) (φ i j a μ m P2)) ∧
        f1ZEqOn W_tgt (φ i j a μ m (f1ZSmul c P1)) (f1ZSmul c (φ i j a μ m P1))) ∧
      (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic n V_src P2 →
        f1ZEqOn W_tgt (φ i j a μ (m + n) (f1ZProd m n P1 P2)) (f1ZProd m n (φ i j a μ m P1) (φ i j a μ n P2))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        f1ZEqOn W_tgt (φ i j a μ m (f1ZAdjoint m P)) (f1ZAdjoint m (φ i j a μ m P))) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
        ∀ q ∈ W_tgt, f1Principal m (φ i j a μ m P) q = E_cl i j a μ (f1Principal m P) q) ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P → f1ZIsAnalytic m W_tgt (φ i j a μ m P))) := by
  intro B_fwd φ B_act E_cl
  have hRa : 0 < R_a := by linarith [hFam.1]
  have hΩμ : IsOpen Ω_μ := hFam.2.1
  have hAntisym := hFam.2.2.1
  have hOpens := hFam.2.2.2.2.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  by_cases hij : i = j
  · -- Case 1: diagonal `i = j`
    have hMap : f4IsAnalyticLocalOpMap V_src W_tgt (φ0 i j) (E0 i j) := by
      unfold f4EdgeDomainCompat at hComp; simpa only [hij, ↓reduceIte] using hComp
    have hφ_eq : ∀ a μ m P, φ i j a μ m P = φ0 i j P := fun a μ m P => by
      unfold φ f4OrientedOverlapMap; simp only [hij, ↓reduceIte]
    have hB_eq : ∀ a μ, B_act i j a μ = f1ZZero := fun a μ => by
      unfold B_act f4OrientedGen; simp only [hij, ↓reduceIte]
    have hE_eq : ∀ a μ f, E_cl i j a μ f = E0 i j f := fun a μ f => by
      unfold E_cl f4OrientedClassicalAction; simp only [hij, ↓reduceIte]
    refine ⟨fun m P hP => by simpa only [hφ_eq] using hMap.2 (ℂ × E) (Metric.ball 0 R_a ×ˢ Ω_μ) m P hP,
      fun m μ P _ hP => ?_, fun a μ _ _ => ?_⟩
    · refine ⟨by simpa only [hφ_eq] using hMap.2 ℂ (Metric.ball 0 R_a) m P hP,
        fun d q hq => by rw [hφ_eq], fun a ha d hdm q hq => ?_⟩
      have hhd := s6AnalyticLocalOpMap_hasDerivAt hTT hMap hP (s6Family_deriv hP)
        (fun a' ha' e he z hz => by
          have h1 := ((hP.1.2.2.2.2 (m - e).toNat).1 (a', z) ⟨ha', hz⟩).comp
            (f := fun τ : ℂ => (τ, z)) (analyticAt_id.prod analyticAt_const)
          have hme : m - ((m - e).toNat : ℤ) = e := by omega
          simpa only [Function.comp_def, hme] using h1.differentiableAt.hasDerivAt) a ha d hdm q hq
      have hComm0 : f1ZComm 1 m f1ZZero (φ0 i j (P a)) d q.1 q.2 = 0 := by
        have hP0 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 m W_tgt hWtgt_o 0 f1ZZero (φ0 i j (P a))
          (fun _ _ _ => analyticAt_const) d q hq
        have hP1 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m 1 W_tgt hWtgt_o 0 (φ0 i j (P a)) f1ZZero
          (fun _ _ _ => analyticAt_const) d q hq
        have hZ0 : f1ZSmul (0 : ℂ) f1ZZero = f1ZZero := by ext _ _ _; simp [f1ZSmul, f1ZZero]
        rw [hZ0] at hP0 hP1; unfold f1ZComm f1ZSub; rw [hP0, hP1]; simp [f1ZSmul]
      simpa only [hφ_eq, hB_eq, hComm0, zero_add] using hhd
    · refine ⟨fun m P1 P2 hEq => by simpa only [hφ_eq] using hMap.1.1 P1 P2 hEq,
        fun m m' P _ _ d q hq => by rw [hφ_eq, hφ_eq],
        by simpa only [hφ_eq] using hMap.1.2.1,
        fun m c P1 P2 _ _ => ⟨by simpa only [hφ_eq] using hMap.1.2.2.1 P1 P2,
          by simpa only [hφ_eq] using hMap.1.2.2.2.1 c P1⟩,
        fun m n P1 P2 hP1 hP2 => by simpa only [hφ_eq] using hMap.1.2.2.2.2.2.1 m n P1 P2 hP1 hP2,
        fun m P hP => by simpa only [hφ_eq] using hMap.1.2.2.2.2.2.2 m P hP,
        fun m P hP q hq => by rw [hφ_eq, hE_eq]; exact (hMap.1.2.2.2.2.1 m P hP).2 q hq,
        fun m P hP => by rw [hφ_eq]; exact (hMap.1.2.2.2.2.1 m P hP).1⟩
  · by_cases hfwd : isFwd i j = true
    · -- Case 2: forward edge (`i ≠ j`, `isFwd i j = true`)
      have hComp' : ∃ W_mid : Set F1PhasePt,
          IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_src i j ∧ W_tgt ⊆ O_tgt i j ∧
          f4IsAnalyticLocalOpMap V_src W_mid (φ0 i j) (E0 i j) ∧
          ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ W_tgt, Φ i j a μ q ∈ W_mid := by
        unfold f4EdgeDomainCompat at hComp; simpa only [hij, hfwd, Bool.false_eq_true, ↓reduceIte] using hComp
      obtain ⟨W_mid, hWmid_o, hWmid_c, hWmid_sub, hWtgt_Otgt, hφ0_map, hΦ_map⟩ := hComp'
      obtain ⟨hFlowBig, hFlow, hSrcMid, _⟩ := hFlows i j hfwd
      have hO_ij := hOpens i j
      have hB_sk := s6SkewLift_family hTT (Metric.isOpen_ball.prod hΩμ) hO_ij.1 hO_ij.2.1
        (H := fun x : ℂ × E => H i j x.1 x.2)
        (fun x hx => s6Comp_ana ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩))
        (fun x hx => hFlow.2.2.2.2.2.2.2.2.2.2.1 x.1 hx.1 x.2 hx.2)
      have hFlow_W : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ W_mid W_tgt (O_big i j) (H i j) (Φ i j) (Ψ i j) :=
        ⟨hFlow.1, hFlow.2.1, hWmid_o, hWmid_c, hWtgt_o, hWtgt_c, hO_ij.1, hO_ij.2.1,
         hWtgt_Otgt.trans (hO_ij.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hO_ij.2.2.2.2.2.2.2.2.2.2.1),
         hFlow.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.1,
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono Set.Subset.rfl hWmid_sub)),
         fun a ha μ hμ q hq => ⟨hΦ_map a ha μ hμ q hq, (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ q (hWtgt_Otgt hq)).2⟩,
         fun a ha μ hμ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z (hWmid_sub hz),
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun μ hμ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ z (hWmid_sub hz),
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun a ha μ hμ z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z (hWmid_sub hz) c hc,
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hF4_W := hF4.2.2.2.2.2.1 E (Metric.ball (0 : ℂ) R_a) Ω_μ W_mid W_tgt (O_big i j) (H i j) (Φ i j) (Ψ i j) (B_fwd i j)
        hFlow_W hB_sk.1 (fun a ha μ hμ q hq => hB_sk.2.1 (a, μ) ⟨ha, hμ⟩ q hq)
      have hφ_eq : ∀ a μ m P, φ i j a μ m P =
          f4NormalTransportZ (fun τ => B_fwd i j τ μ) (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) m (φ0 i j P) a :=
        fun a μ m P => by unfold φ f4OrientedOverlapMap; simp only [hij, hfwd, ↓reduceIte]
      have hB_eq : ∀ a μ, B_act i j a μ = B_fwd i j a μ := fun a μ => by
        unfold B_act f4OrientedGen; simp only [hij, hfwd, ↓reduceIte]
      have hE_eq : ∀ a μ f, E_cl i j a μ f = f4ClassicalPullback (Φ i j a μ) (E0 i j f) := fun a μ f => by
        unfold E_cl f4OrientedClassicalAction; simp only [hij, hfwd, ↓reduceIte]
      -- Extended tube flow with extra parameter `x ∈ ball 0 R_a ×ˢ Ω_μ` for `P(x)` family preservation:
      have hFlow_ext : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) W_mid W_tgt (O_big i j)
          (fun t x => H i j t x.2) (fun t x => Φ i j t x.2) (fun t x => Ψ i j t x.2) :=
        ⟨hFlow_W.1, Metric.isOpen_ball.prod hΩμ, hWmid_o, hWmid_c, hWtgt_o, hWtgt_c, hO_ij.1, hO_ij.2.1,
         hFlow_W.2.2.2.2.2.2.2.2.1,
         fun p hp => s6Comp_ana (analyticAt_fst.prod ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow_W.2.2.2.2.2.2.2.2.2.1 (p.1, p.2.1.2, p.2.2) ⟨hp.1, hp.2.1.2, hp.2.2⟩),
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.1 t ht x.2 hx.2,
         fun p hp => s6Comp_ana (analyticAt_fst.prod ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow_W.2.2.2.2.2.2.2.2.2.2.2.1 (p.1, p.2.1.2, p.2.2) ⟨hp.1, hp.2.1.2, hp.2.2⟩),
         fun p hp => s6Comp_ana (analyticAt_fst.prod ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)))
           (hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.1, p.2.1.2, p.2.2) ⟨hp.1, hp.2.1.2, hp.2.2⟩),
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht x.2 hx.2,
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht x.2 hx.2,
         fun x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2 hx.2,
         fun x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2 hx.2,
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht x.2 hx.2,
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht x.2 hx.2,
         fun t ht x hx => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht x.2 hx.2⟩
      have hB_ext : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ)) (O_big i j)
          (fun y => B_fwd i j y.1 y.2.2) :=
        s6Family_comp (F := fun x : ℂ × E => B_fwd i j x.1 x.2) (g := fun y : ℂ × (ℂ × E) => (y.1, y.2.2))
          hB_sk.1 (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod hΩμ))
          (fun _ _ => analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)) (fun y hy => ⟨hy.1, hy.2.2⟩)
      have hF4_ext := hF4.2.2.2.2.2.1 (ℂ × E) (Metric.ball (0 : ℂ) R_a) (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ)
        W_mid W_tgt (O_big i j) (fun t x => H i j t x.2) (fun t x => Φ i j t x.2) (fun t x => Ψ i j t x.2)
        (fun t x => B_fwd i j t x.2) hFlow_ext hB_ext (fun t ht x hx q hq => hB_sk.2.1 (t, x.2) ⟨ht, hx.2⟩ q hq)
      refine ⟨?_, ?_, ?_⟩
      · intro m P hP
        have hP_mid := hφ0_map.2 (ℂ × E) (Metric.ball 0 R_a ×ˢ Ω_μ) m P hP
        have hQ_ext := (hF4_ext.2.1 m (fun x => φ0 i j (P x)) hP_mid).1
        have hres := s6Family_comp hQ_ext (Metric.isOpen_ball.prod hΩμ)
          (fun _ _ => analyticAt_fst.prod analyticAt_id) (fun x hx => ⟨hx.1, hx⟩)
        simpa only [hφ_eq, id_eq] using hres
      · intro m μ P hμ hP
        have hR_fam : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_mid (fun a => φ0 i j (P a)) :=
          hφ0_map.2 ℂ (Metric.ball 0 R_a) m P hP
        -- 2-variable flow `(ball 0 R_a, ball 0 R_a, W_mid, W_tgt, O_big i j)` for `(s, t) ↦ Q_fwd(s)(R(t))`:
        have hFlow_2 : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Metric.ball (0 : ℂ) R_a) W_mid W_tgt (O_big i j)
            (fun s _ => H i j s μ) (fun s _ => Φ i j s μ) (fun s _ => Ψ i j s μ) :=
          ⟨hFlow_W.1, Metric.isOpen_ball, hWmid_o, hWmid_c, hWtgt_o, hWtgt_c, hO_ij.1, hO_ij.2.1,
           hFlow_W.2.2.2.2.2.2.2.2.1,
           fun p hp => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
             (hFlow_W.2.2.2.2.2.2.2.2.2.1 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩),
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
           fun p hp => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
             (hFlow_W.2.2.2.2.2.2.2.2.2.2.2.1 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩),
           fun p hp => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
             (hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩),
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
           fun _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
           fun _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
           fun t ht _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ⟩
        have hB_2 : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Metric.ball (0 : ℂ) R_a) (O_big i j) (fun x => B_fwd i j x.1 μ) :=
          s6Family_comp (F := fun x : ℂ × E => B_fwd i j x.1 x.2) (g := fun x : ℂ × ℂ => (x.1, μ))
            hB_sk.1 (Metric.isOpen_ball.prod Metric.isOpen_ball) (fun _ _ => analyticAt_fst.prod analyticAt_const)
            (fun x hx => ⟨hx.1, hμ⟩)
        have hF4_2 := hF4.2.2.2.2.2.1 ℂ (Metric.ball (0 : ℂ) R_a) (Metric.ball (0 : ℂ) R_a) W_mid W_tgt (O_big i j)
          (fun s _ => H i j s μ) (fun s _ => Φ i j s μ) (fun s _ => Ψ i j s μ) (fun s _ => B_fwd i j s μ)
          hFlow_2 hB_2 (fun s hs _ _ q hq => hB_sk.2.1 (s, μ) ⟨hs, hμ⟩ q hq)
        have hF_fam := (hF4_2.2.1 m (fun a => φ0 i j (P a)) hR_fam).1
        have hWtgt_Wmid : W_tgt ⊆ W_mid := fun q hq => by
          have h1 := hΦ_map 0 (Metric.mem_ball_self hRa) μ hμ q hq
          rwa [hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hFlow_W.2.2.2.2.2.2.2.2.1 hq)] at h1
        refine ⟨by simpa only [hφ_eq, id_eq] using s6Family_comp hF_fam Metric.isOpen_ball (fun _ _ => analyticAt_id.prod analyticAt_id) (fun a ha => ⟨ha, ha⟩),
          by simpa only [hφ_eq] using (hF4_2.2.1 m (fun a => φ0 i j (P a)) hR_fam).2.1 0 (Metric.mem_ball_self hRa) hWtgt_Wmid,
          fun a0 ha0 d hdm q hq => ?_⟩
        set P' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => P τ e y p) a
        set R : ℂ → F1ZSym := fun a => φ0 i j (P a)
        set R' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => R τ e y p) a
        have hP'_fam := s6Family_deriv hP
        have hR'_fam := s6Family_deriv hR_fam
        have hR'_eq : f1ZEqOn W_mid (R' a0) (φ0 i j (P' a0)) := fun e w hw => by
          by_cases hem : e ≤ m
          · exact (s6AnalyticLocalOpMap_hasDerivAt hTT hφ0_map hP hP'_fam
              (fun a ha e' he' z hz => by
                have h1 := ((hP.1.2.2.2.2 (m - e').toNat).1 (a, z) ⟨ha, hz⟩).comp
                  (f := fun τ : ℂ => (τ, z)) (analyticAt_id.prod analyticAt_const)
                have hme' : m - ((m - e').toNat : ℤ) = e' := by omega
                simpa only [Function.comp_def, hme'] using h1.differentiableAt.hasDerivAt) a0 ha0 e hem w hw).deriv
          · have h1 : deriv (fun τ => R τ e w.1 w.2) a0 = 0 := hR'_fam.1.2.2.2.1 a0 ha0 e (by omega) w hw
            unfold R'; rw [h1, (hφ0_map.1.2.2.2.2.1 m (P' a0) (s6Family_eval hP'_fam ha0)).1.1 e (by omega) w hw]
        -- 2-variable chain rule on `f(s, t) := Q_fwd(s)(R(t)) d q.1 q.2` at `(a0, a0)`:
        set Q_fwd_m : ℂ → F1ZSym → F1ZSym := fun s X =>
          f4NormalTransportZ (fun τ => B_fwd i j τ μ) (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) m X s
        have hd_s : HasDerivAt (fun s => Q_fwd_m s (R a0) d q.1 q.2)
            (f1ZComm 1 m (B_fwd i j a0 μ) (Q_fwd_m a0 (R a0)) d q.1 q.2) a0 :=
          (hF4_2.2.1 m R hR_fam).2.2.2 a0 ha0 a0 ha0 d hdm q hq
        obtain ⟨δ, hδ, hball_δ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a0 ha0
        have hDiff_R := s6DiffQuot_family hTT hδ
          (s6Family_restrict hR_fam Metric.isOpen_ball hball_δ hWmid_o hWmid_c Set.Subset.rfl)
          (s6Family_restrict hR'_fam Metric.isOpen_ball hball_δ hWmid_o hWmid_c Set.Subset.rfl)
          (fun a ha e he w hw => by
            have h1 := ((hR_fam.1.2.2.2.2 (m - e).toNat).1 (a, w) ⟨hball_δ ha, hw⟩).comp
              (f := fun τ : ℂ => (τ, w)) (analyticAt_id.prod analyticAt_const)
            have hme : m - ((m - e).toNat : ℤ) = e := by omega
            simpa only [Function.comp_def, hme] using h1.differentiableAt.hasDerivAt)
        set G_R : ℂ → F1ZSym := fun a e y p => if a = a0 then R' a0 e y p else (a - a0)⁻¹ * (R a e y p - R a0 e y p)
        have hFlow_G : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Metric.ball a0 (δ / 2)) W_mid W_tgt (O_big i j)
            (fun s _ => H i j s μ) (fun s _ => Φ i j s μ) (fun s _ => Ψ i j s μ) :=
          ⟨hFlow_W.1, Metric.isOpen_ball, hWmid_o, hWmid_c, hWtgt_o, hWtgt_c, hO_ij.1, hO_ij.2.1,
           hFlow_W.2.2.2.2.2.2.2.2.1,
           hFlow_2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hball_δ) Set.Subset.rfl)),
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.1 s hs μ hμ,
           hFlow_2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hball_δ) Set.Subset.rfl)),
           hFlow_2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hball_δ) Set.Subset.rfl)),
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs μ hμ,
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs μ hμ,
           fun _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
           fun _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs μ hμ,
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs μ hμ,
           fun s hs _ _ => hFlow_W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs μ hμ⟩
        have hB_G : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a ×ˢ Metric.ball a0 (δ / 2)) (O_big i j) (fun x => B_fwd i j x.1 μ) :=
          s6Family_restrict hB_2 (Metric.isOpen_ball.prod Metric.isOpen_ball)
            (Set.prod_mono Set.Subset.rfl ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hball_δ)) hO_ij.1 hO_ij.2.1 Set.Subset.rfl
        have hF4_G := hF4.2.2.2.2.2.1 ℂ (Metric.ball (0 : ℂ) R_a) (Metric.ball a0 (δ / 2)) W_mid W_tgt (O_big i j)
          (fun s _ => H i j s μ) (fun s _ => Φ i j s μ) (fun s _ => Ψ i j s μ) (fun s _ => B_fwd i j s μ)
          hFlow_G hB_G (fun s hs _ _ w hw => hB_sk.2.1 (s, μ) ⟨hs, hμ⟩ w hw)
        have hQG_fam := (hF4_G.2.1 m G_R hDiff_R.1).1
        have hd_t : HasDerivAt (fun t => Q_fwd_m a0 (R t) d q.1 q.2) (Q_fwd_m a0 (R' a0) d q.1 q.2) a0 := by
          set k : ℕ := (m - d).toNat; have hmk : m - (k : ℤ) = d := by omega
          have hcont : ContinuousAt (fun t : ℂ => Q_fwd_m a0 (G_R t) d q.1 q.2) a0 := by
            rw [← hmk]
            exact (((hQG_fam.1.2.2.2.2 k).1 ((a0, a0), q) ⟨⟨ha0, Metric.mem_ball_self (half_pos hδ)⟩, hq⟩).comp
              (f := fun t : ℂ => ((a0, t), q)) ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)).continuousAt
          have hGa0 : G_R a0 = R' a0 := by ext e' y' p'; simp [G_R]
          have hlim : Filter.Tendsto (fun t : ℂ => (t - a0)⁻¹ * (Q_fwd_m a0 (R t) d q.1 q.2 - Q_fwd_m a0 (R a0) d q.1 q.2))
              (𝓝[≠] a0) (𝓝 (Q_fwd_m a0 (R' a0) d q.1 q.2)) := by
            have h1 : Filter.Tendsto (fun t : ℂ => Q_fwd_m a0 (G_R t) d q.1 q.2) (𝓝[≠] a0) (𝓝 (Q_fwd_m a0 (R' a0) d q.1 q.2)) := by
              rw [← hGa0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
            refine h1.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ))),
              self_mem_nhdsWithin] with t ht hne
            have ht_R : t ∈ Metric.ball (0 : ℂ) R_a := hball_δ (Metric.ball_subset_ball (half_le_self hδ.le) ht)
            have hSub_eq : f1ZEqOn W_mid (f1ZAdd (R t) (f1ZSmul (-1) (R a0))) (f1ZSmul (t - a0) (G_R t)) := fun e' w hw => by
              have h := hDiff_R.2 t ht e' w hw; unfold f1ZSub f1ZSmul at h; unfold f1ZAdd f1ZSmul; linear_combination h
            have hRt_A := s6Family_eval hR_fam ht_R; have hRa0_A := s6Family_eval hR_fam ha0; have hGt_A := s6Family_eval hDiff_R.1 ht
            have hQ_congr := hF4_W.1 m a0 μ _ _ W_mid q ha0 hμ hWmid_o Set.Subset.rfl hq (hΦ_map a0 ha0 μ hμ q hq)
              (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 W_mid m _ _ hRt_A (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid m (-1) _ hRa0_A))
              (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid m (t - a0) _ hGt_A) hSub_eq d
            rw [(hF4_W.2.2.2.2.1 m a0 μ (-1) (R t) (f1ZSmul (-1) (R a0)) ha0 hμ hRt_A
                (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid m (-1) _ hRa0_A)).1 d q hq] at hQ_congr
            unfold f1ZAdd at hQ_congr
            rw [(hF4_W.2.2.2.2.1 m a0 μ (-1) (R a0) (R a0) ha0 hμ hRa0_A hRa0_A).2 d q hq,
              (hF4_W.2.2.2.2.1 m a0 μ (t - a0) (G_R t) (G_R t) ha0 hμ hGt_A hGt_A).2 d q hq] at hQ_congr
            unfold f1ZSmul at hQ_congr
            have hEq : Q_fwd_m a0 (R t) d q.1 q.2 - Q_fwd_m a0 (R a0) d q.1 q.2 = (t - a0) * Q_fwd_m a0 (G_R t) d q.1 q.2 := by linear_combination hQ_congr
            rw [hEq, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hmap_t : Filter.Tendsto (fun u : ℂ => a0 + u) (𝓝[≠] 0) (𝓝[≠] a0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => by
              have hu0 : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
              exact Set.mem_compl_singleton_iff.mpr (by simpa using hu0)⟩
            have hc : ContinuousAt (fun u : ℂ => a0 + u) 0 := continuousAt_const.add continuousAt_id
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          have hcomp_lim : Filter.Tendsto (fun u : ℂ => ((a0 + u) - a0)⁻¹ * (Q_fwd_m a0 (R (a0 + u)) d q.1 q.2 - Q_fwd_m a0 (R a0) d q.1 q.2))
              (𝓝[≠] 0) (𝓝 (Q_fwd_m a0 (R' a0) d q.1 q.2)) := hlim.comp hmap_t
          simpa only [add_sub_cancel_left, smul_eq_mul] using hcomp_lim
        have hQR'_eq : Q_fwd_m a0 (R' a0) d q.1 q.2 = Q_fwd_m a0 (φ0 i j (P' a0)) d q.1 q.2 :=
          hF4_W.1 m a0 μ (R' a0) (φ0 i j (P' a0)) W_mid q ha0 hμ hWmid_o Set.Subset.rfl hq (hΦ_map a0 ha0 μ hμ q hq)
            (s6Family_eval hR'_fam ha0) (hφ0_map.1.2.2.2.2.1 m (P' a0) (s6Family_eval hP'_fam ha0)).1 hR'_eq d
        let f : ℂ × ℂ → ℂ := fun p => Q_fwd_m p.1 (R p.2) d q.1 q.2
        have hf_diff : DifferentiableAt ℂ f (a0, a0) := by
          set k : ℕ := (m - d).toNat; have hmk : m - (k : ℤ) = d := by omega
          have hana := ((hF_fam.1.2.2.2.2 k).1 ((a0, a0), q) ⟨⟨ha0, ha0⟩, hq⟩).comp
            (f := fun p : ℂ × ℂ => (p, q)) (analyticAt_id.prod analyticAt_const)
          exact (by simpa only [Function.comp_def, hmk] using hana : AnalyticAt ℂ f (a0, a0)).differentiableAt
        have hid : HasFDerivAt (fun x : ℂ => x) (ContinuousLinearMap.id ℂ ℂ) a0 := hasFDerivAt_id a0
        have hcst : HasFDerivAt (fun _ : ℂ => a0) (0 : ℂ →L[ℂ] ℂ) a0 := hasFDerivAt_const a0 a0
        have hdiag : HasDerivAt (fun a => f (a, a)) (fderiv ℂ f (a0, a0) (1, 1)) a0 :=
          (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (x, x)) a0 (hid.prodMk hid)).hasDerivAt
        have h10 : fderiv ℂ f (a0, a0) (1, 0) = f1ZComm 1 m (B_fwd i j a0 μ) (Q_fwd_m a0 (R a0)) d q.1 q.2 :=
          (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (x, a0)) a0 (hid.prodMk hcst)).hasDerivAt.unique hd_s
        have h01 : fderiv ℂ f (a0, a0) (0, 1) = Q_fwd_m a0 (R' a0) d q.1 q.2 :=
          (hf_diff.hasFDerivAt.comp (f := fun x : ℂ => (a0, x)) a0 (hcst.prodMk hid)).hasDerivAt.unique hd_t
        have hsum : fderiv ℂ f (a0, a0) (1, 1) = f1ZComm 1 m (B_fwd i j a0 μ) (Q_fwd_m a0 (R a0)) d q.1 q.2 +
            Q_fwd_m a0 (φ0 i j (P' a0)) d q.1 q.2 := by
          rw [show ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_add, h10, h01, hQR'_eq]
        rw [hsum] at hdiag
        simpa only [hφ_eq, hB_eq, f] using hdiag
      · intro a μ ha hμ
        refine ⟨fun m P1 P2 hEq => ?_, fun m m' P hmm' hP => ?_, ?_, fun m c P1 P2 hP1 hP2 => ?_,
          fun m n P1 P2 hP1 hP2 => ?_, fun m P hP => ?_, fun m P hP q hq => ?_, fun m P hP => ?_⟩
        · have hEq_mid := hφ0_map.1.1 P1 P2 hEq
          simpa only [hφ_eq, Function.comp_def, id_eq] using s6NormalTransportZ_congr (Φ := fun τ => Φ i j τ μ) (s6Ball_star hRa) hWmid_o hWtgt_o hO_ij.1
            (fun τ hτ => by
              have hc := hFlow.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
                (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun w hw => ⟨hτ, hμ, hw⟩)
              simpa only [Function.comp_def, id_eq] using hc)
            (fun τ hτ z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ μ hμ z (hWmid_sub hz))
            ha (hΦ_map a ha μ hμ) hFlow_W.2.2.2.2.2.2.2.2.1 hEq_mid
        · simpa only [hφ_eq] using hF4_W.2.2.1 m m' a μ (φ0 i j P) ha hμ hmm' (hφ0_map.1.2.2.2.2.1 m P hP).1
        · intro d q hq
          rw [hφ_eq]
          exact (hF4_W.1 0 a μ (φ0 i j f1ZOne) f1ZOne W_mid q ha hμ hWmid_o Set.Subset.rfl hq (hΦ_map a ha μ hμ q hq)
              (hφ0_map.1.2.2.2.2.1 0 f1ZOne (hF1.2.2.2.2.2.2.2.2.2.2.1.2.1 V_src hVsrc_o hVsrc_c)).1
              (hF1.2.2.2.2.2.2.2.2.2.2.1.2.1 W_mid hWmid_o hWmid_c) hφ0_map.1.2.1 d).trans
            (hF4_W.2.2.2.1 a μ ha hμ d q hq)
        · refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
          · rw [hφ_eq]
            exact (hF4_W.1 m a μ (φ0 i j (f1ZAdd P1 P2)) (f1ZAdd (φ0 i j P1) (φ0 i j P2)) W_mid q ha hμ hWmid_o Set.Subset.rfl hq
                (hΦ_map a ha μ hμ q hq) (hφ0_map.1.2.2.2.2.1 m _ (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 V_src m P1 P2 hP1 hP2)).1
                (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 W_mid m _ _ (hφ0_map.1.2.2.2.2.1 m P1 hP1).1 (hφ0_map.1.2.2.2.2.1 m P2 hP2).1)
                (hφ0_map.1.2.2.1 P1 P2) d).trans
              (by simpa only [hφ_eq] using (hF4_W.2.2.2.2.1 m a μ c (φ0 i j P1) (φ0 i j P2) ha hμ
                (hφ0_map.1.2.2.2.2.1 m P1 hP1).1 (hφ0_map.1.2.2.2.2.1 m P2 hP2).1).1 d q hq)
          · rw [hφ_eq]
            exact (hF4_W.1 m a μ (φ0 i j (f1ZSmul c P1)) (f1ZSmul c (φ0 i j P1)) W_mid q ha hμ hWmid_o Set.Subset.rfl hq
                (hΦ_map a ha μ hμ q hq) (hφ0_map.1.2.2.2.2.1 m _ (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 V_src m c P1 hP1)).1
                (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid m c _ (hφ0_map.1.2.2.2.2.1 m P1 hP1).1)
                (hφ0_map.1.2.2.2.1 c P1) d).trans
              (by simpa only [hφ_eq] using (hF4_W.2.2.2.2.1 m a μ c (φ0 i j P1) (φ0 i j P2) ha hμ
                (hφ0_map.1.2.2.2.2.1 m P1 hP1).1 (hφ0_map.1.2.2.2.2.1 m P2 hP2).1).2 d q hq)
        · intro d q hq
          rw [hφ_eq]
          exact (hF4_W.1 (m + n) a μ (φ0 i j (f1ZProd m n P1 P2)) (f1ZProd m n (φ0 i j P1) (φ0 i j P2)) W_mid q ha hμ hWmid_o
              Set.Subset.rfl hq (hΦ_map a ha μ hμ q hq)
              (hφ0_map.1.2.2.2.2.1 (m + n) _ (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 V_src m n P1 P2 hP1 hP2)).1
              (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W_mid m n _ _ (hφ0_map.1.2.2.2.2.1 m P1 hP1).1 (hφ0_map.1.2.2.2.2.1 n P2 hP2).1)
              (hφ0_map.1.2.2.2.2.2.1 m n P1 P2 hP1 hP2) d).trans
            (by simpa only [hφ_eq] using (hF4_W.2.2.2.2.2.1 m n a μ (φ0 i j P1) (φ0 i j P2) ha hμ
              (hφ0_map.1.2.2.2.2.1 m P1 hP1).1 (hφ0_map.1.2.2.2.2.1 n P2 hP2).1 d q hq))
        · intro d q hq
          rw [hφ_eq]
          exact (hF4_W.1 m a μ (φ0 i j (f1ZAdjoint m P)) (f1ZAdjoint m (φ0 i j P)) W_mid q ha hμ hWmid_o Set.Subset.rfl hq
              (hΦ_map a ha μ hμ q hq)
              (hφ0_map.1.2.2.2.2.1 m _ (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 V_src m P hP)).1
              (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 W_mid m _ (hφ0_map.1.2.2.2.2.1 m P hP).1)
              (hφ0_map.1.2.2.2.2.2.2 m P hP) d).trans
            (by simpa only [hφ_eq] using (hF4_W.2.2.2.2.2.2.1 m a μ (φ0 i j P) ha hμ (hφ0_map.1.2.2.2.2.1 m P hP).1
              (fun τ hτ => hB_sk.2.2 (τ, μ) ⟨hτ, hμ⟩) d q hq))
        · rw [hφ_eq, hE_eq]
          have h1 := (hF4_W.2.1 m (fun _ => φ0 i j P) (s6Family_const hΩμ (hφ0_map.1.2.2.2.2.1 m P hP).1)).2.2.1 a ha μ hμ q hq
          dsimp only at h1; rw [h1]; unfold f4ClassicalPullback; exact (hφ0_map.1.2.2.2.2.1 m P hP).2 (Φ i j a μ q) (hΦ_map a ha μ hμ q hq)
        · rw [hφ_eq]
          exact s6Family_eval (x := (a, μ)) (hF4_W.2.1 m (fun _ => φ0 i j P) (s6Family_const hΩμ (hφ0_map.1.2.2.2.2.1 m P hP).1)).1 ⟨ha, hμ⟩
    · -- Case 3: reverse edge (`i ≠ j`, `isFwd i j = false`, so `isFwd j i = true`!)
      have hfwd_f : isFwd i j = false := Bool.eq_false_iff.mpr hfwd
      have hfwd_ji : isFwd j i = true := by
        have h1 := hAntisym i j hij
        cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
      have hComp' : ∃ W_mid : Set F1PhasePt,
          IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_tgt j i ∧
          f4IsAnalyticLocalOpMap W_mid W_tgt (φ0 i j) (E0 i j) ∧
          ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ W_mid,
            Ψ j i a μ q ∈ V_src ∧ Ψ j i a μ q ∈ O_tgt j i := by
        unfold f4EdgeDomainCompat at hComp; simpa only [hij, hfwd_f, Bool.false_eq_true, ↓reduceIte] using hComp
      obtain ⟨W_mid, hWmid_o, hWmid_c, hWmid_Otgt, hφ0_map, hΨ_map⟩ := hComp'
      obtain ⟨hFlowBig, hFlow, hSrcMid, _⟩ := hFlows j i hfwd_ji
      have hO_ji := hOpens j i
      have hB_sk := s6SkewLift_family hTT (Metric.isOpen_ball.prod hΩμ) hO_ji.1 hO_ji.2.1
        (H := fun x : ℂ × E => H j i x.1 x.2)
        (fun x hx => s6Comp_ana ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩))
        (fun x hx => hFlow.2.2.2.2.2.2.2.2.2.2.1 x.1 hx.1 x.2 hx.2)
      have hRev := s6RevTransport_leibniz_ode hF1 hF4 hTT hRa hFlowBig hFlow hSrcMid
        hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hVsrc_o hVsrc_c hWmid_o hWmid_c
        hWmid_Otgt hΨ_map
        hB_sk.1 (fun a ha μ hμ q hq => hB_sk.2.1 (a, μ) ⟨ha, hμ⟩ q hq) (fun a ha μ hμ => hB_sk.2.2 (a, μ) ⟨ha, hμ⟩)
      -- Also `R_B a μ = Q_rev(j, i, a, μ, 1, B_fwd j i a μ)` is analytic on `W_mid` via `s6RevTransport_leibniz_ode` on `O_big j i`:
      have hRev_B := s6RevTransport_leibniz_ode hF1 hF4 hTT hRa hFlowBig hFlow hSrcMid
        hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hO_ji.1 hO_ji.2.1 hWmid_o hWmid_c
        hWmid_Otgt
        (fun a ha μ hμ q hq => ⟨hO_ji.2.2.2.2.2.2.2.2.2.2.1 (hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hΨ_map a ha μ hμ q hq).2),
          (hΨ_map a ha μ hμ q hq).2⟩)
        hB_sk.1 (fun a ha μ hμ q hq => hB_sk.2.1 (a, μ) ⟨ha, hμ⟩ q hq) (fun a ha μ hμ => hB_sk.2.2 (a, μ) ⟨ha, hμ⟩)
      set Q_rev : ℂ → E → ℤ → F1ZSym → F1ZSym := fun a μ m P =>
        f4NormalTransportZ (fun s => f1ZSmul (-1) (B_fwd j i (a - s) μ))
          (f4RevPhi (fun τ => Φ j i τ μ) (fun τ => Ψ j i τ μ) a)
          (f4RevPsi (fun τ => Φ j i τ μ) (fun τ => Ψ j i τ μ) a) m P a
      have hφ_eq : ∀ a μ m P, φ i j a μ m P = φ0 i j (Q_rev a μ m P) := fun a μ m P => by
        unfold φ f4OrientedOverlapMap Q_rev; simp only [hij, hfwd_f, Bool.false_eq_true, ↓reduceIte]
      have hB_eq : ∀ a μ, B_act i j a μ = f1ZSmul (-1) (φ0 i j (Q_rev a μ 1 (B_fwd j i a μ))) := fun a μ => by
        unfold B_act f4OrientedGen f4ReverseGen Q_rev f4OrientedOverlapMap; simp only [hij, hfwd_f, Bool.false_eq_true, ↓reduceIte]
      have hE_eq : ∀ a μ f, E_cl i j a μ f = E0 i j (f4ClassicalPullback (Ψ j i a μ) f) := fun a μ f => by
        unfold E_cl f4OrientedClassicalAction; simp only [hij, hfwd_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro m P hP
        simpa only [hφ_eq] using hφ0_map.2 (ℂ × E) (Metric.ball 0 R_a ×ˢ Ω_μ) m _ (hRev.1 m P hP)
      · intro m μ P hμ hP
        obtain ⟨hR_fam, hR_ode⟩ := hRev.2.2.2 μ m P hμ hP
        set R : ℂ → F1ZSym := fun a => Q_rev a μ m (P a)
        set R' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => R τ e y p) a
        set P' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => P τ e y p) a
        have hP'_fam := s6Family_deriv hP
        have hR'_fam := s6Family_deriv hR_fam
        refine ⟨by simpa only [hφ_eq] using hφ0_map.2 ℂ (Metric.ball 0 R_a) m R hR_fam,
          fun d q hq => by rw [hφ_eq]; exact hφ0_map.1.1 _ _ (hRev.2.2.1 μ m (P 0) hμ (s6Family_eval hP (Metric.mem_ball_self hRa))) d q hq,
          fun a ha d hdm q hq => ?_⟩
        have hhd := s6AnalyticLocalOpMap_hasDerivAt hTT hφ0_map hR_fam hR'_fam
          (fun a' ha' e he w hw => by
            have h1 := ((hR_fam.1.2.2.2.2 (m - e).toNat).1 (a', w) ⟨ha', hw⟩).comp
              (f := fun τ : ℂ => (τ, w)) (analyticAt_id.prod analyticAt_const)
            have hme : m - ((m - e).toNat : ℤ) = e := by omega
            simpa only [Function.comp_def, hme] using h1.differentiableAt.hasDerivAt) a ha d hdm q hq
        have hRB_A : f1ZIsAnalytic 1 W_mid (Q_rev a μ 1 (B_fwd j i a μ)) :=
          (hRev_B.2.1 a μ ha hμ).2.2.2.2.2.2.2 1 (B_fwd j i a μ) (s6Family_eval hB_sk.1 (x := (a, μ)) ⟨ha, hμ⟩)
        have hNegRB_A : f1ZIsAnalytic 1 W_mid (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ))) :=
          hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 W_mid 1 (-1) _ hRB_A
        have hRa_A : f1ZIsAnalytic m W_mid (R a) := s6Family_eval hR_fam ha
        have hR'_eq : f1ZEqOn W_mid (R' a)
            (f1ZAdd (f1ZComm 1 m (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ))) (R a)) (Q_rev a μ m (P' a))) := fun e w hw => by
          by_cases hem : e ≤ m
          · exact (hR_ode a ha e hem w hw).deriv
          · change deriv (fun τ => R τ e w.1 w.2) a = _
            have hz0 : deriv (fun τ => R τ e w.1 w.2) a = 0 := hR'_fam.1.2.2.2.1 a ha e (by omega) w hw
            rw [hz0]
            unfold f1ZAdd
            rw [(hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 W_mid 1 m _ _ hNegRB_A hRa_A).1 e (by omega) w hw,
              (hRev.2.1 a μ ha hμ).2.2.2.2.2.2.2 m (P' a) (s6Family_eval hP'_fam ha) |>.1 e (by omega) w hw, add_zero]
        have hφR'_eq : φ0 i j (R' a) d q.1 q.2 =
            f1ZComm 1 m (B_act i j a μ) (φ i j a μ m (P a)) d q.1 q.2 + φ i j a μ m (P' a) d q.1 q.2 := by
          rw [hφ0_map.1.1 _ _ hR'_eq d q hq, hφ0_map.1.2.2.1 _ _ d q hq]; unfold f1ZAdd; rw [← hφ_eq]
          congr 1
          have hComm_eq : f1ZComm 1 m (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ))) (R a) =
              f1ZAdd (f1ZProd 1 m (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ))) (R a))
                (f1ZSmul (-1) (f1ZProd m 1 (R a) (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ))))) := by
            ext e' y' p'; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
          rw [hComm_eq, hφ0_map.1.2.2.1 _ _ d q hq]; unfold f1ZAdd
          rw [hφ0_map.1.2.2.2.1 (-1) _ d q hq,
            hφ0_map.1.2.2.2.2.2.1 1 m _ _ hNegRB_A hRa_A d q hq]
          change f1ZProd 1 m (φ0 i j (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ)))) (φ0 i j (R a)) d q.1 q.2 +
              (-1) * φ0 i j (f1ZProd m 1 (R a) (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ)))) d q.1 q.2 = _
          rw [hφ0_map.1.2.2.2.2.2.1 m 1 _ _ hRa_A hNegRB_A d q hq]
          have hNeg_φ : f1ZEqOn W_tgt (φ0 i j (f1ZSmul (-1) (Q_rev a μ 1 (B_fwd j i a μ)))) (B_act i j a μ) := by
            rw [hB_eq]; exact hφ0_map.1.2.2.2.1 (-1) _
          rw [hF1.2.2.2.2.2.2.2.2.2.2.2.1 W_tgt hWtgt_o 1 m _ _ _ _ hNeg_φ (fun _ _ _ => rfl) d q hq,
            hF1.2.2.2.2.2.2.2.2.2.2.2.1 W_tgt hWtgt_o m 1 _ _ _ _ (fun _ _ _ => rfl) hNeg_φ d q hq]
          unfold f1ZComm f1ZSub; rw [← hφ_eq]; ring
        rw [hφR'_eq] at hhd; simpa only [hφ_eq, R] using hhd
      · intro a μ ha hμ
        have hRev2 := hRev.2.1 a μ ha hμ
        refine ⟨fun m P1 P2 hEq => by simpa only [hφ_eq] using hφ0_map.1.1 _ _ (hRev2.1 m P1 P2 hEq),
          fun m m' P hmm' hP => by simpa only [hφ_eq] using hφ0_map.1.1 _ _ (hRev2.2.1 m m' P hmm' hP),
          fun d q hq => by rw [hφ_eq, hφ0_map.1.1 _ _ hRev2.2.2.1 d q hq]; exact hφ0_map.1.2.1 d q hq,
          fun m c P1 P2 hP1 hP2 => ⟨fun d q hq => by
              rw [hφ_eq, hφ0_map.1.1 _ _ (hRev2.2.2.2.1 m c P1 P2 hP1 hP2).1 d q hq]
              simpa only [hφ_eq] using hφ0_map.1.2.2.1 _ _ d q hq,
            fun d q hq => by
              rw [hφ_eq, hφ0_map.1.1 _ _ (hRev2.2.2.2.1 m c P1 P2 hP1 hP2).2 d q hq]
              simpa only [hφ_eq] using hφ0_map.1.2.2.2.1 c _ d q hq⟩,
          fun m n P1 P2 hP1 hP2 d q hq => by
            rw [hφ_eq, hφ0_map.1.1 _ _ (hRev2.2.2.2.2.1 m n P1 P2 hP1 hP2) d q hq]
            simpa only [hφ_eq] using hφ0_map.1.2.2.2.2.2.1 m n _ _ (hRev2.2.2.2.2.2.2.2 m P1 hP1) (hRev2.2.2.2.2.2.2.2 n P2 hP2) d q hq,
          fun m P hP d q hq => by
            rw [hφ_eq, hφ0_map.1.1 _ _ (hRev2.2.2.2.2.2.1 m P hP) d q hq]
            simpa only [hφ_eq] using hφ0_map.1.2.2.2.2.2.2 m _ (hRev2.2.2.2.2.2.2.2 m P hP) d q hq,
          fun m P hP q hq => by
            rw [hφ_eq, hE_eq, (hφ0_map.1.2.2.2.2.1 m _ (hRev2.2.2.2.2.2.2.2 m P hP)).2 q hq]
            have hSub : f1ZEqOn W_mid (Q_rev a μ m P) (fun d y p => if d = m then f4ClassicalPullback (Ψ j i a μ) (f1Principal m P) (y, p) else Q_rev a μ m P d y p) :=
              fun e w hw => by
                dsimp only; split_ifs with he
                · rw [he]; exact hRev2.2.2.2.2.2.2.1 m P hP w hw
                · rfl
            let S : F1ZSym := fun d y p => if d = m then f4ClassicalPullback (Ψ j i a μ) (f1Principal m P) (y, p) else Q_rev a μ m P d y p
            have hS_eq : f1ZEqOn W_mid (Q_rev a μ m P) S := hSub
            have hS_A : f1ZIsAnalytic m W_mid S :=
              hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 W_mid m _ S (hRev2.2.2.2.2.2.2.2 m P hP) hS_eq
            have h1 := hφ0_map.1.1 _ _ hS_eq m q hq
            have h2 := (hφ0_map.1.2.2.2.2.1 m S hS_A).2 q hq
            have hSpr : f1Principal m S = f4ClassicalPullback (Ψ j i a μ) (f1Principal m P) := by
              ext w; simp [f1Principal, S]
            rw [hSpr] at h2
            exact (hφ0_map.1.2.2.2.2.1 m _ (hRev2.2.2.2.2.2.2.2 m P hP)).2 q hq |>.symm.trans (h1.trans h2),
          fun m P hP => by rw [hφ_eq]; exact (hφ0_map.1.2.2.2.2.1 m _ (hRev2.2.2.2.2.2.2.2 m P hP)).1⟩

/-- Case 2 of two-sided inverse: for a forward edge `i ≠ j` (`isFwd i j = true`),
`φ i j a μ m (φ j i a μ m P) = P` on `O i j` for ANY `P` analytic on `O_big i j`! -/
private theorem s6EdgeInv_fwd (hF1 : T_f_1_local_model_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hTT : T_f_6_tube_transport_v1)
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
    f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P := by
  intro B_fwd φ
  have hRa : 0 < R_a := by linarith [hFam.1]
  have hΩμ : IsOpen Ω_μ := hFam.2.1
  have hAntisym := hFam.2.2.1
  have hAtlas := hFam.2.2.2.2.1
  have hOpens := hFam.2.2.2.2.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  have hComp_O := hFam.2.2.2.2.2.2.2.2.2.2.1
  have hRefInvFwd := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfwd_ji : isFwd j i = false := by
    have h1 := hAntisym i j hij; rw [hfwd] at h1; cases h2 : isFwd j i <;> simp [h2] at h1 ⊢
  obtain ⟨hFlowBig, hFlow, hSrcMid, _⟩ := hFlows i j hfwd
  have hO_ij := hOpens i j
  have hComp_ij : ∃ W_mid : Set F1PhasePt,
      IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_src i j ∧ O i j ⊆ O_tgt i j ∧
      f4IsAnalyticLocalOpMap (O_par j i) W_mid (φ0 i j) (E0 i j) ∧
      ∀ a' ∈ Metric.ball (0 : ℂ) R_a, ∀ μ' ∈ Ω_μ, ∀ q ∈ O i j, Φ i j a' μ' q ∈ W_mid := by
    have hc := hComp_O i j; unfold f4EdgeDomainCompat at hc; simpa only [hij, hfwd, Bool.false_eq_true, ↓reduceIte] using hc
  obtain ⟨W_mid, hWmid_o, hWmid_c, hWmid_Osrc, _, _, hΦ_Wmid⟩ := hComp_ij
  have hOsrc_Omid : O_src i j ⊆ O_mid i j := fun z hz => by
    have h1 := hSrcMid 0 (Metric.mem_ball_self hRa) μ hμ z hz
    rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ z hz] at h1
  -- Show `Q_rev_P` is `f1ZIsAnalytic m W_mid` using `s6TubeTransport_endpoint` on `U_src_rev := {z ∈ O_mid i j | Φ i j a μ z ∈ O_src i j}`!
  set Q_rev_P : F1ZSym := f4NormalTransportZ (fun s => f1ZSmul (-1) (B_fwd i j (a - s) μ))
    (f4RevPhi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a)
    (f4RevPsi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a) m P a
  set U_src_rev : Set F1PhasePt := {z ∈ O_mid i j | Φ i j a μ z ∈ O_src i j}
  have hUsrc_o : IsOpen U_src_rev :=
    (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun z hz => ⟨ha, hμ, hO_ij.2.2.2.2.2.2.2.2.2.2.1 hz⟩).isOpen_inter_preimage hO_ij.2.2.2.2.2.2.2.2.1 hO_ij.2.2.2.2.2.1
  have hUsrc_c : f1IsConic U_src_rev := fun z hz c hc => by
    refine ⟨hO_ij.2.2.2.2.2.2.2.2.2.1 z hz.1 c hc, ?_⟩
    rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z (hO_ij.2.2.2.2.2.2.2.2.2.2.1 hz.1) c hc]
    exact hO_ij.2.2.2.2.2.2.1 _ hz.2 c hc
  have hB_sk := s6SkewLift_family hTT (Metric.isOpen_ball.prod hΩμ) hO_ij.1 hO_ij.2.1
    (H := fun x : ℂ × E => H i j x.1 x.2)
    (fun x hx => s6Comp_ana ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩))
    (fun x hx => hFlow.2.2.2.2.2.2.2.2.2.2.1 x.1 hx.1 x.2 hx.2)
  obtain ⟨hδ, hDs_star, _, hba_Ds, hsub_ball⟩ := s6RevTimeDom_props ha
  have hFlowBig_1 : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) (Set.univ : Set Unit) (O_src_big i j) (O_mid i j) (O_big i j)
      (fun t _ => H i j t μ) (fun t _ => Φ i j t μ) (fun t _ => Ψ i j t μ) :=
    ⟨s6Ball_star hRa, isOpen_univ, hFlowBig.2.2.1, hFlowBig.2.2.2.1, hFlowBig.2.2.2.2.1, hFlowBig.2.2.2.2.2.1,
     hFlowBig.2.2.2.2.2.2.1, hFlowBig.2.2.2.2.2.2.2.1, hFlowBig.2.2.2.2.2.2.2.2.1,
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlowBig.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
     fun x hx => s6Comp_ana (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
       (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, μ, x.2.2) ⟨hx.1, hμ, hx.2.2⟩),
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
     fun _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
     fun _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ,
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ,
     fun t ht _ _ => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ⟩
  -- Build fixed-`(a, μ)` reverse flow on `(s6RevTimeDom R_a a, Set.univ : Set Unit, U_src_rev, ∅, O_mid i j)`:
  have hRF_fix : f4IsClassicalTubeFlow (s6RevTimeDom R_a a) (Set.univ : Set Unit) U_src_rev ∅ (O_mid i j)
      (fun s _ q => -(H i j (a - s) μ q))
      (fun s _ q => f4RevPhi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a s q)
      (fun s _ z => f4RevPsi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a s z) ∧
      (∀ s ∈ s6RevTimeDom R_a a, ∀ _ : Unit, ∀ q ∈ O_mid i j,
        f4RevPhi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a s q ∈ U_src_rev →
        f4RevPsi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a s (f4RevPhi (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) a s q) = q) := by
    have hOmid_big : O_mid i j ⊆ O_big i j := hO_ij.2.2.2.2.2.2.2.2.2.2.1
    have hsub_a : ∀ s ∈ s6RevTimeDom R_a a, a - s ∈ Metric.ball (0 : ℂ) R_a :=
      fun s hs => hsub_ball a (Metric.mem_ball_self hδ) s hs
    refine ⟨⟨hDs_star, isOpen_univ, hUsrc_o, hUsrc_c, isOpen_empty, fun _ h => h.elim,
      hO_ij.2.2.2.2.2.2.2.2.1, hO_ij.2.2.2.2.2.2.2.2.2.1, Set.empty_subset _,
      fun x hx => (s6Comp_ana ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
        (hFlowBig.2.2.2.2.2.2.2.2.2.1 (a - x.1, μ, x.2.2) ⟨hsub_a x.1 hx.1, hμ, hOmid_big hx.2.2⟩)).neg,
      fun s hs _ _ q hq c hc => by
        dsimp only; rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ q (hOmid_big hq) c hc]; ring,
      fun x hx =>
        let hΦ_in : AnalyticAt ℂ (fun y : ℂ × Unit × F1PhasePt => Φ i j (a - y.1) μ y.2.2) x :=
          s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (a - y.1, μ, y.2.2))
            ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
            (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (a - x.1, μ, x.2.2) ⟨hsub_a x.1 hx.1, hμ, hOmid_big hx.2.2⟩)
        s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (a, μ, Φ i j (a - y.1) μ y.2.2))
          (analyticAt_const.prod (analyticAt_const.prod hΦ_in))
          (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (a, μ, Φ i j (a - x.1) μ x.2.2)
            ⟨ha, hμ, (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - x.1) (hsub_a x.1 hx.1) μ hμ x.2.2 hx.2.2).1⟩),
      fun x hx =>
        let hΦ_in : AnalyticAt ℂ (fun y : ℂ × Unit × F1PhasePt => Φ i j a μ y.2.2) x :=
          s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (a, μ, y.2.2))
            (analyticAt_const.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
            (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (a, μ, x.2.2) ⟨ha, hμ, hOmid_big hx.2.2.1⟩)
        s6Comp_ana (f := fun y : ℂ × Unit × F1PhasePt => (a - y.1, μ, Φ i j a μ y.2.2))
          ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod hΦ_in))
          (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - x.1, μ, Φ i j a μ x.2.2)
            ⟨hsub_a x.1 hx.1, hμ, hx.2.2.2⟩),
      fun _ _ _ _ _ h => h.elim,
      fun s hs _ _ z hz => ⟨hSrcMid (a - s) (hsub_a s hs) μ hμ (Φ i j a μ z) hz.2, by
        unfold f4RevPhi f4RevPsi; dsimp only
        rw [(hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ _ hz.2).2,
          (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z hz.1).2]⟩,
      fun _ _ q hq => by unfold f4RevPhi; dsimp only; rw [sub_zero]; exact (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ q hq).2,
      fun _ _ z hz => by unfold f4RevPsi; dsimp only; rw [sub_zero]; exact (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z hz.1).2,
      fun s hs _ _ q hq c hc => by
        unfold f4RevPhi; dsimp only
        rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ q (hOmid_big hq) c hc,
          hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ _
            (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ q hq).1 c hc],
      fun s hs _ _ z hz c hc => by
        unfold f4RevPsi; dsimp only
        rw [hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ z (hOmid_big hz.1) c hc,
          hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ _ hz.2 c hc],
      fun s hs _ _ q hq k => ?_⟩,
      fun s hs _ q hq _ => by
        unfold f4RevPsi f4RevPhi; dsimp only
        have hΦs := (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ q hq).1
        rw [(hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ _ hΦs).2,
          (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) (hsub_a s hs) μ hμ q hq).2]⟩
    -- ODE conjunct via `s6HasDerivAt_comp_poisson`:
    have has := hsub_a s hs
    have hΦ_an_q : AnalyticAt ℂ (Φ i j (a - s) μ) q :=
      s6Comp_ana (f := fun z : F1PhasePt => (a - s, μ, z)) (g := fun x : ℂ × E × F1PhasePt => Φ i j x.1 x.2.1 x.2.2)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.1 (a - s, μ, q) ⟨has, hμ, hOmid_big hq⟩)
    have hΨ_an : AnalyticAt ℂ (Ψ i j a μ) (Φ i j (a - s) μ q) :=
      s6Comp_ana (f := fun z : F1PhasePt => (a, μ, z)) (g := fun x : ℂ × E × F1PhasePt => Ψ i j x.1 x.2.1 x.2.2)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.1 (a, μ, Φ i j (a - s) μ q)
        ⟨ha, hμ, (hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a - s) has μ hμ q hq).1⟩)
    have hneg_d : HasDerivAt (fun τ : ℂ => a - τ) (-1) s := (hasDerivAt_id s).const_sub a
    have hNegP : ∀ g : F1PhasePt → ℂ, f1Poisson (fun w => -(H i j (a - s) μ w)) g q = -f1Poisson (H i j (a - s) μ) g q := fun g => by
      unfold f1Poisson; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      have hdp : f1DP r (fun w => -(H i j (a - s) μ w)) q = -f1DP r (H i j (a - s) μ) q := by
        unfold f1DP; change (fderiv ℂ (-(H i j (a - s) μ)) q) _ = _; rw [fderiv_neg]; rfl
      have hdy : f1DY r (fun w => -(H i j (a - s) μ w)) q = -f1DY r (H i j (a - s) μ) q := by
        unfold f1DY; change (fderiv ℂ (-(H i j (a - s) μ)) q) _ = _; rw [fderiv_neg]; rfl
      rw [hdp, hdy]; ring
    constructor
    · have hf : AnalyticAt ℂ (fun w => (Ψ i j a μ w).1 k) (Φ i j (a - s) μ q) :=
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
      have hd1 := s6HasDerivAt_comp_poisson (H := H i j (a - s) μ) (Φ := fun τ => Φ i j τ μ) (t := a - s)
        hΦ_an_q hf (fun r => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (a - s) has μ hμ q (hOmid_big hq) r)
      have hd2 : HasDerivAt (fun τ => (f4RevPhi (fun σ => Φ i j σ μ) (fun σ => Ψ i j σ μ) a τ q).1 k)
          (f1Poisson (H i j (a - s) μ) (fun w => (Ψ i j a μ (Φ i j (a - s) μ w)).1 k) q * -1) s := hd1.comp s hneg_d
      rw [hNegP, show -f1Poisson (H i j (a - s) μ) (fun w => (f4RevPhi (fun σ => Φ i j σ μ) (fun σ => Ψ i j σ μ) a s w).1 k) q =
          f1Poisson (H i j (a - s) μ) (fun w => (Ψ i j a μ (Φ i j (a - s) μ w)).1 k) q * -1 by
        unfold f4RevPhi; ring]
      exact hd2
    · have hf : AnalyticAt ℂ (fun w => (Ψ i j a μ w).2 k) (Φ i j (a - s) μ q) :=
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
      have hd1 := s6HasDerivAt_comp_poisson (H := H i j (a - s) μ) (Φ := fun τ => Φ i j τ μ) (t := a - s)
        hΦ_an_q hf (fun r => hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (a - s) has μ hμ q (hOmid_big hq) r)
      have hd2 : HasDerivAt (fun τ => (f4RevPhi (fun σ => Φ i j σ μ) (fun σ => Ψ i j σ μ) a τ q).2 k)
          (f1Poisson (H i j (a - s) μ) (fun w => (Ψ i j a μ (Φ i j (a - s) μ w)).2 k) q * -1) s := hd1.comp s hneg_d
      rw [hNegP, show -f1Poisson (H i j (a - s) μ) (fun w => (f4RevPhi (fun σ => Φ i j σ μ) (fun σ => Ψ i j σ μ) a s w).2 k) q =
          f1Poisson (H i j (a - s) μ) (fun w => (Ψ i j a μ (Φ i j (a - s) μ w)).2 k) q * -1 by
        unfold f4RevPhi; ring]
      exact hd2
  have hBrev_fix : f4FamilyIsAnalytic 1 (s6RevTimeDom R_a a ×ˢ (Set.univ : Set Unit)) (O_mid i j)
      (fun y => f1ZSmul (-1) (B_fwd i j (a - y.1) μ)) :=
    s6Family_smul (-1) (s6Family_comp (F := fun x : ℂ × E => B_fwd i j x.1 x.2) (g := fun y : ℂ × Unit => (a - y.1, μ))
      (s6Family_restrict hB_sk.1 (Metric.isOpen_ball.prod hΩμ) Set.Subset.rfl
        hO_ij.2.2.2.2.2.2.2.2.1 hO_ij.2.2.2.2.2.2.2.2.2.1 hO_ij.2.2.2.2.2.2.2.2.2.2.1)
      (hDs_star.1.prod isOpen_univ) (fun _ _ => (analyticAt_const.sub analyticAt_fst).prod analyticAt_const)
      (fun y hy => ⟨hsub_ball a (Metric.mem_ball_self hδ) y.1 hy.1, hμ⟩))
  have hEnd_fix := s6TubeTransport_endpoint hTT hRF_fix.1 (fun s hs x _ q hq => hRF_fix.2 s hs x q hq)
    (B := fun s _ => f1ZSmul (-1) (B_fwd i j (a - s) μ)) hBrev_fix
    (fun s hs _ _ q hq => by
      have h1 := hB_sk.2.1 (a - s, μ) ⟨hsub_ball a (Metric.mem_ball_self hδ) s hs, hμ⟩ q (hO_ij.2.2.2.2.2.2.2.2.2.2.1 hq)
      unfold f1Principal at h1; unfold f1Principal f1ZSmul
      rw [show B_fwd i j (a - s) μ 1 q.1 q.2 = H i j (a - s) μ q from h1]; ring)
  have hP_Usrc : f1ZIsAnalytic m U_src_rev P :=
    s6Family_eval (s6Family_restrict (s6Family_const hΩμ hP) hΩμ Set.Subset.rfl hUsrc_o hUsrc_c
      (fun z hz => hO_ij.2.2.2.2.2.2.2.2.2.2.1 hz.1)) hμ
  have hQrev_Wmid : f1ZIsAnalytic m W_mid Q_rev_P :=
    hEnd_fix.2.1 m a () W_mid P (hba_Ds (Metric.mem_ball_self hδ)) trivial hWmid_o hWmid_c (hWmid_Osrc.trans hOsrc_Omid)
      (fun w hw => by
        unfold f4RevPhi; dsimp only; rw [sub_self, hFlowBig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ w (hO_ij.2.2.2.2.2.2.2.2.2.2.1 (hOsrc_Omid (hWmid_Osrc hw)))]
        exact ⟨hSrcMid a ha μ hμ w (hWmid_Osrc hw), by rw [(hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha μ hμ w (hWmid_Osrc hw)).2]; exact hWmid_Osrc hw⟩)
      hP_Usrc
  -- By `hRefInvFwd`, `φ0 i j (φ0 j i Q_rev_P) = Q_rev_P` on `W_mid`!
  have hRefEq : f1ZEqOn W_mid (φ0 i j (φ0 j i Q_rev_P)) Q_rev_P :=
    hRefInvFwd i j hfwd W_mid m Q_rev_P hWmid_o hWmid_c hWmid_Osrc hΦ_Wmid hQrev_Wmid
  -- Apply `T_f_4` Clause 6a (Sheaf Locality on `W_mid ⊆ O_src_big i j`) + Clause 6e(2) on `hFlowBig`!
  have hF4_big := hF4.2.2.2.2.2.1 E (Metric.ball (0 : ℂ) R_a) Ω_μ (O_src_big i j) (O_mid i j) (O_big i j)
    (H i j) (Φ i j) (Ψ i j) (B_fwd i j) hFlowBig hB_sk.1 (fun a' ha' μ' hμ' q hq => hB_sk.2.1 (a', μ') ⟨ha', hμ'⟩ q hq)
  have hP_Omid : f1ZIsAnalytic m (O_mid i j) P :=
    s6Family_eval (s6Family_restrict (s6Family_const hΩμ hP) hΩμ Set.Subset.rfl
      hO_ij.2.2.2.2.2.2.2.2.1 hO_ij.2.2.2.2.2.2.2.2.2.1 hO_ij.2.2.2.2.2.2.2.2.2.2.1) hμ
  have hOij_Omid : O i j ⊆ O_mid i j :=
    (hO_ij.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hO_ij.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hO_ij.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h6e2 := hF4_big.2.2.2.2.2.2.2.2.2 m a μ W_mid (O i j) P ha hμ hWmid_o hWmid_c
    (hWmid_Osrc.trans hO_ij.2.2.2.2.2.2.2.1) (hAtlas.2.1 i j).1 (hAtlas.2.1 i j).2.1 hOij_Omid
    (fun w hw => hSrcMid a ha μ hμ w (hWmid_Osrc hw)) (hΦ_Wmid a ha μ hμ) hP_Omid
  intro d q hq
  have hφ_ji_eq : φ j i a μ m P = φ0 j i Q_rev_P := by
    unfold φ f4OrientedOverlapMap Q_rev_P; simp only [(Ne.symm hij), hfwd_ji, Bool.false_eq_true, ↓reduceIte]
  have hφ_ij_eq : φ i j a μ m (φ j i a μ m P) =
      f4NormalTransportZ (fun τ => B_fwd i j τ μ) (fun τ => Φ i j τ μ) (fun τ => Ψ i j τ μ) m (φ0 i j (φ0 j i Q_rev_P)) a := by
    rw [hφ_ji_eq]; unfold φ f4OrientedOverlapMap; simp only [hij, hfwd, ↓reduceIte]
  rw [hφ_ij_eq]
  have hLoc := hF4_big.1 m a μ (φ0 i j (φ0 j i Q_rev_P)) Q_rev_P W_mid q ha hμ hWmid_o
    (hWmid_Osrc.trans hO_ij.2.2.2.2.2.2.2.1) (hOij_Omid hq) (hΦ_Wmid a ha μ hμ q hq)
    (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 W_mid m Q_rev_P _ hQrev_Wmid (fun e w hw => (hRefEq e w hw).symm))
    hQrev_Wmid hRefEq d
  exact hLoc.trans (h6e2 d q hq)

/-- Full two-sided inverse `φ i j a μ m (φ j i a μ m P) = P` on `O i j` for ALL `i, j` and `f1ZIsAnalytic m (U i) P`. -/
private theorem s6EdgeInv (hF1 : T_f_1_local_model_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hTT : T_f_6_tube_transport_v1)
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
    f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P := by
  intro B_fwd φ
  have hRa : 0 < R_a := by linarith [hFam.1]
  have hΩμ : IsOpen Ω_μ := hFam.2.1
  have hAntisym := hFam.2.2.1
  have hAtlas := hFam.2.2.2.2.1
  have hOpens := hFam.2.2.2.2.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  have hComp_U := hFam.2.2.2.2.2.2.2.2.2.1
  have hComp_O := hFam.2.2.2.2.2.2.2.2.2.2.1
  by_cases hij : i = j
  · subst hij
    have hφ_eq : ∀ Q, φ i i a μ m Q = φ0 i i Q := fun Q => by unfold φ f4OrientedOverlapMap; simp
    intro d q hq
    rw [hφ_eq, hφ_eq]
    exact hAtlas.2.2.2.2.2.2.2.2.2.2.1 i i m P hP d q hq
  · by_cases hfwd : isFwd i j = true
    · have hO_ij := hOpens i j
      have hP_big : f1ZIsAnalytic m (O_big i j) P :=
        s6Family_eval (s6Family_restrict (s6Family_const hΩμ hP) hΩμ Set.Subset.rfl hO_ij.1 hO_ij.2.1 hO_ij.2.2.1) hμ
      exact s6EdgeInv_fwd hF1 hF4 hTT hFam hij hfwd ha hμ hP_big
    · -- Case 3: `i ≠ j`, `isFwd i j = false`, so `isFwd j i = true`!
      have hfwd_f : isFwd i j = false := Bool.eq_false_iff.mpr hfwd
      have hfwd_ji : isFwd j i = true := by
        have h1 := hAntisym i j hij; cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
      have hComp_ij : ∃ W_mid : Set F1PhasePt,
          IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_tgt j i ∧
          f4IsAnalyticLocalOpMap W_mid (O i j) (φ0 i j) (E0 i j) ∧
          ∀ a' ∈ Metric.ball (0 : ℂ) R_a, ∀ μ' ∈ Ω_μ, ∀ q ∈ W_mid,
            Ψ j i a' μ' q ∈ O_par j i ∧ Ψ j i a' μ' q ∈ O_tgt j i := by
        have hc := hComp_O i j; unfold f4EdgeDomainCompat at hc; simpa only [hij, hfwd_f, Bool.false_eq_true, ↓reduceIte] using hc
      have hComp_ji : ∃ W_mid_ji : Set F1PhasePt,
          IsOpen W_mid_ji ∧ f1IsConic W_mid_ji ∧ W_mid_ji ⊆ O_src j i ∧ O_par j i ⊆ O_tgt j i ∧
          f4IsAnalyticLocalOpMap (U i) W_mid_ji (φ0 j i) (E0 j i) ∧
          ∀ a' ∈ Metric.ball (0 : ℂ) R_a, ∀ μ' ∈ Ω_μ, ∀ q ∈ O_par j i, Φ j i a' μ' q ∈ W_mid_ji := by
        have hc := hComp_U j i; unfold f4EdgeDomainCompat at hc; simpa only [(Ne.symm hij), hfwd_ji, ↓reduceIte] using hc
      obtain ⟨W_mid_ij, hWmij_o, hWmij_c, hWmij_Otgt, hφ0_ij, hΨ_ij⟩ := hComp_ij
      obtain ⟨W_mid_ji, hWmji_o, hWmji_c, hWmji_Osrc, hOpar_Otgt, hφ0_ji, hΦ_ji⟩ := hComp_ji
      obtain ⟨_, hFlow, _, _⟩ := hFlows j i hfwd_ji
      have hO_ji := hOpens j i
      have hWmij_Opar : W_mid_ij ⊆ O_par j i := fun q hq => by
        have h1 := (hΨ_ij 0 (Metric.mem_ball_self hRa) μ hμ q hq).1
        have hΦ0 : Φ j i 0 μ q = q := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hFlow.2.2.2.2.2.2.2.2.1 (hWmij_Otgt hq))
        have hΨΦ0 : Ψ j i 0 μ (Φ j i 0 μ q) = q := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hRa) μ hμ q (hWmij_Otgt hq)).2
        rw [hΦ0] at hΨΦ0; rwa [hΨΦ0] at h1
      have hOpar_Wmji : O_par j i ⊆ W_mid_ji := fun q hq => by
        have h1 := hΦ_ji 0 (Metric.mem_ball_self hRa) μ hμ q hq
        rwa [hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q (hFlow.2.2.2.2.2.2.2.2.1 (hOpar_Otgt hq))] at h1
      have hFlow_ji : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ W_mid_ji (O_par j i) (O_big j i) (H j i) (Φ j i) (Ψ j i) :=
        ⟨hFlow.1, hFlow.2.1, hWmji_o, hWmji_c,
         hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO_ji.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO_ji.1, hO_ji.2.1,
         hOpar_Otgt.trans hFlow.2.2.2.2.2.2.2.2.1,
         hFlow.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.1, hFlow.2.2.2.2.2.2.2.2.2.2.2.1,
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (Set.prod_mono Set.Subset.rfl (Set.prod_mono Set.Subset.rfl hWmji_Osrc)),
         fun a' ha' μ' hμ' q hq => ⟨hΦ_ji a' ha' μ' hμ' q hq, (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a' ha' μ' hμ' q (hOpar_Otgt hq)).2⟩,
         fun a' ha' μ' hμ' z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a' ha' μ' hμ' z (hWmji_Osrc hz),
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun μ' hμ' z hz => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ' hμ' z (hWmji_Osrc hz),
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun a' ha' μ' hμ' z hz c hc => hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a' ha' μ' hμ' z (hWmji_Osrc hz) c hc,
         hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hB_sk := s6SkewLift_family hTT (Metric.isOpen_ball.prod hΩμ) hO_ji.1 hO_ji.2.1
        (H := fun x : ℂ × E => H j i x.1 x.2)
        (fun x hx => s6Comp_ana ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
          (hFlow.2.2.2.2.2.2.2.2.2.1 (x.1.1, x.1.2, x.2) ⟨hx.1.1, hx.1.2, hx.2⟩))
        (fun x hx => hFlow.2.2.2.2.2.2.2.2.2.2.1 x.1 hx.1 x.2 hx.2)
      have hF4_ji := hF4.2.2.2.2.2.1 E (Metric.ball (0 : ℂ) R_a) Ω_μ W_mid_ji (O_par j i) (O_big j i)
        (H j i) (Φ j i) (Ψ j i) (B_fwd j i) hFlow_ji hB_sk.1 (fun a' ha' μ' hμ' q hq => hB_sk.2.1 (a', μ') ⟨ha', hμ'⟩ q hq)
      have h6e1 := hF4_ji.2.2.2.2.2.2.2.2.1 m a μ W_mid_ij (φ0 j i P) ha hμ hWmij_o hWmij_c
        (hWmij_Opar.trans hOpar_Wmji) (fun q hq => (hΨ_ij a ha μ hμ q hq).1) (hφ0_ji.1.2.2.2.2.1 m P hP).1
      intro d q hq
      have hLHS : φ i j a μ m (φ j i a μ m P) =
          φ0 i j (f4NormalTransportZ (fun s => f1ZSmul (-1) (B_fwd j i (a - s) μ))
            (f4RevPhi (fun τ => Φ j i τ μ) (fun τ => Ψ j i τ μ) a)
            (f4RevPsi (fun τ => Φ j i τ μ) (fun τ => Ψ j i τ μ) a)
            m (f4NormalTransportZ (fun τ => B_fwd j i τ μ) (fun τ => Φ j i τ μ) (fun τ => Ψ j i τ μ) m (φ0 j i P) a) a) := by
        unfold φ f4OrientedOverlapMap; simp only [hij, hfwd_f, Bool.false_eq_true, (Ne.symm hij), hfwd_ji, ↓reduceIte]
      rw [hLHS, hφ0_ij.1.1 _ _ h6e1 d q hq]
      exact hAtlas.2.2.2.2.2.2.2.2.2.2.1 i j m P hP d q hq


/-- Main theorem: `T_f_6_edge_engine_v1`. -/
theorem S_f_6_edge_engine_v1_v1
    (hF1 : T_f_1_local_model_v1) (hF4 : T_f_4_analytic_transport_and_unit_v1) (hTT : T_f_6_tube_transport_v1) :
    T_f_6_edge_engine_v1 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j _ _ hFam hVo hVc hWo hWc hComp =>
     s6EdgeEngine hF1 hF4 hTT hFam i j hVo hVc hWo hWc hComp,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFam hij hfwd ha hμ hP =>
     s6EdgeInv_fwd hF1 hF4 hTT hFam hij hfwd ha hμ hP,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j _ _ _ _ hFam ha hμ hP =>
     s6EdgeInv hF1 hF4 hTT hFam i j ha hμ hP⟩

end ProjectiveTwistorEinsteinGerms.Cards
