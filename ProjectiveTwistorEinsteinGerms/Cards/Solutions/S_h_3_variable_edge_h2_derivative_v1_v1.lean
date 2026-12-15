module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_variable_edge_h2_derivative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_local_contact_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_leibniz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Variable-Edge H.2 Derivative & `+ L_i(B_{ij})` Commutator Equation
(`S_h_3_variable_edge_h2_derivative_v1_v1`)

Strategy:
1. Build compact-buffered Cauchy derivative, drop-shift `(2 M A / δ, 2 A)` Gevrey estimates,
   product/adjoint `HasDerivAt` rules, and `f4FamilyIsAnalytic` product/sum/congruence closure.
2. Prove Clause (1) by combining `T_holo_fderiv_cauchy_bound` with drop-shift (`P 0 ≡ 1 ⇒ P' 0 = 0`)
   and differentiating `P P^* = 1`.
3. Prove Clause (2) by feeding Clause (1) and `A^k` into `T_h_2_local_contact_quantization_v1` (4b),
   then differentiating `φ_s(Q_s) = P_s k_s(Q_s) P_s^*` via the product & adjoint derivative rules.
4. Prove Clause (3) by applying `T_f_8_relative_normalized_inner_v1` Clause (7) to the sheaf-local
   left quotient `kInv ∘ φ` on `Urev`, pushing `Q` forward via `P = k(Q)`, and invoking Clause (2).
5. Prove Clause (4) by upgrading `S_h_4c2c_fixed_algebroid_comparison_derivative_v1_v1` with
   `T_9_7_actual_time_sheaf_leibniz_v1`, `T_f_4_transport_inv_v1`, `T_f_6_tube_transport_v1`
   (for joint family preservation of `L 1` via dummy passive parameter extension `ℂ × E`),
   and the moving-input Leibniz rule for `φ`.
6. Prove Clause (5) by composing moving-input Leibniz rules and `f1IsLocalOpMap` commutator laws.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology BigOperators

/-! ### Section 1: Directional Derivatives, Product/Adjoint Derivative Rules, and Family Closure -/

private def vDirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def vDirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def vDirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private lemma vDY_eq (i : Fin 3) : f1DY i = vDirD (vDirY i) := rfl
private lemma vDP_eq (i : Fin 3) : f1DP i = vDirD (vDirP i) := rfl

private theorem vDirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : EqOn f g U) : EqOn (vDirD v f) (vDirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  unfold vDirD; rw [hev.fderiv_eq]

private theorem vDirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : EqOn f g U) : EqOn ((vDirD v)^[n] f) ((vDirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    exact ih (vDirD_congr v hU hfg) hq

private theorem vDirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (vDirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem vDirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (vDirD v f) U :=
  fun q hq => vDirD_analyticAt v (hf q hq)

private theorem vDirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((vDirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact vDirD_analyticOnNhd v ih

private theorem vIterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  vDirD_iter_analyticOnNhd (vDirY 2) (α 2)
    (vDirD_iter_analyticOnNhd (vDirY 1) (α 1) (vDirD_iter_analyticOnNhd (vDirY 0) (α 0) hf))

private theorem vJointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => vDirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hEq : EqOn (fun x : E × F1PhasePt => vDirD v (fun z => F (x.1, z)) x.2)
      (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) := by
    intro x hx
    let ι : F1PhasePt → E × F1PhasePt := fun z => (x.1, z)
    have hcomp := (hF x hx).differentiableAt.hasFDerivAt.comp (f := ι) x.2
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))
    unfold vDirD; change fderiv ℂ (F ∘ ι) x.2 v = _; rw [hcomp.fderiv]; rfl
  have hAna : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr
    (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem vJointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (vDirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have hEq : (fun x : E × F1PhasePt => (vDirD v)^[n + 1] (fun z => F (x.1, z)) x.2) =
        fun x => (vDirD v)^[n] (fun z => vDirD v (fun w => F (x.1, w)) z) x.2 := by
      ext x; exact Function.iterate_succ_apply (vDirD v) n (fun z => F (x.1, z)) ▸ rfl
    rw [hEq]
    exact ih (vJointDirD_analyticOnNhd v hΩ hU hF)

private theorem vJointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  vJointDirD_iter_analyticOnNhd (vDirY 2) (α 2) hΩ hU
    (vJointDirD_iter_analyticOnNhd (vDirY 1) (α 1) hΩ hU
      (vJointDirD_iter_analyticOnNhd (vDirY 0) (α 0) hΩ hU hF))

private theorem vJointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  vJointDirD_iter_analyticOnNhd (vDirP 2) (β 2) hΩ hU
    (vJointDirD_iter_analyticOnNhd (vDirP 1) (β 1) hΩ hU
      (vJointDirD_iter_analyticOnNhd (vDirP 0) (β 0) hΩ hU hF))

private theorem vDeriv_dirD_comm (v : F1PhasePt) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => vDirD v (fun z => F (τ, z)) q)
        (vDirD v (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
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
  have h1 : ∀ τ ∈ D, ∀ z ∈ U, vDirD v (fun w => F (τ, w)) z = fderiv ℂ F (τ, z) u2 := by
    intro τ hτ z hz
    let ι : F1PhasePt → ℂ × F1PhasePt := fun w => (τ, w)
    have hcomp := (hF (τ, z) ⟨hτ, hz⟩).differentiableAt.hasFDerivAt.comp (f := ι) z
      ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    unfold vDirD; change fderiv ℂ (F ∘ ι) z v = _; rw [hcomp.fderiv]; rfl
  have h2 : ∀ z ∈ U, deriv (fun τ => F (τ, z)) a = fderiv ℂ F (a, z) u1 := by
    intro z hz
    let ι : ℂ → ℂ × F1PhasePt := fun τ => (τ, z)
    have hι : HasDerivAt ι u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a z)
    exact ((hF (a, z) ⟨ha, hz⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt a hι).deriv
  have hRHS : vDirD v (fun z => deriv (fun τ => F (τ, z)) a) q =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    rw [vDirD_congr v hU h2 hq]
    let ι : F1PhasePt → ℂ × F1PhasePt := fun z => (a, z)
    have hana : AnalyticAt ℂ (fun x => fderiv ℂ F x u1) (a, q) :=
      ((ContinuousLinearMap.apply ℂ ℂ u1).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
    have hcomp := hana.differentiableAt.hasFDerivAt.comp (f := ι) q
      ((hasFDerivAt_const a q).prodMk (hasFDerivAt_id q))
    unfold vDirD; change fderiv ℂ ((fun x => fderiv ℂ F x u1) ∘ ι) q v = _; rw [hcomp.fderiv]; rfl
  rw [hRHS, ← hsym]
  have hana2 : AnalyticAt ℂ (fun x => fderiv ℂ F x u2) (a, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ u2).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
  have hι : HasDerivAt (fun τ : ℂ => (τ, q)) u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a q)
  have hd := hana2.differentiableAt.hasFDerivAt.comp_hasDerivAt a hι
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => h1 τ hτ q hq)

private theorem vDeriv_dirD_iter_comm (v : F1PhasePt) (m : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => (vDirD v)^[m] (fun z => F (τ, z)) q)
        ((vDirD v)^[m] (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
  induction m generalizing F with
  | zero =>
    intro a ha q hq
    exact ((hF (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  | succ m ih =>
    intro a ha q hq
    simp only [Function.iterate_succ_apply]
    have h1 := ih (vJointDirD_analyticOnNhd v hD hU hF) a ha q hq
    have hEq : EqOn (fun z => deriv (fun τ => vDirD v (fun w => F (τ, w)) z) a)
        (fun z => vDirD v (fun w => deriv (fun τ => F (τ, w)) a) z) U := fun z hz =>
      (vDeriv_dirD_comm v hD hU hF a ha z hz).deriv
    rwa [vDirD_iter_congr v m hU hEq hq] at h1

private theorem vHasDerivAt_iterY (α : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterY α (fun z => F (τ, z)) q) (f1IterY α F' q) a := by
  intro q hq
  have h0 := vJointDirD_iter_analyticOnNhd (vDirY 0) (α 0) hD hU hF
  have h1 := vJointDirD_iter_analyticOnNhd (vDirY 1) (α 1) hD hU h0
  have hd2 := vDeriv_dirD_iter_comm (vDirY 2) (α 2) hD hU h1 a ha q hq
  have hEq1 : EqOn (fun z => deriv (fun τ => (vDirD (vDirY 1))^[α 1]
        (fun w => (vDirD (vDirY 0))^[α 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (vDirD (vDirY 1))^[α 1] (fun w => (vDirD (vDirY 0))^[α 0] F' w) z) U := fun z hz => by
    have hstep1 := (vDeriv_dirD_iter_comm (vDirY 1) (α 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine vDirD_iter_congr (vDirY 1) (α 1) hU (fun w hw => ?_) hz
    rw [(vDeriv_dirD_iter_comm (vDirY 0) (α 0) hD hU hF a ha w hw).deriv]
    exact vDirD_iter_congr (vDirY 0) (α 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterY; simp only [vDY_eq]
  rwa [vDirD_iter_congr (vDirY 2) (α 2) hU hEq1 hq] at hd2

private theorem vHasDerivAt_iterP (β : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterP β (fun z => F (τ, z)) q) (f1IterP β F' q) a := by
  intro q hq
  have h0 := vJointDirD_iter_analyticOnNhd (vDirP 0) (β 0) hD hU hF
  have h1 := vJointDirD_iter_analyticOnNhd (vDirP 1) (β 1) hD hU h0
  have hd2 := vDeriv_dirD_iter_comm (vDirP 2) (β 2) hD hU h1 a ha q hq
  have hEq1 : EqOn (fun z => deriv (fun τ => (vDirD (vDirP 1))^[β 1]
        (fun w => (vDirD (vDirP 0))^[β 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (vDirD (vDirP 1))^[β 1] (fun w => (vDirD (vDirP 0))^[β 0] F' w) z) U := fun z hz => by
    have hstep1 := (vDeriv_dirD_iter_comm (vDirP 1) (β 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine vDirD_iter_congr (vDirP 1) (β 1) hU (fun w hw => ?_) hz
    rw [(vDeriv_dirD_iter_comm (vDirP 0) (β 0) hD hU hF a ha w hw).deriv]
    exact vDirD_iter_congr (vDirP 0) (β 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterP; simp only [vDP_eq]
  rwa [vDirD_iter_congr (vDirP 2) (β 2) hU hEq1 hq] at hd2

private theorem vHasDerivAt_ZProd {D : Set ℂ} {U : Set F1PhasePt} {m n : ℤ}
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
    have hP := vHasDerivAt_iterP α hD hU (hF.2.2.2.2 r).1 ha
      (fun z hz => hdF (m - (r : ℤ)) (by omega) z hz) q hq
    have hY := vHasDerivAt_iterY α hD hU (hG.2.2.2.2 s).1 ha
      (fun z hz => hdG (n - (s : ℤ)) (by omega) z hz) q hq
    exact (hP.const_mul ((f1MultiFact α : ℂ))⁻¹).mul hY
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

private theorem vHasDerivAt_ZAdjoint {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ}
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
  have hFneg : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × F1PhasePt => f1NegMom (fun z => F x.1 (m - (r : ℤ)) z.1 z.2) x.2) (D ×ˢ U) :=
    fun r x hx => ((hF.2.2.2.2 r).1 (Lneg x)
      ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
  set k := (m - d).toNat
  have hfun : (fun τ => f1ZAdjoint m (F τ) d q.1 q.2) =
      fun τ => ∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
        ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1]
            (f1IterY ![a0, a1, k - r - a0 - a1] (fun z => f1NegMom (fun w => F τ (m - (r : ℤ)) w.1 w.2) z)) q := by
    ext τ; unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum f1ToDrop f1Piece
    rw [ite_eq_left hd]
  rw [hfun]
  have hsum : HasDerivAt (fun τ => ∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1),
        ∑ a1 ∈ Finset.range (k - r + 1 - a0),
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
    have hdY := fun z hz => vHasDerivAt_iterY α hD hU (hFneg r) ha hdNeg z hz
    have hdP := vHasDerivAt_iterP α hD hU (vJointIterY_analyticOnNhd α hD hU (hFneg r)) ha hdY q hq
    exact hdP.const_mul ((f1MultiFact α : ℂ))⁻¹
  convert hsum using 1
  unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum f1ToDrop f1Piece
  rw [ite_eq_left hd]

private theorem vFamily_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem vFamily_eval₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D_t : Set ℂ} {Ω : Set E} {U : Set F1PhasePt} {F : ℂ → E → F1ZSym}
    (hF : f4FamilyIsAnalytic m (D_t ×ˢ Ω) U (fun x : ℂ × E => F x.1 x.2))
    {s : ℂ} (hs : s ∈ D_t) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (F s μ) :=
  vFamily_eval (F := fun x : ℂ × E => F x.1 x.2) hF (x := (s, μ)) ⟨hs, hμ⟩

private theorem vFamily_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem vFamily_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem vFamily_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem vFamily_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hEq : ∀ x ∈ Ω, f1ZEqOn U (F x) (G x)) :
    f4FamilyIsAnalytic m Ω U G := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by rw [← hEq x hx d q hq]; exact hF.1.2.2.2.1 x hx d hd q hq,
    fun r => ⟨fun y hy => ((hF.1.2.2.2.2 r).1 y hy).congr
        (Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hy) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun x hx q hq c hc => by
        change G x (m - r) q.1 (c • q.2) = c ^ (m - r) * G x (m - r) q.1 q.2
        rw [← hEq x hx (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq x hx (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 x hx q hq c hc⟩⟩,
    fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSΩ hK hKU
  refine ⟨M, A, hM, hA, fun x hx => ⟨hM, hA, fun r q hq => ?_⟩⟩
  change ‖G x (m - r) q.1 q.2‖ ≤ _
  rw [← hEq x (hSΩ hx) (m - r) q (hKU hq)]
  exact (hG x hx).2.2 r q hq

private theorem vFamily_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZAdd (F x) (G x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by simp [f1ZAdd, hF.1.2.2.2.1 x hx d hd q hq, hG.1.2.2.2.1 x hx d hd q hq],
    fun r => ⟨fun y hy => ((hF.1.2.2.2.2 r).1 y hy).add ((hG.1.2.2.2.2 r).1 y hy),
      fun x hx q hq c hc => by
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq c hc
        have h2 := (hG.1.2.2.2.2 r).2 x hx q hq c hc
        simp only [f1ZPiece] at h1 h2
        change F x (m - r) q.1 (c • q.2) + G x (m - r) q.1 (c • q.2) =
          c ^ (m - r) * (F x (m - r) q.1 q.2 + G x (m - r) q.1 q.2)
        rw [h1, h2, mul_add]⟩⟩,
    fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨MF, AF, hMF, hAF, hBF⟩ := hF.2 S K hS hSΩ hK hKU
  obtain ⟨MG, AG, hMG, hAG, hBG⟩ := hG.2 S K hS hSΩ hK hKU
  refine ⟨MF + MG, max AF AG, add_nonneg hMF hMG, lt_of_lt_of_le hAF (le_max_left _ _),
    fun x hx => ⟨add_nonneg hMF hMG, lt_of_lt_of_le hAF (le_max_left _ _), fun r q hq => ?_⟩⟩
  have h1 : ‖F x (m - r) q.1 q.2‖ ≤ MF * (max AF AG) ^ r * (r.factorial : ℝ) :=
    le_trans ((hBF x hx).2.2 r q hq) (by gcongr; exact le_max_left _ _)
  have h2 : ‖G x (m - r) q.1 q.2‖ ≤ MG * (max AF AG) ^ r * (r.factorial : ℝ) :=
    le_trans ((hBG x hx).2.2 r q hq) (by gcongr; exact le_max_right _ _)
  calc
    ‖f1ToDrop m (f1ZAdd (F x) (G x)) r q.1 q.2‖
        = ‖F x (m - r) q.1 q.2 + G x (m - r) q.1 q.2‖ := rfl
    _ ≤ ‖F x (m - r) q.1 q.2‖ + ‖G x (m - r) q.1 q.2‖ := norm_add_le _ _
    _ ≤ (MF + MG) * (max AF AG) ^ r * (r.factorial : ℝ) := by linarith

private theorem vFamily_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} (c : ℂ) {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (F x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by simp [f1ZSmul, hF.1.2.2.2.1 x hx d hd q hq],
    fun r => ⟨fun y hy => analyticAt_const.mul ((hF.1.2.2.2.2 r).1 y hy),
      fun x hx q hq lam hlam => by
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq lam hlam
        simp only [f1ZPiece] at h1
        change c * F x (m - r) q.1 (lam • q.2) = lam ^ (m - r) * (c * F x (m - r) q.1 q.2)
        rw [h1]; ring⟩⟩,
    fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨MF, AF, hMF, hAF, hBF⟩ := hF.2 S K hS hSΩ hK hKU
  refine ⟨‖c‖ * MF, AF, mul_nonneg (norm_nonneg c) hMF, hAF,
    fun x hx => ⟨mul_nonneg (norm_nonneg c) hMF, hAF, fun r q hq => ?_⟩⟩
  simp only [f1ToDrop, f1ZSmul, norm_mul]
  calc
    ‖c‖ * ‖F x (m - r) q.1 q.2‖ ≤ ‖c‖ * (MF * AF ^ r * (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ((hBF x hx).2.2 r q hq) (norm_nonneg c)
    _ = ‖c‖ * MF * AF ^ r * (r.factorial : ℝ) := by ring

private theorem vFamily_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSub (F x) (G x)) := by
  have heq : (fun x => f1ZSub (F x) (G x)) = fun x => f1ZAdd (F x) (f1ZSmul (-1) (G x)) := by
    funext x d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [heq]; exact vFamily_add hF (vFamily_smul (-1) hG)

private theorem vFamily_shift_up {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m m' : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hmm' : m ≤ m') (hF : f4FamilyIsAnalytic m Ω U F) :
    f4FamilyIsAnalytic m' Ω U F := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => hF.1.2.2.2.1 x hx d (lt_of_le_of_lt hmm' hd) q hq,
    fun r => ⟨?_, ?_⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  · by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      have hpeq : (fun x : E × F1PhasePt => F x.1 (m' - r) x.2.1 x.2.2) =
          fun x : E × F1PhasePt => F x.1 (m - s) x.2.1 x.2.2 := by
        funext x; rw [hs]
      rw [hpeq]; exact (hF.1.2.2.2.2 s).1
    · have hgt : m < m' - r := lt_of_not_ge hr
      intro x hx
      have hev : (fun _ : E × F1PhasePt => (0 : ℂ)) =ᶠ[𝓝 x]
          (fun y : E × F1PhasePt => F y.1 (m' - r) y.2.1 y.2.2) :=
        Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hx) fun y hy =>
          (hF.1.2.2.2.1 y.1 hy.1 (m' - r) hgt y.2 hy.2).symm
      exact analyticAt_const.congr hev
  · intro x hx q hq c hc
    by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      simpa only [f1ZPiece, hs] using (hF.1.2.2.2.2 s).2 x hx q hq c hc
    · have hgt : m < m' - r := lt_of_not_ge hr
      have hcq : (q.1, c • q.2) ∈ U := hF.1.2.2.1 q hq c hc
      simp only [f1ZPiece, hF.1.2.2.2.1 x hx (m' - r) hgt _ hcq,
        hF.1.2.2.2.1 x hx (m' - r) hgt q hq, mul_zero]
  · obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSΩ hK hKU
    refine ⟨M, max A 1, hM, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx => ⟨hM, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r q hq => ?_⟩⟩
    by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      have hsr : s ≤ r := by omega
      have h1 := (hG x hx).2.2 s q hq
      simp only [f1ToDrop, hs] at h1
      have hpow : A ^ s ≤ (max A 1) ^ r :=
        le_trans (pow_le_pow_left₀ hA.le (le_max_left _ _) s)
          (pow_le_pow_right₀ (le_max_right _ _) hsr)
      have hfac : (s.factorial : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hsr
      calc
        ‖f1ToDrop m' (F x) r q.1 q.2‖ = ‖F x (m' - r) q.1 q.2‖ := rfl
        _ ≤ M * A ^ s * (s.factorial : ℝ) := h1
        _ ≤ M * (max A 1) ^ r * (r.factorial : ℝ) := by gcongr
    · have hgt : m < m' - r := lt_of_not_ge hr
      simp only [f1ToDrop, hF.1.2.2.2.1 x (hSΩ hx) (m' - r) hgt q (hKU hq), norm_zero]
      positivity

/-! ### Section 2: 6D Cauchy Polydisc Estimates and Product Closure of `f4FamilyIsAnalytic` -/

private theorem vDirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (vDirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => vDirD v f (q + z • v) := by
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
    exact ih (vDirD_analyticOnNhd v hf) q hq

private theorem vCauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(vDirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [vDirD_iter_eq_iteratedDeriv v n hU hf q hq]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (q + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
      let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => q + M' w) (M' 1) z :=
        ((M'.hasFDerivAt (x := z)).const_add q).hasDerivAt
      have hMeq : (fun w : ℂ => q + M' w) = fun w : ℂ => q + w • v := funext fun w => by simp [M']
      have hM1 : M' 1 = v := by simp [M']
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (q + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

private theorem vCauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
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
        w + z • vDirY i ∈ U ∧ ‖g (w + z • vDirY i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DY i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rY ^ n := fun i S g C n hg hSw w hw =>
    vCauchy_1D_dir (vDirY i) n hU hg hrY (fun z hz => (hSw w hw z hz).1) (fun z hz => (hSw w hw z hz).2)
  have hstepP : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rP,
        w + z • vDirP i ∈ U ∧ ‖g (w + z • vDirP i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DP i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rP ^ n := fun i S g C n hg hSw w hw =>
    vCauchy_1D_dir (vDirP i) n hU hg hrP (fun z hz => (hSw w hw z hz).1) (fun z hz => (hSw w hw z hz).2)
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
    have hw_mem : w + z • vDirY 0 ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP :=
      ⟨hmemBallY _ (by simp [vDirY, hw.1, hz']) (by simp [vDirY, hw.2.1])
        (by simp [vDirY, hw.2.2.1]), by simpa [vDirY] using hw.2.2.2⟩
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    refine hstepY 1 S1 _ _ (α 1) (vDirD_iter_analyticOnNhd (vDirY 0) (α 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • vDirY 1 ∈ S0 :=
      ⟨by simp [vDirY, hw.1], by simp [vDirY, hw.2.1, hz'],
        by simp [vDirY, hw.2.2.1], by simpa [vDirY] using hw.2.2.2⟩
    exact ⟨hsub ⟨hmemBallY _ (by simp [hwS0.1, hrY.le]) hwS0.2.1 hwS0.2.2.1, hwS0.2.2.2⟩, hY0 _ hwS0⟩
  have hY2 : ∀ w ∈ S2, ‖f1IterY α f w‖ ≤
      ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := by
    refine hstepY 2 S2 _ _ (α 2)
      (vDirD_iter_analyticOnNhd (vDirY 1) (α 1) (vDirD_iter_analyticOnNhd (vDirY 0) (α 0) hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS1 : w + z • vDirY 2 ∈ S1 :=
      ⟨by simp [vDirY, hw.1], by simp [vDirY, hw.1], by simp [vDirY, hw.1, hz'],
        by simpa [vDirY] using hw.2⟩
    exact ⟨hsub ⟨hmemBallY _ (by simp [hwS1.1, hrY.le]) (by simp [hwS1.2.1, hrY.le]) hwS1.2.2.1,
      hwS1.2.2.2⟩, hY1 _ hwS1⟩
  have hP0 : ∀ w ∈ S3, ‖(f1DP 0)^[β 0] (f1IterY α f) w‖ ≤
      (((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    refine hstepP 0 S3 _ _ (β 0) (vIterY_analyticOnNhd α hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS2 : w + z • vDirP 0 ∈ S2 :=
      ⟨by simpa [vDirP] using hw.1, hmemBallP _ (by simp [vDirP, hw.2.1, hz'])
        (by simp [vDirP, hw.2.2.1]) (by simp [vDirP, hw.2.2.2])⟩
    exact ⟨hsub ⟨by rw [hwS2.1]; exact Metric.mem_closedBall_self hrY.le, hwS2.2⟩, hY2 _ hwS2⟩
  have hP1 : ∀ w ∈ S4, ‖(f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1IterY α f)) w‖ ≤
      ((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    refine hstepP 1 S4 _ _ (β 1)
      (vDirD_iter_analyticOnNhd (vDirP 0) (β 0) (vIterY_analyticOnNhd α hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS3 : w + z • vDirP 1 ∈ S3 :=
      ⟨by simpa [vDirP] using hw.1, by simp [vDirP, hw.2.1],
        by simp [vDirP, hw.2.2.1, hz'], by simp [vDirP, hw.2.2.2]⟩
    exact ⟨hsub ⟨by rw [hwS3.1]; exact Metric.mem_closedBall_self hrY.le,
      hmemBallP _ (by simp [hwS3.2.1, hrP.le]) hwS3.2.2.1 hwS3.2.2.2⟩, hP0 _ hwS3⟩
  have hP2 : ‖f1IterP β (f1IterY α f) q‖ ≤
      (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine hstepP 2 {q} _ _ (β 2)
      (vDirD_iter_analyticOnNhd (vDirP 1) (β 1)
        (vDirD_iter_analyticOnNhd (vDirP 0) (β 0) (vIterY_analyticOnNhd α hf)))
      (fun w hw z hz => ?_) q rfl
    rw [Set.mem_singleton_iff.mp hw]
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS4 : q + z • vDirP 2 ∈ S4 :=
      ⟨by simp [vDirP], by simp [vDirP], by simp [vDirP], by simp [vDirP, hz']⟩
    exact ⟨hsub ⟨by rw [hqS4.1]; exact Metric.mem_closedBall_self hrY.le,
      hmemBallP _ (by simp [hqS4.2.1, hrP.le]) (by simp [hqS4.2.2.1, hrP.le]) hqS4.2.2.2⟩,
      hP1 _ hqS4⟩
  have hEq : (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) =
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
    have hY0ne : rY ≠ 0 := hrY.ne'
    have hP0ne : rP ≠ 0 := hrP.ne'
    unfold f1MultiFact; push_cast
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp [hY0ne, hP0ne]
  have _ := hM
  linarith

private theorem vCompact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (r : ℝ) (K' : Set F1PhasePt), 0 < r ∧ IsCompact K' ∧ K' ⊆ U ∧
      ∀ q ∈ K, Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r ⊆ K' := by
  have hex : ∀ q ∈ K, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall q.1 (2 * r) ×ˢ Metric.closedBall q.2 (2 * r) ⊆ U := by
    intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith [Metric.mem_closedBall.mp hz.1], by linarith [Metric.mem_closedBall.mp hz.2]⟩
  choose r_of hr_pos hr_sub using hex
  have hcov : K ⊆ ⋃ q : K, Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2) :=
    fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos q hq), Metric.mem_ball_self (hr_pos q hq)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun q : K => Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2))
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcov
  by_cases hsEmpty : s = ∅
  · refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset U, fun q hq => ?_⟩
    have hq' := hs hq; simp [hsEmpty] at hq'
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsEmpty
    let rMin : ℝ := s.inf' hne (fun q => r_of q.1 q.2)
    have hrMin : 0 < rMin := (Finset.lt_inf'_iff hne).mpr fun q _ => hr_pos q.1 q.2
    let K' : Set F1PhasePt :=
      ⋃ q ∈ s, Metric.closedBall q.1.1 (2 * r_of q.1 q.2) ×ˢ Metric.closedBall q.1.2 (2 * r_of q.1 q.2)
    have hK'comp : IsCompact K' :=
      s.isCompact_biUnion fun q _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hK'sub : K' ⊆ U := by
      intro z hz; simp only [K', Set.mem_iUnion] at hz
      obtain ⟨q, _, hzq⟩ := hz; exact hr_sub q.1 q.2 hzq
    refine ⟨rMin, K', hrMin, hK'comp, hK'sub, fun q hq z hz => ?_⟩
    have hqcov := hs hq; simp only [Set.mem_iUnion] at hqcov
    obtain ⟨q₀, hq₀s, hq₀1, hq₀2⟩ := hqcov
    have hrle : rMin ≤ r_of q₀.1 q₀.2 := Finset.inf'_le (fun q : K => r_of q.1 q.2) hq₀s
    simp only [K', Set.mem_iUnion]
    refine ⟨q₀, hq₀s, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      linarith [dist_triangle z.1 q.1 q₀.1.1, Metric.mem_closedBall.mp hz.1, Metric.mem_ball.mp hq₀1]
    · rw [Metric.mem_closedBall]
      linarith [dist_triangle z.2 q.2 q₀.1.2, Metric.mem_closedBall.mp hz.2, Metric.mem_ball.mp hq₀2]

private theorem vCompact_complex_buffer {D S : Set ℂ} (hD : IsOpen D)
    (hS : IsCompact S) (hSD : S ⊆ D) :
    ∃ (δ : ℝ) (S' : Set ℂ), 0 < δ ∧ IsCompact S' ∧ S' ⊆ D ∧
      ∀ s ∈ S, Metric.closedBall s δ ⊆ S' := by
  have hex : ∀ s ∈ S, ∃ r : ℝ, 0 < r ∧ Metric.closedBall s (2 * r) ⊆ D := by
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD s (hSD hs)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hz]
  choose r_of hr_pos hr_sub using hex
  have hcov : S ⊆ ⋃ s : S, Metric.ball s.1 (r_of s.1 s.2) :=
    fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_pos s hs)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun s : S => Metric.ball s.1 (r_of s.1 s.2))
    (fun _ => Metric.isOpen_ball) hcov
  by_cases htEmpty : t = ∅
  · refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset D, fun s hs => ?_⟩
    have hs' := ht hs; simp [htEmpty] at hs'
  · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr htEmpty
    let δ : ℝ := t.inf' hne (fun s => r_of s.1 s.2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun s _ => hr_pos s.1 s.2
    let S' : Set ℂ := ⋃ s ∈ t, Metric.closedBall s.1 (2 * r_of s.1 s.2)
    have hS'comp : IsCompact S' := t.isCompact_biUnion fun s _ => isCompact_closedBall _ _
    have hS'sub : S' ⊆ D := by
      intro z hz; simp only [S', Set.mem_iUnion] at hz
      obtain ⟨s, _, hzs⟩ := hz; exact hr_sub s.1 s.2 hzs
    refine ⟨δ, S', hδ, hS'comp, hS'sub, fun s hs z hz => ?_⟩
    have hscov := ht hs; simp only [Set.mem_iUnion] at hscov
    obtain ⟨s₀, hs₀t, hs₀b⟩ := hscov
    have hrle : δ ≤ r_of s₀.1 s₀.2 := Finset.inf'_le (fun s : S => r_of s.1 s.2) hs₀t
    simp only [S', Set.mem_iUnion]
    refine ⟨s₀, hs₀t, ?_⟩
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z s s₀.1, Metric.mem_closedBall.mp hz, Metric.mem_ball.mp hs₀b]

private theorem vMultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (α 0 + α 1 + α 2).factorial := by
  unfold f1MultiFact
  have h1 : (α 0).factorial * (α 1).factorial ≤ (α 0 + α 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (α 0) (α 1))
  have h2 : (α 0 + α 1).factorial * (α 2).factorial ≤ (α 0 + α 1 + α 2).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (α 0 + α 1) (α 2))
  exact le_trans (Nat.mul_le_mul_right _ h1) h2

private theorem vFact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

private theorem vMultiSum_count_le (k : ℕ) :
    ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) ≤ (3 : ℝ) ^ k := by
  have hsum : ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) = ((k + 1) * (k + 2) : ℝ) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hterm : ∀ x ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) + 1 - ((x + 1 : ℕ) : ℝ)) =
          ((k : ℝ) + 1 - (x : ℝ)) := fun x _ => by push_cast; ring
      rw [Finset.sum_congr rfl hterm, ih]; push_cast; ring
  rw [hsum]
  have hnat : ∀ n : ℕ, (n + 1) * (n + 2) ≤ 2 * 3 ^ n := by
    intro n; induction n with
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

private theorem vMultiSum_norm_le (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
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
          have h1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
          exact hg ![a0, a1, k - a0 - a1] (by simp; omega)
    _ = (∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ)) * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a0 ha0 => ?_
          have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    _ ≤ (3 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right (vMultiSum_count_le k) hB

private theorem vToDrop_prod (m n : ℤ) (P Q : F1ZSym) :
    f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
  ext r y p
  unfold f1ToDrop f1ZProd f1OfDrop
  simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]; rfl

private theorem vFamily_prod (hF1 : T_f_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    {U : Set F1PhasePt} {m n : ℤ} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hQ : f4FamilyIsAnalytic n Ω U Q) :
    f4FamilyIsAnalytic (m + n) Ω U (fun a => f1ZProd m n (P a) (Q a)) := by
  have hPW : ∀ a ∈ Ω, f1ZIsAnalytic (m + n) U (f1ZProd m n (P a) (Q a)) := fun a ha =>
    (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 U m n (P a) (Q a)
      (vFamily_eval hP ha) (vFamily_eval hQ ha)
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun a ha => (hPW a ha).1, ?_⟩, ?_⟩
  · intro k
    refine ⟨?_, fun a ha => ((hPW a ha).2.2.2.1 k).2⟩
    have heq (a : E) (q : F1PhasePt) :
        f1ZProd m n (P a) (Q a) (m + n - k) q.1 q.2 =
          f1DropProd (f1ToDrop m (P a)) (f1ToDrop n (Q a)) k q.1 q.2 :=
      congrFun (congrFun (congrFun (vToDrop_prod m n (P a) (Q a)) k) q.1) q.2
    simp only [heq, f1DropProd, f1MultiSum]
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun s _ =>
      Finset.analyticOnNhd_fun_sum _ fun j _ => Finset.analyticOnNhd_fun_sum _ fun l _ => ?_
    exact (analyticOnNhd_const.mul (vJointIterP_analyticOnNhd _ hP.1.1 hP.1.2.1
      (hP.1.2.2.2.2 r).1)).mul (vJointIterY_analyticOnNhd _ hQ.1.1 hQ.1.2.1 (hQ.1.2.2.2.2 s).1)
  · intro S K hS hSΩ hK hKU
    obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := vCompact_polydisc_buffer hP.1.2.1 hK hKU
    obtain ⟨MP, AP, hMP, hAP, hBP⟩ := hP.2 S K' hS hSΩ hK' hK'U
    obtain ⟨MQ, AQ, hMQ, hAQ, hBQ⟩ := hQ.2 S K' hS hSΩ hK' hK'U
    let A : ℝ := 3 * max (max AP AQ) (3 / ρ ^ 2)
    have hApos : 0 < A := by
      have : 0 < max (max AP AQ) (3 / ρ ^ 2) := lt_of_lt_of_le hAP (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    have hAPle : AP ≤ A / 3 := by
      change AP ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
      linarith [le_trans (le_max_left AP AQ) (le_max_left (max AP AQ) (3 / ρ ^ 2))]
    have hAQle : AQ ≤ A / 3 := by
      change AQ ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
      linarith [le_trans (le_max_right AP AQ) (le_max_left (max AP AQ) (3 / ρ ^ 2))]
    have hρle : 3 / ρ ^ 2 ≤ A / 3 := by
      change 3 / ρ ^ 2 ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
      linarith [le_max_right (max AP AQ) (3 / ρ ^ 2)]
    refine ⟨MP * MQ, A, mul_nonneg hMP hMQ, hApos, fun a ha => ⟨mul_nonneg hMP hMQ, hApos, ?_⟩⟩
    change ∀ k q, q ∈ K → ‖f1ToDrop (m + n) (f1ZProd m n (P a) (Q a)) k q.1 q.2‖ ≤ _
    have hp := vFamily_eval hP (hSΩ ha)
    have hq' := vFamily_eval hQ (hSΩ ha)
    have hbP := (hBP a ha).2.2
    have hbQ := (hBQ a ha).2.2
    intro k q hq
    rw [vToDrop_prod]
    have hqsub : Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ U := (hbuf q hq).trans hK'U
    have hterm : ∀ r s : ℕ, r + s ≤ k →
        ‖f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q *
            f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
        MP * MQ * (A / 3) ^ k * (k.factorial : ℝ) := by
      intro r s hrs
      let d := k - r - s
      have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d →
          ‖((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q *
            f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
            MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ) := by
        intro α hα
        have hPbound : ‖f1IterP α (f1Piece (f1ToDrop m (P a)) r) q‖ ≤
            (MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
          have h0 := vCauchy_6D hp.2.1 (hp.2.2.2.1 r).1 hρ hρ (by positivity) hqsub
            (fun z hz => hbP r z (hbuf q hq hz)) ![0, 0, 0] α
          have hIter0 : f1IterY ![0, 0, 0] (f1Piece (f1ToDrop m (P a)) r) = f1Piece (f1ToDrop m (P a)) r := rfl
          rw [hIter0, hα] at h0; simpa [f1MultiFact] using h0
        have hQbound : ‖f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
            (MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
          have h0 := vCauchy_6D hp.2.1 (hq'.2.2.2.1 s).1 hρ hρ (by positivity) hqsub
            (fun z hz => hbQ s z (hbuf q hq hz)) α ![0, 0, 0]
          have hIter0 : f1IterP ![0, 0, 0] (f1IterY α (f1Piece (f1ToDrop n (Q a)) s)) =
              f1IterY α (f1Piece (f1ToDrop n (Q a)) s) := rfl
          rw [hIter0, hα] at h0; simpa [f1MultiFact] using h0
        have hα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
          unfold f1MultiFact
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            (Nat.factorial_pos _)
        have hfact_le : (r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
          have h1 : f1MultiFact α ≤ d.factorial := by rw [← hα]; exact vMultiFact_le_len_fact α
          have h2 : r.factorial * s.factorial * d.factorial ≤ k.factorial := by
            have ha' := vFact_mul_le r s
            have hb' := vFact_mul_le (r + s) d
            have hsum : r + s + d = k := by omega
            rw [hsum] at hb'
            exact le_trans (Nat.mul_le_mul_right _ ha') hb'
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
        rw [hsimp] at h2; rw [mul_assoc]
        exact le_trans h2 (mul_le_mul_of_nonneg_left hfact_le (by positivity))
      have hms := vMultiSum_norm_le d _ _ (by positivity) hbound_α
      have h3d : (3 : ℝ) ^ d * (MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ)) =
          MP * MQ * (AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d) * (k.factorial : ℝ) := by
        rw [div_pow, div_pow, one_pow]; ring
      rw [h3d] at hms
      have hpow_le : AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ k := by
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
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q *
              f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖
          ≤ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
              ‖f1MultiSum (k - r - s) fun α =>
                ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P a)) r) q *
                  f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ :=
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
            mul_le_mul_of_nonneg_right (vMultiSum_count_le k) (by positivity)
      _ = MP * MQ * A ^ k * (k.factorial : ℝ) := by
            rw [div_pow]
            have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h3ne]

private theorem vFamily_formal_adjoint (hF1 : T_f_1_local_model_v1)
    {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {F : ℂ → F1ZSym}
    (hF : f4FamilyIsAnalytic m D U F) :
    f4FamilyIsFormalAnalytic m D U (fun a => f1ZAdjoint m (F a)) := by
  have hD := hF.1.1; have hU := hF.1.2.1; have hUc := hF.1.2.2.1
  let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
    (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
      (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
        (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have hFneg : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × F1PhasePt => f1NegMom (fun z => F x.1 (m - (r : ℤ)) z.1 z.2) x.2) (D ×ˢ U) :=
    fun r x hx => ((hF.1.2.2.2.2 r).1 (Lneg x)
      ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
  have hPW : ∀ a ∈ D, f1ZIsAnalytic m U (f1ZAdjoint m (F a)) := fun a ha =>
    (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.1 U m (F a) (vFamily_eval hF ha)
  refine ⟨hD, hU, hUc, fun a ha => (hPW a ha).1, fun k => ⟨?_, fun a ha => ((hPW a ha).2.2.2.1 k).2⟩⟩
  have heq : (fun x : ℂ × F1PhasePt => f1ZAdjoint m (F x.1) (m - (k : ℤ)) x.2.1 x.2.2) =
      fun x => ∑ r ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (k - r + 1),
        ∑ a1 ∈ Finset.range (k - r + 1 - a0),
          ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - a0 - a1]
              (f1IterY ![a0, a1, k - r - a0 - a1]
                (fun z => f1NegMom (fun w => F x.1 (m - (r : ℤ)) w.1 w.2) z)) x.2 := by
    ext x; unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum f1ToDrop f1Piece
    rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
    have hto : (m - (m - (k : ℤ))).toNat = k := by omega
    rw [hto]
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun a0 _ =>
    Finset.analyticOnNhd_fun_sum _ fun a1 _ => analyticOnNhd_const.mul ?_
  exact vJointIterP_analyticOnNhd _ hD hU (vJointIterY_analyticOnNhd _ hD hU (hFneg r))

private theorem vAnalytic_coeff {A : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m A U P) {a : ℂ} (ha : a ∈ A) {q : F1PhasePt} (hq : q ∈ U)
    (d : ℤ) : AnalyticAt ℂ (fun t : ℂ => P t d q.1 q.2) a := by
  by_cases hd : d ≤ m
  · let r : ℕ := (m - d).toNat
    have he : m - (r : ℤ) = d := by dsimp [r]; omega
    have h := (hP.1.2.2.2.2 r).1 (a, q) ⟨ha, hq⟩
    rw [he] at h
    exact AnalyticAt.comp (f := fun t : ℂ => (t, q)) h (analyticAt_id.prod analyticAt_const)
  · have h : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 a] (fun t : ℂ => P t d q.1 q.2) :=
      Filter.eventually_of_mem (hP.1.1.mem_nhds ha) fun t ht =>
        (hP.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq).symm
    exact analyticAt_const.congr h

private theorem vTimeDeriv_family (hCauchy : T_holo_fderiv_cauchy_bound)
    {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D U P) :
    f4FamilyIsAnalytic m D U (fun a d y p => deriv (fun u => P u d y p) a) := by
  have hD := hP.1.1; have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  refine ⟨⟨hD, hU, hUc, ?_, ?_⟩, ?_⟩
  · intro a ha d hd q hq
    have hev : (fun u => P u d q.1 q.2) =ᶠ[𝓝 a] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun u hu => hP.1.2.2.2.1 u hu d hd q hq
    change deriv (fun u => P u d q.1 q.2) a = 0
    rw [hev.deriv_eq, deriv_const]
  · intro r
    refine ⟨?_, ?_⟩
    · have hF := (hP.1.2.2.2.2 r).1
      have hEq : EqOn (fun x : ℂ × F1PhasePt => deriv (fun u => P u (m - r) x.2.1 x.2.2) x.1)
          (fun x : ℂ × F1PhasePt => fderiv ℂ (fun y : ℂ × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2) x (1, 0))
          (D ×ˢ U) := by
        intro x hx
        have hι : HasDerivAt (fun u : ℂ => (u, x.2)) (1, 0) x.1 :=
          (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
        exact ((hF x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hι).deriv
      have hAna : AnalyticOnNhd ℂ
          (fun x : ℂ × F1PhasePt => fderiv ℂ (fun y : ℂ × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2) x (1, 0))
          (D ×ˢ U) :=
        fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hF x hx).fderiv
      exact fun x hx => (hAna x hx).congr
        (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)
    · intro a ha q hq c hc
      change deriv (fun u => P u (m - r) q.1 (c • q.2)) a =
        c ^ (m - r) * deriv (fun u => P u (m - r) q.1 q.2) a
      have hd := ((vAnalytic_coeff hP ha hq (m - r)).differentiableAt.hasDerivAt).const_mul (c ^ (m - r))
      have hev : (fun u => P u (m - r) q.1 (c • q.2)) =ᶠ[𝓝 a]
          fun u => c ^ (m - r) * P u (m - r) q.1 q.2 :=
        Filter.eventually_of_mem (hD.mem_nhds ha) fun u hu => (hP.1.2.2.2.2 r).2 u hu q hq c hc
      exact (hd.congr_of_eventuallyEq hev).deriv
  · intro S K hS hSD hK hKU
    obtain ⟨δ, S', hδ, hS', hS'D, hbuf⟩ := vCompact_complex_buffer hD hS hSD
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S' K hS' hS'D hK hKU
    refine ⟨M / δ, A, div_nonneg hM hδ.le, hA, fun a ha => ⟨div_nonneg hM hδ.le, hA, fun r q hq => ?_⟩⟩
    let f : ℂ → ℂ := fun u => P u (m - r) q.1 q.2
    have hf_ana : AnalyticOnNhd ℂ f D := fun u hu => vAnalytic_coeff hP hu (hKU hq) (m - r)
    have hbd := hCauchy ℂ f a δ (M * A ^ r * (r.factorial : ℝ)) hδ
      (hf_ana.differentiableOn.mono ((Metric.ball_subset_closedBall.trans (hbuf a ha)).trans hS'D))
      (fun z hz => (hG z (hbuf a ha (Metric.ball_subset_closedBall hz))).2.2 r q hq)
    have hder_le : ‖deriv f a‖ ≤ ‖fderiv ℂ f a‖ := by
      have h1 := (hf_ana a (hSD ha)).differentiableAt.hasDerivAt
      have h2 : fderiv ℂ f a 1 = deriv f a := by rw [h1.hasFDerivAt.fderiv]; simp
      simpa [h2] using (fderiv ℂ f a).le_opNorm (1 : ℂ)
    calc
      ‖deriv f a‖ ≤ ‖fderiv ℂ f a‖ := hder_le
      _ ≤ (M * A ^ r * (r.factorial : ℝ)) / δ := hbd
      _ = (M / δ) * A ^ r * (r.factorial : ℝ) := by ring

/-! ### Section 3: Algebraic Helpers for Local Op Maps and Commutators -/

private theorem vMap_sub {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E) (P Q : F1ZSym) :
    f1ZEqOn W (T (f1ZSub P Q)) (f1ZSub (T P) (T Q)) := by
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  intro d q hq
  rw [he, h.2.2.1 P _ d q hq]
  simp only [f1ZSub, f1ZAdd, h.2.2.2.1 (-1) Q d q hq, f1ZSmul, neg_one_mul, sub_eq_add_neg]

private theorem vMap_comm {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E)
    {m n : ℤ} {P Q : F1ZSym} (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn W (T (f1ZComm m n P Q)) (f1ZComm m n (T P) (T Q)) := by
  intro d q hq
  unfold f1ZComm
  rw [vMap_sub h _ _ d q hq]
  simp only [f1ZSub, h.2.2.2.2.2.1 m n P Q hP hQ d q hq, h.2.2.2.2.2.1 n m Q P hQ hP d q hq]

private theorem vCongr_comm (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    (hW : IsOpen W) {m n : ℤ} {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn W P P') (hQ : f1ZEqOn W Q Q') :
    f1ZEqOn W (f1ZComm m n P Q) (f1ZComm m n P' Q') := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hAlg⟩
  have h1 := hAlg.1 W hW m n P P' Q Q' hP hQ
  have h2 := hAlg.1 W hW n m Q Q' P P' hQ hP
  intro d q hq; simp only [f1ZComm, f1ZSub, h1 d q hq, h2 d q hq]

private theorem vComm_add_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {P Q T : F1ZSym}
    (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZComm m n (f1ZAdd P Q) T)
      (f1ZAdd (f1ZComm m n P T) (f1ZComm m n Q T)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hAlg⟩
  rcases hAlg with ⟨_, _, _, _, _, hPlusL, hPlusR, _, _, _⟩
  have hL := hPlusL m n W hP.2.1 P Q T (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ.2.2.2.1 r).1)
  have hR := hPlusR n m W hP.2.1 T P Q (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ.2.2.2.1 r).1)
  intro d q hq
  simp only [f1ZComm, f1ZSub, f1ZAdd, hL d q hq, hR d q hq]; ring

private theorem vComm_sub_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {P Q T : F1ZSym}
    (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZComm m n (f1ZSub P Q) T)
      (f1ZSub (f1ZComm m n P T) (f1ZComm m n Q T)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, hAna, hAlg⟩
  rcases hAlg with ⟨_, _, _, _, _, hPlusL, hPlusR, hMultL, hMultR, _⟩
  have hQ' := hAna.2.2.2.2.1 W m (-1) Q hQ
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  have hL := hPlusL m n W hP.2.1 P _ T (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ'.2.2.2.1 r).1)
  have hR := hPlusR n m W hP.2.1 T P _ (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ'.2.2.2.1 r).1)
  have hL1 := hMultL m n W hP.2.1 (-1) Q T (fun r => (hQ.2.2.2.1 r).1)
  have hR1 := hMultR n m W hP.2.1 (-1) T Q (fun r => (hQ.2.2.2.1 r).1)
  intro d q hq
  simp only [he, f1ZComm, f1ZSub, hL d q hq, hR d q hq, f1ZAdd, hL1 d q hq, hR1 d q hq, f1ZSmul]
  ring

private theorem vRestrict_analytic {m : ℤ} {U W : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hW : IsOpen W) (hWc : f1IsConic W) (hWU : W ⊆ U) :
    f1ZIsAnalytic m W P :=
  ⟨fun d hd q hq => hP.1 d hd q (hWU hq), hW, hWc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hWU, fun q hq => (hP.2.2.2.1 r).2 q (hWU hq)⟩,
    fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hWU)⟩

private theorem vCompose_actual {X Y Z : Set F1PhasePt} {F G F0 G0 : F1ZSym → F1ZSym}
    {E_F E_G : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hF1 : T_f_1_local_model_v1)
    (hF : f1IsLocalOpMap Y Z F E_F) (hG : f1IsLocalOpMap X Y G E_G)
    {m : ℤ}
    (hF0 : ∀ P, f1ZIsAnalytic m Y P → f1ZEqOn Z (F P) (F0 P))
    (hG0 : ∀ P, f1ZIsAnalytic m X P → f1ZEqOn Y (G P) (G0 P))
    {P : F1ZSym} (hP : f1ZIsAnalytic m X P) :
    f1ZEqOn Z (F (G P)) (F0 (G0 P)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, hAnal, _⟩
  rcases hAnal with ⟨_, _, _, _, _, _, _, _, _, hRestr, _⟩
  have hGP := (hG.2.2.2.2.1 m P hP).1
  have hEg := hG0 P hP
  have hP0 := hRestr Y m (G P) (G0 P) hGP hEg
  exact fun d q hq => (hF.1 _ _ hEg d q hq).trans (hF0 (G0 P) hP0 d q hq)

private theorem vCompose_local {V W : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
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

private theorem vCoord_analytic {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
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
        funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [he]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · intro K hK _
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (((continuous_apply i).comp continuous_fst).continuousOn)
    refine ⟨max C 0, 1, le_max_right C 0, one_pos, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hC q hq).trans (le_max_left C 0)
    · have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have hn : (0 - (0 - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]
      positivity

/-! ### Section 4: Clause (1) — Cauchy + Drop-Shift Derivative and Unitary Identity -/

private lemma vSucc_le_two_pow (r : ℕ) : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
  have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
      linarith
  exact_mod_cast hnat r

private theorem clause1 (hF1 : T_f_1_local_model_v1) (hCauchy : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω : Set E) (U : Set F1PhasePt) (P : ℂ → E → F1ZSym)
    (hD : IsOpen D_t) (hΩ : IsOpen Ω)
    (hP : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) U (fun x : ℂ × E => P x.1 x.2))
    (hUnit : ∀ s ∈ D_t, ∀ μ ∈ Ω, f1FirstUnitClass U (P s μ)) :
    let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
    (∀ (S_t : Set ℂ) (S_μ : Set E) (K : Set F1PhasePt) (δ M A : ℝ),
      0 < δ → S_t ⊆ D_t → S_μ ⊆ Ω → K ⊆ U →
      (∀ s ∈ S_t, Metric.closedBall s δ ⊆ D_t) →
      f1DropHasUniformGevrey ({z : ℂ | ∃ s ∈ S_t, z ∈ Metric.closedBall s δ} ×ˢ S_μ) K
        (fun x : ℂ × E => f1ToDrop 0 (P x.1 x.2)) M A →
      f1DropHasUniformGevrey (S_t ×ˢ S_μ) K
        (fun x : ℂ × E => f1ToDrop (-1) (P' x.1 x.2)) (2 * M * A / δ) (2 * A)) ∧
    f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) U (fun x : ℂ × E => P' x.1 x.2) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω, ∀ d : ℤ, ∀ q ∈ U,
      HasDerivAt (fun u => P u μ d q.1 q.2) (P' s μ d q.1 q.2) s) ∧
    ((∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn U (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne) →
      ∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn U
          (f1ZAdd (f1ZProd 0 0 (P' s μ) (f1ZAdjoint 0 (P s μ)))
            (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P' s μ))))
          f1ZZero) := by
  dsimp only
  let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
  have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  have hPslice : ∀ μ ∈ Ω, f4FamilyIsAnalytic 0 D_t U (fun u => P u μ) := fun μ hμ =>
    vFamily_comp (F := fun x : ℂ × E => P x.1 x.2) (g := fun u : ℂ => (u, μ))
      hP hD (fun _ _ => analyticAt_id.prod analyticAt_const) (fun u hu => ⟨hu, hμ⟩)
  have hCauchyDrop : ∀ (S_t : Set ℂ) (S_μ : Set E) (K : Set F1PhasePt) (δ M A : ℝ),
      0 < δ → S_t ⊆ D_t → S_μ ⊆ Ω → K ⊆ U →
      (∀ s ∈ S_t, Metric.closedBall s δ ⊆ D_t) →
      f1DropHasUniformGevrey ({z : ℂ | ∃ s ∈ S_t, z ∈ Metric.closedBall s δ} ×ˢ S_μ) K
        (fun x : ℂ × E => f1ToDrop 0 (P x.1 x.2)) M A →
      f1DropHasUniformGevrey (S_t ×ˢ S_μ) K
        (fun x : ℂ × E => f1ToDrop (-1) (P' x.1 x.2)) (2 * M * A / δ) (2 * A) := by
    intro S_t S_μ K δ M A hδ hSt hSμ hKU hBall hGev
    have hM := hGev.1; have hA := hGev.2.1
    refine ⟨by positivity, by positivity, fun x hx => ⟨by positivity, by positivity, fun r q hq => ?_⟩⟩
    have hsub : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    let f : ℂ → ℂ := fun u => P u x.2 ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 q.2
    have hf_ana : AnalyticOnNhd ℂ f D_t := fun u hu =>
      vAnalytic_coeff (hPslice x.2 (hSμ hx.2)) hu (hKU hq) _
    have hbd := hCauchy ℂ f x.1 δ (M * A ^ (r + 1) * ((r + 1).factorial : ℝ)) hδ
      (hf_ana.differentiableOn.mono (Metric.ball_subset_closedBall.trans (hBall x.1 hx.1)))
      (fun z hz => (hGev.2.2 (z, x.2) ⟨⟨x.1, hx.1, Metric.ball_subset_closedBall hz⟩, hx.2⟩).2.2
        (r + 1) q hq)
    have hder_le : ‖deriv f x.1‖ ≤ ‖fderiv ℂ f x.1‖ := by
      have h1 := (hf_ana x.1 (hSt hx.1)).differentiableAt.hasDerivAt
      have h2 : fderiv ℂ f x.1 1 = deriv f x.1 := by rw [h1.hasFDerivAt.fderiv]; simp
      simpa [h2] using (fderiv ℂ f x.1).le_opNorm (1 : ℂ)
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hpow2 := vSucc_le_two_pow r
    change ‖deriv (fun u => P u x.2 ((-1 : ℤ) - (r : ℤ)) q.1 q.2) x.1‖ ≤ _
    rw [hsub]
    calc
      ‖deriv f x.1‖ ≤ ‖fderiv ℂ f x.1‖ := hder_le
      _ ≤ (M * A ^ (r + 1) * ((r + 1).factorial : ℝ)) / δ := hbd
      _ = (M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ))) / δ := by rw [hfac]
      _ ≤ (M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ))) / δ := by gcongr
      _ = (2 * M * A / δ) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [mul_pow, pow_succ A, pow_succ (2 : ℝ)]; ring
  have hP'_ana : f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) U (fun x : ℂ × E => P' x.1 x.2) := by
    refine ⟨⟨hD.prod hΩ, hU, hUc, ?_, ?_⟩, ?_⟩
    · intro x hx d hd q hq
      by_cases hd0 : d = 0
      · subst hd0
        have hev : (fun u => P u x.2 0 q.1 q.2) =ᶠ[𝓝 x.1] fun _ => (1 : ℂ) :=
          Filter.eventually_of_mem (hD.mem_nhds hx.1) fun u hu => (hUnit u hu x.2 hx.2).2 q hq
        change deriv (fun u => P u x.2 0 q.1 q.2) x.1 = 0
        rw [hev.deriv_eq, deriv_const]
      · have hev : (fun u => P u x.2 d q.1 q.2) =ᶠ[𝓝 x.1] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hD.mem_nhds hx.1) fun u hu =>
            hP.1.2.2.2.1 (u, x.2) ⟨hu, hx.2⟩ d (by omega) q hq
        change deriv (fun u => P u x.2 d q.1 q.2) x.1 = 0
        rw [hev.deriv_eq, deriv_const]
    · intro r
      have hsub : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
      have hF := (hP.1.2.2.2.2 (r + 1)).1
      refine ⟨?_, ?_⟩
      · let F : (ℂ × E) × F1PhasePt → ℂ := fun y => P y.1.1 y.1.2 ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) y.2.1 y.2.2
        have hEq : EqOn (fun y : (ℂ × E) × F1PhasePt => P' y.1.1 y.1.2 ((-1 : ℤ) - (r : ℤ)) y.2.1 y.2.2)
            (fun y : (ℂ × E) × F1PhasePt => fderiv ℂ F y (((1 : ℂ), (0 : E)), (0 : F1PhasePt)))
            ((D_t ×ˢ Ω) ×ˢ U) := by
          intro y hy
          have hι : HasDerivAt (fun u : ℂ => ((u, y.1.2), y.2)) (((1 : ℂ), (0 : E)), (0 : F1PhasePt)) y.1.1 :=
            ((hasDerivAt_id y.1.1).prodMk (hasDerivAt_const y.1.1 y.1.2)).prodMk (hasDerivAt_const y.1.1 y.2)
          have hd := ((hF y hy).differentiableAt.hasFDerivAt.comp_hasDerivAt y.1.1 hι).deriv
          change deriv (fun u => P u y.1.2 ((-1 : ℤ) - (r : ℤ)) y.2.1 y.2.2) y.1.1 = _
          rw [hsub]; exact hd
        have hAna : AnalyticOnNhd ℂ
            (fun y : (ℂ × E) × F1PhasePt => fderiv ℂ F y (((1 : ℂ), (0 : E)), (0 : F1PhasePt)))
            ((D_t ×ˢ Ω) ×ˢ U) :=
          fun y hy => ((ContinuousLinearMap.apply ℂ ℂ (((1 : ℂ), (0 : E)), (0 : F1PhasePt))).analyticAt _).comp
            (hF y hy).fderiv
        exact fun y hy => (hAna y hy).congr
          (Filter.eventually_of_mem (((hD.prod hΩ).prod hU).mem_nhds hy) fun z hz => (hEq hz).symm)
      · intro x hx q hq c hc
        change deriv (fun u => P u x.2 ((-1 : ℤ) - (r : ℤ)) q.1 (c • q.2)) x.1 =
          c ^ ((-1 : ℤ) - (r : ℤ)) * deriv (fun u => P u x.2 ((-1 : ℤ) - (r : ℤ)) q.1 q.2) x.1
        rw [hsub]
        have hd := ((vAnalytic_coeff (hPslice x.2 hx.2) hx.1 hq ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).differentiableAt.hasDerivAt).const_mul
          (c ^ ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)))
        have hev : (fun u => P u x.2 ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 (c • q.2)) =ᶠ[𝓝 x.1]
            fun u => c ^ ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) * P u x.2 ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 q.2 :=
          Filter.eventually_of_mem (hD.mem_nhds hx.1) fun u hu =>
            (hP.1.2.2.2.2 (r + 1)).2 (u, x.2) ⟨hu, hx.2⟩ q hq c hc
        exact (hd.congr_of_eventuallyEq hev).deriv
    · intro S K hS hSsub hK hKU
      let S_t : Set ℂ := Prod.fst '' S
      let S_μ : Set E := Prod.snd '' S
      have hSt : IsCompact S_t := hS.image continuous_fst
      have hSμ : IsCompact S_μ := hS.image continuous_snd
      have hStD : S_t ⊆ D_t := Set.image_subset_iff.mpr fun x hx => (hSsub hx).1
      have hSμΩ : S_μ ⊆ Ω := Set.image_subset_iff.mpr fun x hx => (hSsub hx).2
      obtain ⟨δ, S_t', hδ, hSt', hSt'D, hbuf⟩ := vCompact_complex_buffer hD hSt hStD
      obtain ⟨M, A, hM, hA, hG⟩ := hP.2 (S_t' ×ˢ S_μ) K (hSt'.prod hSμ) (Set.prod_mono hSt'D hSμΩ) hK hKU
      have hThickSub : ({z : ℂ | ∃ s ∈ S_t, z ∈ Metric.closedBall s δ} ×ˢ S_μ) ⊆ S_t' ×ˢ S_μ := by
        intro x hx; rcases hx.1 with ⟨s, hs, hzs⟩; exact ⟨hbuf s hs hzs, hx.2⟩
      have hGevThick : f1DropHasUniformGevrey ({z : ℂ | ∃ s ∈ S_t, z ∈ Metric.closedBall s δ} ×ˢ S_μ) K
          (fun x : ℂ × E => f1ToDrop 0 (P x.1 x.2)) M A :=
        ⟨hM, hA, fun x hx => hG x (hThickSub hx)⟩
      have hOut := hCauchyDrop S_t S_μ K δ M A hδ hStD hSμΩ hKU
        (fun s hs => (hbuf s hs).trans hSt'D) hGevThick
      exact ⟨2 * M * A / δ, 2 * A, hOut.1, hOut.2.1,
        fun x hx => hOut.2.2 x ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩
  have hHasDeriv : ∀ s ∈ D_t, ∀ μ ∈ Ω, ∀ d : ℤ, ∀ q ∈ U,
      HasDerivAt (fun u => P u μ d q.1 q.2) (P' s μ d q.1 q.2) s := fun s hs μ hμ d q hq =>
    (vAnalytic_coeff (hPslice μ hμ) hs hq d).differentiableAt.hasDerivAt
  refine ⟨hCauchyDrop, hP'_ana, hHasDeriv, ?_⟩
  intro hUnitary s hs μ hμ d q hq
  by_cases hd : d ≤ 0
  · have hP_s := hPslice μ hμ
    have hP_adj_FA := vFamily_formal_adjoint hF1 hP_s
    have hdP : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ U, HasDerivAt (fun u => P u μ e z.1 z.2) (P' s μ e z.1 z.2) s :=
      fun e _ z hz => hHasDeriv s hs μ hμ e z hz
    have hdAdj := vHasDerivAt_ZAdjoint hs hP_s.1 hdP
    have hdProd := vHasDerivAt_ZProd hs hP_s.1 hP_adj_FA hdP hdAdj d hd q hq
    have hConst : (fun u => f1ZProd 0 0 (P u μ) (f1ZAdjoint 0 (P u μ)) d q.1 q.2) =ᶠ[𝓝 s]
        fun _ => f1ZOne d q.1 q.2 :=
      Filter.eventually_of_mem (hD.mem_nhds hs) fun u hu => hUnitary u hu μ hμ d q hq
    have hd0 : HasDerivAt (fun u => f1ZProd 0 0 (P u μ) (f1ZAdjoint 0 (P u μ)) d q.1 q.2) 0 s :=
      (hasDerivAt_const s (f1ZOne d q.1 q.2)).congr_of_eventuallyEq hConst
    exact hdProd.unique hd0
  · have hgt : 0 < d := lt_of_not_ge hd
    have h1 : f1ZProd 0 0 (P' s μ) (f1ZAdjoint 0 (P s μ)) d q.1 q.2 = 0 := by
      unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
    have h2 : f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P' s μ)) d q.1 q.2 = 0 := by
      unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
    change f1ZProd 0 0 (P' s μ) (f1ZAdjoint 0 (P s μ)) d q.1 q.2 +
      f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P' s μ)) d q.1 q.2 = 0
    rw [h1, h2, add_zero]

/-! ### Section 5: Clause (2) — Actual Moving-Edge Generator `B_φ = P' P^* + Ad(P) A^k` -/

private theorem clause2 (hH2 : T_h_2_local_contact_quantization_v1)
    (hF1 : T_f_1_local_model_v1) (hCauchy : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω : Set E) (Urev Uinv : Set F1PhasePt)
    (k φ : ℂ → E → F1ZSym → F1ZSym)
    (E_cl : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (Ak P : ℂ → E → F1ZSym)
    (hD : IsOpen D_t) (hΩ : IsOpen Ω)
    (_hUrev : IsOpen Urev) (_hUrevc : f1IsConic Urev) (_hUrevs : Urev ⊆ f1ConicSector)
    (hUinv : IsOpen Uinv) (hUinvc : f1IsConic Uinv) (hUinvs : Uinv ⊆ f1ConicSector)
    (hk_loc : ∀ s ∈ D_t, ∀ μ ∈ Ω, f1IsLocalOpMap Urev Uinv (k s μ) (E_cl s μ))
    (hk_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => k x.1 x.2 (Q x)))
    (hAk_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Ak x.1 x.2))
    (hAk_skew : ∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn Uinv (f1ZAdjoint 1 (Ak s μ)) (f1ZSmul (-1) (Ak s μ)))
    (hk_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
        HasDerivAt (fun u => k u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (Ak s μ) (k s μ (Q s)) d q.1 q.2 + k s μ (Q' s) d q.1 q.2) s)
    (hP_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P x.1 x.2))
    (hPadj_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)))
    (hP_spec : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass Uinv (P s μ) ∧
      f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P s μ)) (P s μ)) f1ZOne ∧
      f1ZEqOn Uinv (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne ∧
      ∀ m A, f1ZIsAnalytic m Urev A →
        f1ZEqOn Uinv (φ s μ A)
          (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ A)) (f1ZAdjoint 0 (P s μ)))) :
    let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
    let Bφ : ℂ → E → F1ZSym := fun s μ =>
      h2GivenCompGenerator (P s μ) (f1ZAdjoint 0 (P s μ)) (P' s μ) (Ak s μ)
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Bφ x.1 x.2) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1ZEqOn Uinv (f1ZAdjoint 1 (Bφ s μ)) (f1ZSmul (-1) (Bφ s μ)) ∧
      ∀ q ∈ Uinv, f1Principal 1 (Bφ s μ) q = f1Principal 1 (Ak s μ) q) ∧
    (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => φ x.1 x.2 (Q x))) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) ∧
      ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
        HasDerivAt (fun u => φ u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2) s) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m Urev Q →
      f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ Q) ∧
      ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
        HasDerivAt (fun u => φ u μ Q d q.1 q.2)
          (f1ZComm 1 m (Bφ s μ) (φ s μ Q) d q.1 q.2) s) := by
  dsimp only
  let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
  let Bφ : ℂ → E → F1ZSym := fun s μ =>
    h2GivenCompGenerator (P s μ) (f1ZAdjoint 0 (P s μ)) (P' s μ) (Ak s μ)
  obtain ⟨_, hP'_fam, hP_deriv, hP_unit_deriv⟩ :=
    clause1 hF1 hCauchy E D_t Ω Uinv P hD hΩ hP_fam (fun s hs μ hμ => (hP_spec s hs μ hμ).1)
  have hP_unit_id := hP_unit_deriv (fun s hs μ hμ => (hP_spec s hs μ hμ).2.2.1)
  have hH2_4b := hH2.2.2.2.2.2.2.2.2.1
  have hPt4b : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      let Pinv := f1ZAdjoint 0 (P s μ)
      let term1 := f1ZProd 0 0 (P' s μ) Pinv
      let term2 := f1ZProd 1 0 (f1ZProd 0 1 (P s μ) (Ak s μ)) Pinv
      f1ZIsAnalytic (-1) Uinv term1 ∧
      f1ZEqOn Uinv (f1ZAdjoint (-1) term1) (f1ZSmul (-1) term1) ∧
      f1ZIsAnalytic 1 Uinv term2 ∧
      f1ZEqOn Uinv (f1ZAdjoint 1 term2) (f1ZSmul (-1) term2) ∧
      f1ZIsAnalytic 1 Uinv (Bφ s μ) ∧
      f1ZEqOn Uinv (f1ZAdjoint 1 (Bφ s μ)) (f1ZSmul (-1) (Bφ s μ)) ∧
      (∀ q ∈ Uinv, f1Principal 1 (Bφ s μ) q = f1Principal 1 (Ak s μ) q) ∧
      ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m Uinv Q →
        let R := f1ZProd m 0 (f1ZProd 0 m (P s μ) Q) Pinv
        f1ZEqOn Uinv
          (f1ZAdd
            (f1ZAdd (f1ZProd m 0 (f1ZProd 0 m (P' s μ) Q) Pinv)
              (f1ZProd m 0 (f1ZProd 0 m (P s μ) (f1ZComm 1 m (Ak s μ) Q)) Pinv))
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) Q) (f1ZAdjoint 0 (P' s μ))))
          (f1ZComm 1 m (Bφ s μ) R) := by
    intro s hs μ hμ
    exact hH2_4b Uinv (P s μ) (P' s μ) (Ak s μ) hUinv hUinvc hUinvs
      (vFamily_eval₂ hP_fam hs hμ) (hP_spec s hs μ hμ).1
      (hP_spec s hs μ hμ).2.1 (hP_spec s hs μ hμ).2.2.1
      (vFamily_eval₂ hP'_fam hs hμ) (hP_unit_id s hs μ hμ)
      (vFamily_eval₂ hAk_fam hs hμ) (hAk_skew s hs μ hμ)
  have hBφ_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Bφ x.1 x.2) := by
    have hP'_0 : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P' x.1 x.2) :=
      vFamily_shift_up (by omega : (-1 : ℤ) ≤ 0) hP'_fam
    have hT1_0 : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv
        (fun x : ℂ × E => f1ZProd 0 0 (P' x.1 x.2) (f1ZAdjoint 0 (P x.1 x.2))) := by
      have h := vFamily_prod hF1 hP'_0 hPadj_fam; simpa only [add_zero] using h
    have hT1_1 : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv
        (fun x : ℂ × E => f1ZProd 0 0 (P' x.1 x.2) (f1ZAdjoint 0 (P x.1 x.2))) :=
      vFamily_shift_up (by omega : (0 : ℤ) ≤ 1) hT1_0
    have hPAk : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv
        (fun x : ℂ × E => f1ZProd 0 1 (P x.1 x.2) (Ak x.1 x.2)) := by
      have h := vFamily_prod hF1 hP_fam hAk_fam; simpa only [zero_add] using h
    have hT2_1 : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv
        (fun x : ℂ × E => f1ZProd 1 0 (f1ZProd 0 1 (P x.1 x.2) (Ak x.1 x.2)) (f1ZAdjoint 0 (P x.1 x.2))) := by
      have h := vFamily_prod hF1 hPAk hPadj_fam; simpa only [add_zero] using h
    exact vFamily_add hT1_1 hT2_1
  have hφ_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => φ x.1 x.2 (Q x)) := by
    intro m Q hQ
    have hkQ := hk_fam m Q hQ
    have hPkQ : f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv
        (fun x => f1ZProd 0 m (P x.1 x.2) (k x.1 x.2 (Q x))) := by
      have h := vFamily_prod hF1 hP_fam hkQ; simpa only [zero_add] using h
    have hAd : f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv
        (fun x => f1ZProd m 0 (f1ZProd 0 m (P x.1 x.2) (k x.1 x.2 (Q x))) (f1ZAdjoint 0 (P x.1 x.2))) := by
      have h := vFamily_prod hF1 hPkQ hPadj_fam; simpa only [add_zero] using h
    exact vFamily_congr hAd fun x hx =>
      fun d q hq => ((hP_spec x.1 hx.1 x.2 hx.2).2.2.2 m (Q x) (vFamily_eval hQ hx) d q hq).symm
  have hφ_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) ∧
      ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
        HasDerivAt (fun u => φ u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2) s := by
    intro μ hμ m Q hQ
    dsimp only
    let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
    have hQ'_fam : f4FamilyIsAnalytic m D_t Urev Q' := vTimeDeriv_family hCauchy hQ
    have hQ_ext : f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev (fun x : ℂ × E => Q x.1) :=
      vFamily_comp (g := Prod.fst) hQ (hD.prod hΩ)
        (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x) (fun _ hx => hx.1)
    have hφQ_ext := hφ_fam m (fun x : ℂ × E => Q x.1) hQ_ext
    have hφQ_fam : f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) :=
      vFamily_comp (g := fun s : ℂ => (s, μ)) hφQ_ext hD
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
    refine ⟨hφQ_fam, ?_⟩
    have hkQ_ext := hk_fam m (fun x : ℂ × E => Q x.1) hQ_ext
    have hkQ_fam : f4FamilyIsAnalytic m D_t Uinv (fun s => k s μ (Q s)) :=
      vFamily_comp (g := fun s : ℂ => (s, μ)) hkQ_ext hD
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
    have hP_s : f4FamilyIsAnalytic 0 D_t Uinv (fun s => P s μ) :=
      vFamily_comp (F := fun x : ℂ × E => P x.1 x.2) (g := fun s : ℂ => (s, μ)) hP_fam hD
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
    have hPadj_s : f4FamilyIsAnalytic 0 D_t Uinv (fun s => f1ZAdjoint 0 (P s μ)) :=
      vFamily_comp (F := fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)) (g := fun s : ℂ => (s, μ)) hPadj_fam hD
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
    have hPkQ_s : f4FamilyIsAnalytic m D_t Uinv (fun s => f1ZProd 0 m (P s μ) (k s μ (Q s))) := by
      have h := vFamily_prod hF1 hP_s hkQ_fam; simpa only [zero_add] using h
    intro s hs q hq d
    by_cases hdm : d ≤ m
    · let K' : F1ZSym := f1ZAdd (f1ZComm 1 m (Ak s μ) (k s μ (Q s))) (k s μ (Q' s))
      have hdP : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ Uinv, HasDerivAt (fun u => P u μ e z.1 z.2) (P' s μ e z.1 z.2) s :=
        fun e _ z hz => hP_deriv s hs μ hμ e z hz
      have hdK : ∀ e : ℤ, e ≤ m → ∀ z ∈ Uinv, HasDerivAt (fun u => k u μ (Q u) e z.1 z.2) (K' e z.1 z.2) s :=
        fun e _ z hz => hk_leib μ hμ m Q hQ s hs z hz e
      have hdPK : ∀ e : ℤ, e ≤ m → ∀ z ∈ Uinv,
          HasDerivAt (fun u => f1ZProd 0 m (P u μ) (k u μ (Q u)) e z.1 z.2)
            (f1ZAdd (f1ZProd 0 m (P' s μ) (k s μ (Q s))) (f1ZProd 0 m (P s μ) K') e z.1 z.2) s := by
        intro e he z hz
        exact vHasDerivAt_ZProd hs hP_s.1 hkQ_fam.1 hdP hdK e (by omega) z hz
      have hdPadj := vHasDerivAt_ZAdjoint hs hP_s.1 hdP
      have hdAll := vHasDerivAt_ZProd hs hPkQ_s.1 hPadj_s.1 hdPK hdPadj d (by omega) q hq
      have hev : (fun u => φ u μ (Q u) d q.1 q.2) =ᶠ[𝓝 s]
          fun u => f1ZProd m 0 (f1ZProd 0 m (P u μ) (k u μ (Q u))) (f1ZAdjoint 0 (P u μ)) d q.1 q.2 :=
        Filter.eventually_of_mem (hD.mem_nhds hs) fun u hu =>
          (hP_spec u hu μ hμ).2.2.2 m (Q u) (vFamily_eval hQ hu) d q hq
      have hdφ := hdAll.congr_of_eventuallyEq hev
      -- Rewrite the derivative using `T_h_2` (4b) and bilinearity of `f1ZProd`
      have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
      have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
      have hP_a := vFamily_eval₂ hP_fam hs hμ
      have hP'_0 := hZA.2.2.1 Uinv (-1) 0 (by omega) _ (vFamily_eval₂ (F := P') hP'_fam hs hμ)
      have hAk_a := vFamily_eval₂ hAk_fam hs hμ
      have hkQ_a := vFamily_eval hkQ_fam hs
      have hkQ'_a := ((hk_loc s hs μ hμ).2.2.2.2.1 m (Q' s) (vFamily_eval hQ'_fam hs)).1
      have hComm_a : f1ZIsAnalytic m Uinv (f1ZComm 1 m (Ak s μ) (k s μ (Q s))) := by
        have h := hZA.2.2.2.2.2.2.2.2.2.2 Uinv 1 m _ _ hAk_a hkQ_a
        simpa only [show (1 : ℤ) + m - 1 = m by omega] using h
      have hP'K_a : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P' s μ) (k s μ (Q s))) := by
        have h := hZA.2.2.2.2.2.2.2.1 Uinv 0 m _ _ hP'_0 hkQ_a; simpa only [zero_add] using h
      have hPK'_a : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P s μ) K') := by
        have h := hZA.2.2.2.2.2.2.2.1 Uinv 0 m _ _ hP_a (hZA.2.2.2.1 Uinv m _ _ hComm_a hkQ'_a)
        simpa only [zero_add] using h
      have hPComm_a : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P s μ) (f1ZComm 1 m (Ak s μ) (k s μ (Q s)))) := by
        have h := hZA.2.2.2.2.2.2.2.1 Uinv 0 m _ _ hP_a hComm_a; simpa only [zero_add] using h
      have hPkQ'_a : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P s μ) (k s μ (Q' s))) := by
        have h := hZA.2.2.2.2.2.2.2.1 Uinv 0 m _ _ hP_a hkQ'_a; simpa only [zero_add] using h
      have hDist1 : f1ZEqOn Uinv (f1ZProd 0 m (P s μ) K')
          (f1ZAdd (f1ZProd 0 m (P s μ) (f1ZComm 1 m (Ak s μ) (k s μ (Q s))))
            (f1ZProd 0 m (P s μ) (k s μ (Q' s)))) :=
        hZP.2.2.2.2.2.2.1 0 m Uinv hUinv (P s μ) _ _ (fun r => (hComm_a.2.2.2.1 r).1)
          (fun r => (hkQ'_a.2.2.2.1 r).1)
      have hDist2 := hZP.2.2.2.2.2.1 m 0 Uinv hUinv
        (f1ZProd 0 m (P' s μ) (k s μ (Q s))) (f1ZProd 0 m (P s μ) K') (f1ZAdjoint 0 (P s μ))
        (fun r => (hP'K_a.2.2.2.1 r).1) (fun r => (hPK'_a.2.2.2.1 r).1) d q hq
      have hDist3 := hZP.1 Uinv hUinv m 0 _ _ (f1ZAdjoint 0 (P s μ)) (f1ZAdjoint 0 (P s μ))
        hDist1 (fun _ _ _ => rfl) d q hq
      have hDist4 := hZP.2.2.2.2.2.1 m 0 Uinv hUinv
        (f1ZProd 0 m (P s μ) (f1ZComm 1 m (Ak s μ) (k s μ (Q s))))
        (f1ZProd 0 m (P s μ) (k s μ (Q' s))) (f1ZAdjoint 0 (P s μ))
        (fun r => (hPComm_a.2.2.2.1 r).1) (fun r => (hPkQ'_a.2.2.2.1 r).1) d q hq
      have h4bEq : f1ZAdd
            (f1ZAdd (f1ZProd m 0 (f1ZProd 0 m (P' s μ) (k s μ (Q s))) (f1ZAdjoint 0 (P s μ)))
              (f1ZProd m 0 (f1ZProd 0 m (P s μ) (f1ZComm 1 m (Ak s μ) (k s μ (Q s)))) (f1ZAdjoint 0 (P s μ))))
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ (Q s))) (f1ZAdjoint 0 (P' s μ))) d q.1 q.2 =
          f1ZComm 1 m (Bφ s μ)
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ (Q s))) (f1ZAdjoint 0 (P s μ))) d q.1 q.2 :=
        (hPt4b s hs μ hμ).2.2.2.2.2.2.2 m (k s μ (Q s)) hkQ_a d q hq
      have hφEq := (hP_spec s hs μ hμ).2.2.2 m (Q s) (vFamily_eval hQ hs)
      have hφ'Eq := (hP_spec s hs μ hμ).2.2.2 m (Q' s) (vFamily_eval hQ'_fam hs) d q hq
      have hCommCongr : f1ZComm 1 m (Bφ s μ)
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ (Q s))) (f1ZAdjoint 0 (P s μ))) d q.1 q.2 =
          f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 :=
        vCongr_comm hF1 hUinv (fun _ _ _ => rfl) (fun e z hz => (hφEq e z hz).symm) d q hq
      have hValEq : f1ZProd m 0
            (f1ZAdd (f1ZProd 0 m (P' s μ) (k s μ (Q s))) (f1ZProd 0 m (P s μ) K'))
            (f1ZAdjoint 0 (P s μ)) d q.1 q.2 +
          f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ (Q s))) (f1ZAdjoint 0 (P' s μ)) d q.1 q.2 =
          f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2 := by
        rw [hDist2]; change _ + _ + _ = _
        rw [hDist3, hDist4]; change _ + (_ + _) + _ = _
        rw [hφ'Eq, ← hCommCongr, ← h4bEq]; unfold f1ZAdd; ring
      rwa [hValEq] at hdφ
    · have hgt : m < d := lt_of_not_ge hdm
      have hLHS : (fun u => φ u μ (Q u) d q.1 q.2) =ᶠ[𝓝 s] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hD.mem_nhds hs) fun u hu => hφQ_fam.1.2.2.2.1 u hu d hgt q hq
      have hC0 : f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 = 0 :=
        (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 Uinv 1 m (Bφ s μ) (φ s μ (Q s))).1 d (by omega) q hq
      have hφ'0 : φ s μ (Q' s) d q.1 q.2 = 0 := by
        have h := (hP_spec s hs μ hμ).2.2.2 m (Q' s) (vFamily_eval hQ'_fam hs) d q hq
        rw [h]; unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
      rw [hC0, hφ'0, add_zero]
      exact (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hLHS
  refine ⟨hBφ_fam, fun s hs μ hμ => ⟨(hPt4b s hs μ hμ).2.2.2.2.2.1, (hPt4b s hs μ hμ).2.2.2.2.2.2.1⟩,
    hφ_fam, hφ_leib, ?_⟩
  intro μ hμ m Q hQ
  have hQconst : f4FamilyIsAnalytic m D_t Urev (fun _ => Q) := vFamily_const hD hQ
  obtain ⟨hFam, hDer⟩ := hφ_leib μ hμ m (fun _ => Q) hQconst
  refine ⟨hFam, fun s hs q hq d => ?_⟩
  have h0 : f1ZEqOn Urev (fun d y p => deriv (fun _ : ℂ => Q d y p) s) f1ZZero := fun e z _ => by
    simp [f1ZZero]
  have hk0 : f1ZEqOn Uinv (k s μ (fun d y p => deriv (fun _ : ℂ => Q d y p) s)) f1ZZero := by
    have h1 := (hk_loc s hs μ hμ).1 _ _ h0
    have h2 : f1ZEqOn Uinv (k s μ f1ZZero) f1ZZero := by
      have hz : f1ZZero = f1ZSmul 0 f1ZOne := by funext e y p; simp [f1ZZero, f1ZSmul]
      intro e z hz'
      rw [hz, (hk_loc s hs μ hμ).2.2.2.1 0 f1ZOne e z hz']; simp [f1ZSmul]
    exact fun e z hz' => (h1 e z hz').trans (h2 e z hz')
  have hφ0 : φ s μ (fun d y p => deriv (fun _ : ℂ => Q d y p) s) d q.1 q.2 = 0 := by
    have hZero_a : f1ZIsAnalytic m Urev (fun d y p => deriv (fun _ : ℂ => Q d y p) s) :=
      vFamily_eval (vTimeDeriv_family hCauchy hQconst) hs
    rw [(hP_spec s hs μ hμ).2.2.2 m _ hZero_a d q hq]
    have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
    have hInner0 : f1ZEqOn Uinv (f1ZProd 0 m (P s μ) (k s μ (fun d y p => deriv (fun _ : ℂ => Q d y p) s))) f1ZZero := by
      have h1 := hZP.1 Uinv hUinv 0 m (P s μ) (P s μ) _ f1ZZero (fun _ _ _ => rfl) hk0
      have h2 : f1ZEqOn Uinv (f1ZProd 0 m (P s μ) f1ZZero) f1ZZero := by
        have hz : f1ZZero = f1ZSmul 0 f1ZZero := by funext e y p; simp [f1ZZero, f1ZSmul]
        intro e z hz'
        rw [hz, hZP.2.2.2.2.2.2.2.2.1 0 m Uinv hUinv 0 (P s μ) f1ZZero
          (fun _ => analyticOnNhd_const) e z hz']; simp [f1ZSmul, f1ZZero]
      exact fun e z hz' => (h1 e z hz').trans (h2 e z hz')
    have hOuter0 := hZP.1 Uinv hUinv m 0 _ f1ZZero (f1ZAdjoint 0 (P s μ)) (f1ZAdjoint 0 (P s μ))
      hInner0 (fun _ _ _ => rfl) d q hq
    rw [hOuter0]
    have hz : f1ZZero = f1ZSmul 0 f1ZZero := by funext e y p; simp [f1ZZero, f1ZSmul]
    rw [hz, hZP.2.2.2.2.2.2.2.1 m 0 Uinv hUinv 0 f1ZZero (f1ZAdjoint 0 (P s μ))
      (fun _ => analyticOnNhd_const) d q hq]; simp [f1ZSmul]
  have hd := hDer s hs q hq d
  rwa [hφ0, add_zero] at hd

/-! ### Section 6: Clause (3) — Sheaf-Local Moving-Edge Instantiation via `T_f_8` Clause (7) -/

private theorem clause3 (hH2 : T_h_2_local_contact_quantization_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_v1) (hCauchy : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω : Set E) (Usrc Utgt Urev Uinv : Set F1PhasePt)
    (Φ_cl Ψ_cl : ℂ → E → F1PhasePt → F1PhasePt)
    (k kInv φ : ℂ → E → F1ZSym → F1ZSym)
    (Ak : ℂ → E → F1ZSym)
    (hD : IsOpen D_t) (hΩ : IsOpen Ω)
    (_hUsrc : IsOpen Usrc) (_hUsrcc : f1IsConic Usrc) (hUsrcs : Usrc ⊆ f1ConicSector)
    (hUtgt : IsOpen Utgt) (hUtgtc : f1IsConic Utgt) (hUtgts : Utgt ⊆ f1ConicSector)
    (hUrev : IsOpen Urev) (hUrevc : f1IsConic Urev) (hUrevSub : Urev ⊆ Usrc)
    (hUinv : IsOpen Uinv) (hUinvc : f1IsConic Uinv) (hUinvSub : Uinv ⊆ Utgt)
    (hCl : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      ContinuousOn (Φ_cl s μ) Utgt ∧
      (∀ q ∈ Utgt, ∀ c : ℂ, c ≠ 0 →
        Φ_cl s μ (q.1, c • q.2) = ((Φ_cl s μ q).1, c • (Φ_cl s μ q).2)) ∧
      MapsTo (Φ_cl s μ) Utgt Urev ∧
      MapsTo (Ψ_cl s μ) Urev Utgt ∧
      LeftInvOn (Φ_cl s μ) (Ψ_cl s μ) Urev)
    (hMaps : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap Urev Uinv (k s μ) (fun f q => f (Φ_cl s μ q)) ∧
      f1IsSheafLocalOpMap Utgt Urev (kInv s μ) (Ψ_cl s μ) ∧
      f1IsSheafLocalOpMap Usrc Utgt (φ s μ) (Φ_cl s μ) ∧
      ∀ m B, f1ZIsAnalytic m Utgt B → f1ZEqOn Uinv (k s μ (kInv s μ B)) B)
    (hk_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => k x.1 x.2 (Q x)))
    (hkInv_fam : ∀ (m : ℤ) (B : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Utgt B →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev (fun x => kInv x.1 x.2 (B x)))
    (hφCoord : ∀ i : Fin 3,
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Utgt (fun x : ℂ × E => φ x.1 x.2 (f1ZCoordY i)))
    (hAk_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Ak x.1 x.2))
    (hAk_skew : ∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn Uinv (f1ZAdjoint 1 (Ak s μ)) (f1ZSmul (-1) (Ak s μ)))
    (hk_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
        HasDerivAt (fun u => k u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (Ak s μ) (k s μ (Q s)) d q.1 q.2 + k s μ (Q' s) d q.1 q.2) s) :
    ∃ P : ℂ → E → F1ZSym,
      let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
      let Bφ : ℂ → E → F1ZSym := fun s μ =>
        h2GivenCompGenerator (P s μ) (f1ZAdjoint 0 (P s μ)) (P' s μ) (Ak s μ)
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)) ∧
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1FirstUnitClass Uinv (P s μ) ∧
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P s μ)) (P s μ)) f1ZOne ∧
        f1ZEqOn Uinv (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne ∧
        ∀ m A, f1ZIsAnalytic m Urev A →
          f1ZEqOn Uinv (φ s μ A)
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ A)) (f1ZAdjoint 0 (P s μ)))) ∧
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Bφ x.1 x.2) ∧
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn Uinv (f1ZAdjoint 1 (Bφ s μ)) (f1ZSmul (-1) (Bφ s μ)) ∧
        ∀ q ∈ Uinv, f1Principal 1 (Bφ s μ) q = f1Principal 1 (Ak s μ) q) ∧
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => φ x.1 x.2 (Q x))) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) ∧
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => φ u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2) s) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m Urev Q →
        f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ Q) ∧
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => φ u μ Q d q.1 q.2)
            (f1ZComm 1 m (Bφ s μ) (φ s μ Q) d q.1 q.2) s) := by
  let χ : ℂ × E → F1ZSym → F1ZSym := fun x A => kInv x.1 x.2 (φ x.1 x.2 A)
  have hχ_loc : ∀ x ∈ D_t ×ˢ Ω, ∀ V : Set F1PhasePt, V ⊆ Urev → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (χ x) id := by
    intro x hx V hVsub hVo hVc
    obtain ⟨hΦcont, hΦscale, _, hΨmap, hLeftInv⟩ := hCl x.1 hx.1 x.2 hx.2
    obtain ⟨_, hkInvS, hφS, _⟩ := hMaps x.1 hx.1 x.2 hx.2
    let W' : Set F1PhasePt := Utgt ∩ Φ_cl x.1 x.2 ⁻¹' V
    have hW'o : IsOpen W' := hΦcont.isOpen_inter_preimage hUtgt hVo
    have hW'c : f1IsConic W' := fun q hq c hc =>
      ⟨hUtgtc q hq.1 c hc, by
        change Φ_cl x.1 x.2 (q.1, c • q.2) ∈ V
        rw [hΦscale q hq.1 c hc]; exact hVc _ hq.2 c hc⟩
    have hMapsΨ : MapsTo (Ψ_cl x.1 x.2) V W' := fun q hq =>
      ⟨hΨmap (hVsub hq), by change Φ_cl x.1 x.2 (Ψ_cl x.1 x.2 q) ∈ V; rwa [hLeftInv (hVsub hq)]⟩
    exact vCompose_local hMapsΨ (fun q hq => hLeftInv (hVsub hq))
      (hφS V W' hVo hVc (hVsub.trans hUrevSub) hW'o hW'c inter_subset_left (fun _ h => h.2))
      (hkInvS W' V hW'o hW'c inter_subset_left hVo hVc hVsub hMapsΨ)
  have hχ_coord : ∀ i : Fin 3, f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Urev (fun x => f4CoordDiff χ x i) := by
    intro i
    exact vFamily_sub (hkInv_fam 0 _ (hφCoord i))
      (vFamily_const (hD.prod hΩ) (vCoord_analytic hUrev hUrevc i))
  obtain ⟨hQ_fam, hQadj_fam, hQ_spec, _, _⟩ :=
    hF8.2.2.2.2.2.2 (ℂ × E) (D_t ×ˢ Ω) Urev χ (hD.prod hΩ) hUrev hUrevc (hUrevSub.trans hUsrcs)
      hχ_loc hχ_coord
  let Q : ℂ × E → F1ZSym := fun x => f1EulerInnerUnit (f4CoordDiff χ x)
  let P : ℂ → E → F1ZSym := fun s μ => k s μ (Q (s, μ))
  have hP_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P x.1 x.2) :=
    hk_fam 0 Q hQ_fam
  have hPadj_eq : ∀ x ∈ D_t ×ˢ Ω,
      f1ZEqOn Uinv (f1ZAdjoint 0 (P x.1 x.2)) (k x.1 x.2 (f1ZAdjoint 0 (Q x))) := fun x hx =>
    fun d q hq => ((hMaps x.1 hx.1 x.2 hx.2).1.2.2.2.2.2.2 0 (Q x) (vFamily_eval hQ_fam hx) d q hq).symm
  have hPadj_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)) :=
    vFamily_congr (hk_fam 0 (fun x => f1ZAdjoint 0 (Q x)) hQadj_fam)
      (fun x hx d q hq => (hPadj_eq x hx d q hq).symm)
  have hP_spec : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass Uinv (P s μ) ∧
      f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P s μ)) (P s μ)) f1ZOne ∧
      f1ZEqOn Uinv (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne ∧
      ∀ m A, f1ZIsAnalytic m Urev A →
        f1ZEqOn Uinv (φ s μ A)
          (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ A)) (f1ZAdjoint 0 (P s μ))) := by
    intro s hs μ hμ
    have hx : (s, μ) ∈ D_t ×ˢ Ω := ⟨hs, hμ⟩
    obtain ⟨hkL, _, hφS, hkkInv⟩ := hMaps s hs μ hμ
    obtain ⟨_, _, hΦmap, _, _⟩ := hCl s hs μ hμ
    obtain ⟨hQ1, hQstarQ, hQQstar, _, hQad, _⟩ := hQ_spec (s, μ) hx
    have hQa := vFamily_eval hQ_fam hx
    have hQadja := vFamily_eval hQadj_fam hx
    have hPa := vFamily_eval hP_fam hx
    have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨⟨hPa.1, fun q hq => ?_⟩, ?_, ?_, ?_⟩
    · have hpr := (hkL.2.2.2.2.1 0 (Q (s, μ)) hQa).2 q hq
      exact hpr.trans (hQ1.2 (Φ_cl s μ q) (hΦmap (hUinvSub hq)))
    · intro d q hq
      rw [hZP.1 Uinv hUinv 0 0 _ _ _ _ (hPadj_eq (s, μ) hx) (fun _ _ _ => rfl) d q hq,
        ← hkL.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 (Q (s, μ))) (Q (s, μ)) hQadja hQa d q hq,
        hkL.1 _ _ hQstarQ d q hq, hkL.2.1 d q hq]
    · intro d q hq
      rw [hZP.1 Uinv hUinv 0 0 _ _ _ _ (fun _ _ _ => rfl) (hPadj_eq (s, μ) hx) d q hq,
        ← hkL.2.2.2.2.2.1 0 0 (Q (s, μ)) (f1ZAdjoint 0 (Q (s, μ))) hQa hQadja d q hq,
        hkL.1 _ _ hQQstar d q hq, hkL.2.1 d q hq]
    · intro m A hA
      have hφL := hφS Urev Utgt hUrev hUrevc hUrevSub hUtgt hUtgtc Subset.rfl hΦmap
      have hφA : f1ZIsAnalytic m Utgt (φ s μ A) := (hφL.2.2.2.2.1 m A hA).1
      have hQA_a : f1ZIsAnalytic m Urev (f1ZProd 0 m (Q (s, μ)) A) := by
        have h := (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 Urev 0 m _ _ hQa hA
        simpa only [zero_add] using h
      intro d q hq
      rw [← hkkInv m (φ s μ A) hφA d q hq,
        hkL.1 _ _ (hQad m A hA) d q hq,
        hkL.2.2.2.2.2.1 m 0 _ _ hQA_a hQadja d q hq,
        hZP.1 Uinv hUinv m 0 _ _ _ _
          (hkL.2.2.2.2.2.1 0 m (Q (s, μ)) A hQa hA)
          (fun e z hz => (hPadj_eq (s, μ) hx e z hz).symm) d q hq]
  obtain ⟨hBφ_fam, hBφ_pt, hφ_fam, hφ_leib, hφ_fixed⟩ :=
    clause2 hH2 hF1 hCauchy E D_t Ω Urev Uinv k φ (fun s μ f q => f (Φ_cl s μ q)) Ak P
      hD hΩ hUrev hUrevc (hUrevSub.trans hUsrcs) hUinv hUinvc (hUinvSub.trans hUtgts)
      (fun s hs μ hμ => (hMaps s hs μ hμ).1) hk_fam hAk_fam hAk_skew hk_leib
      hP_fam hPadj_fam hP_spec
  exact ⟨P, hP_fam, hPadj_fam, hP_spec, hBφ_fam, hBφ_pt, hφ_fam, hφ_leib, hφ_fixed⟩

/-! ### Section 7: Clause (4) — Variable-Edge Flattened Commutator Equation -/

private theorem vRestrict_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T Big X Y : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S)
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYT : Y ⊆ T)
    (hMap : ∀ a ∈ D, ∀ μ ∈ Ω, MapsTo (Φ a μ) Y X) :
    f4IsClassicalTubeFlow D Ω X Y Big H Φ Ψ := by
  rcases hFlow with ⟨hD, hΩ, _, _, _, _, hBig, hBigc, hTB, hH, hHom, hΦ, hΨ, hInv, hRight,
    hΦ0, hΨ0, hΦc, hΨc, hODE⟩
  exact ⟨hD, hΩ, hX, hXc, hY, hYc, hBig, hBigc, hYT.trans hTB, hH, hHom, hΦ,
    hΨ.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hXS)),
    fun a ha μ hμ q hq => ⟨hMap a ha μ hμ hq, (hInv a ha μ hμ q (hYT hq)).2⟩,
    fun a ha μ hμ q hq => hRight a ha μ hμ q (hXS hq), hΦ0,
    fun μ hμ q hq => hΨ0 μ hμ q (hXS hq), hΦc,
    fun a ha μ hμ q hq => hΨc a ha μ hμ q (hXS hq), hODE⟩

private theorem vPullback_flow_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D A : Set ℂ} {Ω Ω' : Set E} {S Big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S ∅ Big H Φ Ψ)
    (hA : IsOpen A) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω) :
    f4IsClassicalTubeFlow D (A ×ˢ Ω') S ∅ Big
      (fun t (x : ℂ × E) q => H t x.2 q)
      (fun t (x : ℂ × E) q => Φ t x.2 q)
      (fun t (x : ℂ × E) q => Ψ t x.2 q) := by
  rcases hFlow with ⟨hD, _, hS, hSc, _, _, hBig, hBigc, _, hH, hHom, hΦ, hΨ, _, hRight,
    hΦ0, hΨ0, hΦc, hΨc, hODE⟩
  let pr : ℂ × (ℂ × E) × F1PhasePt → ℂ × E × F1PhasePt := fun y => (y.1, y.2.1.2, y.2.2)
  have hpr : ∀ y : ℂ × (ℂ × E) × F1PhasePt, AnalyticAt ℂ pr y := fun y =>
    ((ContinuousLinearMap.fst ℂ ℂ ((ℂ × E) × F1PhasePt)).analyticAt y).prod
      ((((ContinuousLinearMap.snd ℂ ℂ E).comp
          ((ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt).comp
            (ContinuousLinearMap.snd ℂ ℂ ((ℂ × E) × F1PhasePt)))).analyticAt y).prod
        (((ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt).comp
            (ContinuousLinearMap.snd ℂ ℂ ((ℂ × E) × F1PhasePt))).analyticAt y))
  refine ⟨hD, hA.prod hΩ', hS, hSc, isOpen_empty, fun _ h => h.elim, hBig, hBigc, empty_subset _,
    fun y hy => (hH (pr y) ⟨hy.1, hΩsub hy.2.1.2, hy.2.2⟩).comp (hpr y),
    fun t ht x hx => hHom t ht x.2 (hΩsub hx.2),
    fun y hy => (hΦ (pr y) ⟨hy.1, hΩsub hy.2.1.2, hy.2.2⟩).comp (hpr y),
    fun y hy => (hΨ (pr y) ⟨hy.1, hΩsub hy.2.1.2, hy.2.2⟩).comp (hpr y),
    fun _ _ _ _ _ h => h.elim,
    fun t ht x hx => hRight t ht x.2 (hΩsub hx.2),
    fun x hx => hΦ0 x.2 (hΩsub hx.2),
    fun x hx => hΨ0 x.2 (hΩsub hx.2),
    fun t ht x hx => hΦc t ht x.2 (hΩsub hx.2),
    fun t ht x hx => hΨc t ht x.2 (hΩsub hx.2),
    fun t ht x hx => hODE t ht x.2 (hΩsub hx.2)⟩

private theorem vAdjoint_add_sub (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m : ℤ} {P Q : F1ZSym} (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) ∧
    f1ZEqOn W (f1ZAdjoint m (f1ZSub P Q)) (f1ZSub (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hAdd := hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 m W hP.2.1 hP.2.2.1 P Q
    (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ.2.2.2.1 r).1)
  refine ⟨hAdd, ?_⟩
  have hQneg := hZA.2.2.2.2.1 W m (-1) Q hQ
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  have hAdd2 := hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 m W hP.2.1 hP.2.2.1 P _
    (fun r => (hP.2.2.2.1 r).1) (fun r => (hQneg.2.2.2.1 r).1)
  have hSm := hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 m W hP.2.1 hP.2.2.1 (-1) Q (fun r => (hQ.2.2.2.1 r).1)
  intro d q hq
  rw [he, hAdd2 d q hq]; unfold f1ZAdd f1ZSub
  rw [hSm d q hq]; unfold f1ZSmul; ring

private theorem clause4 (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1)
    (hInv : T_f_4_transport_inv_v1) (hF6 : T_f_6_tube_transport_v1)
    (hF1 : T_f_1_local_model_v1) (hCauchy : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D : Set ℂ) (Ω : Set E) (Src Big : Fin 2 → Set F1PhasePt)
    (Y_in : Set F1PhasePt)
    (H : Fin 2 → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : Fin 2 → ℂ → E → F1PhasePt → F1PhasePt)
    (B : Fin 2 → ℂ → E → F1ZSym)
    (L : Fin 2 → ℂ → E → F1ZSym → F1ZSym) (K : ℂ → E → F1ZSym → F1ZSym)
    (hFlow : ∀ i, f4IsClassicalTubeFlow D Ω (Src i) (if i = 0 then Y_in else ∅) (Big i) (H i) (Φ i) (Ψ i))
    (hPhase : ∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ q ∈ Big i, Φ i a μ q ∈ Src i → Ψ i a μ (Φ i a μ q) = q)
    (hB : ∀ i, f4FamilyIsAnalytic 1 (D ×ˢ Ω) (Big i) (fun x : ℂ × E => B i x.1 x.2))
    (hBH : ∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ q ∈ Big i, f1Principal 1 (B i a μ) q = H i a μ q)
    (hL : ∀ i a, a ∈ D → ∀ μ ∈ Ω, f1IsSheafLocalOpMap (Src i) (Big i) (L i a μ) (Φ i a μ))
    (hRep : ∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ V W : Set F1PhasePt, ∀ m P,
      IsOpen V → f1IsConic V → V ⊆ Src i → W ⊆ Big i →
      MapsTo (Φ i a μ) W V → f1ZIsAnalytic m V P →
      f1ZEqOn W (L i a μ P)
        (f4NormalTransportZ (fun s => B i s μ) (fun s => Φ i s μ) (fun s => Ψ i s μ) m P a))
    (hFixed : ∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ V : Set F1PhasePt, ∀ m P,
      IsOpen V → f1IsConic V → V ⊆ Src i → f1ZIsAnalytic m V P →
      ∀ q ∈ Big i, Φ i a μ q ∈ V → ∀ d : ℤ,
      HasDerivAt (fun τ => L i τ μ P d q.1 q.2)
        (f1ZComm 1 m (B i a μ) (L i a μ P) d q.1 q.2) a)
    (A : Set ℂ) (Ω' : Set E) (X_mid Y_test X_eval X_i W_i : Set F1PhasePt)
    (φ : ℂ → E → F1ZSym → F1ZSym) (Φ_φ : ℂ → E → F1PhasePt → F1PhasePt)
    (B_edge : ℂ → E → F1ZSym)
    (hA : IsOpen A) (hAD : A ⊆ D) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hOpen : ∀ W ∈ ({X_mid, Y_test, X_eval, X_i, W_i} : Set (Set F1PhasePt)), IsOpen W ∧ f1IsConic W)
    (hXm : X_mid ⊆ Src 0) (hYt : Y_test ⊆ Y_in) (hXe : X_eval ⊆ X_mid)
    (hXi : X_i ⊆ Src 1) (hWi : W_i ⊆ Big 1)
    (hGuard : ∀ a ∈ D, ∀ ν ∈ Ω,
      MapsTo (Ψ 0 a ν) X_mid Y_in ∧ MapsTo (Φ 0 a ν) Y_test X_mid ∧ MapsTo (Ψ 0 a ν) X_eval Y_test)
    (hM : ∀ a ∈ A, ∀ μ ∈ Ω', MapsTo (Φ 1 a μ) W_i X_i ∧ MapsTo (Φ_φ a μ) X_i X_eval)
    (hK : ∀ a ∈ A, ∀ μ ∈ Ω', f1IsSheafLocalOpMap Y_in X_mid (K a μ) (Ψ 0 a μ))
    (hKr : ∀ a ∈ A, ∀ μ ∈ Ω', ∀ V W : Set F1PhasePt, ∀ m P,
      IsOpen V → f1IsConic V → V ⊆ Y_in → W ⊆ X_mid →
      MapsTo (Ψ 0 a μ) W V → f1ZIsAnalytic m V P →
      f1ZEqOn W (K a μ P)
        (f4NormalTransportZ (fun s => f1ZSmul (-1) (B 0 (a - s) μ))
          (f4RevPhi (fun t => Φ 0 t μ) (fun t => Ψ 0 t μ) a)
          (f4RevPsi (fun t => Φ 0 t μ) (fun t => Ψ 0 t μ) a) m P a))
    (hKFam : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in P →
      f4FamilyIsAnalytic m (A ×ˢ Ω') X_mid (fun x => K x.1 x.2 (P x)))
    (hφLoc : ∀ a ∈ A, ∀ μ ∈ Ω', f1IsLocalOpMap X_eval X_i (φ a μ) (fun f q => f (Φ_φ a μ q)))
    (hφFam : ∀ (m : ℤ) (R : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (A ×ˢ Ω') X_eval R →
      f4FamilyIsAnalytic m (A ×ˢ Ω') X_i (fun x => φ x.1 x.2 (R x)))
    (hBedge_fam : f4FamilyIsAnalytic 1 (A ×ˢ Ω') X_i (fun x : ℂ × E => B_edge x.1 x.2))
    (hBedge_skew : ∀ a ∈ A, ∀ μ ∈ Ω', f1ZEqOn X_i (f1ZAdjoint 1 (B_edge a μ)) (f1ZSmul (-1) (B_edge a μ)))
    (hφLeib : ∀ μ ∈ Ω', ∀ (m : ℤ) (R : ℂ → F1ZSym), f4FamilyIsAnalytic m A X_eval R →
      let R' : ℂ → F1ZSym := fun a d y p => deriv (fun u => R u d y p) a
      ∀ a ∈ A, ∀ q ∈ X_i, ∀ d : ℤ,
        HasDerivAt (fun s => φ s μ (R s) d q.1 q.2)
          (f1ZComm 1 m (B_edge a μ) (φ a μ (R a)) d q.1 q.2 + φ a μ (R' a) d q.1 q.2) a) :
    let ψ : ℂ → E → F1ZSym → F1ZSym := fun a μ P => L 1 a μ (φ a μ (K a μ P))
    let B_flat : ℂ → E → F1ZSym := fun a μ =>
      f1ZAdd (f1ZSub (B 1 a μ) (ψ a μ (B 0 a μ))) (L 1 a μ (B_edge a μ))
    (∀ a ∈ A, ∀ μ ∈ Ω',
      f1IsLocalOpMap Y_in W_i (ψ a μ) (fun f q => f (Ψ 0 a μ (Φ_φ a μ (Φ 1 a μ q)))) ∧
      f1ZEqOn W_i (B_flat a μ) (h3FlattenedGen (L 1 a μ) (ψ a μ) (B 1 a μ) (B 0 a μ) (B_edge a μ)) ∧
      ∀ q ∈ W_i,
        f1Principal 1 (B_flat a μ) q =
          f1Principal 1 (B 1 a μ) q - f1Principal 1 (B 0 a μ) (Ψ 0 a μ (Φ_φ a μ (Φ 1 a μ q))) +
            f1Principal 1 (B_edge a μ) (Φ 1 a μ q)) ∧
    f4FamilyIsAnalytic 1 (A ×ˢ Ω') W_i (fun x : ℂ × E => B_flat x.1 x.2) ∧
    ((∀ a ∈ A, ∀ μ ∈ Ω',
        f1ZEqOn (Big 0) (f1ZAdjoint 1 (B 0 a μ)) (f1ZSmul (-1) (B 0 a μ)) ∧
        f1ZEqOn (Big 1) (f1ZAdjoint 1 (B 1 a μ)) (f1ZSmul (-1) (B 1 a μ))) →
      ∀ a ∈ A, ∀ μ ∈ Ω',
        f1ZEqOn W_i (f1ZAdjoint 1 (B_flat a μ)) (f1ZSmul (-1) (B_flat a μ)) ∧
        ((∀ q ∈ W_i ∩ h3Lambda0Set, f1Principal 1 (B_flat a μ) q = 0) →
          h3IsTangentSkewOp W_i (B_flat a μ))) ∧
    (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in P →
      f4FamilyIsAnalytic m (A ×ˢ Ω') W_i (fun x => ψ x.1 x.2 (P x))) ∧
    (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m Y_in P →
      f4FamilyIsAnalytic m A W_i (fun a => ψ a μ P) ∧
      (∀ a ∈ A, ∀ q ∈ X_eval, ∀ d : ℤ,
        HasDerivAt (fun s => K s μ P d q.1 q.2)
          (-(K a μ (f1ZComm 1 m (B 0 a μ) P) d q.1 q.2)) a) ∧
      ∀ a ∈ A, ∀ q ∈ W_i, ∀ d : ℤ,
        HasDerivAt (fun s => ψ s μ P d q.1 q.2)
          (f1ZComm 1 m (B_flat a μ) (ψ a μ P) d q.1 q.2) a) ∧
    (∀ μ ∈ Ω', ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m A Y_in P →
      let P' : ℂ → F1ZSym := fun a d y p => deriv (fun u => P u d y p) a
      f4FamilyIsAnalytic m A W_i (fun a => ψ a μ (P a)) ∧
      ∀ a ∈ A, ∀ q ∈ W_i, ∀ d : ℤ,
        HasDerivAt (fun s => ψ s μ (P s) d q.1 q.2)
          (f1ZComm 1 m (B_flat a μ) (ψ a μ (P a)) d q.1 q.2 + ψ a μ (P' a) d q.1 q.2) a) := by
  dsimp only
  let ψ : ℂ → E → F1ZSym → F1ZSym := fun a μ P => L 1 a μ (φ a μ (K a μ P))
  let B_flat : ℂ → E → F1ZSym := fun a μ =>
    f1ZAdd (f1ZSub (B 1 a μ) (ψ a μ (B 0 a μ))) (L 1 a μ (B_edge a μ))
  obtain ⟨hXmo, hXmc⟩ := hOpen X_mid (by simp)
  obtain ⟨hYto, hYtc⟩ := hOpen Y_test (by simp)
  obtain ⟨hXeo, hXec⟩ := hOpen X_eval (by simp)
  obtain ⟨hXio, hXic⟩ := hOpen X_i (by simp)
  obtain ⟨hWio, hWic⟩ := hOpen W_i (by simp)
  have hFj : f4IsClassicalTubeFlow D Ω (Src 0) Y_in (Big 0) (H 0) (Φ 0) (Ψ 0) := by
    simpa using hFlow 0
  have hFi : f4IsClassicalTubeFlow D Ω (Src 1) ∅ (Big 1) (H 1) (Φ 1) (Ψ 1) := by
    simpa using hFlow 1
  have ⟨_, _, hSjo, hSjc, hYio, hYic, _, _, hYB, _, _, _, _, _, _, _, _, _, _, _⟩ := hFj
  have hFje := vRestrict_flow hFj hSjo hSjc Subset.rfl isOpen_empty
    (fun _ h => h.elim) (empty_subset _) (fun _ _ _ _ _ h => h.elim)
  have hFjloc := vRestrict_flow hFj hXmo hXmc hXm hYto hYtc hYt
    (fun a ha ν hn => (hGuard a ha ν hn).2.1)
  have hEqR := (hInv.1 E D Ω (Src 0) Y_in (Big 0) (H 0) (Φ 0) (Ψ 0) (B 0) hFj (hB 0) (hBH 0)).2.2
  have hEqL := (hInv.1 E D Ω X_mid Y_test (Big 0) (H 0) (Φ 0) (Ψ 0) (B 0) hFjloc (hB 0) (hBH 0)).2.1
  -- Joint family preservation of `L 1` over `A ×ˢ Ω'` via `T_f_6_tube_transport_v1` Clause (4)
  have hL1Fam : ∀ (m : ℤ) (F : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (A ×ˢ Ω') X_i F →
      f4FamilyIsAnalytic m (A ×ˢ Ω') W_i (fun x => L 1 x.1 x.2 (F x)) := by
    intro m F hF
    have hFiXi := vRestrict_flow hFi hXio hXic hXi isOpen_empty
      (fun _ h => h.elim) (empty_subset _) (fun _ _ _ _ _ h => h.elim)
    have hFlowExt := vPullback_flow_snd hFiXi hA hΩ' hΩsub
    have hBExt : f4FamilyIsAnalytic 1 (D ×ˢ (A ×ˢ Ω')) (Big 1) (fun y : ℂ × (ℂ × E) => B 1 y.1 y.2.2) :=
      vFamily_comp (F := fun z : ℂ × E => B 1 z.1 z.2)
        (g := fun y : ℂ × (ℂ × E) => (y.1, y.2.2)) (hB 1) (hFj.1.1.prod (hA.prod hΩ'))
        (fun y _ => ((ContinuousLinearMap.fst ℂ ℂ (ℂ × E)).analyticAt y).prod
          (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × E))).analyticAt y))
        (fun y hy => ⟨hy.1, hΩsub hy.2.2⟩)
    have hTT := (hF6.2.2.2.1 (ℂ × E) D (A ×ˢ Ω') X_i (Big 1)
      (fun t x q => H 1 t x.2 q) (fun t x q => Φ 1 t x.2 q) (fun t x q => Ψ 1 t x.2 q)
      (fun t x => B 1 t x.2) hFlowExt
      (fun t ht x hx q hq hmem => hPhase 1 t ht x.2 (hΩsub hx.2) q hq (hXi hmem))
      hBExt (fun t ht x hx q hq => hBH 1 t ht x.2 (hΩsub hx.2) q hq)).1
    have hRaw := hTT (ℂ × E) m (A ×ˢ Ω') Prod.fst id W_i F (hA.prod hΩ')
      (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x)
      (fun x _ => analyticAt_id)
      (fun x hx => ⟨hAD hx.1, hx⟩) hWio hWic hWi
      (fun x hx q hq => (hM x.1 hx.1 x.2 hx.2).1 hq) hF
    exact vFamily_congr hRaw fun x hx d q hq =>
      (hRep 1 x.1 (hAD hx.1) x.2 (hΩsub hx.2) X_i W_i m (F x) hXio hXic hXi hWi
        (hM x.1 hx.1 x.2 hx.2).1 (vFamily_eval hF hx) d q hq).symm
  have hLocalK (a : ℂ) (ha : a ∈ A) (μ : E) (hμ : μ ∈ Ω') :
      f1IsLocalOpMap Y_in X_mid (K a μ) (fun f q => f (Ψ 0 a μ q)) :=
    hK a ha μ hμ Y_in X_mid hYio hYic Subset.rfl hXmo hXmc Subset.rfl (hGuard a (hAD ha) μ (hΩsub hμ)).1
  have hLocalKe (a : ℂ) (ha : a ∈ A) (μ : E) (hμ : μ ∈ Ω') :
      f1IsLocalOpMap Y_in X_eval (K a μ) (fun f q => f (Ψ 0 a μ q)) :=
    hK a ha μ hμ Y_in X_eval hYio hYic Subset.rfl hXeo hXec hXe
      (fun q hq => (hGuard a (hAD ha) μ (hΩsub hμ)).1 (hXe hq))
  have hLocalK' (a : ℂ) (ha : a ∈ A) (μ : E) (hμ : μ ∈ Ω') :
      f1IsLocalOpMap Y_test X_eval (K a μ) (fun f q => f (Ψ 0 a μ q)) :=
    hK a ha μ hμ Y_test X_eval hYto hYtc hYt hXeo hXec hXe (hGuard a (hAD ha) μ (hΩsub hμ)).2.2
  have hLocalL0 (a : ℂ) (ha : a ∈ A) (μ : E) (hμ : μ ∈ Ω') :
      f1IsLocalOpMap X_mid Y_test (L 0 a μ) (fun f q => f (Φ 0 a μ q)) :=
    hL 0 a (hAD ha) μ (hΩsub hμ) X_mid Y_test hXmo hXmc hXm hYto hYtc (hYt.trans hYB)
      (hGuard a (hAD ha) μ (hΩsub hμ)).2.1
  have hLocalLi (a : ℂ) (ha : a ∈ A) (μ : E) (hμ : μ ∈ Ω') :
      f1IsLocalOpMap X_i W_i (L 1 a μ) (fun f q => f (Φ 1 a μ q)) :=
    hL 1 a (hAD ha) μ (hΩsub hμ) X_i W_i hXio hXic hXi hWio hWic hWi (hM a ha μ hμ).1
  have hψLoc : ∀ a ∈ A, ∀ μ ∈ Ω',
      f1IsLocalOpMap Y_in W_i (ψ a μ) (fun f q => f (Ψ 0 a μ (Φ_φ a μ (Φ 1 a μ q)))) := by
    intro a ha μ hμ
    have h1 := hLocalKe a ha μ hμ
    have h2 := hφLoc a ha μ hμ
    have h3 := hLocalLi a ha μ hμ
    refine ⟨fun P Q hPQ => h3.1 _ _ (h2.1 _ _ (h1.1 P Q hPQ)),
      fun d q hq => (h3.1 _ _ (h2.1 _ _ h1.2.1) d q hq).trans ((h3.1 _ _ h2.2.1 d q hq).trans (h3.2.1 d q hq)),
      fun P Q d q hq => (h3.1 _ _ (h2.1 _ _ (h1.2.2.1 P Q)) d q hq).trans
        ((h3.1 _ _ (h2.2.2.1 _ _) d q hq).trans (h3.2.2.1 _ _ d q hq)),
      fun c P d q hq => (h3.1 _ _ (h2.1 _ _ (h1.2.2.2.1 c P)) d q hq).trans
        ((h3.1 _ _ (h2.2.2.2.1 c _) d q hq).trans (h3.2.2.2.1 c _ d q hq)),
      fun m P hP => ⟨(h3.2.2.2.2.1 m _ (h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1).1, fun q hq =>
        ((h3.2.2.2.2.1 m _ (h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1).2 q hq).trans
          (((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 _ ((hM a ha μ hμ).1 hq)).trans
            ((h1.2.2.2.2.1 m P hP).2 _ ((hM a ha μ hμ).2 ((hM a ha μ hμ).1 hq))))⟩,
      fun m n P Q hP hQ d q hq =>
        (h3.1 _ _ (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ)) d q hq).trans
          ((h3.1 _ _ (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1) d q hq).trans
            (h3.2.2.2.2.2.1 m n _ _ (h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1
              (h2.2.2.2.2.1 n _ (h1.2.2.2.2.1 n Q hQ).1).1 d q hq)),
      fun m P hP d q hq =>
        (h3.1 _ _ (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP)) d q hq).trans
          ((h3.1 _ _ (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1) d q hq).trans
            (h3.2.2.2.2.2.2 m _ (h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1 d q hq))⟩
  have hψFam : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in P →
      f4FamilyIsAnalytic m (A ×ˢ Ω') W_i (fun x => ψ x.1 x.2 (P x)) := by
    intro m P hP
    have hKP := vFamily_restrict (hKFam m P hP) (hA.prod hΩ') Subset.rfl hXeo hXec hXe
    exact hL1Fam m _ (hφFam m _ hKP)
  have hB0_Yin : f4FamilyIsAnalytic 1 (A ×ˢ Ω') Y_in (fun x : ℂ × E => B 0 x.1 x.2) :=
    vFamily_restrict (hB 0) (hA.prod hΩ') (prod_mono hAD hΩsub) hYio hYic hYB
  have hB1_Wi : f4FamilyIsAnalytic 1 (A ×ˢ Ω') W_i (fun x : ℂ × E => B 1 x.1 x.2) :=
    vFamily_restrict (hB 1) (hA.prod hΩ') (prod_mono hAD hΩsub) hWio hWic hWi
  have hBflat_fam : f4FamilyIsAnalytic 1 (A ×ˢ Ω') W_i (fun x : ℂ × E => B_flat x.1 x.2) :=
    vFamily_add (vFamily_sub hB1_Wi (hψFam 1 _ hB0_Yin)) (hL1Fam 1 _ hBedge_fam)
  -- Core moving-input Leibniz rule for `ψ a μ (P a)`
  have hMovLeib : ∀ μ ∈ Ω', ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m A Y_in P →
      let P' : ℂ → F1ZSym := fun a d y p => deriv (fun u => P u d y p) a
      f4FamilyIsAnalytic m A W_i (fun a => ψ a μ (P a)) ∧
      (∀ a ∈ A, ∀ q ∈ X_eval, ∀ d : ℤ,
        HasDerivAt (fun s => K s μ (P s) d q.1 q.2)
          (K a μ (P' a) d q.1 q.2 - K a μ (f1ZComm 1 m (B 0 a μ) (P a)) d q.1 q.2) a) ∧
      ∀ a ∈ A, ∀ q ∈ W_i, ∀ d : ℤ,
        HasDerivAt (fun s => ψ s μ (P s) d q.1 q.2)
          (f1ZComm 1 m (B_flat a μ) (ψ a μ (P a)) d q.1 q.2 + ψ a μ (P' a) d q.1 q.2) a := by
    intro μ hμ m P hP
    dsimp only
    let P' : ℂ → F1ZSym := fun a d y p => deriv (fun u => P u d y p) a
    have hP'_fam : f4FamilyIsAnalytic m A Y_in P' := vTimeDeriv_family hCauchy hP
    have hP_ext : f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in (fun x : ℂ × E => P x.1) :=
      vFamily_comp (g := Prod.fst) hP (hA.prod hΩ')
        (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x) (fun _ hx => hx.1)
    have hRF : f4FamilyIsAnalytic m A X_mid (fun a => K a μ (P a)) :=
      vFamily_comp (g := fun a : ℂ => (a, μ)) (hKFam m _ hP_ext) hA
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun a ha => ⟨ha, hμ⟩)
    let R : ℂ → F1ZSym := fun a => K a μ (P a)
    let Rp : ℂ → F1ZSym := fun a d y p => deriv (fun τ => R τ d y p) a
    have hLRaw : ∀ a ∈ A, ∀ n Q, f1ZIsAnalytic n X_mid Q →
        f1ZEqOn Y_test (L 0 a μ Q)
          (f4NormalTransportZ (fun s => B 0 s μ) (fun s => Φ 0 s μ) (fun s => Ψ 0 s μ) n Q a) :=
      fun a ha n Q hQ => hRep 0 a (hAD ha) μ (hΩsub hμ) X_mid Y_test n Q hXmo hXmc hXm
        (hYt.trans hYB) (hGuard a (hAD ha) μ (hΩsub hμ)).2.1 hQ
    have hRptLeft : ∀ a ∈ A, ∀ n Q, f1ZIsAnalytic n X_mid Q →
        f1ZEqOn X_eval (K a μ (L 0 a μ Q)) Q := by
      intro a ha n Q hQ
      have hComp := vCompose_actual hF1 (hLocalK' a ha μ hμ) (hLocalL0 a ha μ hμ)
        (fun V hv => hKr a ha μ hμ Y_test X_eval n V hYto hYtc hYt hXe
          (hGuard a (hAD ha) μ (hΩsub hμ)).2.2 hv) (hLRaw a ha n) hQ
      exact fun d q hq => (hComp d q hq).trans
        (hEqL n a μ X_eval Q (hAD ha) (hΩsub hμ) hXeo hXec hXe
          (hGuard a (hAD ha) μ (hΩsub hμ)).2.2 hQ d q hq)
    have hRptRight : ∀ a ∈ A, f1ZEqOn Y_test (L 0 a μ (R a)) (P a) := by
      intro a ha
      have hComp := vCompose_actual hF1 (hLocalL0 a ha μ hμ) (hLocalK a ha μ hμ)
        (hLRaw a ha m) (fun V hv => hKr a ha μ hμ Y_in X_mid m V hYio hYic Subset.rfl Subset.rfl
          (hGuard a (hAD ha) μ (hΩsub hμ)).1 hv) (vFamily_eval hP ha)
      exact fun d q hq => (hComp d q hq).trans
        (hEqR m a μ X_mid Y_test (P a) (hAD ha) (hΩsub hμ) hXmo hXmc hXm hYto hYtc hYt
          (hGuard a (hAD ha) μ (hΩsub hμ)).1 (hGuard a (hAD ha) μ (hΩsub hμ)).2.1
          (vFamily_eval hP ha) d q hq)
    have hJR := hLeibniz E D Ω (Src 0) (Big 0) (H 0) (Φ 0) (Ψ 0) (B 0) hFje
      (hPhase 0) (hB 0) (hBH 0) μ (hΩsub hμ) A X_mid Y_test (fun a => L 0 a μ) hA hAD
      hXmo hXmc hXm hYto hYtc (hYt.trans hYB)
      (fun a ha => (hGuard a (hAD ha) μ (hΩsub hμ)).2.1)
      (fun a ha => hLocalL0 a ha μ hμ) hLRaw
      (fun a ha n C hc q hq d =>
        hFixed 0 a (hAD ha) μ (hΩsub hμ) X_mid n C hXmo hXmc hXm hc q (hYB (hYt hq))
          ((hGuard a (hAD ha) μ (hΩsub hμ)).2.1 hq) d)
      m R hRF
    obtain ⟨_, hRp, hJder⟩ := hJR
    let Cj : ℂ → F1ZSym := fun a => f1ZComm 1 m (B 0 a μ) (P a)
    have hKp : ∀ a ∈ A, f1ZEqOn X_eval (Rp a) (f1ZSub (K a μ (P' a)) (K a μ (Cj a))) := by
      intro a ha
      have hSum : f1ZEqOn Y_test (L 0 a μ (Rp a)) (f1ZSub (P' a) (Cj a)) := by
        intro d q hq
        have hc := hJder a ha q hq d
        have hEq : (fun s => L 0 s μ (R s) d q.1 q.2) =ᶠ[𝓝 a] fun s => P s d q.1 q.2 :=
          Filter.eventually_of_mem (hA.mem_nhds ha) fun s hs => hRptRight s hs d q hq
        have hPd := (vAnalytic_coeff hP ha (hYt hq) d).differentiableAt.hasDerivAt
        have hz := hc.unique (hPd.congr_of_eventuallyEq hEq)
        have hComm := vCongr_comm hF1 hYto (m := 1) (n := m) (P := B 0 a μ) (P' := B 0 a μ)
          (fun _ _ _ => rfl) (hRptRight a ha) d q hq
        change f1ZComm 1 m (B 0 a μ) (L 0 a μ (R a)) d q.1 q.2 +
          L 0 a μ (Rp a) d q.1 q.2 = P' a d q.1 q.2 at hz
        rw [hComm] at hz
        change L 0 a μ (Rp a) d q.1 q.2 = P' a d q.1 q.2 - f1ZComm 1 m (B 0 a μ) (P a) d q.1 q.2
        linear_combination hz
      have hC := (hLocalK' a ha μ hμ).1 _ _ hSum
      have hr := hRptLeft a ha m (Rp a) (vFamily_eval hRp ha)
      exact fun d q hq => (hr d q hq).symm.trans
        ((hC d q hq).trans (vMap_sub (hLocalK' a ha μ hμ) (P' a) (Cj a) d q hq))
    have hRloc : f4FamilyIsAnalytic m A X_eval R := vFamily_restrict hRF hA Subset.rfl hXeo hXec hXe
    have hF_fam : f4FamilyIsAnalytic m A X_i (fun a => φ a μ (R a)) := by
      have hR_ext : f4FamilyIsAnalytic m (A ×ˢ Ω') X_eval (fun x : ℂ × E => R x.1) :=
        vFamily_comp (g := Prod.fst) hRloc (hA.prod hΩ')
          (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x) (fun _ hx => hx.1)
      exact vFamily_comp (g := fun a : ℂ => (a, μ)) (hφFam m _ hR_ext) hA
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun a ha => ⟨ha, hμ⟩)
    have hIR := hLeibniz E D Ω (Src 1) (Big 1) (H 1) (Φ 1) (Ψ 1) (B 1) hFi
      (hPhase 1) (hB 1) (hBH 1) μ (hΩsub hμ) A X_i W_i (fun a => L 1 a μ) hA hAD
      hXio hXic hXi hWio hWic hWi (fun a ha => (hM a ha μ hμ).1)
      (fun a ha => hLocalLi a ha μ hμ)
      (fun a ha n V hv => hRep 1 a (hAD ha) μ (hΩsub hμ) X_i W_i n V hXio hXic hXi hWi
        (hM a ha μ hμ).1 hv)
      (fun a ha n V hv q hq d => hFixed 1 a (hAD ha) μ (hΩsub hμ) X_i n V hXio hXic hXi hv q
        (hWi hq) ((hM a ha μ hμ).1 hq) d)
      m (fun a => φ a μ (R a)) hF_fam
    obtain ⟨hPsiFam, _, hPsiDer⟩ := hIR
    refine ⟨hPsiFam, ?_, ?_⟩
    · intro a ha q hq d
      have hc := (vAnalytic_coeff hRF ha (hXe hq) d).differentiableAt.hasDerivAt
      change HasDerivAt (fun s => K s μ (P s) d q.1 q.2) (Rp a d q.1 q.2) a at hc
      rw [hKp a ha d q hq] at hc; exact hc
    · intro a ha q hq d
      have hBj : f1ZIsAnalytic 1 Y_in (B 0 a μ) := vFamily_eval₂ (F := B 0) hB0_Yin ha hμ
      have hPa := vFamily_eval hP ha
      have hK_B := (hLocalKe a ha μ hμ).2.2.2.2.1 1 (B 0 a μ) hBj
      have hK_P := (hLocalKe a ha μ hμ).2.2.2.2.1 m (P a) hPa
      have hφ_B := ((hφLoc a ha μ hμ).2.2.2.2.1 1 _ hK_B.1).1
      have hφ_P := ((hφLoc a ha μ hμ).2.2.2.2.1 m _ hK_P.1).1
      have hφ_R : f1ZIsAnalytic m X_i (φ a μ (R a)) := hφ_P
      have hB_i := vFamily_eval₂ (F := B 1) hB1_Wi ha hμ
      have hB_e := vFamily_eval₂ hBedge_fam ha hμ
      have hψ_B : f1ZIsAnalytic 1 W_i (ψ a μ (B 0 a μ)) := ((hLocalLi a ha μ hμ).2.2.2.2.1 1 _ hφ_B).1
      have hLi_Be := ((hLocalLi a ha μ hμ).2.2.2.2.1 1 _ hB_e).1
      have hEqK := vMap_comm (hLocalKe a ha μ hμ) hBj hPa
      have hφTerm := (hφLoc a ha μ hμ).1 _ _ hEqK
      have hEqΦ := vMap_comm (hφLoc a ha μ hμ) hK_B.1 hK_P.1
      have hLTerm := (hLocalLi a ha μ hμ).1 _ _ (fun e z hz => (hφTerm e z hz).trans (hEqΦ e z hz))
      have hEqL := vMap_comm (hLocalLi a ha μ hμ) hφ_B hφ_P
      have hEqΨ : f1ZEqOn W_i (ψ a μ (Cj a)) (f1ZComm 1 m (ψ a μ (B 0 a μ)) (ψ a μ (P a))) :=
        fun e z hz => (hLTerm e z hz).trans (hEqL e z hz)
      have hF'Eq : f1ZEqOn X_i (fun e y p => deriv (fun s => φ s μ (R s) e y p) a)
          (f1ZAdd (f1ZComm 1 m (B_edge a μ) (φ a μ (R a)))
            (f1ZSub (φ a μ (K a μ (P' a))) (φ a μ (K a μ (Cj a))))) := by
        intro e z hz
        have hd1 := (hφLeib μ hμ m R hRloc a ha z hz e).deriv
        change deriv (fun s => φ s μ (R s) e z.1 z.2) a = _
        rw [hd1]
        have h2 := (hφLoc a ha μ hμ).1 _ _ (hKp a ha) e z hz
        have h3 := vMap_sub (hφLoc a ha μ hμ) (K a μ (P' a)) (K a μ (Cj a)) e z hz
        change f1ZComm 1 m (B_edge a μ) (φ a μ (R a)) e z.1 z.2 + φ a μ (Rp a) e z.1 z.2 = _
        rw [h2, h3]; rfl
      have hLF' : f1ZEqOn W_i (L 1 a μ (fun e y p => deriv (fun s => φ s μ (R s) e y p) a))
          (f1ZAdd (f1ZComm 1 m (L 1 a μ (B_edge a μ)) (ψ a μ (P a)))
            (f1ZSub (ψ a μ (P' a)) (f1ZComm 1 m (ψ a μ (B 0 a μ)) (ψ a μ (P a))))) := by
        intro e z hz
        rw [(hLocalLi a ha μ hμ).1 _ _ hF'Eq e z hz,
          (hLocalLi a ha μ hμ).2.2.1 _ _ e z hz]
        unfold f1ZAdd
        rw [vMap_comm (hLocalLi a ha μ hμ) hB_e hφ_R e z hz,
          vMap_sub (hLocalLi a ha μ hμ) _ _ e z hz]
        change f1ZComm 1 m (L 1 a μ (B_edge a μ)) (ψ a μ (P a)) e z.1 z.2 +
          (ψ a μ (P' a) e z.1 z.2 - ψ a μ (Cj a) e z.1 z.2) = _
        rw [hEqΨ e z hz]; rfl
      have hSubA : f1ZIsAnalytic 1 W_i (f1ZSub (B 1 a μ) (ψ a μ (B 0 a μ))) :=
        (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.1 W_i 1 _ _ hB_i hψ_B
      have hCommSplit : f1ZComm 1 m (B_flat a μ) (ψ a μ (P a)) d q.1 q.2 =
          f1ZComm 1 m (B 1 a μ) (ψ a μ (P a)) d q.1 q.2 -
            f1ZComm 1 m (ψ a μ (B 0 a μ)) (ψ a μ (P a)) d q.1 q.2 +
            f1ZComm 1 m (L 1 a μ (B_edge a μ)) (ψ a μ (P a)) d q.1 q.2 := by
        dsimp only [B_flat]
        rw [vComm_add_left hF1 (T := ψ a μ (P a)) (n := m) hSubA hLi_Be d q hq]
        unfold f1ZAdd
        rw [vComm_sub_left hF1 (T := ψ a μ (P a)) (n := m) hB_i hψ_B d q hq]; rfl
      have h := hPsiDer a ha q hq d
      change HasDerivAt (fun s => ψ s μ (P s) d q.1 q.2)
        (f1ZComm 1 m (B 1 a μ) (ψ a μ (P a)) d q.1 q.2 +
          L 1 a μ (fun e y p => deriv (fun s => φ s μ (R s) e y p) a) d q.1 q.2) a at h
      rw [hLF' d q hq] at h
      have hVal : f1ZComm 1 m (B 1 a μ) (ψ a μ (P a)) d q.1 q.2 +
          f1ZAdd (f1ZComm 1 m (L 1 a μ (B_edge a μ)) (ψ a μ (P a)))
            (f1ZSub (ψ a μ (P' a)) (f1ZComm 1 m (ψ a μ (B 0 a μ)) (ψ a μ (P a)))) d q.1 q.2 =
          f1ZComm 1 m (B_flat a μ) (ψ a μ (P a)) d q.1 q.2 + ψ a μ (P' a) d q.1 q.2 := by
        rw [hCommSplit]; unfold f1ZAdd f1ZSub; ring
      rwa [hVal] at h
  refine ⟨?_, hBflat_fam, ?_, hψFam, ?_, fun μ hμ m P hP => ⟨(hMovLeib μ hμ m P hP).1, (hMovLeib μ hμ m P hP).2.2⟩⟩
  · intro a ha μ hμ
    refine ⟨hψLoc a ha μ hμ, fun d q _ => by unfold h3FlattenedGen f1ZAdd f1ZSub; ring, ?_⟩
    intro q hq
    have hBj := vFamily_eval₂ (F := B 0) hB0_Yin ha hμ
    have hBe := vFamily_eval₂ hBedge_fam ha hμ
    have hPrΨ := ((hψLoc a ha μ hμ).2.2.2.2.1 1 (B 0 a μ) hBj).2 q hq
    have hPrL := ((hLocalLi a ha μ hμ).2.2.2.2.1 1 (B_edge a μ) hBe).2 q hq
    change (B 1 a μ 1 q.1 q.2 - ψ a μ (B 0 a μ) 1 q.1 q.2) + L 1 a μ (B_edge a μ) 1 q.1 q.2 = _
    change f1Principal 1 (B 1 a μ) q - f1Principal 1 (ψ a μ (B 0 a μ)) q +
        f1Principal 1 (L 1 a μ (B_edge a μ)) q = _
    rw [hPrΨ, hPrL]
  · intro hBskew a ha μ hμ
    have hB1a := vFamily_eval₂ (F := B 1) hB1_Wi ha hμ
    have hB0a := vFamily_eval₂ (F := B 0) hB0_Yin ha hμ
    have hBea := vFamily_eval₂ hBedge_fam ha hμ
    have hψB0a := ((hψLoc a ha μ hμ).2.2.2.2.1 1 (B 0 a μ) hB0a).1
    have hLiBea := ((hLocalLi a ha μ hμ).2.2.2.2.1 1 (B_edge a μ) hBea).1
    have hSubA := (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.1 W_i 1 _ _ hB1a hψB0a
    have hS1 : f1ZEqOn W_i (f1ZAdjoint 1 (B 1 a μ)) (f1ZSmul (-1) (B 1 a μ)) :=
      fun d q hq => (hBskew a ha μ hμ).2 d q (hWi hq)
    have hS0 : f1ZEqOn Y_in (f1ZAdjoint 1 (B 0 a μ)) (f1ZSmul (-1) (B 0 a μ)) :=
      fun d q hq => (hBskew a ha μ hμ).1 d q (hYB hq)
    have hSψ0 : f1ZEqOn W_i (f1ZAdjoint 1 (ψ a μ (B 0 a μ))) (f1ZSmul (-1) (ψ a μ (B 0 a μ))) := fun d q hq => by
      rw [← (hψLoc a ha μ hμ).2.2.2.2.2.2 1 (B 0 a μ) hB0a d q hq,
        (hψLoc a ha μ hμ).1 _ _ hS0 d q hq,
        (hψLoc a ha μ hμ).2.2.2.1 (-1) (B 0 a μ) d q hq]
    have hSLe : f1ZEqOn W_i (f1ZAdjoint 1 (L 1 a μ (B_edge a μ))) (f1ZSmul (-1) (L 1 a μ (B_edge a μ))) := fun d q hq => by
      rw [← (hLocalLi a ha μ hμ).2.2.2.2.2.2 1 (B_edge a μ) hBea d q hq,
        (hLocalLi a ha μ hμ).1 _ _ (hBedge_skew a ha μ hμ) d q hq,
        (hLocalLi a ha μ hμ).2.2.2.1 (-1) (B_edge a μ) d q hq]
    have hSkewFlat : f1ZEqOn W_i (f1ZAdjoint 1 (B_flat a μ)) (f1ZSmul (-1) (B_flat a μ)) := by
      intro d q hq
      dsimp only [B_flat]
      rw [(vAdjoint_add_sub hF1 hSubA hLiBea).1 d q hq]
      unfold f1ZAdd
      rw [(vAdjoint_add_sub hF1 hB1a hψB0a).2 d q hq]
      unfold f1ZSub
      rw [hS1 d q hq, hSψ0 d q hq, hSLe d q hq]; unfold f1ZSmul; ring
    exact ⟨hSkewFlat, fun hVan => ⟨vFamily_eval₂ hBflat_fam ha hμ, hSkewFlat, hVan⟩⟩
  · intro μ hμ m P hP
    have hPconst : f4FamilyIsAnalytic m A Y_in (fun _ => P) := vFamily_const hA hP
    obtain ⟨hFam, hKder, hψder⟩ := hMovLeib μ hμ m (fun _ => P) hPconst
    have h0Y : ∀ a : ℂ, f1ZEqOn Y_in (fun d y p => deriv (fun _ : ℂ => P d y p) a) f1ZZero :=
      fun _ _ _ _ => by simp [f1ZZero]
    have hK0 : ∀ a ∈ A, f1ZEqOn X_eval (K a μ (fun d y p => deriv (fun _ : ℂ => P d y p) a)) f1ZZero := by
      intro a ha
      have h1 := (hLocalKe a ha μ hμ).1 _ _ (h0Y a)
      have hz : f1ZZero = f1ZSmul 0 f1ZOne := by funext e y p; simp [f1ZZero, f1ZSmul]
      intro e z hz'
      rw [h1 e z hz', hz, (hLocalKe a ha μ hμ).2.2.2.1 0 f1ZOne e z hz']; simp [f1ZSmul]
    have hψ0 : ∀ a ∈ A, f1ZEqOn W_i (ψ a μ (fun d y p => deriv (fun _ : ℂ => P d y p) a)) f1ZZero := by
      intro a ha
      have h1 := (hψLoc a ha μ hμ).1 _ _ (h0Y a)
      have hz : f1ZZero = f1ZSmul 0 f1ZOne := by funext e y p; simp [f1ZZero, f1ZSmul]
      intro e z hz'
      rw [h1 e z hz', hz, (hψLoc a ha μ hμ).2.2.2.1 0 f1ZOne e z hz']; simp [f1ZSmul]
    refine ⟨hFam, fun a ha q hq d => ?_, fun a ha q hq d => ?_⟩
    · have hd := hKder a ha q hq d
      rw [hK0 a ha d q hq] at hd
      simpa only [f1ZZero, zero_sub] using hd
    · have hd := hψder a ha q hq d
      rw [hψ0 a ha d q hq] at hd
      simpa only [f1ZZero, add_zero] using hd

/-! ### Section 8: Clause (5) — Composition of Moving-Input Leibniz Quantizers -/

private theorem clause5 (hF1 : T_f_1_local_model_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω : Set E) (U1 U2 U3 : Set F1PhasePt)
    (k1 k2 : ℂ → E → F1ZSym → F1ZSym)
    (E1 E2 : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (A1 A2 : ℂ → E → F1ZSym)
    (hD : IsOpen D_t) (hΩ : IsOpen Ω)
    (_hU1 : IsOpen U1) (_hU1c : f1IsConic U1) (_hU1s : U1 ⊆ f1ConicSector)
    (_hU2 : IsOpen U2) (_hU2c : f1IsConic U2) (_hU2s : U2 ⊆ f1ConicSector)
    (_hU3 : IsOpen U3) (_hU3c : f1IsConic U3) (_hU3s : U3 ⊆ f1ConicSector)
    (hLoc : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap U2 U3 (k1 s μ) (E1 s μ) ∧ f1IsLocalOpMap U1 U2 (k2 s μ) (E2 s μ))
    (hk1Fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U2 Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U3 (fun x => k1 x.1 x.2 (Q x)))
    (hk2Fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U2 (fun x => k2 x.1 x.2 (Q x)))
    (hA1Fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => A1 x.1 x.2))
    (hA2Fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U2 (fun x : ℂ × E => A2 x.1 x.2))
    (hAskew : ∀ s ∈ D_t, ∀ μ ∈ Ω,
      f1ZEqOn U3 (f1ZAdjoint 1 (A1 s μ)) (f1ZSmul (-1) (A1 s μ)) ∧
      f1ZEqOn U2 (f1ZAdjoint 1 (A2 s μ)) (f1ZSmul (-1) (A2 s μ)))
    (hk1Leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U2 Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      ∀ s ∈ D_t, ∀ q ∈ U3, ∀ d : ℤ,
        HasDerivAt (fun u => k1 u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (A1 s μ) (k1 s μ (Q s)) d q.1 q.2 + k1 s μ (Q' s) d q.1 q.2) s)
    (hk2Leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U1 Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      ∀ s ∈ D_t, ∀ q ∈ U2, ∀ d : ℤ,
        HasDerivAt (fun u => k2 u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (A2 s μ) (k2 s μ (Q s)) d q.1 q.2 + k2 s μ (Q' s) d q.1 q.2) s) :
    let k12 : ℂ → E → F1ZSym → F1ZSym := fun s μ Q => k1 s μ (k2 s μ Q)
    let A12 : ℂ → E → F1ZSym := fun s μ => f1ZAdd (A1 s μ) (k1 s μ (A2 s μ))
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => A12 x.1 x.2) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn U3 (f1ZAdjoint 1 (A12 s μ)) (f1ZSmul (-1) (A12 s μ))) ∧
    (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U3 (fun x => k12 x.1 x.2 (Q x))) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U1 Q →
      let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
      f4FamilyIsAnalytic m D_t U3 (fun s => k12 s μ (Q s)) ∧
      ∀ s ∈ D_t, ∀ q ∈ U3, ∀ d : ℤ,
        HasDerivAt (fun u => k12 u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (A12 s μ) (k12 s μ (Q s)) d q.1 q.2 + k12 s μ (Q' s) d q.1 q.2) s) := by
  dsimp only
  let k12 : ℂ → E → F1ZSym → F1ZSym := fun s μ Q => k1 s μ (k2 s μ Q)
  let A12 : ℂ → E → F1ZSym := fun s μ => f1ZAdd (A1 s μ) (k1 s μ (A2 s μ))
  have hk1A2 : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => k1 x.1 x.2 (A2 x.1 x.2)) :=
    hk1Fam 1 _ hA2Fam
  have hA12Fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => A12 x.1 x.2) :=
    vFamily_add hA1Fam hk1A2
  have hA12Skew : ∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn U3 (f1ZAdjoint 1 (A12 s μ)) (f1ZSmul (-1) (A12 s μ)) := by
    intro s hs μ hμ d q hq
    have hA1a := vFamily_eval₂ hA1Fam hs hμ
    have hA2a := vFamily_eval₂ hA2Fam hs hμ
    have hk1A2a := vFamily_eval₂ (F := fun s μ => k1 s μ (A2 s μ)) hk1A2 hs hμ
    dsimp only [A12]
    rw [(vAdjoint_add_sub hF1 hA1a hk1A2a).1 d q hq]
    unfold f1ZAdd
    rw [(hAskew s hs μ hμ).1 d q hq,
      ← (hLoc s hs μ hμ).1.2.2.2.2.2.2 1 (A2 s μ) hA2a d q hq,
      (hLoc s hs μ hμ).1.1 _ _ (hAskew s hs μ hμ).2 d q hq,
      (hLoc s hs μ hμ).1.2.2.2.1 (-1) (A2 s μ) d q hq]
    unfold f1ZSmul; ring
  have hk12Fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 Q →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) U3 (fun x => k12 x.1 x.2 (Q x)) :=
    fun m Q hQ => hk1Fam m _ (hk2Fam m Q hQ)
  refine ⟨hA12Fam, hA12Skew, hk12Fam, ?_⟩
  intro μ hμ m Q hQ
  let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
  have hQ_ext : f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 (fun x : ℂ × E => Q x.1) :=
    vFamily_comp (g := Prod.fst) hQ (hD.prod hΩ)
      (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x) (fun _ hx => hx.1)
  have hR_fam : f4FamilyIsAnalytic m D_t U2 (fun s => k2 s μ (Q s)) :=
    vFamily_comp (g := fun s : ℂ => (s, μ)) (hk2Fam m _ hQ_ext) hD
      (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
  have h12_fam : f4FamilyIsAnalytic m D_t U3 (fun s => k12 s μ (Q s)) :=
    vFamily_comp (g := fun s : ℂ => (s, μ)) (hk12Fam m _ hQ_ext) hD
      (fun _ _ => analyticAt_id.prod analyticAt_const) (fun s hs => ⟨hs, hμ⟩)
  refine ⟨h12_fam, ?_⟩
  intro s hs q hq d
  have hR'Eq : f1ZEqOn U2 (fun e y p => deriv (fun u => k2 u μ (Q u) e y p) s)
      (f1ZAdd (f1ZComm 1 m (A2 s μ) (k2 s μ (Q s))) (k2 s μ (Q' s))) := fun e z hz =>
    (hk2Leib μ hμ m Q hQ s hs z hz e).deriv
  have hd1 := hk1Leib μ hμ m (fun u => k2 u μ (Q u)) hR_fam s hs q hq d
  change HasDerivAt (fun u => k12 u μ (Q u) d q.1 q.2)
    (f1ZComm 1 m (A1 s μ) (k12 s μ (Q s)) d q.1 q.2 +
      k1 s μ (fun e y p => deriv (fun u => k2 u μ (Q u) e y p) s) d q.1 q.2) s at hd1
  have hA1a := vFamily_eval₂ hA1Fam hs hμ
  have hA2a := vFamily_eval₂ hA2Fam hs hμ
  have hk1A2a := vFamily_eval₂ (F := fun s μ => k1 s μ (A2 s μ)) hk1A2 hs hμ
  have hRa := vFamily_eval hR_fam hs
  have hStep : k1 s μ (fun e y p => deriv (fun u => k2 u μ (Q u) e y p) s) d q.1 q.2 =
      f1ZComm 1 m (k1 s μ (A2 s μ)) (k12 s μ (Q s)) d q.1 q.2 + k12 s μ (Q' s) d q.1 q.2 := by
    rw [(hLoc s hs μ hμ).1.1 _ _ hR'Eq d q hq, (hLoc s hs μ hμ).1.2.2.1 _ _ d q hq]
    unfold f1ZAdd
    rw [vMap_comm (hLoc s hs μ hμ).1 hA2a hRa d q hq]
  have hCommAdd := vComm_add_left hF1 (T := k12 s μ (Q s)) (n := m) hA1a hk1A2a d q hq
  rw [hStep] at hd1
  have hVal : f1ZComm 1 m (A1 s μ) (k12 s μ (Q s)) d q.1 q.2 +
      (f1ZComm 1 m (k1 s μ (A2 s μ)) (k12 s μ (Q s)) d q.1 q.2 + k12 s μ (Q' s) d q.1 q.2) =
      f1ZComm 1 m (A12 s μ) (k12 s μ (Q s)) d q.1 q.2 + k12 s μ (Q' s) d q.1 q.2 := by
    dsimp only [A12]; rw [hCommAdd]; unfold f1ZAdd; ring
  rwa [hVal] at hd1

/-! ### Section 9: Main Theorem Assembly -/

theorem S_h_3_variable_edge_h2_derivative_v1_v1
    (hH2 : T_h_2_local_contact_quantization_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_v1)
    (hCauchy : T_holo_fderiv_cauchy_bound)
    (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1)
    (hInv : T_f_4_transport_inv_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    T_h_3_variable_edge_h2_derivative_v1 :=
  ⟨clause1 hF1 hCauchy,
   clause2 hH2 hF1 hCauchy,
   clause3 hH2 hF8 hF1 hCauchy,
   clause4 hLeibniz hInv hF6 hF1 hCauchy,
   clause5 hF1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
