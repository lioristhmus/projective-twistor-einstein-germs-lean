module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parameter_triple_associator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_5_negative_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound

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
# Proof of Parameter-Dependent Triple Associator via `D(t) D(0)^{-1}`
(`S_h_3_parameter_triple_associator_v1_v1`)

Strategy:
1. Establish Clause (1) (`B_{ki} = -φ_{ki}(B_{ik})`) by differentiating `φ_{ik}(φ_{ki}(P)) = P`
   and applying `φ_{ki}` on the left.
2. Establish Clause (2) by proving `∂_t (D(t) P) = [R(t), D(t) P]`, deducing `R ∈ F_{-1}` from
   trivial principal symbol action on `y_s` + Euler homogeneity + skewness, integrating
   `V' = R V`, `V(0) = 1` via `T_f_5_negative_unit_v1`, equating `D(t)(C_0^* P C_0)` with
   `V(t) P V(t)^*` via `T_f_6_tube_transport_v1` Clause (1), substituting `P = C_0 Q C_0^*` to
   obtain `D(t) Q = (V(t) C_0) Q (V(t) C_0)^*`, and identifying `V(t) C_0 = C_sup(t)` via
   `T_f_8_relative_normalized_inner_v1` centrality rigidity (Clause 5a).
3. Establish Clause (3) by applying `T_f_8_relative_normalized_inner_v1` Clause (7) and transferring
   joint holomorphy, compact-uniform Gevrey-1 bounds, and finite parameter jets (`f4ParamJet`)
   via centrality rigidity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology BigOperators

/-! ### Section 1: Directional Derivatives, Product Derivative Rule, and Family Closure -/

private def aDirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def aDirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def aDirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private lemma aDY_eq (i : Fin 3) : f1DY i = aDirD (aDirY i) := rfl
private lemma aDP_eq (i : Fin 3) : f1DP i = aDirD (aDirP i) := rfl

private theorem aDirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : EqOn f g U) : EqOn (aDirD v f) (aDirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  unfold aDirD; rw [hev.fderiv_eq]

private theorem aDirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : EqOn f g U) : EqOn ((aDirD v)^[n] f) ((aDirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]; exact ih (aDirD_congr v hU hfg) hq

private theorem aDirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (aDirD v f) U :=
  fun q hq => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf q hq).fderiv

private theorem aDirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ ((aDirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact aDirD_analyticOnNhd v ih

private theorem aIterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  aDirD_iter_analyticOnNhd (aDirY 2) (α 2)
    (aDirD_iter_analyticOnNhd (aDirY 1) (α 1) (aDirD_iter_analyticOnNhd (aDirY 0) (α 0) hf))

private theorem aJointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => aDirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hEq : EqOn (fun x : E × F1PhasePt => aDirD v (fun z => F (x.1, z)) x.2)
      (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) := by
    intro x hx
    let ι : F1PhasePt → E × F1PhasePt := fun z => (x.1, z)
    have hcomp := (hF x hx).differentiableAt.hasFDerivAt.comp (f := ι) x.2
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))
    unfold aDirD; change fderiv ℂ (F ∘ ι) x.2 v = _; rw [hcomp.fderiv]; rfl
  have hAna : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr
    (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem aJointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (aDirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have hEq : (fun x : E × F1PhasePt => (aDirD v)^[n + 1] (fun z => F (x.1, z)) x.2) =
        fun x => (aDirD v)^[n] (fun z => aDirD v (fun w => F (x.1, w)) z) x.2 := by
      ext x; exact Function.iterate_succ_apply (aDirD v) n (fun z => F (x.1, z)) ▸ rfl
    rw [hEq]; exact ih (aJointDirD_analyticOnNhd v hΩ hU hF)

private theorem aJointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  aJointDirD_iter_analyticOnNhd (aDirY 2) (α 2) hΩ hU
    (aJointDirD_iter_analyticOnNhd (aDirY 1) (α 1) hΩ hU
      (aJointDirD_iter_analyticOnNhd (aDirY 0) (α 0) hΩ hU hF))

private theorem aJointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  aJointDirD_iter_analyticOnNhd (aDirP 2) (β 2) hΩ hU
    (aJointDirD_iter_analyticOnNhd (aDirP 1) (β 1) hΩ hU
      (aJointDirD_iter_analyticOnNhd (aDirP 0) (β 0) hΩ hU hF))

private theorem aDeriv_dirD_comm (v : F1PhasePt) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => aDirD v (fun z => F (τ, z)) q)
        (aDirD v (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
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
  have h1 : ∀ τ ∈ D, ∀ z ∈ U, aDirD v (fun w => F (τ, w)) z = fderiv ℂ F (τ, z) u2 := by
    intro τ hτ z hz
    let ι : F1PhasePt → ℂ × F1PhasePt := fun w => (τ, w)
    have hcomp := (hF (τ, z) ⟨hτ, hz⟩).differentiableAt.hasFDerivAt.comp (f := ι) z
      ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    unfold aDirD; change fderiv ℂ (F ∘ ι) z v = _; rw [hcomp.fderiv]; rfl
  have h2 : ∀ z ∈ U, deriv (fun τ => F (τ, z)) a = fderiv ℂ F (a, z) u1 := by
    intro z hz
    let ι : ℂ → ℂ × F1PhasePt := fun τ => (τ, z)
    have hι : HasDerivAt ι u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a z)
    exact ((hF (a, z) ⟨ha, hz⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt a hι).deriv
  have hRHS : aDirD v (fun z => deriv (fun τ => F (τ, z)) a) q =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    rw [aDirD_congr v hU h2 hq]
    let ι : F1PhasePt → ℂ × F1PhasePt := fun z => (a, z)
    have hana : AnalyticAt ℂ (fun x => fderiv ℂ F x u1) (a, q) :=
      ((ContinuousLinearMap.apply ℂ ℂ u1).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
    have hcomp := hana.differentiableAt.hasFDerivAt.comp (f := ι) q
      ((hasFDerivAt_const a q).prodMk (hasFDerivAt_id q))
    unfold aDirD; change fderiv ℂ ((fun x => fderiv ℂ F x u1) ∘ ι) q v = _; rw [hcomp.fderiv]; rfl
  rw [hRHS, ← hsym]
  have hana2 : AnalyticAt ℂ (fun x => fderiv ℂ F x u2) (a, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ u2).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
  have hι : HasDerivAt (fun τ : ℂ => (τ, q)) u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a q)
  have hd := hana2.differentiableAt.hasFDerivAt.comp_hasDerivAt a hι
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => h1 τ hτ q hq)

private theorem aDeriv_dirD_iter_comm (v : F1PhasePt) (m : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => (aDirD v)^[m] (fun z => F (τ, z)) q)
        ((aDirD v)^[m] (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
  induction m generalizing F with
  | zero =>
    intro a ha q hq
    exact ((hF (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  | succ m ih =>
    intro a ha q hq
    simp only [Function.iterate_succ_apply]
    have h1 := ih (aJointDirD_analyticOnNhd v hD hU hF) a ha q hq
    have hEq : EqOn (fun z => deriv (fun τ => aDirD v (fun w => F (τ, w)) z) a)
        (fun z => aDirD v (fun w => deriv (fun τ => F (τ, w)) a) z) U := fun z hz =>
      (aDeriv_dirD_comm v hD hU hF a ha z hz).deriv
    rwa [aDirD_iter_congr v m hU hEq hq] at h1

private theorem aHasDerivAt_iterY (α : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterY α (fun z => F (τ, z)) q) (f1IterY α F' q) a := by
  intro q hq
  have h0 := aJointDirD_iter_analyticOnNhd (aDirY 0) (α 0) hD hU hF
  have h1 := aJointDirD_iter_analyticOnNhd (aDirY 1) (α 1) hD hU h0
  have hd2 := aDeriv_dirD_iter_comm (aDirY 2) (α 2) hD hU h1 a ha q hq
  have hEq1 : EqOn (fun z => deriv (fun τ => (aDirD (aDirY 1))^[α 1]
        (fun w => (aDirD (aDirY 0))^[α 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (aDirD (aDirY 1))^[α 1] (fun w => (aDirD (aDirY 0))^[α 0] F' w) z) U := fun z hz => by
    have hstep1 := (aDeriv_dirD_iter_comm (aDirY 1) (α 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine aDirD_iter_congr (aDirY 1) (α 1) hU (fun w hw => ?_) hz
    rw [(aDeriv_dirD_iter_comm (aDirY 0) (α 0) hD hU hF a ha w hw).deriv]
    exact aDirD_iter_congr (aDirY 0) (α 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterY; simp only [aDY_eq]
  rwa [aDirD_iter_congr (aDirY 2) (α 2) hU hEq1 hq] at hd2

private theorem aHasDerivAt_iterP (β : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U))
    {F' : F1PhasePt → ℂ} {a : ℂ} (ha : a ∈ D)
    (hF' : ∀ z ∈ U, HasDerivAt (fun τ => F (τ, z)) (F' z) a) :
    ∀ q ∈ U, HasDerivAt (fun τ => f1IterP β (fun z => F (τ, z)) q) (f1IterP β F' q) a := by
  intro q hq
  have h0 := aJointDirD_iter_analyticOnNhd (aDirP 0) (β 0) hD hU hF
  have h1 := aJointDirD_iter_analyticOnNhd (aDirP 1) (β 1) hD hU h0
  have hd2 := aDeriv_dirD_iter_comm (aDirP 2) (β 2) hD hU h1 a ha q hq
  have hEq1 : EqOn (fun z => deriv (fun τ => (aDirD (aDirP 1))^[β 1]
        (fun w => (aDirD (aDirP 0))^[β 0] (fun u => F (τ, u)) w) z) a)
      (fun z => (aDirD (aDirP 1))^[β 1] (fun w => (aDirD (aDirP 0))^[β 0] F' w) z) U := fun z hz => by
    have hstep1 := (aDeriv_dirD_iter_comm (aDirP 1) (β 1) hD hU h0 a ha z hz).deriv
    dsimp only at hstep1 ⊢; rw [hstep1]
    refine aDirD_iter_congr (aDirP 1) (β 1) hU (fun w hw => ?_) hz
    rw [(aDeriv_dirD_iter_comm (aDirP 0) (β 0) hD hU hF a ha w hw).deriv]
    exact aDirD_iter_congr (aDirP 0) (β 0) hU (fun u hu => (hF' u hu).deriv) hw
  unfold f1IterP; simp only [aDP_eq]
  rwa [aDirD_iter_congr (aDirP 2) (β 2) hU hEq1 hq] at hd2

private theorem aHasDerivAt_ZProd {D : Set ℂ} {U : Set F1PhasePt} {m n : ℤ}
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
    have hP := aHasDerivAt_iterP α hD hU (hF.2.2.2.2 r).1 ha
      (fun z hz => hdF (m - (r : ℤ)) (by omega) z hz) q hq
    have hY := aHasDerivAt_iterY α hD hU (hG.2.2.2.2 s).1 ha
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

private theorem aFamily_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem aFamily_eval₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D_t : Set ℂ} {Ω : Set E} {U : Set F1PhasePt} {F : ℂ → E → F1ZSym}
    (hF : f4FamilyIsAnalytic m (D_t ×ˢ Ω) U (fun x : ℂ × E => F x.1 x.2))
    {t : ℂ} (ht : t ∈ D_t) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (F t μ) :=
  aFamily_eval (F := fun x : ℂ × E => F x.1 x.2) hF (x := (t, μ)) ⟨ht, hμ⟩

private theorem aZ_restrict {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hU' : IsOpen U') (hUc' : f1IsConic U') (hSub : U' ⊆ U) :
    f1ZIsAnalytic m U' P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hU', hUc',
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq => (hP.2.2.2.1 r).2 q (hSub hq)⟩,
   fun K hK hKU' => hP.2.2.2.2 K hK (hKU'.trans hSub)⟩

private theorem aFamily_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem aFamily_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem aFamily_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem aFamily_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem aFamily_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem aFamily_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem aFamily_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSub (F x) (G x)) := by
  have heq : (fun x => f1ZSub (F x) (G x)) = fun x => f1ZAdd (F x) (f1ZSmul (-1) (G x)) := by
    funext x d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [heq]; exact aFamily_add hF (aFamily_smul (-1) hG)

private lemma aSucc_le_two_pow (r : ℕ) : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
  have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := fun n => by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
      linarith
  exact_mod_cast hnat r

private theorem aFamily_drop_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFil : ∀ x ∈ Ω, f1InFiltration (m - 1) U (F x)) :
    f4FamilyIsAnalytic (m - 1) Ω U F := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1, hFil, fun r => ⟨?_, ?_⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  · have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have hpeq : (fun x : E × F1PhasePt => F x.1 ((m - 1 : ℤ) - r) x.2.1 x.2.2) =
        fun x : E × F1PhasePt => F x.1 (m - ((r + 1 : ℕ) : ℤ)) x.2.1 x.2.2 := by
      funext x; rw [hsub]
    rw [hpeq]; exact (hF.1.2.2.2.2 (r + 1)).1
  · intro x hx q hq c hc
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    simpa only [f1ZPiece, hsub] using (hF.1.2.2.2.2 (r + 1)).2 x hx q hq c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSΩ hK hKU
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity,
      fun x hx => ⟨by positivity, by positivity, fun r q hq => ?_⟩⟩
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have h1 := (hG x hx).2.2 (r + 1) q hq
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hpow2 := aSucc_le_two_pow r
    change ‖F x ((m - 1 : ℤ) - r) q.1 q.2‖ ≤ _
    rw [hsub]
    calc
      ‖F x (m - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by rw [hfac]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by gcongr
      _ = (2 * M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [mul_pow, pow_succ A, pow_succ (2 : ℝ)]; ring

/-! ### Section 2: 6D Cauchy Polydisc Estimates and Product Closure -/

private theorem aDirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (aDirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => aDirD v f (q + z • v) := by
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
    exact ih (aDirD_analyticOnNhd v hf) q hq

private theorem aCauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(aDirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [aDirD_iter_eq_iteratedDeriv v n hU hf q hq]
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

private theorem aCauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY rP M : ℝ}
    (hrY : 0 < rY) (hrP : 0 < rP)
    (hsub : Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP, ‖f z‖ ≤ M)
    (α β : Fin 3 → ℕ) :
    ‖f1IterP β (f1IterY α f) q‖ ≤
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
  have hstepY : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rY,
        w + z • aDirY i ∈ U ∧ ‖g (w + z • aDirY i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DY i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rY ^ n := fun i S g C n hg hSw w hw =>
    aCauchy_1D_dir (aDirY i) n hU hg hrY (fun z hz => (hSw w hw z hz).1) (fun z hz => (hSw w hw z hz).2)
  have hstepP : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rP,
        w + z • aDirP i ∈ U ∧ ‖g (w + z • aDirP i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DP i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rP ^ n := fun i S g C n hg hSw w hw =>
    aCauchy_1D_dir (aDirP i) n hU hg hrP (fun z hz => (hSw w hw z hz).1) (fun z hz => (hSw w hw z hz).2)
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
    have hw_mem : w + z • aDirY 0 ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP :=
      ⟨hmemBallY _ (by simp [aDirY, hw.1, hz']) (by simp [aDirY, hw.2.1])
        (by simp [aDirY, hw.2.2.1]), by simpa [aDirY] using hw.2.2.2⟩
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    refine hstepY 1 S1 _ _ (α 1) (aDirD_iter_analyticOnNhd (aDirY 0) (α 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • aDirY 1 ∈ S0 :=
      ⟨by simp [aDirY, hw.1], by simp [aDirY, hw.2.1, hz'],
        by simp [aDirY, hw.2.2.1], by simpa [aDirY] using hw.2.2.2⟩
    exact ⟨hsub ⟨hmemBallY _ (by simp [hwS0.1, hrY.le]) hwS0.2.1 hwS0.2.2.1, hwS0.2.2.2⟩, hY0 _ hwS0⟩
  have hY2 : ∀ w ∈ S2, ‖f1IterY α f w‖ ≤
      ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := by
    refine hstepY 2 S2 _ _ (α 2)
      (aDirD_iter_analyticOnNhd (aDirY 1) (α 1) (aDirD_iter_analyticOnNhd (aDirY 0) (α 0) hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS1 : w + z • aDirY 2 ∈ S1 :=
      ⟨by simp [aDirY, hw.1], by simp [aDirY, hw.1], by simp [aDirY, hw.1, hz'],
        by simpa [aDirY] using hw.2⟩
    exact ⟨hsub ⟨hmemBallY _ (by simp [hwS1.1, hrY.le]) (by simp [hwS1.2.1, hrY.le]) hwS1.2.2.1,
      hwS1.2.2.2⟩, hY1 _ hwS1⟩
  have hP0 : ∀ w ∈ S3, ‖(f1DP 0)^[β 0] (f1IterY α f) w‖ ≤
      (((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    refine hstepP 0 S3 _ _ (β 0) (aIterY_analyticOnNhd α hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS2 : w + z • aDirP 0 ∈ S2 :=
      ⟨by simpa [aDirP] using hw.1, hmemBallP _ (by simp [aDirP, hw.2.1, hz'])
        (by simp [aDirP, hw.2.2.1]) (by simp [aDirP, hw.2.2.2])⟩
    exact ⟨hsub ⟨by rw [hwS2.1]; exact Metric.mem_closedBall_self hrY.le, hwS2.2⟩, hY2 _ hwS2⟩
  have hP1 : ∀ w ∈ S4, ‖(f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1IterY α f)) w‖ ≤
      ((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    refine hstepP 1 S4 _ _ (β 1)
      (aDirD_iter_analyticOnNhd (aDirP 0) (β 0) (aIterY_analyticOnNhd α hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS3 : w + z • aDirP 1 ∈ S3 :=
      ⟨by simpa [aDirP] using hw.1, by simp [aDirP, hw.2.1],
        by simp [aDirP, hw.2.2.1, hz'], by simp [aDirP, hw.2.2.2]⟩
    exact ⟨hsub ⟨by rw [hwS3.1]; exact Metric.mem_closedBall_self hrY.le,
      hmemBallP _ (by simp [hwS3.2.1, hrP.le]) hwS3.2.2.1 hwS3.2.2.2⟩, hP0 _ hwS3⟩
  have hP2 : ‖f1IterP β (f1IterY α f) q‖ ≤
      (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine hstepP 2 {q} _ _ (β 2)
      (aDirD_iter_analyticOnNhd (aDirP 1) (β 1)
        (aDirD_iter_analyticOnNhd (aDirP 0) (β 0) (aIterY_analyticOnNhd α hf)))
      (fun w hw z hz => ?_) q rfl
    rw [Set.mem_singleton_iff.mp hw]
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS4 : q + z • aDirP 2 ∈ S4 :=
      ⟨by simp [aDirP], by simp [aDirP], by simp [aDirP], by simp [aDirP, hz']⟩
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
  linarith

private theorem aCompact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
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

private theorem aCompact_complex_buffer {D S : Set ℂ} (hD : IsOpen D)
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

private theorem aMultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (α 0 + α 1 + α 2).factorial := by
  unfold f1MultiFact
  have h1 : (α 0).factorial * (α 1).factorial ≤ (α 0 + α 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (α 0) (α 1))
  have h2 : (α 0 + α 1).factorial * (α 2).factorial ≤ (α 0 + α 1 + α 2).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (α 0 + α 1) (α 2))
  exact le_trans (Nat.mul_le_mul_right _ h1) h2

private theorem aFact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

private theorem aMultiSum_count_le (k : ℕ) :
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

private theorem aMultiSum_norm_le (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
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
    _ ≤ (3 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right (aMultiSum_count_le k) hB

private theorem aToDrop_prod (m n : ℤ) (P Q : F1ZSym) :
    f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
  ext r y p
  unfold f1ToDrop f1ZProd f1OfDrop
  simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]; rfl

private theorem aFamily_prod (hF1 : T_f_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    {U : Set F1PhasePt} {m n : ℤ} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hQ : f4FamilyIsAnalytic n Ω U Q) :
    f4FamilyIsAnalytic (m + n) Ω U (fun a => f1ZProd m n (P a) (Q a)) := by
  have hPW : ∀ a ∈ Ω, f1ZIsAnalytic (m + n) U (f1ZProd m n (P a) (Q a)) := fun a ha =>
    (hF1.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 U m n (P a) (Q a)
      (aFamily_eval hP ha) (aFamily_eval hQ ha)
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun a ha => (hPW a ha).1, ?_⟩, ?_⟩
  · intro k
    refine ⟨?_, fun a ha => ((hPW a ha).2.2.2.1 k).2⟩
    have heq (a : E) (q : F1PhasePt) :
        f1ZProd m n (P a) (Q a) (m + n - k) q.1 q.2 =
          f1DropProd (f1ToDrop m (P a)) (f1ToDrop n (Q a)) k q.1 q.2 :=
      congrFun (congrFun (congrFun (aToDrop_prod m n (P a) (Q a)) k) q.1) q.2
    simp only [heq, f1DropProd, f1MultiSum]
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun s _ =>
      Finset.analyticOnNhd_fun_sum _ fun j _ => Finset.analyticOnNhd_fun_sum _ fun l _ => ?_
    exact (analyticOnNhd_const.mul (aJointIterP_analyticOnNhd _ hP.1.1 hP.1.2.1
      (hP.1.2.2.2.2 r).1)).mul (aJointIterY_analyticOnNhd _ hQ.1.1 hQ.1.2.1 (hQ.1.2.2.2.2 s).1)
  · intro S K hS hSΩ hK hKU
    obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := aCompact_polydisc_buffer hP.1.2.1 hK hKU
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
    have hp := aFamily_eval hP (hSΩ ha)
    have hq' := aFamily_eval hQ (hSΩ ha)
    have hbP := (hBP a ha).2.2
    have hbQ := (hBQ a ha).2.2
    intro k q hq
    rw [aToDrop_prod]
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
          have h0 := aCauchy_6D hp.2.1 (hp.2.2.2.1 r).1 hρ hρ hqsub
            (fun z hz => hbP r z (hbuf q hq hz)) ![0, 0, 0] α
          have hIter0 : f1IterY ![0, 0, 0] (f1Piece (f1ToDrop m (P a)) r) = f1Piece (f1ToDrop m (P a)) r := rfl
          rw [hIter0, hα] at h0; simpa [f1MultiFact] using h0
        have hQbound : ‖f1IterY α (f1Piece (f1ToDrop n (Q a)) s) q‖ ≤
            (MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
          have h0 := aCauchy_6D hp.2.1 (hq'.2.2.2.1 s).1 hρ hρ hqsub
            (fun z hz => hbQ s z (hbuf q hq hz)) α ![0, 0, 0]
          have hIter0 : f1IterP ![0, 0, 0] (f1IterY α (f1Piece (f1ToDrop n (Q a)) s)) =
              f1IterY α (f1Piece (f1ToDrop n (Q a)) s) := rfl
          rw [hIter0, hα] at h0; simpa [f1MultiFact] using h0
        have hα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
          unfold f1MultiFact
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            (Nat.factorial_pos _)
        have hfact_le : (r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
          have h1 : f1MultiFact α ≤ d.factorial := by rw [← hα]; exact aMultiFact_le_len_fact α
          have h2 : r.factorial * s.factorial * d.factorial ≤ k.factorial := by
            have ha' := aFact_mul_le r s
            have hb' := aFact_mul_le (r + s) d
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
      have hms := aMultiSum_norm_le d _ _ (by positivity) hbound_α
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
            mul_le_mul_of_nonneg_right (aMultiSum_count_le k) (by positivity)
      _ = MP * MQ * A ^ k * (k.factorial : ℝ) := by
            rw [div_pow]
            have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h3ne]

private theorem aAnalytic_coeff {A : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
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

private theorem aTimeDeriv_family (hCauchy : T_holo_fderiv_cauchy_bound)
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
      have hd := ((aAnalytic_coeff hP ha hq (m - r)).differentiableAt.hasDerivAt).const_mul (c ^ (m - r))
      have hev : (fun u => P u (m - r) q.1 (c • q.2)) =ᶠ[𝓝 a]
          fun u => c ^ (m - r) * P u (m - r) q.1 q.2 :=
        Filter.eventually_of_mem (hD.mem_nhds ha) fun u hu => (hP.1.2.2.2.2 r).2 u hu q hq c hc
      exact (hd.congr_of_eventuallyEq hev).deriv
  · intro S K hS hSD hK hKU
    obtain ⟨δ, S', hδ, hS', hS'D, hbuf⟩ := aCompact_complex_buffer hD hS hSD
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S' K hS' hS'D hK hKU
    refine ⟨M / δ, A, div_nonneg hM hδ.le, hA, fun a ha => ⟨div_nonneg hM hδ.le, hA, fun r q hq => ?_⟩⟩
    let f : ℂ → ℂ := fun u => P u (m - r) q.1 q.2
    have hf_ana : AnalyticOnNhd ℂ f D := fun u hu => aAnalytic_coeff hP hu (hKU hq) (m - r)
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

/-! ### Section 3: Algebraic, Star-Domain, and Unitary Centrality Helpers -/

private theorem aBall_star {R : ℝ} (hR : 0 < R) : f4IsStarTimeDom (Metric.ball (0 : ℂ) R) := by
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hR, fun t ht σ hσ => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hσ.1]
  have ht' : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
  calc
    σ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg t)
    _ = ‖t‖ := one_mul _
    _ < R := ht'

private theorem aCoord_analytic {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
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

private theorem aMap_sub {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E) (P Q : F1ZSym) :
    f1ZEqOn W (T (f1ZSub P Q)) (f1ZSub (T P) (T Q)) := by
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  intro d q hq
  rw [he, h.2.2.1 P _ d q hq]
  simp only [f1ZSub, f1ZAdd, h.2.2.2.1 (-1) Q d q hq, f1ZSmul, neg_one_mul, sub_eq_add_neg]

private theorem aMap_comm {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E)
    {m n : ℤ} {P Q : F1ZSym} (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn W (T (f1ZComm m n P Q)) (f1ZComm m n (T P) (T Q)) := by
  intro d q hq
  unfold f1ZComm
  rw [aMap_sub h _ _ d q hq]
  simp only [f1ZSub, h.2.2.2.2.2.1 m n P Q hP hQ d q hq, h.2.2.2.2.2.1 n m Q P hQ hP d q hq]

private theorem aCongr_comm (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    (hW : IsOpen W) {m n : ℤ} {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn W P P') (hQ : f1ZEqOn W Q Q') :
    f1ZEqOn W (f1ZComm m n P Q) (f1ZComm m n P' Q') := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have h1 := hZP.1 W hW m n P P' Q Q' hP hQ
  have h2 := hZP.1 W hW n m Q Q' P P' hQ hP
  intro d q hq; simp only [f1ZComm, f1ZSub, h1 d q hq, h2 d q hq]

private theorem aComm_add_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {P Q T : F1ZSym}
    (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZComm m n (f1ZAdd P Q) T) (f1ZAdd (f1ZComm m n P T) (f1ZComm m n Q T)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hL := hZP.2.2.2.2.2.1 m n W hP.2.1 P Q T (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ.2.2.2.1 r).1)
  have hR := hZP.2.2.2.2.2.2.1 n m W hP.2.1 T P Q (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ.2.2.2.1 r).1)
  intro d q hq; simp only [f1ZComm, f1ZSub, f1ZAdd, hL d q hq, hR d q hq]; ring

private theorem aComm_smul_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} (c : ℂ) {P T : F1ZSym} (hP : f1ZIsAnalytic m W P) :
    f1ZEqOn W (f1ZComm m n (f1ZSmul c P) T) (f1ZSmul c (f1ZComm m n P T)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hL := hZP.2.2.2.2.2.2.2.1 m n W hP.2.1 c P T (fun r => (hP.2.2.2.1 r).1)
  have hR := hZP.2.2.2.2.2.2.2.2.1 n m W hP.2.1 c T P (fun r => (hP.2.2.2.1 r).1)
  intro d q hq; simp only [f1ZComm, f1ZSub, f1ZSmul, hL d q hq, hR d q hq]; ring

private theorem aComm_sub_right (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {R P Q : F1ZSym} (hP : f1ZIsAnalytic n W P) (hQ : f1ZIsAnalytic n W Q) :
    f1ZEqOn W (f1ZComm m n R (f1ZSub P Q)) (f1ZSub (f1ZComm m n R P) (f1ZComm m n R Q)) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hQ' := hZA.2.2.2.2.1 W n (-1) Q hQ
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  have hR := hZP.2.2.2.2.2.2.1 m n W hP.2.1 R P _ (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ'.2.2.2.1 r).1)
  have hL := hZP.2.2.2.2.2.1 n m W hP.2.1 P _ R (fun r => (hP.2.2.2.1 r).1) (fun r => (hQ'.2.2.2.1 r).1)
  have hR1 := hZP.2.2.2.2.2.2.2.2.1 m n W hP.2.1 (-1) R Q (fun r => (hQ.2.2.2.1 r).1)
  have hL1 := hZP.2.2.2.2.2.2.2.1 n m W hP.2.1 (-1) Q R (fun r => (hQ.2.2.2.1 r).1)
  intro d q hq
  simp only [he, f1ZComm, f1ZSub, hR d q hq, hL d q hq, f1ZAdd, hR1 d q hq, hL1 d q hq, f1ZSmul]; ring

private theorem aAdjoint_add_sub (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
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
  rw [he, hAdd2 d q hq]; unfold f1ZAdd f1ZSub; rw [hSm d q hq]; unfold f1ZSmul; ring

private theorem aProd_assoc_000 (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {P Q R : F1ZSym} (hP : f1ZIsAnalytic 0 W P) (hQ : f1ZIsAnalytic 0 W Q) (hR : f1ZIsAnalytic 0 W R) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 P Q) R) (f1ZProd 0 0 P (f1ZProd 0 0 Q R)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  simpa only [add_zero] using hZP.2.2.1 W 0 0 0 P Q R hP hQ hR

private theorem aProd_assoc_0m0 (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} {m : ℤ}
    {P Q R : F1ZSym} (hP : f1ZIsAnalytic 0 W P) (hQ : f1ZIsAnalytic m W Q) (hR : f1ZIsAnalytic 0 W R) :
    f1ZEqOn W (f1ZProd m 0 (f1ZProd 0 m P Q) R) (f1ZProd 0 m P (f1ZProd m 0 Q R)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  simpa only [zero_add, add_zero] using hZP.2.2.1 W 0 m 0 P Q R hP hQ hR

private theorem aProd_assoc_00m (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} {m : ℤ}
    {P Q R : F1ZSym} (hP : f1ZIsAnalytic 0 W P) (hQ : f1ZIsAnalytic 0 W Q) (hR : f1ZIsAnalytic m W R) :
    f1ZEqOn W (f1ZProd 0 m (f1ZProd 0 0 P Q) R) (f1ZProd 0 m P (f1ZProd 0 m Q R)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  simpa only [zero_add] using hZP.2.2.1 W 0 0 m P Q R hP hQ hR

private theorem aProd_assoc_m00 (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} {m : ℤ}
    {P Q R : F1ZSym} (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic 0 W Q) (hR : f1ZIsAnalytic 0 W R) :
    f1ZEqOn W (f1ZProd m 0 (f1ZProd m 0 P Q) R) (f1ZProd m 0 P (f1ZProd 0 0 Q R)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  simpa only [add_zero] using hZP.2.2.1 W m 0 0 P Q R hP hQ hR

private theorem aFirstUnitClass_prod {W : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass W P) (hQ : f1FirstUnitClass W Q) :
    f1FirstUnitClass W (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)], fun q hq => ?_⟩
  have hp0 : P 0 q.1 q.2 = 1 := hP.2 q hq
  have hq0 : Q 0 q.1 q.2 = 1 := hQ.2 q hq
  unfold f1ZProd f1OfDrop
  simp only [show (0 : ℤ) ≤ 0 + 0 by omega, ↓reduceIte, show ((0 : ℤ) + 0 - 0).toNat = 0 by rfl]
  unfold f1DropProd f1MultiSum f1ToDrop f1Piece f1IterP f1IterY f1MultiFact
  simp [hp0, hq0]

private theorem aFirstUnitClass_adj (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 W P) (hP1 : f1FirstUnitClass W P) :
    f1FirstUnitClass W (f1ZAdjoint 0 P) := by
  refine ⟨fun d hd q _ => by unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (by omega)], fun q hq => ?_⟩
  have hPr0 := (hF1.2.2.1 W 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1 q hq
  unfold f1ZAdjoint f1OfDrop
  rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
  simpa [f1ToDrop, hP1.2 q hq] using hPr0

private theorem aUnitary_unique_by_coords (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
    {U1 U2 : F1ZSym}
    (hU1_a : f1ZIsAnalytic 0 W U1) (hU1_1 : f1FirstUnitClass W U1)
    (hU1_l : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 U1) U1) f1ZOne)
    (hU1_r : f1ZEqOn W (f1ZProd 0 0 U1 (f1ZAdjoint 0 U1)) f1ZOne)
    (hU2_a : f1ZIsAnalytic 0 W U2) (hU2_1 : f1FirstUnitClass W U2)
    (hU2_l : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 U2) U2) f1ZOne)
    (hCoords : ∀ i : Fin 3,
      f1ZEqOn W
        (f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZCoordY i)) (f1ZAdjoint 0 U1))
        (f1ZProd 0 0 (f1ZProd 0 0 U2 (f1ZCoordY i)) (f1ZAdjoint 0 U2))) :
    f1ZEqOn W U1 U2 := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hU1s_a : f1ZIsAnalytic 0 W (f1ZAdjoint 0 U1) := hZA.2.2.2.2.2.2.2.2.1 W 0 U1 hU1_a
  have hU2s_a : f1ZIsAnalytic 0 W (f1ZAdjoint 0 U2) := hZA.2.2.2.2.2.2.2.2.1 W 0 U2 hU2_a
  let Q : F1ZSym := f1ZProd 0 0 (f1ZAdjoint 0 U1) U2
  have hQ_a : f1ZIsAnalytic 0 W Q := by
    have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hU1s_a hU2_a; simpa only [add_zero] using h
  have hQ_FA : f1ZIsFormalAnalytic 0 W Q := ⟨hW, hWc, hQ_a.1, hQ_a.2.2.2.1⟩
  have hQ_1 : f1FirstUnitClass W Q := aFirstUnitClass_prod (aFirstUnitClass_adj hF1 hU1_a hU1_1) hU2_1
  have hQ_comm : ∀ i : Fin 3, f1ZEqOn W (f1ZComm 0 0 Q (f1ZCoordY i)) f1ZZero := by
    intro i d q hq
    have hYi := aCoord_analytic hW hWc i
    have hU1Y : f1ZIsAnalytic 0 W (f1ZProd 0 0 U1 (f1ZCoordY i)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hU1_a hYi; simpa only [add_zero] using h
    have hU2Y : f1ZIsAnalytic 0 W (f1ZProd 0 0 U2 (f1ZCoordY i)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hU2_a hYi; simpa only [add_zero] using h
    have hAd1_a : f1ZIsAnalytic 0 W (f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZCoordY i)) (f1ZAdjoint 0 U1)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hU1Y hU1s_a; simpa only [add_zero] using h
    have hAd2_a : f1ZIsAnalytic 0 W (f1ZProd 0 0 (f1ZProd 0 0 U2 (f1ZCoordY i)) (f1ZAdjoint 0 U2)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hU2Y hU2s_a; simpa only [add_zero] using h
    have hYU1s_a : f1ZIsAnalytic 0 W (f1ZProd 0 0 (f1ZCoordY i) (f1ZAdjoint 0 U1)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hYi hU1s_a; simpa only [add_zero] using h
    have hYU2s_a : f1ZIsAnalytic 0 W (f1ZProd 0 0 (f1ZCoordY i) (f1ZAdjoint 0 U2)) := by
      have h := hZA.2.2.2.2.2.2.2.1 W 0 0 _ _ hYi hU2s_a; simpa only [add_zero] using h
    -- Multiply `U1 y_i U1^* = U2 y_i U2^*` on the left by `U1^*` and on the right by `U2`
    have hEqMid : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 U1) (f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZCoordY i)) (f1ZAdjoint 0 U1)))
        (f1ZProd 0 0 (f1ZAdjoint 0 U1) (f1ZProd 0 0 (f1ZProd 0 0 U2 (f1ZCoordY i)) (f1ZAdjoint 0 U2))) :=
      hZP.1 W hW 0 0 _ _ _ _ (fun _ _ _ => rfl) (hCoords i)
    have hEqFull := hZP.1 W hW 0 0 _ _ U2 U2 hEqMid (fun _ _ _ => rfl)
    have hLHS : f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 U1)
          (f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZCoordY i)) (f1ZAdjoint 0 U1))) U2 d q.1 q.2 =
        f1ZProd 0 0 (f1ZCoordY i) Q d q.1 q.2 := by
      have hA1 : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 U1) (f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZCoordY i)) (f1ZAdjoint 0 U1)))
          (f1ZProd 0 0 (f1ZCoordY i) (f1ZAdjoint 0 U1)) := fun e z hz => by
        rw [← aProd_assoc_000 hF1 hU1s_a hU1Y hU1s_a e z hz,
          hZP.1 W hW 0 0 _ (f1ZCoordY i) _ _ (fun e' w hw => by
            rw [← aProd_assoc_000 hF1 hU1s_a hU1_a hYi e' w hw,
              hZP.1 W hW 0 0 _ f1ZOne _ _ hU1_l (fun _ _ _ => rfl) e' w hw,
              hZP.2.2.2.1 W 0 (f1ZCoordY i) hYi e' w hw]) (fun _ _ _ => rfl) e z hz]
      rw [hZP.1 W hW 0 0 _ _ _ _ hA1 (fun _ _ _ => rfl) d q hq,
        aProd_assoc_000 hF1 hYi hU1s_a hU2_a d q hq]
    have hRHS : f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 U1)
          (f1ZProd 0 0 (f1ZProd 0 0 U2 (f1ZCoordY i)) (f1ZAdjoint 0 U2))) U2 d q.1 q.2 =
        f1ZProd 0 0 Q (f1ZCoordY i) d q.1 q.2 := by
      have hA2 : f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 U2 (f1ZCoordY i)) (f1ZAdjoint 0 U2)) U2)
          (f1ZProd 0 0 U2 (f1ZCoordY i)) := fun e z hz => by
        rw [aProd_assoc_000 hF1 hU2Y hU2s_a hU2_a e z hz,
          hZP.1 W hW 0 0 _ _ _ f1ZOne (fun _ _ _ => rfl) hU2_l e z hz,
          hZP.2.2.2.2.1 W 0 _ hU2Y e z hz]
      rw [aProd_assoc_000 hF1 hU1s_a hAd2_a hU2_a d q hq,
        hZP.1 W hW 0 0 _ _ _ _ (fun _ _ _ => rfl) hA2 d q hq,
        ← aProd_assoc_000 hF1 hU1s_a hU2_a hYi d q hq]
    have hEq := hEqFull d q hq
    rw [hLHS, hRHS] at hEq
    unfold f1ZComm f1ZSub f1ZZero; rw [hEq, sub_self]
  have hQ1 : f1ZEqOn W Q f1ZOne := hF8.2.2.2.2.1.1 W Q hQ_FA hQ_1 hQ_comm
  intro d q hq
  calc
    U1 d q.1 q.2 = f1ZProd 0 0 U1 f1ZOne d q.1 q.2 := (hZP.2.2.2.2.1 W 0 U1 hU1_a d q hq).symm
    _ = f1ZProd 0 0 U1 Q d q.1 q.2 :=
      hZP.1 W hW 0 0 U1 U1 f1ZOne Q (fun _ _ _ => rfl) (fun e z hz => (hQ1 e z hz).symm) d q hq
    _ = f1ZProd 0 0 (f1ZProd 0 0 U1 (f1ZAdjoint 0 U1)) U2 d q.1 q.2 :=
      (aProd_assoc_000 hF1 hU1_a hU1s_a hU2_a d q hq).symm
    _ = f1ZProd 0 0 f1ZOne U2 d q.1 q.2 := hZP.1 W hW 0 0 _ f1ZOne U2 U2 hU1_r (fun _ _ _ => rfl) d q hq
    _ = U2 d q.1 q.2 := hZP.2.2.2.1 W 0 U2 hU2_a d q hq

/-! ### Section 4: Clause (1) — Reverse-Edge Generator `B_{ki} = -φ_{ki}(B_{ik})` -/

private theorem aClause1 (hF1 : T_f_1_local_model_v1) (hCauchy : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω : Set E) (W_in W_in_mid W_k_big W_k : Set F1PhasePt)
    (φ_ik φ_ki : ℂ → E → F1ZSym → F1ZSym)
    (E_ik E_ki : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (B_ik : ℂ → E → F1ZSym)
    (hD : IsOpen D_t) (hΩ : IsOpen Ω)
    (_hWin : IsOpen W_in) (_hWinc : f1IsConic W_in) (_hWins : W_in ⊆ f1ConicSector)
    (hWmid : IsOpen W_in_mid) (_hWmidc : f1IsConic W_in_mid) (hWmidSub : W_in_mid ⊆ W_in)
    (_hWkbig : IsOpen W_k_big) (_hWkbigc : f1IsConic W_k_big) (_hWkbigs : W_k_big ⊆ f1ConicSector)
    (hWk : IsOpen W_k) (hWkc : f1IsConic W_k) (hWkSub : W_k ⊆ W_k_big)
    (hMaps : ∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap W_in W_k_big (φ_ki t μ) (E_ki t μ) ∧
      f1IsLocalOpMap W_in_mid W_k (φ_ki t μ) (E_ki t μ) ∧
      f1IsLocalOpMap W_k_big W_in_mid (φ_ik t μ) (E_ik t μ) ∧
      (∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_in_mid (φ_ik t μ (φ_ki t μ P)) P) ∧
      (∀ m X, f1ZIsAnalytic m W_k_big X → f1ZEqOn W_k (φ_ki t μ (φ_ik t μ X)) X))
    (hφki_big : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big (fun x => φ_ki x.1 x.2 (P x)))
    (hφki_k : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in_mid P →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φ_ki x.1 x.2 (P x)))
    (hBik_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in_mid (fun x : ℂ × E => B_ik x.1 x.2))
    (hBik_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_in_mid (f1ZAdjoint 1 (B_ik t μ)) (f1ZSmul (-1) (B_ik t μ)))
    (hφik_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (X : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k_big X →
      let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
      ∀ t ∈ D_t, ∀ q ∈ W_in_mid, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ik u μ (X u) d q.1 q.2)
          (f1ZComm 1 m (B_ik t μ) (φ_ik t μ (X t)) d q.1 q.2 + φ_ik t μ (X' t) d q.1 q.2) t) :
    let B_ki : ℂ → E → F1ZSym := fun t μ => f4ReverseGen (φ_ki t μ) (B_ik t μ)
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_k (fun x : ℂ × E => B_ki x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_k (f1ZAdjoint 1 (B_ki t μ)) (f1ZSmul (-1) (B_ki t μ))) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_in P →
      let P' : ℂ → F1ZSym := fun t d y p => deriv (fun u => P u d y p) t
      f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ (P t)) ∧
      ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ki u μ (P u) d q.1 q.2)
          (f1ZComm 1 m (B_ki t μ) (φ_ki t μ (P t)) d q.1 q.2 + φ_ki t μ (P' t) d q.1 q.2) t) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
      f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ P) ∧
      ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ki u μ P d q.1 q.2)
          (f1ZComm 1 m (B_ki t μ) (φ_ki t μ P) d q.1 q.2) t) := by
  dsimp only
  let B_ki : ℂ → E → F1ZSym := fun t μ => f4ReverseGen (φ_ki t μ) (B_ik t μ)
  have hBki_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_k (fun x : ℂ × E => B_ki x.1 x.2) :=
    aFamily_smul (-1) (hφki_k 1 _ hBik_fam)
  have hBki_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_k (f1ZAdjoint 1 (B_ki t μ)) (f1ZSmul (-1) (B_ki t μ)) := by
    intro t ht μ hμ d q hq
    have hBik_a := aFamily_eval₂ hBik_fam ht hμ
    have hφBik_a := ((hMaps t ht μ hμ).2.1.2.2.2.2.1 1 _ hBik_a).1
    have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [B_ki]; unfold f4ReverseGen
    rw [hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 W_k hWk hWkc (-1) _ (fun r => (hφBik_a.2.2.2.1 r).1) d q hq]
    unfold f1ZSmul
    rw [← (hMaps t ht μ hμ).2.1.2.2.2.2.2.2 1 _ hBik_a d q hq,
      (hMaps t ht μ hμ).2.1.1 _ _ (hBik_skew t ht μ hμ) d q hq,
      (hMaps t ht μ hμ).2.1.2.2.2.1 (-1) _ d q hq]
    unfold f1ZSmul; ring
  have hLeib : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_in P →
      let P' : ℂ → F1ZSym := fun t d y p => deriv (fun u => P u d y p) t
      f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ (P t)) ∧
      ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ki u μ (P u) d q.1 q.2)
          (f1ZComm 1 m (B_ki t μ) (φ_ki t μ (P t)) d q.1 q.2 + φ_ki t μ (P' t) d q.1 q.2) t := by
    intro μ hμ m P hP
    dsimp only
    let P' : ℂ → F1ZSym := fun t d y p => deriv (fun u => P u d y p) t
    have hP_ext : f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in (fun x : ℂ × E => P x.1) :=
      aFamily_comp (g := Prod.fst) hP (hD.prod hΩ)
        (fun x _ => (ContinuousLinearMap.fst ℂ ℂ E).analyticAt x) (fun _ hx => hx.1)
    have hX_fam : f4FamilyIsAnalytic m D_t W_k_big (fun t => φ_ki t μ (P t)) :=
      aFamily_comp (g := fun t : ℂ => (t, μ)) (hφki_big m _ hP_ext) hD
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun t ht => ⟨ht, hμ⟩)
    let X : ℂ → F1ZSym := fun t => φ_ki t μ (P t)
    let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
    have hX'_fam : f4FamilyIsAnalytic m D_t W_k_big X' := aTimeDeriv_family hCauchy hX_fam
    have hXk_fam : f4FamilyIsAnalytic m D_t W_k X := aFamily_restrict hX_fam hD Subset.rfl hWk hWkc hWkSub
    refine ⟨hXk_fam, ?_⟩
    intro t ht q hq d
    have hMidEq : f1ZEqOn W_in_mid (φ_ik t μ (X' t))
        (f1ZSub (P' t) (f1ZComm 1 m (B_ik t μ) (P t))) := by
      intro e z hz
      have h1 := hφik_leib μ hμ m X hX_fam t ht z hz e
      have hev : (fun u => φ_ik u μ (X u) e z.1 z.2) =ᶠ[𝓝 t] fun u => P u e z.1 z.2 :=
        Filter.eventually_of_mem (hD.mem_nhds ht) fun u hu =>
          (hMaps u hu μ hμ).2.2.2.1 m (P u) (aFamily_eval hP hu) e z hz
      have h2 := (aAnalytic_coeff hP ht (hWmidSub hz) e).differentiableAt.hasDerivAt
      have hu := h1.unique (h2.congr_of_eventuallyEq hev)
      have hComm := aCongr_comm hF1 hWmid (m := 1) (n := m) (P := B_ik t μ) (P' := B_ik t μ)
        (fun _ _ _ => rfl) ((hMaps t ht μ hμ).2.2.2.1 m (P t) (aFamily_eval hP ht)) e z hz
      change f1ZComm 1 m (B_ik t μ) (φ_ik t μ (X t)) e z.1 z.2 + φ_ik t μ (X' t) e z.1 z.2 =
        P' t e z.1 z.2 at hu
      rw [hComm] at hu
      change φ_ik t μ (X' t) e z.1 z.2 = P' t e z.1 z.2 - f1ZComm 1 m (B_ik t μ) (P t) e z.1 z.2
      linear_combination hu
    have hX'k : X' t d q.1 q.2 = f1ZComm 1 m (B_ki t μ) (X t) d q.1 q.2 + φ_ki t μ (P' t) d q.1 q.2 := by
      have hLeft := (hMaps t ht μ hμ).2.2.2.2 m (X' t) (aFamily_eval hX'_fam ht) d q hq
      have hPush := (hMaps t ht μ hμ).2.1.1 _ _ hMidEq d q hq
      have hSub := aMap_sub (hMaps t ht μ hμ).2.1 (P' t) (f1ZComm 1 m (B_ik t μ) (P t)) d q hq
      have hBik_a := aFamily_eval₂ hBik_fam ht hμ
      have hPm_a : f1ZIsAnalytic m W_in_mid (P t) :=
        aZ_restrict (aFamily_eval hP ht) hWmid _hWmidc hWmidSub
      have hφBik_a := ((hMaps t ht μ hμ).2.1.2.2.2.2.1 1 _ hBik_a).1
      have hCommMap := aMap_comm (hMaps t ht μ hμ).2.1 hBik_a hPm_a d q hq
      have hNeg := aComm_smul_left hF1 (-1) (T := X t) (n := m) hφBik_a d q hq
      rw [← hLeft, hPush, hSub]; unfold f1ZSub; rw [hCommMap]
      change φ_ki t μ (P' t) d q.1 q.2 - f1ZComm 1 m (φ_ki t μ (B_ik t μ)) (X t) d q.1 q.2 = _
      dsimp only [B_ki]; unfold f4ReverseGen; rw [hNeg]; unfold f1ZSmul; ring
    have hd := (aAnalytic_coeff hXk_fam ht hq d).differentiableAt.hasDerivAt
    change HasDerivAt (fun u => φ_ki u μ (P u) d q.1 q.2) (X' t d q.1 q.2) t at hd
    rwa [hX'k] at hd
  refine ⟨hBki_fam, hBki_skew, hLeib, ?_⟩
  intro μ hμ m P hP
  obtain ⟨hFam, hDer⟩ := hLeib μ hμ m (fun _ => P) (aFamily_const hD hP)
  refine ⟨hFam, fun t ht q hq d => ?_⟩
  have h0 : f1ZEqOn W_in (fun e y p => deriv (fun _ : ℂ => P e y p) t) f1ZZero := fun _ _ _ => by simp [f1ZZero]
  have hφ0 : φ_ki t μ (fun e y p => deriv (fun _ : ℂ => P e y p) t) d q.1 q.2 = 0 := by
    have h1 := (hMaps t ht μ hμ).1.1 _ _ h0 d q (hWkSub hq)
    have hz : f1ZZero = f1ZSmul 0 f1ZOne := by funext e y p; simp [f1ZZero, f1ZSmul]
    rw [h1, hz, (hMaps t ht μ hμ).1.2.2.2.1 0 f1ZOne d q (hWkSub hq)]; simp [f1ZSmul]
  have hd := hDer t ht q hq d
  rwa [hφ0, add_zero] at hd

/-! ### Section 5: Clause (2) — Relative Triple Associator via `D(t) D(0)^{-1}` -/

private theorem aClause2 (hF5 : T_f_5_negative_unit_v1) (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1) (hF1 : T_f_1_local_model_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R_t : ℝ) (Ω : Set E) (W_in W_k W_j W_out : Set F1PhasePt)
    (Φ_ij Φ_jk Φ_ki : ℂ → E → F1PhasePt → F1PhasePt)
    (φ_ij φ_jk φ_ki : ℂ → E → F1ZSym → F1ZSym)
    (B_ij B_jk B_ik : ℂ → E → F1ZSym)
    (C_0 : E → F1ZSym)
    (hRt : 0 < R_t) (hΩ : IsOpen Ω)
    (hWin : IsOpen W_in) (hWinc : f1IsConic W_in) (_hWins : W_in ⊆ f1ConicSector)
    (_hWk : IsOpen W_k) (_hWkc : f1IsConic W_k) (_hWks : W_k ⊆ f1ConicSector)
    (_hWj : IsOpen W_j) (_hWjc : f1IsConic W_j) (_hWjs : W_j ⊆ f1ConicSector)
    (hWout : IsOpen W_out) (hWoutc : f1IsConic W_out) (hWoutSub : W_out ⊆ W_in)
    (hCl : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      MapsTo (Φ_ij t μ) W_out W_j ∧ MapsTo (Φ_jk t μ) W_j W_k ∧ MapsTo (Φ_ki t μ) W_k W_in ∧
      ∀ q ∈ W_out, Φ_ki t μ (Φ_jk t μ (Φ_ij t μ q)) = q)
    (hLoc : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap W_j W_out (φ_ij t μ) (fun f q => f (Φ_ij t μ q)) ∧
      f1IsLocalOpMap W_k W_j (φ_jk t μ) (fun f q => f (Φ_jk t μ q)) ∧
      f1IsLocalOpMap W_in W_k (φ_ki t μ) (fun f q => f (Φ_ki t μ q)))
    (hφij_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j Q →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_out (fun x => φ_ij x.1 x.2 (Q x)))
    (hφjk_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_k Q →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j (fun x => φ_jk x.1 x.2 (Q x)))
    (hφki_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_in Q →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_k (fun x => φ_ki x.1 x.2 (Q x)))
    (hBij_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_out (fun x : ℂ × E => B_ij x.1 x.2))
    (hBjk_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j (fun x : ℂ × E => B_jk x.1 x.2))
    (hBik_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_in (fun x : ℂ × E => B_ik x.1 x.2))
    (hBskew : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      f1ZEqOn W_out (f1ZAdjoint 1 (B_ij t μ)) (f1ZSmul (-1) (B_ij t μ)) ∧
      f1ZEqOn W_j (f1ZAdjoint 1 (B_jk t μ)) (f1ZSmul (-1) (B_jk t μ)) ∧
      f1ZEqOn W_in (f1ZAdjoint 1 (B_ik t μ)) (f1ZSmul (-1) (B_ik t μ)))
    (hφij_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) W_j Q →
      let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_out, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ij u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (B_ij t μ) (φ_ij t μ (Q t)) d q.1 q.2 + φ_ij t μ (Q' t) d q.1 q.2) t)
    (hφjk_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) W_k Q →
      let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_j, ∀ d : ℤ,
        HasDerivAt (fun u => φ_jk u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (B_jk t μ) (φ_jk t μ (Q t)) d q.1 q.2 + φ_jk t μ (Q' t) d q.1 q.2) t)
    (hφki_ode : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_k, ∀ d : ℤ,
        HasDerivAt (fun u => φ_ki u μ P d q.1 q.2)
          (f1ZComm 1 m (f4ReverseGen (φ_ki t μ) (B_ik t μ)) (φ_ki t μ P) d q.1 q.2) t)
    (hC0_fam : f4FamilyIsAnalytic 0 Ω W_in C_0)
    (hC0adj_fam : f4FamilyIsAnalytic 0 Ω W_in (fun μ => f1ZAdjoint 0 (C_0 μ)))
    (hC0_spec : ∀ μ ∈ Ω,
      f1FirstUnitClass W_in (C_0 μ) ∧
      f1ZEqOn W_in (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne ∧
      f1ZEqOn W_in (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne ∧
      ∀ m P, f1ZIsAnalytic m W_in P →
        f1ZEqOn W_out (f4TripleAuto (φ_ij 0 μ) (φ_jk 0 μ) (φ_ki 0 μ) P)
          (f1ZProd m 0 (f1ZProd 0 m (C_0 μ) P) (f1ZAdjoint 0 (C_0 μ)))) :
    let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
    let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ_ij t μ) (φ_jk t μ) (φ_ki t μ)
    let R : ℂ → E → F1ZSym := fun t μ =>
      f4TripleGen (φ_ij t μ) (φ_jk t μ) (φ_ki t μ) (B_ij t μ) (B_jk t μ) (B_ik t μ)
    let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
    let C_evol : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
    f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) W_out (fun x : ℂ × E => R x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_out (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) ∧
    (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
      ∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_out,
        HasDerivAt (fun τ => D τ μ P d q.1 q.2)
          (f1ZComm (-1) m (R t μ) (D t μ P) d q.1 q.2) t) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => V x.1 x.2) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (V x.1 x.2)) ∧
    (∀ μ ∈ Ω, f1ZEqOn W_out (V 0 μ) f1ZOne) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass W_out (V t μ) ∧
      f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (V t μ)) (V t μ)) f1ZOne ∧
      f1ZEqOn W_out (f1ZProd 0 0 (V t μ) (f1ZAdjoint 0 (V t μ))) f1ZOne ∧
      (∀ d : ℤ, d ≤ 0 → ∀ q ∈ W_out,
        HasDerivAt (fun τ => V τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (V t μ) d q.1 q.2) t) ∧
      ∀ m P, f1ZIsAnalytic m W_in P →
        f1ZEqOn W_out
          (D t μ (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (C_0 μ)))
          (f1ZProd m 0 (f1ZProd 0 m (V t μ) P) (f1ZAdjoint 0 (V t μ)))) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C_evol x.1 x.2) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C_evol x.1 x.2)) ∧
    (∀ μ ∈ Ω, f1ZEqOn W_out (C_evol 0 μ) (C_0 μ)) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass W_out (C_evol t μ) ∧
      f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C_evol t μ)) (C_evol t μ)) f1ZOne ∧
      f1ZEqOn W_out (f1ZProd 0 0 (C_evol t μ) (f1ZAdjoint 0 (C_evol t μ))) f1ZOne ∧
      ∀ m Q, f1ZIsAnalytic m W_in Q →
        f1ZEqOn W_out (D t μ Q)
          (f1ZProd m 0 (f1ZProd 0 m (C_evol t μ) Q) (f1ZAdjoint 0 (C_evol t μ)))) ∧
    (∀ (W' : Set F1PhasePt) (C_sup : ℂ → E → F1ZSym),
      IsOpen W' → f1IsConic W' → W' ⊆ W_out →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1ZIsAnalytic 0 W' (C_sup t μ) ∧
        f1FirstUnitClass W' (C_sup t μ) ∧
        f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_sup t μ)) (C_sup t μ)) f1ZOne ∧
        f1ZEqOn W' (f1ZProd 0 0 (C_sup t μ) (f1ZAdjoint 0 (C_sup t μ))) f1ZOne ∧
        ∀ i : Fin 3,
          f1ZEqOn W' (D t μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 (C_sup t μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_sup t μ)))) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C_evol t μ)) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => f1ZAdjoint 0 (C_sup x.1 x.2))) := by
  dsimp only
  let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
  let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ_ij t μ) (φ_jk t μ) (φ_ki t μ)
  let R : ℂ → E → F1ZSym := fun t μ =>
    f4TripleGen (φ_ij t μ) (φ_jk t μ) (φ_ki t μ) (B_ij t μ) (B_jk t μ) (B_ik t μ)
  let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
  let Binv : ℂ → E → F1ZSym := fun t μ => f4NegUnitInvZ (fun τ => R τ μ) t
  let C_evol : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
  have hDopen : IsOpen D_t := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D_t := Metric.mem_ball_self hRt
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hD_loc : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1IsLocalOpMap W_in W_out (D t μ) id := by
    intro t ht μ hμ
    obtain ⟨h1, h2, h3⟩ := hLoc t ht μ hμ
    obtain ⟨hm1, hm2, hm3, hcc⟩ := hCl t ht μ hμ
    refine ⟨fun P Q hPQ => h1.1 _ _ (h2.1 _ _ (h3.1 P Q hPQ)),
      fun d q hq => (h1.1 _ _ (h2.1 _ _ h3.2.1) d q hq).trans ((h1.1 _ _ h2.2.1 d q hq).trans (h1.2.1 d q hq)),
      fun P Q d q hq => (h1.1 _ _ (h2.1 _ _ (h3.2.2.1 P Q)) d q hq).trans
        ((h1.1 _ _ (h2.2.2.1 _ _) d q hq).trans (h1.2.2.1 _ _ d q hq)),
      fun c P d q hq => (h1.1 _ _ (h2.1 _ _ (h3.2.2.2.1 c P)) d q hq).trans
        ((h1.1 _ _ (h2.2.2.2.1 c _) d q hq).trans (h1.2.2.2.1 c _ d q hq)),
      fun m P hP => ⟨(h1.2.2.2.2.1 m _ (h2.2.2.2.2.1 m _ (h3.2.2.2.2.1 m P hP).1).1).1, fun q hq =>
        ((h1.2.2.2.2.1 m _ (h2.2.2.2.2.1 m _ (h3.2.2.2.2.1 m P hP).1).1).2 q hq).trans
          (((h2.2.2.2.2.1 m _ (h3.2.2.2.2.1 m P hP).1).2 _ (hm1 hq)).trans
            (((h3.2.2.2.2.1 m P hP).2 _ (hm2 (hm1 hq))).trans (by dsimp only [id]; rw [hcc q hq])))⟩,
      fun m n P Q hP hQ d q hq =>
        (h1.1 _ _ (h2.1 _ _ (h3.2.2.2.2.2.1 m n P Q hP hQ)) d q hq).trans
          ((h1.1 _ _ (h2.2.2.2.2.2.1 m n _ _ (h3.2.2.2.2.1 m P hP).1 (h3.2.2.2.2.1 n Q hQ).1) d q hq).trans
            (h1.2.2.2.2.2.1 m n _ _ (h2.2.2.2.2.1 m _ (h3.2.2.2.2.1 m P hP).1).1
              (h2.2.2.2.2.1 n _ (h3.2.2.2.2.1 n Q hQ).1).1 d q hq)),
      fun m P hP d q hq =>
        (h1.1 _ _ (h2.1 _ _ (h3.2.2.2.2.2.2 m P hP)) d q hq).trans
          ((h1.1 _ _ (h2.2.2.2.2.2.2 m _ (h3.2.2.2.2.1 m P hP).1) d q hq).trans
            (h1.2.2.2.2.2.2 m _ (h2.2.2.2.2.1 m _ (h3.2.2.2.2.1 m P hP).1).1 d q hq))⟩
  have hD_fam : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out (fun x => D x.1 x.2 (P x)) :=
    fun m P hP => hφij_fam m _ (hφjk_fam m _ (hφki_fam m P hP))
  -- Step 1: `R` is `f4FamilyIsAnalytic 1` and skew-adjoint of order `1`, and `D' = [R, D]`
  have hR1_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => R x.1 x.2) :=
    aFamily_sub (aFamily_add hBij_fam (hφij_fam 1 _ hBjk_fam)) (hD_fam 1 _ hBik_fam)
  have hR1_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_out (f1ZAdjoint 1 (R t μ)) (f1ZSmul (-1) (R t μ)) := by
    intro t ht μ hμ d q hq
    have hBij_a := aFamily_eval₂ hBij_fam ht hμ
    have hBjk_a := aFamily_eval₂ hBjk_fam ht hμ
    have hBik_a := aFamily_eval₂ hBik_fam ht hμ
    have h2a := ((hLoc t ht μ hμ).1.2.2.2.2.1 1 _ hBjk_a).1
    have h3a := ((hD_loc t ht μ hμ).2.2.2.2.1 1 _ hBik_a).1
    have h12a := hZA.2.2.2.1 W_out 1 _ _ hBij_a h2a
    have hS2 : f1ZEqOn W_out (f1ZAdjoint 1 (φ_ij t μ (B_jk t μ))) (f1ZSmul (-1) (φ_ij t μ (B_jk t μ))) := fun e z hz => by
      rw [← (hLoc t ht μ hμ).1.2.2.2.2.2.2 1 _ hBjk_a e z hz,
        (hLoc t ht μ hμ).1.1 _ _ (hBskew t ht μ hμ).2.1 e z hz,
        (hLoc t ht μ hμ).1.2.2.2.1 (-1) _ e z hz]
    have hS3 : f1ZEqOn W_out (f1ZAdjoint 1 (D t μ (B_ik t μ))) (f1ZSmul (-1) (D t μ (B_ik t μ))) := fun e z hz => by
      rw [← (hD_loc t ht μ hμ).2.2.2.2.2.2 1 _ hBik_a e z hz,
        (hD_loc t ht μ hμ).1 _ _ (hBskew t ht μ hμ).2.2 e z hz,
        (hD_loc t ht μ hμ).2.2.2.1 (-1) _ e z hz]
    change f1ZAdjoint 1 (f1ZSub (f1ZAdd (B_ij t μ) (φ_ij t μ (B_jk t μ))) (D t μ (B_ik t μ))) d q.1 q.2 =
      f1ZSmul (-1) (f1ZSub (f1ZAdd (B_ij t μ) (φ_ij t μ (B_jk t μ))) (D t μ (B_ik t μ))) d q.1 q.2
    rw [(aAdjoint_add_sub hF1 h12a h3a).2 d q hq]; unfold f1ZSub
    rw [(aAdjoint_add_sub hF1 hBij_a h2a).1 d q hq]; unfold f1ZAdd
    rw [(hBskew t ht μ hμ).1 d q hq, hS2 d q hq, hS3 d q hq]; unfold f1ZSmul; ring
  have hD_ode_1 : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
      f4FamilyIsAnalytic m D_t W_out (fun t => D t μ P) ∧
      ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ,
        HasDerivAt (fun τ => D τ μ P d q.1 q.2) (f1ZComm 1 m (R t μ) (D t μ P) d q.1 q.2) t := by
    intro μ hμ m P hP
    have hP_ext : f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in (fun _ => P) := aFamily_const (hDopen.prod hΩ) hP
    have hX1_fam : f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ P) :=
      aFamily_comp (g := fun t : ℂ => (t, μ)) (hφki_fam m _ hP_ext) hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun t ht => ⟨ht, hμ⟩)
    have hX2_fam : f4FamilyIsAnalytic m D_t W_j (fun t => φ_jk t μ (φ_ki t μ P)) :=
      aFamily_comp (g := fun t : ℂ => (t, μ)) (hφjk_fam m _ (hφki_fam m _ hP_ext)) hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun t ht => ⟨ht, hμ⟩)
    have hX3_fam : f4FamilyIsAnalytic m D_t W_out (fun t => D t μ P) :=
      aFamily_comp (g := fun t : ℂ => (t, μ)) (hD_fam m _ hP_ext) hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun t ht => ⟨ht, hμ⟩)
    refine ⟨hX3_fam, ?_⟩
    intro t ht q hq d
    let X1 : ℂ → F1ZSym := fun τ => φ_ki τ μ P
    let X2 : ℂ → F1ZSym := fun τ => φ_jk τ μ (X1 τ)
    have hX1'Eq : f1ZEqOn W_k (fun e y p => deriv (fun u => X1 u e y p) t)
        (f1ZComm 1 m (f4ReverseGen (φ_ki t μ) (B_ik t μ)) (X1 t)) := fun e z hz =>
      (hφki_ode μ hμ m P hP t ht z hz e).deriv
    have hBik_a := aFamily_eval₂ hBik_fam ht hμ
    have hBki_a : f1ZIsAnalytic 1 W_k (f4ReverseGen (φ_ki t μ) (B_ik t μ)) :=
      hZA.2.2.2.2.1 W_k 1 (-1) _ ((hLoc t ht μ hμ).2.2.2.2.2.2.1 1 _ hBik_a).1
    have hX1a := aFamily_eval hX1_fam ht
    have hX2a := aFamily_eval hX2_fam ht
    have hBjk_a := aFamily_eval₂ hBjk_fam ht hμ
    have hBij_a := aFamily_eval₂ hBij_fam ht hμ
    have hφjk_Bki_a := ((hLoc t ht μ hμ).2.1.2.2.2.2.1 1 _ hBki_a).1
    have hSum2_a := hZA.2.2.2.1 W_j 1 _ _ hBjk_a hφjk_Bki_a
    have hX2'Eq : f1ZEqOn W_j (fun e y p => deriv (fun u => X2 u e y p) t)
        (f1ZComm 1 m (f1ZAdd (B_jk t μ) (φ_jk t μ (f4ReverseGen (φ_ki t μ) (B_ik t μ)))) (X2 t)) := by
      intro e z hz
      have h1 := (hφjk_leib μ hμ m X1 hX1_fam t ht z hz e).deriv
      change deriv (fun u => X2 u e z.1 z.2) t =
        f1ZComm 1 m (B_jk t μ) (X2 t) e z.1 z.2 +
          φ_jk t μ (fun e' y p => deriv (fun u => X1 u e' y p) t) e z.1 z.2 at h1
      change deriv (fun u => X2 u e z.1 z.2) t = _
      rw [h1, (hLoc t ht μ hμ).2.1.1 _ _ hX1'Eq e z hz,
        aMap_comm (hLoc t ht μ hμ).2.1 hBki_a hX1a e z hz,
        aComm_add_left hF1 (T := X2 t) (n := m) hBjk_a hφjk_Bki_a e z hz]; rfl
    have hGenEq : f1ZEqOn W_out
        (f1ZAdd (B_ij t μ) (φ_ij t μ (f1ZAdd (B_jk t μ) (φ_jk t μ (f4ReverseGen (φ_ki t μ) (B_ik t μ))))))
        (R t μ) := by
      intro e z hz
      dsimp only [R]; unfold f4TripleGen
      change B_ij t μ e z.1 z.2 +
          φ_ij t μ (f1ZAdd (B_jk t μ) (φ_jk t μ (f4ReverseGen (φ_ki t μ) (B_ik t μ)))) e z.1 z.2 =
        (B_ij t μ e z.1 z.2 + φ_ij t μ (B_jk t μ) e z.1 z.2) -
          f4TripleAuto (φ_ij t μ) (φ_jk t μ) (φ_ki t μ) (B_ik t μ) e z.1 z.2
      rw [(hLoc t ht μ hμ).1.2.2.1 _ _ e z hz]; unfold f1ZAdd
      have hNeg : f1ZEqOn W_j (φ_jk t μ (f4ReverseGen (φ_ki t μ) (B_ik t μ)))
          (f1ZSmul (-1) (φ_jk t μ (φ_ki t μ (B_ik t μ)))) :=
        (hLoc t ht μ hμ).2.1.2.2.2.1 (-1) (φ_ki t μ (B_ik t μ))
      rw [(hLoc t ht μ hμ).1.1 _ _ hNeg e z hz,
        (hLoc t ht μ hμ).1.2.2.2.1 (-1) _ e z hz]; unfold f1ZSmul f4TripleAuto; ring
    have hd3 := hφij_leib μ hμ m X2 hX2_fam t ht q hq d
    change HasDerivAt (fun u => D u μ P d q.1 q.2)
      (f1ZComm 1 m (B_ij t μ) (D t μ P) d q.1 q.2 +
        φ_ij t μ (fun e y p => deriv (fun u => X2 u e y p) t) d q.1 q.2) t at hd3
    have hφSum_a := ((hLoc t ht μ hμ).1.2.2.2.2.1 1 _ hSum2_a).1
    have hRHS_eq : f1ZComm 1 m (B_ij t μ) (D t μ P) d q.1 q.2 +
        φ_ij t μ (fun e y p => deriv (fun u => X2 u e y p) t) d q.1 q.2 =
        f1ZComm 1 m (R t μ) (D t μ P) d q.1 q.2 := by
      rw [(hLoc t ht μ hμ).1.1 _ _ hX2'Eq d q hq,
        aMap_comm (hLoc t ht μ hμ).1 hSum2_a hX2a d q hq,
        ← aCongr_comm hF1 hWout hGenEq (fun _ _ _ => rfl) d q hq,
        aComm_add_left hF1 (T := D t μ P) (n := m) hBij_a hφSum_a d q hq]; rfl
    rwa [hRHS_eq] at hd3
  -- Step 2: Order drop `R ∈ F_{-1}` on `W_out` (Euler + skewness)
  have hR_fil : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1InFiltration (-1) W_out (R t μ) := by
    intro t ht μ hμ
    have hR1_a := aFamily_eval₂ (F := R) hR1_fam ht hμ
    have hR_top : ∀ q ∈ W_out, R t μ 1 q.1 q.2 = 0 := by
      have hDP0 : ∀ s : Fin 3, ∀ q ∈ W_out, f1DP s (f1Principal 1 (R t μ)) q = 0 := by
        intro s q hq
        have hYs := aCoord_analytic hWin hWinc s
        have hd := (hD_ode_1 μ hμ 0 (f1ZCoordY s) hYs).2 t ht q hq 0
        have hConst : (fun τ => D τ μ (f1ZCoordY s) 0 q.1 q.2) =ᶠ[𝓝 t] fun _ => q.1 s :=
          Filter.eventually_of_mem (hDopen.mem_nhds ht) fun τ hτ => by
            have h1 := ((hD_loc τ hτ μ hμ).2.2.2.2.1 0 (f1ZCoordY s) hYs).2 q hq
            simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h1
        have hC0 : f1ZComm 1 0 (R t μ) (D t μ (f1ZCoordY s)) 0 q.1 q.2 = 0 :=
          hd.unique ((hasDerivAt_const t (q.1 s)).congr_of_eventuallyEq hConst)
        have hPois := (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 W_out 1 0 (R t μ) (D t μ (f1ZCoordY s))).2 q hq
        have hEqPr : EqOn (f1Principal 0 (D t μ (f1ZCoordY s))) (fun w => w.1 s) W_out := fun w hw => by
          have h1 := ((hD_loc t ht μ hμ).2.2.2.2.1 0 (f1ZCoordY s) hYs).2 w hw
          simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h1
        have hPois_ys : f1Poisson (f1Principal 1 (R t μ)) (f1Principal 0 (D t μ (f1ZCoordY s))) q =
            f1DP s (f1Principal 1 (R t μ)) q := by
          unfold f1Poisson
          rw [Finset.sum_eq_single s]
          · have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s)
                ((ContinuousLinearMap.proj (R := ℂ) s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
              ((ContinuousLinearMap.proj (R := ℂ) s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt (x := q)
            have hdy : f1DY s (f1Principal 0 (D t μ (f1ZCoordY s))) q = 1 := by
              rw [aDY_eq, aDirD_congr _ hWout hEqPr hq]
              unfold aDirD; rw [hL.fderiv]; simp [aDirY]
            have hdp : f1DP s (f1Principal 0 (D t μ (f1ZCoordY s))) q = 0 := by
              rw [aDP_eq, aDirD_congr _ hWout hEqPr hq]
              unfold aDirD; rw [hL.fderiv]; simp [aDirP]
            rw [hdy, hdp]; ring
          · intro r _ hrs
            have hL : HasFDerivAt (fun w : F1PhasePt => w.1 s)
                ((ContinuousLinearMap.proj (R := ℂ) s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
              ((ContinuousLinearMap.proj (R := ℂ) s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt (x := q)
            have hdy : f1DY r (f1Principal 0 (D t μ (f1ZCoordY s))) q = 0 := by
              rw [aDY_eq, aDirD_congr _ hWout hEqPr hq]
              unfold aDirD; rw [hL.fderiv]; simp [aDirY, Pi.single_eq_of_ne (Ne.symm hrs)]
            have hdp : f1DP r (f1Principal 0 (D t μ (f1ZCoordY s))) q = 0 := by
              rw [aDP_eq, aDirD_congr _ hWout hEqPr hq]
              unfold aDirD; rw [hL.fderiv]; simp [aDirP]
            rw [hdy, hdp]; ring
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
        have h10 : (1 : ℤ) + 0 - 1 = 0 := by omega
        rw [h10] at hPois
        rw [← hPois_ys, ← hPois]; exact hC0
      intro q hq
      have hEqPrR : f1Piece (f1ToDrop 1 (R t μ)) 0 = f1Principal 1 (R t μ) := by
        ext w; simp [f1Piece, f1ToDrop, f1Principal]
      have hEul := hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.1 1 W_out hWoutc (f1Principal 1 (R t μ))
        (hEqPrR ▸ (hR1_a.2.2.2.1 0).1) (hEqPrR ▸ (hR1_a.2.2.2.1 0).2) q hq
      have hSum0 : ∑ s : Fin 3, q.2 s * f1DP s (f1Principal 1 (R t μ)) q = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hDP0 s q hq, mul_zero]
      rw [hSum0] at hEul; simpa [f1Principal] using hEul.symm
    have hR_fil0 : f1InFiltration 0 W_out (R t μ) := fun d hd q hq => by
      by_cases hd1 : d = 1
      · subst hd1; exact hR_top q hq
      · exact hR1_a.1 d (by omega) q hq
    have hR_zero : ∀ q ∈ W_out, R t μ 0 q.1 q.2 = 0 := by
      intro q hq
      have hOrd := hF1.2.2.2.2.2.2.2.2.2.1.2.1 W_out hWout hWoutc 0 1 (by omega) (R t μ) hR_fil0 0 q hq
      have hSk := hR1_skew t ht μ hμ 0 q hq
      have hR0_a : f1ZIsAnalytic 0 W_out (R t μ) :=
        aFamily_eval (aFamily_drop_one (aFamily_const (E := ℂ) isOpen_univ hR1_a) (fun _ _ => hR_fil0)) (x := (0 : ℂ)) trivial
      have hPr0 := (hF1.2.2.1 W_out 0 0 (f1ToDrop 0 (R t μ)) (f1ToDrop 0 (R t μ)) hR0_a.2 hR0_a.2).2.2.2.2.1 q hq
      have hAdj0 : f1ZAdjoint 0 (R t μ) 0 q.1 q.2 = R t μ 0 q.1 q.2 := by
        unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
        simpa [f1ToDrop] using hPr0
      rw [hOrd, hAdj0] at hSk; unfold f1ZSmul at hSk
      have h2 : (2 : ℂ) * R t μ 0 q.1 q.2 = 0 := by linear_combination hSk
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    intro d hd q hq
    by_cases hd0 : d = 0
    · subst hd0; exact hR_zero q hq
    · exact hR_fil0 d (by omega) q hq
  have hR0_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => R x.1 x.2) :=
    aFamily_drop_one hR1_fam (fun x hx d hd q hq => hR_fil x.1 hx.1 x.2 hx.2 d (by omega) q hq)
  have hR_neg1_fam : f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) W_out (fun x : ℂ × E => R x.1 x.2) :=
    aFamily_drop_one hR0_fam (fun x hx => hR_fil x.1 hx.1 x.2 hx.2)
  have hR_neg1_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1ZEqOn W_out (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ)) := fun t ht μ hμ d q hq => by
    rw [← hF1.2.2.2.2.2.2.2.2.2.1.2.1 W_out hWout hWoutc (-1) 1 (by omega) (R t μ) (hR_fil t ht μ hμ) d q hq]
    exact hR1_skew t ht μ hμ d q hq
  have hD_ode_neg1 : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
      ∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_out,
        HasDerivAt (fun τ => D τ μ P d q.1 q.2) (f1ZComm (-1) m (R t μ) (D t μ P) d q.1 q.2) t := by
    intro μ hμ m P hP t ht d _ q hq
    have hd := (hD_ode_1 μ hμ m P hP).2 t ht q hq d
    have hDfil : f1InFiltration m W_out (D t μ P) := ((hD_loc t ht μ hμ).2.2.2.2.1 m P hP).1.1
    have hEq : f1ZComm 1 m (R t μ) (D t μ P) d q.1 q.2 = f1ZComm (-1) m (R t μ) (D t μ P) d q.1 q.2 := by
      unfold f1ZComm f1ZSub
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout (-1) 1 m m (by omega) le_rfl _ _ (hR_fil t ht μ hμ) hDfil d q hq,
        hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout m m (-1) 1 le_rfl (by omega) _ _ hDfil (hR_fil t ht μ hμ) d q hq]
    rwa [hEq] at hd
  -- Step 3: Lemma F.5 gives `V(t, μ)` solving `V' = R V`, `V(0) = 1`, unitary
  obtain ⟨hV_fam, hBinv_fam, hVB_pt, hVB_init, hVB_ode, _, hV_unit⟩ :=
    hF5.2.1 E D_t Ω W_out R (aBall_star hRt) hR_neg1_fam
  have hVadj_eq : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_out (f1ZAdjoint 0 (V t μ)) (Binv t μ) :=
    fun t ht μ hμ => (hV_unit μ hμ (fun τ hτ => hR_neg1_skew τ hτ μ hμ) t ht).1
  have hVadj_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (V x.1 x.2)) :=
    aFamily_congr hBinv_fam (fun x hx d q hq => (hVadj_eq x.1 hx.1 x.2 hx.2 d q hq).symm)
  -- Step 4: `V(t, μ)` implements `D(t, μ) ∘ D(0, μ)^{-1}` via `T_f_6_tube_transport_v1` Clause (1)
  have hV_impl : ∀ t ∈ D_t, ∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m W_in P →
      f1ZEqOn W_out
        (D t μ (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (C_0 μ)))
        (f1ZProd m 0 (f1ZProd 0 m (V t μ) P) (f1ZAdjoint 0 (V t μ))) := by
    intro t ht μ hμ m P hP
    have hC0_a := aFamily_eval hC0_fam hμ
    have hC0s_a := aFamily_eval hC0adj_fam hμ
    have hC0P_a : f1ZIsAnalytic m W_in (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) := by
      have h := hZA.2.2.2.2.2.2.2.1 W_in 0 m _ _ hC0s_a hP; simpa only [zero_add] using h
    let P0 : F1ZSym := f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (C_0 μ)
    have hP0_a : f1ZIsAnalytic m W_in P0 := by
      have h := hZA.2.2.2.2.2.2.2.1 W_in m 0 _ _ hC0P_a hC0_a; simpa only [add_zero] using h
    let LHS : ℂ → F1ZSym := fun τ => D τ μ P0
    let RHS : ℂ → F1ZSym := fun τ => f1ZProd m 0 (f1ZProd 0 m (V τ μ) P) (Binv τ μ)
    let Δ : ℂ → F1ZSym := fun τ => f1ZSub (LHS τ) (RHS τ)
    have hP_out : f1ZIsAnalytic m W_out P := aZ_restrict hP hWout hWoutc hWoutSub
    have hV_s : f4FamilyIsAnalytic 0 D_t W_out (fun τ => V τ μ) :=
      aFamily_comp (F := fun x : ℂ × E => V x.1 x.2) (g := fun τ : ℂ => (τ, μ)) hV_fam hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    have hBinv_s : f4FamilyIsAnalytic 0 D_t W_out (fun τ => Binv τ μ) :=
      aFamily_comp (F := fun x : ℂ × E => Binv x.1 x.2) (g := fun τ : ℂ => (τ, μ)) hBinv_fam hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    have hVP_s : f4FamilyIsAnalytic m D_t W_out (fun τ => f1ZProd 0 m (V τ μ) P) := by
      have h := aFamily_prod hF1 hV_s (aFamily_const hDopen hP_out); simpa only [zero_add] using h
    have hRHS_s : f4FamilyIsAnalytic m D_t W_out RHS := by
      have h := aFamily_prod hF1 hVP_s hBinv_s; simpa only [add_zero] using h
    have hLHS_s : f4FamilyIsAnalytic m D_t W_out LHS := (hD_ode_1 μ hμ m P0 hP0_a).1
    have hΔ_s : f4FamilyIsAnalytic m D_t W_out Δ := aFamily_sub hLHS_s hRHS_s
    have hR1_s : f4FamilyIsAnalytic 1 D_t W_out (fun τ => R τ μ) :=
      aFamily_comp (F := fun x : ℂ × E => R x.1 x.2) (g := fun τ : ℂ => (τ, μ)) hR1_fam hDopen
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun τ hτ => ⟨hτ, hμ⟩)
    -- Initial value `Δ 0 = 0` on `W_out`
    have hInit : f1ZEqOn W_out (Δ 0) f1ZZero := by
      have hC0_out : f1ZIsAnalytic 0 W_out (C_0 μ) :=
        aFamily_eval (aFamily_restrict hC0_fam hΩ Subset.rfl hWout hWoutc hWoutSub) hμ
      have hC0s_out : f1ZIsAnalytic 0 W_out (f1ZAdjoint 0 (C_0 μ)) :=
        aFamily_eval (aFamily_restrict hC0adj_fam hΩ Subset.rfl hWout hWoutc hWoutSub) hμ
      have hC0P_out : f1ZIsAnalytic m W_out (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) := by
        have h := hZA.2.2.2.2.2.2.2.1 W_out 0 m _ _ hC0s_out hP_out; simpa only [zero_add] using h
      have hP0_out : f1ZIsAnalytic m W_out P0 := by
        have h := hZA.2.2.2.2.2.2.2.1 W_out m 0 _ _ hC0P_out hC0_out; simpa only [add_zero] using h
      have hC0r : f1ZEqOn W_out (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne :=
        fun e z hz => (hC0_spec μ hμ).2.2.1 e z (hWoutSub hz)
      have hLHS0 : f1ZEqOn W_out (LHS 0) P := by
        intro e z hz
        dsimp only [LHS, D]
        rw [(hC0_spec μ hμ).2.2.2 m P0 hP0_a e z hz]
        have hInner : f1ZEqOn W_out (f1ZProd 0 m (C_0 μ) P0) (f1ZProd m 0 P (C_0 μ)) := fun e' w hw => by
          dsimp only [P0]
          rw [← aProd_assoc_0m0 hF1 hC0_out hC0P_out hC0_out e' w hw]
          have hL : f1ZEqOn W_out (f1ZProd 0 m (C_0 μ) (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P)) P := fun e'' u hu => by
            rw [← aProd_assoc_00m hF1 hC0_out hC0s_out hP_out e'' u hu,
              hZP.1 W_out hWout 0 m _ f1ZOne P P hC0r (fun _ _ _ => rfl) e'' u hu,
              hZP.2.2.2.1 W_out m P hP_out e'' u hu]
          exact hZP.1 W_out hWout m 0 _ P (C_0 μ) (C_0 μ) hL (fun _ _ _ => rfl) e' w hw
        rw [hZP.1 W_out hWout m 0 _ _ _ _ hInner (fun _ _ _ => rfl) e z hz,
          aProd_assoc_m00 hF1 hP_out hC0_out hC0s_out e z hz,
          hZP.1 W_out hWout m 0 P P _ f1ZOne (fun _ _ _ => rfl) hC0r e z hz,
          hZP.2.2.2.2.1 W_out m P hP_out e z hz]
      have hRHS0 : f1ZEqOn W_out (RHS 0) P := fun e z hz => by
        dsimp only [RHS]
        have hVP0 : f1ZEqOn W_out (f1ZProd 0 m (V 0 μ) P) P := fun e' w hw =>
          (hZP.1 W_out hWout 0 m _ f1ZOne P P (hVB_init μ hμ).1 (fun _ _ _ => rfl) e' w hw).trans
            (hZP.2.2.2.1 W_out m P hP_out e' w hw)
        rw [hZP.1 W_out hWout m 0 _ P _ f1ZOne hVP0 (hVB_init μ hμ).2 e z hz,
          hZP.2.2.2.2.1 W_out m P hP_out e z hz]
      intro e z hz; dsimp only [Δ]; unfold f1ZSub f1ZZero; rw [hLHS0 e z hz, hRHS0 e z hz, sub_self]
    -- ODE `Δ' = [R, Δ]` on `D_t`
    have hODE : ∀ τ ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_out,
        HasDerivAt (fun s => Δ s d q.1 q.2) (f1ZComm 1 m (R τ μ) (Δ τ) d q.1 q.2) τ := by
      intro τ hτ d hdm q hq
      have hR_neg1_a := aFamily_eval₂ (F := R) hR_neg1_fam hτ hμ
      have hR1_a := aFamily_eval₂ (F := R) hR1_fam hτ hμ
      have hV_a := aFamily_eval₂ (F := V) hV_fam hτ hμ
      have hBinv_a := aFamily_eval₂ (F := Binv) hBinv_fam hτ hμ
      have hVP_a := aFamily_eval hVP_s hτ
      have hdL := (hD_ode_1 μ hμ m P0 hP0_a).2 τ hτ q hq d
      have hdV : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W_out,
          HasDerivAt (fun s => V s μ e z.1 z.2) (f1ZProd (-1) 0 (R τ μ) (V τ μ) e z.1 z.2) τ :=
        fun e he z hz => (hVB_ode τ hτ μ hμ e he z hz).1
      have hdBinv : ∀ e : ℤ, e ≤ 0 → ∀ z ∈ W_out,
          HasDerivAt (fun s => Binv s μ e z.1 z.2) (f1ZSmul (-1) (f1ZProd 0 (-1) (Binv τ μ) (R τ μ)) e z.1 z.2) τ :=
        fun e he z hz => by simpa only [f1ZSmul, neg_one_mul] using (hVB_ode τ hτ μ hμ e he z hz).2
      have hdVP : ∀ e : ℤ, e ≤ m → ∀ z ∈ W_out,
          HasDerivAt (fun s => f1ZProd 0 m (V s μ) P e z.1 z.2)
            (f1ZProd 0 m (f1ZProd (-1) 0 (R τ μ) (V τ μ)) P e z.1 z.2) τ := by
        intro e he z hz
        have h1 := aHasDerivAt_ZProd (G' := f1ZZero) hτ hV_s.1 (aFamily_const hDopen hP_out).1 hdV
          (fun e' _ z' _ => hasDerivAt_const τ (P e' z'.1 z'.2)) e (by omega) z hz
        have h0 : f1ZProd 0 m (V τ μ) f1ZZero e z.1 z.2 = 0 := by
          have hz0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext e' y p; simp [f1ZZero, f1ZSmul]
          rw [hz0, hZP.2.2.2.2.2.2.2.2.1 0 m W_out hWout 0 (V τ μ) f1ZZero
            (fun _ => analyticOnNhd_const) e z hz]; simp [f1ZSmul]
        rwa [h0, add_zero] at h1
      have hdR := aHasDerivAt_ZProd hτ hVP_s.1 hBinv_s.1 hdVP hdBinv d (by omega) q hq
      have hT1 : f1ZProd m 0 (f1ZProd 0 m (f1ZProd (-1) 0 (R τ μ) (V τ μ)) P) (Binv τ μ) d q.1 q.2 =
          f1ZProd 1 m (R τ μ) (RHS τ) d q.1 q.2 := by
        have hRV_eq : f1ZEqOn W_out (f1ZProd (-1) 0 (R τ μ) (V τ μ)) (f1ZProd 1 0 (R τ μ) (V τ μ)) :=
          fun e z hz => (hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout (-1) 1 0 0 (by omega) le_rfl _ _
            (hR_fil τ hτ μ hμ) hV_a.1 e z hz).symm
        have hRV_0 : f1ZIsAnalytic 0 W_out (f1ZProd (-1) 0 (R τ μ) (V τ μ)) :=
          hZA.2.2.1 W_out (-1) 0 (by omega) _ (by
            have h := hZA.2.2.2.2.2.2.2.1 W_out (-1) 0 _ _ hR_neg1_a hV_a
            simpa only [add_zero] using h)
        have hRVP_m : f1ZIsAnalytic m W_out (f1ZProd 0 m (f1ZProd (-1) 0 (R τ μ) (V τ μ)) P) := by
          have h := hZA.2.2.2.2.2.2.2.1 W_out 0 m _ _ hRV_0 hP_out
          simpa only [zero_add] using h
        have hAssoc10m : f1ZEqOn W_out (f1ZProd 1 m (f1ZProd 1 0 (R τ μ) (V τ μ)) P)
            (f1ZProd 1 m (R τ μ) (f1ZProd 0 m (V τ μ) P)) := by
          simpa only [add_zero, zero_add] using hZP.2.2.1 W_out 1 0 m (R τ μ) (V τ μ) P hR1_a hV_a hP_out
        have hAssoc1m0 : f1ZEqOn W_out (f1ZProd (1 + m) 0 (f1ZProd 1 m (R τ μ) (f1ZProd 0 m (V τ μ) P)) (Binv τ μ))
            (f1ZProd 1 m (R τ μ) (f1ZProd m 0 (f1ZProd 0 m (V τ μ) P) (Binv τ μ))) := by
          simpa only [add_zero] using hZP.2.2.1 W_out 1 m 0 (R τ μ) (f1ZProd 0 m (V τ μ) P) (Binv τ μ) hR1_a hVP_a hBinv_a
        have hRVP : f1ZEqOn W_out (f1ZProd 0 m (f1ZProd (-1) 0 (R τ μ) (V τ μ)) P)
            (f1ZProd 1 m (R τ μ) (f1ZProd 0 m (V τ μ) P)) := fun e z hz => by
          rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout 0 1 m m (by omega) le_rfl _ _ hRV_0.1 hP_out.1 e z hz,
            hZP.1 W_out hWout 1 m _ _ P P hRV_eq (fun _ _ _ => rfl) e z hz,
            hAssoc10m e z hz]
        rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout m (1 + m) 0 0 (by omega) le_rfl _ _ hRVP_m.1 hBinv_a.1 d q hq,
          hZP.1 W_out hWout (1 + m) 0 _ _ _ _ hRVP (fun _ _ _ => rfl) d q hq,
          hAssoc1m0 d q hq]
      have hT2 : f1ZProd m 0 (f1ZProd 0 m (V τ μ) P) (f1ZSmul (-1) (f1ZProd 0 (-1) (Binv τ μ) (R τ μ))) d q.1 q.2 =
          -(f1ZProd m 1 (RHS τ) (R τ μ) d q.1 q.2) := by
        have hBR_eq : f1ZEqOn W_out (f1ZProd 0 (-1) (Binv τ μ) (R τ μ)) (f1ZProd 0 1 (Binv τ μ) (R τ μ)) :=
          fun e z hz => (hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout 0 0 (-1) 1 le_rfl (by omega) _ _
            hBinv_a.1 (hR_fil τ hτ μ hμ) e z hz).symm
        have hBR_a : f1ZIsAnalytic 0 W_out (f1ZProd 0 (-1) (Binv τ μ) (R τ μ)) :=
          hZA.2.2.1 W_out (-1) 0 (by omega) _ (by
            have h := hZA.2.2.2.2.2.2.2.1 W_out 0 (-1) _ _ hBinv_a hR_neg1_a; simpa only [zero_add] using h)
        have hAssocm01 : f1ZEqOn W_out
            (f1ZProd m 1 (f1ZProd m 0 (f1ZProd 0 m (V τ μ) P) (Binv τ μ)) (R τ μ))
            (f1ZProd m 1 (f1ZProd 0 m (V τ μ) P) (f1ZProd 0 1 (Binv τ μ) (R τ μ))) := by
          simpa only [add_zero, zero_add] using hZP.2.2.1 W_out m 0 1 (f1ZProd 0 m (V τ μ) P) (Binv τ μ) (R τ μ) hVP_a hBinv_a hR1_a
        rw [hZP.2.2.2.2.2.2.2.2.1 m 0 W_out hWout (-1) _ _ (fun r => (hBR_a.2.2.2.1 r).1) d q hq]
        unfold f1ZSmul
        rw [← hF1.2.2.2.2.2.2.2.2.2.1.1 W_out hWout m m 0 1 le_rfl (by omega) _ _ hVP_a.1 hBR_a.1 d q hq,
          hZP.1 W_out hWout m 1 _ _ _ _ (fun _ _ _ => rfl) hBR_eq d q hq,
          ← hAssocm01 d q hq]
        dsimp only [RHS]; ring
      have hSub := hdL.sub hdR
      have hVal : f1ZComm 1 m (R τ μ) (LHS τ) d q.1 q.2 -
          (f1ZProd m 0 (f1ZProd 0 m (f1ZProd (-1) 0 (R τ μ) (V τ μ)) P) (Binv τ μ) d q.1 q.2 +
            f1ZProd m 0 (f1ZProd 0 m (V τ μ) P) (f1ZSmul (-1) (f1ZProd 0 (-1) (Binv τ μ) (R τ μ))) d q.1 q.2) =
          f1ZComm 1 m (R τ μ) (Δ τ) d q.1 q.2 := by
        rw [hT1, hT2, aComm_sub_right hF1 (aFamily_eval hLHS_s hτ) (aFamily_eval hRHS_s hτ) d q hq]
        unfold f1ZComm f1ZSub; ring
      rwa [hVal] at hSub
    have hZero := hF6.1 R_t W_out m (fun τ => R τ μ) Δ hRt hR1_s.1 hΔ_s.1 hInit hODE t ht
    intro d q hq
    have h1 := hZero d q hq
    dsimp only [Δ] at h1; unfold f1ZSub f1ZZero at h1
    have hEq := sub_eq_zero.mp h1
    dsimp only [LHS, RHS, P0] at hEq
    rw [hEq]
    exact hZP.1 W_out hWout m 0 _ _ _ _ (fun _ _ _ => rfl)
      (fun e z hz => (hVadj_eq t ht μ hμ e z hz).symm) d q hq
  -- Step 5: Full associator `C_evol = V(t, μ) C_0(μ)`
  have hC0_ext : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C_0 x.2) :=
    aFamily_restrict
      (aFamily_comp (g := Prod.snd) hC0_fam (hDopen.prod hΩ)
        (fun x _ => (ContinuousLinearMap.snd ℂ ℂ E).analyticAt x) (fun _ hx => hx.2))
      (hDopen.prod hΩ) Subset.rfl hWout hWoutc hWoutSub
  have hC0s_ext : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C_0 x.2)) :=
    aFamily_restrict
      (aFamily_comp (g := Prod.snd) hC0adj_fam (hDopen.prod hΩ)
        (fun x _ => (ContinuousLinearMap.snd ℂ ℂ E).analyticAt x) (fun _ hx => hx.2))
      (hDopen.prod hΩ) Subset.rfl hWout hWoutc hWoutSub
  have hCevol_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C_evol x.1 x.2) := by
    have h := aFamily_prod hF1 hV_fam hC0_ext; simpa only [add_zero] using h
  have hCevol_adj_eq : ∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1ZEqOn W_out (f1ZAdjoint 0 (C_evol t μ)) (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (f1ZAdjoint 0 (V t μ))) :=
    fun t ht μ hμ => hZP.2.2.2.2.2.2.2.2.2.2.2.1 W_out 0 0 (V t μ) (C_0 μ)
      (aFamily_eval₂ (F := V) hV_fam ht hμ) (aZ_restrict (aFamily_eval hC0_fam hμ) hWout hWoutc hWoutSub)
  have hCevol_adj_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C_evol x.1 x.2)) := by
    have h := aFamily_prod hF1 hC0s_ext hVadj_fam
    have h' : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out
        (fun x : ℂ × E => f1ZProd 0 0 (f1ZAdjoint 0 (C_0 x.2)) (f1ZAdjoint 0 (V x.1 x.2))) := by
      simpa only [add_zero] using h
    exact aFamily_congr h' (fun x hx d q hq => (hCevol_adj_eq x.1 hx.1 x.2 hx.2 d q hq).symm)
  have hCevol_pt : ∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass W_out (C_evol t μ) ∧
      f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C_evol t μ)) (C_evol t μ)) f1ZOne ∧
      f1ZEqOn W_out (f1ZProd 0 0 (C_evol t μ) (f1ZAdjoint 0 (C_evol t μ))) f1ZOne ∧
      ∀ m Q, f1ZIsAnalytic m W_in Q →
        f1ZEqOn W_out (D t μ Q)
          (f1ZProd m 0 (f1ZProd 0 m (C_evol t μ) Q) (f1ZAdjoint 0 (C_evol t μ))) := by
    intro t ht μ hμ
    have hV_a := aFamily_eval₂ (F := V) hV_fam ht hμ
    have hVs_a := aFamily_eval₂ (F := fun τ ν => f1ZAdjoint 0 (V τ ν)) hVadj_fam ht hμ
    have hC0_a := aFamily_eval hC0_fam hμ
    have hC0s_a := aFamily_eval hC0adj_fam hμ
    have hC0_out := aZ_restrict hC0_a hWout hWoutc hWoutSub
    have hC0s_out := aZ_restrict hC0s_a hWout hWoutc hWoutSub
    have hVu := hV_unit μ hμ (fun τ hτ => hR_neg1_skew τ hτ μ hμ) t ht
    have hC01_out : f1FirstUnitClass W_out (C_0 μ) :=
      ⟨fun d hd q hq => (hC0_spec μ hμ).1.1 d hd q (hWoutSub hq), fun q hq => (hC0_spec μ hμ).1.2 q (hWoutSub hq)⟩
    have hC0l_out : f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne :=
      fun d q hq => (hC0_spec μ hμ).2.1 d q (hWoutSub hq)
    have hC0r_out : f1ZEqOn W_out (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne :=
      fun d q hq => (hC0_spec μ hμ).2.2.1 d q (hWoutSub hq)
    refine ⟨aFirstUnitClass_prod (hVB_pt t ht μ hμ).1 hC01_out, ?_, ?_, ?_⟩
    · intro d q hq
      have hVC_a := aFamily_eval₂ (F := C_evol) hCevol_fam ht hμ
      rw [hZP.1 W_out hWout 0 0 _ _ _ _ (hCevol_adj_eq t ht μ hμ) (fun _ _ _ => rfl) d q hq,
        aProd_assoc_000 hF1 hC0s_out hVs_a hVC_a d q hq]
      have hMid : f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (V t μ)) (C_evol t μ)) (C_0 μ) := fun e z hz => by
        dsimp only [C_evol]
        rw [← aProd_assoc_000 hF1 hVs_a hV_a hC0_out e z hz,
          hZP.1 W_out hWout 0 0 _ f1ZOne _ _ hVu.2.1 (fun _ _ _ => rfl) e z hz,
          hZP.2.2.2.1 W_out 0 (C_0 μ) hC0_out e z hz]
      rw [hZP.1 W_out hWout 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid d q hq, hC0l_out d q hq]
    · intro d q hq
      rw [hZP.1 W_out hWout 0 0 _ _ _ _ (fun _ _ _ => rfl) (hCevol_adj_eq t ht μ hμ) d q hq]
      dsimp only [C_evol]
      rw [aProd_assoc_000 hF1 hV_a hC0_out
          (by have h := hZA.2.2.2.2.2.2.2.1 W_out 0 0 _ _ hC0s_out hVs_a; simpa only [add_zero] using h) d q hq]
      have hMid : f1ZEqOn W_out (f1ZProd 0 0 (C_0 μ) (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (f1ZAdjoint 0 (V t μ))))
          (f1ZAdjoint 0 (V t μ)) := fun e z hz => by
        rw [← aProd_assoc_000 hF1 hC0_out hC0s_out hVs_a e z hz,
          hZP.1 W_out hWout 0 0 _ f1ZOne _ _ hC0r_out (fun _ _ _ => rfl) e z hz,
          hZP.2.2.2.1 W_out 0 _ hVs_a e z hz]
      rw [hZP.1 W_out hWout 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid d q hq, hVu.2.2 d q hq]
    · intro m Q hQ
      have hC0Q_a : f1ZIsAnalytic m W_in (f1ZProd 0 m (C_0 μ) Q) := by
        have h := hZA.2.2.2.2.2.2.2.1 W_in 0 m _ _ hC0_a hQ; simpa only [zero_add] using h
      let P : F1ZSym := f1ZProd m 0 (f1ZProd 0 m (C_0 μ) Q) (f1ZAdjoint 0 (C_0 μ))
      have hP_a : f1ZIsAnalytic m W_in P := by
        have h := hZA.2.2.2.2.2.2.2.1 W_in m 0 _ _ hC0Q_a hC0s_a; simpa only [add_zero] using h
      have hConjBack : f1ZEqOn W_in (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (C_0 μ)) Q := by
        intro e z hz
        have h1 : f1ZEqOn W_in (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (f1ZProd m 0 Q (f1ZAdjoint 0 (C_0 μ))) := fun e' w hw => by
          dsimp only [P]
          rw [← aProd_assoc_0m0 hF1 hC0s_a hC0Q_a hC0s_a e' w hw]
          have hL : f1ZEqOn W_in (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) (f1ZProd 0 m (C_0 μ) Q)) Q := fun e'' u hu => by
            rw [← aProd_assoc_00m hF1 hC0s_a hC0_a hQ e'' u hu,
              hZP.1 W_in hWin 0 m _ f1ZOne Q Q (hC0_spec μ hμ).2.1 (fun _ _ _ => rfl) e'' u hu,
              hZP.2.2.2.1 W_in m Q hQ e'' u hu]
          exact hZP.1 W_in hWin m 0 _ Q _ _ hL (fun _ _ _ => rfl) e' w hw
        rw [hZP.1 W_in hWin m 0 _ _ _ _ h1 (fun _ _ _ => rfl) e z hz,
          aProd_assoc_m00 hF1 hQ hC0s_a hC0_a e z hz,
          hZP.1 W_in hWin m 0 Q Q _ f1ZOne (fun _ _ _ => rfl) (hC0_spec μ hμ).2.1 e z hz,
          hZP.2.2.2.2.1 W_in m Q hQ e z hz]
      have hQ_out : f1ZIsAnalytic m W_out Q := aZ_restrict hQ hWout hWoutc hWoutSub
      have hC0Q_out : f1ZIsAnalytic m W_out (f1ZProd 0 m (C_0 μ) Q) := by
        have h := hZA.2.2.2.2.2.2.2.1 W_out 0 m _ _ hC0_out hQ_out; simpa only [zero_add] using h
      have hCeQ_out : f1ZIsAnalytic m W_out (f1ZProd 0 m (C_evol t μ) Q) := by
        have h := hZA.2.2.2.2.2.2.2.1 W_out 0 m _ _ (aFamily_eval₂ (F := C_evol) hCevol_fam ht hμ) hQ_out
        simpa only [zero_add] using h
      intro d q hq
      rw [← (hD_loc t ht μ hμ).1 _ _ hConjBack d q hq, hV_impl t ht μ hμ m P hP_a d q hq]
      -- Simplify `V ((C_0 Q) C_0^*) V^* = (V C_0) Q (C_0^* V^*) = C_evol Q C_evol^*`
      have hLeft : f1ZEqOn W_out (f1ZProd 0 m (V t μ) P)
          (f1ZProd m 0 (f1ZProd 0 m (C_evol t μ) Q) (f1ZAdjoint 0 (C_0 μ))) := fun e z hz => by
        dsimp only [P, C_evol]
        rw [← aProd_assoc_0m0 hF1 hV_a hC0Q_out hC0s_out e z hz,
          hZP.1 W_out hWout m 0 _ _ _ _ (fun e' w hw =>
            (aProd_assoc_00m hF1 hV_a hC0_out hQ_out e' w hw).symm) (fun _ _ _ => rfl) e z hz]
      rw [hZP.1 W_out hWout m 0 _ _ _ _ hLeft (fun _ _ _ => rfl) d q hq,
        aProd_assoc_m00 hF1 hCeQ_out hC0s_out hVs_a d q hq,
        hZP.1 W_out hWout m 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => (hCevol_adj_eq t ht μ hμ e z hz).symm) d q hq]
  refine ⟨hR_neg1_fam, hR_neg1_skew, hD_ode_neg1, hV_fam, hVadj_fam,
    fun μ hμ => (hVB_init μ hμ).1,
    fun t ht μ hμ => ⟨(hVB_pt t ht μ hμ).1,
      (hV_unit μ hμ (fun τ hτ => hR_neg1_skew τ hτ μ hμ) t ht).2.1,
      (hV_unit μ hμ (fun τ hτ => hR_neg1_skew τ hτ μ hμ) t ht).2.2,
      fun d hd q hq => (hVB_ode t ht μ hμ d hd q hq).1,
      hV_impl t ht μ hμ⟩,
    hCevol_fam, hCevol_adj_fam,
    fun μ hμ d q hq => (hZP.1 W_out hWout 0 0 _ f1ZOne (C_0 μ) (C_0 μ) (hVB_init μ hμ).1 (fun _ _ _ => rfl) d q hq).trans
      (hZP.2.2.2.1 W_out 0 (C_0 μ) (aZ_restrict (aFamily_eval hC0_fam hμ) hWout hWoutc hWoutSub) d q hq),
    hCevol_pt, ?_⟩
  -- Step 6: Identification `C_sup = C_evol` on shrunk conic overlap `W' ⊆ W_out` via `T_f_8`
  intro W' C_sup hW' hW'c hW'sub hSup
  have hEqSup : ∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C_evol t μ) := by
    intro t ht μ hμ
    obtain ⟨hSa, hS1, hSl, hSr, hScoords⟩ := hSup t ht μ hμ
    have hCe_a : f1ZIsAnalytic 0 W' (C_evol t μ) :=
      aZ_restrict (aFamily_eval₂ (F := C_evol) hCevol_fam ht hμ) hW' hW'c hW'sub
    have hCe_pt := hCevol_pt t ht μ hμ
    have hCe_1 : f1FirstUnitClass W' (C_evol t μ) :=
      ⟨fun d hd q hq => hCe_pt.1.1 d hd q (hW'sub hq), fun q hq => hCe_pt.1.2 q (hW'sub hq)⟩
    have hCe_l : f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_evol t μ)) (C_evol t μ)) f1ZOne :=
      fun d q hq => hCe_pt.2.1 d q (hW'sub hq)
    exact aUnitary_unique_by_coords hF1 hF8 hW' hW'c hSa hS1 hSl hSr hCe_a hCe_1 hCe_l fun i d q hq =>
      (hScoords i d q hq).symm.trans (hCe_pt.2.2.2 0 (f1ZCoordY i) (aCoord_analytic hWin hWinc i) d q (hW'sub hq))
  have hSup_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) :=
    aFamily_congr (aFamily_restrict hCevol_fam (hDopen.prod hΩ) Subset.rfl hW' hW'c hW'sub)
      (fun x hx d q hq => (hEqSup x.1 hx.1 x.2 hx.2 d q hq).symm)
  have hSup_adj_fam : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => f1ZAdjoint 0 (C_sup x.1 x.2)) :=
    aFamily_congr (aFamily_restrict hCevol_adj_fam (hDopen.prod hΩ) Subset.rfl hW' hW'c hW'sub)
      (fun x hx => hZP.2.1 W' hW' hW'c 0 _ _ (fun d q hq => (hEqSup x.1 hx.1 x.2 hx.2 d q hq).symm))
  exact ⟨hEqSup, hSup_fam, hSup_adj_fam⟩

/-! ### Section 6: Clause (3) — Direct Bounded-Family Sheaf-Local `T_f_8` Clause (7) Comparison -/

private theorem aClause3 (hF8 : T_f_8_relative_normalized_inner_v1) (hF1 : T_f_1_local_model_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (W : Set F1PhasePt) (D : E → F1ZSym → F1ZSym)
    (hΩ : IsOpen Ω) (hW : IsOpen W) (hWc : f1IsConic W) (hWs : W ⊆ f1ConicSector)
    (hDloc : ∀ μ ∈ Ω, ∀ V : Set F1PhasePt, V ⊆ W → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (D μ) id)
    (hDcoord : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω W (fun μ => D μ (f1ZCoordY i))) :
    let C_F8 : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff D μ)
    f4FamilyIsAnalytic 0 Ω W C_F8 ∧
    f4FamilyIsAnalytic 0 Ω W (fun μ => f1ZAdjoint 0 (C_F8 μ)) ∧
    (∀ μ ∈ Ω,
      f1FirstUnitClass W (C_F8 μ) ∧
      f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (C_F8 μ)) (C_F8 μ)) f1ZOne ∧
      f1ZEqOn W (f1ZProd 0 0 (C_F8 μ) (f1ZAdjoint 0 (C_F8 μ))) f1ZOne ∧
      ∀ m A, f1ZIsAnalytic m W A →
        f1ZEqOn W (D μ A) (f1ZProd m 0 (f1ZProd 0 m (C_F8 μ) A) (f1ZAdjoint 0 (C_F8 μ)))) ∧
    ∀ (W' : Set F1PhasePt) (C_old : E → F1ZSym),
      IsOpen W' → f1IsConic W' → W' ⊆ W →
      (∀ μ ∈ Ω,
        f1ZIsAnalytic 0 W' (C_old μ) ∧
        f1FirstUnitClass W' (C_old μ) ∧
        f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_old μ)) (C_old μ)) f1ZOne ∧
        f1ZEqOn W' (f1ZProd 0 0 (C_old μ) (f1ZAdjoint 0 (C_old μ))) f1ZOne ∧
        ∀ i : Fin 3,
          f1ZEqOn W' (D μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 (C_old μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_old μ)))) →
      (∀ μ ∈ Ω, f1ZEqOn W' (C_old μ) (C_F8 μ)) ∧
      f4FamilyIsAnalytic 0 Ω W' C_old ∧
      f4FamilyIsAnalytic 0 Ω W' (fun μ => f1ZAdjoint 0 (C_old μ)) ∧
      ∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
        0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
        (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω) →
        f1JetEqOn N W'
          (f4ParamJet N a0 (fun a => C_old (γ a)))
          (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff D (γ a) i))) := by
  dsimp only
  have hDiff : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω W (fun μ => f4CoordDiff D μ i) := fun i =>
    aFamily_sub (hDcoord i) (aFamily_const hΩ (aCoord_analytic hW hWc i))
  obtain ⟨hCF8, hCF8adj, hCF8pt, _, hCF8jet⟩ :=
    hF8.2.2.2.2.2.2 E Ω W D hΩ hW hWc hWs hDloc hDiff
  let C_F8 : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff D μ)
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hCF8, hCF8adj,
    fun μ hμ => ⟨(hCF8pt μ hμ).1, (hCF8pt μ hμ).2.1, (hCF8pt μ hμ).2.2.1, (hCF8pt μ hμ).2.2.2.2.1⟩, ?_⟩
  intro W' C_old hW' hW'c hW'sub hOld
  have hEqOld : ∀ μ ∈ Ω, f1ZEqOn W' (C_old μ) (C_F8 μ) := by
    intro μ hμ
    obtain ⟨hOa, hO1, hOl, hOr, hOcoords⟩ := hOld μ hμ
    have hCa : f1ZIsAnalytic 0 W' (C_F8 μ) :=
      aFamily_eval (aFamily_restrict hCF8 hΩ Subset.rfl hW' hW'c hW'sub) hμ
    have hC1 : f1FirstUnitClass W' (C_F8 μ) :=
      ⟨fun d hd q hq => (hCF8pt μ hμ).1.1 d hd q (hW'sub hq),
        fun q hq => (hCF8pt μ hμ).1.2 q (hW'sub hq)⟩
    have hCl : f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_F8 μ)) (C_F8 μ)) f1ZOne :=
      fun d q hq => (hCF8pt μ hμ).2.1 d q (hW'sub hq)
    exact aUnitary_unique_by_coords hF1 hF8 hW' hW'c hOa hO1 hOl hOr hCa hC1 hCl fun i d q hq =>
      (hOcoords i d q hq).symm.trans
        ((hCF8pt μ hμ).2.2.2.2.1 0 (f1ZCoordY i) (aCoord_analytic hW hWc i) d q (hW'sub hq))
  have hOld_fam : f4FamilyIsAnalytic 0 Ω W' C_old :=
    aFamily_congr (aFamily_restrict hCF8 hΩ Subset.rfl hW' hW'c hW'sub)
      (fun μ hμ d q hq => (hEqOld μ hμ d q hq).symm)
  have hOld_adj_fam : f4FamilyIsAnalytic 0 Ω W' (fun μ => f1ZAdjoint 0 (C_old μ)) :=
    aFamily_congr (aFamily_restrict hCF8adj hΩ Subset.rfl hW' hW'c hW'sub)
      (fun μ hμ => hZP.2.1 W' hW' hW'c 0 _ _ (fun d q hq => (hEqOld μ hμ d q hq).symm))
  refine ⟨hEqOld, hOld_fam, hOld_adj_fam, ?_⟩
  intro N a0 r_a γ hra hγ hγΩ
  have hJetF8 := hCF8jet N a0 r_a γ hra hγ hγΩ
  intro d q hq
  have hEqJet : f4ParamJet N a0 (fun a => C_old (γ a)) d q.1 q.2 =
      f4ParamJet N a0 (fun a => C_F8 (γ a)) d q.1 q.2 := by
    unfold f4ParamJet f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : (fun a => C_old (γ a) d q.1 q.2) =ᶠ[𝓝 a0] fun a => C_F8 (γ a) d q.1 q.2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hra)) fun a ha =>
        hEqOld (γ a) (hγΩ a ha) d q hq
    dsimp only
    rw [hev.iteratedDeriv_eq k]
  exact hEqJet.trans (hJetF8 d q (hW'sub hq))

/-! ### Section 7: Main Theorem Assembly -/

theorem S_h_3_parameter_triple_associator_v1_v1
    (hF5 : T_f_5_negative_unit_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_v1)
    (hCauchy : T_holo_fderiv_cauchy_bound) :
    T_h_3_parameter_triple_associator_v1 :=
  ⟨aClause1 hF1 hCauchy,
   aClause2 hF5 hF6 hF8 hF1,
   aClause3 hF8 hF1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
