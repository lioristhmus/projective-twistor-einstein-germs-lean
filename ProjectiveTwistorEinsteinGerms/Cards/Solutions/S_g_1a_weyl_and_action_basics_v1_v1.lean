module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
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

private lemma sg1Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

open Filter Set
open scoped Topology BigOperators

/-! ### Part 1: Generic Directional Derivatives, Cauchy Estimates, Compact Thickening -/

private def sg1DirD {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℂ f x v

private def sg1DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)
private def sg1DirT : G1ModPt := (0, 1)
private def sg1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def sg1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private theorem sg1ModDq_eq (i : Fin 2) : g1ModDq i = sg1DirD (sg1DirQ i) := rfl
private theorem sg1ModDt_eq : g1ModDt = sg1DirD sg1DirT := rfl
private theorem sg1DY_eq (i : Fin 3) : f1DY i = sg1DirD (sg1DirY i) := rfl
private theorem sg1DP_eq (i : Fin 3) : f1DP i = sg1DirD (sg1DirP i) := rfl

private theorem sg1ZProd_apply (m n : ℤ) (P Q : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZProd m n P Q d y p =
      if d ≤ m + n then
        f1DropProd (f1ToDrop m P) (f1ToDrop n Q) (m + n - d).toNat y p
      else 0 := rfl

private theorem sg1ZAdjoint_apply (m : ℤ) (P : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZAdjoint m P d y p =
      if d ≤ m then
        f1DropAdjoint (f1ToDrop m P) (m - d).toNat y p
      else 0 := rfl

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

private theorem sg1Deriv_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {g : ℂ → E} {x v : E} {w0 : ℂ}
    (hg0 : g w0 = x) (hf : DifferentiableAt ℂ f x) (hg : HasDerivAt g v w0) :
    deriv (fun w => f (g w)) w0 = fderiv ℂ f x v := by
  have h : HasFDerivAt f (fderiv ℂ f x) (g w0) := by rw [hg0]; exact hf.hasFDerivAt
  exact (h.comp_hasDerivAt w0 hg).deriv

private theorem sg1DirD_of_const_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} (h : ∀ w : ℂ, f (x + w • v) = f x) :
    sg1DirD v f x = 0 := by
  by_cases hd : DifferentiableAt ℂ f x
  · have hL : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
      let M : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => x + M w) (M 1) 0 :=
        ((M.hasFDerivAt (x := 0)).const_add x).hasDerivAt
      have hMeq : (fun w : ℂ => x + M w) = fun w : ℂ => x + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    have h1 := sg1Deriv_comp (by simp) hd hL
    have h2 : deriv (fun w : ℂ => f (x + w • v)) 0 = 0 := by
      have heq : (fun w : ℂ => f (x + w • v)) = fun _ => f x := funext h
      rw [heq]; exact deriv_const 0 _
    exact h1.symm.trans h2
  · simp [sg1DirD, fderiv_zero_of_not_differentiableAt hd]

private def sg1CoordYCLM (j : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def sg1CoordPCLM (j : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem sg1ProjY_hasFDerivAt (j : Fin 3) (pt : F1PhasePt) :
    HasFDerivAt (fun q : F1PhasePt => q.1 j) (sg1CoordYCLM j) pt :=
  (sg1CoordYCLM j).hasFDerivAt

private theorem sg1ProjY_diffAt (j : Fin 3) (pt : F1PhasePt) :
    DifferentiableAt ℂ (fun q : F1PhasePt => q.1 j) pt :=
  (sg1ProjY_hasFDerivAt j pt).differentiableAt

private theorem sg1ProjY_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.1 j) pt :=
  (sg1CoordYCLM j).analyticAt pt

private theorem sg1ProjP_hasFDerivAt (j : Fin 3) (pt : F1PhasePt) :
    HasFDerivAt (fun q : F1PhasePt => q.2 j) (sg1CoordPCLM j) pt :=
  (sg1CoordPCLM j).hasFDerivAt

private theorem sg1ProjP_diffAt (j : Fin 3) (pt : F1PhasePt) :
    DifferentiableAt ℂ (fun q : F1PhasePt => q.2 j) pt :=
  (sg1ProjP_hasFDerivAt j pt).differentiableAt

private theorem sg1ProjP_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.2 j) pt :=
  (sg1CoordPCLM j).analyticAt pt

private def sg1BaseQCLM : F1PhasePt →L[ℂ] G1Q :=
  ContinuousLinearMap.pi fun k : Fin 2 => sg1CoordYCLM k.succ

private theorem sg1BaseQ_hasFDerivAt (pt : F1PhasePt) :
    HasFDerivAt g1BaseQ sg1BaseQCLM pt := by
  have heq : g1BaseQ = (sg1BaseQCLM : F1PhasePt → G1Q) := by
    ext pt k
    fin_cases k <;> rfl
  rw [heq]
  exact sg1BaseQCLM.hasFDerivAt

private theorem sg1BaseQ_analyticAt (pt : F1PhasePt) : AnalyticAt ℂ g1BaseQ pt := by
  have heq : g1BaseQ = (sg1BaseQCLM : F1PhasePt → G1Q) := by
    ext pt k
    fin_cases k <;> rfl
  rw [heq]
  exact sg1BaseQCLM.analyticAt pt

private theorem sg1AnalyticAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => w ^ k) z := by
  cases k with
  | ofNat n =>
    have heq : (fun w : ℂ => w ^ Int.ofNat n) = (id : ℂ → ℂ) ^ n :=
      funext fun w => zpow_natCast w n
    rw [heq]
    exact (analyticAt_id (𝕜 := ℂ)).pow n
  | negSucc n =>
    have heq : (fun w : ℂ => w ^ Int.negSucc n) = fun w : ℂ => (w ^ (n + 1))⁻¹ :=
      funext fun w => zpow_negSucc w n
    rw [heq]
    exact ((analyticAt_id (𝕜 := ℂ)).pow (n + 1)).inv (pow_ne_zero (n + 1) hz)

private theorem sg1P0_zpow_analyticAt (k : ℤ) {pt : F1PhasePt} (hp0 : pt.2 0 ≠ 0) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.2 0 ^ k) pt :=
  AnalyticAt.comp (f := fun q : F1PhasePt => q.2 0) (g := fun w : ℂ => w ^ k)
    (sg1AnalyticAt_zpow k hp0) (sg1ProjP_analyticAt 0 pt)

private theorem sg1Snd_zpow_analyticAt (k : ℤ) {qt : G1ModPt} (ht : qt.2 ≠ 0) :
    AnalyticAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
  AnalyticAt.comp (f := fun x : G1ModPt => x.2) (g := fun w : ℂ => w ^ k)
    (sg1AnalyticAt_zpow k ht) analyticAt_snd

private theorem sg1DifferentiableAt_zpow (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => w ^ k) z :=
  (hasDerivAt_zpow k z (Or.inl hz)).differentiableAt

private theorem sg1IteratedDeriv_pow_zero (k n : ℕ) :
    iteratedDeriv k (fun z : ℂ => z ^ n) 0 = if k = n then (n.factorial : ℂ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases n with
    | zero =>
      have hd : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := funext fun z => deriv_const z 1
      have h0 : (fun z : ℂ => z ^ (0 : ℕ)) = fun _ => (1 : ℂ) := funext fun _ => pow_zero _
      rw [h0, hd]
      cases k with
      | zero => simp
      | succ k => simp
    | succ n =>
      have hd : deriv (fun z : ℂ => z ^ (n + 1)) = fun z => ((n + 1 : ℕ) : ℂ) * z ^ n :=
        funext fun z => (hasDerivAt_pow (n + 1) z).deriv
      rw [hd, iteratedDeriv_const_mul_field, ih n]
      by_cases hkn : k = n
      · subst hkn
        simp [Nat.factorial_succ]
      · simp [hkn]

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

private theorem sg1DirD_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) (x : E) : sg1DirD v (fun _ => c) x = 0 := by
  simp [sg1DirD]

private theorem sg1DirD_iter_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) (c : ℂ) (x : E) :
    (sg1DirD v)^[n] (fun _ => c) x = if n = 0 then c else 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n _ =>
    rw [Function.iterate_succ_apply]
    have h0 : sg1DirD v (fun _ => c) = fun _ => 0 := funext (sg1DirD_const v c)
    rw [h0]
    have hz : ∀ k : ℕ, (sg1DirD v)^[k] (fun _ : E => (0 : ℂ)) = fun _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        exact funext (sg1DirD_const v 0)
    rw [hz n]
    simp

private theorem sg1DirD_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg1DirD v (fun y => f y + g y) x = sg1DirD v f x + sg1DirD v g x := by
  unfold sg1DirD
  rw [fderiv_fun_add hf hg]
  rfl

private theorem sg1DirD_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg1DirD v (fun y => f y - g y) x = sg1DirD v f x - sg1DirD v g x := by
  unfold sg1DirD
  rw [fderiv_fun_sub hf hg]
  rfl

private theorem sg1DirD_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {x : E} :
    sg1DirD v (fun y => -f y) x = -sg1DirD v f x := by
  unfold sg1DirD
  rw [fderiv_fun_neg]
  rfl

private theorem sg1DirD_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (c : ℂ) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    sg1DirD v (fun y => c * f y) x = c * sg1DirD v f x := by
  unfold sg1DirD
  rw [fderiv_const_mul hf]
  rfl

private theorem sg1DirD_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    sg1DirD v (fun y => f y * g y) x = sg1DirD v f x * g x + f x * sg1DirD v g x := by
  unfold sg1DirD
  rw [fderiv_fun_mul hf hg]
  change (f x • fderiv ℂ g x) v + (g x • fderiv ℂ f x) v = _
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem sg1DirD_finset_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (v : E) (F : ι → E → ℂ) {x : E}
    (hF : ∀ a ∈ s, DifferentiableAt ℂ (F a) x) :
    sg1DirD v (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, sg1DirD v (F a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg1DirD]
  | insert a s ha ih =>
    have hFa : DifferentiableAt ℂ (F a) x := hF a (Finset.mem_insert_self a s)
    have hFs : DifferentiableAt ℂ (fun y => ∑ b ∈ s, F b y) x :=
      DifferentiableAt.fun_sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have h1 : (fun y => ∑ b ∈ insert a s, F b y) = fun y => F a y + ∑ b ∈ s, F b y :=
      funext fun y => Finset.sum_insert ha
    rw [h1, sg1DirD_add v hFa hFs, ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha]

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

private theorem sg1DirD_iter_add_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (m n : ℕ) (f : E → ℂ) :
    (sg1DirD v)^[m] ((sg1DirD v)^[n] f) = (sg1DirD v)^[m + n] f := by
  rw [← Function.iterate_add_apply]

private theorem sg1DirD_iter_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃x⦄, x ∈ U → (sg1DirD v)^[n] (fun y => f y + g y) x =
      (sg1DirD v)^[n] f x + (sg1DirD v)^[n] g x := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1DirD_congr v hU ih hx]
    exact sg1DirD_add v (sg1DirD_iter_analyticOnNhd v n hf x hx).differentiableAt
      (sg1DirD_iter_analyticOnNhd v n hg x hx).differentiableAt

private theorem sg1DirD_iter_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) (c : ℂ) {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃x⦄, x ∈ U → (sg1DirD v)^[n] (fun y => c * f y) x = c * (sg1DirD v)^[n] f x := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1DirD_congr v hU ih hx]
    exact sg1DirD_smul v c (sg1DirD_iter_analyticOnNhd v n hf x hx).differentiableAt

private theorem sg1DirD_iter_finset_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U)
    (F : ι → E → ℂ) (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ ⦃x⦄, x ∈ U → (sg1DirD v)^[n] (fun y => ∑ a ∈ s, F a y) x =
      ∑ a ∈ s, (sg1DirD v)^[n] (F a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _
    simp [sg1DirD_iter_const]
  | insert a s ha ih =>
    intro x hx
    have h1 : (fun y => ∑ b ∈ insert a s, F b y) = fun y => F a y + ∑ b ∈ s, F b y :=
      funext fun y => Finset.sum_insert ha
    have hFa : AnalyticOnNhd ℂ (F a) U := hF a (Finset.mem_insert_self a s)
    have hFs : AnalyticOnNhd ℂ (fun y => ∑ b ∈ s, F b y) U := fun y hy =>
      Finset.analyticAt_fun_sum s fun b hb => hF b (Finset.mem_insert_of_mem hb) y hy
    rw [h1, sg1DirD_iter_add v n hU hFa hFs hx,
      ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) hx, Finset.sum_insert ha]

private theorem sg1DirD_iter_mul_const_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {a f : E → ℂ}
    (ha : AnalyticOnNhd ℂ a U) (hf : AnalyticOnNhd ℂ f U)
    (ha0 : ∀ x ∈ U, sg1DirD v a x = 0) :
    ∀ ⦃x⦄, x ∈ U → (sg1DirD v)^[n] (fun y => a y * f y) x = a x * (sg1DirD v)^[n] f x := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1DirD_congr v hU ih hx]
    rw [sg1DirD_mul v (ha x hx).differentiableAt
      (sg1DirD_iter_analyticOnNhd v n hf x hx).differentiableAt, ha0 x hx]
    ring

private theorem sg1DirD_iter_leibniz {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (n : ℕ) {U : Set E} (hU : IsOpen U) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃x⦄, x ∈ U → (sg1DirD v)^[n] (fun y => f y * g y) x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f x * (sg1DirD v)^[n - k] g x := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    rw [sg1DirD_congr v hU ih hx]
    have hdiff : ∀ k ∈ Finset.range (n + 1),
        DifferentiableAt ℂ (fun y => (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f y *
          (sg1DirD v)^[n - k] g y) x := fun k _ =>
      ((differentiableAt_const _).fun_mul
        (sg1DirD_iter_analyticOnNhd v k hf x hx).differentiableAt).fun_mul
        (sg1DirD_iter_analyticOnNhd v (n - k) hg x hx).differentiableAt
    rw [sg1DirD_finset_sum (Finset.range (n + 1)) v _ hdiff]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        sg1DirD v (fun y => (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f y *
          (sg1DirD v)^[n - k] g y) x =
        (Nat.choose n k : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n - k] g x +
        (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f x * (sg1DirD v)^[n + 1 - k] g x := by
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have h1 : (fun y => (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f y *
          (sg1DirD v)^[n - k] g y) =
          fun y => (Nat.choose n k : ℂ) * ((sg1DirD v)^[k] f y * (sg1DirD v)^[n - k] g y) :=
        funext fun y => mul_assoc _ _ _
      rw [h1, sg1DirD_smul v _ ((sg1DirD_iter_analyticOnNhd v k hf x hx).differentiableAt.fun_mul
        (sg1DirD_iter_analyticOnNhd v (n - k) hg x hx).differentiableAt),
        sg1DirD_mul v (sg1DirD_iter_analyticOnNhd v k hf x hx).differentiableAt
          (sg1DirD_iter_analyticOnNhd v (n - k) hg x hx).differentiableAt]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', Function.iterate_succ_apply']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n - k] g x =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n + 1 - (k + 1)] g x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    rw [hA]
    -- Split RHS range (n + 2) into k = 0, middle, and k = n + 1 via Finset.sum_range_succ'
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : ℂ) *
      (sg1DirD v)^[k] f x * (sg1DirD v)^[n + 1 - k] g x) (n + 1)]
    have hA_split := Finset.sum_range_succ
      (fun k => (Nat.choose n k : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n + 1 - (k + 1)] g x) n
    have hB_split := Finset.sum_range_succ'
      (fun k => (Nat.choose n k : ℂ) * (sg1DirD v)^[k] f x * (sg1DirD v)^[n + 1 - k] g x) n
    rw [hA_split, hB_split]
    rw [Finset.sum_range_succ
      (fun k => (Nat.choose (n + 1) (k + 1) : ℂ) * (sg1DirD v)^[k + 1] f x *
        (sg1DirD v)^[n + 1 - (k + 1)] g x) n]
    have hmid : ∑ k ∈ Finset.range n,
        (Nat.choose (n + 1) (k + 1) : ℂ) * (sg1DirD v)^[k + 1] f x *
          (sg1DirD v)^[n + 1 - (k + 1)] g x =
        (∑ k ∈ Finset.range n,
          (Nat.choose n k : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n + 1 - (k + 1)] g x) +
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℂ) * (sg1DirD v)^[k + 1] f x * (sg1DirD v)^[n + 1 - (k + 1)] g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self]
    ring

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

/-- Compact thickening of a compact subset `K` of an open subset `U` of a proper normed space. -/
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

private theorem sg1IsConic_g1ConeDom (V : Set G1Q) : g1ModIsConic (g1ConeDom V) := by
  intro qt hqt c hc
  exact ⟨hqt.1, mul_ne_zero hc hqt.2⟩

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

private theorem sg1IsConic_g1Tube (V : Set G1Q) (rZ rTheta : ℝ) :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  rcases hpt with ⟨hp0, hq, hz, ht1, ht2⟩
  refine ⟨mul_ne_zero hc hp0, hq, hz, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using ht1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using ht2

private theorem sg1Embed_mem_g1Tube {V : Set G1Q} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) {q : G1Q} (hq : q ∈ V) :
    (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta := by
  refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have hbase : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; fin_cases i <;> rfl
  rwa [hbase]

/-- 3D Cauchy bound on `G1ModPt` for `g1ModIterQ ![b0, b1] (g1ModIterT a f)`. -/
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

/-- 3D Cauchy bound on `F1PhasePt` for `(f1DY 0)^[h] (f1DP 1)^[b0] (f1DP 2)^[b1] g`. -/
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

/-- Homogeneity preservation under `g1ModDq` and degree drop under `g1ModDt`. -/
private theorem sg1ModDq_homog (i : Fin 2) {d : ℤ} {W : Set G1ModPt} (hW : IsOpen W)
    (hWc : g1ModIsConic W) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W)
    (hfh : g1ModIsHomog d W f) : g1ModIsHomog d W (g1ModDq i f) := by
  intro qt hqt c hc
  have hqt' : (qt.1, c * qt.2) ∈ W := hWc qt hqt c hc
  have hL : HasDerivAt (fun w : ℂ => (qt.1 + w • Pi.single i 1, c * qt.2)) (sg1DirQ i) 0 := by
    let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirQ i)
    have hM : HasDerivAt (fun w : ℂ => (qt.1, c * qt.2) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => (qt.1, c * qt.2) + M w) =
        fun w : ℂ => (qt.1 + w • Pi.single i 1, c * qt.2) :=
      funext fun w => by ext <;> simp [M, sg1DirQ]
    have hM1 : M 1 = sg1DirQ i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hR : HasDerivAt (fun w : ℂ => (qt.1 + w • Pi.single i 1, qt.2)) (sg1DirQ i) 0 := by
    let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirQ i)
    have hM : HasDerivAt (fun w : ℂ => qt + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => qt + M w) =
        fun w : ℂ => (qt.1 + w • Pi.single i 1, qt.2) :=
      funext fun w => by ext <;> simp [M, sg1DirQ]
    have hM1 : M 1 = sg1DirQ i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hd1 := sg1Deriv_comp (by simp) (hf _ hqt').differentiableAt hL
  have hd2 : deriv (fun w : ℂ => c ^ d * f (qt.1 + w • Pi.single i 1, qt.2)) 0 =
      c ^ d * g1ModDq i f qt := by
    have h := sg1Deriv_comp (by simp) (hf _ hqt).differentiableAt hR
    rw [deriv_const_mul_field, h]
    rfl
  have hev : (fun w : ℂ => f (qt.1 + w • Pi.single i 1, c * qt.2)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => c ^ d * f (qt.1 + w • Pi.single i 1, qt.2) := by
    have hcont : ContinuousAt (fun w : ℂ => (qt.1 + w • Pi.single i 1, qt.2)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have hmem : (fun w : ℂ => (qt.1 + w • Pi.single i 1, qt.2)) ⁻¹' W ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds (by simpa using hW.mem_nhds hqt)
    filter_upwards [hmem] with w hw
    exact hfh _ hw c hc
  rw [← hev.deriv_eq] at hd2
  exact hd1.symm.trans hd2

private theorem sg1ModDt_homog {d : ℤ} {W : Set G1ModPt} (hW : IsOpen W)
    (hWc : g1ModIsConic W) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W)
    (hfh : g1ModIsHomog d W f) : g1ModIsHomog (d - 1) W (g1ModDt f) := by
  intro qt hqt c hc
  have hqt' : (qt.1, c * qt.2) ∈ W := hWc qt hqt c hc
  have hL : HasDerivAt (fun w : ℂ => (qt.1, c * (qt.2 + w))) (c • sg1DirT) 0 := by
    let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (c • sg1DirT)
    have hM : HasDerivAt (fun w : ℂ => (qt.1, c * qt.2) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => (qt.1, c * qt.2) + M w) =
        fun w : ℂ => (qt.1, c * (qt.2 + w)) := by
      ext w
      · simp [M, sg1DirT]
      · simp [M, sg1DirT]; ring
    have hM1 : M 1 = c • sg1DirT := by simp [M]
    rwa [hMeq, hM1] at hM
  have hR : HasDerivAt (fun w : ℂ => (qt.1, qt.2 + w)) sg1DirT 0 := by
    let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) sg1DirT
    have hM : HasDerivAt (fun w : ℂ => qt + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => qt + M w) = fun w : ℂ => (qt.1, qt.2 + w) := by
      ext w <;> simp [M, sg1DirT]
    have hM1 : M 1 = sg1DirT := by simp [M]
    rwa [hMeq, hM1] at hM
  have hd1 : deriv (fun w : ℂ => f (qt.1, c * (qt.2 + w))) 0 = c * g1ModDt f (qt.1, c * qt.2) := by
    have h := sg1Deriv_comp (by simp) (hf _ hqt').differentiableAt hL
    rw [h, map_smul, smul_eq_mul]
    rfl
  have hd2 : deriv (fun w : ℂ => c ^ d * f (qt.1, qt.2 + w)) 0 = c ^ d * g1ModDt f qt := by
    have h := sg1Deriv_comp (by simp) (hf _ hqt).differentiableAt hR
    rw [deriv_const_mul_field, h]
    rfl
  have hev : (fun w : ℂ => f (qt.1, c * (qt.2 + w))) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => c ^ d * f (qt.1, qt.2 + w) := by
    have hcont : ContinuousAt (fun w : ℂ => (qt.1, qt.2 + w)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
    have hmem : (fun w : ℂ => (qt.1, qt.2 + w)) ⁻¹' W ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds (by simpa using hW.mem_nhds hqt)
    filter_upwards [hmem] with w hw
    exact hfh _ hw c hc
  have heq : c * g1ModDt f (qt.1, c * qt.2) = c ^ d * g1ModDt f qt := by
    rw [← hd1, hev.deriv_eq, hd2]
  have hpow : c ^ d = c * c ^ (d - 1) := by
    rw [← zpow_one_add₀ hc, add_sub_cancel]
  rw [hpow, mul_assoc] at heq
  exact mul_left_cancel₀ hc heq

private theorem sg1ModIterQ_homog (β : Fin 2 → ℕ) {d : ℤ} {W : Set G1ModPt} (hW : IsOpen W)
    (hWc : g1ModIsConic W) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W)
    (hfh : g1ModIsHomog d W f) : g1ModIsHomog d W (g1ModIterQ β f) := by
  have hiter : ∀ (i : Fin 2) (k : ℕ) (g : G1ModPt → ℂ),
      AnalyticOnNhd ℂ g W → g1ModIsHomog d W g → g1ModIsHomog d W ((g1ModDq i)^[k] g) := by
    intro i k
    induction k with
    | zero => intro _ _ hg; exact hg
    | succ k ih =>
      intro g hg hgh
      rw [Function.iterate_succ_apply']
      exact sg1ModDq_homog i hW hWc (sg1DirD_iter_analyticOnNhd (sg1DirQ i) k hg) (ih g hg hgh)
  exact hiter 1 (β 1) _ (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) (β 0) hf) (hiter 0 (β 0) f hf hfh)

private theorem sg1WeylZ_analyticOnNhd {W : Set G1ModPt} (hW0 : ∀ qt ∈ W, qt.2 ≠ 0)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) : AnalyticOnNhd ℂ (g1WeylZ f) W := by
  intro qt hqt
  have ht : AnalyticAt ℂ (fun x : G1ModPt => x.2) qt := analyticAt_snd
  have h1 : AnalyticAt ℂ (fun x : G1ModPt => -g1ModDt f x) qt :=
    (sg1DirD_analyticAt sg1DirT (hf qt hqt)).neg
  have h2 : AnalyticAt ℂ (fun x : G1ModPt => (1 / (2 * x.2)) * f x) qt :=
    ((analyticAt_const.div (analyticAt_const.mul ht)
      (mul_ne_zero two_ne_zero (hW0 qt hqt))).mul (hf qt hqt))
  exact h1.add h2

private theorem sg1WeylZ_iter_analyticOnNhd (h : ℕ) {W : Set G1ModPt} (hW0 : ∀ qt ∈ W, qt.2 ≠ 0)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) : AnalyticOnNhd ℂ (g1WeylZ^[h] f) W := by
  induction h with
  | zero => exact hf
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact sg1WeylZ_analyticOnNhd hW0 ih

private theorem sg1WeylZ_homog {d : ℤ} {W : Set G1ModPt} (hW : IsOpen W)
    (hWc : g1ModIsConic W) (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (hfh : g1ModIsHomog d W f) :
    g1ModIsHomog (d - 1) W (g1WeylZ f) := by
  intro qt hqt c hc
  unfold g1WeylZ
  rw [sg1ModDt_homog hW hWc hf hfh qt hqt c hc, hfh qt hqt c hc]
  have ht : qt.2 ≠ 0 := hW0 qt hqt
  have hpow : c ^ d = c * c ^ (d - 1) := by
    rw [← zpow_one_add₀ hc, add_sub_cancel]
  rw [hpow]
  field_simp [hc, ht]

private theorem sg1WeylZ_iter_homog (h : ℕ) {d : ℤ} {W : Set G1ModPt} (hW : IsOpen W)
    (hWc : g1ModIsConic W) (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (hfh : g1ModIsHomog d W f) :
    g1ModIsHomog (d - (h : ℤ)) W (g1WeylZ^[h] f) := by
  induction h with
  | zero => simpa using hfh
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    have h1 := sg1WeylZ_homog hW hWc hW0 (sg1WeylZ_iter_analyticOnNhd h hW0 hf) ih
    have heq : d - (h : ℤ) - 1 = d - ((h + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at h1

private theorem sg1WeylZ_congr {W : Set G1ModPt} (hW : IsOpen W) {f g : G1ModPt → ℂ}
    (hfg : Set.EqOn f g W) : Set.EqOn (g1WeylZ f) (g1WeylZ g) W := by
  intro qt hqt
  unfold g1WeylZ
  rw [sg1ModDt_eq, sg1DirD_congr sg1DirT hW hfg hqt, hfg hqt]

private theorem sg1WeylZ_iter_congr (h : ℕ) {W : Set G1ModPt} (hW : IsOpen W) {f g : G1ModPt → ℂ}
    (hfg : Set.EqOn f g W) : Set.EqOn (g1WeylZ^[h] f) (g1WeylZ^[h] g) W := by
  induction h with
  | zero => exact hfg
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg1WeylZ_congr hW ih hqt

private theorem sg1WeylZ_add {W : Set G1ModPt} {f g : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g W) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ (fun x => f x + g x) qt = g1WeylZ f qt + g1WeylZ g qt := by
  intro qt hqt
  unfold g1WeylZ
  rw [sg1ModDt_eq, sg1DirD_add sg1DirT (hf qt hqt).differentiableAt (hg qt hqt).differentiableAt]
  ring

private theorem sg1WeylZ_smul (c : ℂ) {W : Set G1ModPt} {f : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ (fun x => c * f x) qt = c * g1WeylZ f qt := by
  intro qt hqt
  unfold g1WeylZ
  rw [sg1ModDt_eq, sg1DirD_smul sg1DirT c (hf qt hqt).differentiableAt]
  ring

private theorem sg1WeylZ_iter_add (h : ℕ) {W : Set G1ModPt} (hW : IsOpen W)
    (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f g : G1ModPt → ℂ}
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g W) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ^[h] (fun x => f x + g x) qt =
      g1WeylZ^[h] f qt + g1WeylZ^[h] g qt := by
  induction h with
  | zero => intro _ _; rfl
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1WeylZ_congr hW ih hqt]
    exact sg1WeylZ_add (sg1WeylZ_iter_analyticOnNhd h hW0 hf)
      (sg1WeylZ_iter_analyticOnNhd h hW0 hg) hqt

private theorem sg1WeylZ_iter_smul (h : ℕ) (c : ℂ) {W : Set G1ModPt} (hW : IsOpen W)
    (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ^[h] (fun x => c * f x) qt = c * g1WeylZ^[h] f qt := by
  induction h with
  | zero => intro _ _; rfl
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [sg1WeylZ_congr hW ih hqt]
    exact sg1WeylZ_smul c (sg1WeylZ_iter_analyticOnNhd h hW0 hf) hqt

private theorem sg1WeylZ_iter_zero (h : ℕ) (qt : G1ModPt) :
    g1WeylZ^[h] (fun _ => (0 : ℂ)) qt = 0 := by
  induction h generalizing qt with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    have h0 : g1WeylZ^[h] (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
    rw [h0]
    simp [g1WeylZ, g1ModDt]

private theorem sg1WeylZ_mul_q {W : Set G1ModPt} {a : G1Q → ℂ} {f : G1ModPt → ℂ}
    (ha : ∀ qt ∈ W, DifferentiableAt ℂ (fun x : G1ModPt => a x.1) qt)
    (hf : ∀ qt ∈ W, DifferentiableAt ℂ f qt) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ (fun x => a x.1 * f x) qt = a qt.1 * g1WeylZ f qt := by
  intro qt hqt
  unfold g1WeylZ
  have hda : sg1DirD sg1DirT (fun x : G1ModPt => a x.1) qt = 0 :=
    sg1DirD_of_const_along sg1DirT fun w => by simp [sg1DirT]
  rw [sg1ModDt_eq, sg1DirD_mul sg1DirT (ha qt hqt) (hf qt hqt), hda]
  ring

private theorem sg1WeylZ_finset_sum {ι : Type} (s : Finset ι) {W : Set G1ModPt}
    (F : ι → G1ModPt → ℂ) (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) W) :
    ∀ ⦃qt⦄, qt ∈ W → g1WeylZ (fun x => ∑ a ∈ s, F a x) qt = ∑ a ∈ s, g1WeylZ (F a) qt := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro qt _
    simp [g1WeylZ, g1ModDt]
  | insert a s ha ih =>
    intro qt hqt
    have h1 : (fun x => ∑ b ∈ insert a s, F b x) = fun x => F a x + ∑ b ∈ s, F b x :=
      funext fun x => Finset.sum_insert ha
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : AnalyticOnNhd ℂ (fun x => ∑ b ∈ s, F b x) W := fun y hy =>
      Finset.analyticAt_fun_sum s fun b hb => hF b (Finset.mem_insert_of_mem hb) y hy
    rw [h1, sg1WeylZ_add hFa hFs hqt, ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) hqt,
      Finset.sum_insert ha]

private theorem sg1Phase_DY_homog (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfh : f1IsHomog d U f) : f1IsHomog d U (f1DY i f) := by
  intro pt hpt c hc
  have hpt' : (pt.1, c • pt.2) ∈ U := hUc pt hpt c hc
  have hL : HasDerivAt (fun w : ℂ => (pt.1 + w • Pi.single i 1, c • pt.2)) (sg1DirY i) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirY i)
    have hM : HasDerivAt (fun w : ℂ => (pt.1, c • pt.2) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => (pt.1, c • pt.2) + M w) =
        fun w : ℂ => (pt.1 + w • Pi.single i 1, c • pt.2) :=
      funext fun w => by ext <;> simp [M, sg1DirY]
    have hM1 : M 1 = sg1DirY i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hR : HasDerivAt (fun w : ℂ => (pt.1 + w • Pi.single i 1, pt.2)) (sg1DirY i) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirY i)
    have hM : HasDerivAt (fun w : ℂ => pt + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => pt + M w) =
        fun w : ℂ => (pt.1 + w • Pi.single i 1, pt.2) :=
      funext fun w => by ext <;> simp [M, sg1DirY]
    have hM1 : M 1 = sg1DirY i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hd1 := sg1Deriv_comp (by simp) (hf _ hpt').differentiableAt hL
  have hd2 : deriv (fun w : ℂ => c ^ d * f (pt.1 + w • Pi.single i 1, pt.2)) 0 =
      c ^ d * f1DY i f pt := by
    have h := sg1Deriv_comp (by simp) (hf _ hpt).differentiableAt hR
    rw [deriv_const_mul_field, h]
    rfl
  have hev : (fun w : ℂ => f (pt.1 + w • Pi.single i 1, c • pt.2)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => c ^ d * f (pt.1 + w • Pi.single i 1, pt.2) := by
    have hcont : ContinuousAt (fun w : ℂ => (pt.1 + w • Pi.single i 1, pt.2)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have hmem : (fun w : ℂ => (pt.1 + w • Pi.single i 1, pt.2)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hpt)
    filter_upwards [hmem] with w hw
    exact hfh _ hw c hc
  rw [← hev.deriv_eq] at hd2
  exact hd1.symm.trans hd2

private theorem sg1Phase_DP_homog (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfh : f1IsHomog d U f) : f1IsHomog (d - 1) U (f1DP i f) := by
  intro pt hpt c hc
  have hpt' : (pt.1, c • pt.2) ∈ U := hUc pt hpt c hc
  have hL : HasDerivAt (fun w : ℂ => (pt.1, c • (pt.2 + w • Pi.single i 1))) (c • sg1DirP i) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (c • sg1DirP i)
    have hM : HasDerivAt (fun w : ℂ => (pt.1, c • pt.2) + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => (pt.1, c • pt.2) + M w) =
        fun w : ℂ => (pt.1, c • (pt.2 + w • Pi.single i 1)) := by
      ext w j
      · simp [M, sg1DirP]
      · simp [M, sg1DirP, Pi.smul_apply, smul_eq_mul]; ring
    have hM1 : M 1 = c • sg1DirP i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hR : HasDerivAt (fun w : ℂ => (pt.1, pt.2 + w • Pi.single i 1)) (sg1DirP i) 0 := by
    let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirP i)
    have hM : HasDerivAt (fun w : ℂ => pt + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => pt + M w) = fun w : ℂ => (pt.1, pt.2 + w • Pi.single i 1) := by
      ext w j <;> simp [M, sg1DirP]
    have hM1 : M 1 = sg1DirP i := by simp [M]
    rwa [hMeq, hM1] at hM
  have hd1 : deriv (fun w : ℂ => f (pt.1, c • (pt.2 + w • Pi.single i 1))) 0 =
      c * f1DP i f (pt.1, c • pt.2) := by
    have h := sg1Deriv_comp (by simp) (hf _ hpt').differentiableAt hL
    rw [h, map_smul, smul_eq_mul]
    rfl
  have hd2 : deriv (fun w : ℂ => c ^ d * f (pt.1, pt.2 + w • Pi.single i 1)) 0 =
      c ^ d * f1DP i f pt := by
    have h := sg1Deriv_comp (by simp) (hf _ hpt).differentiableAt hR
    rw [deriv_const_mul_field, h]
    rfl
  have hev : (fun w : ℂ => f (pt.1, c • (pt.2 + w • Pi.single i 1))) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => c ^ d * f (pt.1, pt.2 + w • Pi.single i 1) := by
    have hcont : ContinuousAt (fun w : ℂ => (pt.1, pt.2 + w • Pi.single i 1)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hmem : (fun w : ℂ => (pt.1, pt.2 + w • Pi.single i 1)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hpt)
    filter_upwards [hmem] with w hw
    exact hfh _ hw c hc
  have heq : c * f1DP i f (pt.1, c • pt.2) = c ^ d * f1DP i f pt := by
    rw [← hd1, hev.deriv_eq, hd2]
  have hpow : c ^ d = c * c ^ (d - 1) := by
    rw [← zpow_one_add₀ hc, add_sub_cancel]
  rw [hpow, mul_assoc] at heq
  exact mul_left_cancel₀ hc heq

/-! ### Part 2: Weyl Commutation Relations, `P_0`, Ore Identities, and `Z^h(t^s f)` -/

private theorem sg1ModDt_snd (qt : G1ModPt) : g1ModDt (fun x : G1ModPt => x.2) qt = 1 := by
  have h : HasFDerivAt (fun x : G1ModPt => x.2) (ContinuousLinearMap.snd ℂ G1Q ℂ) qt :=
    hasFDerivAt_snd
  have := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L sg1DirT) h.fderiv
  simpa [g1ModDt, sg1DirT] using this

private theorem sg1ModDq_snd (i : Fin 2) (qt : G1ModPt) :
    g1ModDq i (fun x : G1ModPt => x.2) qt = 0 := by
  have h : HasFDerivAt (fun x : G1ModPt => x.2) (ContinuousLinearMap.snd ℂ G1Q ℂ) qt :=
    hasFDerivAt_snd
  have := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (sg1DirQ i)) h.fderiv
  simpa [g1ModDq, sg1DirQ] using this

private theorem sg1ModDt_zpow (k : ℤ) {qt : G1ModPt} (ht : qt.2 ≠ 0) :
    g1ModDt (fun x : G1ModPt => x.2 ^ k) qt = (k : ℂ) * qt.2 ^ (k - 1) := by
  have hL : HasDerivAt (fun w : ℂ => (qt.1, qt.2 + w)) sg1DirT 0 := by
    let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) sg1DirT
    have hM : HasDerivAt (fun w : ℂ => qt + M w) (M 1) 0 :=
      ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
    have hMeq : (fun w : ℂ => qt + M w) = fun w : ℂ => (qt.1, qt.2 + w) := by
      ext w <;> simp [M, sg1DirT]
    have hM1 : M 1 = sg1DirT := by simp [M]
    rwa [hMeq, hM1] at hM
  have hf : DifferentiableAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
    (sg1DifferentiableAt_zpow _ ht).comp qt differentiableAt_snd
  have hd1 := sg1Deriv_comp (by simp) hf hL
  have hd2 : HasDerivAt (fun w : ℂ => (qt.2 + w) ^ k) ((k : ℂ) * qt.2 ^ (k - 1)) 0 := by
    have hz : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * qt.2 ^ (k - 1)) (qt.2 + 0) := by
      rw [add_zero]; exact hasDerivAt_zpow k qt.2 (Or.inl ht)
    have hadd : HasDerivAt (fun w : ℂ => qt.2 + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add qt.2
    have hcomp := HasDerivAt.comp (h := fun w : ℂ => qt.2 + w) (h₂ := fun z : ℂ => z ^ k) 0 hz hadd
    simp only [Function.comp_def, mul_one] at hcomp
    exact hcomp
  exact hd1.symm.trans hd2.deriv

private theorem sg1Weyl_relations {W : Set G1ModPt} (hW0 : ∀ qt ∈ W, qt.2 ≠ 0)
    {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    ∀ qt ∈ W,
      g1WeylDz (g1WeylZ f) qt - g1WeylZ (g1WeylDz f) qt = f qt ∧
      (∀ i : Fin 2, g1WeylDq i (g1WeylZ f) qt = g1WeylZ (g1WeylDq i f) qt) ∧
      (∀ i : Fin 2, g1WeylDq i (g1WeylDz f) qt = g1WeylDz (g1WeylDq i f) qt) ∧
      g1WeylDq 0 (g1WeylDq 1 f) qt = g1WeylDq 1 (g1WeylDq 0 f) qt ∧
      g1WeylP0 f qt = -qt.2 * g1ModDt f qt := by
  intro qt hqt
  have ht : qt.2 ≠ 0 := hW0 qt hqt
  have hfd : DifferentiableAt ℂ f qt := (hf qt hqt).differentiableAt
  have hdt_dz : g1ModDt (g1WeylDz f) qt = f qt + qt.2 * g1ModDt f qt := by
    change sg1DirD sg1DirT (fun x : G1ModPt => x.2 * f x) qt = _
    rw [sg1DirD_mul sg1DirT differentiableAt_snd hfd]
    change g1ModDt (fun x : G1ModPt => x.2) qt * f qt + qt.2 * g1ModDt f qt = _
    rw [sg1ModDt_snd]
    ring
  have hZDz : g1WeylZ (g1WeylDz f) qt = -qt.2 * g1ModDt f qt - (1 / 2 : ℂ) * f qt := by
    unfold g1WeylZ
    rw [hdt_dz]
    unfold g1WeylDz
    field_simp [ht]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hZDz]
    unfold g1WeylDz g1WeylZ
    field_simp [ht]
    ring
  · intro i
    have hinv : AnalyticAt ℂ (fun x : G1ModPt => (1 : ℂ) / (2 * x.2)) qt :=
      analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero two_ne_zero ht)
    have hdi_inv : g1ModDq i (fun x : G1ModPt => (1 : ℂ) / (2 * x.2)) qt = 0 :=
      sg1DirD_of_const_along (sg1DirQ i) fun w => by simp [sg1DirQ]
    have hneg_d : DifferentiableAt ℂ (fun x : G1ModPt => -g1ModDt f x) qt :=
      (sg1DirD_analyticAt sg1DirT (hf qt hqt)).differentiableAt.fun_neg
    have hmul_d : DifferentiableAt ℂ (fun x : G1ModPt => (1 / (2 * x.2)) * f x) qt :=
      hinv.differentiableAt.fun_mul hfd
    unfold g1WeylDq g1WeylZ
    change sg1DirD (sg1DirQ i) (fun x => -g1ModDt f x + (1 / (2 * x.2)) * f x) qt = _
    rw [sg1DirD_add (sg1DirQ i) hneg_d hmul_d,
      sg1DirD_neg (sg1DirQ i),
      sg1DirD_mul (sg1DirQ i) hinv.differentiableAt hfd]
    change -(sg1DirD (sg1DirQ i) (sg1DirD sg1DirT f) qt) +
      (g1ModDq i (fun x => 1 / (2 * x.2)) qt * f qt + (1 / (2 * qt.2)) * g1ModDq i f qt) = _
    rw [hdi_inv, sg1DirD_comm (sg1DirQ i) sg1DirT (hf qt hqt)]
    change -g1ModDt (g1ModDq i f) qt + (0 * f qt + (1 / (2 * qt.2)) * g1ModDq i f qt) = _
    ring
  · intro i
    unfold g1WeylDq g1WeylDz
    change sg1DirD (sg1DirQ i) (fun x : G1ModPt => x.2 * f x) qt = _
    rw [sg1DirD_mul (sg1DirQ i) differentiableAt_snd hfd]
    change g1ModDq i (fun x : G1ModPt => x.2) qt * f qt + qt.2 * g1ModDq i f qt = _
    rw [sg1ModDq_snd]
    ring
  · exact sg1DirD_comm (sg1DirQ 0) (sg1DirQ 1) (hf qt hqt)
  · unfold g1WeylP0
    rw [hZDz]
    ring

private theorem sg1WeylDz_comm_Z_iter (h : ℕ) {W : Set G1ModPt} (hW : IsOpen W)
    (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    ∀ qt ∈ W, g1WeylDz (g1WeylZ^[h] f) qt =
      g1WeylZ^[h] (g1WeylDz f) qt + (h : ℂ) * (if h = 0 then 0 else g1WeylZ^[h - 1] f qt) := by
  induction h with
  | zero => intro qt _; simp
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hZh : AnalyticOnNhd ℂ (g1WeylZ^[h] f) W := sg1WeylZ_iter_analyticOnNhd h hW0 hf
    have hcomm := (sg1Weyl_relations hW0 hZh qt hqt).1
    have hstep : g1WeylDz (g1WeylZ (g1WeylZ^[h] f)) qt =
        g1WeylZ (g1WeylDz (g1WeylZ^[h] f)) qt + g1WeylZ^[h] f qt := by
      linear_combination hcomm
    rw [hstep]
    have hcongr : Set.EqOn (g1WeylDz (g1WeylZ^[h] f))
        (fun x => g1WeylZ^[h] (g1WeylDz f) x +
          (h : ℂ) * (if h = 0 then 0 else g1WeylZ^[h - 1] f x)) W := ih
    rw [sg1WeylZ_congr hW hcongr hqt]
    have hDzf : AnalyticOnNhd ℂ (g1WeylDz f) W := fun x hx =>
      analyticAt_snd.mul (hf x hx)
    by_cases hh : h = 0
    · subst hh
      simp
    · have hprev : AnalyticOnNhd ℂ (fun x => (h : ℂ) * g1WeylZ^[h - 1] f x) W := fun x hx =>
        analyticAt_const.mul (sg1WeylZ_iter_analyticOnNhd (h - 1) hW0 hf x hx)
      have hif : (fun x => g1WeylZ^[h] (g1WeylDz f) x +
          (h : ℂ) * (if h = 0 then 0 else g1WeylZ^[h - 1] f x)) =
          fun x => g1WeylZ^[h] (g1WeylDz f) x + (h : ℂ) * g1WeylZ^[h - 1] f x := by
        ext x; simp [hh]
      rw [hif, sg1WeylZ_add (sg1WeylZ_iter_analyticOnNhd h hW0 hDzf) hprev hqt,
        sg1WeylZ_smul (h : ℂ) (sg1WeylZ_iter_analyticOnNhd (h - 1) hW0 hf) hqt]
      have hsucc : g1WeylZ (g1WeylZ^[h - 1] f) qt = g1WeylZ^[h] f qt := by
        have hk : h = (h - 1) + 1 := by omega
        conv_rhs => rw [hk, Function.iterate_succ_apply']
      rw [hsucc]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast
      ring

private theorem sg1WeylZ_iter_tpow_mul (h : ℕ) (s : ℤ) {W : Set G1ModPt} (hW : IsOpen W)
    (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    ∀ qt ∈ W,
      (g1WeylZ^[h] (fun x => x.2 ^ s * f x)) qt =
        (-1 : ℂ) ^ h *
          ∑ a ∈ Finset.range (h + 1),
            (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
              qt.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f qt := by
  have hstep : ∀ (k : ℤ) (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g W →
      ∀ qt ∈ W, g1WeylZ (fun x => x.2 ^ k * g x) qt =
        -(((k : ℂ) - 1 / 2) * qt.2 ^ (k - 1) * g qt + qt.2 ^ k * g1ModDt g qt) := by
    intro k g hg qt hqt
    have ht : qt.2 ≠ 0 := hW0 qt hqt
    have htk : DifferentiableAt ℂ (fun x : G1ModPt => x.2 ^ k) qt :=
      (sg1DifferentiableAt_zpow _ ht).comp qt differentiableAt_snd
    unfold g1WeylZ
    change -sg1DirD sg1DirT (fun x => x.2 ^ k * g x) qt + (1 / (2 * qt.2)) * (qt.2 ^ k * g qt) = _
    rw [sg1DirD_mul sg1DirT htk (hg qt hqt).differentiableAt]
    change -(g1ModDt (fun x => x.2 ^ k) qt * g qt + qt.2 ^ k * g1ModDt g qt) +
      (1 / (2 * qt.2)) * (qt.2 ^ k * g qt) = _
    rw [sg1ModDt_zpow k ht]
    have hpow : qt.2 ^ k = qt.2 * qt.2 ^ (k - 1) := by
      rw [← zpow_one_add₀ ht, add_sub_cancel]
    rw [hpow]
    field_simp [ht]
    ring
  induction h with
  | zero =>
    intro qt _
    simp [g1FallingFact, g1ModIterT]
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply']
    have hcongr : Set.EqOn (g1WeylZ^[h] (fun x => x.2 ^ s * f x))
        (fun x => (-1 : ℂ) ^ h *
          ∑ a ∈ Finset.range (h + 1),
            (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
              x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) W := ih
    rw [sg1WeylZ_congr hW hcongr hqt]
    have hTermA : ∀ a ∈ Finset.range (h + 1),
        AnalyticOnNhd ℂ (fun x : G1ModPt =>
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) W := fun a _ x hx =>
      ((analyticAt_const.mul analyticAt_const).mul
        ((sg1AnalyticAt_zpow _ (hW0 x hx)).comp analyticAt_snd)).mul
        (sg1DirD_iter_analyticOnNhd sg1DirT a hf x hx)
    have hSumA : AnalyticOnNhd ℂ (fun x => ∑ a ∈ Finset.range (h + 1),
        (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) W := fun x hx =>
      Finset.analyticAt_fun_sum (Finset.range (h + 1)) fun a ha => hTermA a ha x hx
    rw [sg1WeylZ_smul ((-1 : ℂ) ^ h) hSumA hqt,
      sg1WeylZ_finset_sum (Finset.range (h + 1)) _ hTermA hqt]
    have hterm_eval : ∀ a ∈ Finset.range (h + 1),
        g1WeylZ (fun x => (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) qt =
        -1 * ((Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - a) *
            qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + (a : ℤ)) * g1ModIterT a f qt +
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt) := by
      intro a ha
      have hah : a ≤ h := by have := Finset.mem_range.mp ha; omega
      have hfac : (fun x : G1ModPt => (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) =
          fun x => ((Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a)) *
            (x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) :=
        funext fun x => by ring
      have hgA : AnalyticOnNhd ℂ (fun x : G1ModPt =>
          x.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f x) W := fun x hx =>
        (sg1Snd_zpow_analyticAt _ (hW0 x hx)).mul
          (sg1DirD_iter_analyticOnNhd sg1DirT a hf x hx)
      rw [hfac, sg1WeylZ_smul _ hgA hqt,
        hstep (s - (h : ℤ) + (a : ℤ)) (g1ModIterT a f)
          (sg1DirD_iter_analyticOnNhd sg1DirT a hf) qt hqt]
      have hsub1 : h + 1 - a = (h - a) + 1 := by omega
      have hsub2 : s - (h : ℤ) + (a : ℤ) - 1 = s - ((h + 1 : ℕ) : ℤ) + (a : ℤ) := by
        push_cast; ring
      have hsub3 : s - (h : ℤ) + (a : ℤ) = s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hdt_it : g1ModDt (g1ModIterT a f) qt = g1ModIterT (a + 1) f qt := by
        unfold g1ModIterT
        rw [Function.iterate_succ_apply']
      have hff : g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - a) =
          g1FallingFact ((s : ℂ) - 1 / 2) (h - a) * (((s - (h : ℤ) + (a : ℤ) : ℤ) : ℂ) - 1 / 2) := by
        rw [hsub1, g1FallingFact]
        have hcast : ((s : ℂ) - 1 / 2 - ((h - a : ℕ) : ℂ)) =
            (((s - (h : ℤ) + (a : ℤ) : ℤ) : ℂ) - 1 / 2) := by
          rw [Nat.cast_sub hah]
          push_cast
          ring
        rw [hcast]
      rw [hsub2, hdt_it, hff]
      conv_lhs => rw [hsub3]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.mul_sum, ← mul_assoc]
    have hsign : (-1 : ℂ) ^ h * -1 = (-1 : ℂ) ^ (h + 1) := by rw [pow_succ]
    rw [hsign]
    congr 1
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
      (fun a => (Nat.choose (h + 1) a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - a) *
        qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + (a : ℤ)) * g1ModIterT a f qt) (h + 1)]
    rw [Finset.sum_range_succ'
      (fun a => (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - a) *
        qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + (a : ℤ)) * g1ModIterT a f qt) h]
    rw [Finset.sum_range_succ
      (fun a => (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
        qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt) h]
    rw [Finset.sum_range_succ
      (fun a => (Nat.choose (h + 1) (a + 1) : ℂ) *
        g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - (a + 1)) *
        qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt) h]
    have hmid : ∑ a ∈ Finset.range h,
        (Nat.choose (h + 1) (a + 1) : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - (a + 1)) *
          qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt =
        (∑ a ∈ Finset.range h,
          (Nat.choose h (a + 1) : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h + 1 - (a + 1)) *
            qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt) +
        (∑ a ∈ Finset.range h,
          (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
            qt.2 ^ (s - ((h + 1 : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ)) * g1ModIterT (a + 1) f qt) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsub : h + 1 - (a + 1) = h - a := by omega
      rw [hsub, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self]
    ring

/-! #### Explicit coordinate symbols, `g1OpP0`, Ore identity, and falling-factorial bounds -/

private theorem sg1DY_coordY (i j : Fin 3) (pt : F1PhasePt) :
    f1DY i (fun q : F1PhasePt => q.1 j) pt = if i = j then 1 else 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirY i)) (sg1ProjY_hasFDerivAt j pt).fderiv
  simpa [f1DY, sg1DirY, sg1CoordYCLM, Pi.single_apply, eq_comm] using this

private theorem sg1DP_coordY (i j : Fin 3) (pt : F1PhasePt) :
    f1DP i (fun q : F1PhasePt => q.1 j) pt = 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) (sg1ProjY_hasFDerivAt j pt).fderiv
  simpa [f1DP, sg1DirP, sg1CoordYCLM] using this

private theorem sg1DY_coordP (i j : Fin 3) (pt : F1PhasePt) :
    f1DY i (fun q : F1PhasePt => q.2 j) pt = 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirY i)) (sg1ProjP_hasFDerivAt j pt).fderiv
  simpa [f1DY, sg1DirY, sg1CoordPCLM] using this

private theorem sg1DP_coordP (i j : Fin 3) (pt : F1PhasePt) :
    f1DP i (fun q : F1PhasePt => q.2 j) pt = if i = j then 1 else 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) (sg1ProjP_hasFDerivAt j pt).fderiv
  simpa [f1DP, sg1DirP, sg1CoordPCLM, Pi.single_apply, eq_comm] using this

private theorem sg1IterY_indepY (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}
    (hf : ∀ i : Fin 3, ∀ pt, f1DY i f pt = 0) (pt : F1PhasePt) :
    f1IterY α f pt = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then f pt else 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ q, f1DY i g q = 0) → ∀ q, (f1DY i)^[n] g q = if n = 0 then g q else 0 := by
    intro i n g hg q
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h0 : f1DY i g = fun _ => 0 := funext hg
      rw [h0]
      change (sg1DirD (sg1DirY i))^[n] (fun _ => 0) q = _
      rw [sg1DirD_iter_const]
      simp
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · simp only [h0, Function.iterate_zero, id_eq, true_and]
    by_cases h1 : α 1 = 0
    · simp only [h1, Function.iterate_zero, id_eq, true_and]
      exact hstep 2 (α 2) f (hf 2) pt
    · have hf1 : (f1DY 1)^[α 1] f = fun _ => 0 := funext fun q => by
        rw [hstep 1 (α 1) f (hf 1) q]; simp [h1]
      rw [hf1]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]
      simp [h1]
  · have hf0 : (f1DY 0)^[α 0] f = fun _ => 0 := funext fun q => by
      rw [hstep 0 (α 0) f (hf 0) q]; simp [h0]
    rw [hf0]
    have h1z : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
      change (sg1DirD (sg1DirY 1))^[α 1] (fun _ => 0) q = 0
      rw [sg1DirD_iter_const]; simp
    rw [h1z]
    change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
    rw [sg1DirD_iter_const]
    simp [h0]

private theorem sg1IterP_indepP (α : Fin 3 → ℕ) {f : F1PhasePt → ℂ}
    (hf : ∀ i : Fin 3, ∀ pt, f1DP i f pt = 0) (pt : F1PhasePt) :
    f1IterP α f pt = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then f pt else 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ q, f1DP i g q = 0) → ∀ q, (f1DP i)^[n] g q = if n = 0 then g q else 0 := by
    intro i n g hg q
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h0 : f1DP i g = fun _ => 0 := funext hg
      rw [h0]
      change (sg1DirD (sg1DirP i))^[n] (fun _ => 0) q = _
      rw [sg1DirD_iter_const]
      simp
  unfold f1IterP
  by_cases h0 : α 0 = 0
  · simp only [h0, Function.iterate_zero, id_eq, true_and]
    by_cases h1 : α 1 = 0
    · simp only [h1, Function.iterate_zero, id_eq, true_and]
      exact hstep 2 (α 2) f (hf 2) pt
    · have hf1 : (f1DP 1)^[α 1] f = fun _ => 0 := funext fun q => by
        rw [hstep 1 (α 1) f (hf 1) q]; simp [h1]
      rw [hf1]
      change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]
      simp [h1]
  · have hf0 : (f1DP 0)^[α 0] f = fun _ => 0 := funext fun q => by
      rw [hstep 0 (α 0) f (hf 0) q]; simp [h0]
    rw [hf0]
    have h1z : (f1DP 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
      change (sg1DirD (sg1DirP 1))^[α 1] (fun _ => 0) q = 0
      rw [sg1DirD_iter_const]; simp
    rw [h1z]
    change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => 0) pt = _
    rw [sg1DirD_iter_const]
    simp [h0]

private theorem sg1MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  simp [f1MultiSum]

private theorem sg1MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
  simp [f1MultiSum, Finset.sum_range_succ]

private theorem sg1MultiSum_eq_zero {k : ℕ} {g : (Fin 3 → ℕ) → ℂ}
    (hg : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → g α = 0) :
    f1MultiSum k g = 0 := by
  unfold f1MultiSum
  refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
  have h0 : a0 ≤ k := by have := Finset.mem_range.mp ha0; omega
  have h1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
  exact hg ![a0, a1, k - a0 - a1] (by simp; omega)

private theorem sg1OpZ_Dz_prod (d : ℤ) (y p : F1Coord) :
    f1ZProd 0 1 g1OpZ g1OpDz d y p = if d = 1 then y 0 * p 0 else 0 := by
  rw [sg1ZProd_apply]
  unfold f1DropProd g1OpZ g1OpDz f1ZCoordY f1ZCoordP
  by_cases hd : d ≤ 1
  · simp only [zero_add, hd, ↓reduceIte]
    have hk : ∀ r s : ℕ,
        f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r =
          (if r = 0 then fun q : F1PhasePt => q.1 0 else fun _ => 0) ∧
        f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) s =
          (if s = 0 then fun q : F1PhasePt => q.2 0 else fun _ => 0) := by
      intro r s
      constructor
      · ext q
        cases r with
        | zero => simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        | succ r =>
          simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      · ext q
        cases s with
        | zero => simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        | succ s =>
          simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
    cases hEq : (1 - d).toNat with
    | zero =>
      have hd1 : d = 1 := by omega
      simp [hd1, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
    | succ k =>
      have hdne : d ≠ 1 := by omega
      simp only [hdne, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      rw [(hk r s).1, (hk r s).2]
      by_cases hr : r = 0
      · by_cases hs : s = 0
        · subst hr; subst hs
          simp only [↓reduceIte, Nat.sub_zero]
          refine sg1MultiSum_eq_zero fun α hα => ?_
          rw [sg1IterP_indepP α (fun i pt => sg1DP_coordY i 0 pt) (y, p)]
          have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
          simp [hne]
        · simp only [hs, ↓reduceIte]
          refine sg1MultiSum_eq_zero fun α _ => ?_
          rw [sg1IterY_indepY α (fun i pt => sg1DirD_const (sg1DirY i) 0 pt) (y, p)]
          simp
      · simp only [hr, ↓reduceIte]
        refine sg1MultiSum_eq_zero fun α _ => ?_
        rw [sg1IterP_indepP α (fun i pt => sg1DirD_const (sg1DirP i) 0 pt) (y, p)]
        simp
  · have hdne : d ≠ 1 := by omega
    simp [hd, hdne]

private theorem sg1OpP0_eval (d : ℤ) (y p : F1Coord) :
    g1OpP0 d y p = if d = 1 then y 0 * p 0 else if d = 0 then (1 / 2 : ℂ) else 0 := by
  unfold g1OpP0 f1ZAdd f1ZSmul f1ZOne f1OfDrop f1DropOne
  rw [sg1OpZ_Dz_prod]
  by_cases h1 : d = 1
  · subst h1; simp
  · by_cases h0 : d = 0
    · subst h0; simp
    · simp only [h1, h0, ↓reduceIte, zero_add]
      split_ifs with hle hto
      · omega
      · simp
      · simp

private theorem sg1IterY_y0_mul_p0 (α : Fin 3 → ℕ) (pt : F1PhasePt) :
    f1IterY α (fun q : F1PhasePt => q.1 0 * q.2 0) pt =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then pt.1 0 * pt.2 0
      else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then pt.2 0
      else 0 := by
  have hY0 : f1DY 0 (fun q : F1PhasePt => q.1 0 * q.2 0) = fun q => q.2 0 := by
    ext q
    change sg1DirD (sg1DirY 0) (fun x : F1PhasePt => x.1 0 * x.2 0) q = _
    rw [sg1DirD_mul (sg1DirY 0)
      (sg1ProjY_diffAt 0 _)
      (sg1ProjP_diffAt 0 _)]
    change f1DY 0 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 0 (fun x => x.2 0) q = _
    rw [sg1DY_coordY, sg1DY_coordP]
    simp
  have hY12 : ∀ i : Fin 3, i ≠ 0 → ∀ q, f1DY i (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0 := by
    intro i hi q
    change sg1DirD (sg1DirY i) (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0
    rw [sg1DirD_mul (sg1DirY i)
      (sg1ProjY_diffAt 0 _)
      (sg1ProjP_diffAt 0 _)]
    change f1DY i (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY i (fun x => x.2 0) q = 0
    rw [sg1DY_coordY, sg1DY_coordP]
    simp [hi]
  unfold f1IterY
  cases ha0 : α 0 with
  | zero =>
    simp only [Function.iterate_zero, id_eq, true_and, zero_ne_one, false_and, ↓reduceIte]
    have h1 : ∀ q, (f1DY 1)^[α 1] (fun x : F1PhasePt => x.1 0 * x.2 0) q =
        if α 1 = 0 then q.1 0 * q.2 0 else 0 := by
      intro q
      cases hα1 : α 1 with
      | zero => simp
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hz : f1DY 1 (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
          funext (hY12 1 (by decide))
        rw [hz]
        change (sg1DirD (sg1DirY 1))^[k] (fun _ => 0) q = _
        rw [sg1DirD_iter_const]; simp
    by_cases ha1 : α 1 = 0
    · simp only [ha1, Function.iterate_zero, id_eq, true_and]
      cases ha2 : α 2 with
      | zero => simp
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hz : f1DY 2 (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
          funext (hY12 2 (by decide))
        rw [hz]
        change (sg1DirD (sg1DirY 2))^[k] (fun _ => 0) pt = _
        rw [sg1DirD_iter_const]; simp
    · have hf1 : (f1DY 1)^[α 1] (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 :=
        funext fun q => by rw [h1 q]; simp [ha1]
      rw [hf1]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]; simp [ha1]
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, false_and, ↓reduceIte,
        true_and]
      rw [hY0]
      have h12 := sg1IterY_indepY ![0, α 1, α 2] (fun i q => sg1DY_coordP i 0 q) pt
      simpa [f1IterY] using h12
    | succ k =>
      have h2 : (f1DY 0)^[k + 2] (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 := by
        rw [Function.iterate_succ_apply, hY0, Function.iterate_succ_apply]
        have hz : f1DY 0 (fun x : F1PhasePt => x.2 0) = fun _ => 0 :=
          funext (sg1DY_coordP 0 0)
        rw [hz]
        ext q
        change (sg1DirD (sg1DirY 0))^[k] (fun _ => 0) q = 0
        rw [sg1DirD_iter_const]; simp
      rw [h2]
      have h1z : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun q => by
        change (sg1DirD (sg1DirY 1))^[α 1] (fun _ => 0) q = 0
        rw [sg1DirD_iter_const]; simp
      rw [h1z]
      change (sg1DirD (sg1DirY 2))^[α 2] (fun _ => 0) pt = _
      rw [sg1DirD_iter_const]; simp

private theorem sg1DP_zpow_p0 (k : ℤ) (i : Fin 3) {pt : F1PhasePt} (hp0 : pt.2 0 ≠ 0) :
    f1DP i (fun q : F1PhasePt => q.2 0 ^ k) pt =
      if i = 0 then (k : ℂ) * pt.2 0 ^ (k - 1) else 0 := by
  have hcomp : HasFDerivAt (fun q : F1PhasePt => q.2 0 ^ k)
      (((k : ℂ) * pt.2 0 ^ (k - 1)) • sg1CoordPCLM 0) pt := by
    have hz : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * pt.2 0 ^ (k - 1)) (pt.2 0) :=
      hasDerivAt_zpow k (pt.2 0) (Or.inl hp0)
    exact hz.comp_hasFDerivAt pt (sg1ProjP_hasFDerivAt 0 pt)
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) hcomp.fderiv
  simpa [f1DP, sg1DirP, sg1CoordPCLM, Pi.single_apply, eq_comm] using this

private theorem sg1OpP0_properties :
    f1ZIsAnalytic 1 f1ConicSector g1OpP0 ∧
    (∀ i : Fin 2, f1ZIsAnalytic 1 f1ConicSector (g1OpDq i)) ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 1 g1OpP0) (f1ZSmul (-1) g1OpP0) ∧
    ∀ pt ∈ f1ConicSector, f1NormalToWeyl (f1ToDrop 1 g1OpP0) 1 pt.1 pt.2 = 0 := by
  have hOpen : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hConic : f1IsConic f1ConicSector := fun q hq c hc => mul_ne_zero hc hq
  have hP0_ana : f1ZIsAnalytic 1 f1ConicSector g1OpP0 := by
    refine ⟨fun d hd q _ => by rw [sg1OpP0_eval]; split_ifs <;> first | rfl | omega, hOpen, hConic, ?_, ?_⟩
    · intro r
      cases r with
      | zero =>
        have heq : f1Piece (f1ToDrop 1 g1OpP0) 0 = fun q : F1PhasePt => q.1 0 * q.2 0 := by
          ext q; simp [f1Piece, f1ToDrop, sg1OpP0_eval]
        rw [heq]
        refine ⟨fun q _ => (sg1ProjY_analyticAt 0 q).mul (sg1ProjP_analyticAt 0 q), fun q _ c _ => by simp [Pi.smul_apply, smul_eq_mul]; ring⟩
      | succ r =>
        cases r with
        | zero =>
          have heq : f1Piece (f1ToDrop 1 g1OpP0) 1 = fun _ : F1PhasePt => (1 / 2 : ℂ) := by
            ext q; simp [f1Piece, f1ToDrop, sg1OpP0_eval]
          rw [heq]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
        | succ r =>
          have heq : f1Piece (f1ToDrop 1 g1OpP0) (r + 2) = fun _ : F1PhasePt => (0 : ℂ) := by
            ext q
            simp only [f1Piece, f1ToDrop, sg1OpP0_eval]
            split_ifs <;> first | (simp; done) | omega
          rw [heq]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    · intro K hK _
      have hcont : ContinuousOn (fun q : F1PhasePt => q.1 0 * q.2 0) K :=
        (((continuous_apply 0).comp continuous_fst).mul
          ((continuous_apply 0).comp continuous_snd)).continuousOn
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
      refine ⟨max M 1, 1, by positivity, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
        simp only [f1ToDrop, Int.natCast_zero, sub_zero, sg1OpP0_eval, ↓reduceIte,
          one_pow, mul_one, Nat.factorial_zero, Nat.cast_one]
        exact (hM q hq).trans (le_max_left M 1)
      | succ r =>
        cases r with
        | zero =>
          simp only [f1ToDrop, Nat.reduceAdd, sub_self, sg1OpP0_eval,
            zero_ne_one, ↓reduceIte, one_pow, mul_one, Nat.factorial_one, Nat.cast_one]
          have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
          exact hhalf.trans (le_max_right M 1)
        | succ r =>
          have h0 : f1ToDrop 1 g1OpP0 (r + 2) q.1 q.2 = 0 := by
            simp only [f1ToDrop, sg1OpP0_eval]
            split_ifs <;> first | rfl | omega
          rw [h0, norm_zero]
          positivity
  have hDq_ana : ∀ i : Fin 2, f1ZIsAnalytic 1 f1ConicSector (g1OpDq i) := by
    intro i
    refine ⟨fun d hd q _ => by
      simp only [g1OpDq, f1ZCoordP, f1OfDrop]; split_ifs <;> first | rfl | omega, hOpen, hConic, ?_, ?_⟩
    · intro r
      cases r with
      | zero =>
        have heq : f1Piece (f1ToDrop 1 (g1OpDq i)) 0 = fun q : F1PhasePt => q.2 i.succ := by
          ext q; simp [f1Piece, f1ToDrop, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
        rw [heq]
        exact ⟨fun q _ => sg1ProjP_analyticAt i.succ q, fun q _ c _ => by simp [Pi.smul_apply, smul_eq_mul]⟩
      | succ r =>
        have heq : f1Piece (f1ToDrop 1 (g1OpDq i)) (r + 1) = fun _ : F1PhasePt => (0 : ℂ) := by
          ext q
          simp only [f1Piece, f1ToDrop, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with hle hto
          · omega
          · rfl
          · rfl
        rw [heq]
        exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    · intro K hK _
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        ((continuous_apply i.succ).comp continuous_snd).continuousOn
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
        simp only [f1ToDrop, Int.natCast_zero, sub_zero, g1OpDq, f1ZCoordP, f1OfDrop,
          le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one,
          Nat.factorial_zero, Nat.cast_one]
        exact (hM q hq).trans (le_max_left M 0)
      | succ r =>
        have h0 : f1ToDrop 1 (g1OpDq i) (r + 1) q.1 q.2 = 0 := by
          simp only [f1ToDrop, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with hle hto
          · omega
          · rfl
          · rfl
        rw [h0, norm_zero]
        positivity
  have hAdj : f1ZEqOn f1ConicSector (f1ZAdjoint 1 g1OpP0) (f1ZSmul (-1) g1OpP0) := by
    intro d pt _
    rw [sg1ZAdjoint_apply]
    unfold f1DropAdjoint f1ZSmul
    have hP0r : ∀ r : ℕ, f1NegMom (f1Piece (f1ToDrop 1 g1OpP0) r) =
        if r = 0 then fun q : F1PhasePt => -(q.1 0 * q.2 0)
        else if r = 1 then fun _ => (1 / 2 : ℂ) else fun _ => 0 := by
      intro r
      ext q
      cases r with
      | zero => simp [f1NegMom, f1Piece, f1ToDrop, sg1OpP0_eval]
      | succ r =>
        cases r with
        | zero => simp [f1NegMom, f1Piece, f1ToDrop, sg1OpP0_eval]
        | succ r =>
          have hne1 : (1 - ((r + 1 + 1 : ℕ) : ℤ)) ≠ 1 := by omega
          have hne0 : (1 - ((r + 1 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
          simp only [f1NegMom, f1Piece, f1ToDrop, sg1OpP0_eval, hne1, hne0, ↓reduceIte]
          simp
    by_cases hd : d ≤ 1
    · simp only [hd, ↓reduceIte]
      cases hk : (1 - d).toNat with
      | zero =>
        have hd1 : d = 1 := by omega
        rw [hd1, sg1OpP0_eval]
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, hP0r]
      | succ k =>
        cases k with
        | zero =>
          have hd0 : d = 0 := by omega
          rw [hd0, sg1OpP0_eval]
          simp only [zero_ne_one, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
            zero_add, Nat.sub_zero, Nat.sub_self, sg1MultiSum_zero, sg1MultiSum_one]
          rw [hP0r 0, hP0r 1]
          simp only [↓reduceIte, one_ne_zero, f1MultiFact, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
            f1IterY, f1IterP, Function.iterate_zero, id_eq, Function.iterate_one]
          have hy0 : f1DY 0 (fun q : F1PhasePt => -(q.1 0 * q.2 0)) = fun q => -q.2 0 := by
            ext q
            change sg1DirD (sg1DirY 0) (fun x : F1PhasePt => -(x.1 0 * x.2 0)) q = _
            rw [sg1DirD_neg, sg1DirD_mul (sg1DirY 0)
              (sg1ProjY_diffAt 0 _)
              (sg1ProjP_diffAt 0 _)]
            change -(f1DY 0 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 0 (fun x => x.2 0) q) = _
            rw [sg1DY_coordY, sg1DY_coordP]; simp
          have hy1 : f1DY 1 (fun q : F1PhasePt => -(q.1 0 * q.2 0)) = fun _ => 0 := by
            ext q
            change sg1DirD (sg1DirY 1) (fun x : F1PhasePt => -(x.1 0 * x.2 0)) q = 0
            rw [sg1DirD_neg, sg1DirD_mul (sg1DirY 1)
              (sg1ProjY_diffAt 0 _)
              (sg1ProjP_diffAt 0 _)]
            change -(f1DY 1 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 1 (fun x => x.2 0) q) = 0
            rw [sg1DY_coordY, sg1DY_coordP]; simp
          have hy2 : f1DY 2 (fun q : F1PhasePt => -(q.1 0 * q.2 0)) = fun _ => 0 := by
            ext q
            change sg1DirD (sg1DirY 2) (fun x : F1PhasePt => -(x.1 0 * x.2 0)) q = 0
            rw [sg1DirD_neg, sg1DirD_mul (sg1DirY 2)
              (sg1ProjY_diffAt 0 _)
              (sg1ProjP_diffAt 0 _)]
            change -(f1DY 2 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 2 (fun x => x.2 0) q) = 0
            rw [sg1DY_coordY, sg1DY_coordP]; simp
          rw [hy0, hy1, hy2]
          have hp0 : f1DP 0 (fun q : F1PhasePt => -q.2 0) pt = -1 := by
            change sg1DirD (sg1DirP 0) (fun q : F1PhasePt => -q.2 0) pt = -1
            rw [sg1DirD_neg]
            change -f1DP 0 (fun q => q.2 0) pt = -1
            rw [sg1DP_coordP]; simp
          have hp1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) pt = 0 := sg1DirD_const _ 0 pt
          have hp2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) pt = 0 := sg1DirD_const _ 0 pt
          rw [hp0, hp1, hp2]
          ring
        | succ k =>
          have hdlt : d ≠ 1 ∧ d ≠ 0 := by omega
          rw [sg1OpP0_eval]
          simp only [hdlt.1, hdlt.2, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [hP0r r]
          cases r with
          | zero =>
            simp only [↓reduceIte, Nat.sub_zero]
            refine sg1MultiSum_eq_zero fun α hα => ?_
            have hneg : (fun q : F1PhasePt => -(q.1 0 * q.2 0)) =
                fun q => (-1 : ℂ) * (q.1 0 * q.2 0) := funext fun q => by ring
            have hyz : ∀ q, f1IterY α (fun x : F1PhasePt => -(x.1 0 * x.2 0)) q = 0 := by
              intro q
              have hy0 : f1IterY α (fun x : F1PhasePt => x.1 0 * x.2 0) = fun _ => 0 := by
                ext w; rw [sg1IterY_y0_mul_p0]
                have h1 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
                have h2 : ¬ (α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
                simp [h1, h2]
              have hsc : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
                  AnalyticOnNhd ℂ g Set.univ →
                  ∀ ⦃x⦄, x ∈ Set.univ → (sg1DirD (sg1DirY i))^[n] (fun y => (-1 : ℂ) * g y) x =
                    (-1 : ℂ) * (sg1DirD (sg1DirY i))^[n] g x := fun i n g hg =>
                sg1DirD_iter_smul (sg1DirY i) n (-1) isOpen_univ hg
              have hgA : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.1 0 * x.2 0) Set.univ := fun x _ =>
                (sg1ProjY_analyticAt 0 x).mul
                  (sg1ProjP_analyticAt 0 x)
              rw [hneg]
              unfold f1IterY
              simp only [sg1DY_eq]
              rw [sg1DirD_iter_congr (sg1DirY 2) (α 2) isOpen_univ
                (sg1DirD_iter_congr (sg1DirY 1) (α 1) isOpen_univ (hsc 0 (α 0) _ hgA)) (Set.mem_univ q),
                sg1DirD_iter_congr (sg1DirY 2) (α 2) isOpen_univ
                  (hsc 1 (α 1) _ (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)) (Set.mem_univ q),
                hsc 2 (α 2) _ (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1)
                  (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)) (Set.mem_univ q)]
              change (-1 : ℂ) * f1IterY α (fun x => x.1 0 * x.2 0) q = 0
              rw [hy0]; simp
            have hfun : f1IterY α (fun x : F1PhasePt => -(x.1 0 * x.2 0)) = fun _ => 0 := funext hyz
            rw [hfun, sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]
            simp
          | succ r =>
            cases r with
            | zero =>
              simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte]
              refine sg1MultiSum_eq_zero fun α hα => ?_
              have hfun : f1IterY α (fun _ : F1PhasePt => (1 / 2 : ℂ)) = fun _ => 0 := by
                ext q
                rw [sg1IterY_indepY α (fun i w => sg1DirD_const (sg1DirY i) (1 / 2) w)]
                have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
                simp [hne]
              rw [hfun, sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]
              simp
            | succ r =>
              simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
              refine sg1MultiSum_eq_zero fun α _ => ?_
              have hfun : f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
                ext q; rw [sg1IterY_indepY α (fun i w => sg1DirD_const (sg1DirY i) 0 w)]; simp
              rw [hfun, sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]
              simp
    · rw [sg1OpP0_eval]
      have h1 : d ≠ 1 := by omega
      have h0 : d ≠ 0 := by omega
      simp [hd, h1, h0]
  have hWeyl : ∀ pt ∈ f1ConicSector, f1NormalToWeyl (f1ToDrop 1 g1OpP0) 1 pt.1 pt.2 = 0 := by
    intro pt _
    unfold f1NormalToWeyl f1DropWeylConv
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, pow_one, pow_zero, one_mul, sg1MultiSum_one, sg1MultiSum_zero,
      f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, Nat.factorial_one,
      mul_one, one_mul, Nat.cast_one, inv_one, f1IterP, f1IterY, Function.iterate_zero,
      id_eq, Function.iterate_one]
    have h0 : f1Piece (f1ToDrop 1 g1OpP0) 0 = fun q : F1PhasePt => q.1 0 * q.2 0 := by
      ext q; simp [f1Piece, f1ToDrop, sg1OpP0_eval]
    have h1 : f1Piece (f1ToDrop 1 g1OpP0) 1 = fun _ : F1PhasePt => (1 / 2 : ℂ) := by
      ext q; simp [f1Piece, f1ToDrop, sg1OpP0_eval]
    rw [h0, h1]
    have hy0 : f1DY 0 (fun q : F1PhasePt => q.1 0 * q.2 0) = fun q => q.2 0 := by
      ext q
      change sg1DirD (sg1DirY 0) (fun x : F1PhasePt => x.1 0 * x.2 0) q = _
      rw [sg1DirD_mul (sg1DirY 0)
        (sg1ProjY_diffAt 0 _)
        (sg1ProjP_diffAt 0 _)]
      change f1DY 0 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 0 (fun x => x.2 0) q = _
      rw [sg1DY_coordY, sg1DY_coordP]; simp
    have hy1 : f1DY 1 (fun q : F1PhasePt => q.1 0 * q.2 0) = fun _ => 0 := by
      ext q
      change sg1DirD (sg1DirY 1) (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0
      rw [sg1DirD_mul (sg1DirY 1)
        (sg1ProjY_diffAt 0 _)
        (sg1ProjP_diffAt 0 _)]
      change f1DY 1 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 1 (fun x => x.2 0) q = 0
      rw [sg1DY_coordY, sg1DY_coordP]; simp
    have hy2 : f1DY 2 (fun q : F1PhasePt => q.1 0 * q.2 0) = fun _ => 0 := by
      ext q
      change sg1DirD (sg1DirY 2) (fun x : F1PhasePt => x.1 0 * x.2 0) q = 0
      rw [sg1DirD_mul (sg1DirY 2)
        (sg1ProjY_diffAt 0 _)
        (sg1ProjP_diffAt 0 _)]
      change f1DY 2 (fun x => x.1 0) q * q.2 0 + q.1 0 * f1DY 2 (fun x => x.2 0) q = 0
      rw [sg1DY_coordY, sg1DY_coordP]; simp
    rw [hy0, hy1, hy2, sg1DP_coordP]
    have hp1 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) pt = 0 := sg1DirD_const _ 0 pt
    have hp2 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) pt = 0 := sg1DirD_const _ 0 pt
    rw [hp1, hp2]
    simp
  exact ⟨hP0_ana, hDq_ana, hAdj, hWeyl⟩

private theorem sg1Ore_identity (s : ℤ) :
    let DzPow : ℤ → F1ZSym := fun k => f1OfDrop k (f1DropQ0 fun pt => pt.2 0 ^ k)
    f1ZEqOn f1ConicSector
      (f1ZProd 0 s g1OpZ (DzPow s))
      (f1ZAdd (f1ZProd (s - 1) 1 (DzPow (s - 1)) g1OpP0)
        (f1ZSmul ((1 / 2 : ℂ) - (s : ℂ)) (DzPow (s - 1)))) := by
  intro DzPow d pt hp0
  have hLHS : f1ZProd 0 s g1OpZ (DzPow s) d pt.1 pt.2 =
      if d = s then pt.1 0 * pt.2 0 ^ s else 0 := by
    rw [sg1ZProd_apply]
    unfold f1DropProd g1OpZ f1ZCoordY DzPow
    by_cases hd : d ≤ s
    · simp only [zero_add, hd, ↓reduceIte]
      cases hk : (s - d).toNat with
      | zero =>
        have hds : d = s := by omega
        simp [hds, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
      | succ k =>
        have hdne : d ≠ s := by omega
        simp only [hdne, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases hr : r = 0
        · by_cases hu : u = 0
          · subst hr; subst hu
            simp only [Nat.sub_zero]
            refine sg1MultiSum_eq_zero fun α hα => ?_
            have h0 : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) 0 =
                fun q : F1PhasePt => q.1 0 := by
              ext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
            rw [h0, sg1IterP_indepP α (fun i q => sg1DP_coordY i 0 q)]
            have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
            simp [hne]
          · have h0 : f1Piece (f1ToDrop s (f1OfDrop s (f1DropQ0 fun q => q.2 0 ^ s))) u =
                fun _ => 0 := by
              ext q; simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
              split_ifs with hle hto
              · omega
              · rfl
              · rfl
            rw [h0]
            refine sg1MultiSum_eq_zero fun α _ => ?_
            rw [sg1IterY_indepY α (fun i q => sg1DirD_const (sg1DirY i) 0 q)]; simp
        · have h0 : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r =
              fun _ => 0 := by
            ext q; simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
            split_ifs with hle hto
            · omega
            · rfl
            · rfl
          rw [h0]
          refine sg1MultiSum_eq_zero fun α _ => ?_
          rw [sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]; simp
    · have hdne : d ≠ s := by omega
      simp [hd, hdne]
  have hRHS1 : f1ZProd (s - 1) 1 (DzPow (s - 1)) g1OpP0 d pt.1 pt.2 =
      if d = s then pt.1 0 * pt.2 0 ^ s
      else if d = s - 1 then ((s : ℂ) - 1 / 2) * pt.2 0 ^ (s - 1)
      else 0 := by
    rw [sg1ZProd_apply]
    unfold f1DropProd DzPow
    have hsm : s - 1 + 1 = s := sub_add_cancel s 1
    rw [hsm]
    by_cases hd : d ≤ s
    · simp only [hd, ↓reduceIte]
      have hDzr : ∀ r : ℕ, f1Piece (f1ToDrop (s - 1) (f1OfDrop (s - 1)
          (f1DropQ0 fun q => q.2 0 ^ (s - 1)))) r =
          if r = 0 then fun q => q.2 0 ^ (s - 1) else fun _ => 0 := by
        intro r; ext q; cases r with
        | zero => simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        | succ r =>
          simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with hle hto
          · omega
          · rfl
          · rfl
      have hP0u : ∀ u : ℕ, f1Piece (f1ToDrop 1 g1OpP0) u =
          if u = 0 then fun q => q.1 0 * q.2 0
          else if u = 1 then fun _ => (1 / 2 : ℂ) else fun _ => 0 := by
        intro u; ext q; cases u with
        | zero => simp [f1Piece, f1ToDrop, sg1OpP0_eval]
        | succ u => cases u with
          | zero => simp [f1Piece, f1ToDrop, sg1OpP0_eval]
          | succ u =>
            have hne1 : (1 - ((u + 1 + 1 : ℕ) : ℤ)) ≠ 1 := by omega
            have hne0 : (1 - ((u + 1 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
            simp only [f1Piece, f1ToDrop, sg1OpP0_eval, hne1, hne0, ↓reduceIte]
            simp
      cases hk : (s - d).toNat with
      | zero =>
        have hds : d = s := by omega
        rw [hds]
        simp only [Nat.zero_add, ↓reduceIte, Finset.sum_range_one, Nat.sub_zero, sg1MultiSum_zero,
          hDzr 0, hP0u 0, f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero,
          mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero, id_eq]
        have hpow : pt.2 0 ^ (s - 1) * pt.2 0 = pt.2 0 ^ s := by
          rw [← zpow_add_one₀ hp0, sub_add_cancel]
        calc pt.2 0 ^ (s - 1) * (pt.1 0 * pt.2 0) = pt.1 0 * (pt.2 0 ^ (s - 1) * pt.2 0) := by ring
          _ = pt.1 0 * pt.2 0 ^ s := by rw [hpow]
      | succ k =>
        cases k with
        | zero =>
          have hds1 : d = s - 1 := by omega
          have hdne : s - 1 ≠ s := by omega
          rw [hds1]
          simp only [hdne, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
            zero_add, Nat.sub_zero, Nat.sub_self, sg1MultiSum_zero, sg1MultiSum_one,
            hDzr 0, hDzr 1, hP0u 0, hP0u 1, one_ne_zero, f1MultiFact, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
            f1IterP, f1IterY, Function.iterate_zero, id_eq, Function.iterate_one]
          have h0y : ∀ i : Fin 3, f1DY i (fun q : F1PhasePt => q.1 0 * q.2 0) pt =
              if i = 0 then pt.2 0 else 0 := by
            intro i
            have := sg1IterY_y0_mul_p0 (Pi.single i 1) pt
            fin_cases i <;> simpa [f1IterY] using this
          rw [h0y 0, h0y 1, h0y 2, sg1DP_zpow_p0 (s - 1) 0 hp0]
          have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
          simp only [↓reduceIte, one_ne_zero, h2ne0, mul_zero, zero_add, add_zero, zero_mul]
          have hpow : pt.2 0 ^ (s - 1 - 1) * pt.2 0 = pt.2 0 ^ (s - 1) := by
            rw [← zpow_add_one₀ hp0, sub_add_cancel]
          push_cast
          calc ((s : ℂ) - 1) * pt.2 0 ^ (s - 1 - 1) * pt.2 0 + pt.2 0 ^ (s - 1) * (1 / 2)
              = ((s : ℂ) - 1) * (pt.2 0 ^ (s - 1 - 1) * pt.2 0) + pt.2 0 ^ (s - 1) * (1 / 2) := by ring
            _ = ((s : ℂ) - 1 / 2) * pt.2 0 ^ (s - 1) := by rw [hpow]; ring
        | succ k =>
          have hdne : d ≠ s ∧ d ≠ s - 1 := by omega
          simp only [hdne.1, hdne.2, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => ?_
          rw [hDzr r, hP0u u]
          by_cases hr : r = 0
          · subst hr
            simp only [↓reduceIte, Nat.sub_zero]
            cases u with
            | zero =>
              simp only [↓reduceIte, Nat.sub_zero]
              refine sg1MultiSum_eq_zero fun α hα => ?_
              rw [sg1IterY_y0_mul_p0]
              have h1 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
              have h2 : ¬ (α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
              simp [h1, h2]
            | succ u =>
              cases u with
              | zero =>
                simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte]
                refine sg1MultiSum_eq_zero fun α hα => ?_
                rw [sg1IterY_indepY α (fun i q => sg1DirD_const (sg1DirY i) (1 / 2) q)]
                have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
                simp [hne]
              | succ u =>
                simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
                refine sg1MultiSum_eq_zero fun α _ => ?_
                rw [sg1IterY_indepY α (fun i q => sg1DirD_const (sg1DirY i) 0 q)]; simp
          · simp only [hr, ↓reduceIte]
            refine sg1MultiSum_eq_zero fun α _ => ?_
            rw [sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]; simp
    · have hdne : d ≠ s ∧ d ≠ s - 1 := by omega
      simp [hd, hdne.1, hdne.2]
  have hRHS2 : f1ZSmul ((1 / 2 : ℂ) - (s : ℂ)) (DzPow (s - 1)) d pt.1 pt.2 =
      if d = s - 1 then ((1 / 2 : ℂ) - (s : ℂ)) * pt.2 0 ^ (s - 1) else 0 := by
    unfold f1ZSmul DzPow f1OfDrop f1DropQ0
    by_cases hds1 : d = s - 1
    · subst hds1; simp
    · simp only [hds1, ↓reduceIte]
      split_ifs with hle hto
      · omega
      · simp
      · simp
  unfold f1ZAdd
  rw [hLHS, hRHS1, hRHS2]
  by_cases h1 : d = s
  · rw [h1]
    have h2 : s ≠ s - 1 := by omega
    simp [h2]
  · by_cases h2 : d = s - 1
    · rw [h2]
      have h1' : s - 1 ≠ s := by omega
      simp only [h1', ↓reduceIte]; ring
    · simp [h1, h2]

private theorem sg1OreCoeff_rec (h : ℕ) (s : ℤ) :
    g1OreCoeff 0 s = 1 ∧
    g1OreCoeff (h + 1) s = ((1 / 2 : ℂ) - ((s - (h : ℤ) : ℤ) : ℂ)) * g1OreCoeff h s := by
  constructor
  · simp [g1OreCoeff, g1FallingFact]
  · unfold g1OreCoeff
    rw [g1FallingFact, pow_succ]
    push_cast
    ring

private theorem sg1FallingFact_bound (m : ℤ) (l b u : ℕ) :
    (l.factorial : ℝ) *
        ‖g1FallingFact (((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) u‖ ≤
      ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + b + u) * ((l + u).factorial : ℝ) := by
  let N : ℕ := m.natAbs + l + b
  have hprod : ∀ k : ℕ,
      ‖g1FallingFact (((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) k‖ ≤
        ((Nat.choose (N + k) k * k.factorial : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp [g1FallingFact]
    | succ k ih =>
      rw [g1FallingFact, norm_mul]
      have hfac : ‖(((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) - (k : ℂ)‖ ≤
          ((N + k + 1 : ℕ) : ℝ) := by
        have hm : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
          cases m with
          | ofNat n => simp
          | negSucc n =>
            rw [Int.cast_negSucc, norm_neg, Complex.norm_natCast]
            simp
        calc ‖(((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) - (k : ℂ)‖
            = ‖(m : ℂ) - (l : ℂ) - (b : ℂ) - (1 / 2 : ℂ) - (k : ℂ)‖ := by push_cast; ring_nf
          _ ≤ ‖(m : ℂ)‖ + ‖(l : ℂ)‖ + ‖(b : ℂ)‖ + ‖(1 / 2 : ℂ)‖ + ‖(k : ℂ)‖ := by
              have h1 := norm_sub_le ((m : ℂ) - (l : ℂ) - (b : ℂ) - (1 / 2 : ℂ)) (k : ℂ)
              have h2 := norm_sub_le ((m : ℂ) - (l : ℂ) - (b : ℂ)) (1 / 2 : ℂ)
              have h3 := norm_sub_le ((m : ℂ) - (l : ℂ)) (b : ℂ)
              have h4 := norm_sub_le (m : ℂ) (l : ℂ)
              linarith
          _ ≤ (m.natAbs : ℝ) + (l : ℝ) + (b : ℝ) + 1 + (k : ℝ) := by
              rw [hm, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
              have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
              linarith
          _ = ((N + k + 1 : ℕ) : ℝ) := by simp only [N]; push_cast; ring
      have hmul : (Nat.choose (N + k) k * k.factorial) * (N + k + 1) =
          Nat.choose (N + (k + 1)) (k + 1) * (k + 1).factorial := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k N)
        have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k + 1) N)
        have hsub1 : N + k - k = N := by omega
        have hsub2 : N + (k + 1) - (k + 1) = N := by omega
        rw [hsub1] at h1
        rw [hsub2] at h2
        have hNpos : 0 < N.factorial := Nat.factorial_pos N
        apply Nat.eq_of_mul_eq_mul_right hNpos
        calc Nat.choose (N + k) k * k.factorial * (N + k + 1) * N.factorial
            = (Nat.choose (N + k) k * k.factorial * N.factorial) * (N + k + 1) := by ring
          _ = (N + k).factorial * (N + k + 1) := by rw [h1]
          _ = (N + (k + 1)).factorial := by
              rw [show N + (k + 1) = (N + k) + 1 by omega, Nat.factorial_succ]; ring
          _ = Nat.choose (N + (k + 1)) (k + 1) * (k + 1).factorial * N.factorial := h2.symm
      calc ‖g1FallingFact (((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) k‖ *
            ‖(((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) - (k : ℂ)‖
          ≤ ((Nat.choose (N + k) k * k.factorial : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) :=
            mul_le_mul ih hfac (norm_nonneg _) (Nat.cast_nonneg _)
        _ = ((Nat.choose (N + (k + 1)) (k + 1) * (k + 1).factorial : ℕ) : ℝ) := by
            rw [← Nat.cast_mul, hmul]
  cases u with
  | zero =>
    simp only [g1FallingFact, norm_one, mul_one, add_zero]
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + b) :=
      one_le_pow₀ (one_le_pow₀ (by norm_num))
    nlinarith [Nat.cast_nonneg (α := ℝ) l.factorial]
  | succ u =>
    have hch : (Nat.choose (N + (u + 1)) (u + 1) : ℝ) ≤ (2 : ℝ) ^ (N + (u + 1)) := by
      exact_mod_cast Nat.choose_le_two_pow (N + (u + 1)) (u + 1)
    have hexp : N + (u + 1) ≤ (m.natAbs + 1) * (l + b + (u + 1)) := by
      have hpos : 1 ≤ l + b + (u + 1) := by omega
      have hm1 : m.natAbs ≤ m.natAbs * (l + b + (u + 1)) := Nat.le_mul_of_pos_right _ hpos
      simp only [N]
      nlinarith
    have hpow : (2 : ℝ) ^ (N + (u + 1)) ≤ ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + b + (u + 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have hfact : (l.factorial : ℝ) * ((u + 1).factorial : ℝ) ≤ ((l + (u + 1)).factorial : ℝ) := by
      exact_mod_cast sg1Fact_mul_le l (u + 1)
    calc (l.factorial : ℝ) *
          ‖g1FallingFact (((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) (u + 1)‖
        ≤ (l.factorial : ℝ) * ((Nat.choose (N + (u + 1)) (u + 1) * (u + 1).factorial : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hprod (u + 1)) (Nat.cast_nonneg _)
      _ = (Nat.choose (N + (u + 1)) (u + 1) : ℝ) * ((l.factorial : ℝ) * ((u + 1).factorial : ℝ)) := by
          push_cast; ring
      _ ≤ ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + b + (u + 1)) * ((l + (u + 1)).factorial : ℝ) :=
          mul_le_mul (hch.trans hpow) hfact (by positivity) (by positivity)

private theorem sg1OreCoeff_bound (m : ℤ) (l v : ℕ) :
    (l.factorial : ℝ) * ‖g1OreCoeff v (m - (l : ℤ))‖ ≤
      ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + v) * ((l + v).factorial : ℝ) := by
  have h := sg1FallingFact_bound m l 0 v
  simpa [g1OreCoeff] using h

/-! ### Part 3: Full Analytic Action `g1Act` — Closure, Linearity, Order-Shift, Associativity -/

private theorem sg1SymTaylorCoeff_analyticOnNhd {V : Set G1Q} {rZ rTheta : ℝ}
    (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P) (l h : ℕ) (β : Fin 2 → ℕ) :
    AnalyticOnNhd ℂ (g1SymTaylorCoeff m P l h β) V := by
  intro q hq
  have hmap : AnalyticAt ℂ (fun x : G1Q => (![0, x 0, x 1], ![1, 0, 0]) : G1Q → F1PhasePt) q := by
    refine (AnalyticAt.pi fun i => ?_).prod (analyticAt_const)
    fin_cases i
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q
  have hmem : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube V rZ rTheta :=
    sg1Embed_mem_g1Tube hrZ hrTheta hq
  have hder : AnalyticOnNhd ℂ
      ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (g1Tube V rZ rTheta) :=
    sg1DirD_iter_analyticOnNhd (sg1DirY 0) h
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β 0)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 1) (hP.2.2.2.1 l).1))
  unfold g1SymTaylorCoeff
  exact analyticAt_const.mul
    (AnalyticAt.comp (g := (f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (f := fun x : G1Q => ((![0, x 0, x 1], ![1, 0, 0]) : F1PhasePt)) (hder _ hmem) hmap)

private theorem sg1Act_analytic {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m d : ℤ} {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModIsAnalytic (m + d) (g1ConeDom V) (g1Act m P f) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hWc : g1ModIsConic W := sg1IsConic_g1ConeDom V
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ hqt => hqt.2
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  refine ⟨hW, hWc, hW0, ?_, ?_⟩
  · intro r
    constructor
    · intro qt hqt
      unfold g1ModPiece g1Act
      dsimp only
      refine Finset.analyticAt_fun_sum (Finset.range (r + 1)) fun r0 _ =>
        Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0)) fun l _ =>
        Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l)) fun h _ =>
        Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l - h)) fun b0 _ => ?_
      have ha : AnalyticAt ℂ (fun x : G1ModPt =>
          g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] x.1) qt :=
        (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h _ qt.1 hqt.1).comp analyticAt_fst
      have hinner : AnalyticOnNhd ℂ (fun x : G1ModPt =>
          x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x) W := fun x hx =>
        ((sg1AnalyticAt_zpow _ (hW0 x hx)).comp analyticAt_snd).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) _
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) x hx)
      exact ha.mul (sg1WeylZ_iter_analyticOnNhd h hW0 hinner qt hqt)
    · intro qt hqt c hc
      unfold g1ModPiece g1Act
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r0 hr0 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b0 hb0 => ?_
      have hr0' : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
      have hl' : l ≤ r - r0 := by have := Finset.mem_range.mp hl; omega
      have hh' : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
      have hb0' : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
      let b1 := r - r0 - l - h - b0
      let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
      have hinnerA : AnalyticOnNhd ℂ (fun x : G1ModPt =>
          x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x) W := fun x hx =>
        ((sg1AnalyticAt_zpow _ (hW0 x hx)).comp analyticAt_snd).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) x hx)
      have hinnerH : g1ModIsHomog (s + (d - (r0 : ℤ))) W
          (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x) := by
        intro x hx u hu
        dsimp only
        rw [mul_zpow, sg1ModIterQ_homog ![b0, b1] hW hWc (hf.2.2.2.1 r0).1 (hf.2.2.2.1 r0).2 x hx u hu,
          zpow_add₀ hu]
        ring
      have hZH := sg1WeylZ_iter_homog h hW hWc hW0 hinnerA hinnerH qt hqt c hc
      have hdeg : s + (d - (r0 : ℤ)) - (h : ℤ) = m + d - (r : ℤ) := by
        have hsum : r0 + l + h + b0 + b1 = r := by omega
        simp only [s]
        have hsumZ : ((r0 : ℤ) + (l : ℤ) + (h : ℤ) + ((b0 + b1 : ℕ) : ℤ)) = (r : ℤ) := by
          exact_mod_cast (by omega : r0 + l + h + (b0 + b1) = r)
        linarith
      rw [hdeg] at hZH
      change g1SymTaylorCoeff m P l h ![b0, b1] qt.1 *
          (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x)) (qt.1, c * qt.2) =
        c ^ (m + d - (r : ℤ)) *
          (g1SymTaylorCoeff m P l h ![b0, b1] qt.1 *
            (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x)) qt)
      rw [hZH]; ring
  · -- Gevrey-1 bound on any compact K ⊆ W
    intro K hK hKW
    by_cases hKne : K.Nonempty
    · -- Compact thickening of K in W
      obtain ⟨ρ, KtW, hρ, hKtW, hKtWU, hKball⟩ := sg1CompactThick hW hK hKW
      obtain ⟨Mf, Af, hMf, hAf, hfb⟩ := hf.2.2.2.2 KtW hKtW hKtWU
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
      obtain ⟨MP, AP, hMP, hAP, hPb⟩ := hP.2.2.2.2 KtU hKtU hKtUU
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
      refine ⟨MP * Mf * Ct, 32 * B0 ^ 5, by positivity, by positivity, fun r qt hqt => ?_⟩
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
        have hZexp := sg1WeylZ_iter_tpow_mul h s hW hW0 hqAna qt hqtW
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
              have hff := sg1FallingFact_bound m l (b0 + b1) (h - a)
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
      refine ⟨0, 1, le_rfl, zero_lt_one, fun _ qt hqt => ?_⟩
      rw [hKne] at hqt
      exact False.elim hqt

private theorem sg1Act_congr {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (m : ℤ) {P P' : F1ZSym} {f f' : G1ModForm}
    (hPP' : f1ZEqOn (g1Tube V rZ rTheta) P P')
    (hff' : g1ModEqOn (g1ConeDom V) f f') :
    g1ModEqOn (g1ConeDom V) (g1Act m P f) (g1Act m P' f') := by
  have hU : IsOpen (g1Tube V rZ rTheta) := sg1IsOpen_g1Tube hV rZ rTheta
  have hW : IsOpen (g1ConeDom V) := sg1IsOpen_g1ConeDom hV
  intro r qt hqt
  unfold g1Act
  dsimp only
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  have hc : g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] qt.1 =
      g1SymTaylorCoeff m P' l h ![b0, r - r0 - l - h - b0] qt.1 := by
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    congr 1
    have heqP : Set.EqOn (f1ZPiece P (m - (l : ℤ))) (f1ZPiece P' (m - (l : ℤ)))
        (g1Tube V rZ rTheta) := fun x hx => hPP' (m - (l : ℤ)) x hx
    exact sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU
        (sg1DirD_iter_congr (sg1DirP 2) (r - r0 - l - h - b0) hU heqP))
      (sg1Embed_mem_g1Tube hrZ hrTheta hqt.1)
  have hf_eq : Set.EqOn (g1ModPiece f r0) (g1ModPiece f' r0) (g1ConeDom V) := fun x hx => hff' r0 x hx
  have hq_eq : Set.EqOn
      (fun x : G1ModPt => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)
      (fun x : G1ModPt => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f' r0) x)
      (g1ConeDom V) := by
    intro x hx
    dsimp only
    congr 1
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1ModDq_eq]
    exact sg1DirD_iter_congr (sg1DirQ 1) (r - r0 - l - h - b0) hW
      (sg1DirD_iter_congr (sg1DirQ 0) b0 hW hf_eq) hx
  rw [hc, sg1WeylZ_iter_congr h hW hq_eq hqt]

private theorem sg1Act_one {V : Set G1Q} {d : ℤ} {f : G1ModForm}
    (_hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act 0 f1ZOne f) f := by
  intro r qt _
  unfold g1Act
  dsimp only
  have hcoeff : ∀ l h b0 b1 : ℕ,
      g1SymTaylorCoeff 0 f1ZOne l h ![b0, b1] qt.1 =
        if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
    intro l h b0 b1
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hpiece : f1ZPiece f1ZOne (0 - (l : ℤ)) = fun _ : F1PhasePt => if l = 0 then (1 : ℂ) else 0 := by
      ext pt
      cases l with
      | zero => simp [f1ZPiece, f1ZOne, f1OfDrop, f1DropOne]
      | succ l =>
        simp only [f1ZPiece, f1ZOne, f1OfDrop, f1DropOne, Nat.succ_ne_zero, ↓reduceIte]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
    rw [hpiece]
    have hc1 : (sg1DirD (sg1DirP 2))^[b1] (fun _ : F1PhasePt => if l = 0 then (1 : ℂ) else 0) =
        fun _ => if b1 = 0 then (if l = 0 then (1 : ℂ) else 0) else 0 :=
      funext (sg1DirD_iter_const (sg1DirP 2) b1 _)
    have hc2 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => if b1 = 0 then (if l = 0 then (1 : ℂ) else 0) else 0) =
        fun _ => if b0 = 0 then (if b1 = 0 then (if l = 0 then (1 : ℂ) else 0) else 0) else 0 :=
      funext (sg1DirD_iter_const (sg1DirP 1) b0 _)
    rw [hc1, hc2, sg1DirD_iter_const (sg1DirY 0) h]
    by_cases hl : l = 0 <;> by_cases hh : h = 0 <;> by_cases hb0 : b0 = 0 <;> by_cases hb1 : b1 = 0 <;>
      simp [hl, hh, hb0, hb1]
  rw [Finset.sum_eq_single r]
  · simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero, hcoeff,
      and_self, ↓reduceIte, one_mul, Function.iterate_zero, id_eq, Int.natCast_zero, zero_add,
      g1ModIterQ]
    simp [g1ModPiece]
  · intro r0 hr0 hr0ne
    have hr0lt : r0 < r := by have := Finset.mem_range.mp hr0; omega
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h hh =>
      Finset.sum_eq_zero fun b0 hb0 => ?_
    rw [hcoeff]
    have hnot : ¬ (l = 0 ∧ h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
    simp [hnot]
  · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))

private theorem sg1Act_add_left {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m d : ℤ} {P Q : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hQ : f1ZIsAnalytic m (g1Tube V rZ rTheta) Q)
    (_hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act m (f1ZAdd P Q) f) (g1ModAdd (g1Act m P f) (g1Act m Q f)) := by
  have hU : IsOpen (g1Tube V rZ rTheta) := sg1IsOpen_g1Tube hV rZ rTheta
  intro r qt hqt
  unfold g1ModAdd g1Act
  dsimp only
  have hc : ∀ l h b0 b1 : ℕ,
      g1SymTaylorCoeff m (f1ZAdd P Q) l h ![b0, b1] qt.1 =
        g1SymTaylorCoeff m P l h ![b0, b1] qt.1 + g1SymTaylorCoeff m Q l h ![b0, b1] qt.1 := by
    intro l h b0 b1
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
    have hP0 : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (g1Tube V rZ rTheta) := (hP.2.2.2.1 l).1
    have hQ0 : AnalyticOnNhd ℂ (f1ZPiece Q (m - (l : ℤ))) (g1Tube V rZ rTheta) := (hQ.2.2.2.1 l).1
    have h1 := sg1DirD_iter_add (sg1DirP 2) b1 hU hP0 hQ0
    have h2 := sg1DirD_iter_add (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0)
    have h3 := sg1DirD_iter_add (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0))
    have hstep := sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem
    have hstep2 := sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem
    change _ * ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
      (fun x => f1ZPiece P (m - (l : ℤ)) x + f1ZPiece Q (m - (l : ℤ)) x)))) _ = _
    rw [hstep, hstep2, h3 hmem]
    ring
  simp_rw [hc, add_mul, Finset.sum_add_distrib]

private theorem sg1Act_smul_left {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m d : ℤ} (c : ℂ) {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (_hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act m (f1ZSmul c P) f) (g1ModSmul c (g1Act m P f)) := by
  have hU : IsOpen (g1Tube V rZ rTheta) := sg1IsOpen_g1Tube hV rZ rTheta
  intro r qt hqt
  unfold g1ModSmul g1Act
  dsimp only
  have hc : ∀ l h b0 b1 : ℕ,
      g1SymTaylorCoeff m (f1ZSmul c P) l h ![b0, b1] qt.1 =
        c * g1SymTaylorCoeff m P l h ![b0, b1] qt.1 := by
    intro l h b0 b1
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
    have hP0 : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (g1Tube V rZ rTheta) := (hP.2.2.2.1 l).1
    have h1 := sg1DirD_iter_smul (sg1DirP 2) b1 c hU hP0
    have h2 := sg1DirD_iter_smul (sg1DirP 1) b0 c hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0)
    have h3 := sg1DirD_iter_smul (sg1DirY 0) h c hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0))
    have hstep := sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem
    have hstep2 := sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem
    change _ * ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
      (fun x => c * f1ZPiece P (m - (l : ℤ)) x)))) _ = _
    rw [hstep, hstep2, h3 hmem]
    ring
  simp_rw [hc, mul_assoc, ← Finset.mul_sum]

private theorem sg1Act_add_right {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) {m d : ℤ} {P : F1ZSym} {f g : G1ModForm}
    (_hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) (hg : g1ModIsAnalytic d (g1ConeDom V) g) :
    g1ModEqOn (g1ConeDom V) (g1Act m P (g1ModAdd f g)) (g1ModAdd (g1Act m P f) (g1Act m P g)) := by
  have hW : IsOpen (g1ConeDom V) := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ g1ConeDom V, qt.2 ≠ 0 := fun _ h => h.2
  intro r qt hqt
  change g1Act m P (g1ModAdd f g) r qt.1 qt.2 = g1Act m P f r qt.1 qt.2 + g1Act m P g r qt.1 qt.2
  unfold g1Act
  dsimp only
  have hterm : ∀ r0 l h b0 : ℕ,
      (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece (g1ModAdd f g) r0) x)) qt =
      (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt +
      (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece g r0) x)) qt := by
    intro r0 l h b0
    let b1 := r - r0 - l - h - b0
    let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
    have hfq := (hf.2.2.2.1 r0).1
    have hgq := (hg.2.2.2.1 r0).1
    have h1 := sg1DirD_iter_add (sg1DirQ 0) b0 hW hfq hgq
    have h2 := sg1DirD_iter_add (sg1DirQ 1) b1 hW
      (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hfq)
      (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hgq)
    have hmul : Set.EqOn
        (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece (g1ModAdd f g) r0) x)
        (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x +
          x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece g r0) x) (g1ConeDom V) := by
      intro x hx
      dsimp only
      have hqadd : g1ModIterQ ![b0, b1] (g1ModPiece (g1ModAdd f g) r0) x =
          g1ModIterQ ![b0, b1] (g1ModPiece f r0) x + g1ModIterQ ![b0, b1] (g1ModPiece g r0) x := by
        unfold g1ModIterQ
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg1ModDq_eq]
        change (sg1DirD (sg1DirQ 1))^[b1] ((sg1DirD (sg1DirQ 0))^[b0]
          (fun y => g1ModPiece f r0 y + g1ModPiece g r0 y)) x = _
        rw [sg1DirD_iter_congr (sg1DirQ 1) b1 hW h1 hx, h2 hx]
      rw [hqadd]; ring
    rw [sg1WeylZ_iter_congr h hW hmul hqt]
    exact sg1WeylZ_iter_add h hW hW0
      (fun x hx => (sg1Snd_zpow_analyticAt _ (hW0 x hx)).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1 (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hfq) x hx))
      (fun x hx => (sg1Snd_zpow_analyticAt _ (hW0 x hx)).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1 (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hgq) x hx))
      hqt
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]

private theorem sg1Act_smul_right {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) {m d : ℤ} (c : ℂ) {P : F1ZSym} {f : G1ModForm}
    (_hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act m P (g1ModSmul c f)) (g1ModSmul c (g1Act m P f)) := by
  have hW : IsOpen (g1ConeDom V) := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ g1ConeDom V, qt.2 ≠ 0 := fun _ h => h.2
  intro r qt hqt
  change g1Act m P (g1ModSmul c f) r qt.1 qt.2 = c * g1Act m P f r qt.1 qt.2
  unfold g1Act
  dsimp only
  have hterm : ∀ r0 l h b0 : ℕ,
      (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece (g1ModSmul c f) r0) x)) qt =
      c * (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt := by
    intro r0 l h b0
    let b1 := r - r0 - l - h - b0
    let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
    have hfq := (hf.2.2.2.1 r0).1
    have h1 := sg1DirD_iter_smul (sg1DirQ 0) b0 c hW hfq
    have h2 := sg1DirD_iter_smul (sg1DirQ 1) b1 c hW
      (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hfq)
    have hmul : Set.EqOn
        (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece (g1ModSmul c f) r0) x)
        (fun x : G1ModPt => c * (x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x))
        (g1ConeDom V) := by
      intro x hx
      dsimp only
      have hqs : g1ModIterQ ![b0, b1] (g1ModPiece (g1ModSmul c f) r0) x =
          c * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x := by
        unfold g1ModIterQ
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg1ModDq_eq]
        change (sg1DirD (sg1DirQ 1))^[b1] ((sg1DirD (sg1DirQ 0))^[b0] (fun y => c * g1ModPiece f r0 y)) x = _
        rw [sg1DirD_iter_congr (sg1DirQ 1) b1 hW h1 hx, h2 hx]
      rw [hqs]; ring
    rw [sg1WeylZ_iter_congr h hW hmul hqt]
    exact sg1WeylZ_iter_smul h c hW hW0
      (fun x hx => (sg1Snd_zpow_analyticAt _ (hW0 x hx)).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1 (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 hfq) x hx))
      hqt
  simp_rw [hterm]
  have hre : ∀ r0 l h b0 : ℕ,
      g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] qt.1 *
        (c * (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) =
      c * (g1SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] qt.1 *
        (g1WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) := fun _ _ _ _ => by ring
  simp_rw [hre, ← Finset.mul_sum]

private theorem sg1Act_order_compat {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m m' d : ℤ} (hmm' : m ≤ m') {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (_hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    (∀ k < (m' - m).toNat, ∀ qt ∈ g1ConeDom V, g1Act m' P f k qt.1 qt.2 = 0) ∧
    (∀ r : ℕ, ∀ qt ∈ g1ConeDom V,
      g1Act m' P f (r + (m' - m).toNat) qt.1 qt.2 = g1Act m P f r qt.1 qt.2) := by
  let k0 : ℕ := (m' - m).toNat
  have hk0 : (k0 : ℤ) = m' - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmm')
  have hU : IsOpen (g1Tube V rZ rTheta) := sg1IsOpen_g1Tube hV rZ rTheta
  have hzero : ∀ l < k0, ∀ h β, ∀ q ∈ V, g1SymTaylorCoeff m' P l h β q = 0 := by
    intro l hl h β q hq
    unfold g1SymTaylorCoeff
    simp only [sg1DY_eq, sg1DP_eq]
    have hgt : m < m' - (l : ℤ) := by omega
    have h0 : Set.EqOn (f1ZPiece P (m' - (l : ℤ))) (fun _ => (0 : ℂ)) (g1Tube V rZ rTheta) :=
      fun x hx => hP.1 (m' - (l : ℤ)) hgt x hx
    have hd0 := sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) (β 0) hU
        (sg1DirD_iter_congr (sg1DirP 2) (β 1) hU h0))
      (sg1Embed_mem_g1Tube hrZ hrTheta hq)
    rw [hd0]
    have hcz : (sg1DirD (sg1DirP 2))^[β 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun x => by rw [sg1DirD_iter_const]; simp
    have hcz2 : (sg1DirD (sg1DirP 1))^[β 0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun x => by rw [sg1DirD_iter_const]; simp
    rw [hcz, hcz2, sg1DirD_iter_const]
    simp
  constructor
  · intro k hk qt hqt
    unfold g1Act
    dsimp only
    refine Finset.sum_eq_zero fun r0 hr0 => Finset.sum_eq_zero fun l hl =>
      Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
    have hlt : l < k0 := by
      have := Finset.mem_range.mp hl
      omega
    rw [hzero l hlt h _ qt.1 hqt.1, zero_mul]
  · intro r qt hqt
    unfold g1Act
    dsimp only
    have hr0_split : ∀ r0 ∈ Finset.range (r + k0 + 1), r < r0 →
        ∑ l ∈ Finset.range (r + k0 + 1 - r0),
          ∑ h ∈ Finset.range (r + k0 + 1 - r0 - l),
            ∑ b0 ∈ Finset.range (r + k0 + 1 - r0 - l - h),
              g1SymTaylorCoeff m' P l h ![b0, r + k0 - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (m' - (l : ℤ) - ((b0 + (r + k0 - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + k0 - r0 - l - h - b0] (g1ModPiece f r0) x)) qt = 0 := by
      intro r0 _ hr0gt
      refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      have hlt : l < k0 := by have := Finset.mem_range.mp hl; omega
      rw [hzero l hlt h _ qt.1 hqt.1, zero_mul]
    have hsub_range : ∑ r0 ∈ Finset.range (r + k0 + 1),
        (∑ l ∈ Finset.range (r + k0 + 1 - r0),
          ∑ h ∈ Finset.range (r + k0 + 1 - r0 - l),
            ∑ b0 ∈ Finset.range (r + k0 + 1 - r0 - l - h),
              g1SymTaylorCoeff m' P l h ![b0, r + k0 - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (m' - (l : ℤ) - ((b0 + (r + k0 - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + k0 - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) =
        ∑ r0 ∈ Finset.range (r + 1),
        (∑ l ∈ Finset.range (r + k0 + 1 - r0),
          ∑ h ∈ Finset.range (r + k0 + 1 - r0 - l),
            ∑ b0 ∈ Finset.range (r + k0 + 1 - r0 - l - h),
              g1SymTaylorCoeff m' P l h ![b0, r + k0 - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun x => x.2 ^ (m' - (l : ℤ) - ((b0 + (r + k0 - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + k0 - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r0 hr0 hnot => ?_
      have hr0gt : r < r0 := by
        rw [Finset.mem_range] at hnot; omega
      exact hr0_split r0 hr0 hr0gt
    rw [hsub_range]
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
    have hsplit_l : r + k0 + 1 - r0 = k0 + (r + 1 - r0) := by omega
    conv_lhs => rw [hsplit_l]; rw [Finset.sum_range_add]
    have hhead : ∑ l ∈ Finset.range k0,
        ∑ h ∈ Finset.range (k0 + (r + 1 - r0) - l),
          ∑ b0 ∈ Finset.range (k0 + (r + 1 - r0) - l - h),
            g1SymTaylorCoeff m' P l h ![b0, r + k0 - r0 - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ (m' - (l : ℤ) - ((b0 + (r + k0 - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r + k0 - r0 - l - h - b0] (g1ModPiece f r0) x)) qt = 0 := by
      refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      rw [hzero l (Finset.mem_range.mp hl) h _ qt.1 hqt.1, zero_mul]
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : k0 + (r + 1 - r0) - (k0 + l) = r + 1 - r0 - l := by omega
    have h2 : r + k0 - r0 - (k0 + l) = r - r0 - l := by omega
    have h3 : m' - ((k0 + l : ℕ) : ℤ) = m - (l : ℤ) := by
      push_cast; linarith
    have hc_eq : ∀ h β, g1SymTaylorCoeff m' P (k0 + l) h β qt.1 = g1SymTaylorCoeff m P l h β qt.1 := by
      intro h β
      unfold g1SymTaylorCoeff
      rw [h3]
    simp_rw [h1, h2, h3, hc_eq]


/-- Constructive Stage-1a proof of `T_g_1a_weyl_and_action_basics_v1`. -/
theorem S_g_1a_weyl_and_action_basics_v1_v1 :
    T_g_1a_weyl_and_action_basics_v1 := by
  refine ⟨?_, sg1OpP0_properties, ?_, ?_⟩
  · exact fun W f _ hW0 hf => sg1Weyl_relations hW0 hf
  · exact ⟨sg1Ore_identity, sg1OreCoeff_rec, sg1FallingFact_bound, sg1OreCoeff_bound,
      fun W f h s hW hW0 hf => sg1WeylZ_iter_tpow_mul h s hW hW0 hf⟩
  · intro V rZ rTheta hV hrZ hrTheta
    exact ⟨fun _ _ _ _ hP hf => sg1Act_analytic hV hrZ hrTheta hP hf,
      fun m _ _ _ _ hPP' hff' => sg1Act_congr hV hrZ hrTheta m hPP' hff',
      fun _ _ hf => sg1Act_one hf,
      fun _ _ _ _ _ hP hQ hf => sg1Act_add_left hV hrZ hrTheta hP hQ hf,
      fun _ _ c _ _ hP hf => sg1Act_smul_left hV hrZ hrTheta c hP hf,
      fun _ _ _ _ _ hP hf hg => sg1Act_add_right hV hP hf hg,
      fun _ _ c _ _ hP hf => sg1Act_smul_right hV c hP hf,
      fun _ _ _ _ _ hmm' hP hf => sg1Act_order_compat hV hrZ hrTheta hmm' hP hf⟩

end ProjectiveTwistorEinsteinGerms.Cards
