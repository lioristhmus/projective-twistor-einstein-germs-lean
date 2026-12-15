module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1b_elem_assoc_and_pres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1c_action_assoc_v1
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

private lemma sg1Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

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


private theorem sg1DY_eq (i : Fin 3) : f1DY i = sg1DirD (sg1DirY i) := rfl


private theorem sg1DP_eq (i : Fin 3) : f1DP i = sg1DirD (sg1DirP i) := rfl


private theorem sg1ZProd_apply (m n : ℤ) (P Q : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZProd m n P Q d y p =
      if d ≤ m + n then
        f1DropProd (f1ToDrop m P) (f1ToDrop n Q) (m + n - d).toNat y p
      else 0 := rfl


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


private theorem sg1ProjY_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.1 j) pt :=
  (sg1CoordYCLM j).analyticAt pt


private theorem sg1ProjP_analyticAt (j : Fin 3) (pt : F1PhasePt) :
    AnalyticAt ℂ (fun q : F1PhasePt => q.2 j) pt :=
  (sg1CoordPCLM j).analyticAt pt


private def sg1BaseQCLM : F1PhasePt →L[ℂ] G1Q :=
  ContinuousLinearMap.pi fun k : Fin 2 => sg1CoordYCLM k.succ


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


private theorem sg1DP_coordY (i j : Fin 3) (pt : F1PhasePt) :
    f1DP i (fun q : F1PhasePt => q.1 j) pt = 0 := by
  have := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (sg1DirP i)) (sg1ProjY_hasFDerivAt j pt).fderiv
  simpa [f1DP, sg1DirP, sg1CoordYCLM] using this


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


private theorem sg1MultiSum_eq_zero {k : ℕ} {g : (Fin 3 → ℕ) → ℂ}
    (hg : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → g α = 0) :
    f1MultiSum k g = 0 := by
  unfold f1MultiSum
  refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
  have h0 : a0 ≤ k := by have := Finset.mem_range.mp ha0; omega
  have h1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
  exact hg ![a0, a1, k - a0 - a1] (by simp; omega)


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


private def sg1OpQFn (a : G1Q → ℂ) : F1ZSym :=
  f1OfDrop 0 (f1DropQ0 fun pt => a ![pt.1 1, pt.1 2])

/-- Elementary operator `D_z^s` (order `s`, symbol `p_0^s`). -/


private def sg1OpDzPow (s : ℤ) : F1ZSym :=
  f1OfDrop s (f1DropQ0 fun pt => pt.2 0 ^ s)


private theorem sg1OpQFn_analytic {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) {a : G1Q → ℂ} (ha : AnalyticOnNhd ℂ a V) :
    f1ZIsAnalytic 0 (g1Tube V rZ rTheta) (sg1OpQFn a) := by
  let U := g1Tube V rZ rTheta
  have hbase_ana : AnalyticOnNhd ℂ g1BaseQ U := fun pt _ => sg1BaseQ_analyticAt pt
  refine ⟨fun d hd q _ => by
      simp only [sg1OpQFn, f1OfDrop]; split_ifs <;> first | rfl | omega,
    sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop 0 (sg1OpQFn a)) 0 = fun pt => a (g1BaseQ pt) := by
        ext pt; simp [f1Piece, f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0, g1BaseQ]
      rw [heq]
      exact ⟨fun pt hpt => (ha _ hpt.2.1).comp (hbase_ana pt hpt),
        fun pt _ c _ => by simp [g1BaseQ]⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop 0 (sg1OpQFn a)) (r + 1) = fun _ => (0 : ℂ) := by
        ext pt; simp only [f1Piece, f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [heq]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK hKU
    have hcont : ContinuousOn (fun pt : F1PhasePt => a (g1BaseQ pt)) K :=
      fun pt hpt => ((ha _ (hKU hpt).2.1).comp (hbase_ana pt (hKU hpt))).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, Int.natCast_zero, sg1OpQFn, f1OfDrop, le_refl, ↓reduceIte,
        sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact (hM pt hpt).trans (le_max_left M 0)
    | succ r =>
      have h0 : f1ToDrop 0 (sg1OpQFn a) (r + 1) pt.1 pt.2 = 0 := by
        simp only [f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [h0, norm_zero]; positivity


private theorem sg1OpZ_analytic {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 0 (g1Tube V rZ rTheta) g1OpZ := by
  refine ⟨fun d hd _ _ => by simp only [g1OpZ, f1ZCoordY, f1OfDrop]; split_ifs <;> first | rfl | omega,
    sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop 0 g1OpZ) 0 = fun pt : F1PhasePt => pt.1 0 := by
        ext pt; simp [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [heq]
      exact ⟨fun pt _ => sg1ProjY_analyticAt 0 pt,
        fun _ _ _ _ => by simp⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop 0 g1OpZ) (r + 1) = fun _ => (0 : ℂ) := by
        ext pt; simp only [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [heq]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK _
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply 0).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, Int.natCast_zero, g1OpZ, f1ZCoordY, f1OfDrop, le_refl,
        ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      exact (hM pt hpt).trans (le_max_left M 0)
    | succ r =>
      have h0 : f1ToDrop 0 g1OpZ (r + 1) pt.1 pt.2 = 0 := by
        simp only [f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [h0, norm_zero]; positivity


private theorem sg1OpDzPow_analytic {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (s : ℤ) :
    f1ZIsAnalytic s (g1Tube V rZ rTheta) (sg1OpDzPow s) := by
  refine ⟨fun d hd _ _ => by simp only [sg1OpDzPow, f1OfDrop]; split_ifs <;> first | rfl | omega,
    sg1IsOpen_g1Tube hV rZ rTheta, sg1IsConic_g1Tube V rZ rTheta, ?_, ?_⟩
  · intro r
    cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop s (sg1OpDzPow s)) 0 = fun pt : F1PhasePt => pt.2 0 ^ s := by
        ext pt; simp [f1Piece, f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
      rw [heq]
      exact ⟨fun pt hpt => sg1P0_zpow_analyticAt s hpt.1,
        fun pt _ c _ => by simp [Pi.smul_apply, smul_eq_mul, mul_zpow]⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop s (sg1OpDzPow s)) (r + 1) = fun _ => (0 : ℂ) := by
        ext pt; simp only [f1Piece, f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [heq]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK hKU
    have hcont : ContinuousOn (fun pt : F1PhasePt => pt.2 0 ^ s) K := fun pt hpt =>
      (sg1P0_zpow_analyticAt s (hKU hpt).1).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r pt hpt => ?_⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, Int.natCast_zero, sub_zero, sg1OpDzPow, f1OfDrop, le_refl,
        ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, one_pow, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      exact (hM pt hpt).trans (le_max_left M 0)
    | succ r =>
      have h0 : f1ToDrop s (sg1OpDzPow s) (r + 1) pt.1 pt.2 = 0 := by
        simp only [f1ToDrop, sg1OpDzPow, f1OfDrop, f1DropQ0]
        split_ifs with hle hto
        · omega
        · rfl
        · rfl
      rw [h0, norm_zero]; positivity


private theorem sg1OpDq_analytic_tube (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (i : Fin 2) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) (g1OpDq i) := by
  have hsub : g1Tube V rZ rTheta ⊆ f1ConicSector := fun _ h => h.1
  have hbase := hG1a.2.1.2.1 i
  refine ⟨fun d hd q hq => hbase.1 d hd q (hsub hq), sg1IsOpen_g1Tube hV rZ rTheta,
    sg1IsConic_g1Tube V rZ rTheta,
    fun r => ⟨(hbase.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hbase.2.2.2.1 r).2 q (hsub hq) c hc⟩,
    fun K hK hKU => hbase.2.2.2.2 K hK (hKU.trans hsub)⟩


private theorem sg1ZProd_left_indepP {g : F1PhasePt → ℂ}
    (hg : ∀ i : Fin 3, ∀ pt, f1DP i g pt = 0) (n : ℤ) (Q : F1ZSym) :
    ∀ l : ℕ, ∀ pt : F1PhasePt,
      f1ZProd 0 n (f1OfDrop 0 (f1DropQ0 g)) Q (n - (l : ℤ)) pt.1 pt.2 =
        g pt * Q (n - (l : ℤ)) pt.1 pt.2 := by
  intro l pt
  rw [sg1ZProd_apply]
  unfold f1DropProd
  have hle : n - (l : ℤ) ≤ 0 + n := by omega
  have hto : (0 + n - (n - (l : ℤ))).toNat = l := by omega
  simp only [hle, ↓reduceIte, hto]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [Finset.sum_eq_single l]
    · simp only [Nat.sub_self, sg1MultiSum_zero, f1MultiFact, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY,
        Function.iterate_zero, id_eq]
      simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
    · intro s hs hsne
      refine sg1MultiSum_eq_zero fun α hα => ?_
      have h0 : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 g))) 0 = g := by
        ext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
      rw [h0, sg1IterP_indepP α hg]
      have hslt : s < l := by have := Finset.mem_range.mp hs; omega
      have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
      simp [hne]
    · intro hl; exact False.elim (hl (Finset.mem_range.mpr (Nat.lt_succ_self l)))
  · intro r _ hrne
    refine Finset.sum_eq_zero fun s _ => sg1MultiSum_eq_zero fun α _ => ?_
    have h0 : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 g))) r = fun _ => 0 := by
      ext q; simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    rw [h0, sg1IterP_indepP α (fun i q => sg1DirD_const (sg1DirP i) 0 q)]
    simp
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos l)))

/-- Right multiplication by a `y`-independent order-`n` symbol `f1OfDrop n (f1DropQ0 g)` is pointwise. -/


private theorem sg1ZProd_right_indepY {g : F1PhasePt → ℂ}
    (hg : ∀ i : Fin 3, ∀ pt, f1DY i g pt = 0) (m n : ℤ) (P : F1ZSym) :
    ∀ l : ℕ, ∀ pt : F1PhasePt,
      f1ZProd m n P (f1OfDrop n (f1DropQ0 g)) (m + n - (l : ℤ)) pt.1 pt.2 =
        P (m - (l : ℤ)) pt.1 pt.2 * g pt := by
  intro l pt
  rw [sg1ZProd_apply]
  unfold f1DropProd
  have hle : m + n - (l : ℤ) ≤ m + n := by omega
  have hto : (m + n - (m + n - (l : ℤ))).toNat = l := by omega
  simp only [hle, ↓reduceIte, hto]
  rw [Finset.sum_eq_single l]
  · simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.sub_self,
      sg1MultiSum_zero, f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, mul_one,
      Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero, id_eq]
    simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
  · intro r hr hrne
    refine Finset.sum_eq_zero fun s hs => sg1MultiSum_eq_zero fun α hα => ?_
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : f1Piece (f1ToDrop n (f1OfDrop n (f1DropQ0 g))) 0 = g := by
        ext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
      rw [h0, sg1IterY_indepY α hg]
      have hrlt : r < l := by have := Finset.mem_range.mp hr; omega
      have hne : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
      simp [hne]
    · have h0 : f1Piece (f1ToDrop n (f1OfDrop n (f1DropQ0 g))) s = fun _ => 0 := by
        ext q; simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [h0, sg1IterY_indepY α (fun i q => sg1DirD_const (sg1DirY i) 0 q)]
      simp
  · intro hl; exact False.elim (hl (Finset.mem_range.mpr (Nat.lt_succ_self l)))

/-- Left multiplication by `f1ZCoordP i` (`p_i`) on any symbol `Q`. -/


private def sg1LeftAssoc (V : Set G1Q) (rZ rTheta : ℝ) (m : ℤ) (P : F1ZSym) : Prop :=
  ∀ (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
    f1ZIsAnalytic n (g1Tube V rZ rTheta) Q →
    g1ModIsAnalytic d (g1ConeDom V) f →
    g1ModEqOn (g1ConeDom V)
      (g1Act (m + n) (f1ZProd m n P Q) f)
      (g1Act m P (g1Act n Q f))


private def sg1Mono (m : ℤ) (l h b0 b1 : ℕ) (a : G1Q → ℂ) : F1ZSym :=
  f1OfDrop m fun r y p =>
    if r = l then
      a ![y 1, y 2] * (y 0) ^ h * (p 1) ^ b0 * (p 2) ^ b1 *
        (p 0) ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ))
    else 0


private def sg1Trunc (m : ℤ) (K : ℕ) (P : F1ZSym) : F1ZSym :=
  fun deg y p =>
    ∑ l ∈ Finset.range (K + 1),
      ∑ h ∈ Finset.range (K + 1 - l),
        ∑ b0 ∈ Finset.range (K + 1 - l - h),
          ∑ b1 ∈ Finset.range (K + 1 - l - h - b0),
            sg1Mono m l h b0 b1 (g1SymTaylorCoeff m P l h ![b0, b1]) deg y p


private theorem sg1LeftAssoc_congr (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    {m : ℤ} {P P' : F1ZSym} (hPP' : f1ZEqOn (g1Tube V rZ rTheta) P P')
    (hLA : sg1LeftAssoc V rZ rTheta m P) : sg1LeftAssoc V rZ rTheta m P' := by
  intro n d Q f hQ hf r qt hqt
  have hU : IsOpen (g1Tube V rZ rTheta) := sg1IsOpen_g1Tube hV rZ rTheta
  have hprod : f1ZEqOn (g1Tube V rZ rTheta) (f1ZProd m n P Q) (f1ZProd m n P' Q) :=
    hF1.2.2.2.2.2.2.2.2.2.2.2.1 (g1Tube V rZ rTheta) hU m n P P' Q Q hPP' (fun _ _ _ => rfl)
  rw [← (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m + n) _ _ f f hprod (fun _ _ _ => rfl) r qt hqt,
    hLA n d Q f hQ hf r qt hqt,
    (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m _ _ _ _ hPP' (fun _ _ _ => rfl) r qt hqt]


private theorem sg1LeftAssoc_comp (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    {m₁ m₂ : ℤ} {P₁ P₂ : F1ZSym}
    (hP₁ : f1ZIsAnalytic m₁ (g1Tube V rZ rTheta) P₁)
    (hP₂ : f1ZIsAnalytic m₂ (g1Tube V rZ rTheta) P₂)
    (hLA₁ : sg1LeftAssoc V rZ rTheta m₁ P₁)
    (hLA₂ : sg1LeftAssoc V rZ rTheta m₂ P₂) :
    sg1LeftAssoc V rZ rTheta (m₁ + m₂) (f1ZProd m₁ m₂ P₁ P₂) := by
  let U := g1Tube V rZ rTheta
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  intro n d Q f hQ hf r qt hqt
  have hAssoc := hF1_7.2.2.1 U m₁ m₂ n P₁ P₂ Q hP₁ hP₂ hQ
  have hPQ : f1ZIsAnalytic (m₂ + n) U (f1ZProd m₂ n P₂ Q) :=
    hF1_6.2.2.2.2.2.2.2.1 U m₂ n P₂ Q hP₂ hQ
  have hQf : g1ModIsAnalytic (n + d) (g1ConeDom V) (g1Act n Q f) :=
    (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).1 n d Q f hQ hf
  have h1 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m₁ + m₂ + n) _ _ f f hAssoc (fun _ _ _ => rfl) r qt hqt
  have hdeg : m₁ + m₂ + n = m₁ + (m₂ + n) := add_assoc m₁ m₂ n
  rw [h1]
  have h2 : g1Act (m₁ + m₂ + n) (f1ZProd m₁ (m₂ + n) P₁ (f1ZProd m₂ n P₂ Q)) f r qt.1 qt.2 =
      g1Act m₁ P₁ (g1Act (m₂ + n) (f1ZProd m₂ n P₂ Q) f) r qt.1 qt.2 := by
    simpa [hdeg] using hLA₁ (m₂ + n) d (f1ZProd m₂ n P₂ Q) f hPQ hf r qt hqt
  rw [h2, (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m₁ P₁ P₁ _ _ (fun _ _ _ => rfl) (hLA₂ n d Q f hQ hf) r qt hqt,
    ← hLA₁ m₂ (n + d) P₂ (g1Act n Q f) hP₂ hQf r qt hqt]


private theorem sg1LeftAssoc_order_shift (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    {m m' : ℤ} (hmm' : m ≤ m') {P : F1ZSym}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hLA : sg1LeftAssoc V rZ rTheta m P) : sg1LeftAssoc V rZ rTheta m' P := by
  let U := g1Tube V rZ rTheta
  have hF1_1b := hF1.2.1
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  intro n d Q f hQ hf r qt hqt
  have hprod_eq : f1ZEqOn U (f1ZProd m' n P Q) (f1ZProd m n P Q) :=
    (hF1_1b U m m' n n P Q hmm' le_rfl hP hQ).1
  have hPQ : f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
    hF1_6.2.2.2.2.2.2.2.1 U m n P Q hP hQ
  have hQf : g1ModIsAnalytic (n + d) (g1ConeDom V) (g1Act n Q f) :=
    (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).1 n d Q f hQ hf
  rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m' + n) _ _ f f hprod_eq (fun _ _ _ => rfl) r qt hqt]
  let k0 : ℕ := (m' - m).toNat
  have hk0 : (m' + n - (m + n)).toNat = k0 := by congr 1; ring
  have hsh1 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.2.2.2 (m + n) (m' + n) d _ f (by linarith) hPQ hf
  have hsh2 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.2.2.2.2 m m' (n + d) P _ hmm' hP hQf
  rw [hk0] at hsh1
  by_cases hr : r < k0
  · rw [hsh1.1 r hr qt hqt, hsh2.1 r hr qt hqt]
  · have hr_eq : r = (r - k0) + k0 := by omega
    rw [hr_eq, hsh1.2 (r - k0) qt hqt, hsh2.2 (r - k0) qt hqt]
    exact hLA n d Q f hQ hf (r - k0) qt hqt


private theorem sg1LeftAssoc_one (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1) :
    sg1LeftAssoc V rZ rTheta 0 f1ZOne := by
  intro n d Q f hQ hf r qt hqt
  have h1 := hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (g1Tube V rZ rTheta) n Q hQ
  have hQf := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).1 n d Q f hQ hf
  rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (0 + n) _ _ f f h1 (fun _ _ _ => rfl) r qt hqt,
    (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.1 (n + d) _ hQf r qt hqt]
  simp only [zero_add]


private theorem sg1LeftAssoc_DzPow (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1) (s : ℤ) :
    sg1LeftAssoc V rZ rTheta s (sg1OpDzPow s) := by
  let U := g1Tube V rZ rTheta
  have hDzA : f1ZIsAnalytic 1 U g1OpDz := by
    have h1 := sg1OpDzPow_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
    have heq : f1ZEqOn U (sg1OpDzPow 1) g1OpDz := fun deg pt _ => by
      simp [sg1OpDzPow, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U 1 _ _ h1 heq
  have hmul : ∀ (a b : ℤ), f1ZEqOn U (f1ZProd a b (sg1OpDzPow a) (sg1OpDzPow b)) (sg1OpDzPow (a + b)) := by
    intro a b deg pt hpt
    by_cases hle : deg ≤ a + b
    · let l := (a + b - deg).toNat
      have hdeg : deg = a + b - (l : ℤ) := by omega
      rw [hdeg]
      have hindep : ∀ i : Fin 3, ∀ q : F1PhasePt, f1DY i (fun x : F1PhasePt => x.2 0 ^ b) q = 0 :=
        fun i q => sg1DirD_of_const_along (sg1DirY i) fun w => by simp [sg1DirY]
      have hp := sg1ZProd_right_indepY hindep a b (sg1OpDzPow a) l pt
      change f1ZProd a b (sg1OpDzPow a) (f1OfDrop b (f1DropQ0 fun x => x.2 0 ^ b)) (a + b - (l : ℤ)) pt.1 pt.2 = _
      rw [hp]
      cases l with
      | zero =>
        simp [sg1OpDzPow, f1OfDrop, f1DropQ0, zpow_add₀ hpt.1]
      | succ l =>
        have h1 : sg1OpDzPow a (a - ((l + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [sg1OpDzPow, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        have h2 : sg1OpDzPow (a + b) (a + b - ((l + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [sg1OpDzPow, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [h1, h2, zero_mul]
    · have hgt : a + b < deg := by omega
      have h1 := (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U a b _ _
        (sg1OpDzPow_analytic hV a) (sg1OpDzPow_analytic hV b)).1 deg hgt pt hpt
      have h2 : sg1OpDzPow (a + b) deg pt.1 pt.2 = 0 := by
        simp only [sg1OpDzPow, f1OfDrop, show ¬ deg ≤ a + b by omega, ↓reduceIte]
      rw [h1, h2]
  induction s using Int.induction_on with
  | zero =>
    have heq : f1ZEqOn U f1ZOne (sg1OpDzPow 0) := fun deg pt _ => by
      simp [f1ZOne, sg1OpDzPow, f1OfDrop, f1DropOne, f1DropQ0]
    exact sg1LeftAssoc_congr hG1a hV hrZ hrTheta hF1 heq (sg1LeftAssoc_one hG1a hV hrZ hrTheta hF1)
  | succ k ih =>
    have hDzLA : sg1LeftAssoc V rZ rTheta 1 (sg1OpDzPow 1) := by
      have heq : f1ZEqOn U g1OpDz (sg1OpDzPow 1) := fun deg pt _ => by
        simp [sg1OpDzPow, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
      exact sg1LeftAssoc_congr hG1a hV hrZ hrTheta hF1 heq
        (fun n d Q f hQ hf => (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.2.1 n d Q f hQ hf)
    have hcomp := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 (sg1OpDzPow_analytic hV 1)
      (sg1OpDzPow_analytic hV (k : ℤ)) hDzLA ih
    have heq := hmul 1 (k : ℤ)
    have hcomm : (1 : ℤ) + (k : ℤ) = (k : ℤ) + 1 := add_comm 1 (k : ℤ)
    rw [hcomm] at hcomp heq
    exact sg1LeftAssoc_congr hG1a hV hrZ hrTheta hF1 heq hcomp
  | pred k ih =>
    have hInvLA : sg1LeftAssoc V rZ rTheta (-1) (sg1OpDzPow (-1)) := by
      have hinv_eq : sg1OpDzPow (-1) = f1OfDrop (-1) (f1DropQ0 fun pt => (pt.2 0)⁻¹) := by
        unfold sg1OpDzPow; congr 2; funext pt; exact zpow_neg_one (pt.2 0)
      intro n d Q f hQ hf
      rw [hinv_eq]
      exact (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.2.2.1 n d Q f hQ hf
    have hcomp := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 (sg1OpDzPow_analytic hV (-1))
      (sg1OpDzPow_analytic hV (-(k : ℤ))) hInvLA ih
    have heq := hmul (-1) (-(k : ℤ))
    have hcomm : (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 := by ring
    rw [hcomm] at hcomp heq
    exact sg1LeftAssoc_congr hG1a hV hrZ hrTheta hF1 heq hcomp


private theorem sg1Mono_analytic_and_leftAssoc (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    (m : ℤ) (l h b0 b1 : ℕ) {a : G1Q → ℂ} (ha : AnalyticOnNhd ℂ a V) :
    f1ZIsAnalytic m (g1Tube V rZ rTheta) (sg1Mono m l h b0 b1 a) ∧
    sg1LeftAssoc V rZ rTheta m (sg1Mono m l h b0 b1 a) := by
  let U := g1Tube V rZ rTheta
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
  -- Build the l = 0 monomial step-by-step via left multiplications!
  have hStepB1 : ∀ k : ℕ, ∃ P : F1ZSym,
      f1ZIsAnalytic (s + (k : ℤ)) U P ∧ sg1LeftAssoc V rZ rTheta (s + (k : ℤ)) P ∧
      f1ZEqOn U P (f1OfDrop (s + (k : ℤ)) (f1DropQ0 fun pt => pt.2 2 ^ k * pt.2 0 ^ s)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨sg1OpDzPow s, by simpa using sg1OpDzPow_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV s,
        by simpa using sg1LeftAssoc_DzPow hG1a hG1b hV hrZ hrTheta hF1 s, fun deg pt _ => by
          simp [sg1OpDzPow, f1OfDrop, f1DropQ0]⟩
    | succ k ih =>
      rcases ih with ⟨Pk, hPkA, hPkLA, hPkeq⟩
      let Qk := f1OfDrop (s + (k : ℤ)) (f1DropQ0 fun pt => pt.2 2 ^ k * pt.2 0 ^ s)
      have hDqA := sg1OpDq_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
      have hDqLA : sg1LeftAssoc V rZ rTheta 1 (g1OpDq 1) :=
        fun n d Q f hQ hf => (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.2.2.2 1 n d Q f hQ hf
      have hord : (1 : ℤ) + (s + (k : ℤ)) = s + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hPA := hF1_6.2.2.2.2.2.2.2.1 U 1 (s + (k : ℤ)) (g1OpDq 1) Pk hDqA hPkA
      have hPLA := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 hDqA hPkA hDqLA hPkLA
      rw [hord] at hPA hPLA
      refine ⟨f1ZProd 1 (s + (k : ℤ)) (g1OpDq 1) Pk, hPA, hPLA, ?_⟩
      intro deg pt hpt
      have h1 := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U (sg1IsOpen_g1Tube hV rZ rTheta) 1 (s + (k : ℤ))
        (g1OpDq 1) (g1OpDq 1) Pk Qk (fun _ _ _ => rfl) hPkeq deg pt hpt
      rw [h1]
      by_cases hle : deg ≤ s + ((k + 1 : ℕ) : ℤ)
      · let r := (s + ((k + 1 : ℕ) : ℤ) - deg).toNat
        have hdeg : deg = 1 + (s + (k : ℤ)) - (r : ℤ) := by omega
        rw [hdeg]
        have hindep : ∀ j : Fin 3, ∀ q : F1PhasePt,
            f1DY j (fun x : F1PhasePt => x.2 2 ^ k * x.2 0 ^ s) q = 0 :=
          fun j q => sg1DirD_of_const_along (sg1DirY j) fun w => by simp [sg1DirY]
        have hp := sg1ZProd_right_indepY hindep 1 (s + (k : ℤ)) (g1OpDq 1) r pt
        change f1ZProd 1 (s + (k : ℤ)) (g1OpDq 1) Qk _ pt.1 pt.2 = _
        rw [hp]
        cases r with
        | zero =>
          simp only [Int.natCast_zero, sub_zero, g1OpDq, f1ZCoordP, f1OfDrop, le_refl,
            ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, hord, Fin.succ_one_eq_two, pow_succ]
          ring
        | succ r =>
          have ha1 : g1OpDq 1 (1 - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          have ha2 : f1OfDrop (s + ((k + 1 : ℕ) : ℤ))
              (f1DropQ0 fun x => x.2 2 ^ (k + 1) * x.2 0 ^ s)
              (1 + (s + (k : ℤ)) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [ha1, ha2, zero_mul]
      · have hgt : 1 + (s + (k : ℤ)) < deg := by omega
        have ha1 := (hF1_6.2.2.2.2.2.2.2.1 U 1 (s + (k : ℤ)) (g1OpDq 1) Qk hDqA
          (hF1_6.2.2.2.2.2.2.2.2.2.1 U (s + (k : ℤ)) Pk Qk hPkA hPkeq)).1 deg hgt pt hpt
        have ha2 : f1OfDrop (s + ((k + 1 : ℕ) : ℤ))
            (f1DropQ0 fun x => x.2 2 ^ (k + 1) * x.2 0 ^ s) deg pt.1 pt.2 = 0 := by
          simp only [f1OfDrop, show ¬ deg ≤ s + ((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte]
        rw [ha1, ha2]
  rcases hStepB1 b1 with ⟨Pb1, hPb1A, hPb1LA, hPb1eq⟩
  have hStepB0 : ∀ k : ℕ, ∃ P : F1ZSym,
      f1ZIsAnalytic (s + (b1 : ℤ) + (k : ℤ)) U P ∧
      sg1LeftAssoc V rZ rTheta (s + (b1 : ℤ) + (k : ℤ)) P ∧
      f1ZEqOn U P (f1OfDrop (s + (b1 : ℤ) + (k : ℤ))
        (f1DropQ0 fun pt => pt.2 1 ^ k * pt.2 2 ^ b1 * pt.2 0 ^ s)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Pb1, by simpa using hPb1A, by simpa using hPb1LA, fun deg pt hpt => by
        simpa [one_mul] using hPb1eq deg pt hpt⟩
    | succ k ih =>
      rcases ih with ⟨Pk, hPkA, hPkLA, hPkeq⟩
      let Qk := f1OfDrop (s + (b1 : ℤ) + (k : ℤ))
        (f1DropQ0 fun pt => pt.2 1 ^ k * pt.2 2 ^ b1 * pt.2 0 ^ s)
      have hDqA := sg1OpDq_analytic_tube hG1a (V := V) (rZ := rZ) (rTheta := rTheta) hV 0
      have hDqLA : sg1LeftAssoc V rZ rTheta 1 (g1OpDq 0) :=
        fun n d Q f hQ hf => (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.2.2.2 0 n d Q f hQ hf
      have hord : (1 : ℤ) + (s + (b1 : ℤ) + (k : ℤ)) = s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hPA := hF1_6.2.2.2.2.2.2.2.1 U 1 _ (g1OpDq 0) Pk hDqA hPkA
      have hPLA := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 hDqA hPkA hDqLA hPkLA
      rw [hord] at hPA hPLA
      refine ⟨f1ZProd 1 (s + (b1 : ℤ) + (k : ℤ)) (g1OpDq 0) Pk, hPA, hPLA, ?_⟩
      intro deg pt hpt
      have h1 := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U (sg1IsOpen_g1Tube hV rZ rTheta) 1 (s + (b1 : ℤ) + (k : ℤ))
        (g1OpDq 0) (g1OpDq 0) Pk Qk (fun _ _ _ => rfl) hPkeq deg pt hpt
      rw [h1]
      by_cases hle : deg ≤ s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ)
      · let r := (s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ) - deg).toNat
        have hdeg : deg = 1 + (s + (b1 : ℤ) + (k : ℤ)) - (r : ℤ) := by omega
        rw [hdeg]
        have hindep : ∀ j : Fin 3, ∀ q : F1PhasePt,
            f1DY j (fun x : F1PhasePt => x.2 1 ^ k * x.2 2 ^ b1 * x.2 0 ^ s) q = 0 :=
          fun j q => sg1DirD_of_const_along (sg1DirY j) fun w => by simp [sg1DirY]
        have hp := sg1ZProd_right_indepY hindep 1 (s + (b1 : ℤ) + (k : ℤ)) (g1OpDq 0) r pt
        change f1ZProd 1 _ (g1OpDq 0) Qk _ pt.1 pt.2 = _
        rw [hp]
        cases r with
        | zero =>
          simp only [Int.natCast_zero, sub_zero, g1OpDq, f1ZCoordP, f1OfDrop, le_refl,
            ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0, hord, Fin.succ_zero_eq_one, pow_succ]
          ring
        | succ r =>
          have ha1 : g1OpDq 0 (1 - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          have ha2 : f1OfDrop (s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ))
              (f1DropQ0 fun x => x.2 1 ^ (k + 1) * x.2 2 ^ b1 * x.2 0 ^ s)
              (1 + (s + (b1 : ℤ) + (k : ℤ)) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [ha1, ha2, zero_mul]
      · have hgt : 1 + (s + (b1 : ℤ) + (k : ℤ)) < deg := by omega
        have ha1 := (hF1_6.2.2.2.2.2.2.2.1 U 1 (s + (b1 : ℤ) + (k : ℤ)) (g1OpDq 0) Qk hDqA
          (hF1_6.2.2.2.2.2.2.2.2.2.1 U (s + (b1 : ℤ) + (k : ℤ)) Pk Qk hPkA hPkeq)).1 deg hgt pt hpt
        have ha2 : f1OfDrop (s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ))
            (f1DropQ0 fun x => x.2 1 ^ (k + 1) * x.2 2 ^ b1 * x.2 0 ^ s) deg pt.1 pt.2 = 0 := by
          simp only [f1OfDrop, show ¬ deg ≤ s + (b1 : ℤ) + ((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte]
        rw [ha1, ha2]
  rcases hStepB0 b0 with ⟨Pb0, hPb0A, hPb0LA, hPb0eq⟩
  have hml : s + (b1 : ℤ) + (b0 : ℤ) = m - (l : ℤ) := by simp only [s]; push_cast; ring
  rw [hml] at hPb0A hPb0LA hPb0eq
  have hStepZ : ∀ k : ℕ, ∃ P : F1ZSym,
      f1ZIsAnalytic (m - (l : ℤ)) U P ∧ sg1LeftAssoc V rZ rTheta (m - (l : ℤ)) P ∧
      f1ZEqOn U P (f1OfDrop (m - (l : ℤ))
        (f1DropQ0 fun pt => pt.1 0 ^ k * pt.2 1 ^ b0 * pt.2 2 ^ b1 * pt.2 0 ^ s)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Pb0, hPb0A, hPb0LA, fun deg pt hpt => by simpa [one_mul] using hPb0eq deg pt hpt⟩
    | succ k ih =>
      rcases ih with ⟨Pk, hPkA, hPkLA, hPkeq⟩
      have hZA := sg1OpZ_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV
      have hZLA : sg1LeftAssoc V rZ rTheta 0 g1OpZ :=
        fun n d Q f hQ hf => (hG1b.1 V rZ rTheta hV hrZ hrTheta).2.1 n d Q f hQ hf
      have hPA := hF1_6.2.2.2.2.2.2.2.1 U 0 (m - (l : ℤ)) g1OpZ Pk hZA hPkA
      have hPLA := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 hZA hPkA hZLA hPkLA
      rw [zero_add] at hPA hPLA
      refine ⟨f1ZProd 0 (m - (l : ℤ)) g1OpZ Pk, hPA, hPLA, ?_⟩
      intro deg pt hpt
      by_cases hle : deg ≤ m - (l : ℤ)
      · let r := (m - (l : ℤ) - deg).toNat
        have hdeg : deg = m - (l : ℤ) - (r : ℤ) := by omega
        rw [hdeg]
        have hp := sg1ZProd_left_indepP (fun j q => sg1DP_coordY j 0 q) (m - (l : ℤ)) Pk r pt
        change f1ZProd 0 (m - (l : ℤ)) (f1OfDrop 0 (f1DropQ0 fun q => q.1 0)) Pk (m - (l : ℤ) - (r : ℤ)) pt.1 pt.2 = _
        rw [hp, hPkeq (m - (l : ℤ) - (r : ℤ)) pt hpt]
        cases r with
        | zero =>
          simp only [Int.natCast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
            Int.toNat_zero, f1DropQ0, pow_succ]
          ring
        | succ r =>
          have hz1 : f1OfDrop (m - (l : ℤ))
              (f1DropQ0 fun x => x.1 0 ^ k * x.2 1 ^ b0 * x.2 2 ^ b1 * x.2 0 ^ s)
              (m - (l : ℤ) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [f1OfDrop, f1DropQ0]; split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          have hz2 : f1OfDrop (m - (l : ℤ))
              (f1DropQ0 fun x => x.1 0 ^ (k + 1) * x.2 1 ^ b0 * x.2 2 ^ b1 * x.2 0 ^ s)
              (m - (l : ℤ) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
            simp only [f1OfDrop, f1DropQ0]; split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [hz1, hz2, mul_zero]
      · have hgt : m - (l : ℤ) < deg := by omega
        have ha1 := hPA.1 deg hgt pt hpt
        have ha2 : f1OfDrop (m - (l : ℤ))
            (f1DropQ0 fun x => x.1 0 ^ (k + 1) * x.2 1 ^ b0 * x.2 2 ^ b1 * x.2 0 ^ s) deg pt.1 pt.2 = 0 := by
          simp only [f1OfDrop, show ¬ deg ≤ m - (l : ℤ) by omega, ↓reduceIte]
        rw [ha1, ha2]
  rcases hStepZ h with ⟨Pz, hPzA, hPzLA, hPzeq⟩
  -- Multiply on left by sg1OpQFn a
  have haA := sg1OpQFn_analytic (rZ := rZ) (rTheta := rTheta) hV ha
  have haLA : sg1LeftAssoc V rZ rTheta 0 (sg1OpQFn a) :=
    fun n d Q f hQ hf => (hG1b.1 V rZ rTheta hV hrZ hrTheta).1 a ha n d Q f hQ hf
  have hFinalA := hF1_6.2.2.2.2.2.2.2.1 U 0 (m - (l : ℤ)) (sg1OpQFn a) Pz haA hPzA
  have hFinalLA := sg1LeftAssoc_comp hG1a hV hrZ hrTheta hF1 haA hPzA haLA hPzLA
  rw [zero_add] at hFinalA hFinalLA
  have hFinalEq : f1ZEqOn U (f1ZProd 0 (m - (l : ℤ)) (sg1OpQFn a) Pz) (sg1Mono m l h b0 b1 a) := by
    intro deg pt hpt
    have hindep : ∀ j : Fin 3, ∀ q : F1PhasePt,
        f1DP j (fun x : F1PhasePt => a ![x.1 1, x.1 2]) q = 0 :=
      fun j q => sg1DirD_of_const_along (sg1DirP j) fun w => by simp [sg1DirP]
    by_cases hle : deg ≤ m - (l : ℤ)
    · let r := (m - (l : ℤ) - deg).toNat
      have hdeg : deg = m - (l : ℤ) - (r : ℤ) := by omega
      rw [hdeg]
      have hp := sg1ZProd_left_indepP hindep (m - (l : ℤ)) Pz r pt
      change f1ZProd 0 (m - (l : ℤ)) (f1OfDrop 0 (f1DropQ0 fun x => a ![x.1 1, x.1 2])) Pz (m - (l : ℤ) - (r : ℤ)) pt.1 pt.2 = _
      rw [hp, hPzeq (m - (l : ℤ) - (r : ℤ)) pt hpt]
      cases r with
      | zero =>
        simp only [Int.natCast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
          Int.toNat_zero, f1DropQ0, sg1Mono]
        have hlem : m - (l : ℤ) ≤ m := by omega
        have htom : (m - (m - (l : ℤ))).toNat = l := by omega
        simp only [hlem, ↓reduceIte, htom, s]
        ring
      | succ r =>
        have hz1 : f1OfDrop (m - (l : ℤ))
            (f1DropQ0 fun x => x.1 0 ^ h * x.2 1 ^ b0 * x.2 2 ^ b1 * x.2 0 ^ s)
            (m - (l : ℤ) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [f1OfDrop, f1DropQ0]; split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        have hz2 : sg1Mono m l h b0 b1 a (m - (l : ℤ) - ((r + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [sg1Mono, f1OfDrop]; split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [hz1, hz2, mul_zero]
    · have hgt : m - (l : ℤ) < deg := by omega
      have ha1 := hFinalA.1 deg hgt pt hpt
      have ha2 : sg1Mono m l h b0 b1 a deg pt.1 pt.2 = 0 := by
        simp only [sg1Mono, f1OfDrop]; split_ifs with h1' h2'
        · omega
        · rfl
        · rfl
      rw [ha1, ha2]
  have hMonoA_ml : f1ZIsAnalytic (m - (l : ℤ)) U (sg1Mono m l h b0 b1 a) :=
    hF1_6.2.2.2.2.2.2.2.2.2.1 U (m - (l : ℤ)) _ _ hFinalA hFinalEq
  have hMonoLA_ml : sg1LeftAssoc V rZ rTheta (m - (l : ℤ)) (sg1Mono m l h b0 b1 a) :=
    sg1LeftAssoc_congr hG1a hV hrZ hrTheta hF1 hFinalEq hFinalLA
  have hle : m - (l : ℤ) ≤ m := by omega
  exact ⟨hF1_6.2.2.1 U (m - (l : ℤ)) m hle _ hMonoA_ml,
    sg1LeftAssoc_order_shift hG1a hV hrZ hrTheta hF1 hle hMonoA_ml hMonoLA_ml⟩


private theorem sg1Trunc_analytic_and_leftAssoc (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    {m : ℤ} (K : ℕ) {P : F1ZSym} (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P) :
    f1ZIsAnalytic m (g1Tube V rZ rTheta) (sg1Trunc m K P) ∧
    sg1LeftAssoc V rZ rTheta m (sg1Trunc m K P) := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hUc : f1IsConic U := sg1IsConic_g1Tube V rZ rTheta
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hSumLA : ∀ {ι : Type} (s : Finset ι) (F : ι → F1ZSym),
      (∀ x ∈ s, f1ZIsAnalytic m U (F x) ∧ sg1LeftAssoc V rZ rTheta m (F x)) →
      f1ZIsAnalytic m U (fun deg y p => ∑ x ∈ s, F x deg y p) ∧
      sg1LeftAssoc V rZ rTheta m (fun deg y p => ∑ x ∈ s, F x deg y p) := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · have hzeq : (fun deg y p => ∑ x ∈ (∅ : Finset ι), F x deg y p) = f1ZZero := by ext; simp [f1ZZero]
        rw [hzeq]; exact hF1_6.1 U hU hUc m
      · intro n d Q f hQ hf r qt hqt
        have h0 : f1ZEqOn U (fun _ _ _ => (0 : ℂ)) f1ZZero := fun _ _ _ => rfl
        have hprod0 : f1ZEqOn U (f1ZProd m n (fun _ _ _ => 0) Q) f1ZZero := by
          have := hF1_7.2.2.2.2.2.2.2.1 m n U hU (0 : ℂ) f1ZZero Q (fun r' => (hF1_6.1 U hU hUc m).2.2.2.1 r' |>.1)
          intro deg pt hpt
          have hsm : f1ZEqOn U (f1ZSmul 0 f1ZZero) (fun _ _ _ => 0) := fun _ _ _ => by simp [f1ZSmul, f1ZZero]
          have hc := hF1_7.1 U hU m n _ _ Q Q hsm (fun _ _ _ => rfl) deg pt hpt
          rw [← hc, this deg pt hpt]; simp [f1ZSmul, f1ZZero]
        have hActZero : ∀ (k : ℤ) (g : G1ModForm), g1ModEqOn (g1ConeDom V) (g1Act k f1ZZero g) g1ModZero := by
          intro k g r' qt' _
          unfold g1Act g1SymTaylorCoeff f1ZZero g1ModZero
          dsimp only
          refine Finset.sum_eq_zero fun r0 _ => Finset.sum_eq_zero fun l _ =>
            Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
          have h1 : (f1DP 2)^[r' - r0 - l - h - b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun x => by change (sg1DirD (sg1DirP 2))^[r' - r0 - l - h - b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun x => by change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          change (_ * ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[r' - r0 - l - h - b0] (fun _ => 0)))) _) * _ = 0
          rw [h1, h2]
          change (_ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _) * _ = 0
          rw [sg1DirD_iter_const]; simp
        simp only [Finset.sum_empty]
        rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m + n) _ _ f f hprod0 (fun _ _ _ => rfl) r qt hqt,
          hActZero (m + n) f r qt hqt,
          (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m _ _ _ _ h0 (fun _ _ _ => rfl) r qt hqt,
          hActZero m (g1Act n Q f) r qt hqt]
    | insert a s ha ih =>
      have hFa := hF a (Finset.mem_insert_self a s)
      have hFs := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
      have heq : (fun deg y p => ∑ x ∈ insert a s, F x deg y p) =
          f1ZAdd (F a) (fun deg y p => ∑ x ∈ s, F x deg y p) :=
        funext fun deg => funext fun y => funext fun p => Finset.sum_insert ha
      rw [heq]
      refine ⟨hF1_6.2.2.2.1 U m _ _ hFa.1 hFs.1, fun n d Q f hQ hf r qt hqt => ?_⟩
      have hdist := hF1_7.2.2.2.2.2.1 m n U hU (F a) _ Q
        (fun r' => (hFa.1.2.2.2.1 r').1) (fun r' => (hFs.1.2.2.2.1 r').1)
      have hPA := hF1_6.2.2.2.2.2.2.2.1 U m n (F a) Q hFa.1 hQ
      have hPB := hF1_6.2.2.2.2.2.2.2.1 U m n _ Q hFs.1 hQ
      have hQf := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).1 n d Q f hQ hf
      rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m + n) _ _ f f hdist (fun _ _ _ => rfl) r qt hqt,
        (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 (m + n) d _ _ f hPA hPB hf r qt hqt,
        (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 m (n + d) _ _ _ hFa.1 hFs.1 hQf r qt hqt]
      unfold g1ModAdd
      rw [hFa.2 n d Q f hQ hf r qt hqt, hFs.2 n d Q f hQ hf r qt hqt]
  unfold sg1Trunc
  refine hSumLA (Finset.range (K + 1)) _ fun l _ =>
    hSumLA (Finset.range (K + 1 - l)) _ fun h _ =>
    hSumLA (Finset.range (K + 1 - l - h)) _ fun b0 _ =>
    hSumLA (Finset.range (K + 1 - l - h - b0)) _ fun b1 _ => ?_
  exact sg1Mono_analytic_and_leftAssoc hG1a hG1b hV hrZ hrTheta hF1 m l h b0 b1
    (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h ![b0, b1])

/-- Helper: `(sg1DirD v)^[k] (fun x => (L x)^n) x₀ = if k = n then n! else 0` when `L x₀ = 0`, `L v = 1`. -/


private theorem sg1IterD_linear_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (L : E →L[ℂ] ℂ) (hLv : L v = 1) (k n : ℕ) {x₀ : E} (hx₀ : L x₀ = 0) :
    (sg1DirD v)^[k] (fun x : E => (L x) ^ n) x₀ = if k = n then (n.factorial : ℂ) else 0 := by
  have hana : AnalyticOnNhd ℂ (fun x : E => (L x) ^ n) Set.univ := fun x _ => (L.analyticAt x).pow n
  rw [sg1DirD_iter_eq_iteratedDeriv v k isOpen_univ hana x₀ (Set.mem_univ x₀)]
  have heq : (fun z : ℂ => (L (x₀ + z • v)) ^ n) = fun z : ℂ => z ^ n := by
    ext z; simp [map_add, map_smul, hx₀, hLv]
  rw [heq, sg1IteratedDeriv_pow_zero]

/-- Exact Taylor coefficient match for `sg1Trunc m K P` up to weight `K`. -/


private theorem sg1Trunc_taylor_eq {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m : ℤ} (K : ℕ) {P : F1ZSym} (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    {l h b0 b1 : ℕ} (hw : l + h + b0 + b1 ≤ K) {q : G1Q} (hq : q ∈ V) :
    g1SymTaylorCoeff m (sg1Trunc m K P) l h ![b0, b1] q =
      g1SymTaylorCoeff m P l h ![b0, b1] q := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
  -- Taylor coefficient of a single monomial sg1Mono m l' h' b0' b1' a
  have hmono_coeff : ∀ (l' h' b0' b1' : ℕ) (a : G1Q → ℂ), AnalyticOnNhd ℂ a V →
      g1SymTaylorCoeff m (sg1Mono m l' h' b0' b1' a) l h ![b0, b1] q =
        if l' = l ∧ h' = h ∧ b0' = b0 ∧ b1' = b1 then a q else 0 := by
    intro l' h' b0' b1' a ha
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    by_cases hll : l' = l
    · subst l'
      let s' : ℤ := m - (l : ℤ) - ((b0' + b1' : ℕ) : ℤ)
      have hpiece : f1ZPiece (sg1Mono m l h' b0' b1' a) (m - (l : ℤ)) =
          fun x : F1PhasePt =>
            (a ![x.1 1, x.1 2] * (x.2 0) ^ s') * ((x.1 0) ^ h' * ((x.2 1) ^ b0' * (x.2 2) ^ b1')) := by
        ext x
        have hle : m - (l : ℤ) ≤ m := by omega
        have hto : (m - (m - (l : ℤ))).toNat = l := by omega
        simp only [f1ZPiece, sg1Mono, f1OfDrop, hle, ↓reduceIte, hto, s']
        ring
      rw [hpiece]
      have hA0 : AnalyticOnNhd ℂ (fun x : F1PhasePt => a ![x.1 1, x.1 2] * x.2 0 ^ s') U := by
        have h1 := (sg1OpQFn_analytic (rZ := rZ) (rTheta := rTheta) hV ha).2.2.2.1 0 |>.1
        have h1eq : f1Piece (f1ToDrop 0 (sg1OpQFn a)) 0 = fun x : F1PhasePt => a ![x.1 1, x.1 2] := by
          ext x; simp [f1Piece, f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0]
        rw [h1eq] at h1
        exact fun x hx => (h1 x hx).mul
          (sg1P0_zpow_analyticAt _ hx.1)
      have hAz : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.1 0 ^ h') U := fun x _ =>
        (sg1ProjY_analyticAt 0 x).pow h'
      have hAp1 : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 1 ^ b0') U := fun x _ =>
        (sg1ProjP_analyticAt 1 x).pow b0'
      have hAp2 : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 2 ^ b1') U := fun x _ =>
        (sg1ProjP_analyticAt 2 x).pow b1'
      -- Pull factors that don't depend on each derivative direction outside!
      have hc2 : ∀ x ∈ U, sg1DirD (sg1DirP 2)
          (fun y : F1PhasePt => (a ![y.1 1, y.1 2] * y.2 0 ^ s') * (y.1 0 ^ h' * y.2 1 ^ b0')) x = 0 :=
        fun x _ => sg1DirD_of_const_along (sg1DirP 2) fun w => by simp [sg1DirP]
      have hpull2 : Set.EqOn ((sg1DirD (sg1DirP 2))^[b1] (fun x : F1PhasePt =>
          (a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * (x.2 1 ^ b0' * x.2 2 ^ b1'))))
          (fun x : F1PhasePt =>
            ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * x.2 1 ^ b0')) *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) U := by
        have hre : (fun x : F1PhasePt => (a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * (x.2 1 ^ b0' * x.2 2 ^ b1'))) =
            fun x => ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * x.2 1 ^ b0')) * (x.2 2 ^ b1') :=
          funext fun x => by ring
        rw [hre]
        exact sg1DirD_iter_mul_const_dir (sg1DirP 2) b1 hU
          (fun x hx => (hA0 x hx).mul ((hAz x hx).mul (hAp1 x hx))) hAp2 hc2
      have hC2_const : ∀ x ∈ U, sg1DirD (sg1DirP 1)
          (fun y : F1PhasePt => (a ![y.1 1, y.1 2] * y.2 0 ^ s') * y.1 0 ^ h' *
            ((sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1')) y) x = 0 := by
        intro x _
        refine sg1DirD_of_const_along (sg1DirP 1) fun w => ?_
        have h2eq : (sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1') (x + w • sg1DirP 1) =
            (sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1') x := by
          have ha2 : AnalyticOnNhd ℂ (fun z : F1PhasePt => z.2 2 ^ b1') Set.univ := fun z _ =>
            (sg1ProjP_analyticAt 2 z).pow b1'
          rw [sg1DirD_iter_eq_iteratedDeriv (sg1DirP 2) b1 isOpen_univ ha2 _ (Set.mem_univ _),
            sg1DirD_iter_eq_iteratedDeriv (sg1DirP 2) b1 isOpen_univ ha2 _ (Set.mem_univ _)]
          congr 1; ext u; simp [sg1DirP]
        rw [h2eq]; simp [sg1DirP]
      have hpull1 : Set.EqOn ((sg1DirD (sg1DirP 1))^[b0] (fun x : F1PhasePt =>
          ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * x.2 1 ^ b0')) *
            ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x))
          (fun x : F1PhasePt =>
            ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * x.1 0 ^ h' *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) *
            ((sg1DirD (sg1DirP 1))^[b0] (fun y : F1PhasePt => y.2 1 ^ b0')) x) U := by
        have hre : (fun x : F1PhasePt =>
            ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * (x.1 0 ^ h' * x.2 1 ^ b0')) *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) =
            fun x => ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * x.1 0 ^ h' *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) * (x.2 1 ^ b0') :=
          funext fun x => by ring
        rw [hre]
        exact sg1DirD_iter_mul_const_dir (sg1DirP 1) b0 hU
          (fun x hx => ((hA0 x hx).mul (hAz x hx)).mul
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hAp2 x hx)) hAp1 hC2_const
      have hC0_const : ∀ x ∈ U, sg1DirD (sg1DirY 0)
          (fun y : F1PhasePt => (a ![y.1 1, y.1 2] * y.2 0 ^ s') *
            ((sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1')) y *
            ((sg1DirD (sg1DirP 1))^[b0] (fun z : F1PhasePt => z.2 1 ^ b0')) y) x = 0 := by
        intro x _
        refine sg1DirD_of_const_along (sg1DirY 0) fun w => ?_
        have h2eq : (sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1') (x + w • sg1DirY 0) =
            (sg1DirD (sg1DirP 2))^[b1] (fun z : F1PhasePt => z.2 2 ^ b1') x := by
          have ha2 : AnalyticOnNhd ℂ (fun z : F1PhasePt => z.2 2 ^ b1') Set.univ := fun z _ =>
            (sg1ProjP_analyticAt 2 z).pow b1'
          rw [sg1DirD_iter_eq_iteratedDeriv (sg1DirP 2) b1 isOpen_univ ha2 _ (Set.mem_univ _),
            sg1DirD_iter_eq_iteratedDeriv (sg1DirP 2) b1 isOpen_univ ha2 _ (Set.mem_univ _)]
          congr 1; ext u; simp [sg1DirY, sg1DirP]
        have h1eq : (sg1DirD (sg1DirP 1))^[b0] (fun z : F1PhasePt => z.2 1 ^ b0') (x + w • sg1DirY 0) =
            (sg1DirD (sg1DirP 1))^[b0] (fun z : F1PhasePt => z.2 1 ^ b0') x := by
          have ha1 : AnalyticOnNhd ℂ (fun z : F1PhasePt => z.2 1 ^ b0') Set.univ := fun z _ =>
            (sg1ProjP_analyticAt 1 z).pow b0'
          rw [sg1DirD_iter_eq_iteratedDeriv (sg1DirP 1) b0 isOpen_univ ha1 _ (Set.mem_univ _),
            sg1DirD_iter_eq_iteratedDeriv (sg1DirP 1) b0 isOpen_univ ha1 _ (Set.mem_univ _)]
          congr 1; ext u; simp [sg1DirY, sg1DirP]
        rw [h1eq, h2eq]; simp [sg1DirY]
      have hpull0 : Set.EqOn ((sg1DirD (sg1DirY 0))^[h] (fun x : F1PhasePt =>
          ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * x.1 0 ^ h' *
            ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) *
          ((sg1DirD (sg1DirP 1))^[b0] (fun y : F1PhasePt => y.2 1 ^ b0')) x))
          (fun x : F1PhasePt =>
            ((a ![x.1 1, x.1 2] * x.2 0 ^ s') *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x *
              ((sg1DirD (sg1DirP 1))^[b0] (fun y : F1PhasePt => y.2 1 ^ b0')) x) *
            ((sg1DirD (sg1DirY 0))^[h] (fun y : F1PhasePt => y.1 0 ^ h')) x) U := by
        have hre : (fun x : F1PhasePt =>
            ((a ![x.1 1, x.1 2] * x.2 0 ^ s') * x.1 0 ^ h' *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x) *
            ((sg1DirD (sg1DirP 1))^[b0] (fun y : F1PhasePt => y.2 1 ^ b0')) x) =
            fun x => ((a ![x.1 1, x.1 2] * x.2 0 ^ s') *
              ((sg1DirD (sg1DirP 2))^[b1] (fun y : F1PhasePt => y.2 2 ^ b1')) x *
              ((sg1DirD (sg1DirP 1))^[b0] (fun y : F1PhasePt => y.2 1 ^ b0')) x) * (x.1 0 ^ h') :=
          funext fun x => by ring
        rw [hre]
        exact sg1DirD_iter_mul_const_dir (sg1DirY 0) h hU
          (fun x hx => ((hA0 x hx).mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hAp2 x hx)).mul
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hAp1 x hx)) hAz hC0_const
      rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hpull2) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU hpull1 hmem, hpull0 hmem]
      -- Evaluate each of the 3 1D power derivatives at (![0, q 0, q 1], ![1, 0, 0])!
      have hv0 := sg1IterD_linear_pow (sg1DirY 0) (sg1CoordYCLM 0)
        (by simp [sg1CoordYCLM, sg1DirY]) h h' (x₀ := (![0, q 0, q 1], ![1, 0, 0])) (by simp [sg1CoordYCLM])
      have hv1 := sg1IterD_linear_pow (sg1DirP 1) (sg1CoordPCLM 1)
        (by simp [sg1CoordPCLM, sg1DirP]) b0 b0' (x₀ := (![0, q 0, q 1], ![1, 0, 0])) (by simp [sg1CoordPCLM])
      have hv2 := sg1IterD_linear_pow (sg1DirP 2) (sg1CoordPCLM 2)
        (by simp [sg1CoordPCLM, sg1DirP]) b1 b1' (x₀ := (![0, q 0, q 1], ![1, 0, 0])) (by simp [sg1CoordPCLM])
      change (sg1DirD (sg1DirY 0))^[h] (fun x : F1PhasePt => x.1 0 ^ h') (![0, q 0, q 1], ![1, 0, 0]) = _ at hv0
      change (sg1DirD (sg1DirP 1))^[b0] (fun x : F1PhasePt => x.2 1 ^ b0') (![0, q 0, q 1], ![1, 0, 0]) = _ at hv1
      change (sg1DirD (sg1DirP 2))^[b1] (fun x : F1PhasePt => x.2 2 ^ b1') (![0, q 0, q 1], ![1, 0, 0]) = _ at hv2
      change _ * ((a ![q 0, q 1] * (1 : ℂ) ^ s') * _ * _ * _) = _
      rw [hv0, hv1, hv2]
      have hqq : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      rw [hqq, one_zpow, mul_one]
      by_cases hh : h' = h <;> by_cases hb0 : b0' = b0 <;> by_cases hb1 : b1' = b1
      · subst h'; subst b0'; subst b1'
        simp only [↓reduceIte, and_self]
        have hne : ((h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b0)))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b1))
        calc ((h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ))⁻¹ *
                (a q * (b1.factorial : ℂ) * (b0.factorial : ℂ) * (h.factorial : ℂ))
            = (((h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ))⁻¹ *
                ((h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ))) * a q := by ring
          _ = 1 * a q := by rw [inv_mul_cancel₀ hne]
          _ = a q := one_mul _
      · simp [hh, hb0, hb1, Ne.symm hb1]
      · simp [hh, hb0, hb1, Ne.symm hb0]
      · simp [hh, hb0, hb1, Ne.symm hb0]
      · simp [hh, hb0, hb1, Ne.symm hh]
      · simp [hh, hb0, hb1, Ne.symm hh]
      · simp [hh, hb0, hb1, Ne.symm hh]
      · simp [hh, hb0, hb1, Ne.symm hh]
    · have hp : f1ZPiece (sg1Mono m l' h' b0' b1' a) (m - (l : ℤ)) = fun _ => (0 : ℂ) := by
        ext x; simp only [f1ZPiece, sg1Mono, f1OfDrop]
        split_ifs with h1' h2'
        · omega
        · rfl
        · rfl
      rw [hp]
      have h1 : (sg1DirD (sg1DirP 2))^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
        funext fun x => by rw [sg1DirD_iter_const]; simp
      have h2 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
        funext fun x => by rw [sg1DirD_iter_const]; simp
      rw [h1, h2]
      simp only [hll, false_and, ↓reduceIte]
      rw [sg1DirD_iter_const]; simp
  -- Distribute g1SymTaylorCoeff over the 4 finite sums of sg1Trunc
  have hsum_coeff : ∀ {ι : Type} (s : Finset ι) (F : ι → F1ZSym),
      (∀ x ∈ s, AnalyticOnNhd ℂ (f1ZPiece (F x) (m - (l : ℤ))) U) →
      g1SymTaylorCoeff m (fun deg y p => ∑ x ∈ s, F x deg y p) l h ![b0, b1] q =
        ∑ x ∈ s, g1SymTaylorCoeff m (F x) l h ![b0, b1] q := by
    intro ι s F hF
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    rw [← Finset.mul_sum]
    congr 1
    have h1 := sg1DirD_iter_finset_sum s (sg1DirP 2) b1 hU (fun x => f1ZPiece (F x) (m - (l : ℤ))) hF
    have h2 := sg1DirD_iter_finset_sum s (sg1DirP 1) b0 hU
      (fun x => (sg1DirD (sg1DirP 2))^[b1] (f1ZPiece (F x) (m - (l : ℤ))))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx))
    have h3 := sg1DirD_iter_finset_sum s (sg1DirY 0) h hU
      (fun x => (sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece (F x) (m - (l : ℤ)))))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx)))
    change ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
      (fun pt => ∑ x ∈ s, f1ZPiece (F x) (m - (l : ℤ)) pt)))) _ = _
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem]
  have hMonoPieceA : ∀ l' h' b0' b1',
      AnalyticOnNhd ℂ (f1ZPiece (sg1Mono m l' h' b0' b1'
        (g1SymTaylorCoeff m P l' h' ![b0', b1'])) (m - (l : ℤ))) U := by
    intro l' h' b0' b1'
    by_cases hll : l' = l
    · subst l'
      have heq : f1ZPiece (sg1Mono m l h' b0' b1' (g1SymTaylorCoeff m P l h' ![b0', b1'])) (m - (l : ℤ)) =
          fun x : F1PhasePt =>
            g1SymTaylorCoeff m P l h' ![b0', b1'] ![x.1 1, x.1 2] *
              (x.1 0) ^ h' * (x.2 1) ^ b0' * (x.2 2) ^ b1' *
              (x.2 0) ^ (m - (l : ℤ) - ((b0' + b1' : ℕ) : ℤ)) := by
        ext x
        have hle : m - (l : ℤ) ≤ m := by omega
        simp [f1ZPiece, sg1Mono, f1OfDrop, hle]
      rw [heq]
      have haA := (sg1OpQFn_analytic (rZ := rZ) (rTheta := rTheta) hV
        (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h' ![b0', b1'])).2.2.2.1 0 |>.1
      have haEq : f1Piece (f1ToDrop 0 (sg1OpQFn (g1SymTaylorCoeff m P l h' ![b0', b1']))) 0 =
          fun x : F1PhasePt => g1SymTaylorCoeff m P l h' ![b0', b1'] ![x.1 1, x.1 2] := by
        ext x; simp [f1Piece, f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0]
      rw [haEq] at haA
      exact fun x hx => ((((haA x hx).mul
        ((sg1ProjY_analyticAt 0 x).pow h')).mul
        ((sg1ProjP_analyticAt 1 x).pow b0')).mul
        ((sg1ProjP_analyticAt 2 x).pow b1')).mul
        (sg1P0_zpow_analyticAt _ hx.1)
    · have heq : f1ZPiece (sg1Mono m l' h' b0' b1'
          (g1SymTaylorCoeff m P l' h' ![b0', b1'])) (m - (l : ℤ)) = fun _ => 0 := by
        ext x; simp only [f1ZPiece, sg1Mono, f1OfDrop]; split_ifs with h1' h2'
        · omega
        · rfl
        · rfl
      rw [heq]; exact fun _ _ => analyticAt_const
  unfold sg1Trunc
  rw [hsum_coeff (Finset.range (K + 1))
    (fun l' deg y p => ∑ h' ∈ Finset.range (K + 1 - l'), ∑ b0' ∈ Finset.range (K + 1 - l' - h'),
      ∑ b1' ∈ Finset.range (K + 1 - l' - h' - b0'),
        sg1Mono m l' h' b0' b1' (g1SymTaylorCoeff m P l' h' ![b0', b1']) deg y p)
    (fun l' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l')) fun h' _ =>
      Finset.analyticAt_fun_sum (Finset.range (K + 1 - l' - h')) fun b0' _ =>
        Finset.analyticAt_fun_sum (Finset.range (K + 1 - l' - h' - b0')) fun b1' _ =>
          hMonoPieceA l' h' b0' b1' x hx)]
  rw [Finset.sum_eq_single l]
  · rw [hsum_coeff (Finset.range (K + 1 - l))
      (fun h' deg y p => ∑ b0' ∈ Finset.range (K + 1 - l - h'),
        ∑ b1' ∈ Finset.range (K + 1 - l - h' - b0'),
          sg1Mono m l h' b0' b1' (g1SymTaylorCoeff m P l h' ![b0', b1']) deg y p)
      (fun h' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l - h')) fun b0' _ =>
        Finset.analyticAt_fun_sum (Finset.range (K + 1 - l - h' - b0')) fun b1' _ =>
          hMonoPieceA l h' b0' b1' x hx)]
    rw [Finset.sum_eq_single h]
    · rw [hsum_coeff (Finset.range (K + 1 - l - h))
        (fun b0' deg y p => ∑ b1' ∈ Finset.range (K + 1 - l - h - b0'),
          sg1Mono m l h b0' b1' (g1SymTaylorCoeff m P l h ![b0', b1']) deg y p)
        (fun b0' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l - h - b0')) fun b1' _ =>
          hMonoPieceA l h b0' b1' x hx)]
      rw [Finset.sum_eq_single b0]
      · rw [hsum_coeff (Finset.range (K + 1 - l - h - b0))
          (fun b1' => sg1Mono m l h b0 b1' (g1SymTaylorCoeff m P l h ![b0, b1']))
          (fun b1' _ => hMonoPieceA l h b0 b1')]
        rw [Finset.sum_eq_single b1]
        · rw [hmono_coeff l h b0 b1 _ (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h ![b0, b1])]
          simp
        · intro b1' _ hne
          rw [hmono_coeff l h b0 b1' _ (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h ![b0, b1'])]
          simp [hne]
        · intro hmem1; exact False.elim (hmem1 (Finset.mem_range.mpr (by omega)))
      · intro b0' _ hne
        rw [hsum_coeff (Finset.range (K + 1 - l - h - b0'))
          (fun b1' => sg1Mono m l h b0' b1' (g1SymTaylorCoeff m P l h ![b0', b1']))
          (fun b1' _ => hMonoPieceA l h b0' b1')]
        refine Finset.sum_eq_zero fun b1' _ => ?_
        rw [hmono_coeff l h b0' b1' _ (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h ![b0', b1'])]
        simp [hne]
      · intro hmem0; exact False.elim (hmem0 (Finset.mem_range.mpr (by omega)))
    · intro h' _ hne
      rw [hsum_coeff (Finset.range (K + 1 - l - h'))
        (fun b0' deg y p => ∑ b1' ∈ Finset.range (K + 1 - l - h' - b0'),
          sg1Mono m l h' b0' b1' (g1SymTaylorCoeff m P l h' ![b0', b1']) deg y p)
        (fun b0' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l - h' - b0')) fun b1' _ =>
          hMonoPieceA l h' b0' b1' x hx)]
      refine Finset.sum_eq_zero fun b0' _ => ?_
      rw [hsum_coeff (Finset.range (K + 1 - l - h' - b0'))
        (fun b1' => sg1Mono m l h' b0' b1' (g1SymTaylorCoeff m P l h' ![b0', b1']))
        (fun b1' _ => hMonoPieceA l h' b0' b1')]
      refine Finset.sum_eq_zero fun b1' _ => ?_
      rw [hmono_coeff l h' b0' b1' _ (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l h' ![b0', b1'])]
      simp [hne]
    · intro hmemh; exact False.elim (hmemh (Finset.mem_range.mpr (by omega)))
  · intro l' _ hne
    rw [hsum_coeff (Finset.range (K + 1 - l'))
      (fun h' deg y p => ∑ b0' ∈ Finset.range (K + 1 - l' - h'),
        ∑ b1' ∈ Finset.range (K + 1 - l' - h' - b0'),
          sg1Mono m l' h' b0' b1' (g1SymTaylorCoeff m P l' h' ![b0', b1']) deg y p)
      (fun h' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l' - h')) fun b0' _ =>
        Finset.analyticAt_fun_sum (Finset.range (K + 1 - l' - h' - b0')) fun b1' _ =>
          hMonoPieceA l' h' b0' b1' x hx)]
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [hsum_coeff (Finset.range (K + 1 - l' - h'))
      (fun b0' deg y p => ∑ b1' ∈ Finset.range (K + 1 - l' - h' - b0'),
        sg1Mono m l' h' b0' b1' (g1SymTaylorCoeff m P l' h' ![b0', b1']) deg y p)
      (fun b0' _ x hx => Finset.analyticAt_fun_sum (Finset.range (K + 1 - l' - h' - b0')) fun b1' _ =>
        hMonoPieceA l' h' b0' b1' x hx)]
    refine Finset.sum_eq_zero fun b0' _ => ?_
    rw [hsum_coeff (Finset.range (K + 1 - l' - h' - b0'))
      (fun b1' => sg1Mono m l' h' b0' b1' (g1SymTaylorCoeff m P l' h' ![b0', b1']))
      (fun b1' _ => hMonoPieceA l' h' b0' b1')]
    refine Finset.sum_eq_zero fun b1' _ => ?_
    rw [hmono_coeff l' h' b0' b1' _ (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta m hP l' h' ![b0', b1'])]
    simp [hne]
  · intro hmeml; exact False.elim (hmeml (Finset.mem_range.mpr (by omega)))

/-- If `g` is analytic and homogeneous on `g1Tube V rZ rTheta`, and vanishes at `(0, q, 1, 0)`
together with all `(f1DY 0)^[h] (f1DP 1)^[b0] (f1DP 2)^[b1]` for `h + b0 + b1 ≤ M`, then
EVERY `f1IterP β (f1IterY α g)` with `α 0 + β 1 + β 2 ≤ M` vanishes at `(0, q, 1, 0)`. -/


private theorem sg1Vanish_iter_all {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {d : ℤ} {g : F1PhasePt → ℂ} (M : ℕ)
    (hgA : AnalyticOnNhd ℂ g (g1Tube V rZ rTheta))
    (hgH : f1IsHomog d (g1Tube V rZ rTheta) g)
    (hvan : ∀ h b0 b1 : ℕ, h + b0 + b1 ≤ M → ∀ q ∈ V,
      ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] g))) (![0, q 0, q 1], ![1, 0, 0]) = 0)
    (α β : Fin 3 → ℕ) (hw : α 0 + β 1 + β 2 ≤ M) :
    ∀ q ∈ V, f1IterP β (f1IterY α g) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hUc : f1IsConic U := sg1IsConic_g1Tube V rZ rTheta
  -- Define F = (f1DY 0)^[α 0] ((f1DP 1)^[β 1] ((f1DP 2)^[β 2] g)), which vanishes on Λ_0|_V
  let F0 : F1PhasePt → ℂ := (f1DY 0)^[α 0] ((f1DP 1)^[β 1] ((f1DP 2)^[β 2] g))
  have hF0A : AnalyticOnNhd ℂ F0 U :=
    sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2) hgA))
  have hF0H : f1IsHomog (d - (β 2 : ℤ) - (β 1 : ℤ)) U F0 := by
    have hstepY : ∀ (i : Fin 3) (k : ℕ) (d' : ℤ) (u : F1PhasePt → ℂ),
        AnalyticOnNhd ℂ u U → f1IsHomog d' U u → f1IsHomog d' U ((f1DY i)^[k] u) := by
      intro i k d'; induction k with
      | zero => intro _ _ hu; exact hu
      | succ k ih =>
        intro u hu huH; rw [Function.iterate_succ_apply']
        exact sg1Phase_DY_homog i hU hUc (sg1DirD_iter_analyticOnNhd (sg1DirY i) k hu) (ih u hu huH)
    have hstepP : ∀ (i : Fin 3) (k : ℕ) (d' : ℤ) (u : F1PhasePt → ℂ),
        AnalyticOnNhd ℂ u U → f1IsHomog d' U u → f1IsHomog (d' - (k : ℤ)) U ((f1DP i)^[k] u) := by
      intro i k d'; induction k with
      | zero => intro _ _ hu; simpa using hu
      | succ k ih =>
        intro u hu huH; rw [Function.iterate_succ_apply']
        have h1 := sg1Phase_DP_homog i hU hUc (sg1DirD_iter_analyticOnNhd (sg1DirP i) k hu) (ih u hu huH)
        have heq : d' - (k : ℤ) - 1 = d' - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at h1
    exact hstepY 0 (α 0) _ _ (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β 1)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2) hgA))
      (hstepP 1 (β 1) _ _ (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2) hgA) (hstepP 2 (β 2) d g hgA hgH))
  -- Differentiating along y_1 and y_2 preserves vanishing on V
  have hQvan : ∀ (i : Fin 2) (k : ℕ) (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U →
      (∀ q ∈ V, u (![0, q 0, q 1], ![1, 0, 0]) = 0) →
      ∀ q ∈ V, ((f1DY i.succ)^[k] u) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
    intro i k
    induction k with
    | zero => intro u _ hu q hq; exact hu q hq
    | succ k ih =>
      intro u hu hu0 q hq
      rw [Function.iterate_succ_apply]
      refine ih (f1DY i.succ u) (sg1DirD_analyticOnNhd (sg1DirY i.succ) hu) (fun q' hq' => ?_) q hq
      have hmem' := sg1Embed_mem_g1Tube hrZ hrTheta hq'
      have hL : HasDerivAt (fun w : ℂ => (![0, q' 0, q' 1], ![1, 0, 0]) + w • sg1DirY i.succ)
          (sg1DirY i.succ) 0 := by
        let M : ℂ →L[ℂ] F1PhasePt :=
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirY i.succ)
        have hM : HasDerivAt (fun w : ℂ => (![0, q' 0, q' 1], ![1, 0, 0]) + M w) (M 1) 0 :=
          ((M.hasFDerivAt (x := 0)).const_add _).hasDerivAt
        have hMeq : (fun w : ℂ => (![0, q' 0, q' 1], ![1, 0, 0]) + M w) =
            fun w : ℂ => (![0, q' 0, q' 1], ![1, 0, 0]) + w • sg1DirY i.succ :=
          funext fun w => by simp [M]
        have hM1 : M 1 = sg1DirY i.succ := by simp [M]
        rwa [hMeq, hM1] at hM
      have h1 := sg1Deriv_comp (by simp) (hu _ hmem').differentiableAt hL
      have hev : (fun w : ℂ => u ((![0, q' 0, q' 1], ![1, 0, 0]) + w • sg1DirY i.succ)) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => (0 : ℂ) := by
        have hcont : ContinuousAt (fun w : ℂ => q' + w • Pi.single i 1) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hnhds : (fun w : ℂ => q' + w • Pi.single i 1) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
          hcont.preimage_mem_nhds (by simpa using hV.mem_nhds hq')
        filter_upwards [hnhds] with w hw
        have hpt : (![0, q' 0, q' 1], ![1, 0, 0]) + w • sg1DirY i.succ =
            (![0, (q' + w • (Pi.single i (1 : ℂ) : G1Q)) 0, (q' + w • (Pi.single i (1 : ℂ) : G1Q)) 1], ![1, 0, 0]) := by
          ext j
          · rcases sg1Fin2_cases i with rfl | rfl <;> fin_cases j <;>
              simp [sg1DirY, Matrix.vecHead, Matrix.vecTail]
          · rcases sg1Fin2_cases i with rfl | rfl <;> fin_cases j <;> simp [sg1DirY]
        rw [hpt]
        exact hu0 _ hw
      have h2 : deriv (fun w : ℂ => u ((![0, q' 0, q' 1], ![1, 0, 0]) + w • sg1DirY i.succ)) 0 = 0 := by
        rw [hev.deriv_eq]; exact deriv_const 0 0
      exact h1.symm.trans h2
  let F1 : F1PhasePt → ℂ := (f1DY 2)^[α 2] ((f1DY 1)^[α 1] F0)
  have hF1A : AnalyticOnNhd ℂ F1 U :=
    sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α 2) (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1) hF0A)
  have hF1H : f1IsHomog (d - (β 2 : ℤ) - (β 1 : ℤ)) U F1 := by
    have hstepY : ∀ (i : Fin 3) (k : ℕ) (d' : ℤ) (u : F1PhasePt → ℂ),
        AnalyticOnNhd ℂ u U → f1IsHomog d' U u → f1IsHomog d' U ((f1DY i)^[k] u) := by
      intro i k d'; induction k with
      | zero => intro _ _ hu; exact hu
      | succ k ih =>
        intro u hu huH; rw [Function.iterate_succ_apply']
        exact sg1Phase_DY_homog i hU hUc (sg1DirD_iter_analyticOnNhd (sg1DirY i) k hu) (ih u hu huH)
    exact hstepY 2 (α 2) _ _ (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1) hF0A)
      (hstepY 1 (α 1) _ _ hF0A hF0H)
  have hF1van : ∀ q ∈ V, F1 (![0, q 0, q 1], ![1, 0, 0]) = 0 :=
    hQvan 1 (α 2) _ (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1) hF0A)
      (hQvan 0 (α 1) F0 hF0A (hvan (α 0) (β 1) (β 2) hw))
  -- Now (f1DP 0)^[β 0] F1 vanishes at (![0, q 0, q 1], ![1, 0, 0]) by homogeneity!
  have hP0van : ∀ q ∈ V, ((f1DP 0)^[β 0] F1) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
    intro q hq
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    simp only [sg1DP_eq]
    rw [sg1DirD_iter_eq_iteratedDeriv (sg1DirP 0) (β 0) hU hF1A _ hmem]
    have hev : (fun w : ℂ => F1 ((![0, q 0, q 1], ![1, 0, 0]) + w • sg1DirP 0)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => (0 : ℂ) := by
      have hnhds : {w : ℂ | 1 + w ≠ 0} ∈ 𝓝 (0 : ℂ) :=
        (isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by simp)
      filter_upwards [hnhds] with w hw
      have hpt : (![0, q 0, q 1], ![1, 0, 0]) + w • sg1DirP 0 =
          (![0, q 0, q 1], (1 + w) • ![1, 0, 0]) := by
        ext j
        · fin_cases j <;> simp [sg1DirP]
        · fin_cases j <;> simp [sg1DirP, Pi.smul_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail]
      rw [hpt, hF1H _ hmem (1 + w) hw, hF1van q hq, mul_zero]
    rw [hev.iteratedDeriv_eq (β 0)]
    cases h0 : β 0 with
    | zero => simp
    | succ k => simp
  -- Finally commute f1IterP β (f1IterY α g) to (f1DP 0)^[β 0] F1 on U!
  intro q hq
  have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
  have hcomm : Set.EqOn (f1IterP β (f1IterY α g)) ((f1DP 0)^[β 0] F1) U := by
    intro x hx
    unfold f1IterP f1IterY
    -- Move (f1DP 0)^[β 0] outside (f1DP 1)^[β 1] and (f1DP 2)^[β 2]
    have c1 : Set.EqOn ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g)))))
        ((f1DP 0)^[β 0] ((f1DP 1)^[β 1] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g))))) U :=
      sg1DirD_iter_comm (sg1DirP 1) (sg1DirP 0) (β 1) (β 0) hU
        (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α 2)
          (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)))
    have c2 : Set.EqOn ((f1DP 2)^[β 2] ((f1DP 0)^[β 0] ((f1DP 1)^[β 1] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g))))))
        ((f1DP 0)^[β 0] ((f1DP 2)^[β 2] ((f1DP 1)^[β 1] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g)))))) U :=
      sg1DirD_iter_comm (sg1DirP 2) (sg1DirP 0) (β 2) (β 0) hU
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α 2)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA))))
    simp only [sg1DP_eq] at c1 c2 ⊢
    rw [sg1DirD_iter_congr (sg1DirP 2) (β 2) hU c1 hx, c2 hx]
    refine sg1DirD_iter_congr (sg1DirP 0) (β 0) hU ?_ hx
    -- Now commute (f1DP 2)^[β 2] and (f1DP 1)^[β 1] past (f1DY 2)^[α 2], (f1DY 1)^[α 1], (f1DY 0)^[α 0]
    intro y hy
    have d1 : Set.EqOn ((sg1DirD (sg1DirP 2))^[β 2] ((sg1DirD (sg1DirP 1))^[β 1] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g)))))
        ((sg1DirD (sg1DirP 1))^[β 1] ((sg1DirD (sg1DirP 2))^[β 2] ((f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g))))) U :=
      sg1DirD_iter_comm (sg1DirP 2) (sg1DirP 1) (β 2) (β 1) hU
        (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α 2)
          (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)))
    rw [d1 hy]
    simp only [sg1DY_eq]
    -- Commute (f1DY 2)^[α 2] out of (f1DP 2)^[β 2] and (f1DP 1)^[β 1]
    have d2 := sg1DirD_iter_comm (sg1DirP 2) (sg1DirY 2) (β 2) (α 2) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1) (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA))
    have d3 := sg1DirD_iter_comm (sg1DirP 1) (sg1DirY 2) (β 1) (α 2) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α 1) (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)))
    rw [sg1DirD_iter_congr (sg1DirP 1) (β 1) hU d2 hy, d3 hy]
    refine sg1DirD_iter_congr (sg1DirY 2) (α 2) hU (fun z hz => ?_) hy
    -- Commute (f1DY 1)^[α 1] out
    have e2 := sg1DirD_iter_comm (sg1DirP 2) (sg1DirY 1) (β 2) (α 1) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA)
    have e3 := sg1DirD_iter_comm (sg1DirP 1) (sg1DirY 1) (β 1) (α 1) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2) (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α 0) hgA))
    rw [sg1DirD_iter_congr (sg1DirP 1) (β 1) hU e2 hz, e3 hz]
    refine sg1DirD_iter_congr (sg1DirY 1) (α 1) hU (fun w hw => ?_) hz
    -- Commute (f1DY 0)^[α 0] out
    have f2 := sg1DirD_iter_comm (sg1DirP 2) (sg1DirY 0) (β 2) (α 0) hU hgA
    have f3 := sg1DirD_iter_comm (sg1DirP 1) (sg1DirY 0) (β 1) (α 0) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β 2) hgA)
    rw [sg1DirD_iter_congr (sg1DirP 1) (β 1) hU f2 hw, f3 hw]
    rfl
  rw [hcomm hmem]
  exact hP0van q hq


private theorem sg1VanishWeight_prod_left {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m n : ℤ} (K : ℕ) {R Q : F1ZSym}
    (hR : f1ZIsAnalytic m (g1Tube V rZ rTheta) R)
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hvan : ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ K → ∀ q ∈ V,
      g1SymTaylorCoeff m R l h ![b0, b1] q = 0) :
    ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ K → ∀ q ∈ V,
      g1SymTaylorCoeff (m + n) (f1ZProd m n R Q) l h ![b0, b1] q = 0 := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  -- Helper: Leibniz on product f * g with f vanishing up to weight M_f gives 0
  have hprod_van : ∀ (l₁ : ℕ) (g₁ g₂ : F1PhasePt → ℂ) (d₁ : ℤ) (α₀ β₀ : Fin 3 → ℕ),
      AnalyticOnNhd ℂ g₁ U → f1IsHomog d₁ U g₁ → AnalyticOnNhd ℂ g₂ U →
      (∀ h' b0' b1' : ℕ, l₁ + h' + b0' + b1' ≤ K → ∀ q ∈ V,
        ((f1DY 0)^[h'] ((f1DP 1)^[b0'] ((f1DP 2)^[b1'] g₁))) (![0, q 0, q 1], ![1, 0, 0]) = 0) →
      ∀ h b0 b1 : ℕ, l₁ + (α₀ 0 + β₀ 1 + β₀ 2) + h + b0 + b1 ≤ K →
      ∀ q ∈ V, ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1]
        (fun x => f1IterP β₀ (f1IterY α₀ g₁) x * g₂ x)))) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
    intro l₁ g₁ g₂ d₁ α₀ β₀ hg₁A hg₁H hg₂A hvan1 h b0 b1 hwt q hq
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    -- Apply 3-step Leibniz to (f1IterP β₀ (f1IterY α₀ g₁)) * g₂
    let F₁ : F1PhasePt → ℂ := f1IterP β₀ (f1IterY α₀ g₁)
    have hF₁A : AnalyticOnNhd ℂ F₁ U :=
      sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β₀ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A)))))
    have hL2 := sg1DirD_iter_leibniz (sg1DirP 2) b1 hU hF₁A hg₂A
    simp only [sg1DY_eq, sg1DP_eq]
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hL2) hmem]
    have hS2 := sg1DirD_iter_finset_sum (Finset.range (b1 + 1)) (sg1DirP 1) b0 hU
      (fun k2 x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] F₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] g₂ x)
      (fun k2 _ x hx => ((analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A x hx)).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A x hx)))
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hS2 hmem]
    have hS3 := sg1DirD_iter_finset_sum (Finset.range (b1 + 1)) (sg1DirY 0) h hU
      (fun k2 => (sg1DirD (sg1DirP 1))^[b0] (fun x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] F₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] g₂ x))
      (fun k2 _ => sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 fun x hx =>
        (analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A x hx)).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A x hx))
    rw [hS3 hmem]
    refine Finset.sum_eq_zero fun k2 hk2 => ?_
    have hk2le : k2 ≤ b1 := by have := Finset.mem_range.mp hk2; omega
    have hsc2 : Set.EqOn
        (fun x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] F₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] g₂ x)
        (fun x => (Nat.choose b1 k2 : ℂ) * ((sg1DirD (sg1DirP 2))^[k2] F₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] g₂ x)) U :=
      fun _ _ => by ring
    have hP2_ana : AnalyticOnNhd ℂ (fun x => (sg1DirD (sg1DirP 2))^[k2] F₁ x *
        (sg1DirD (sg1DirP 2))^[b1 - k2] g₂ x) U :=
      fun x hx => (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A x hx).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A x hx)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hsc2) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_smul (sg1DirP 1) b0 _ hU hP2_ana) hmem,
      sg1DirD_iter_smul (sg1DirY 0) h _ hU (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hP2_ana) hmem]
    rw [mul_eq_zero]; right
    have hL1 := sg1DirD_iter_leibniz (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hL1 hmem]
    rw [sg1DirD_iter_finset_sum (Finset.range (b0 + 1)) (sg1DirY 0) h hU
      (fun k1 x => (Nat.choose b0 k1 : ℂ) *
        (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] F₁) x *
        (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] g₂) x)
      (fun k1 _ x hx =>
        (analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A) x hx)).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A) x hx)) hmem]
    refine Finset.sum_eq_zero fun k1 hk1 => ?_
    have hk1le : k1 ≤ b0 := by have := Finset.mem_range.mp hk1; omega
    have hsc1 : Set.EqOn
        (fun x => (Nat.choose b0 k1 : ℂ) *
          (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] F₁) x *
          (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] g₂) x)
        (fun x => (Nat.choose b0 k1 : ℂ) *
          ((sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] F₁) x *
           (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] g₂) x)) U :=
      fun _ _ => by ring
    have hP1_ana : AnalyticOnNhd ℂ (fun x =>
        (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] F₁) x *
        (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] g₂) x) U :=
      fun x hx =>
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A) x hx).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A) x hx)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hsc1 hmem,
      sg1DirD_iter_smul (sg1DirY 0) h _ hU hP1_ana hmem]
    rw [mul_eq_zero]; right
    rw [sg1DirD_iter_leibniz (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hg₂A)) hmem]
    refine Finset.sum_eq_zero fun k0 hk0 => ?_
    have hk0le : k0 ≤ h := by have := Finset.mem_range.mp hk0; omega
    -- Show (f1DY 0)^[k0] ((f1DP 1)^[k1] ((f1DP 2)^[k2] F₁)) = f1IterP (β₀ + ![0, k1, k2]) (f1IterY (α₀ + ![k0, 0, 0]) g₁) = 0!
    have hF1zero : (f1DY 0)^[k0] ((f1DP 1)^[k1] ((f1DP 2)^[k2] F₁)) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
      -- Commute (f1DY 0)^[k0], (f1DP 1)^[k1], (f1DP 2)^[k2] into f1IterP / f1IterY
      let α' : Fin 3 → ℕ := ![α₀ 0 + k0, α₀ 1, α₀ 2]
      let β' : Fin 3 → ℕ := ![β₀ 0, β₀ 1 + k1, β₀ 2 + k2]
      have heq_it : Set.EqOn ((f1DY 0)^[k0] ((f1DP 1)^[k1] ((f1DP 2)^[k2] F₁)))
          (f1IterP β' (f1IterY α' g₁)) U := by
        intro x hx
        simp only [sg1DY_eq, sg1DP_eq]
        -- Push (f1DY 0)^[k0] all the way inside to (f1DY 0)^[α₀ 0]
        have p1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 1) k0 k1 hU
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hF₁A)
        have p2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 2) k0 k2 hU hF₁A
        rw [p1 hx, sg1DirD_iter_congr (sg1DirP 1) k1 hU p2 hx]
        -- Combine (f1DP 1)^[k1] and (f1DP 2)^[k2] with f1IterP β₀
        have hY_push : Set.EqOn ((sg1DirD (sg1DirY 0))^[k0] F₁) (f1IterP β₀ (f1IterY α' g₁)) U := by
          intro y hy
          unfold F₁ f1IterP f1IterY
          simp only [sg1DY_eq, sg1DP_eq]
          have c2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 2) k0 (β₀ 2) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1)
              (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
                  (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                    (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A)))))
          rw [c2 hy]; refine sg1DirD_iter_congr (sg1DirP 2) (β₀ 2) hU (fun z hz => ?_) hy
          have c1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 1) k0 (β₀ 1) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                  (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A))))
          rw [c1 hz]; refine sg1DirD_iter_congr (sg1DirP 1) (β₀ 1) hU (fun w hw => ?_) hz
          have c0 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 0) k0 (β₀ 0) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A)))
          rw [c0 hw]; refine sg1DirD_iter_congr (sg1DirP 0) (β₀ 0) hU (fun u hu => ?_) hw
          have cy2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirY 2) k0 (α₀ 2) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1) (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A))
          rw [cy2 hu]; refine sg1DirD_iter_congr (sg1DirY 2) (α₀ 2) hU (fun v hv => ?_) hu
          have cy1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirY 1) k0 (α₀ 1) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₁A)
          rw [cy1 hv]; refine sg1DirD_iter_congr (sg1DirY 1) (α₀ 1) hU (fun s _ => ?_) hv
          change (sg1DirD (sg1DirY 0))^[k0] ((sg1DirD (sg1DirY 0))^[α₀ 0] g₁) s =
            (sg1DirD (sg1DirY 0))^[α₀ 0 + k0] g₁ s
          rw [sg1DirD_iter_add_order, Nat.add_comm]
        rw [sg1DirD_iter_congr (sg1DirP 1) k1 hU (sg1DirD_iter_congr (sg1DirP 2) k2 hU hY_push) hx]
        have hY'A : AnalyticOnNhd ℂ (f1IterY α' g₁) U :=
          sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α' 2)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α' 1)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α' 0) hg₁A))
        unfold f1IterP
        simp only [sg1DP_eq]
        have q1 := sg1DirD_iter_comm (sg1DirP 1) (sg1DirP 2) k1 (k2 + β₀ 2) hU
          (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1) (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0) hY'A))
        have h2add : (sg1DirD (sg1DirP 2))^[k2] ((sg1DirD (sg1DirP 2))^[β₀ 2]
              ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₁)))) =
            (sg1DirD (sg1DirP 2))^[k2 + β₀ 2]
              ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₁))) :=
          sg1DirD_iter_add_order (sg1DirP 2) k2 (β₀ 2) _
        rw [h2add, q1 hx]
        change (sg1DirD (sg1DirP 2))^[k2 + β₀ 2] ((sg1DirD (sg1DirP 1))^[k1]
            ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₁)))) x =
          (sg1DirD (sg1DirP 2))^[β₀ 2 + k2] ((sg1DirD (sg1DirP 1))^[β₀ 1 + k1]
            ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₁))) x
        rw [Nat.add_comm k2 (β₀ 2)]
        refine sg1DirD_iter_congr (sg1DirP 2) (β₀ 2 + k2) hU (fun y _ => ?_) hx
        rw [sg1DirD_iter_add_order, Nat.add_comm]
      rw [heq_it hmem]
      refine sg1Vanish_iter_all hV hrZ hrTheta (K - l₁) hg₁A hg₁H
        (fun h' b0' b1' hw' q' hq' => hvan1 h' b0' b1' (by omega) q' hq') α' β' ?_ q hq
      change (α₀ 0 + k0) + (β₀ 1 + k1) + (β₀ 2 + k2) ≤ K - l₁
      omega
    change _ * ((f1DY 0)^[k0] ((f1DP 1)^[k1] ((f1DP 2)^[k2] F₁)) (![0, q 0, q 1], ![1, 0, 0])) * _ = 0
    rw [hF1zero]; ring
  -- Now expand g1SymTaylorCoeff (m + n) (f1ZProd m n R Q) l h ![b0, b1] q
  intro l h b0 b1 hwt q hq
  unfold g1SymTaylorCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_eq_zero]; right
  have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
  have hpiece : f1ZPiece (f1ZProd m n R Q) (m + n - (l : ℤ)) =
      fun x : F1PhasePt =>
        ∑ r1 ∈ Finset.range (l + 1),
          ∑ r2 ∈ Finset.range (l + 1 - r1),
            ∑ a0 ∈ Finset.range (l - r1 - r2 + 1),
              ∑ a1 ∈ Finset.range (l - r1 - r2 + 1 - a0),
                let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
                ((f1MultiFact γ : ℂ))⁻¹ *
                  f1IterP γ (f1ZPiece R (m - (r1 : ℤ))) x *
                  f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))) x := by
    ext x
    have hle : m + n - (l : ℤ) ≤ m + n := by omega
    have hto : (m + n - (m + n - (l : ℤ))).toNat = l := by omega
    have hZ1 : ∀ r1 : ℕ, f1Piece (f1ToDrop m R) r1 = f1ZPiece R (m - (r1 : ℤ)) := fun _ => rfl
    have hZ2 : ∀ r2 : ℕ, f1Piece (f1ToDrop n Q) r2 = f1ZPiece Q (n - (r2 : ℤ)) := fun _ => rfl
    simp only [f1ZPiece, f1ZProd, f1OfDrop, hle, ↓reduceIte, hto, f1DropProd, f1MultiSum, hZ1, hZ2]
  rw [hpiece]
  have htermA : ∀ r1 r2 a0 a1 : ℕ,
      let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
      AnalyticOnNhd ℂ (fun x : F1PhasePt =>
        ((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ (f1ZPiece R (m - (r1 : ℤ))) x *
          f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))) x) U := fun r1 r2 a0 a1 x hx =>
    let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
    (analyticAt_const.mul
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (γ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (γ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (γ 0) (hR.2.2.2.1 r1).1)) x hx)).mul
      (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (γ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (γ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (γ 0) (hQ.2.2.2.1 r2).1)) x hx)
  have hdist : ∀ {ι : Type} (s : Finset ι) (F : ι → F1PhasePt → ℂ),
      (∀ x ∈ s, AnalyticOnNhd ℂ (F x) U) →
      ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (fun pt => ∑ x ∈ s, F x pt))))
        (![0, q 0, q 1], ![1, 0, 0]) =
      ∑ x ∈ s, ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (F x))))
        (![0, q 0, q 1], ![1, 0, 0]) := by
    intro ι s F hF
    have h1 := sg1DirD_iter_finset_sum s (sg1DirP 2) b1 hU F hF
    have h2 := sg1DirD_iter_finset_sum s (sg1DirP 1) b0 hU (fun x => (sg1DirD (sg1DirP 2))^[b1] (F x))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx))
    have h3 := sg1DirD_iter_finset_sum s (sg1DirY 0) h hU
      (fun x => (sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (F x)))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx)))
    simp only [sg1DY_eq, sg1DP_eq]
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem]
  rw [hdist _ _ (fun r1 _ x hx => Finset.analyticAt_fun_sum _ fun r2 _ =>
    Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
      htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun r1 hr1 => ?_
  rw [hdist _ _ (fun r2 _ x hx => Finset.analyticAt_fun_sum _ fun a0 _ =>
    Finset.analyticAt_fun_sum _ fun a1 _ => htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun r2 hr2 => ?_
  rw [hdist _ _ (fun a0 _ x hx => Finset.analyticAt_fun_sum _ fun a1 _ => htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun a0 ha0 => ?_
  rw [hdist _ _ (fun a1 _ => htermA r1 r2 a0 a1)]
  refine Finset.sum_eq_zero fun a1 ha1 => ?_
  have hr1le : r1 ≤ l := by have := Finset.mem_range.mp hr1; omega
  have hr2le : r2 ≤ l - r1 := by have := Finset.mem_range.mp hr2; omega
  have ha0le : a0 ≤ l - r1 - r2 := by have := Finset.mem_range.mp ha0; omega
  have ha1le : a1 ≤ l - r1 - r2 - a0 := by have := Finset.mem_range.mp ha1; omega
  let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
  have hsc : (fun x : F1PhasePt => ((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ (f1ZPiece R (m - (r1 : ℤ))) x *
      f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))) x) =
      fun x => ((f1MultiFact γ : ℂ))⁻¹ * (f1IterP γ (f1IterY ![0, 0, 0] (f1ZPiece R (m - (r1 : ℤ)))) x *
        f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))) x) :=
    funext fun x => by simp [f1IterY]; ring
  rw [hsc]
  have hPA : AnalyticOnNhd ℂ (fun x => f1IterP γ (f1IterY ![0, 0, 0] (f1ZPiece R (m - (r1 : ℤ)))) x *
      f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))) x) U := fun x hx =>
    (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (γ 0) (hR.2.2.2.1 r1).1)) x hx).mul
    (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (γ 0) (hQ.2.2.2.1 r2).1)) x hx)
  simp only [sg1DY_eq, sg1DP_eq]
  rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU
      (sg1DirD_iter_smul (sg1DirP 2) b1 _ hU hPA)) hmem,
    sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_smul (sg1DirP 1) b0 _ hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPA)) hmem,
    sg1DirD_iter_smul (sg1DirY 0) h _ hU (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPA)) hmem]
  rw [mul_eq_zero]; right
  refine hprod_van r1 (f1ZPiece R (m - (r1 : ℤ))) (f1IterY γ (f1ZPiece Q (n - (r2 : ℤ))))
    (m - (r1 : ℤ)) ![0, 0, 0] γ (hR.2.2.2.1 r1).1 (hR.2.2.2.1 r1).2
    (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (γ 0) (hQ.2.2.2.1 r2).1)))
    (fun h' b0' b1' hw' q' hq' => by
      have hv := hvan r1 h' b0' b1' hw' q' hq'
      unfold g1SymTaylorCoeff at hv
      have hne : ((h'.factorial : ℂ) * (b0'.factorial : ℂ) * (b1'.factorial : ℂ))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h'))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b0')))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b1')))
      exact (mul_eq_zero.mp hv).resolve_left hne)
    h b0 b1 ?_ q hq
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  omega


private theorem sg1VanishWeight_prod_right {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {m n : ℤ} (K : ℕ) {P R : F1ZSym}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hR : f1ZIsAnalytic n (g1Tube V rZ rTheta) R)
    (hvan : ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ K → ∀ q ∈ V,
      g1SymTaylorCoeff n R l h ![b0, b1] q = 0) :
    ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ K → ∀ q ∈ V,
      g1SymTaylorCoeff (m + n) (f1ZProd m n P R) l h ![b0, b1] q = 0 := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hprod_van : ∀ (l₂ : ℕ) (g₁ g₂ : F1PhasePt → ℂ) (d₂ : ℤ) (α₀ β₀ : Fin 3 → ℕ),
      AnalyticOnNhd ℂ g₁ U → AnalyticOnNhd ℂ g₂ U → f1IsHomog d₂ U g₂ →
      (∀ h' b0' b1' : ℕ, l₂ + h' + b0' + b1' ≤ K → ∀ q ∈ V,
        ((f1DY 0)^[h'] ((f1DP 1)^[b0'] ((f1DP 2)^[b1'] g₂))) (![0, q 0, q 1], ![1, 0, 0]) = 0) →
      ∀ h b0 b1 : ℕ, l₂ + (α₀ 0 + β₀ 1 + β₀ 2) + h + b0 + b1 ≤ K →
      ∀ q ∈ V, ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1]
        (fun x => g₁ x * f1IterP β₀ (f1IterY α₀ g₂) x)))) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
    intro l₂ g₁ g₂ d₂ α₀ β₀ hg₁A hg₂A hg₂H hvan2 h b0 b1 hwt q hq
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    let F₂ : F1PhasePt → ℂ := f1IterP β₀ (f1IterY α₀ g₂)
    have hF₂A : AnalyticOnNhd ℂ F₂ U :=
      sg1DirD_iter_analyticOnNhd (sg1DirP 2) (β₀ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A)))))
    have hL2 := sg1DirD_iter_leibniz (sg1DirP 2) b1 hU hg₁A hF₂A
    simp only [sg1DY_eq, sg1DP_eq]
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hL2) hmem]
    have hS2 := sg1DirD_iter_finset_sum (Finset.range (b1 + 1)) (sg1DirP 1) b0 hU
      (fun k2 x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] g₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] F₂ x)
      (fun k2 _ x hx => (analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A x hx)).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A x hx))
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hS2 hmem]
    have hS3 := sg1DirD_iter_finset_sum (Finset.range (b1 + 1)) (sg1DirY 0) h hU
      (fun k2 => (sg1DirD (sg1DirP 1))^[b0] (fun x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] g₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] F₂ x))
      (fun k2 _ => sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 fun x hx =>
        (analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A x hx)).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A x hx))
    rw [hS3 hmem]
    refine Finset.sum_eq_zero fun k2 hk2 => ?_
    have hk2le : k2 ≤ b1 := by have := Finset.mem_range.mp hk2; omega
    have hsc2 : Set.EqOn
        (fun x => (Nat.choose b1 k2 : ℂ) * (sg1DirD (sg1DirP 2))^[k2] g₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] F₂ x)
        (fun x => (Nat.choose b1 k2 : ℂ) * ((sg1DirD (sg1DirP 2))^[k2] g₁ x * (sg1DirD (sg1DirP 2))^[b1 - k2] F₂ x)) U :=
      fun _ _ => by ring
    have hP2_ana : AnalyticOnNhd ℂ (fun x => (sg1DirD (sg1DirP 2))^[k2] g₁ x *
        (sg1DirD (sg1DirP 2))^[b1 - k2] F₂ x) U :=
      fun x hx => (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A x hx).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A x hx)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hsc2) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_smul (sg1DirP 1) b0 _ hU hP2_ana) hmem,
      sg1DirD_iter_smul (sg1DirY 0) h _ hU (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hP2_ana) hmem]
    rw [mul_eq_zero]; right
    have hL1 := sg1DirD_iter_leibniz (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hL1 hmem]
    rw [sg1DirD_iter_finset_sum (Finset.range (b0 + 1)) (sg1DirY 0) h hU
      (fun k1 x => (Nat.choose b0 k1 : ℂ) *
        (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] g₁) x *
        (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] F₂) x)
      (fun k1 _ x hx =>
        (analyticAt_const.mul (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A) x hx)).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A) x hx)) hmem]
    refine Finset.sum_eq_zero fun k1 hk1 => ?_
    have hk1le : k1 ≤ b0 := by have := Finset.mem_range.mp hk1; omega
    have hsc1 : Set.EqOn
        (fun x => (Nat.choose b0 k1 : ℂ) *
          (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] g₁) x *
          (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] F₂) x)
        (fun x => (Nat.choose b0 k1 : ℂ) *
          ((sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] g₁) x *
           (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] F₂) x)) U :=
      fun _ _ => by ring
    have hP1_ana : AnalyticOnNhd ℂ (fun x =>
        (sg1DirD (sg1DirP 1))^[k1] ((sg1DirD (sg1DirP 2))^[k2] g₁) x *
        (sg1DirD (sg1DirP 1))^[b0 - k1] ((sg1DirD (sg1DirP 2))^[b1 - k2] F₂) x) U :=
      fun x hx =>
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A) x hx).mul
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A) x hx)
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU hsc1 hmem,
      sg1DirD_iter_smul (sg1DirY 0) h _ hU hP1_ana hmem]
    rw [mul_eq_zero]; right
    rw [sg1DirD_iter_leibniz (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) k1 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) k2 hg₁A))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - k1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - k2) hF₂A)) hmem]
    refine Finset.sum_eq_zero fun k0 hk0 => ?_
    have hk0le : k0 ≤ h := by have := Finset.mem_range.mp hk0; omega
    let j0 := h - k0; let j1 := b0 - k1; let j2 := b1 - k2
    have hF2zero : (f1DY 0)^[j0] ((f1DP 1)^[j1] ((f1DP 2)^[j2] F₂)) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
      let α' : Fin 3 → ℕ := ![α₀ 0 + j0, α₀ 1, α₀ 2]
      let β' : Fin 3 → ℕ := ![β₀ 0, β₀ 1 + j1, β₀ 2 + j2]
      have heq_it : Set.EqOn ((f1DY 0)^[j0] ((f1DP 1)^[j1] ((f1DP 2)^[j2] F₂)))
          (f1IterP β' (f1IterY α' g₂)) U := by
        intro x hx
        simp only [sg1DY_eq, sg1DP_eq]
        have p1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 1) j0 j1 hU
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) j2 hF₂A)
        have p2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 2) j0 j2 hU hF₂A
        rw [p1 hx, sg1DirD_iter_congr (sg1DirP 1) j1 hU p2 hx]
        have hY_push : Set.EqOn ((sg1DirD (sg1DirY 0))^[j0] F₂) (f1IterP β₀ (f1IterY α' g₂)) U := by
          intro y hy
          unfold F₂ f1IterP f1IterY
          simp only [sg1DY_eq, sg1DP_eq]
          have c2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 2) j0 (β₀ 2) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1)
              (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
                  (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                    (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A)))))
          rw [c2 hy]; refine sg1DirD_iter_congr (sg1DirP 2) (β₀ 2) hU (fun z hz => ?_) hy
          have c1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 1) j0 (β₀ 1) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                  (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A))))
          rw [c1 hz]; refine sg1DirD_iter_congr (sg1DirP 1) (β₀ 1) hU (fun w hw => ?_) hz
          have c0 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirP 0) j0 (β₀ 0) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α₀ 2)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1)
                (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A)))
          rw [c0 hw]; refine sg1DirD_iter_congr (sg1DirP 0) (β₀ 0) hU (fun u hu => ?_) hw
          have cy2 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirY 2) j0 (α₀ 2) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α₀ 1) (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A))
          rw [cy2 hu]; refine sg1DirD_iter_congr (sg1DirY 2) (α₀ 2) hU (fun v hv => ?_) hu
          have cy1 := sg1DirD_iter_comm (sg1DirY 0) (sg1DirY 1) j0 (α₀ 1) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α₀ 0) hg₂A)
          rw [cy1 hv]; refine sg1DirD_iter_congr (sg1DirY 1) (α₀ 1) hU (fun s _ => ?_) hv
          change (sg1DirD (sg1DirY 0))^[j0] ((sg1DirD (sg1DirY 0))^[α₀ 0] g₂) s =
            (sg1DirD (sg1DirY 0))^[α₀ 0 + j0] g₂ s
          rw [sg1DirD_iter_add_order, Nat.add_comm]
        rw [sg1DirD_iter_congr (sg1DirP 1) j1 hU (sg1DirD_iter_congr (sg1DirP 2) j2 hU hY_push) hx]
        have hY'A : AnalyticOnNhd ℂ (f1IterY α' g₂) U :=
          sg1DirD_iter_analyticOnNhd (sg1DirY 2) (α' 2)
            (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (α' 1)
              (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (α' 0) hg₂A))
        unfold f1IterP
        simp only [sg1DP_eq]
        have q1 := sg1DirD_iter_comm (sg1DirP 1) (sg1DirP 2) j1 (j2 + β₀ 2) hU
          (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (β₀ 1) (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (β₀ 0) hY'A))
        have h2add : (sg1DirD (sg1DirP 2))^[j2] ((sg1DirD (sg1DirP 2))^[β₀ 2]
              ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₂)))) =
            (sg1DirD (sg1DirP 2))^[j2 + β₀ 2]
              ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₂))) :=
          sg1DirD_iter_add_order (sg1DirP 2) j2 (β₀ 2) _
        rw [h2add, q1 hx]
        change (sg1DirD (sg1DirP 2))^[j2 + β₀ 2] ((sg1DirD (sg1DirP 1))^[j1]
            ((sg1DirD (sg1DirP 1))^[β₀ 1] ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₂)))) x =
          (sg1DirD (sg1DirP 2))^[β₀ 2 + j2] ((sg1DirD (sg1DirP 1))^[β₀ 1 + j1]
            ((sg1DirD (sg1DirP 0))^[β₀ 0] (f1IterY α' g₂))) x
        rw [Nat.add_comm j2 (β₀ 2)]
        refine sg1DirD_iter_congr (sg1DirP 2) (β₀ 2 + j2) hU (fun y _ => ?_) hx
        rw [sg1DirD_iter_add_order, Nat.add_comm]
      rw [heq_it hmem]
      refine sg1Vanish_iter_all hV hrZ hrTheta (K - l₂) hg₂A hg₂H
        (fun h' b0' b1' hw' q' hq' => hvan2 h' b0' b1' (by omega) q' hq') α' β' ?_ q hq
      change (α₀ 0 + j0) + (β₀ 1 + j1) + (β₀ 2 + j2) ≤ K - l₂
      omega
    change _ * _ * ((f1DY 0)^[j0] ((f1DP 1)^[j1] ((f1DP 2)^[j2] F₂)) (![0, q 0, q 1], ![1, 0, 0])) = 0
    rw [hF2zero]; ring
  intro l h b0 b1 hwt q hq
  unfold g1SymTaylorCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_eq_zero]; right
  have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
  have hpiece : f1ZPiece (f1ZProd m n P R) (m + n - (l : ℤ)) =
      fun x : F1PhasePt =>
        ∑ r1 ∈ Finset.range (l + 1),
          ∑ r2 ∈ Finset.range (l + 1 - r1),
            ∑ a0 ∈ Finset.range (l - r1 - r2 + 1),
              ∑ a1 ∈ Finset.range (l - r1 - r2 + 1 - a0),
                let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
                ((f1MultiFact γ : ℂ))⁻¹ *
                  f1IterP γ (f1ZPiece P (m - (r1 : ℤ))) x *
                  f1IterY γ (f1ZPiece R (n - (r2 : ℤ))) x := by
    ext x
    have hle : m + n - (l : ℤ) ≤ m + n := by omega
    have hto : (m + n - (m + n - (l : ℤ))).toNat = l := by omega
    have hZ1 : ∀ r1 : ℕ, f1Piece (f1ToDrop m P) r1 = f1ZPiece P (m - (r1 : ℤ)) := fun _ => rfl
    have hZ2 : ∀ r2 : ℕ, f1Piece (f1ToDrop n R) r2 = f1ZPiece R (n - (r2 : ℤ)) := fun _ => rfl
    simp only [f1ZPiece, f1ZProd, f1OfDrop, hle, ↓reduceIte, hto, f1DropProd, f1MultiSum, hZ1, hZ2]
  rw [hpiece]
  have htermA : ∀ r1 r2 a0 a1 : ℕ,
      let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
      AnalyticOnNhd ℂ (fun x : F1PhasePt =>
        ((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ (f1ZPiece P (m - (r1 : ℤ))) x *
          f1IterY γ (f1ZPiece R (n - (r2 : ℤ))) x) U := fun r1 r2 a0 a1 x hx =>
    let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
    (analyticAt_const.mul
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (γ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (γ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (γ 0) (hP.2.2.2.1 r1).1)) x hx)).mul
      (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (γ 2)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (γ 1)
          (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (γ 0) (hR.2.2.2.1 r2).1)) x hx)
  have hdist : ∀ {ι : Type} (s : Finset ι) (F : ι → F1PhasePt → ℂ),
      (∀ x ∈ s, AnalyticOnNhd ℂ (F x) U) →
      ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (fun pt => ∑ x ∈ s, F x pt))))
        (![0, q 0, q 1], ![1, 0, 0]) =
      ∑ x ∈ s, ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (F x))))
        (![0, q 0, q 1], ![1, 0, 0]) := by
    intro ι s F hF
    have h1 := sg1DirD_iter_finset_sum s (sg1DirP 2) b1 hU F hF
    have h2 := sg1DirD_iter_finset_sum s (sg1DirP 1) b0 hU (fun x => (sg1DirD (sg1DirP 2))^[b1] (F x))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx))
    have h3 := sg1DirD_iter_finset_sum s (sg1DirY 0) h hU
      (fun x => (sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (F x)))
      (fun x hx => sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hF x hx)))
    simp only [sg1DY_eq, sg1DP_eq]
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem]
  rw [hdist _ _ (fun r1 _ x hx => Finset.analyticAt_fun_sum _ fun r2 _ =>
    Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
      htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun r1 hr1 => ?_
  rw [hdist _ _ (fun r2 _ x hx => Finset.analyticAt_fun_sum _ fun a0 _ =>
    Finset.analyticAt_fun_sum _ fun a1 _ => htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun r2 hr2 => ?_
  rw [hdist _ _ (fun a0 _ x hx => Finset.analyticAt_fun_sum _ fun a1 _ => htermA r1 r2 a0 a1 x hx)]
  refine Finset.sum_eq_zero fun a0 ha0 => ?_
  rw [hdist _ _ (fun a1 _ => htermA r1 r2 a0 a1)]
  refine Finset.sum_eq_zero fun a1 ha1 => ?_
  have hr1le : r1 ≤ l := by have := Finset.mem_range.mp hr1; omega
  have hr2le : r2 ≤ l - r1 := by have := Finset.mem_range.mp hr2; omega
  have ha0le : a0 ≤ l - r1 - r2 := by have := Finset.mem_range.mp ha0; omega
  have ha1le : a1 ≤ l - r1 - r2 - a0 := by have := Finset.mem_range.mp ha1; omega
  let γ : Fin 3 → ℕ := ![a0, a1, l - r1 - r2 - a0 - a1]
  have hsc : (fun x : F1PhasePt => ((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ (f1ZPiece P (m - (r1 : ℤ))) x *
      f1IterY γ (f1ZPiece R (n - (r2 : ℤ))) x) =
      fun x => ((f1MultiFact γ : ℂ))⁻¹ * (f1IterP γ (f1ZPiece P (m - (r1 : ℤ))) x *
        f1IterP ![0, 0, 0] (f1IterY γ (f1ZPiece R (n - (r2 : ℤ)))) x) :=
    funext fun x => by simp [f1IterP]; ring
  rw [hsc]
  have hPA : AnalyticOnNhd ℂ (fun x => f1IterP γ (f1ZPiece P (m - (r1 : ℤ))) x *
      f1IterP ![0, 0, 0] (f1IterY γ (f1ZPiece R (n - (r2 : ℤ)))) x) U := fun x hx =>
    (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (γ 0) (hP.2.2.2.1 r1).1)) x hx).mul
    (sg1DirD_iter_analyticOnNhd (sg1DirY 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirY 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirY 0) (γ 0) (hR.2.2.2.1 r2).1)) x hx)
  simp only [sg1DY_eq, sg1DP_eq]
  rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU
      (sg1DirD_iter_smul (sg1DirP 2) b1 _ hU hPA)) hmem,
    sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_smul (sg1DirP 1) b0 _ hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPA)) hmem,
    sg1DirD_iter_smul (sg1DirY 0) h _ hU (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPA)) hmem]
  rw [mul_eq_zero]; right
  refine hprod_van r2 (f1IterP γ (f1ZPiece P (m - (r1 : ℤ)))) (f1ZPiece R (n - (r2 : ℤ)))
    (n - (r2 : ℤ)) γ ![0, 0, 0]
    (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (γ 2)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (γ 1)
        (sg1DirD_iter_analyticOnNhd (sg1DirP 0) (γ 0) (hP.2.2.2.1 r1).1)))
    (hR.2.2.2.1 r2).1 (hR.2.2.2.1 r2).2
    (fun h' b0' b1' hw' q' hq' => by
      have hv := hvan r2 h' b0' b1' hw' q' hq'
      unfold g1SymTaylorCoeff at hv
      have hne : ((h'.factorial : ℂ) * (b0'.factorial : ℂ) * (b1'.factorial : ℂ))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h'))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b0')))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b1')))
      exact (mul_eq_zero.mp hv).resolve_left hne)
    h b0 b1 ?_ q hq
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  omega

/-- Full coefficientwise associativity of `g1Act`: `(P ∘ Q) · f = P · (Q · f)`. -/


private theorem sg1Act_assoc (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta) (hF1 : T_f_1_local_model_v1)
    {m n d : ℤ} {P Q : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube V rZ rTheta) P)
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act (m + n) (f1ZProd m n P Q) f) (g1Act m P (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  intro r qt hqt
  let P0 := sg1Trunc m r P
  let RP := f1ZSub P P0
  let Q0 := sg1Trunc n r Q
  let RQ := f1ZSub Q Q0
  have hP0 := sg1Trunc_analytic_and_leftAssoc hG1a hG1b hV hrZ hrTheta hF1 r hP
  have hQ0 := sg1Trunc_analytic_and_leftAssoc hG1a hG1b hV hrZ hrTheta hF1 r hQ
  have hRPA : f1ZIsAnalytic m U RP := hF1_6.2.2.2.2.2.1 U m P P0 hP hP0.1
  have hRQA : f1ZIsAnalytic n U RQ := hF1_6.2.2.2.2.2.1 U n Q Q0 hQ hQ0.1
  have hRP_van : ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ r → ∀ q ∈ V,
      g1SymTaylorCoeff m RP l h ![b0, b1] q = 0 := by
    intro l h b0 b1 hw q hq
    -- Direct calculation of Taylor coeff of RP = P - P0
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    have hPl : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) U := (hP.2.2.2.1 l).1
    have hP0l : AnalyticOnNhd ℂ (f1ZPiece P0 (m - (l : ℤ))) U := (hP0.1.2.2.2.1 l).1
    have hNegP0l : AnalyticOnNhd ℂ (fun x : F1PhasePt => (-1 : ℂ) * f1ZPiece P0 (m - (l : ℤ)) x) U :=
      fun x hx => analyticAt_const.mul (hP0l x hx)
    have h1 := sg1DirD_iter_add (sg1DirP 2) b1 hU hPl hNegP0l
    have h2 := sg1DirD_iter_add (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPl)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hNegP0l)
    have h3 := sg1DirD_iter_add (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hPl))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hNegP0l))
    have hs1 := sg1DirD_iter_smul (sg1DirP 2) b1 (-1 : ℂ) hU hP0l
    have hs2 := sg1DirD_iter_smul (sg1DirP 1) b0 (-1 : ℂ) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0l)
    have hs3 := sg1DirD_iter_smul (sg1DirY 0) h (-1 : ℂ) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hP0l))
    have hp : f1ZPiece RP (m - (l : ℤ)) =
        fun x => f1ZPiece P (m - (l : ℤ)) x + (-1 : ℂ) * f1ZPiece P0 (m - (l : ℤ)) x := by
      ext x; simp [RP, f1ZPiece, f1ZSub]; ring
    have heq : g1SymTaylorCoeff m RP l h ![b0, b1] q =
        g1SymTaylorCoeff m P l h ![b0, b1] q - g1SymTaylorCoeff m P0 l h ![b0, b1] q := by
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [sg1DY_eq, sg1DP_eq]
      rw [hp, sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hs1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU hs2 hmem, hs3 hmem]
      ring
    rw [heq, sg1Trunc_taylor_eq hV hrZ hrTheta r hP hw hq, sub_self]
  have hRQ_van : ∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ r → ∀ q ∈ V,
      g1SymTaylorCoeff n RQ l h ![b0, b1] q = 0 := by
    intro l h b0 b1 hw q hq
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    have hQl : AnalyticOnNhd ℂ (f1ZPiece Q (n - (l : ℤ))) U := (hQ.2.2.2.1 l).1
    have hQ0l : AnalyticOnNhd ℂ (f1ZPiece Q0 (n - (l : ℤ))) U := (hQ0.1.2.2.2.1 l).1
    have hNegQ0l : AnalyticOnNhd ℂ (fun x : F1PhasePt => (-1 : ℂ) * f1ZPiece Q0 (n - (l : ℤ)) x) U :=
      fun x hx => analyticAt_const.mul (hQ0l x hx)
    have h1 := sg1DirD_iter_add (sg1DirP 2) b1 hU hQl hNegQ0l
    have h2 := sg1DirD_iter_add (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQl)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hNegQ0l)
    have h3 := sg1DirD_iter_add (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQl))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hNegQ0l))
    have hs1 := sg1DirD_iter_smul (sg1DirP 2) b1 (-1 : ℂ) hU hQ0l
    have hs2 := sg1DirD_iter_smul (sg1DirP 1) b0 (-1 : ℂ) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0l)
    have hs3 := sg1DirD_iter_smul (sg1DirY 0) h (-1 : ℂ) hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0l))
    have hp : f1ZPiece RQ (n - (l : ℤ)) =
        fun x => f1ZPiece Q (n - (l : ℤ)) x + (-1 : ℂ) * f1ZPiece Q0 (n - (l : ℤ)) x := by
      ext x; simp [RQ, f1ZPiece, f1ZSub]; ring
    have heq : g1SymTaylorCoeff n RQ l h ![b0, b1] q =
        g1SymTaylorCoeff n Q l h ![b0, b1] q - g1SymTaylorCoeff n Q0 l h ![b0, b1] q := by
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [sg1DY_eq, sg1DP_eq]
      rw [hp, sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hs1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU hs2 hmem, hs3 hmem]
      ring
    rw [heq, sg1Trunc_taylor_eq hV hrZ hrTheta r hQ hw hq, sub_self]
  -- Helper: vanishing up to weight r implies g1Act vanishes on all drops r' ≤ r
  have hvan_act : ∀ (k : ℤ) (R : F1ZSym) (g : G1ModForm),
      (∀ l h b0 b1 : ℕ, l + h + b0 + b1 ≤ r → ∀ q ∈ V, g1SymTaylorCoeff k R l h ![b0, b1] q = 0) →
      ∀ r' ≤ r, ∀ x ∈ W, g1Act k R g r' x.1 x.2 = 0 := by
    intro k R g hv r' hr' x hx
    unfold g1Act
    dsimp only
    refine Finset.sum_eq_zero fun r0 hr0 => Finset.sum_eq_zero fun l hl =>
      Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hr0le : r0 ≤ r' := by have := Finset.mem_range.mp hr0; omega
    have hlle : l ≤ r' - r0 := by have := Finset.mem_range.mp hl; omega
    have hhle : h ≤ r' - r0 - l := by have := Finset.mem_range.mp hh; omega
    have hb0le : b0 ≤ r' - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
    rw [hv l h b0 (r' - r0 - l - h - b0) (by omega) x.1 hx.1, zero_mul]
  -- Helper: g1Act k S g1 = g1Act k S g2 at drop r if g1 and g2 agree on all drops r0 ≤ r
  have hact_upto : ∀ (k : ℤ) (S : F1ZSym) (g₁ g₂ : G1ModForm),
      (∀ r0 ≤ r, ∀ x ∈ W, g₁ r0 x.1 x.2 = g₂ r0 x.1 x.2) →
      g1Act k S g₁ r qt.1 qt.2 = g1Act k S g₂ r qt.1 qt.2 := by
    intro k S g₁ g₂ hg
    unfold g1Act
    dsimp only
    refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
    have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
    congr 1
    refine sg1WeylZ_iter_congr h hW (fun x hx => ?_) hqt
    congr 1
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1ModDq_eq]
    exact sg1DirD_iter_congr (sg1DirQ 1) (r - r0 - l - h - b0) hW
      (sg1DirD_iter_congr (sg1DirQ 0) b0 hW (fun y hy => hg r0 hr0le y hy)) hx
  -- Decompose P = P0 + RP and Q = Q0 + RQ
  have hPeq : f1ZEqOn U P (f1ZAdd P0 RP) := fun deg x _ => by simp [RP, f1ZAdd, f1ZSub]
  have hQeq : f1ZEqOn U Q (f1ZAdd Q0 RQ) := fun deg x _ => by simp [RQ, f1ZAdd, f1ZSub]
  have hProdDecomp : f1ZEqOn U (f1ZProd m n P Q)
      (f1ZAdd (f1ZAdd (f1ZProd m n P0 Q0) (f1ZProd m n P0 RQ)) (f1ZProd m n RP Q)) := by
    intro deg x hx
    have h1 := hF1_7.1 U hU m n P (f1ZAdd P0 RP) Q Q hPeq (fun _ _ _ => rfl) deg x hx
    have h2 := hF1_7.2.2.2.2.2.1 m n U hU P0 RP Q (fun l => (hP0.1.2.2.2.1 l).1) (fun l => (hRPA.2.2.2.1 l).1) deg x hx
    have h3 := hF1_7.1 U hU m n P0 P0 Q (f1ZAdd Q0 RQ) (fun _ _ _ => rfl) hQeq deg x hx
    have h4 := hF1_7.2.2.2.2.2.2.1 m n U hU P0 Q0 RQ (fun l => (hQ0.1.2.2.2.1 l).1) (fun l => (hRQA.2.2.2.1 l).1) deg x hx
    rw [h1, h2]
    unfold f1ZAdd
    rw [h3, h4]
    rfl
  have hP0Q0A := hF1_6.2.2.2.2.2.2.2.1 U m n P0 Q0 hP0.1 hQ0.1
  have hP0RQA := hF1_6.2.2.2.2.2.2.2.1 U m n P0 RQ hP0.1 hRQA
  have hRPQA := hF1_6.2.2.2.2.2.2.2.1 U m n RP Q hRPA hQ
  have hLHS : g1Act (m + n) (f1ZProd m n P Q) f r qt.1 qt.2 =
      g1Act (m + n) (f1ZProd m n P0 Q0) f r qt.1 qt.2 := by
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (m + n) _ _ f f hProdDecomp (fun _ _ _ => rfl) r qt hqt,
      (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 (m + n) d _ _ f (hF1_6.2.2.2.1 U (m + n) _ _ hP0Q0A hP0RQA) hRPQA hf r qt hqt]
    unfold g1ModAdd
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 (m + n) d _ _ f hP0Q0A hP0RQA hf r qt hqt]
    unfold g1ModAdd
    rw [hvan_act (m + n) (f1ZProd m n P0 RQ) f (sg1VanishWeight_prod_right hV hrZ hrTheta r hP0.1 hRQA hRQ_van) r le_rfl qt hqt,
      hvan_act (m + n) (f1ZProd m n RP Q) f (sg1VanishWeight_prod_left hV hrZ hrTheta r hRPA hQ hRP_van) r le_rfl qt hqt]
    ring
  have hQ_upto : ∀ r0 ≤ r, ∀ x ∈ W, g1Act n Q f r0 x.1 x.2 = g1Act n Q0 f r0 x.1 x.2 := by
    intro r0 hr0 x hx
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 n _ _ f f hQeq (fun _ _ _ => rfl) r0 x hx,
      (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 n d _ _ f hQ0.1 hRQA hf r0 x hx]
    unfold g1ModAdd
    rw [hvan_act n RQ f hRQ_van r0 hr0 x hx, add_zero]
  have hQfA := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).1 n d Q f hQ hf
  have hRHS : g1Act m P (g1Act n Q f) r qt.1 qt.2 = g1Act m P0 (g1Act n Q0 f) r qt.1 qt.2 := by
    rw [(hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 m _ _ _ _ hPeq (fun _ _ _ => rfl) r qt hqt,
      (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.2.2.1 m (n + d) _ _ _ hP0.1 hRPA hQfA r qt hqt]
    unfold g1ModAdd
    rw [hvan_act m RP (g1Act n Q f) hRP_van r le_rfl qt hqt, add_zero]
    exact hact_upto m P0 (g1Act n Q f) (g1Act n Q0 f) hQ_upto
  rw [hLHS, hRHS]
  exact hP0.2 n d Q0 f hQ0.1 hf r qt hqt



/-- Constructive Stage-1c proof of `T_g_1c_action_assoc_v1`. -/
theorem S_g_1c_action_assoc_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (hG1b : T_g_1b_elem_assoc_and_pres_v1) :
    T_g_1c_action_assoc_v1 := by
  intro V rZ rTheta hV hrZ hrTheta _ _ m n d P Q f hP hQ hf
  exact sg1Act_assoc hG1a hG1b hV hrZ hrTheta hF1 hP hQ hf

end ProjectiveTwistorEinsteinGerms.Cards
