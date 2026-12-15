module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1a_weyl_and_action_basics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1b_elem_assoc_and_pres_v1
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


private theorem sg1WeylDz_comm_Z_iter (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (h : ℕ) {W : Set G1ModPt} (hW : IsOpen W)
    (hW0 : ∀ qt ∈ W, qt.2 ≠ 0) {f : G1ModPt → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    ∀ qt ∈ W, g1WeylDz (g1WeylZ^[h] f) qt =
      g1WeylZ^[h] (g1WeylDz f) qt + (h : ℂ) * (if h = 0 then 0 else g1WeylZ^[h - 1] f qt) := by
  induction h with
  | zero => intro qt _; simp
  | succ h ih =>
    intro qt hqt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hZh : AnalyticOnNhd ℂ (g1WeylZ^[h] f) W := sg1WeylZ_iter_analyticOnNhd h hW0 hf
    have hcomm := (hG1a.1 W _ hW hW0 hZh qt hqt).1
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


private theorem sg1ZProd_left_coordP (i : Fin 3) (n : ℤ) (Q : F1ZSym) :
    ∀ l : ℕ, ∀ pt : F1PhasePt,
      f1ZProd 1 n (f1ZCoordP i) Q (1 + n - (l : ℤ)) pt.1 pt.2 =
        pt.2 i * Q (n - (l : ℤ)) pt.1 pt.2 +
          if l = 0 then 0 else f1DY i (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) pt := by
  intro l pt
  have hIterP : ∀ α : Fin 3 → ℕ, f1IterP α (fun q : F1PhasePt => q.2 i) pt =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then pt.2 i
      else if α = Pi.single i 1 then 1 else 0 := by
    intro α
    have hstep : ∀ (j : Fin 3) (k : ℕ),
        (f1DP j)^[k] (fun q : F1PhasePt => q.2 i) =
          if k = 0 then fun q => q.2 i
          else if k = 1 ∧ j = i then fun _ => 1 else fun _ => 0 := by
      intro j k
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          ext q
          simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte, true_and]
          rw [sg1DP_coordP]
          split_ifs <;> rfl
        | succ k =>
          ext q
          rw [Function.iterate_succ_apply]
          have h1 : f1DP j (fun x : F1PhasePt => x.2 i) = fun _ => if j = i then (1 : ℂ) else 0 :=
            funext (sg1DP_coordP j i)
          rw [h1]
          change (sg1DirD (sg1DirP j))^[k + 1] (fun _ => _) q = _
          rw [sg1DirD_iter_const]; simp
    unfold f1IterP
    rw [hstep 0 (α 0)]
    by_cases ha0 : α 0 = 0
    · simp only [ha0, ↓reduceIte, true_and]
      rw [hstep 1 (α 1)]
      by_cases ha1 : α 1 = 0
      · simp only [ha1, ↓reduceIte, true_and]
        rw [hstep 2 (α 2)]
        by_cases ha2 : α 2 = 0
        · simp [ha2]
        · simp only [ha2, ↓reduceIte]
          have hEq : (α = Pi.single i 1) ↔ (α 2 = 1 ∧ (2 : Fin 3) = i) := by
            constructor
            · intro h; subst h; fin_cases i <;> simp_all
            · rintro ⟨h2, hi⟩; subst hi; ext j; fin_cases j <;> simp [ha0, ha1, h2]
          by_cases hcond : α 2 = 1 ∧ (2 : Fin 3) = i
          · simp [hcond, hEq.mpr hcond]
          · simp [hcond, show α ≠ Pi.single i 1 from fun h => hcond (hEq.mp h)]
      · simp only [ha1, ↓reduceIte, false_and]
        by_cases hc1 : α 1 = 1 ∧ (1 : Fin 3) = i
        · rcases hc1 with ⟨hα1, hi1⟩
          subst hi1
          simp only [hα1, and_self, ↓reduceIte]
          change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => (1 : ℂ)) pt = _
          rw [sg1DirD_iter_const]
          have hEq : (α = Pi.single (1 : Fin 3) 1) ↔ α 2 = 0 := by
            constructor
            · intro h; subst h; simp
            · intro h2; ext j; fin_cases j <;> simp [ha0, hα1, h2]
          by_cases ha2 : α 2 = 0
          · simp [hEq.mpr ha2]
          · simp [ha2, show α ≠ Pi.single (1 : Fin 3) 1 from fun h => ha2 (hEq.mp h)]
        · simp only [hc1, ↓reduceIte]
          change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => (0 : ℂ)) pt = _
          rw [sg1DirD_iter_const]
          have hne : α ≠ Pi.single i 1 := by
            intro h; subst h; fin_cases i <;> simp_all
          simp [hne]
    · simp only [ha0, ↓reduceIte, false_and]
      by_cases hc0 : α 0 = 1 ∧ (0 : Fin 3) = i
      · rcases hc0 with ⟨hα0, hi0⟩
        subst hi0
        simp only [hα0, and_self, ↓reduceIte]
        have h1 : (f1DP 1)^[α 1] (fun _ : F1PhasePt => (1 : ℂ)) =
            fun _ => if α 1 = 0 then (1 : ℂ) else 0 := funext (sg1DirD_iter_const (sg1DirP 1) (α 1) 1)
        rw [h1]
        change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => _) pt = _
        rw [sg1DirD_iter_const]
        have hEq : (α = Pi.single (0 : Fin 3) 1) ↔ (α 1 = 0 ∧ α 2 = 0) := by
          constructor
          · intro h; subst h; simp
          · rintro ⟨h1', h2'⟩; ext j; fin_cases j <;> simp [hα0, h1', h2']
        by_cases ha1 : α 1 = 0 <;> by_cases ha2 : α 2 = 0
        · simp [hEq.mpr ⟨ha1, ha2⟩]
        · simp [ha2, show α ≠ Pi.single (0 : Fin 3) 1 from fun h => ha2 (hEq.mp h).2]
        · simp [ha1, ha2, show α ≠ Pi.single (0 : Fin 3) 1 from fun h => ha1 (hEq.mp h).1]
        · simp [ha2, show α ≠ Pi.single (0 : Fin 3) 1 from fun h => ha1 (hEq.mp h).1]
      · simp only [hc0, ↓reduceIte]
        have h1 : (f1DP 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun q => by change (sg1DirD (sg1DirP 1))^[α 1] (fun _ => 0) q = 0; rw [sg1DirD_iter_const]; simp
        rw [h1]
        change (sg1DirD (sg1DirP 2))^[α 2] (fun _ => (0 : ℂ)) pt = _
        rw [sg1DirD_iter_const]
        have hne : α ≠ Pi.single i 1 := by
          intro h; subst h; fin_cases i <;> simp_all
        simp [hne]
  rw [sg1ZProd_apply]
  unfold f1DropProd
  have hle : 1 + n - (l : ℤ) ≤ 1 + n := by omega
  have hto : (1 + n - (1 + n - (l : ℤ))).toNat = l := by omega
  simp only [hle, ↓reduceIte, hto]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    have h0 : f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0 = fun q => q.2 i := by
      ext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
    cases l with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, sg1MultiSum_zero, h0, hIterP,
        and_self, ↓reduceIte, Int.natCast_zero, sub_zero, add_zero, f1MultiFact, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul, f1IterY,
        Function.iterate_zero, id_eq]
      simp [f1Piece, f1ToDrop]
    | succ l =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ s ∈ Finset.range l, (f1MultiSum (l + 1 - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0) pt *
            f1IterY α (f1Piece (f1ToDrop n Q) s) pt) = 0 := by
        refine Finset.sum_eq_zero fun s hs => sg1MultiSum_eq_zero fun α hα => ?_
        have hslt : s < l := Finset.mem_range.mp hs
        rw [h0, hIterP]
        have hne0 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
        have hne1 : α ≠ Pi.single i 1 := by
          intro h; subst h; fin_cases i <;> simp at hα <;> omega
        simp [hne0, hne1]
      rw [hrest, zero_add]
      have hsub1 : l + 1 - l = 1 := by omega
      have hsub0 : l + 1 - (l + 1) = 0 := by omega
      rw [hsub1, hsub0, sg1MultiSum_one, sg1MultiSum_zero, h0]
      simp only [hIterP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_ne_zero, and_false, false_and, ↓reduceIte,
        f1MultiFact, Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one,
        inv_one, f1IterY, Function.iterate_zero, id_eq, Function.iterate_one,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hZ : ∀ s : ℕ, f1Piece (f1ToDrop n Q) s = f1ZPiece Q (n - (s : ℤ)) := fun _ => rfl
      fin_cases i <;> simp [hZ, f1ZPiece, funext_iff, Fin.forall_fin_succ, add_comm]
  · intro r _ hrne
    refine Finset.sum_eq_zero fun s _ => sg1MultiSum_eq_zero fun α _ => ?_
    have h0 : f1Piece (f1ToDrop 1 (f1ZCoordP i)) r = fun _ => 0 := by
      ext q; simp only [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    rw [h0, sg1IterP_indepP α (fun j q => sg1DirD_const (sg1DirP j) 0 q)]
    simp
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos l)))


private theorem sg1Act_left_assoc_QFn {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {a : G1Q → ℂ} (ha : AnalyticOnNhd ℂ a V) {n d : ℤ} {Q : F1ZSym} {f : G1ModForm}
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (_hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (g1Act (0 + n) (f1ZProd 0 n (sg1OpQFn a) Q) f)
      (g1Act 0 (sg1OpQFn a) (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have ha_indep : ∀ (j : Fin 3) (pt : F1PhasePt),
      pt ∈ U → f1DP j (fun x : F1PhasePt => a ![x.1 1, x.1 2]) pt = 0 := fun j pt _ =>
    sg1DirD_of_const_along (sg1DirP j) fun w => by simp [sg1DirP]
  have ha_indepY0 : ∀ pt ∈ U, f1DY 0 (fun x : F1PhasePt => a ![x.1 1, x.1 2]) pt = 0 := fun pt _ =>
    sg1DirD_of_const_along (sg1DirY 0) fun w => by simp [sg1DirY]
  have ha_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => a ![x.1 1, x.1 2]) U :=
    (sg1OpQFn_analytic hV ha).2.2.2.1 0 |>.1 |> fun h0 => by
      have heq : f1Piece (f1ToDrop 0 (sg1OpQFn a)) 0 = fun x : F1PhasePt => a ![x.1 1, x.1 2] := by
        ext x; simp [f1Piece, f1ToDrop, sg1OpQFn, f1OfDrop, f1DropQ0]
      rwa [heq] at h0
  have ha_indepP_all : ∀ j : Fin 3, ∀ pt : F1PhasePt,
      f1DP j (fun x : F1PhasePt => a ![x.1 1, x.1 2]) pt = 0 := fun j pt =>
    sg1DirD_of_const_along (sg1DirP j) fun w => by simp [sg1DirP]
  have hActQFn : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt), qt ∈ g1ConeDom V →
      g1Act 0 (sg1OpQFn a) g r qt.1 qt.2 = a qt.1 * g r qt.1 qt.2 := by
    intro g r qt hqt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff 0 (sg1OpQFn a) l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then a qt.1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
      cases l with
      | zero =>
        have hp : f1ZPiece (sg1OpQFn a) (0 - ((0 : ℕ) : ℤ)) =
            fun x : F1PhasePt => a ![x.1 1, x.1 2] := by
          ext x; simp [f1ZPiece, sg1OpQFn, f1OfDrop, f1DropQ0]
        rw [hp]
        by_cases hb1 : b1 = 0
        · subst hb1
          by_cases hb0 : b0 = 0
          · subst hb0
            by_cases hh : h = 0
            · subst hh
              have hqq : ![qt.1 0, qt.1 1] = qt.1 := by ext j; fin_cases j <;> rfl
              simp [hqq]
            · have hz : Set.EqOn ((sg1DirD (sg1DirY 0))^[h] (fun x : F1PhasePt => a ![x.1 1, x.1 2]))
                  (fun _ => 0) U := by
                cases h with
                | zero => exact False.elim (hh rfl)
                | succ k =>
                  intro x hx
                  rw [Function.iterate_succ_apply]
                  have h1 := sg1DirD_iter_congr (sg1DirY 0) k hU (fun y hy => ha_indepY0 y hy) hx
                  change (sg1DirD (sg1DirY 0))^[k] (f1DY 0 fun x : F1PhasePt => a ![x.1 1, x.1 2]) x = 0
                  rw [h1, sg1DirD_iter_const]; simp
              simp only [Function.iterate_zero, id_eq, hh, false_and, and_false, ↓reduceIte, sg1DY_eq]
              rw [hz hmem]; simp
          · have hz : Set.EqOn ((sg1DirD (sg1DirP 1))^[b0] (fun x : F1PhasePt => a ![x.1 1, x.1 2]))
                (fun _ => 0) U := by
              cases b0 with
              | zero => exact False.elim (hb0 rfl)
              | succ k =>
                intro x hx
                rw [Function.iterate_succ_apply]
                have h1 := sg1DirD_iter_congr (sg1DirP 1) k hU (fun y hy => ha_indep 1 y hy) hx
                change (sg1DirD (sg1DirP 1))^[k] (f1DP 1 fun x : F1PhasePt => a ![x.1 1, x.1 2]) x = 0
                rw [h1, sg1DirD_iter_const]; simp
            have hz2 := sg1DirD_iter_congr (sg1DirY 0) h hU hz hmem
            simp only [Function.iterate_zero, id_eq, hb0, false_and, and_false, ↓reduceIte, sg1DY_eq, sg1DP_eq]
            rw [hz2, sg1DirD_iter_const]; simp
        · have hz : Set.EqOn ((sg1DirD (sg1DirP 2))^[b1] (fun x : F1PhasePt => a ![x.1 1, x.1 2]))
              (fun _ => 0) U := by
            cases b1 with
            | zero => exact False.elim (hb1 rfl)
            | succ k =>
              intro x hx
              rw [Function.iterate_succ_apply]
              have h1 := sg1DirD_iter_congr (sg1DirP 2) k hU (fun y hy => ha_indep 2 y hy) hx
              change (sg1DirD (sg1DirP 2))^[k] (f1DP 2 fun x : F1PhasePt => a ![x.1 1, x.1 2]) x = 0
              rw [h1, sg1DirD_iter_const]; simp
          have hz2 := sg1DirD_iter_congr (sg1DirY 0) h hU
            (sg1DirD_iter_congr (sg1DirP 1) b0 hU hz) hmem
          simp only [hb1, and_false, ↓reduceIte, sg1DY_eq, sg1DP_eq]
          rw [hz2]
          have h1 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun x => by rw [sg1DirD_iter_const]; simp
          rw [h1, sg1DirD_iter_const]; simp
      | succ l =>
        have hp : f1ZPiece (sg1OpQFn a) (0 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, sg1OpQFn, f1OfDrop, f1DropQ0]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp [hcoeff, g1ModIterQ, g1ModPiece]
    · intro r0 hr0 hr0ne
      have hr0lt : r0 < r := by have := Finset.mem_range.mp hr0; omega
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      rw [hcoeff]
      have hnot : ¬ (l = 0 ∧ h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
      simp [hnot]
    · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  intro r qt hqt
  rw [hActQFn (g1Act n Q f) r qt hqt]
  have hprod_coeff : ∀ l h b0 b1 : ℕ,
      g1SymTaylorCoeff (0 + n) (f1ZProd 0 n (sg1OpQFn a) Q) l h ![b0, b1] qt.1 =
        a qt.1 * g1SymTaylorCoeff n Q l h ![b0, b1] qt.1 := by
    intro l h b0 b1
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg1DY_eq, sg1DP_eq]
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
    have hpiece : Set.EqOn (f1ZPiece (f1ZProd 0 n (sg1OpQFn a) Q) (0 + n - (l : ℤ)))
        (fun x : F1PhasePt => a ![x.1 1, x.1 2] * f1ZPiece Q (n - (l : ℤ)) x) U := by
      intro x _
      have := sg1ZProd_left_indepP ha_indepP_all n Q l x
      simpa [sg1OpQFn, f1ZPiece] using this
    have hQ0 : AnalyticOnNhd ℂ (f1ZPiece Q (n - (l : ℤ))) U := (hQ.2.2.2.1 l).1
    have h1 := sg1DirD_iter_mul_const_dir (sg1DirP 2) b1 hU ha_anaU hQ0 (ha_indep 2)
    have h2 := sg1DirD_iter_mul_const_dir (sg1DirP 1) b0 hU ha_anaU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0) (ha_indep 1)
    have h3 := sg1DirD_iter_mul_const_dir (sg1DirY 0) h hU ha_anaU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0))
      ha_indepY0
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU
        (sg1DirD_iter_congr (sg1DirP 2) b1 hU hpiece)) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem, h3 hmem]
    have hqq : a ![(![0, qt.1 0, qt.1 1] : F1Coord) 1, (![0, qt.1 0, qt.1 1] : F1Coord) 2] = a qt.1 := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hqq]
    ring
  unfold g1Act
  dsimp only
  simp_rw [hprod_coeff, zero_add, mul_assoc, ← Finset.mul_sum]


private theorem sg1Act_left_assoc_Z {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {n d : ℤ} {Q : F1ZSym} {f : G1ModForm}
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (g1Act (0 + n) (f1ZProd 0 n g1OpZ Q) f)
      (g1Act 0 g1OpZ (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ h => h.2
  have hz_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.1 0) U :=
    fun x _ => sg1ProjY_analyticAt 0 x
  -- Compute g1Act 0 g1OpZ g
  have hActZ : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt), qt ∈ W →
      g1Act 0 g1OpZ g r qt.1 qt.2 = if r = 0 then 0 else g1WeylZ (g1ModPiece g (r - 1)) qt := by
    intro g r qt hqt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff 0 g1OpZ l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 1 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases l with
      | zero =>
        have hp : f1ZPiece g1OpZ (0 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.1 0 := by
          ext x; simp [f1ZPiece, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
        rw [hp]
        have hstepP : ∀ (j : Fin 3) (k : ℕ),
            (f1DP j)^[k] (fun x : F1PhasePt => x.1 0) = if k = 0 then fun x => x.1 0 else fun _ => 0 := by
          intro j k
          cases k with
          | zero => simp
          | succ k =>
            ext x; rw [Function.iterate_succ_apply]
            have h0 : f1DP j (fun y : F1PhasePt => y.1 0) = fun _ => 0 := funext (sg1DP_coordY j 0)
            rw [h0]; change (sg1DirD (sg1DirP j))^[k] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [hstepP 2 b1]
        by_cases hb1 : b1 = 0
        · subst hb1; simp only [↓reduceIte, and_true]
          rw [hstepP 1 b0]
          by_cases hb0 : b0 = 0
          · subst hb0; simp only [↓reduceIte, and_true]
            cases h with
            | zero => simp
            | succ h =>
              cases h with
              | zero =>
                simp only [Nat.reduceAdd, Function.iterate_one, Nat.factorial_one,
                  Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul, ↓reduceIte,
                  and_self]
                rw [sg1DY_coordY]; simp
              | succ h =>
                rw [Function.iterate_succ_apply]
                have hy0 : f1DY 0 (fun x : F1PhasePt => x.1 0) = fun _ => 1 := funext fun x => by
                  rw [sg1DY_coordY]; simp
                rw [hy0]
                change _ * (sg1DirD (sg1DirY 0))^[h + 1] (fun _ => 1) _ = _
                rw [sg1DirD_iter_const]; simp
          · simp only [hb0, ↓reduceIte, and_false]
            change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
            rw [sg1DirD_iter_const]; simp
        · simp only [hb1, ↓reduceIte, and_false]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]
          change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
          rw [sg1DirD_iter_const]; simp
      | succ l =>
        have hp : f1ZPiece g1OpZ (0 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    cases r with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hcoeff, zero_ne_one,
        false_and, and_false, ↓reduceIte, zero_mul]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · have hsub : r + 1 + 1 - r - 0 - 1 = 1 := by omega
            have hsub2 : r + 1 - r - 0 - 1 = 0 := by omega
            rw [hsub, hsub2]
            simp [hcoeff, g1ModIterQ]
          · intro h hh hne
            have hh0 : h = 0 := by have := Finset.mem_range.mp hh; omega
            refine Finset.sum_eq_zero fun b0 _ => ?_
            rw [hcoeff]; simp [hh0]
          · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
        · intro l _ hlne
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
          rw [hcoeff]; simp [hlne]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · intro r0 hr0 hr0ne
        have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
        refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h hh =>
          Finset.sum_eq_zero fun b0 hb0 => ?_
        have hlle : l ≤ r + 1 - r0 := by have := Finset.mem_range.mp hl; omega
        have hhle : h ≤ r + 1 - r0 - l := by have := Finset.mem_range.mp hh; omega
        have hb0le : b0 ≤ r + 1 - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
        rw [hcoeff]
        have hnot : ¬ (l = 0 ∧ h = 1 ∧ b0 = 0 ∧ r + 1 - r0 - l - h - b0 = 0) := by omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
  -- Compute g1SymTaylorCoeff (0 + n) (f1ZProd 0 n g1OpZ Q)
  have hprod_coeff : ∀ l h b0 b1 : ℕ, ∀ q ∈ V,
      g1SymTaylorCoeff (0 + n) (f1ZProd 0 n g1OpZ Q) l h ![b0, b1] q =
        if h = 0 then 0 else g1SymTaylorCoeff n Q l (h - 1) ![b0, b1] q := by
    intro l h b0 b1 q hq
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    have hpiece : Set.EqOn (f1ZPiece (f1ZProd 0 n g1OpZ Q) (0 + n - (l : ℤ)))
        (fun x : F1PhasePt => x.1 0 * f1ZPiece Q (n - (l : ℤ)) x) U := by
      intro x _
      have := sg1ZProd_left_indepP (fun j pt => sg1DP_coordY j 0 pt) n Q l x
      simpa [g1OpZ, f1ZCoordY, f1ZPiece] using this
    have hQ0 : AnalyticOnNhd ℂ (f1ZPiece Q (n - (l : ℤ))) U := (hQ.2.2.2.1 l).1
    have h1 := sg1DirD_iter_mul_const_dir (sg1DirP 2) b1 hU hz_anaU hQ0 (fun x _ => sg1DP_coordY 2 0 x)
    have h2 := sg1DirD_iter_mul_const_dir (sg1DirP 1) b0 hU hz_anaU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0) (fun x _ => sg1DP_coordY 1 0 x)
    have hQ12 : AnalyticOnNhd ℂ
        ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) U :=
      sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0)
    have hleib := sg1DirD_iter_leibniz (sg1DirY 0) h hU hz_anaU hQ12 hmem
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU
        (sg1DirD_iter_congr (sg1DirP 2) b1 hU hpiece)) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU h1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU h2 hmem]
    rw [hleib]
    have hzder : ∀ k : ℕ, (sg1DirD (sg1DirY 0))^[k] (fun x : F1PhasePt => x.1 0)
        (![0, q 0, q 1], ![1, 0, 0]) = if k = 1 then 1 else 0 := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          simp only [Nat.reduceAdd, Function.iterate_one, ↓reduceIte]
          change f1DY 0 (fun x : F1PhasePt => x.1 0) _ = 1
          rw [sg1DY_coordY]; simp
        | succ k =>
          rw [Function.iterate_succ_apply]
          have hy0 : sg1DirD (sg1DirY 0) (fun x : F1PhasePt => x.1 0) = fun _ => 1 := funext fun x => by
            change f1DY 0 (fun y : F1PhasePt => y.1 0) x = 1; rw [sg1DY_coordY]; simp
          rw [hy0, sg1DirD_iter_const]; simp
    cases h with
    | zero =>
      simp [hzder]
    | succ h =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single 1]
      · rw [hzder 1]
        simp only [↓reduceIte, Nat.choose_one_right, mul_one, Nat.add_sub_cancel,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne : ((h : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
        have hfac : ∀ z : ℂ, (((h : ℂ) + 1) * (h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ))⁻¹ *
            (((h : ℂ) + 1) * z) =
            ((h.factorial : ℂ) * (b0.factorial : ℂ) * (b1.factorial : ℂ))⁻¹ * z := fun z => by
          field_simp [hne]
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using hfac _
      · intro k _ hkne
        rw [hzder k]; simp [hkne]
      · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
  intro r qt hqt
  rw [hActZ (g1Act n Q f) r qt hqt]
  cases r with
  | zero =>
    simp only [↓reduceIte]
    unfold g1Act
    dsimp only
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hprod_coeff 0 0 0 0 qt.1 hqt.1,
      ↓reduceIte, zero_mul]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    -- Push g1WeylZ inside g1Act n Q f r on RHS
    have hTermA : ∀ r0 l h b0 : ℕ,
        AnalyticOnNhd ℂ (fun x : G1ModPt =>
          g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] x.1 *
            (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) x) W := fun r0 l h b0 x hx =>
      ((sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta n hQ l h _ x.1 hx.1).comp analyticAt_fst).mul
        (sg1WeylZ_iter_analyticOnNhd h hW0 (fun y hy =>
          ((sg1AnalyticAt_zpow _ (hW0 y hy)).comp analyticAt_snd).mul
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) _
              (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) y hy)) x hx)
    have hRHS : g1WeylZ (g1ModPiece (g1Act n Q f) r) qt =
        ∑ r0 ∈ Finset.range (r + 1),
          ∑ l ∈ Finset.range (r + 1 - r0),
            ∑ h ∈ Finset.range (r + 1 - r0 - l),
              ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
                g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
                  (g1WeylZ^[h + 1] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                    g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) qt := by
      change g1WeylZ (fun x => g1Act n Q f r x.1 x.2) qt = _
      unfold g1Act
      dsimp only
      rw [sg1WeylZ_finset_sum (Finset.range (r + 1)) _
        (fun r0 _ x hx => Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0)) fun l _ =>
          Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l)) fun h _ =>
          Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l - h)) fun b0 _ => hTermA r0 l h b0 x hx) hqt]
      refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [sg1WeylZ_finset_sum (Finset.range (r + 1 - r0)) _
        (fun l _ x hx => Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l)) fun h _ =>
          Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l - h)) fun b0 _ => hTermA r0 l h b0 x hx) hqt]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [sg1WeylZ_finset_sum (Finset.range (r + 1 - r0 - l)) _
        (fun h _ x hx => Finset.analyticAt_fun_sum (Finset.range (r + 1 - r0 - l - h)) fun b0 _ => hTermA r0 l h b0 x hx) hqt]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [sg1WeylZ_finset_sum (Finset.range (r + 1 - r0 - l - h)) _
        (fun b0 _ => hTermA r0 l h b0) hqt]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      have haD : ∀ x ∈ W, DifferentiableAt ℂ
          (fun y : G1ModPt => g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] y.1) x :=
        fun x hx => ((sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta n hQ l h _ x.1 hx.1).comp
          analyticAt_fst).differentiableAt
      have hZD : ∀ x ∈ W, DifferentiableAt ℂ
          (g1WeylZ^[h] (fun y : G1ModPt => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) x :=
        fun x hx => (sg1WeylZ_iter_analyticOnNhd h hW0 (fun y hy =>
          (sg1Snd_zpow_analyticAt _ (hW0 y hy)).mul
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) _
              (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) y hy)) x hx).differentiableAt
      rw [sg1WeylZ_mul_q haD hZD hqt, Function.iterate_succ_apply']
    rw [hRHS]
    unfold g1Act
    dsimp only
    -- On LHS, r0 = r + 1 gives h = 0 (vanishes), and for r0 ≤ r, l = r + 1 - r0 gives h = 0 (vanishes),
    -- and for h' = h + 1 (shifting h by 1 via Finset.sum_range_succ'), matches RHS term-for-term!
    rw [Finset.sum_range_succ]
    have htop_r0 : ∑ l ∈ Finset.range (r + 1 + 1 - (r + 1)),
        ∑ h ∈ Finset.range (r + 1 + 1 - (r + 1) - l),
          ∑ b0 ∈ Finset.range (r + 1 + 1 - (r + 1) - l - h),
            g1SymTaylorCoeff (0 + n) (f1ZProd 0 n g1OpZ Q) l h ![b0, r + 1 - (r + 1) - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun y => y.2 ^ (0 + n - (l : ℤ) - ((b0 + (r + 1 - (r + 1) - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r + 1 - (r + 1) - l - h - b0] (g1ModPiece f (r + 1)) y)) qt = 0 := by
      have h1 : r + 1 + 1 - (r + 1) = 1 := by omega
      have h2 : r + 1 - (r + 1) = 0 := by omega
      rw [h1, h2]
      simp only [Finset.sum_range_one, Nat.sub_zero]
      rw [hprod_coeff 0 0 0 0 qt.1 hqt.1]
      simp
    rw [htop_r0, add_zero]
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
    have hr0_eq : r + 1 + 1 - r0 = (r + 1 - r0) + 1 := by omega
    rw [hr0_eq, Finset.sum_range_succ]
    have htop_l : ∑ h ∈ Finset.range ((r + 1 - r0) + 1 - (r + 1 - r0)),
        ∑ b0 ∈ Finset.range ((r + 1 - r0) + 1 - (r + 1 - r0) - h),
          g1SymTaylorCoeff (0 + n) (f1ZProd 0 n g1OpZ Q) (r + 1 - r0) h
              ![b0, r + 1 - r0 - (r + 1 - r0) - h - b0] qt.1 *
            (g1WeylZ^[h] (fun y => y.2 ^ (0 + n - ((r + 1 - r0 : ℕ) : ℤ) -
              ((b0 + (r + 1 - r0 - (r + 1 - r0) - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r + 1 - r0 - (r + 1 - r0) - h - b0] (g1ModPiece f r0) y)) qt = 0 := by
      have h1 : (r + 1 - r0) + 1 - (r + 1 - r0) = 1 := by omega
      have h2 : r + 1 - r0 - (r + 1 - r0) = 0 := by omega
      rw [h1, h2]
      simp only [Finset.sum_range_one, Nat.sub_zero]
      rw [hprod_coeff (r + 1 - r0) 0 0 0 qt.1 hqt.1]
      simp
    rw [htop_l, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlle : l ≤ r - r0 := by have := Finset.mem_range.mp hl; omega
    have hl_eq : (r + 1 - r0) + 1 - l = (r + 1 - r0 - l) + 1 := by omega
    rw [hl_eq, Finset.sum_range_succ']
    have hbot_h : ∑ b0 ∈ Finset.range ((r + 1 - r0 - l) + 1 - 0),
        g1SymTaylorCoeff (0 + n) (f1ZProd 0 n g1OpZ Q) l 0 ![b0, r + 1 - r0 - l - 0 - b0] qt.1 *
          (g1WeylZ^[0] (fun y => y.2 ^ (0 + n - (l : ℤ) - ((b0 + (r + 1 - r0 - l - 0 - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r + 1 - r0 - l - 0 - b0] (g1ModPiece f r0) y)) qt = 0 := by
      refine Finset.sum_eq_zero fun b0 _ => ?_
      rw [hprod_coeff l 0 b0 _ qt.1 hqt.1]; simp
    rw [hbot_h, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h1 : (r + 1 - r0 - l) + 1 - (h + 1) = r + 1 - r0 - l - h := by omega
    have h2 : r + 1 - r0 - l - (h + 1) = r - r0 - l - h := by omega
    simp_rw [h1, h2]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [hprod_coeff l (h + 1) b0 _ qt.1 hqt.1]
    simp


private theorem sg1Act_left_assoc_Dz (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {n d : ℤ} {Q : F1ZSym} {f : G1ModForm}
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (g1Act (1 + n) (f1ZProd 1 n g1OpDz Q) f)
      (g1Act 1 g1OpDz (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ h => h.2
  have hp0_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 0) U :=
    fun x _ => sg1ProjP_analyticAt 0 x
  -- Compute g1Act 1 g1OpDz g
  have hActDz : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt),
      g1Act 1 g1OpDz g r qt.1 qt.2 = qt.2 * g r qt.1 qt.2 := by
    intro g r qt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff 1 g1OpDz l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases l with
      | zero =>
        have hp : f1ZPiece g1OpDz (1 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.2 0 := by
          ext x; simp [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
        rw [hp]
        have hstepP : ∀ (j : Fin 3) (hj : j ≠ 0) (k : ℕ),
            (f1DP j)^[k] (fun x : F1PhasePt => x.2 0) = if k = 0 then fun x => x.2 0 else fun _ => 0 := by
          intro j hj k
          cases k with
          | zero => simp
          | succ k =>
            ext x; rw [Function.iterate_succ_apply]
            have h0 : f1DP j (fun y : F1PhasePt => y.2 0) = fun _ => 0 := funext fun y => by
              rw [sg1DP_coordP]; simp [hj]
            rw [h0]; change (sg1DirD (sg1DirP j))^[k] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [hstepP 2 (by decide) b1]
        by_cases hb1 : b1 = 0
        · subst hb1; simp only [↓reduceIte, and_true]
          rw [hstepP 1 (by decide) b0]
          by_cases hb0 : b0 = 0
          · subst hb0; simp only [↓reduceIte, and_true]
            cases h with
            | zero => simp
            | succ h =>
              rw [Function.iterate_succ_apply]
              have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 0) = fun _ => 0 := funext (sg1DY_coordP 0 0)
              rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]; simp
          · simp only [hb0, ↓reduceIte, and_false]
            change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
            rw [sg1DirD_iter_const]; simp
        · simp only [hb1, ↓reduceIte, and_false]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
          rw [sg1DirD_iter_const]; simp
      | succ l =>
        have hp : f1ZPiece g1OpDz (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp [hcoeff, g1ModIterQ, g1ModPiece]
    · intro r0 hr0 hr0ne
      have hr0lt : r0 < r := by have := Finset.mem_range.mp hr0; omega
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      rw [hcoeff]
      have hnot : ¬ (l = 0 ∧ h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
      simp [hnot]
    · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  -- Compute g1SymTaylorCoeff (1 + n) (f1ZProd 1 n g1OpDz Q)
  have hprod_coeff : ∀ l h b0 b1 : ℕ, ∀ q ∈ V,
      g1SymTaylorCoeff (1 + n) (f1ZProd 1 n g1OpDz Q) l h ![b0, b1] q =
        g1SymTaylorCoeff n Q l h ![b0, b1] q +
          if l = 0 then 0 else ((h + 1 : ℕ) : ℂ) * g1SymTaylorCoeff n Q (l - 1) (h + 1) ![b0, b1] q := by
    intro l h b0 b1 q hq
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hq
    have hpiece : Set.EqOn (f1ZPiece (f1ZProd 1 n g1OpDz Q) (1 + n - (l : ℤ)))
        (fun x : F1PhasePt => x.2 0 * f1ZPiece Q (n - (l : ℤ)) x +
          if l = 0 then 0 else sg1DirD (sg1DirY 0) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) x) U := fun x _ =>
      sg1ZProd_left_coordP 0 n Q l x
    have hQ0 : AnalyticOnNhd ℂ (f1ZPiece Q (n - (l : ℤ))) U := (hQ.2.2.2.1 l).1
    have hA1 : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 0 * f1ZPiece Q (n - (l : ℤ)) x) U :=
      fun x hx => (hp0_anaU x hx).mul (hQ0 x hx)
    have hA2 : AnalyticOnNhd ℂ
        (fun x : F1PhasePt => if l = 0 then 0 else sg1DirD (sg1DirY 0) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) x) U := by
      by_cases hl : l = 0
      · simp only [hl, ↓reduceIte]; exact fun _ _ => analyticAt_const
      · simp only [hl, ↓reduceIte]
        exact sg1DirD_analyticOnNhd (sg1DirY 0) (hQ.2.2.2.1 (l - 1)).1
    -- Split sum under (sg1DirD (sg1DirY 0))^[h] (sg1DirD (sg1DirP 1))^[b0] (sg1DirD (sg1DirP 2))^[b1]
    have hadd1 := sg1DirD_iter_add (sg1DirP 2) b1 hU hA1 hA2
    have hadd2 := sg1DirD_iter_add (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA1)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA2)
    have hadd3 := sg1DirD_iter_add (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA1))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA2))
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU
        (sg1DirD_iter_congr (sg1DirP 2) b1 hU hpiece)) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hadd1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU hadd2 hmem, hadd3 hmem]
    have hp0_pull : ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
        (fun x : F1PhasePt => x.2 0 * f1ZPiece Q (n - (l : ℤ)) x)))) (![0, q 0, q 1], ![1, 0, 0]) =
        ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))))
          (![0, q 0, q 1], ![1, 0, 0]) := by
      have hm1 := sg1DirD_iter_mul_const_dir (sg1DirP 2) b1 hU hp0_anaU hQ0
        (fun x _ => by rw [← sg1DP_eq, sg1DP_coordP]; simp)
      have hm2 := sg1DirD_iter_mul_const_dir (sg1DirP 1) b0 hU hp0_anaU
        (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0)
        (fun x _ => by rw [← sg1DP_eq, sg1DP_coordP]; simp)
      have hm3 := sg1DirD_iter_mul_const_dir (sg1DirY 0) h hU hp0_anaU
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0))
        (fun x _ => sg1DY_coordP 0 0 x)
      rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hm1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU hm2 hmem, hm3 hmem]
      simp
    rw [hp0_pull, mul_add]
    congr 1
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]
      have h1 : (sg1DirD (sg1DirP 2))^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
        funext fun x => by rw [sg1DirD_iter_const]; simp
      have h2 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
        funext fun x => by rw [sg1DirD_iter_const]; simp
      rw [h1, h2, sg1DirD_iter_const]; simp
    · simp only [hl, ↓reduceIte]
      have hQm : AnalyticOnNhd ℂ (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) U := (hQ.2.2.2.1 (l - 1)).1
      have hc1 : Set.EqOn ((sg1DirD (sg1DirP 2))^[b1] (sg1DirD (sg1DirY 0) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))
          (sg1DirD (sg1DirY 0) ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))) U := by
        simpa [Function.iterate_one] using
          sg1DirD_iter_comm (sg1DirP 2) (sg1DirY 0) b1 1 hU hQm
      have hc2 : Set.EqOn ((sg1DirD (sg1DirP 1))^[b0] (sg1DirD (sg1DirY 0) ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))))
          (sg1DirD (sg1DirY 0) ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))) U := by
        simpa [Function.iterate_one] using
          sg1DirD_iter_comm (sg1DirP 1) (sg1DirY 0) b0 1 hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQm)
      rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hc1) hmem,
        sg1DirD_iter_congr (sg1DirY 0) h hU hc2 hmem]
      have hit : ((sg1DirD (sg1DirY 0))^[h] (sg1DirD (sg1DirY 0) ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
          (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))))) (![0, q 0, q 1], ![1, 0, 0]) =
          ((sg1DirD (sg1DirY 0))^[h + 1] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
          (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))) (![0, q 0, q 1], ![1, 0, 0]) := by
        rw [Function.iterate_succ_apply]
      rw [hit]
      simp only [Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hne : ((h : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
      field_simp [hne]
  intro r qt hqt
  rw [hActDz (g1Act n Q f) r qt]
  unfold g1Act
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
  -- Re-group both sides by (b0, b1) outside and (l, h) with l + h = K inside!
  -- Actually even simpler: apply hprod_coeff on LHS and sg1WeylDz_comm_Z_iter on RHS,
  -- split into first sum (identical!) and second sum (reindexed by l' = l - 1, h' = h + 1).
  have hLHS :
      ∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            g1SymTaylorCoeff (1 + n) (f1ZProd 1 n g1OpDz Q) l h ![b0, r - r0 - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt =
      (∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) +
      (∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            (if l = 0 then 0 else ((h + 1 : ℕ) : ℂ) *
                g1SymTaylorCoeff n Q (l - 1) (h + 1) ![b0, r - r0 - l - h - b0] qt.1) *
              (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) := by
    simp_rw [hprod_coeff _ _ _ _ qt.1 hqt.1, add_mul, Finset.sum_add_distrib]
  have hRHS :
      qt.2 * ∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt =
      (∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) +
      (∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
              ((h : ℂ) * (if h = 0 then 0 else
                (g1WeylZ^[h - 1] (fun x => x.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt))) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hcomm_t : ∀ l h b0 : ℕ,
        qt.2 * (g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
          (g1WeylZ^[h] (fun x => x.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt) =
        g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
          (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt +
        g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
          ((h : ℂ) * (if h = 0 then 0 else
            (g1WeylZ^[h - 1] (fun x => x.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x)) qt)) := by
      intro l h b0
      let b1 := r - r0 - l - h - b0
      let s : ℤ := n - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
      have hgA : AnalyticOnNhd ℂ (fun x : G1ModPt =>
          x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x) W := fun x hx =>
        ((sg1AnalyticAt_zpow _ (hW0 x hx)).comp analyticAt_snd).mul
          (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) x hx)
      have hc := sg1WeylDz_comm_Z_iter hG1a h hW hW0 hgA qt hqt
      have hDz_eq : Set.EqOn
          (g1WeylDz (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x))
          (fun x : G1ModPt => x.2 ^ (1 + n - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
            g1ModIterQ ![b0, b1] (g1ModPiece f r0) x) W := by
        intro x hx
        unfold g1WeylDz
        have hpow : x.2 * x.2 ^ s = x.2 ^ (1 + s) := (zpow_one_add₀ (hW0 x hx) s).symm
        have hexp : 1 + s = 1 + n - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ) := by simp only [s]; ring
        rw [← mul_assoc, hpow, hexp]
      rw [sg1WeylZ_iter_congr h hW hDz_eq hqt] at hc
      change qt.2 * (g1SymTaylorCoeff n Q l h ![b0, b1] qt.1 * _) = _
      calc qt.2 * (g1SymTaylorCoeff n Q l h ![b0, b1] qt.1 *
              (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x)) qt)
          = g1SymTaylorCoeff n Q l h ![b0, b1] qt.1 *
              g1WeylDz (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) x)) qt := by
            unfold g1WeylDz; ring
        _ = _ := by rw [hc]; ring
    simp_rw [hcomm_t, Finset.sum_add_distrib]
  rw [hLHS, hRHS]
  congr 1
  -- Show the two second sums match by shifting l = l' + 1 on LHS and h = h' + 1 on RHS!
  let M : ℕ := r - r0
  have hM : r + 1 - r0 = M + 1 := by omega
  rw [hM]
  -- Left: l = 0 gives 0, so sum over l ∈ range (M + 1) becomes sum over l' ∈ range M via sum_range_succ'
  rw [Finset.sum_range_succ']
  have hL0 : ∑ h ∈ Finset.range (M + 1 - 0),
      ∑ b0 ∈ Finset.range (M + 1 - 0 - h),
        (if (0 : ℕ) = 0 then 0 else ((h + 1 : ℕ) : ℂ) *
            g1SymTaylorCoeff n Q (0 - 1) (h + 1) ![b0, r - r0 - 0 - h - b0] qt.1) *
          (g1WeylZ^[h] (fun x => x.2 ^ (1 + n - ((0 : ℕ) : ℤ) - ((b0 + (r - r0 - 0 - h - b0) : ℕ) : ℤ)) *
            g1ModIterQ ![b0, r - r0 - 0 - h - b0] (g1ModPiece f r0) x)) qt = 0 := by simp
  rw [hL0, add_zero]
  -- Right: l = M has only h = 0 (which gives 0), and for l < M, h = 0 gives 0, so sum over h' ∈ range (M - l)!
  rw [Finset.sum_range_succ]
  have hRM : ∑ h ∈ Finset.range (M + 1 - M),
      ∑ b0 ∈ Finset.range (M + 1 - M - h),
        g1SymTaylorCoeff n Q M h ![b0, r - r0 - M - h - b0] qt.1 *
          ((h : ℂ) * (if h = 0 then 0 else
            (g1WeylZ^[h - 1] (fun x => x.2 ^ (n - (M : ℤ) - ((b0 + (r - r0 - M - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r - r0 - M - h - b0] (g1ModPiece f r0) x)) qt)) = 0 := by
    have h1 : M + 1 - M = 1 := by omega
    rw [h1]; simp
  rw [hRM, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlt : l < M := Finset.mem_range.mp hl
  have hLsub : M + 1 - (l + 1) = M - l := by omega
  have hRsub : M + 1 - l = (M - l) + 1 := by omega
  rw [hLsub, hRsub, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : M - l - h = M - l + 1 - (h + 1) := by omega
  have h2 : r - r0 - (l + 1) - h = r - r0 - l - (h + 1) := by omega
  have h3 : (1 : ℤ) + n - ((l + 1 : ℕ) : ℤ) = n - (l : ℤ) := by push_cast; ring
  simp_rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  ring


private theorem sg1Act_left_assoc_DzInv (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hF1 : T_f_1_local_model_v1)
    {n d : ℤ} {Q : F1ZSym} {f : G1ModForm}
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (g1Act (-1 + n) (f1ZProd (-1) n (sg1OpDzPow (-1)) Q) f)
      (g1Act (-1) (sg1OpDzPow (-1)) (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hDzA : f1ZIsAnalytic 1 U g1OpDz := by
    have h1 := sg1OpDzPow_analytic (V := V) (rZ := rZ) (rTheta := rTheta) hV 1
    have heq : f1ZEqOn U (sg1OpDzPow 1) g1OpDz := fun deg pt _ => by
      simp [sg1OpDzPow, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
    exact hF1_6.2.2.2.2.2.2.2.2.2.1 U 1 _ _ h1 heq
  have hInvA : f1ZIsAnalytic (-1) U (sg1OpDzPow (-1)) := sg1OpDzPow_analytic hV (-1)
  have hProdA : f1ZIsAnalytic (-1 + n) U (f1ZProd (-1) n (sg1OpDzPow (-1)) Q) :=
    hF1_6.2.2.2.2.2.2.2.1 U (-1) n _ _ hInvA hQ
  have hDzInv_one : f1ZEqOn U (f1ZProd 1 (-1) g1OpDz (sg1OpDzPow (-1))) f1ZOne := by
    intro deg pt hpt
    by_cases hle : deg ≤ 0
    · let l := (0 - deg).toNat
      have hdeg : deg = 1 + (-1 : ℤ) - (l : ℤ) := by omega
      rw [hdeg]
      have hindep : ∀ i : Fin 3, ∀ q : F1PhasePt, f1DY i (fun x : F1PhasePt => x.2 0 ^ (-1 : ℤ)) q = 0 :=
        fun i q => sg1DirD_of_const_along (sg1DirY i) fun w => by simp [sg1DirY]
      have hp := sg1ZProd_right_indepY hindep 1 (-1) g1OpDz l pt
      change f1ZProd 1 (-1) g1OpDz (sg1OpDzPow (-1)) (1 + -1 - (l : ℤ)) pt.1 pt.2 = _
      unfold sg1OpDzPow
      rw [hp]
      cases l with
      | zero =>
        simp [g1OpDz, f1ZCoordP, f1ZOne, f1OfDrop, f1DropQ0, f1DropOne,
          mul_inv_cancel₀ hpt.1]
      | succ l =>
        have h1 : g1OpDz (1 - ((l + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        have h2 : f1ZOne (1 + -1 - ((l + 1 : ℕ) : ℤ)) pt.1 pt.2 = 0 := by
          simp only [f1ZOne, f1OfDrop, f1DropOne]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [h1, h2, zero_mul]
    · have hgt : (1 + (-1 : ℤ)) < deg := by omega
      have h1 := (hF1_6.2.2.2.2.2.2.2.1 U 1 (-1) _ _ hDzA hInvA).1 deg hgt pt hpt
      have h2 : f1ZOne deg pt.1 pt.2 = 0 := by
        simp only [f1ZOne, f1OfDrop, show ¬ deg ≤ 0 by omega, ↓reduceIte]
      rw [h1, h2]
  -- Compute g1Act (-1) (sg1OpDzPow (-1)) g r qt = qt.2⁻¹ * g r qt
  have hActInv : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt),
      g1Act (-1) (sg1OpDzPow (-1)) g r qt.1 qt.2 = (qt.2)⁻¹ * g r qt.1 qt.2 := by
    intro g r qt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff (-1) (sg1OpDzPow (-1)) l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases l with
      | zero =>
        have hp : f1ZPiece (sg1OpDzPow (-1)) (-1 - ((0 : ℕ) : ℤ)) =
            fun x : F1PhasePt => x.2 0 ^ (-1 : ℤ) := by
          ext x; simp [f1ZPiece, sg1OpDzPow, f1OfDrop, f1DropQ0]
        rw [hp]
        have hstepP : ∀ (j : Fin 3) (hj : j ≠ 0) (k : ℕ),
            (f1DP j)^[k] (fun x : F1PhasePt => x.2 0 ^ (-1 : ℤ)) =
              if k = 0 then fun x => x.2 0 ^ (-1 : ℤ) else fun _ => 0 := by
          intro j hj k
          cases k with
          | zero => simp
          | succ k =>
            ext x; rw [Function.iterate_succ_apply]
            have h0 : f1DP j (fun y : F1PhasePt => y.2 0 ^ (-1 : ℤ)) = fun _ => 0 := funext fun y =>
              sg1DirD_of_const_along (sg1DirP j) fun w => by
                simp [sg1DirP, hj.symm]
            rw [h0]; change (sg1DirD (sg1DirP j))^[k] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [hstepP 2 (by decide) b1]
        by_cases hb1 : b1 = 0
        · subst hb1; simp only [↓reduceIte, and_true]
          rw [hstepP 1 (by decide) b0]
          by_cases hb0 : b0 = 0
          · subst hb0; simp only [↓reduceIte, and_true]
            cases h with
            | zero => simp
            | succ h =>
              rw [Function.iterate_succ_apply]
              have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 0 ^ (-1 : ℤ)) = fun _ => 0 := funext fun x =>
                sg1DirD_of_const_along (sg1DirY 0) fun w => by simp [sg1DirY]
              rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]; simp
          · simp only [hb0, ↓reduceIte, and_false]
            change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
            rw [sg1DirD_iter_const]; simp
        · simp only [hb1, ↓reduceIte, and_false]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
          rw [sg1DirD_iter_const]; simp
      | succ l =>
        have hp : f1ZPiece (sg1OpDzPow (-1)) (-1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, sg1OpDzPow, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp [hcoeff, g1ModIterQ, g1ModPiece]
    · intro r0 hr0 hr0ne
      have hr0lt : r0 < r := by have := Finset.mem_range.mp hr0; omega
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      rw [hcoeff]
      have hnot : ¬ (l = 0 ∧ h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
      simp [hnot]
    · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  -- Compute g1Act 1 g1OpDz g r qt = qt.2 * g r qt via sg1Act_left_assoc_Dz on f1ZOne
  have hActDz : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt),
      g1Act 1 g1OpDz g r qt.1 qt.2 = qt.2 * g r qt.1 qt.2 := by
    intro g r qt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff 1 g1OpDz l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases l with
      | zero =>
        have hp : f1ZPiece g1OpDz (1 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.2 0 := by
          ext x; simp [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
        rw [hp]
        have hstepP : ∀ (j : Fin 3) (hj : j ≠ 0) (k : ℕ),
            (f1DP j)^[k] (fun x : F1PhasePt => x.2 0) = if k = 0 then fun x => x.2 0 else fun _ => 0 := by
          intro j hj k
          cases k with
          | zero => simp
          | succ k =>
            ext x; rw [Function.iterate_succ_apply]
            have h0 : f1DP j (fun y : F1PhasePt => y.2 0) = fun _ => 0 := funext fun y => by
              rw [sg1DP_coordP]; simp [hj]
            rw [h0]; change (sg1DirD (sg1DirP j))^[k] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [hstepP 2 (by decide) b1]
        by_cases hb1 : b1 = 0
        · subst hb1; simp only [↓reduceIte, and_true]
          rw [hstepP 1 (by decide) b0]
          by_cases hb0 : b0 = 0
          · subst hb0; simp only [↓reduceIte, and_true]
            cases h with
            | zero => simp
            | succ h =>
              rw [Function.iterate_succ_apply]
              have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 0) = fun _ => 0 := funext (sg1DY_coordP 0 0)
              rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]; simp
          · simp only [hb0, ↓reduceIte, and_false]
            change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
            rw [sg1DirD_iter_const]; simp
        · simp only [hb1, ↓reduceIte, and_false]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
          rw [sg1DirD_iter_const]; simp
      | succ l =>
        have hp : f1ZPiece g1OpDz (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, g1OpDz, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp [hcoeff, g1ModIterQ, g1ModPiece]
    · intro r0 hr0 hr0ne
      have hr0lt : r0 < r := by have := Finset.mem_range.mp hr0; omega
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
        Finset.sum_eq_zero fun b0 _ => ?_
      rw [hcoeff]
      have hnot : ¬ (l = 0 ∧ h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
      simp [hnot]
    · intro hr; exact False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  -- Apply g1Act 1 g1OpDz to LHS and cancel qt.2 ≠ 0!
  have hAssocProd := hF1_7.2.2.1 U 1 (-1) n g1OpDz (sg1OpDzPow (-1)) Q hDzA hInvA hQ
  have hProdEq : f1ZEqOn U (f1ZProd 1 (-1 + n) g1OpDz (f1ZProd (-1) n (sg1OpDzPow (-1)) Q)) Q := by
    intro deg pt hpt
    have h1 := hAssocProd deg pt hpt
    have h2 := hF1_7.1 U (sg1IsOpen_g1Tube hV rZ rTheta) (1 + (-1)) n _ f1ZOne Q Q
      hDzInv_one (fun _ _ _ => rfl) deg pt hpt
    have h3 := hF1_7.2.2.2.1 U n Q hQ deg pt hpt
    have h0z : (1 : ℤ) + (-1 : ℤ) = 0 := by ring
    rw [h0z] at h2
    exact h1.symm.trans (h2.trans h3)
  intro r qt hqt
  have hL : qt.2 * g1Act (-1 + n) (f1ZProd (-1) n (sg1OpDzPow (-1)) Q) f r qt.1 qt.2 =
      g1Act n Q f r qt.1 qt.2 := by
    have h1 := (sg1Act_left_assoc_Dz hG1a hV hrZ hrTheta hProdA hf r qt hqt).symm
    rw [hActDz] at h1
    have h2 := (hG1a.2.2.2 V rZ rTheta hV hrZ hrTheta).2.1 (1 + (-1 + n)) _ _ f f hProdEq (fun _ _ _ => rfl) r qt hqt
    have hdeg : (1 : ℤ) + (-1 + n) = n := by ring
    rw [hdeg] at h2
    exact h1.trans (by simpa [hdeg] using h2)
  rw [hActInv]
  apply mul_left_cancel₀ hqt.2
  rw [hL, ← mul_assoc, mul_inv_cancel₀ hqt.2, one_mul]


private theorem sg1Act_left_assoc_Dq (hG1a : T_g_1a_weyl_and_action_basics_v1)
    (i : Fin 2) {V : Set G1Q} {rZ rTheta : ℝ}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {n d : ℤ} {Q : F1ZSym} {f : G1ModForm}
    (hQ : f1ZIsAnalytic n (g1Tube V rZ rTheta) Q)
    (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (g1Act (1 + n) (f1ZProd 1 n (g1OpDq i) Q) f)
      (g1Act 1 (g1OpDq i) (g1Act n Q f)) := by
  let U := g1Tube V rZ rTheta
  let W := g1ConeDom V
  have hU : IsOpen U := sg1IsOpen_g1Tube hV rZ rTheta
  have hW : IsOpen W := sg1IsOpen_g1ConeDom hV
  have hW0 : ∀ qt ∈ W, qt.2 ≠ 0 := fun _ h => h.2
  have hpi_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 i.succ) U :=
    fun x _ => sg1ProjP_analyticAt i.succ x
  -- Compute g1Act 1 (g1OpDq i) g
  have hActDq : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt),
      g1Act 1 (g1OpDq i) g r qt.1 qt.2 =
        if r = 0 then 0 else g1ModDq i (g1ModPiece g (r - 1)) qt := by
    intro g r qt
    have hcoeff : ∀ l h b0 b1 : ℕ,
        g1SymTaylorCoeff 1 (g1OpDq i) l h ![b0, b1] qt.1 =
          if l = 0 ∧ h = 0 ∧ ![b0, b1] = Pi.single i 1 then 1 else 0 := by
      intro l h b0 b1
      unfold g1SymTaylorCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases l with
      | zero =>
        have hp : f1ZPiece (g1OpDq i) (1 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.2 i.succ := by
          ext x; simp [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
        rw [hp]
        have hstepP : ∀ (j : Fin 3) (k : ℕ),
            (f1DP j)^[k] (fun x : F1PhasePt => x.2 i.succ) =
              if k = 0 then fun x => x.2 i.succ
              else if k = 1 ∧ j = i.succ then fun _ => 1 else fun _ => 0 := by
          intro j k
          cases k with
          | zero => simp
          | succ k =>
            cases k with
            | zero =>
              ext x; simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte, true_and]
              rw [sg1DP_coordP]
              split_ifs <;> rfl
            | succ k =>
              ext x; rw [Function.iterate_succ_apply]
              have h0 : f1DP j (fun y : F1PhasePt => y.2 i.succ) =
                  fun _ => if j = i.succ then (1 : ℂ) else 0 := funext (sg1DP_coordP j i.succ)
              rw [h0]; change (sg1DirD (sg1DirP j))^[k + 1] (fun _ => _) x = _
              rw [sg1DirD_iter_const]; simp
        rcases sg1Fin2_cases i with rfl | rfl
        · -- i = 0, i.succ = 1
          rw [hstepP 2 b1]
          by_cases hb1 : b1 = 0
          · subst hb1; simp only [↓reduceIte]
            rw [hstepP 1 b0]
            cases b0 with
            | zero =>
              simp only [↓reduceIte, Nat.factorial_zero]
              cases h with
              | zero => simp [funext_iff, Fin.forall_fin_succ]
              | succ h =>
                rw [Function.iterate_succ_apply]
                have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 (0 : Fin 2).succ) = fun _ => 0 :=
                  funext (sg1DY_coordP 0 1)
                rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
                rw [sg1DirD_iter_const]; simp
            | succ b0 =>
              cases b0 with
              | zero =>
                simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte]
                change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => (1 : ℂ)) _ = _
                rw [sg1DirD_iter_const]
                by_cases hh : h = 0
                · subst hh; simp [funext_iff, Fin.forall_fin_succ]
                · simp [hh]
              | succ b0 =>
                simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte,
                  Nat.reduceEqDiff, false_and]
                change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => (0 : ℂ)) _ = _
                rw [sg1DirD_iter_const]
                simp [funext_iff, Fin.forall_fin_succ]
          · have hne21 : (2 : Fin 3) ≠ (0 : Fin 2).succ := by decide
            simp only [hb1, hne21, and_false, ↓reduceIte]
            have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
              change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
            rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => (0 : ℂ)) _ = _
            rw [sg1DirD_iter_const]
            have hne : ![b0, b1] ≠ Pi.single (0 : Fin 2) 1 := by
              intro heq; have := congrFun heq 1; simp [hb1] at this
            simp [hne]
        · -- i = 1, i.succ = 2
          rw [hstepP 2 b1]
          cases b1 with
          | zero =>
            simp only [↓reduceIte]
            rw [hstepP 1 b0]
            have hne12 : (1 : Fin 3) ≠ (1 : Fin 2).succ := by decide
            by_cases hb0 : b0 = 0
            · subst hb0; simp only [↓reduceIte, Nat.factorial_zero]
              cases h with
              | zero => simp [funext_iff, Fin.forall_fin_succ]
              | succ h =>
                rw [Function.iterate_succ_apply]
                have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 (1 : Fin 2).succ) = fun _ => 0 :=
                  funext (sg1DY_coordP 0 2)
                rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
                rw [sg1DirD_iter_const]; simp
            · simp only [hb0, hne12, and_false, ↓reduceIte]
              change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]
              have hne : ![b0, 0] ≠ Pi.single (1 : Fin 2) 1 := by
                intro heq; have := congrFun heq 1; simp at this
              simp [hne]
          | succ b1 =>
            cases b1 with
            | zero =>
              simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, Fin.succ_one_eq_two,
                and_self]
              have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (1 : ℂ)) =
                  fun _ => if b0 = 0 then (1 : ℂ) else 0 :=
                funext (sg1DirD_iter_const (sg1DirP 1) b0 1)
              rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => _) _ = _
              rw [sg1DirD_iter_const]
              by_cases hb0 : b0 = 0 <;> by_cases hh : h = 0
              · subst hb0; subst hh; simp [funext_iff, Fin.forall_fin_succ]
              · simp [hb0, hh]
              · have hne : ![b0, 1] ≠ Pi.single (1 : Fin 2) 1 := by
                  intro heq; have := congrFun heq 0; simp [hb0] at this
                simp [hb0, hh, hne]
              · simp [hh]
            | succ b1 =>
              simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte,
                Nat.reduceEqDiff, false_and]
              have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
                change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
              rw [h1]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]
              have hne : ![b0, b1 + 2] ≠ Pi.single (1 : Fin 2) 1 := by
                intro heq; have := congrFun heq 1; simp at this
              simp [hne]
      | succ l =>
        have hp : f1ZPiece (g1OpDq i) (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
          ext x; simp only [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
          split_ifs with h1' h2'
          · omega
          · rfl
          · rfl
        rw [hp]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0
        rw [sg1DirD_iter_const]; simp
    unfold g1Act
    dsimp only
    cases r with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hcoeff, ↓reduceIte]
      have hne : ![0, 0] ≠ Pi.single i 1 := by
        intro heq; have := congrFun heq i; fin_cases i <;> simp at this
      simp [hne]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · have hsub1 : r + 1 + 1 - r - 0 - 0 = 2 := by omega
            have hsub2 : r + 1 - r - 0 - 0 = 1 := by omega
            rw [hsub1, hsub2, Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.sub_zero, Nat.sub_self, hcoeff, true_and, Function.iterate_zero, id_eq,
              Int.natCast_zero, sub_zero, zero_add, Nat.reduceAdd, Int.natCast_one]
            rcases sg1Fin2_cases i with rfl | rfl
            · have h01 : ![(0 : ℕ), 1] ≠ Pi.single (0 : Fin 2) 1 := by decide
              have h10 : ![(1 : ℕ), 0] = Pi.single (0 : Fin 2) 1 := by decide
              simp [h01, h10, g1ModIterQ]
            · have h01 : ![(0 : ℕ), 1] = Pi.single (1 : Fin 2) 1 := by decide
              have h10 : ![(1 : ℕ), 0] ≠ Pi.single (1 : Fin 2) 1 := by decide
              simp [h01, h10, g1ModIterQ]
          · intro h hh hne
            have hh1 : h = 1 := by have := Finset.mem_range.mp hh; omega
            refine Finset.sum_eq_zero fun b0 _ => ?_
            rw [hcoeff]; simp [hh1]
          · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
        · intro l _ hlne
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
          rw [hcoeff]; simp [hlne]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · intro r0 hr0 hr0ne
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
          Finset.sum_eq_zero fun b0 hb0 => ?_
        rw [hcoeff]
        have hnot : ¬ (l = 0 ∧ h = 0 ∧ ![b0, r + 1 - r0 - l - h - b0] = Pi.single i 1) := by
          rintro ⟨rfl, rfl, heq⟩
          have hsum : b0 + (r + 1 - r0 - 0 - 0 - b0) = 1 := by
            have h0 := congrFun heq 0; have h1 := congrFun heq 1
            rcases sg1Fin2_cases i with rfl | rfl <;> simp_all
          have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
          have hb0le : b0 ≤ r + 1 - r0 := by have := Finset.mem_range.mp hb0; omega
          omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
  -- Compute derivative of a(q) along q^i via f1DY i.succ
  have hModDq_coeff : ∀ (l h b0 b1 : ℕ) (qt : G1ModPt), qt ∈ W →
      g1ModDq i (fun x => g1SymTaylorCoeff n Q l h ![b0, b1] x.1) qt =
        ((h.factorial * b0.factorial * b1.factorial : ℂ))⁻¹ *
          (f1DY i.succ ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece Q (n - (l : ℤ)))))))
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) := by
    intro l h b0 b1 qt hqt
    let G : F1PhasePt → ℂ := (f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece Q (n - (l : ℤ)))))
    have hGA : AnalyticOnNhd ℂ G U :=
      sg1DirD_iter_analyticOnNhd (sg1DirY 0) h
        (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
          (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 (hQ.2.2.2.1 l).1))
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
    let emb : G1ModPt → F1PhasePt := fun x => (![0, x.1 0, x.1 1], ![1, 0, 0])
    have hemb_deriv : HasDerivAt (fun w : ℂ => emb (qt + w • sg1DirQ i)) (sg1DirY i.succ) 0 := by
      let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirY i.succ)
      have hM : HasDerivAt (fun w : ℂ => emb qt + M w) (M 1) 0 :=
        ((M.hasFDerivAt (x := 0)).const_add (emb qt)).hasDerivAt
      have hMeq : (fun w : ℂ => emb qt + M w) = fun w : ℂ => emb (qt + w • sg1DirQ i) := by
        ext w j
        · rcases sg1Fin2_cases i with rfl | rfl <;> fin_cases j <;> simp [emb, M, sg1DirY, sg1DirQ, Matrix.vecHead, Matrix.vecTail]
        · rcases sg1Fin2_cases i with rfl | rfl <;> fin_cases j <;> simp [emb, M, sg1DirY]
      have hM1 : M 1 = sg1DirY i.succ := by simp [M]
      rwa [hMeq, hM1] at hM
    have hL : HasDerivAt (fun w : ℂ => qt + w • sg1DirQ i) (sg1DirQ i) 0 := by
      let M : ℂ →L[ℂ] G1ModPt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (sg1DirQ i)
      have hM : HasDerivAt (fun w : ℂ => qt + M w) (M 1) 0 :=
        ((M.hasFDerivAt (x := 0)).const_add qt).hasDerivAt
      have hMeq : (fun w : ℂ => qt + M w) = fun w : ℂ => qt + w • sg1DirQ i := funext fun w => by simp [M]
      have hM1 : M 1 = sg1DirQ i := by simp [M]
      rwa [hMeq, hM1] at hM
    have hfA : AnalyticAt ℂ (fun x : G1ModPt => g1SymTaylorCoeff n Q l h ![b0, b1] x.1) qt :=
      (sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta n hQ l h ![b0, b1] qt.1 hqt.1).comp analyticAt_fst
    have h1 := sg1Deriv_comp (by simp) hfA.differentiableAt hL
    have h2 : deriv (fun w : ℂ =>
        ((h.factorial * b0.factorial * b1.factorial : ℂ))⁻¹ * G (emb (qt + w • sg1DirQ i))) 0 =
        ((h.factorial * b0.factorial * b1.factorial : ℂ))⁻¹ * f1DY i.succ G (emb qt) := by
      have hG := sg1Deriv_comp (by simp [emb]) (hGA _ hmem).differentiableAt hemb_deriv
      rw [deriv_const_mul_field, hG]
      rfl
    have heq_fn : (fun w : ℂ => g1SymTaylorCoeff n Q l h ![b0, b1] (qt + w • sg1DirQ i).1) =
        fun w : ℂ => ((h.factorial * b0.factorial * b1.factorial : ℂ))⁻¹ *
          G (emb (qt + w • sg1DirQ i)) := by
      ext w; rfl
    rw [heq_fn] at h1
    exact h1.symm.trans h2
  -- Compute Taylor coefficients of f1ZProd 1 n (g1OpDq i) Q
  have hprod_coeff : ∀ l h b0 b1 : ℕ, ∀ qt ∈ W,
      g1SymTaylorCoeff (1 + n) (f1ZProd 1 n (g1OpDq i) Q) l h ![b0, b1] qt.1 =
        (if i = 0 then (if b0 = 0 then 0 else g1SymTaylorCoeff n Q l h ![b0 - 1, b1] qt.1)
         else (if b1 = 0 then 0 else g1SymTaylorCoeff n Q l h ![b0, b1 - 1] qt.1)) +
        if l = 0 then 0 else g1ModDq i (fun x => g1SymTaylorCoeff n Q (l - 1) h ![b0, b1] x.1) qt := by
    intro l h b0 b1 qt hqt
    have hmem := sg1Embed_mem_g1Tube hrZ hrTheta hqt.1
    have hpiece : Set.EqOn (f1ZPiece (f1ZProd 1 n (g1OpDq i) Q) (1 + n - (l : ℤ)))
        (fun x : F1PhasePt => x.2 i.succ * f1ZPiece Q (n - (l : ℤ)) x +
          if l = 0 then 0 else sg1DirD (sg1DirY i.succ) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) x) U := fun x _ =>
      sg1ZProd_left_coordP i.succ n Q l x
    have hQ0 : AnalyticOnNhd ℂ (f1ZPiece Q (n - (l : ℤ))) U := (hQ.2.2.2.1 l).1
    have hA1 : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 i.succ * f1ZPiece Q (n - (l : ℤ)) x) U :=
      fun x hx => (hpi_anaU x hx).mul (hQ0 x hx)
    have hA2 : AnalyticOnNhd ℂ
        (fun x : F1PhasePt => if l = 0 then 0 else sg1DirD (sg1DirY i.succ) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) x) U := by
      by_cases hl : l = 0
      · simp only [hl, ↓reduceIte]; exact fun _ _ => analyticAt_const
      · simp only [hl, ↓reduceIte]; exact sg1DirD_analyticOnNhd (sg1DirY i.succ) (hQ.2.2.2.1 (l - 1)).1
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [sg1DY_eq, sg1DP_eq]
    have hadd1 := sg1DirD_iter_add (sg1DirP 2) b1 hU hA1 hA2
    have hadd2 := sg1DirD_iter_add (sg1DirP 1) b0 hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA1)
      (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA2)
    have hadd3 := sg1DirD_iter_add (sg1DirY 0) h hU
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA1))
      (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hA2))
    rw [sg1DirD_iter_congr (sg1DirY 0) h hU
      (sg1DirD_iter_congr (sg1DirP 1) b0 hU
        (sg1DirD_iter_congr (sg1DirP 2) b1 hU hpiece)) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hadd1) hmem,
      sg1DirD_iter_congr (sg1DirY 0) h hU hadd2 hmem, hadd3 hmem, mul_add]
    congr 1
    · -- First term: x.2 i.succ * Q_{n - l}
      rcases sg1Fin2_cases i with rfl | rfl
      · -- i = 0, x.2 1
        simp only [↓reduceIte, Fin.succ_zero_eq_one]
        have hp1_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 1) U := fun x _ => sg1ProjP_analyticAt 1 x
        have hm1 := sg1DirD_iter_mul_const_dir (sg1DirP 2) b1 hU hp1_anaU hQ0
          (fun x _ => by rw [← sg1DP_eq, sg1DP_coordP]; simp)
        have hQ2 : AnalyticOnNhd ℂ ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ)))) U :=
          sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0
        have hleib := sg1DirD_iter_leibniz (sg1DirP 1) b0 hU hp1_anaU hQ2
        have hp1der : ∀ k : ℕ, (sg1DirD (sg1DirP 1))^[k] (fun x : F1PhasePt => x.2 1) =
            if k = 0 then fun x => x.2 1 else if k = 1 then fun _ => 1 else fun _ => 0 := by
          intro k; cases k with
          | zero => simp
          | succ k => cases k with
            | zero => ext x; simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte]
                      change f1DP 1 (fun y : F1PhasePt => y.2 1) x = 1; rw [sg1DP_coordP]; simp
            | succ k => ext x; rw [Function.iterate_succ_apply]
                        have h1 : sg1DirD (sg1DirP 1) (fun y : F1PhasePt => y.2 1) = fun _ => 1 :=
                          funext fun y => by change f1DP 1 (fun z : F1PhasePt => z.2 1) y = 1; rw [sg1DP_coordP]; simp
                        rw [h1, sg1DirD_iter_const]; simp
        have hsim : Set.EqOn ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
            (fun x : F1PhasePt => x.2 1 * f1ZPiece Q (n - (l : ℤ)) x)))
            (fun x : F1PhasePt => x.2 1 * ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) x +
              if b0 = 0 then 0 else (b0 : ℂ) * ((sg1DirD (sg1DirP 1))^[b0 - 1] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) x) U := by
          intro x hx
          rw [sg1DirD_iter_congr (sg1DirP 1) b0 hU hm1 hx, hleib hx]
          cases b0 with
          | zero => simp
          | succ b0 =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have hrest : ∑ k ∈ Finset.range b0,
                (Nat.choose (b0 + 1) (k + 1 + 1) : ℂ) *
                  (sg1DirD (sg1DirP 1))^[k + 1 + 1] (fun y : F1PhasePt => y.2 1) x *
                  (sg1DirD (sg1DirP 1))^[b0 + 1 - (k + 1 + 1)]
                    ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ)))) x = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [hp1der (k + 2)]; simp
            rw [hrest, hp1der 0, hp1der 1]
            simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, one_mul,
              Nat.sub_zero, Nat.choose_one_right, one_ne_zero, mul_one, Nat.succ_ne_zero,
              Nat.add_sub_cancel]
            ring
        rw [sg1DirD_iter_congr (sg1DirY 0) h hU hsim hmem]
        have hY1 : AnalyticOnNhd ℂ (fun x : F1PhasePt =>
            x.2 1 * ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) x) U :=
          fun x hx => (hp1_anaU x hx).mul (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hQ2 x hx)
        have hY2 : AnalyticOnNhd ℂ (fun x : F1PhasePt =>
            if b0 = 0 then 0 else (b0 : ℂ) *
              ((sg1DirD (sg1DirP 1))^[b0 - 1] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) x) U := by
          by_cases hb0 : b0 = 0
          · simp only [hb0, ↓reduceIte]; exact fun _ _ => analyticAt_const
          · simp only [hb0, ↓reduceIte]
            exact fun x hx => analyticAt_const.mul
              (sg1DirD_iter_analyticOnNhd (sg1DirP 1) (b0 - 1) hQ2 x hx)
        rw [sg1DirD_iter_add (sg1DirY 0) h hU hY1 hY2 hmem]
        have hpart1 : (sg1DirD (sg1DirY 0))^[h]
            (fun x : F1PhasePt => x.2 1 * ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ))))) x)
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = 0 := by
          rw [sg1DirD_iter_mul_const_dir (sg1DirY 0) h hU hp1_anaU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hQ2) (fun x _ => sg1DY_coordP 0 1 x) hmem]
          simp
        rw [hpart1, zero_add]
        cases b0 with
        | zero =>
          simp only [↓reduceIte, sg1DirD_iter_const]
          simp
        | succ b0 =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [sg1DirD_iter_smul (sg1DirY 0) h ((b0 + 1 : ℕ) : ℂ) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hQ2) hmem]
          simp only [Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          have hne : ((b0 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b0
          field_simp [hne]
      · -- i = 1, x.2 2
        have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h1ne0, ↓reduceIte, Fin.succ_one_eq_two]
        have hp2_anaU : AnalyticOnNhd ℂ (fun x : F1PhasePt => x.2 2) U := fun x _ => sg1ProjP_analyticAt 2 x
        have hleib := sg1DirD_iter_leibniz (sg1DirP 2) b1 hU hp2_anaU hQ0
        have hp2der : ∀ k : ℕ, (sg1DirD (sg1DirP 2))^[k] (fun x : F1PhasePt => x.2 2) =
            if k = 0 then fun x => x.2 2 else if k = 1 then fun _ => 1 else fun _ => 0 := by
          intro k; cases k with
          | zero => simp
          | succ k => cases k with
            | zero => ext x; simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte]
                      change f1DP 2 (fun y : F1PhasePt => y.2 2) x = 1; rw [sg1DP_coordP]; simp
            | succ k => ext x; rw [Function.iterate_succ_apply]
                        have h1 : sg1DirD (sg1DirP 2) (fun y : F1PhasePt => y.2 2) = fun _ => 1 :=
                          funext fun y => by change f1DP 2 (fun z : F1PhasePt => z.2 2) y = 1; rw [sg1DP_coordP]; simp
                        rw [h1, sg1DirD_iter_const]; simp
        have hsim : Set.EqOn ((sg1DirD (sg1DirP 2))^[b1] (fun x : F1PhasePt => x.2 2 * f1ZPiece Q (n - (l : ℤ)) x))
            (fun x : F1PhasePt => x.2 2 * ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ)))) x +
              if b1 = 0 then 0 else (b1 : ℂ) * ((sg1DirD (sg1DirP 2))^[b1 - 1] (f1ZPiece Q (n - (l : ℤ)))) x) U := by
          intro x hx
          rw [hleib hx]
          cases b1 with
          | zero => simp
          | succ b1 =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have hrest : ∑ k ∈ Finset.range b1,
                (Nat.choose (b1 + 1) (k + 1 + 1) : ℂ) *
                  (sg1DirD (sg1DirP 2))^[k + 1 + 1] (fun y : F1PhasePt => y.2 2) x *
                  (sg1DirD (sg1DirP 2))^[b1 + 1 - (k + 1 + 1)] (f1ZPiece Q (n - (l : ℤ))) x = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [hp2der (k + 2)]; simp
            rw [hrest, hp2der 0, hp2der 1]
            simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, one_mul,
              Nat.sub_zero, Nat.choose_one_right, one_ne_zero, mul_one, Nat.succ_ne_zero,
              Nat.add_sub_cancel]
            ring
        rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hsim) hmem]
        have hP1A : AnalyticOnNhd ℂ (fun x : F1PhasePt =>
            x.2 2 * ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ)))) x) U :=
          fun x hx => (hp2_anaU x hx).mul (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0 x hx)
        have hP2A : AnalyticOnNhd ℂ (fun x : F1PhasePt =>
            if b1 = 0 then 0 else (b1 : ℂ) * ((sg1DirD (sg1DirP 2))^[b1 - 1] (f1ZPiece Q (n - (l : ℤ)))) x) U := by
          by_cases hb1 : b1 = 0
          · simp only [hb1, ↓reduceIte]; exact fun _ _ => analyticAt_const
          · simp only [hb1, ↓reduceIte]
            exact fun x hx => analyticAt_const.mul
              (sg1DirD_iter_analyticOnNhd (sg1DirP 2) (b1 - 1) hQ0 x hx)
        rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_add (sg1DirP 1) b0 hU hP1A hP2A) hmem,
          sg1DirD_iter_add (sg1DirY 0) h hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hP1A)
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 hP2A) hmem]
        have hpart1 : (sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0]
            (fun x : F1PhasePt => x.2 2 * ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - (l : ℤ)))) x))
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = 0 := by
          have hm1 := sg1DirD_iter_mul_const_dir (sg1DirP 1) b0 hU hp2_anaU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0) (fun x _ => by rw [← sg1DP_eq, sg1DP_coordP]; simp)
          rw [sg1DirD_iter_congr (sg1DirY 0) h hU hm1 hmem,
            sg1DirD_iter_mul_const_dir (sg1DirY 0) h hU hp2_anaU
              (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0 (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0))
              (fun x _ => sg1DY_coordP 0 2 x) hmem]
          simp
        rw [hpart1, zero_add]
        cases b1 with
        | zero =>
          simp only [↓reduceIte]
          have h1 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun x => by rw [sg1DirD_iter_const]; simp
          rw [h1, sg1DirD_iter_const]; simp
        | succ b1 =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hs1 := sg1DirD_iter_smul (sg1DirP 1) b0 ((b1 + 1 : ℕ) : ℂ) hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0)
          rw [sg1DirD_iter_congr (sg1DirY 0) h hU hs1 hmem,
            sg1DirD_iter_smul (sg1DirY 0) h ((b1 + 1 : ℕ) : ℂ) hU
              (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
                (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQ0)) hmem]
          simp only [Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          have hne : ((b1 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b1
          field_simp [hne]
    · -- Second term: if l = 0 then 0 else ∂_{q^i} a_{l-1, h, β}
      by_cases hl : l = 0
      · simp only [hl, ↓reduceIte]
        have h1 : (sg1DirD (sg1DirP 2))^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun x => by rw [sg1DirD_iter_const]; simp
        have h2 : (sg1DirD (sg1DirP 1))^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun x => by rw [sg1DirD_iter_const]; simp
        rw [h1, h2, sg1DirD_iter_const]; simp
      · simp only [hl, ↓reduceIte]
        have hmc := hModDq_coeff (l - 1) h b0 b1 qt hqt
        unfold g1SymTaylorCoeff at hmc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg1DY_eq, sg1DP_eq] at hmc
        rw [hmc]
        congr 1
        have hQm : AnalyticOnNhd ℂ (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))) U := (hQ.2.2.2.1 (l - 1)).1
        have hc1 : Set.EqOn ((sg1DirD (sg1DirP 2))^[b1] (sg1DirD (sg1DirY i.succ) (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))
            (sg1DirD (sg1DirY i.succ) ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))) U := by
          simpa [Function.iterate_one] using sg1DirD_iter_comm (sg1DirP 2) (sg1DirY i.succ) b1 1 hU hQm
        have hc2 : Set.EqOn ((sg1DirD (sg1DirP 1))^[b0] (sg1DirD (sg1DirY i.succ) ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))))
            (sg1DirD (sg1DirY i.succ) ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1] (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))) U := by
          simpa [Function.iterate_one] using sg1DirD_iter_comm (sg1DirP 1) (sg1DirY i.succ) b0 1 hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQm)
        have hc3 : Set.EqOn ((sg1DirD (sg1DirY 0))^[h] (sg1DirD (sg1DirY i.succ) ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
            (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ)))))))
            (sg1DirD (sg1DirY i.succ) ((sg1DirD (sg1DirY 0))^[h] ((sg1DirD (sg1DirP 1))^[b0] ((sg1DirD (sg1DirP 2))^[b1]
            (f1ZPiece Q (n - ((l - 1 : ℕ) : ℤ))))))) U := by
          simpa [Function.iterate_one] using sg1DirD_iter_comm (sg1DirY 0) (sg1DirY i.succ) h 1 hU
            (sg1DirD_iter_analyticOnNhd (sg1DirP 1) b0
              (sg1DirD_iter_analyticOnNhd (sg1DirP 2) b1 hQm))
        rw [sg1DirD_iter_congr (sg1DirY 0) h hU (sg1DirD_iter_congr (sg1DirP 1) b0 hU hc1) hmem,
          sg1DirD_iter_congr (sg1DirY 0) h hU hc2 hmem, hc3 hmem]
  -- Helper: g1ModDq i commutes with g1WeylZ^[h] (t^s * ·)
  have hDq_Z : ∀ (h : ℕ) (s : ℤ) (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g W →
      ∀ qt ∈ W, g1ModDq i (g1WeylZ^[h] (fun x => x.2 ^ s * g x)) qt =
        (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModDq i g x)) qt := by
    intro h s g hg
    have hcommZ : ∀ (k : ℕ) (u : G1ModPt → ℂ), AnalyticOnNhd ℂ u W →
        Set.EqOn (g1ModDq i (g1WeylZ^[k] u)) (g1WeylZ^[k] (g1ModDq i u)) W := by
      intro k
      induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih =>
        intro u hu qt hqt
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change g1WeylDq i (g1WeylZ (g1WeylZ^[k] u)) qt = _
        rw [(hG1a.1 W _ hW hW0 (sg1WeylZ_iter_analyticOnNhd k hW0 hu) qt hqt).2.1 i]
        exact sg1WeylZ_congr hW (ih u hu) hqt
    intro qt hqt
    have hts : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s * g x) W := fun x hx =>
      (sg1Snd_zpow_analyticAt s (hW0 x hx)).mul (hg x hx)
    rw [hcommZ h _ hts hqt]
    refine sg1WeylZ_iter_congr h hW (fun x hx => ?_) hqt
    change sg1DirD (sg1DirQ i) (fun y : G1ModPt => y.2 ^ s * g y) x = _
    have h1 : DifferentiableAt ℂ (fun y : G1ModPt => y.2 ^ s) x :=
      (sg1Snd_zpow_analyticAt s (hW0 x hx)).differentiableAt
    have h2 : DifferentiableAt ℂ g x := (hg x hx).differentiableAt
    rw [sg1DirD_mul (sg1DirQ i) h1 h2]
    have hts0 : sg1DirD (sg1DirQ i) (fun y : G1ModPt => y.2 ^ s) x = 0 :=
      sg1DirD_of_const_along (sg1DirQ i) fun w => by simp [sg1DirQ]
    rw [hts0, sg1ModDq_eq]; ring
  -- Now compare LHS and RHS at drop r
  intro r qt hqt
  rw [hActDq (g1Act n Q f) r qt]
  cases r with
  | zero =>
    simp only [↓reduceIte]
    unfold g1Act
    dsimp only
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hprod_coeff 0 0 0 0 qt hqt,
      ↓reduceIte, add_zero, ite_self, zero_mul]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    -- Expand RHS = g1ModDq i (g1Act n Q f r) qt by product rule
    have hTermA : ∀ r0 l h b0 : ℕ,
        AnalyticOnNhd ℂ (fun x : G1ModPt =>
          g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] x.1 *
            (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) x) W := fun r0 l h b0 x hx =>
      ((sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta n hQ l h _ x.1 hx.1).comp analyticAt_fst).mul
        (sg1WeylZ_iter_analyticOnNhd h hW0 (fun y hy =>
          (sg1Snd_zpow_analyticAt _ (hW0 y hy)).mul
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 1) _
              (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) y hy)) x hx)
    have hRHS : g1ModDq i (g1ModPiece (g1Act n Q f) r) qt =
        (∑ r0 ∈ Finset.range (r + 1),
          ∑ l ∈ Finset.range (r + 1 - r0),
            ∑ h ∈ Finset.range (r + 1 - r0 - l),
              ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
                g1ModDq i (fun x => g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] x.1) qt *
                  (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                    g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) qt) +
        (∑ r0 ∈ Finset.range (r + 1),
          ∑ l ∈ Finset.range (r + 1 - r0),
            ∑ h ∈ Finset.range (r + 1 - r0 - l),
              ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
                g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
                  (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                    g1ModIterQ (if i = 0 then ![b0 + 1, r - r0 - l - h - b0]
                      else ![b0, r - r0 - l - h - b0 + 1]) (g1ModPiece f r0) y)) qt) := by
      change sg1DirD (sg1DirQ i) (fun x => g1Act n Q f r x.1 x.2) qt = _
      unfold g1Act
      dsimp only
      rw [sg1DirD_finset_sum _ _ _ (fun r0 _ => DifferentiableAt.fun_sum fun l _ =>
        DifferentiableAt.fun_sum fun h _ => DifferentiableAt.fun_sum fun b0 _ =>
          (hTermA r0 l h b0 qt hqt).differentiableAt)]
      have hinner : ∀ r0 : ℕ,
          sg1DirD (sg1DirQ i) (fun x : G1ModPt =>
            ∑ l ∈ Finset.range (r + 1 - r0), ∑ h ∈ Finset.range (r + 1 - r0 - l),
              ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
                g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] x.1 *
                  (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                    g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) x) qt =
          ∑ l ∈ Finset.range (r + 1 - r0), ∑ h ∈ Finset.range (r + 1 - r0 - l),
            ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
              (g1ModDq i (fun x => g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] x.1) qt *
                (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) y)) qt +
               g1SymTaylorCoeff n Q l h ![b0, r - r0 - l - h - b0] qt.1 *
                (g1WeylZ^[h] (fun y => y.2 ^ (n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ (if i = 0 then ![b0 + 1, r - r0 - l - h - b0]
                    else ![b0, r - r0 - l - h - b0 + 1]) (g1ModPiece f r0) y)) qt) := by
        intro r0
        rw [sg1DirD_finset_sum _ _ _ (fun l _ => DifferentiableAt.fun_sum fun h _ =>
          DifferentiableAt.fun_sum fun b0 _ => (hTermA r0 l h b0 qt hqt).differentiableAt)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sg1DirD_finset_sum _ _ _ (fun h _ => DifferentiableAt.fun_sum fun b0 _ =>
          (hTermA r0 l h b0 qt hqt).differentiableAt)]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [sg1DirD_finset_sum _ _ _ (fun b0 _ => (hTermA r0 l h b0 qt hqt).differentiableAt)]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        let b1 := r - r0 - l - h - b0
        let s : ℤ := n - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
        have hqA : AnalyticOnNhd ℂ (g1ModIterQ ![b0, b1] (g1ModPiece f r0)) W :=
          sg1DirD_iter_analyticOnNhd (sg1DirQ 1) b1
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1)
        have h1 : DifferentiableAt ℂ (fun x : G1ModPt => g1SymTaylorCoeff n Q l h ![b0, b1] x.1) qt :=
          ((sg1SymTaylorCoeff_analyticOnNhd hrZ hrTheta n hQ l h ![b0, b1] qt.1 hqt.1).comp
            analyticAt_fst).differentiableAt
        have h2 : DifferentiableAt ℂ
            (g1WeylZ^[h] (fun y => y.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) y)) qt :=
          (sg1WeylZ_iter_analyticOnNhd h hW0 (fun y hy =>
            (sg1Snd_zpow_analyticAt s (hW0 y hy)).mul (hqA y hy)) qt hqt).differentiableAt
        rw [sg1DirD_mul (sg1DirQ i) h1 h2]
        congr 1
        congr 1
        change g1ModDq i (g1WeylZ^[h] (fun y => y.2 ^ s * g1ModIterQ ![b0, b1] (g1ModPiece f r0) y)) qt = _
        rw [hDq_Z h s _ hqA qt hqt]
        refine sg1WeylZ_iter_congr h hW (fun x hx => ?_) hqt
        congr 1
        rcases sg1Fin2_cases i with rfl | rfl
        · simp only [↓reduceIte]
          unfold g1ModIterQ
          have hc := sg1DirD_iter_comm (sg1DirQ 0) (sg1DirQ 1) 1 b1 hW
            (sg1DirD_iter_analyticOnNhd (sg1DirQ 0) b0 (hf.2.2.2.1 r0).1) hx
          simp only [Function.iterate_one] at hc
          change sg1DirD (sg1DirQ 0) ((sg1DirD (sg1DirQ 1))^[b1] ((sg1DirD (sg1DirQ 0))^[b0] (g1ModPiece f r0))) x = _
          rw [hc]
          refine sg1DirD_iter_congr (sg1DirQ 1) b1 hW (fun y _ => ?_) hx
          exact (Function.iterate_succ_apply' (sg1DirD (sg1DirQ 0)) b0 (g1ModPiece f r0)).symm ▸ rfl
        · have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h1ne0, ↓reduceIte]
          unfold g1ModIterQ
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact congrFun (Function.iterate_succ_apply' (g1ModDq 1) b1 ((g1ModDq 0)^[b0] (g1ModPiece f r0))).symm x
      simp_rw [hinner, Finset.sum_add_distrib]
    rw [hRHS]
    -- Split LHS via hprod_coeff into Sum1 (β shift) + Sum2 (l shift)
    unfold g1Act
    dsimp only
    simp_rw [hprod_coeff _ _ _ _ qt hqt, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · -- Match Sum2 (l shift): l = l' + 1 on LHS vs l' on RHS
      rw [Finset.sum_range_succ]
      have htop_r0 : ∑ l ∈ Finset.range (r + 1 + 1 - (r + 1)),
          ∑ h ∈ Finset.range (r + 1 + 1 - (r + 1) - l),
            ∑ b0 ∈ Finset.range (r + 1 + 1 - (r + 1) - l - h),
              (if l = 0 then 0 else g1ModDq i (fun x =>
                  g1SymTaylorCoeff n Q (l - 1) h ![b0, r + 1 - (r + 1) - l - h - b0] x.1) qt) *
                (g1WeylZ^[h] (fun y => y.2 ^ (1 + n - (l : ℤ) -
                  ((b0 + (r + 1 - (r + 1) - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + 1 - (r + 1) - l - h - b0] (g1ModPiece f (r + 1)) y)) qt = 0 := by
        simp
      rw [htop_r0, add_zero]
      refine Finset.sum_congr rfl fun r0 hr0 => ?_
      have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
      have hsub : r + 1 + 1 - r0 = (r + 1 - r0) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : (r + 1 - r0) + 1 - (l + 1) = r + 1 - r0 - l := by omega
      have h2 : r + 1 - r0 - (l + 1) = r - r0 - l := by omega
      have h3 : (1 : ℤ) + n - ((l + 1 : ℕ) : ℤ) = n - (l : ℤ) := by push_cast; ring
      simp_rw [h1, h2, h3]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    · -- Match Sum1 (β shift): b0 = b0' + 1 (if i = 0) or b1 = b1' + 1 (if i = 1)
      rw [Finset.sum_range_succ]
      have htop_r0 : ∑ l ∈ Finset.range (r + 1 + 1 - (r + 1)),
          ∑ h ∈ Finset.range (r + 1 + 1 - (r + 1) - l),
            ∑ b0 ∈ Finset.range (r + 1 + 1 - (r + 1) - l - h),
              (if i = 0 then (if b0 = 0 then 0 else
                  g1SymTaylorCoeff n Q l h ![b0 - 1, r + 1 - (r + 1) - l - h - b0] qt.1)
               else (if r + 1 - (r + 1) - l - h - b0 = 0 then 0 else
                  g1SymTaylorCoeff n Q l h ![b0, r + 1 - (r + 1) - l - h - b0 - 1] qt.1)) *
                (g1WeylZ^[h] (fun y => y.2 ^ (1 + n - (l : ℤ) -
                  ((b0 + (r + 1 - (r + 1) - l - h - b0) : ℕ) : ℤ)) *
                  g1ModIterQ ![b0, r + 1 - (r + 1) - l - h - b0] (g1ModPiece f (r + 1)) y)) qt = 0 := by
        simp
      rw [htop_r0, add_zero]
      refine Finset.sum_congr rfl fun r0 hr0 => ?_
      have hr0le : r0 ≤ r := by have := Finset.mem_range.mp hr0; omega
      have hsub_l : r + 1 + 1 - r0 = (r + 1 - r0) + 1 := by omega
      rw [hsub_l, Finset.sum_range_succ]
      have htop_l : ∑ h ∈ Finset.range ((r + 1 - r0) + 1 - (r + 1 - r0)),
          ∑ b0 ∈ Finset.range ((r + 1 - r0) + 1 - (r + 1 - r0) - h),
            (if i = 0 then (if b0 = 0 then 0 else
                g1SymTaylorCoeff n Q (r + 1 - r0) h ![b0 - 1, r + 1 - r0 - (r + 1 - r0) - h - b0] qt.1)
             else (if r + 1 - r0 - (r + 1 - r0) - h - b0 = 0 then 0 else
                g1SymTaylorCoeff n Q (r + 1 - r0) h ![b0, r + 1 - r0 - (r + 1 - r0) - h - b0 - 1] qt.1)) *
              (g1WeylZ^[h] (fun y => y.2 ^ (1 + n - ((r + 1 - r0 : ℕ) : ℤ) -
                ((b0 + (r + 1 - r0 - (r + 1 - r0) - h - b0) : ℕ) : ℤ)) *
                g1ModIterQ ![b0, r + 1 - r0 - (r + 1 - r0) - h - b0] (g1ModPiece f r0) y)) qt = 0 := by
        have h1 : (r + 1 - r0) + 1 - (r + 1 - r0) = 1 := by omega
        have h2 : r + 1 - r0 - (r + 1 - r0) = 0 := by omega
        rw [h1, h2]; simp
      rw [htop_l, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlle : l ≤ r - r0 := by have := Finset.mem_range.mp hl; omega
      have hsub_h : (r + 1 - r0) + 1 - l = (r + 1 - r0 - l) + 1 := by omega
      rw [hsub_h, Finset.sum_range_succ]
      have htop_h : ∑ b0 ∈ Finset.range ((r + 1 - r0 - l) + 1 - (r + 1 - r0 - l)),
          (if i = 0 then (if b0 = 0 then 0 else
              g1SymTaylorCoeff n Q l (r + 1 - r0 - l) ![b0 - 1, r + 1 - r0 - l - (r + 1 - r0 - l) - b0] qt.1)
           else (if r + 1 - r0 - l - (r + 1 - r0 - l) - b0 = 0 then 0 else
              g1SymTaylorCoeff n Q l (r + 1 - r0 - l) ![b0, r + 1 - r0 - l - (r + 1 - r0 - l) - b0 - 1] qt.1)) *
            (g1WeylZ^[r + 1 - r0 - l] (fun y => y.2 ^ (1 + n - (l : ℤ) -
              ((b0 + (r + 1 - r0 - l - (r + 1 - r0 - l) - b0) : ℕ) : ℤ)) *
              g1ModIterQ ![b0, r + 1 - r0 - l - (r + 1 - r0 - l) - b0] (g1ModPiece f r0) y)) qt = 0 := by
        have h1 : (r + 1 - r0 - l) + 1 - (r + 1 - r0 - l) = 1 := by omega
        have h2 : r + 1 - r0 - l - (r + 1 - r0 - l) = 0 := by omega
        rw [h1, h2]; simp
      rw [htop_h, add_zero]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhle : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
      have hsub_b : (r + 1 - r0 - l) + 1 - h = (r + 1 - r0 - l - h) + 1 := by omega
      rw [hsub_b]
      rcases sg1Fin2_cases i with rfl | rfl
      · -- i = 0: shift b0 = b0' + 1 via sum_range_succ'
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun b0 hb0 => ?_
        have hb0le : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
        have h1 : r + 1 - r0 - l - h - (b0 + 1) = r - r0 - l - h - b0 := by omega
        have h2 : (1 : ℤ) + n - (l : ℤ) - (((b0 + 1) + (r - r0 - l - h - b0) : ℕ) : ℤ) =
            n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ) := by push_cast; ring
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1, h2]
      · -- i = 1: drop top b0 = r + 1 - r0 - l - h via sum_range_succ
        have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
        rw [Finset.sum_range_succ]
        have htop_b0 : (if (1 : Fin 2) = 0 then (if r + 1 - r0 - l - h = 0 then 0 else
              g1SymTaylorCoeff n Q l h ![r + 1 - r0 - l - h - 1, r + 1 - r0 - l - h - (r + 1 - r0 - l - h)] qt.1)
            else (if r + 1 - r0 - l - h - (r + 1 - r0 - l - h) = 0 then 0 else
              g1SymTaylorCoeff n Q l h ![r + 1 - r0 - l - h, r + 1 - r0 - l - h - (r + 1 - r0 - l - h) - 1] qt.1)) *
            (g1WeylZ^[h] (fun y => y.2 ^ (1 + n - (l : ℤ) -
              ((r + 1 - r0 - l - h + (r + 1 - r0 - l - h - (r + 1 - r0 - l - h)) : ℕ) : ℤ)) *
              g1ModIterQ ![r + 1 - r0 - l - h, r + 1 - r0 - l - h - (r + 1 - r0 - l - h)]
                (g1ModPiece f r0) y)) qt = 0 := by
          simp [h1ne0]
        rw [htop_b0, add_zero]
        refine Finset.sum_congr rfl fun b0 hb0 => ?_
        have hb0le : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
        have h1 : r + 1 - r0 - l - h - b0 = (r - r0 - l - h - b0) + 1 := by omega
        have h2 : (1 : ℤ) + n - (l : ℤ) - ((b0 + ((r - r0 - l - h - b0) + 1) : ℕ) : ℤ) =
            n - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ) := by push_cast; ring
        simp only [h1ne0, ↓reduceIte, h1, Nat.succ_ne_zero, Nat.add_sub_cancel, h2]


private theorem sg1Standard_presentation (hG1a : T_g_1a_weyl_and_action_basics_v1)
    {V : Set G1Q} (hV : IsOpen V) :
    let W := g1ConeDom V
    g1ModIsAnalytic 0 W g1ModGen ∧
    g1ModEqOn W (g1Act 1 g1OpP0 g1ModGen) g1ModZero ∧
    (∀ i : Fin 2, g1ModEqOn W (g1Act 1 (g1OpDq i) g1ModGen) g1ModZero) ∧
    (∀ qt ∈ W, g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 0 qt.1 qt.2 = 0 ∧
      g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 1 qt.1 qt.2 = -(1 / 2 : ℂ) ∧
      ∀ r : ℕ, 2 ≤ r → g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen r qt.1 qt.2 = 0) := by
  let W := g1ConeDom V
  have hGenA : g1ModIsAnalytic 0 W g1ModGen := by
    refine ⟨sg1IsOpen_g1ConeDom hV, sg1IsConic_g1ConeDom V, fun _ h => h.2, ?_, ?_⟩
    · intro r
      cases r with
      | zero =>
        have h0 : g1ModPiece g1ModGen 0 = fun _ => (1 : ℂ) := rfl
        rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      | succ r =>
        have h0 : g1ModPiece g1ModGen (r + 1) = fun _ => (0 : ℂ) := rfl
        rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    · intro K _ _
      refine ⟨1, 1, zero_le_one, zero_lt_one, fun r qt _ => ?_⟩
      cases r with
      | zero => simp [g1ModGen]
      | succ r => simp only [g1ModGen, Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
  -- Compute g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g r explicitly
  have hZDz_coeff : ∀ l h b0 b1 : ℕ, ∀ q : G1Q,
      g1SymTaylorCoeff 1 (f1ZProd 0 1 g1OpZ g1OpDz) l h ![b0, b1] q =
        if l = 0 ∧ h = 1 ∧ b0 = 0 ∧ b1 = 0 then 1 else 0 := by
    intro l h b0 b1 q
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    cases l with
    | zero =>
      have hp : f1ZPiece (f1ZProd 0 1 g1OpZ g1OpDz) (1 - ((0 : ℕ) : ℤ)) =
          fun x : F1PhasePt => x.1 0 * x.2 0 := by
        ext x; simp [f1ZPiece, sg1OpZ_Dz_prod]
      rw [hp]
      have hind2 : ∀ x : F1PhasePt, f1DP 2 (fun y : F1PhasePt => y.1 0 * y.2 0) x = 0 :=
        fun x => sg1DirD_of_const_along (sg1DirP 2) fun w => by simp [sg1DirP]
      have hind1 : ∀ x : F1PhasePt, f1DP 1 (fun y : F1PhasePt => y.1 0 * y.2 0) x = 0 :=
        fun x => sg1DirD_of_const_along (sg1DirP 1) fun w => by simp [sg1DirP]
      cases b1 with
      | succ b1 =>
        rw [Function.iterate_succ_apply]
        have hz : f1DP 2 (fun y : F1PhasePt => y.1 0 * y.2 0) = fun _ => 0 := funext hind2
        rw [hz]
        have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
          change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
        rw [h1, h2]
        change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
        rw [sg1DirD_iter_const]; simp
      | zero =>
        simp only [Function.iterate_zero, id_eq, and_true]
        cases b0 with
        | succ b0 =>
          rw [Function.iterate_succ_apply]
          have hz : f1DP 1 (fun y : F1PhasePt => y.1 0 * y.2 0) = fun _ => 0 := funext hind1
          rw [hz]
          have h1 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h1]
          change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
          rw [sg1DirD_iter_const]; simp
        | zero =>
          simp only [Function.iterate_zero, id_eq, and_true]
          have hy0 : f1DY 0 (fun y : F1PhasePt => y.1 0 * y.2 0) = fun y => y.2 0 := by
            ext y
            have := sg1IterY_y0_mul_p0 ![1, 0, 0] y
            simpa [f1IterY] using this
          cases h with
          | zero => simp
          | succ h =>
            cases h with
            | zero =>
              simp only [Nat.reduceAdd, Function.iterate_one, hy0, Nat.factorial_one,
                Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, ↓reduceIte,
                and_self, Matrix.cons_val_zero]
            | succ h =>
              rw [Function.iterate_succ_apply, hy0, Function.iterate_succ_apply]
              have hz : f1DY 0 (fun y : F1PhasePt => y.2 0) = fun _ => 0 := funext (sg1DY_coordP 0 0)
              rw [hz]
              change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
              rw [sg1DirD_iter_const]; simp
    | succ l =>
      have hp : f1ZPiece (f1ZProd 0 1 g1OpZ g1OpDz) (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
        ext x; simp only [f1ZPiece, sg1OpZ_Dz_prod, show ¬ (1 - ((l + 1 : ℕ) : ℤ) = 1) by omega, ↓reduceIte]
      rw [hp]
      have h1 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
        change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
      have h2 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
        change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
      rw [h1, h2]
      change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _
      rw [sg1DirD_iter_const]; simp
  have hZDz_act : ∀ (g : G1ModForm) (r : ℕ) (qt : G1ModPt),
      g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g r qt.1 qt.2 =
        if r = 0 then 0 else g1WeylZ (g1WeylDz (g1ModPiece g (r - 1))) qt := by
    intro g r qt
    unfold g1Act
    dsimp only
    cases r with
    | zero => simp [hZDz_coeff]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · have h1 : r + 1 + 1 - r - 0 - 1 = 1 := by omega
            have h2 : r + 1 - r - 0 - 1 = 0 := by omega
            rw [h1, h2]
            simp only [Finset.sum_range_one, Nat.sub_zero, hZDz_coeff, and_self,
              ↓reduceIte, one_mul, Int.natCast_zero, zero_add, sub_zero, zpow_one,
              Function.iterate_one, g1ModIterQ]
            rfl
          · intro h hh hne
            have hh0 : h = 0 := by have := Finset.mem_range.mp hh; omega
            exact Finset.sum_eq_zero fun b0 _ => by rw [hZDz_coeff]; simp [hh0]
          · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
        · intro l _ hlne
          exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => by rw [hZDz_coeff]; simp [hlne]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · intro r0 hr0 hr0ne
        refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h hh =>
          Finset.sum_eq_zero fun b0 hb0 => ?_
        rw [hZDz_coeff]
        have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
        have hlle : l ≤ r + 1 - r0 := by have := Finset.mem_range.mp hl; omega
        have hhle : h ≤ r + 1 - r0 - l := by have := Finset.mem_range.mp hh; omega
        have hb0le : b0 ≤ r + 1 - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
        have hnot : ¬ (l = 0 ∧ h = 1 ∧ b0 = 0 ∧ r + 1 - r0 - l - h - b0 = 0) := by omega
        simp [hnot]
      · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
  have hZDz_gen : ∀ qt ∈ W,
      g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 0 qt.1 qt.2 = 0 ∧
      g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 1 qt.1 qt.2 = -(1 / 2 : ℂ) ∧
      ∀ r : ℕ, 2 ≤ r → g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen r qt.1 qt.2 = 0 := by
    intro qt hqt
    refine ⟨by rw [hZDz_act]; simp, ?_, ?_⟩
    · rw [hZDz_act]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      have h1 : g1ModPiece g1ModGen 0 = fun _ => (1 : ℂ) := rfl
      rw [h1]
      have hrel := (hG1a.1 W (fun _ => (1 : ℂ)) (sg1IsOpen_g1ConeDom hV) (fun _ h => h.2) (fun _ _ => analyticAt_const) qt hqt).2.2.2.2
      unfold g1WeylP0 at hrel
      have hdt0 : g1ModDt (fun _ : G1ModPt => (1 : ℂ)) qt = 0 := sg1DirD_const sg1DirT 1 qt
      rw [hdt0, mul_zero] at hrel
      linear_combination hrel
    · intro r hr
      rw [hZDz_act]
      have hrne : r ≠ 0 := by omega
      have hrmne : r - 1 ≠ 0 := by omega
      simp only [hrne, ↓reduceIte]
      have h0 : g1ModPiece g1ModGen (r - 1) = fun _ => (0 : ℂ) := funext fun _ => by simp [g1ModPiece, g1ModGen, hrmne]
      rw [h0]
      have hz : g1WeylDz (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := funext fun _ => by simp [g1WeylDz]
      rw [hz]; simp [g1WeylZ, g1ModDt]
  -- Compute g1Act 1 g1OpP0 g r = if r = 0 then 0 else g1WeylP0 (g (r - 1))
  have hP0_act_gen : g1ModEqOn W (g1Act 1 g1OpP0 g1ModGen) g1ModZero := by
    intro r qt hqt
    have hZDz_A : f1ZIsAnalytic 1 (g1Tube V 1 1) (f1ZProd 0 1 g1OpZ g1OpDz) := by
      refine ⟨fun d hd _ _ => by rw [sg1OpZ_Dz_prod]; split_ifs <;> first | rfl | omega,
        sg1IsOpen_g1Tube hV 1 1, sg1IsConic_g1Tube V 1 1, ?_, ?_⟩
      · intro k; cases k with
        | zero =>
          have h0 : f1Piece (f1ToDrop 1 (f1ZProd 0 1 g1OpZ g1OpDz)) 0 = fun q => q.1 0 * q.2 0 := by
            ext q; simp [f1Piece, f1ToDrop, sg1OpZ_Dz_prod]
          rw [h0]
          exact ⟨fun q _ => (sg1ProjY_analyticAt 0 q).mul
            (sg1ProjP_analyticAt 0 q),
            fun q _ c _ => by simp [Pi.smul_apply, smul_eq_mul]; ring⟩
        | succ k =>
          have h0 : f1Piece (f1ToDrop 1 (f1ZProd 0 1 g1OpZ g1OpDz)) (k + 1) = fun _ => 0 := by
            ext q; simp only [f1Piece, f1ToDrop, sg1OpZ_Dz_prod]; split_ifs <;> first | rfl | omega
          rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K hK _
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
          (((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)).continuousOn
        refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun k q hq => ?_⟩
        cases k with
        | zero =>
          simp only [f1ToDrop, Int.natCast_zero, sub_zero, sg1OpZ_Dz_prod, ↓reduceIte,
            one_pow, mul_one, Nat.factorial_zero, Nat.cast_one]
          exact (hM q hq).trans (le_max_left M 0)
        | succ k =>
          have h0 : f1ToDrop 1 (f1ZProd 0 1 g1OpZ g1OpDz) (k + 1) q.1 q.2 = 0 := by
            simp only [f1ToDrop, sg1OpZ_Dz_prod, show ¬ (1 - ((k + 1 : ℕ) : ℤ) = 1) by omega, ↓reduceIte]
          rw [h0, norm_zero]; positivity
    have hHalf_A : f1ZIsAnalytic 1 (g1Tube V 1 1) (f1ZSmul (1 / 2 : ℂ) f1ZOne) := by
      refine ⟨fun d hd _ _ => by
          simp only [f1ZSmul, f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega, ↓reduceIte, mul_zero],
        sg1IsOpen_g1Tube hV 1 1, sg1IsConic_g1Tube V 1 1, ?_, ?_⟩
      · intro k; cases k with
        | zero =>
          have h0 : f1Piece (f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) 0 = fun _ => 0 := by
            ext q; simp [f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop]
          rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
        | succ k => cases k with
          | zero =>
            have h0 : f1Piece (f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) 1 = fun _ => (1 / 2 : ℂ) := by
              ext q; simp [f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
            rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
          | succ k =>
            have h0 : f1Piece (f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) (k + 2) = fun _ => 0 := by
              ext q; simp only [f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
              split_ifs with h1' h2'
              · omega
              · simp
              · simp
            rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K _ _
        refine ⟨1, 1, zero_le_one, zero_lt_one, fun k q _ => ?_⟩
        cases k with
        | zero => simp [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop]
        | succ k => cases k with
          | zero => simp only [f1ToDrop, Nat.reduceAdd, sub_self, f1ZSmul,
              f1ZOne, f1OfDrop, le_refl, ↓reduceIte, Int.toNat_zero, f1DropOne, mul_one,
              one_pow, Nat.factorial_one, Nat.cast_one]; norm_num
          | succ k =>
            have h0 : f1ToDrop 1 (f1ZSmul (1 / 2 : ℂ) f1ZOne) (k + 2) q.1 q.2 = 0 := by
              simp only [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
              split_ifs with h1' h2'
              · omega
              · simp
              · simp
            rw [h0, norm_zero]; positivity
    have hHalf0_A : f1ZIsAnalytic 0 (g1Tube V 1 1) (f1ZSmul (1 / 2 : ℂ) f1ZOne) := by
      refine ⟨fun d hd _ _ => by simp only [f1ZSmul, f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega, ↓reduceIte, mul_zero],
        sg1IsOpen_g1Tube hV 1 1, sg1IsConic_g1Tube V 1 1, ?_, ?_⟩
      · intro k; cases k with
        | zero =>
          have h0 : f1Piece (f1ToDrop 0 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) 0 = fun _ => (1 / 2 : ℂ) := by
            ext q; simp [f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
          rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
        | succ k =>
          have h0 : f1Piece (f1ToDrop 0 (f1ZSmul (1 / 2 : ℂ) f1ZOne)) (k + 1) = fun _ => 0 := by
            ext q; simp only [f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
            split_ifs with h1' h2'
            · omega
            · simp
            · simp
          rw [h0]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K _ _
        refine ⟨1, 1, zero_le_one, zero_lt_one, fun k q _ => ?_⟩
        cases k with
        | zero => simp only [f1ToDrop, Int.natCast_zero, f1ZSmul, f1ZOne, f1OfDrop,
            le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropOne, mul_one, one_pow,
            Nat.factorial_zero, Nat.cast_one]; norm_num
        | succ k =>
          have h0 : f1ToDrop 0 (f1ZSmul (1 / 2 : ℂ) f1ZOne) (k + 1) q.1 q.2 = 0 := by
            simp only [f1ToDrop, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
            split_ifs with h1' h2'
            · omega
            · simp
            · simp
          rw [h0, norm_zero]; positivity
    have hOne0_A : f1ZIsAnalytic 0 (g1Tube V 1 1) f1ZOne := by
      refine ⟨fun d hd _ _ => by simp only [f1ZOne, f1OfDrop]; split_ifs <;> first | rfl | omega,
        sg1IsOpen_g1Tube hV 1 1, sg1IsConic_g1Tube V 1 1, ?_, ?_⟩
      · intro k; cases k with
        | zero =>
          have heq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => 1 := by
            ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [heq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
        | succ k =>
          have heq : f1Piece (f1ToDrop 0 f1ZOne) (k + 1) = fun _ => 0 := by
            ext q; simp only [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [heq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K _ _
        refine ⟨1, 1, zero_le_one, zero_lt_one, fun k q _ => ?_⟩
        cases k with
        | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        | succ k =>
          have h0 : f1ToDrop 0 f1ZOne (k + 1) q.1 q.2 = 0 := by
            simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [h0, norm_zero]; positivity
    unfold g1OpP0
    rw [(hG1a.2.2.2 V 1 1 hV zero_lt_one zero_lt_one).2.2.2.1 1 0 _ _ _ hZDz_A hHalf_A hGenA r qt hqt]
    unfold g1ModAdd g1ModZero
    have hsh := (hG1a.2.2.2 V 1 1 hV zero_lt_one zero_lt_one).2.2.2.2.2.2.2 0 1 0 _ _ (by decide : (0 : ℤ) ≤ 1) hHalf0_A hGenA
    cases r with
    | zero =>
      rw [(hZDz_gen qt hqt).1, hsh.1 0 (by decide) qt hqt, add_zero]
    | succ r =>
      have hsh_r := hsh.2 r qt hqt
      simp only [sub_zero, Int.toNat_one] at hsh_r
      rw [hsh_r, (hG1a.2.2.2 V 1 1 hV zero_lt_one zero_lt_one).2.2.2.2.1 0 0 (1 / 2 : ℂ) _ _ hOne0_A hGenA r qt hqt]
      unfold g1ModSmul
      rw [(hG1a.2.2.2 V 1 1 hV zero_lt_one zero_lt_one).2.2.1 0 _ hGenA r qt hqt]
      cases r with
      | zero =>
        rw [(hZDz_gen qt hqt).2.1]
        simp [g1ModGen]
      | succ r =>
        rw [(hZDz_gen qt hqt).2.2 (r + 2) (by omega)]
        simp [g1ModGen]
  have hDq_act_gen : ∀ i : Fin 2, g1ModEqOn W (g1Act 1 (g1OpDq i) g1ModGen) g1ModZero := by
    intro i r qt hqt
    have hActDq_gen : g1Act 1 (g1OpDq i) g1ModGen r qt.1 qt.2 =
        if r = 0 then 0 else g1ModDq i (g1ModPiece g1ModGen (r - 1)) qt := by
      have hcoeff : ∀ l h b0 b1 : ℕ,
          g1SymTaylorCoeff 1 (g1OpDq i) l h ![b0, b1] qt.1 =
            if l = 0 ∧ h = 0 ∧ ![b0, b1] = Pi.single i 1 then 1 else 0 := by
        intro l h b0 b1
        unfold g1SymTaylorCoeff
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        cases l with
        | zero =>
          have hp : f1ZPiece (g1OpDq i) (1 - ((0 : ℕ) : ℤ)) = fun x : F1PhasePt => x.2 i.succ := by
            ext x; simp [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [hp]
          have hstepP : ∀ (j : Fin 3) (k : ℕ),
              (f1DP j)^[k] (fun x : F1PhasePt => x.2 i.succ) =
                if k = 0 then fun x => x.2 i.succ
                else if k = 1 ∧ j = i.succ then fun _ => 1 else fun _ => 0 := by
            intro j k; cases k with
            | zero => simp
            | succ k => cases k with
              | zero => ext x; simp only [Nat.reduceAdd, Function.iterate_one, one_ne_zero, ↓reduceIte, true_and]; rw [sg1DP_coordP]; split_ifs <;> rfl
              | succ k =>
                ext x; rw [Function.iterate_succ_apply]
                have h0 : f1DP j (fun y : F1PhasePt => y.2 i.succ) = fun _ => if j = i.succ then (1 : ℂ) else 0 :=
                  funext (sg1DP_coordP j i.succ)
                rw [h0]; change (sg1DirD (sg1DirP j))^[k + 1] (fun _ => _) x = _; rw [sg1DirD_iter_const]; simp
          rcases sg1Fin2_cases i with rfl | rfl
          · rw [hstepP 2 b1]
            by_cases hb1 : b1 = 0
            · subst hb1; simp only [↓reduceIte]
              rw [hstepP 1 b0]; simp only [Fin.succ_zero_eq_one]; cases b0 with
              | zero =>
                simp only [↓reduceIte, Nat.factorial_zero]
                cases h with
                | zero => simp [funext_iff, Fin.forall_fin_succ]
                | succ h =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 1) = fun _ => 0 := funext (sg1DY_coordP 0 1)
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
              | succ b0 => cases b0 with
                | zero =>
                  simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, and_self]
                  change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => (1 : ℂ)) _ = _; rw [sg1DirD_iter_const]
                  by_cases hh : h = 0
                  · subst hh; simp [funext_iff, Fin.forall_fin_succ]
                  · simp [hh]
                | succ b0 =>
                  simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff, false_and]
                  change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => (0 : ℂ)) _ = _; rw [sg1DirD_iter_const]
                  simp [funext_iff, Fin.forall_fin_succ]
            · have hne21 : (2 : Fin 3) ≠ (0 : Fin 2).succ := by decide
              simp only [hb1, hne21, and_false, ↓reduceIte]
              have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
                change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
              rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
              have hne : ![b0, b1] ≠ Pi.single (0 : Fin 2) 1 := by
                intro heq; have := congrFun heq 1; simp [hb1] at this
              simp [hne]
          · rw [hstepP 2 b1]; cases b1 with
            | zero =>
              simp only [↓reduceIte]
              rw [hstepP 1 b0]; simp only [Fin.succ_one_eq_two]
              have hne12 : (1 : Fin 3) ≠ 2 := by decide
              by_cases hb0 : b0 = 0
              · subst hb0; simp only [↓reduceIte, Nat.factorial_zero]
                cases h with
                | zero => simp [funext_iff, Fin.forall_fin_succ]
                | succ h =>
                  rw [Function.iterate_succ_apply]
                  have hy0 : f1DY 0 (fun x : F1PhasePt => x.2 2) = fun _ => 0 := funext (sg1DY_coordP 0 2)
                  rw [hy0]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]; simp
              · simp only [hb0, hne12, and_false, ↓reduceIte]
                change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
                have hne : ![b0, 0] ≠ Pi.single (1 : Fin 2) 1 := by
                  intro heq; have := congrFun heq 1; simp at this
                simp [hne]
            | succ b1 => cases b1 with
              | zero =>
                simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, Fin.succ_one_eq_two, and_self]
                have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => if b0 = 0 then (1 : ℂ) else 0 :=
                  funext (sg1DirD_iter_const (sg1DirP 1) b0 1)
                rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => _) _ = _; rw [sg1DirD_iter_const]
                by_cases hb0 : b0 = 0 <;> by_cases hh : h = 0
                · subst hb0; subst hh; simp [funext_iff, Fin.forall_fin_succ]
                · simp [hb0, hh]
                · have hne : ![b0, 1] ≠ Pi.single (1 : Fin 2) 1 := by
                    intro heq; have := congrFun heq 0; simp [hb0] at this
                  simp [hb0, hh, hne]
                · simp [hh]
              | succ b1 =>
                simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff, false_and]
                have h01 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
                  change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
                rw [h01]; change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = _; rw [sg1DirD_iter_const]
                have hne : ![b0, b1 + 2] ≠ Pi.single (1 : Fin 2) 1 := by
                  intro heq; have := congrFun heq 1; simp at this
                simp [hne]
        | succ l =>
          have hp : f1ZPiece (g1OpDq i) (1 - ((l + 1 : ℕ) : ℤ)) = fun _ => (0 : ℂ) := by
            ext x; simp only [f1ZPiece, g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0]
            split_ifs with h1' h2'
            · omega
            · rfl
            · rfl
          rw [hp]
          have h01 : (f1DP 2)^[b1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 2))^[b1] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          have h02 : (f1DP 1)^[b0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext fun x => by
            change (sg1DirD (sg1DirP 1))^[b0] (fun _ => 0) x = 0; rw [sg1DirD_iter_const]; simp
          rw [h01, h02]; simp only [Nat.succ_ne_zero, false_and, ↓reduceIte]
          change _ * (sg1DirD (sg1DirY 0))^[h] (fun _ => 0) _ = 0; rw [sg1DirD_iter_const]; simp
      unfold g1Act
      dsimp only
      cases r with
      | zero =>
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hcoeff, ↓reduceIte]
        have hne : ![0, 0] ≠ Pi.single i 1 := by
          intro heq; have := congrFun heq i; fin_cases i <;> simp at this
        simp [hne]
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · have h1' : r + 1 + 1 - r - 0 - 0 = 2 := by omega
              have h2' : r + 1 - r - 0 - 0 = 1 := by omega
              rw [h1', h2', Finset.sum_range_succ, Finset.sum_range_one]
              simp only [Nat.sub_zero, Nat.sub_self, hcoeff, true_and, Function.iterate_zero, id_eq,
                Int.natCast_zero, sub_zero, zero_add, Nat.reduceAdd, Int.natCast_one]
              fin_cases i
              · have h01 : ![(0 : ℕ), 1] ≠ Pi.single (0 : Fin 2) 1 := by decide
                have h10 : ![(1 : ℕ), 0] = Pi.single (0 : Fin 2) 1 := by decide
                simp [h01, h10, g1ModIterQ]
              · have h01 : ![(0 : ℕ), 1] = Pi.single (1 : Fin 2) 1 := by decide
                have h10 : ![(1 : ℕ), 0] ≠ Pi.single (1 : Fin 2) 1 := by decide
                simp [h01, h10, g1ModIterQ]
            · intro h hh hne
              have hh1 : h = 1 := by have := Finset.mem_range.mp hh; omega
              exact Finset.sum_eq_zero fun b0 _ => by rw [hcoeff]; simp [hh1]
            · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
          · intro l _ hlne
            exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => by rw [hcoeff]; simp [hlne]
          · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
        · intro r0 hr0 hr0ne
          refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h hh =>
            Finset.sum_eq_zero fun b0 hb0 => ?_
          rw [hcoeff]
          have hnot : ¬ (l = 0 ∧ h = 0 ∧ ![b0, r + 1 - r0 - l - h - b0] = Pi.single i 1) := by
            rintro ⟨rfl, rfl, heq⟩
            have hsum : b0 + (r + 1 - r0 - 0 - 0 - b0) = 1 := by
              have h0 := congrFun heq 0; have h1' := congrFun heq 1
              fin_cases i <;> simp_all
            have hr0le : r0 ≤ r + 1 := by have := Finset.mem_range.mp hr0; omega
            have hb0le : b0 ≤ r + 1 - r0 := by have := Finset.mem_range.mp hb0; omega
            omega
          simp [hnot]
        · intro hr; exact False.elim (hr (Finset.mem_range.mpr (by omega)))
    rw [hActDq_gen]
    cases r with
    | zero => rfl
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hc : g1ModPiece g1ModGen r = fun _ => if r = 0 then (1 : ℂ) else 0 := rfl
      rw [hc]
      exact sg1DirD_const (sg1DirQ i) _ qt
  exact ⟨hGenA, hP0_act_gen, hDq_act_gen, hZDz_gen⟩


/-- Constructive Stage-1b proof of `T_g_1b_elem_assoc_and_pres_v1`. -/
theorem S_g_1b_elem_assoc_and_pres_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hG1a : T_g_1a_weyl_and_action_basics_v1) :
    T_g_1b_elem_assoc_and_pres_v1 := by
  refine ⟨?_, fun V hV => sg1Standard_presentation hG1a hV⟩
  intro V rZ rTheta hV hrZ hrTheta
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha _ n d Q f hQ hf
    exact sg1Act_left_assoc_QFn hV hrZ hrTheta ha hQ hf
  · intro n d Q f hQ hf
    exact sg1Act_left_assoc_Z hV hrZ hrTheta hQ hf
  · intro n d Q f hQ hf
    exact sg1Act_left_assoc_Dz hG1a hV hrZ hrTheta hQ hf
  · intro P n d Q f hQ hf
    have heq : P = sg1OpDzPow (-1) := by
      change f1OfDrop (-1) (f1DropQ0 fun pt => (pt.2 0)⁻¹) = sg1OpDzPow (-1)
      unfold sg1OpDzPow; congr 2; funext pt; exact (zpow_neg_one (pt.2 0)).symm
    rw [heq]
    exact sg1Act_left_assoc_DzInv hG1a hV hrZ hrTheta hF1 hQ hf
  · intro i n d Q f hQ hf
    exact sg1Act_left_assoc_Dq hG1a i hV hrZ hrTheta hQ hf

end ProjectiveTwistorEinsteinGerms.Cards
