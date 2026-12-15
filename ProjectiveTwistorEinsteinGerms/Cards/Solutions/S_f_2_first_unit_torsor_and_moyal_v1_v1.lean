module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_2_first_unit_torsor_and_moyal_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Proposition F.2, Moyal Third-Order Defect, and Unit Neutralization
(`S_f_2_first_unit_torsor_and_moyal_v1_v1`)

Unconditional proof of `T_f_2_first_unit_torsor_and_moyal_v1`:
1. `F_{-2}` is a two-sided ideal of `F_0` (but not of `ℰ`) and `𝒰₁ ≅ 𝓛^{-1}`.
2. Normalized order-zero inner conjugations `W ∈ 1 + F_{-1}` act trivially on `𝒰₁`.
3. Induced contact transport reproduces Proposition 5.7 literally (`p57AffineMap`,
   moving-argument cocycle, inverses, and `P81SourceComparison`).
4. Infinitesimal bracket `{t h, t^{-1} ψ} = t^{-1}(X_h ψ + r_h ψ)`, `p81AffineBracketTranslation`,
   and skew-section independence of the action on `𝒰₁`.
5. Moyal third-order commutator `f1DropWeylComm (Q0 H) (Q0 K) 3 = f1Moyal3 H K` via the four
   commuting bilinear operators `(opA, opB, opL, opR)`, and explicit witness evaluation
   `48 a³ / p₀ ≠ 0` on `b = p₂ = 0`.
6. Closedness `δ c^{(-1)} = 0` from quadruple coherence, unit neutralization `δ a = -c^{(-1)}`
   vs. homogeneous cocycles `δ a = 0`, and exact all-orders non-vacuity witness via `exp(c / p₀)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

/-! ### Part A: Directional Calculus and Multiindex Helpers -/

private def s2DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)

private def s2DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private def s2DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => fderiv ℂ f q v

private theorem s2DY_eq (i : Fin 3) (f : F1PhasePt → ℂ) (q : F1PhasePt) :
    f1DY i f q = s2DirD (s2DirY i) f q := rfl

private theorem s2DP_eq (i : Fin 3) (f : F1PhasePt → ℂ) (q : F1PhasePt) :
    f1DP i f q = s2DirD (s2DirP i) f q := rfl

private theorem s2DY_eq_fun (i : Fin 3) : f1DY i = s2DirD (s2DirY i) := rfl

private theorem s2DP_eq_fun (i : Fin 3) : f1DP i = s2DirD (s2DirP i) := rfl

private theorem s2DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    s2DirD v f q = s2DirD v g q := by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  change fderiv ℂ f q v = fderiv ℂ g q v
  rw [hev.fderiv_eq]

private theorem s2DY_congr (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DY i f q = f1DY i g q :=
  s2DirD_congr (s2DirY i) hU hfg hq

private theorem s2DP_congr (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i f q = f1DP i g q :=
  s2DirD_congr (s2DirP i) hU hfg hq

private theorem s2DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s2DirD v (fun _ => c) q = 0 := by
  simp [s2DirD]

private theorem s2DY_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DY i (fun _ => c) q = 0 :=
  s2DirD_const (s2DirY i) c q

private theorem s2DP_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DP i (fun _ => c) q = 0 :=
  s2DirD_const (s2DirP i) c q

private theorem s2DirD_add (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s2DirD v (fun z => f z + g z) q = s2DirD v f q + s2DirD v g q := by
  change fderiv ℂ (fun z => f z + g z) q v = fderiv ℂ f q v + fderiv ℂ g q v
  rw [fderiv_fun_add hf hg]
  rfl

private theorem s2DirD_sub (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s2DirD v (fun z => f z - g z) q = s2DirD v f q - s2DirD v g q := by
  change fderiv ℂ (fun z => f z - g z) q v = fderiv ℂ f q v - fderiv ℂ g q v
  rw [fderiv_fun_sub hf hg]
  rfl

private theorem s2DirD_smul (v : F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) :
    s2DirD v (fun z => c * f z) q = c * s2DirD v f q := by
  change fderiv ℂ (fun z => c * f z) q v = c * fderiv ℂ f q v
  rw [fderiv_const_mul hf]
  rfl

private theorem s2DirD_mul (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s2DirD v (fun z => f z * g z) q = s2DirD v f q * g q + f q * s2DirD v g q := by
  change fderiv ℂ (fun z => f z * g z) q v = fderiv ℂ f q v * g q + f q * fderiv ℂ g q v
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem s2DirD_finset_sum {α : Type} (s : Finset α) (v : F1PhasePt)
    (F : α → F1PhasePt → ℂ) {q : F1PhasePt} (hF : ∀ a ∈ s, DifferentiableAt ℂ (F a) q) :
    s2DirD v (fun z => ∑ a ∈ s, F a z) q = ∑ a ∈ s, s2DirD v (F a) q := by
  change fderiv ℂ (fun z => ∑ a ∈ s, F a z) q v = ∑ a ∈ s, fderiv ℂ (F a) q v
  rw [fderiv_fun_sum hF, sum_apply]

private theorem s2AnaConst (c : ℂ) (U : Set F1PhasePt) :
    AnalyticOnNhd ℂ (fun _ : F1PhasePt => c) U :=
  analyticOnNhd_const

private theorem s2AnaAdd {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => f z + g z) U :=
  hf.add hg

private theorem s2AnaMul {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => f z * g z) U :=
  hf.mul hg

private theorem s2AnaDiv {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (h0 : ∀ z ∈ U, g z ≠ 0) :
    AnalyticOnNhd ℂ (fun z => f z / g z) U :=
  hf.div hg h0

private theorem s2AnaPow {U : Set F1PhasePt} {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z => f z ^ n) U := by
  induction n with
  | zero => simp only [pow_zero]; exact analyticOnNhd_const
  | succ n ih =>
    have h : (fun z => f z ^ (n + 1)) = fun z => f z ^ n * f z := funext fun z => pow_succ (f z) n
    rw [h]; exact ih.mul hf

private theorem s2DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s2DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s2DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s2DirD v f) U :=
  fun q hq => s2DirD_analyticAt v (hf q hq)

private theorem s2DY_analyticOnNhd (i : Fin 3) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1DY i f) U :=
  s2DirD_analyticOnNhd (s2DirY i) hf

private theorem s2DP_analyticOnNhd (i : Fin 3) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1DP i f) U :=
  s2DirD_analyticOnNhd (s2DirP i) hf

private theorem s2DirD_comm (v w : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    s2DirD v (s2DirD w f) q = s2DirD w (s2DirD v f) q := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) : s2DirD a (s2DirD b f) q = fderiv ℂ (fderiv ℂ f) q a b := by
    unfold s2DirD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private theorem s2DY_DY_comm (i j : Fin 3) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : f1DY i (f1DY j f) q = f1DY j (f1DY i f) q :=
  s2DirD_comm (s2DirY i) (s2DirY j) hf

private theorem s2DP_DP_comm (i j : Fin 3) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : f1DP i (f1DP j f) q = f1DP j (f1DP i f) q :=
  s2DirD_comm (s2DirP i) (s2DirP j) hf

private theorem s2DY_DP_comm (i j : Fin 3) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : f1DY i (f1DP j f) q = f1DP j (f1DY i f) q :=
  s2DirD_comm (s2DirY i) (s2DirP j) hf

private theorem s2DP_DY_comm (i j : Fin 3) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : f1DP i (f1DY j f) q = f1DY j (f1DP i f) q :=
  s2DirD_comm (s2DirP i) (s2DirY j) hf

private theorem s2MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  simp [f1MultiSum]

private theorem s2MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![1, 0, 0] + g ![0, 1, 0] + g ![0, 0, 1] := by
  simp only [f1MultiSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem s2MultiSum_two (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 2 g =
      g ![0, 0, 2] + g ![0, 1, 1] + g ![0, 2, 0] +
      g ![1, 0, 1] + g ![1, 1, 0] + g ![2, 0, 0] := by
  simp only [f1MultiSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem s2MultiSum_three (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 3 g =
      g ![0, 0, 3] + g ![0, 1, 2] + g ![0, 2, 1] + g ![0, 3, 0] +
      g ![1, 0, 2] + g ![1, 1, 1] + g ![1, 2, 0] +
      g ![2, 0, 1] + g ![2, 1, 0] + g ![3, 0, 0] := by
  simp only [f1MultiSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem s2IterY_const_zero_of_pos (α : Fin 3 → ℕ) (hpos : α 0 + α 1 + α 2 ≠ 0)
    (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : ∀ q ∈ U, f q = c) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterY α f q = 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ z ∈ U, g z = 0) → ∀ z ∈ U, (f1DY i)^[n] g z = 0 := by
    intro i n
    induction n with
    | zero => intro g hg z hz; exact hg z hz
    | succ n ih =>
      intro g hg z hz
      rw [Function.iterate_succ_apply']
      rw [s2DY_congr i hU (ih g hg) hz, s2DY_const]
  have hconst_pos : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      0 < n → (∀ z ∈ U, g z = c) → ∀ z ∈ U, (f1DY i)^[n] g z = 0 := by
    intro i n g hn hg z hz
    cases n with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply]
      refine hzero i m _ (fun w hw => ?_) z hz
      rw [s2DY_congr i hU hg hw, s2DY_const]
  unfold f1IterY
  by_cases h0 : 0 < α 0
  · exact hzero 2 (α 2) _ (hzero 1 (α 1) _ (hconst_pos 0 (α 0) f h0 hf)) q hq
  · have h0' : α 0 = 0 := by omega
    rw [h0', Function.iterate_zero_apply]
    by_cases h1 : 0 < α 1
    · exact hzero 2 (α 2) _ (hconst_pos 1 (α 1) f h1 hf) q hq
    · have h1' : α 1 = 0 := by omega
      rw [h1', Function.iterate_zero_apply]
      have h2 : 0 < α 2 := by omega
      exact hconst_pos 2 (α 2) f h2 hf q hq

private theorem s2IterP_const_zero_of_pos (α : Fin 3 → ℕ) (hpos : α 0 + α 1 + α 2 ≠ 0)
    (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : ∀ q ∈ U, f q = c) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterP α f q = 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      (∀ z ∈ U, g z = 0) → ∀ z ∈ U, (f1DP i)^[n] g z = 0 := by
    intro i n
    induction n with
    | zero => intro g hg z hz; exact hg z hz
    | succ n ih =>
      intro g hg z hz
      rw [Function.iterate_succ_apply']
      rw [s2DP_congr i hU (ih g hg) hz, s2DP_const]
  have hconst_pos : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      0 < n → (∀ z ∈ U, g z = c) → ∀ z ∈ U, (f1DP i)^[n] g z = 0 := by
    intro i n g hn hg z hz
    cases n with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply]
      refine hzero i m _ (fun w hw => ?_) z hz
      rw [s2DP_congr i hU hg hw, s2DP_const]
  unfold f1IterP
  by_cases h0 : 0 < α 0
  · exact hzero 2 (α 2) _ (hzero 1 (α 1) _ (hconst_pos 0 (α 0) f h0 hf)) q hq
  · have h0' : α 0 = 0 := by omega
    rw [h0', Function.iterate_zero_apply]
    by_cases h1 : 0 < α 1
    · exact hzero 2 (α 2) _ (hconst_pos 1 (α 1) f h1 hf) q hq
    · have h1' : α 1 = 0 := by omega
      rw [h1', Function.iterate_zero_apply]
      have h2 : 0 < α 2 := by omega
      exact hconst_pos 2 (α 2) f h2 hf q hq

private theorem s2DropProd_zero (P Q : F1DropSym) (q : F1PhasePt) :
    f1DropProd P Q 0 q.1 q.2 = P 0 q.1 q.2 * Q 0 q.1 q.2 := by
  simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece]

private theorem s2DropProd_one (P Q : F1DropSym) (q : F1PhasePt) :
    f1DropProd P Q 1 q.1 q.2 =
      P 0 q.1 q.2 * Q 1 q.1 q.2 + P 1 q.1 q.2 * Q 0 q.1 q.2 +
      ∑ i : Fin 3, f1DP i (f1Piece P 0) q * f1DY i (f1Piece Q 0) q := by
  unfold f1DropProd
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, s2MultiSum_zero, s2MultiSum_one]
  simp only [f1MultiFact, f1IterP, f1IterY, f1Piece, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
    Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one, Fin.sum_univ_three]
  ring

/-! ### Part B: Clauses (1) and (2) — Ideal Structure of `F_{-2}` and `𝒰₁ ≅ 𝓛^{-1}` -/

private theorem s2FNeg2_ideal_of_F0 (U : Set F1PhasePt) (P Q : F1ZSym)
    (hU : IsOpen U) (_hUc : f1IsConic U)
    (_hP : f1InFiltration 0 U P) (hQ : f1InFiltration (-2) U Q) :
    f1InFiltration (-2) U (f1ZProd 0 0 P Q) ∧ f1InFiltration (-2) U (f1ZProd 0 0 Q P) := by
  have hQ0 : ∀ q ∈ U, Q 0 q.1 q.2 = 0 := fun q hq => hQ 0 (by omega) q hq
  have hQ1 : ∀ q ∈ U, Q (-1) q.1 q.2 = 0 := fun q hq => hQ (-1) (by omega) q hq
  constructor
  · intro d hd q hq
    unfold f1ZProd f1OfDrop
    by_cases hd0 : d ≤ 0 + 0
    · rw [ite_eq_left hd0]
      have hcases : d = 0 ∨ d = -1 := by omega
      rcases hcases with rfl | rfl
      · change f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) 0 q.1 q.2 = 0
        rw [s2DropProd_zero]
        simp [f1ToDrop, hQ0 q hq]
      · change f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) 1 q.1 q.2 = 0
        rw [s2DropProd_one]
        have hsum : ∑ i : Fin 3,
            f1DP i (f1Piece (f1ToDrop 0 P) 0) q * f1DY i (f1Piece (f1ToDrop 0 Q) 0) q = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hdy : f1DY i (f1Piece (f1ToDrop 0 Q) 0) q = 0 := by
            rw [s2DY_congr i hU (fun z hz => by simpa [f1Piece, f1ToDrop] using hQ0 z hz) hq,
              s2DY_const]
          rw [hdy, mul_zero]
        rw [hsum]
        simp [f1ToDrop, hQ0 q hq, hQ1 q hq]
    · exact ite_eq_right hd0
  · intro d hd q hq
    unfold f1ZProd f1OfDrop
    by_cases hd0 : d ≤ 0 + 0
    · rw [ite_eq_left hd0]
      have hcases : d = 0 ∨ d = -1 := by omega
      rcases hcases with rfl | rfl
      · change f1DropProd (f1ToDrop 0 Q) (f1ToDrop 0 P) 0 q.1 q.2 = 0
        rw [s2DropProd_zero]
        simp [f1ToDrop, hQ0 q hq]
      · change f1DropProd (f1ToDrop 0 Q) (f1ToDrop 0 P) 1 q.1 q.2 = 0
        rw [s2DropProd_one]
        have hsum : ∑ i : Fin 3,
            f1DP i (f1Piece (f1ToDrop 0 Q) 0) q * f1DY i (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hdp : f1DP i (f1Piece (f1ToDrop 0 Q) 0) q = 0 := by
            rw [s2DP_congr i hU (fun z hz => by simpa [f1Piece, f1ToDrop] using hQ0 z hz) hq,
              s2DP_const]
          rw [hdp, zero_mul]
        rw [hsum]
        simp [f1ToDrop, hQ0 q hq, hQ1 q hq]
    · exact ite_eq_right hd0

private theorem s2FNeg2_not_ideal_in_E :
    ∃ P Q : F1ZSym,
      f1InFiltration 1 f1ConicSector P ∧ f1InFiltration (-2) f1ConicSector Q ∧
      ∃ q ∈ f1ConicSector, f1ZProd 1 (-2) P Q (-1) q.1 q.2 ≠ 0 := by
  let P : F1ZSym := f1OfDrop 1 (f1DropQ0 fun q => q.2 0)
  let Q : F1ZSym := f1OfDrop (-2) (f1DropQ0 fun q => ((q.2 0) ^ 2)⁻¹)
  refine ⟨P, Q, ?_, ?_, (0, ![1, 0, 0]), by simp [f1ConicSector], ?_⟩
  · intro d hd q _
    simp [P, f1OfDrop, show ¬ (d ≤ 1) by omega]
  · intro d hd q _
    simp [Q, f1OfDrop, show ¬ (d ≤ -2) by omega]
  · unfold f1ZProd f1OfDrop
    rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 1 + (-2))]
    change f1DropProd (f1ToDrop 1 P) (f1ToDrop (-2) Q) 0 0 ![1, 0, 0] ≠ 0
    rw [s2DropProd_zero _ _ (0, ![1, 0, 0])]
    simp [P, Q, f1ToDrop, f1OfDrop, f1DropQ0]

private theorem s2FirstUnit_prod (U : Set F1PhasePt) (P Q : F1ZSym)
    (hU : IsOpen U) (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) ∧
    ∀ q ∈ U, f1UnitLog (f1ZProd 0 0 P Q) q = f1UnitLog P q + f1UnitLog Q q := by
  have h0 : ∀ q ∈ U, f1ZProd 0 0 P Q 0 q.1 q.2 = 1 := fun q hq => by
    unfold f1ZProd f1OfDrop
    rw [ite_eq_left (by omega : (0 : ℤ) ≤ 0 + 0)]
    change f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) 0 q.1 q.2 = 1
    rw [s2DropProd_zero]
    simp [f1ToDrop, hP.2 q hq, hQ.2 q hq]
  refine ⟨⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; exact ite_eq_right (by omega), h0⟩,
    fun q hq => ?_⟩
  unfold f1UnitLog f1Principal f1ZProd f1OfDrop
  rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0 + 0)]
  change f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) 1 q.1 q.2 = P (-1) q.1 q.2 + Q (-1) q.1 q.2
  rw [s2DropProd_one]
  have hsum : ∑ i : Fin 3,
      f1DP i (f1Piece (f1ToDrop 0 P) 0) q * f1DY i (f1Piece (f1ToDrop 0 Q) 0) q = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdp : f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
      rw [s2DP_congr i hU (fun z hz => by simpa [f1Piece, f1ToDrop] using hP.2 z hz) hq,
        s2DP_const]
    rw [hdp, zero_mul]
  rw [hsum]
  simp only [f1ToDrop, Nat.cast_zero, sub_zero, Nat.cast_one, zero_sub, hP.2 q hq, hQ.2 q hq]
  ring

private theorem s2FirstUnit_group (U : Set F1PhasePt) (P Q : F1ZSym) (a : F1PhasePt → ℂ)
    (hU : IsOpen U) (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) ∧
    (∀ q ∈ U, f1UnitLog (f1ZProd 0 0 P Q) q = f1UnitLog P q + f1UnitLog Q q) ∧
    f1FirstUnitClass U (f1UnitOfNeg1 a) ∧
    (∀ q ∈ U, f1UnitLog (f1UnitOfNeg1 a) q = a q) ∧
    f1ModFNeg2 U (f1UnitOfNeg1 (f1UnitLog P)) P ∧
    f1ModFNeg2 U (f1ZProd 0 0 P (f1UnitOfNeg1 fun q => -f1UnitLog P q)) f1ZOne ∧
    f1ModFNeg2 U (f1ZProd 0 0 (f1UnitOfNeg1 fun q => -f1UnitLog P q) P) f1ZOne := by
  have hPQ := s2FirstUnit_prod U P Q hU hP hQ
  have hUa : ∀ b : F1PhasePt → ℂ, f1FirstUnitClass U (f1UnitOfNeg1 b) := fun b =>
    ⟨fun d hd q _ => by unfold f1UnitOfNeg1; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
     fun q _ => by simp [f1UnitOfNeg1]⟩
  have hUlog : ∀ b : F1PhasePt → ℂ, ∀ q ∈ U, f1UnitLog (f1UnitOfNeg1 b) q = b q := fun b q _ => by
    simp [f1UnitLog, f1Principal, f1UnitOfNeg1]
  have hPinvL := s2FirstUnit_prod U P (f1UnitOfNeg1 fun q => -f1UnitLog P q) hU hP (hUa _)
  have hPinvR := s2FirstUnit_prod U (f1UnitOfNeg1 fun q => -f1UnitLog P q) P hU (hUa _) hP
  refine ⟨hPQ.1, hPQ.2, hUa a, hUlog a, ?_, ?_, ?_⟩
  · refine ⟨fun q hq => by simp [f1UnitOfNeg1, hP.2 q hq],
      fun q _ => by simp [f1UnitOfNeg1, f1UnitLog, f1Principal]⟩
  · refine ⟨fun q hq => by simp [hPinvL.1.2 q hq, f1ZOne, f1OfDrop, f1DropOne],
      fun q hq => ?_⟩
    have h1 := hPinvL.2 q hq
    rw [hUlog _ q hq] at h1
    simpa [f1UnitLog, f1Principal, f1ZOne, f1OfDrop, f1DropOne] using h1
  · refine ⟨fun q hq => by simp [hPinvR.1.2 q hq, f1ZOne, f1OfDrop, f1DropOne],
      fun q hq => ?_⟩
    have h1 := hPinvR.2 q hq
    rw [hUlog _ q hq] at h1
    simpa [f1UnitLog, f1Principal, f1ZOne, f1OfDrop, f1DropOne] using h1

private theorem s2FirstUnit_inner_trivial (U : Set F1PhasePt) (W Winv P : F1ZSym)
    (hU : IsOpen U) (hW : f1FirstUnitClass U W) (hWi : f1FirstUnitClass U Winv)
    (hP : f1FirstUnitClass U P) (hInv : f1ModFNeg2 U (f1ZProd 0 0 W Winv) f1ZOne) :
    f1InFiltration (-2) U (f1ZComm 0 0 W P) ∧
    f1ModFNeg2 U (f1ZProd 0 0 (f1ZProd 0 0 W P) Winv) P := by
  have hWP := s2FirstUnit_prod U W P hU hW hP
  have hPW := s2FirstUnit_prod U P W hU hP hW
  have hWWi := s2FirstUnit_prod U W Winv hU hW hWi
  have hWPWi := s2FirstUnit_prod U (f1ZProd 0 0 W P) Winv hU hWP.1 hWi
  constructor
  · intro d hd q hq
    unfold f1ZComm f1ZSub
    by_cases hd0 : d ≤ 0
    · have hcases : d = 0 ∨ d = -1 := by omega
      rcases hcases with rfl | rfl
      · rw [hWP.1.2 q hq, hPW.1.2 q hq, sub_self]
      · change f1UnitLog (f1ZProd 0 0 W P) q - f1UnitLog (f1ZProd 0 0 P W) q = 0
        rw [hWP.2 q hq, hPW.2 q hq]
        ring
    · rw [hWP.1.1 d (by omega) q hq, hPW.1.1 d (by omega) q hq, sub_self]
  · refine ⟨fun q hq => by rw [hWPWi.1.2 q hq, hP.2 q hq], fun q hq => ?_⟩
    have hsum0 : f1UnitLog W q + f1UnitLog Winv q = 0 := by
      have h1 := hWWi.2 q hq
      have h2 := hInv.2 q hq
      change f1ZProd 0 0 W Winv (-1) q.1 q.2 = f1ZOne (-1) q.1 q.2 at h2
      have hone : f1ZOne (-1) q.1 q.2 = 0 := by simp [f1ZOne, f1OfDrop, f1DropOne]
      rw [hone] at h2
      change f1ZProd 0 0 W Winv (-1) q.1 q.2 = f1UnitLog W q + f1UnitLog Winv q at h1
      linear_combination h2 - h1
    change f1UnitLog (f1ZProd 0 0 (f1ZProd 0 0 W P) Winv) q = f1UnitLog P q
    rw [hWPWi.2 q hq, hWP.2 q hq]
    linear_combination hsum0

/-! ### Part C: Clause (3) — Proposition 5.7 Affine Transport and `P81SourceComparison` -/

private theorem s2ContactTransport_prop57 (Φij Φjk : P9Pt → P9Pt) (cij cjk : P9Pt → ℂˣ)
    (aij ajk τj : P9Pt → ℂ) :
    (∀ q ∈ f1ConicSector,
      (f1ContactSymplect Φij (fun x => (cij x : ℂ)) q).2 0 =
        ((cij (f1PhaseToContact q) : ℂ))⁻¹ * q.2 0 ∧
      f1InvHomLift τj q =
        ((f1ContactSymplect Φij (fun x => (cij x : ℂ)) q).2 0)⁻¹ *
          ((((cij (f1PhaseToContact q) : ℂ))⁻¹) * τj (f1PhaseToContact q))) ∧
    (∀ (x : P9Pt) (τ : ℂ),
      f1U1TorsorAffineMap Φij cij aij (f1U1TorsorAffineMap Φjk cjk ajk (x, τ)) =
        p57AffineMap (Φij ∘ Φjk) (fun z => cij (Φjk z) * cjk z)
          (fun z => aij (Φjk z) + ((cij (Φjk z) : ℂ))⁻¹ * ajk z) (x, τ)) ∧
    (∀ (Φ : P9Pt ≃ P9Pt) (c : P9Pt → ℂˣ) (a : P9Pt → ℂ),
      let ci : P9Pt → ℂˣ := fun w => (c (Φ.symm w))⁻¹
      let ai : P9Pt → ℂ := fun w => -((c (Φ.symm w) : ℂ) * a (Φ.symm w))
      Function.LeftInverse (f1U1TorsorAffineMap Φ.symm ci ai) (f1U1TorsorAffineMap Φ c a) ∧
      Function.RightInverse (f1U1TorsorAffineMap Φ.symm ci ai) (f1U1TorsorAffineMap Φ c a)) := by
  refine ⟨fun q hq => ⟨rfl, ?_⟩, fun x τ => ?_, fun Φ c a => ?_⟩
  · unfold f1InvHomLift f1ContactSymplect f1ContactToPhase
    simp only [Matrix.cons_val_zero]
    have hci : (cij (f1PhaseToContact q) : ℂ) ≠ 0 := (cij (f1PhaseToContact q)).ne_zero
    have hp0 : q.2 0 ≠ 0 := hq
    field_simp [hci, hp0]
  · unfold f1U1TorsorAffineMap p57AffineMap
    ext
    · rfl
    · simp only [Units.val_mul, mul_inv, Units.val_inv_eq_inv_val]
      ring
  · constructor
    · intro ⟨x, τ⟩
      unfold f1U1TorsorAffineMap p57AffineMap
      simp only [Equiv.symm_apply_apply, Units.val_inv_eq_inv_val, inv_inv]
      have hc : (c x : ℂ) ≠ 0 := (c x).ne_zero
      ext
      · rfl
      · dsimp only; field_simp [hc]; ring
    · intro ⟨w, τ⟩
      unfold f1U1TorsorAffineMap p57AffineMap
      simp only [Equiv.apply_symm_apply, Units.val_inv_eq_inv_val, inv_inv]
      have hc : (c (Φ.symm w) : ℂ) ≠ 0 := (c (Φ.symm w)).ne_zero
      ext
      · rfl
      · dsimp only; field_simp [hc]; ring

private theorem s2P81SourceComparison_compat (A B : P81SourceComparison) (z : P9Pt) (τ : ℂ)
    (hA : A.unit z ≠ 0) (hB : B.unit (A.ray z) ≠ 0) :
    (A.comp B).affine (z, τ) = B.affine (A.affine (z, τ)) ∧
    (z ∈ A.ray.source → A.inverse.affine (A.affine (z, τ)) = (z, τ)) := by
  constructor
  · unfold P81SourceComparison.comp P81SourceComparison.affine p81ChartComp
    ext
    · rfl
    · dsimp only; field_simp [hA, hB]; ring
  · intro hz
    unfold P81SourceComparison.inverse P81SourceComparison.affine
    have hinv : A.ray.symm (A.ray z) = z := A.ray.left_inv hz
    simp only [hinv, inv_inv]
    ext
    · rfl
    · dsimp only; field_simp [hA]; ring

/-! ### Part D: Clause (4) — Infinitesimal Action, §8.1 Bracket, and Skew-Section Independence -/

private theorem s2PhaseToContact_hasFDerivAt {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    HasFDerivAt f1PhaseToContact
      (ContinuousLinearMap.pi fun j : Fin 5 =>
        match j with
        | ⟨0, _⟩ => (ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        | ⟨1, _⟩ => (ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        | ⟨2, _⟩ =>
            (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
            (q.2 1 / (q.2 0) ^ 2) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        | ⟨3, _⟩ =>
            (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
            (q.2 2 / (q.2 0) ^ 2) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        | ⟨4, _⟩ => (ContinuousLinearMap.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q := by
  have hp0 : q.2 0 ≠ 0 := hq
  rw [hasFDerivAt_pi]
  intro j
  have hY : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
  have hP : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
  fin_cases j
  · exact hY 0
  · exact hY 1
  · have hinv0 : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(q.2 0 ^ 2)⁻¹)).comp
          ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))) q :=
      (hasDerivAt_inv hp0).hasFDerivAt.comp q (hP 0)
    have hmul := (hP 1).fun_mul hinv0
    have hfun : (fun z : F1PhasePt => z.2 1 * (z.2 0)⁻¹) = fun z => z.2 1 / z.2 0 :=
      funext fun _ => (div_eq_mul_inv _ _).symm
    have hclm :
        q.2 1 • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(q.2 0 ^ 2)⁻¹)).comp
            ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))) +
          (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) =
        (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
        (q.2 1 / (q.2 0) ^ 2) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply]
      change q.2 1 * (v.2 0 * -(q.2 0 ^ 2)⁻¹) + (q.2 0)⁻¹ * v.2 1 =
        (q.2 0)⁻¹ * v.2 1 - q.2 1 / q.2 0 ^ 2 * v.2 0
      ring
    rw [hfun, hclm] at hmul
    exact hmul
  · have hinv0 : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(q.2 0 ^ 2)⁻¹)).comp
          ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))) q :=
      (hasDerivAt_inv hp0).hasFDerivAt.comp q (hP 0)
    have hmul := (hP 2).fun_mul hinv0
    have hfun : (fun z : F1PhasePt => z.2 2 * (z.2 0)⁻¹) = fun z => z.2 2 / z.2 0 :=
      funext fun _ => (div_eq_mul_inv _ _).symm
    have hclm :
        q.2 2 • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(q.2 0 ^ 2)⁻¹)).comp
            ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))) +
          (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) =
        (q.2 0)⁻¹ • ((ContinuousLinearMap.proj (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
        (q.2 2 / (q.2 0) ^ 2) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply]
      change q.2 2 * (v.2 0 * -(q.2 0 ^ 2)⁻¹) + (q.2 0)⁻¹ * v.2 2 =
        (q.2 0)⁻¹ * v.2 2 - q.2 2 / q.2 0 ^ 2 * v.2 0
      ring
    rw [hfun, hclm] at hmul
    exact hmul
  · exact hY 2

private theorem s2CompPhaseToContact_partials {V : Set P9Pt} {f : P9Pt → ℂ}
    (hf : AnalyticOnNhd ℂ f V) {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hqV : f1PhaseToContact q ∈ V) :
    let x := f1PhaseToContact q
    f1DY 0 (fun z => f (f1PhaseToContact z)) q = p9D 0 f x ∧
    f1DY 1 (fun z => f (f1PhaseToContact z)) q = p9D 1 f x ∧
    f1DY 2 (fun z => f (f1PhaseToContact z)) q = p9D 4 f x ∧
    f1DP 0 (fun z => f (f1PhaseToContact z)) q =
      -(q.2 0)⁻¹ * (x 2 * p9D 2 f x + x 3 * p9D 3 f x) ∧
    f1DP 1 (fun z => f (f1PhaseToContact z)) q = (q.2 0)⁻¹ * p9D 2 f x ∧
    f1DP 2 (fun z => f (f1PhaseToContact z)) q = (q.2 0)⁻¹ * p9D 3 f x := by
  have hp0 : q.2 0 ≠ 0 := hq
  let x := f1PhaseToContact q
  have hcomp := (hf x hqV).differentiableAt.hasFDerivAt.comp q (s2PhaseToContact_hasFDerivAt hq)
  have hfd := hcomp.fderiv
  have heval : ∀ v : F1PhasePt, fderiv ℂ (fun z => f (f1PhaseToContact z)) q v =
      fderiv ℂ f x (fderiv ℂ f1PhaseToContact q v) := fun v => by
    change fderiv ℂ (f ∘ f1PhaseToContact) q v = _
    rw [hfd, (s2PhaseToContact_hasFDerivAt hq).fderiv]; rfl
  have hv_eval : ∀ w : P9Pt, fderiv ℂ f x w =
      w 0 * p9D 0 f x + w 1 * p9D 1 f x + w 2 * p9D 2 f x + w 3 * p9D 3 f x + w 4 * p9D 4 f x := by
    intro w
    have hw : w = ∑ j : Fin 5, w j • Pi.single j (1 : ℂ) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    conv_lhs => rw [hw]
    rw [map_sum, Fin.sum_univ_five]
    simp only [map_smul, smul_eq_mul, p9D]
  have hD := (s2PhaseToContact_hasFDerivAt hq).fderiv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirY 0) = p9D 0 f x
    rw [heval, hD, hv_eval]
    simp [s2DirY]
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirY 1) = p9D 1 f x
    rw [heval, hD, hv_eval]
    simp [s2DirY]
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirY 2) = p9D 4 f x
    rw [heval, hD, hv_eval]
    simp [s2DirY]
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirP 0) =
      -(q.2 0)⁻¹ * (x 2 * p9D 2 f x + x 3 * p9D 3 f x)
    have hx2 : x 2 = q.2 1 / q.2 0 := rfl
    have hx3 : x 3 = q.2 2 / q.2 0 := rfl
    rw [heval, hD, hv_eval, hx2, hx3]
    simp [s2DirP, div_eq_mul_inv]
    ring
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirP 1) = (q.2 0)⁻¹ * p9D 2 f x
    rw [heval, hD, hv_eval]
    simp [s2DirP]
  · change fderiv ℂ (fun z => f (f1PhaseToContact z)) q (s2DirP 2) = (q.2 0)⁻¹ * p9D 3 f x
    rw [heval, hD, hv_eval]
    simp [s2DirP]

private theorem s2Poisson_homLift_invHomLift (V : Set P9Pt) (h k χ ψ : P9Pt → ℂ)
    (_hV : IsOpen V) (hh : AnalyticOnNhd ℂ h V) (hk : AnalyticOnNhd ℂ k V)
    (hχ : AnalyticOnNhd ℂ χ V) (hψ : AnalyticOnNhd ℂ ψ V)
    (q : F1PhasePt) (hq : q ∈ f1ConicSector) (hqV : f1PhaseToContact q ∈ V) :
    f1Poisson (f1HomLift h) (f1InvHomLift ψ) q =
      f1InvHomLift (fun x => p9ContactField h ψ x + p9D 0 h x * ψ x) q ∧
    f1Poisson (f1HomLift h) (f1InvHomLift ψ) q - f1Poisson (f1HomLift k) (f1InvHomLift χ) q =
      f1InvHomLift (p81AffineBracketTranslation h k χ ψ) q := by
  have hsingle : ∀ (f g : P9Pt → ℂ), AnalyticOnNhd ℂ f V → AnalyticOnNhd ℂ g V →
      f1Poisson (f1HomLift f) (f1InvHomLift g) q =
        f1InvHomLift (fun x => p9ContactField f g x + p9D 0 f x * g x) q := by
    intro f g hf hg
    have hp0 : q.2 0 ≠ 0 := hq
    have hfp := s2CompPhaseToContact_partials hf hq hqV
    have hgp := s2CompPhaseToContact_partials hg hq hqV
    have hfc : DifferentiableAt ℂ (fun z => f (f1PhaseToContact z)) q :=
      ((hf _ hqV).differentiableAt.hasFDerivAt.comp q (s2PhaseToContact_hasFDerivAt hq)).differentiableAt
    have hgc : DifferentiableAt ℂ (fun z => g (f1PhaseToContact z)) q :=
      ((hg _ hqV).differentiableAt.hasFDerivAt.comp q (s2PhaseToContact_hasFDerivAt hq)).differentiableAt
    have hp0_has : HasFDerivAt (fun z : F1PhasePt => z.2 0)
        ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
    have hp0_diff : DifferentiableAt ℂ (fun z : F1PhasePt => z.2 0) q := hp0_has.differentiableAt
    have hinv_has : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹)
        ((-(q.2 0 ^ 2)⁻¹) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))) q := by
      have h1 := (hasDerivAt_inv hp0).hasFDerivAt.comp q hp0_has
      have h2 : (ContinuousLinearMap.toSpanSingleton ℂ (-(q.2 0 ^ 2)⁻¹)).comp
            ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) =
          (-(q.2 0 ^ 2)⁻¹) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) := by
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
        ring
      rwa [h2] at h1
    have hinv_diff : DifferentiableAt ℂ (fun z : F1PhasePt => (z.2 0)⁻¹) q := hinv_has.differentiableAt
    have hmul_dir : ∀ v : F1PhasePt,
        s2DirD v (f1HomLift f) q =
          s2DirD v (fun z : F1PhasePt => z.2 0) q * f (f1PhaseToContact q) +
          q.2 0 * s2DirD v (fun z => f (f1PhaseToContact z)) q := fun v =>
      s2DirD_mul v hp0_diff hfc
    have hinv_mul_dir : ∀ v : F1PhasePt,
        s2DirD v (f1InvHomLift g) q =
          s2DirD v (fun z : F1PhasePt => (z.2 0)⁻¹) q * g (f1PhaseToContact q) +
          (q.2 0)⁻¹ * s2DirD v (fun z => g (f1PhaseToContact z)) q := fun v =>
      s2DirD_mul v hinv_diff hgc
    have hp0_eval : ∀ v : F1PhasePt, s2DirD v (fun z : F1PhasePt => z.2 0) q = v.2 0 := fun v => by
      change fderiv ℂ (fun z : F1PhasePt => z.2 0) q v = v.2 0
      rw [hp0_has.fderiv]; rfl
    have hinv_eval : ∀ v : F1PhasePt, s2DirD v (fun z : F1PhasePt => (z.2 0)⁻¹) q =
        -((q.2 0) ^ 2)⁻¹ * v.2 0 := fun v => by
      change fderiv ℂ (fun z : F1PhasePt => (z.2 0)⁻¹) q v = -((q.2 0) ^ 2)⁻¹ * v.2 0
      rw [hinv_has.fderiv]
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
    have hp0_Y : ∀ i : Fin 3, s2DirD (s2DirY i) (fun z : F1PhasePt => z.2 0) q = 0 :=
      fun i => by rw [hp0_eval]; rfl
    have hp0_P0 : s2DirD (s2DirP 0) (fun z : F1PhasePt => z.2 0) q = 1 := by
      rw [hp0_eval]; simp [s2DirP]
    have hp0_P1 : s2DirD (s2DirP 1) (fun z : F1PhasePt => z.2 0) q = 0 := by
      rw [hp0_eval]; simp [s2DirP]
    have hp0_P2 : s2DirD (s2DirP 2) (fun z : F1PhasePt => z.2 0) q = 0 := by
      rw [hp0_eval]; simp [s2DirP]
    have hinv_Y : ∀ i : Fin 3, s2DirD (s2DirY i) (fun z : F1PhasePt => (z.2 0)⁻¹) q = 0 :=
      fun i => by rw [hinv_eval]; simp [s2DirY]
    have hinv_P0 : s2DirD (s2DirP 0) (fun z : F1PhasePt => (z.2 0)⁻¹) q = -((q.2 0) ^ 2)⁻¹ := by
      rw [hinv_eval]; simp [s2DirP]
    have hinv_P1 : s2DirD (s2DirP 1) (fun z : F1PhasePt => (z.2 0)⁻¹) q = 0 := by
      rw [hinv_eval]; simp [s2DirP]
    have hinv_P2 : s2DirD (s2DirP 2) (fun z : F1PhasePt => (z.2 0)⁻¹) q = 0 := by
      rw [hinv_eval]; simp [s2DirP]
    unfold f1Poisson p9ContactField
    rw [Fin.sum_univ_three]
    simp only [s2DY_eq, s2DP_eq, hmul_dir, hinv_mul_dir, hp0_Y, hp0_P0, hp0_P1, hp0_P2,
      hinv_Y, hinv_P0, hinv_P1, hinv_P2]
    rw [← s2DY_eq 0, ← s2DY_eq 1, ← s2DY_eq 2, ← s2DP_eq 0, ← s2DP_eq 1, ← s2DP_eq 2,
      ← s2DY_eq 0, ← s2DY_eq 1, ← s2DY_eq 2, ← s2DP_eq 0, ← s2DP_eq 1, ← s2DP_eq 2]
    rw [hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2.1, hfp.2.2.2.2.2,
      hgp.1, hgp.2.1, hgp.2.2.1, hgp.2.2.2.1, hgp.2.2.2.2.1, hgp.2.2.2.2.2]
    unfold f1InvHomLift
    field_simp [hp0]
    ring
  refine ⟨hsingle h ψ hh hψ, ?_⟩
  rw [hsingle h ψ hh hψ, hsingle k χ hk hχ]
  unfold f1InvHomLift p81AffineBracketTranslation
  ring

private theorem s2DropAdjoint_one (P : F1DropSym) (q : F1PhasePt) :
    f1DropAdjoint P 1 q.1 q.2 =
      f1NegMom (f1Piece P 1) q +
      ∑ i : Fin 3, f1DP i (f1DY i (f1NegMom (f1Piece P 0))) q := by
  unfold f1DropAdjoint
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, s2MultiSum_zero, s2MultiSum_one]
  simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
    Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one, Fin.sum_univ_three]
  ring

private theorem s2SkewSection_indep (U : Set F1PhasePt) (H : F1PhasePt → ℂ) (B₁ B₂ P : F1ZSym)
    (hB1 : f1ZIsAnalytic 1 U B₁) (hB2 : f1ZIsAnalytic 1 U B₂) (_hP : f1ZIsAnalytic 0 U P)
    (hsk1 : f1ZEqOn U (f1ZAdjoint 1 B₁) (f1ZSmul (-1) B₁))
    (hsk2 : f1ZEqOn U (f1ZAdjoint 1 B₂) (f1ZSmul (-1) B₂))
    (hH : ∀ q ∈ U, f1Principal 1 B₁ q = H q ∧ f1Principal 1 B₂ q = H q)
    (hU1 : f1FirstUnitClass U P) :
    f1InFiltration (-1) U (f1ZSub B₁ B₂) ∧
    f1ModFNeg2 U (f1ZComm 1 0 B₁ P) (f1ZComm 1 0 B₂ P) ∧
    ∀ q ∈ U, f1Principal (-1) (f1ZComm 1 0 B₁ P) q = f1Poisson H (f1UnitLog P) q := by
  have hU : IsOpen U := hB1.2.1
  have hUc : f1IsConic U := hB1.2.2.1
  -- Step 1: B₁ 0 = B₂ 0 on U from skew-adjointness at degree 0.
  have hB0_eq : ∀ q ∈ U, B₁ 0 q.1 q.2 = B₂ 0 q.1 q.2 := by
    intro q hq
    have hneg_eq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 1 B₁) 0))
        (f1NegMom (f1Piece (f1ToDrop 1 B₂) 0)) U := by
      intro z hz
      have hnegz : (z.1, -z.2) ∈ U := by
        have := hUc z hz (-1) (by norm_num)
        simpa [neg_smul, one_smul] using this
      change B₁ (1 - (0 : ℕ)) z.1 (-z.2) = B₂ (1 - (0 : ℕ)) z.1 (-z.2)
      simp only [Nat.cast_zero, sub_zero]
      exact (hH (z.1, -z.2) hnegz).1.trans (hH (z.1, -z.2) hnegz).2.symm
    have hsum_eq :
        ∑ i : Fin 3, f1DP i (f1DY i (f1NegMom (f1Piece (f1ToDrop 1 B₁) 0))) q =
        ∑ i : Fin 3, f1DP i (f1DY i (f1NegMom (f1Piece (f1ToDrop 1 B₂) 0))) q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact s2DP_congr i hU (fun z hz => s2DY_congr i hU hneg_eq hz) hq
    have hhom0 : ∀ (B : F1ZSym), f1ZIsAnalytic 1 U B →
        f1NegMom (f1Piece (f1ToDrop 1 B) 1) q = B 0 q.1 q.2 := by
      intro B hB
      have hh := (hB.2.2.2.1 1).2 q hq (-1) (by norm_num)
      have hdeg : (1 : ℤ) - (1 : ℕ) = 0 := by omega
      rw [hdeg, zpow_zero, one_mul] at hh
      simpa [f1NegMom, f1Piece, f1ToDrop, neg_smul, one_smul] using hh
    have ha1 := hsk1 0 q hq
    have ha2 := hsk2 0 q hq
    unfold f1ZAdjoint f1OfDrop f1ZSmul at ha1 ha2
    rw [ite_eq_left (by omega : (0 : ℤ) ≤ 1)] at ha1 ha2
    change f1DropAdjoint (f1ToDrop 1 B₁) 1 q.1 q.2 = -1 * B₁ 0 q.1 q.2 at ha1
    change f1DropAdjoint (f1ToDrop 1 B₂) 1 q.1 q.2 = -1 * B₂ 0 q.1 q.2 at ha2
    rw [s2DropAdjoint_one, hhom0 B₁ hB1] at ha1
    rw [s2DropAdjoint_one, hhom0 B₂ hB2] at ha2
    linear_combination (ha1 - ha2) / 2 - hsum_eq / 2
  -- Step 2: [B, P]_0 = 0 and [B, P]_{-1} = {H, P_{-1}} for any B with σ_1(B) = H on U.
  have hcomm_calc : ∀ (B : F1ZSym), (∀ q ∈ U, f1Principal 1 B q = H q) →
      (∀ q ∈ U, f1ZComm 1 0 B P 0 q.1 q.2 = 0) ∧
      (∀ q ∈ U, f1ZComm 1 0 B P (-1) q.1 q.2 = f1Poisson H (f1UnitLog P) q) := by
    intro B hBH
    have hP0_one : ∀ z ∈ U, f1Piece (f1ToDrop 0 P) 0 z = 1 := fun z hz => by
      simpa [f1Piece, f1ToDrop] using hU1.2 z hz
    constructor
    · intro q hq
      unfold f1ZComm f1ZSub f1ZProd f1OfDrop
      rw [ite_eq_left (by omega : (0 : ℤ) ≤ 1 + 0), ite_eq_left (by omega : (0 : ℤ) ≤ 0 + 1)]
      change f1DropProd (f1ToDrop 1 B) (f1ToDrop 0 P) 1 q.1 q.2 -
        f1DropProd (f1ToDrop 0 P) (f1ToDrop 1 B) 1 q.1 q.2 = 0
      rw [s2DropProd_one, s2DropProd_one]
      have h1 : ∑ i : Fin 3, f1DP i (f1Piece (f1ToDrop 1 B) 0) q *
          f1DY i (f1Piece (f1ToDrop 0 P) 0) q = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [s2DY_congr i hU hP0_one hq, s2DY_const, mul_zero]
      have h2 : ∑ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q *
          f1DY i (f1Piece (f1ToDrop 1 B) 0) q = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [s2DP_congr i hU hP0_one hq, s2DP_const, zero_mul]
      rw [h1, h2]
      simp only [f1ToDrop, Nat.cast_zero, sub_zero, Nat.cast_one, zero_sub, sub_self]
      ring
    · intro q hq
      unfold f1ZComm f1ZSub f1ZProd f1OfDrop
      rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 1 + 0), ite_eq_left (by omega : (-1 : ℤ) ≤ 0 + 1)]
      change f1DropProd (f1ToDrop 1 B) (f1ToDrop 0 P) 2 q.1 q.2 -
        f1DropProd (f1ToDrop 0 P) (f1ToDrop 1 B) 2 q.1 q.2 = f1Poisson H (f1UnitLog P) q
      have hDrop2 : ∀ (A C : F1DropSym),
          f1DropProd A C 2 q.1 q.2 =
            A 0 q.1 q.2 * C 2 q.1 q.2 + A 1 q.1 q.2 * C 1 q.1 q.2 + A 2 q.1 q.2 * C 0 q.1 q.2 +
            (∑ i : Fin 3, f1DP i (f1Piece A 0) q * f1DY i (f1Piece C 1) q) +
            (∑ i : Fin 3, f1DP i (f1Piece A 1) q * f1DY i (f1Piece C 0) q) +
            f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece A 0) q * f1IterY α (f1Piece C 0) q) := by
        intro A C
        unfold f1DropProd
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
          s2MultiSum_zero, s2MultiSum_one]
        simp only [f1MultiFact, f1IterP, f1IterY, f1Piece, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
          Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one, Fin.sum_univ_three]
        ring
      rw [hDrop2, hDrop2]
      have hDY_P0 : ∀ i : Fin 3, f1DY i (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun i => by
        rw [s2DY_congr i hU hP0_one hq, s2DY_const]
      have hDP_P0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun i => by
        rw [s2DP_congr i hU hP0_one hq, s2DP_const]
      have hmsY : f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 1 B) 0) q * f1IterY α (f1Piece (f1ToDrop 0 P) 0) q) = 0 := by
        rw [s2MultiSum_two]
        have hkill : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = 2 →
            f1IterY α (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun α hα =>
          s2IterY_const_zero_of_pos α (by omega) 1 hU hP0_one hq
        simp only [hkill ![0, 0, 2] rfl, hkill ![0, 1, 1] rfl, hkill ![0, 2, 0] rfl,
          hkill ![1, 0, 1] rfl, hkill ![1, 1, 0] rfl, hkill ![2, 0, 0] rfl, mul_zero, add_zero]
      have hmsP : f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 0 P) 0) q * f1IterY α (f1Piece (f1ToDrop 1 B) 0) q) = 0 := by
        rw [s2MultiSum_two]
        have hkill : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = 2 →
            f1IterP α (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun α hα =>
          s2IterP_const_zero_of_pos α (by omega) 1 hU hP0_one hq
        simp only [hkill ![0, 0, 2] rfl, hkill ![0, 1, 1] rfl, hkill ![0, 2, 0] rfl,
          hkill ![1, 0, 1] rfl, hkill ![1, 1, 0] rfl, hkill ![2, 0, 0] rfl, mul_zero, zero_mul, add_zero]
      have hB1_eq : Set.EqOn (f1Piece (f1ToDrop 1 B) 0) H U := fun z hz => by
        simpa [f1Piece, f1ToDrop, f1Principal] using hBH z hz
      have hP1_eq : f1Piece (f1ToDrop 0 P) 1 = f1UnitLog P := by
        ext z; simp [f1Piece, f1ToDrop, f1UnitLog, f1Principal]
      rw [hmsY, hmsP]
      simp only [hDY_P0, hDP_P0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hP1_eq]
      have hPois :
          (∑ i : Fin 3, f1DP i (f1Piece (f1ToDrop 1 B) 0) q * f1DY i (f1UnitLog P) q) -
          (∑ i : Fin 3, f1DP i (f1UnitLog P) q * f1DY i (f1Piece (f1ToDrop 1 B) 0) q) =
          f1Poisson H (f1UnitLog P) q := by
        unfold f1Poisson
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [s2DP_congr i hU hB1_eq hq, s2DY_congr i hU hB1_eq hq]
        ring
      have htop : f1ToDrop 1 B 0 q.1 q.2 * f1ToDrop 0 P 2 q.1 q.2 +
          f1ToDrop 1 B 1 q.1 q.2 * f1ToDrop 0 P 1 q.1 q.2 +
          f1ToDrop 1 B 2 q.1 q.2 * f1ToDrop 0 P 0 q.1 q.2 =
          f1ToDrop 0 P 0 q.1 q.2 * f1ToDrop 1 B 2 q.1 q.2 +
          f1ToDrop 0 P 1 q.1 q.2 * f1ToDrop 1 B 1 q.1 q.2 +
          f1ToDrop 0 P 2 q.1 q.2 * f1ToDrop 1 B 0 q.1 q.2 := by ring
      linear_combination htop + hPois
  have hc1 := hcomm_calc B₁ (fun q hq => (hH q hq).1)
  have hc2 := hcomm_calc B₂ (fun q hq => (hH q hq).2)
  refine ⟨?_, ⟨fun q hq => by rw [hc1.1 q hq, hc2.1 q hq],
      fun q hq => by rw [hc1.2 q hq, hc2.2 q hq]⟩, hc1.2⟩
  intro d hd q hq
  unfold f1ZSub
  by_cases hd1 : 1 < d
  · rw [hB1.1 d hd1 q hq, hB2.1 d hd1 q hq, sub_self]
  · have hcases : d = 1 ∨ d = 0 := by omega
    rcases hcases with rfl | rfl
    · change f1Principal 1 B₁ q - f1Principal 1 B₂ q = 0
      rw [(hH q hq).1, (hH q hq).2, sub_self]
    · rw [hB0_eq q hq, sub_self]

/-! ### Part E: Clause (5) — Moyal Third-Order Bracket and Explicit Witness `48 a³ / p₀ ≠ 0` -/

private def s2LapD (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, f1DP i (f1DY i f) q

private theorem s2LapD_analyticOnNhd {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s2LapD f) U :=
  Finset.analyticOnNhd_fun_sum _ fun i _ => s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hf)

private theorem s2LapD_congr {U : Set F1PhasePt} (hU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD f q = s2LapD g q :=
  Finset.sum_congr rfl fun i _ => s2DP_congr i hU (fun _ hz => s2DY_congr i hU hfg hz) hq

private theorem s2LapD_add {f g : F1PhasePt → ℂ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (fun z => f z + g z) q = s2LapD f q + s2LapD g q := by
  unfold s2LapD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdy : Set.EqOn (f1DY i (fun z => f z + g z)) (fun z => f1DY i f z + f1DY i g z) U :=
    fun z hz => s2DirD_add (s2DirY i) (hf z hz).differentiableAt (hg z hz).differentiableAt
  rw [s2DP_congr i hU hdy hq]
  exact s2DirD_add (s2DirP i) (s2DY_analyticOnNhd i hf q hq).differentiableAt
    (s2DY_analyticOnNhd i hg q hq).differentiableAt

private theorem s2LapD_smul (c : ℂ) {f : F1PhasePt → ℂ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (fun z => c * f z) q = c * s2LapD f q := by
  unfold s2LapD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdy : Set.EqOn (f1DY i (fun z => c * f z)) (fun z => c * f1DY i f z) U :=
    fun z hz => s2DirD_smul (s2DirY i) c (hf z hz).differentiableAt
  rw [s2DP_congr i hU hdy hq]
  exact s2DirD_smul (s2DirP i) c (s2DY_analyticOnNhd i hf q hq).differentiableAt

private theorem s2LapD_finset_sum {ι : Type} (s : Finset ι) {U : Set F1PhasePt} (hU : IsOpen U)
    (F : ι → F1PhasePt → ℂ) (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (fun z => ∑ a ∈ s, F a z) q = ∑ a ∈ s, s2LapD (F a) q := by
  unfold s2LapD
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdy : Set.EqOn (f1DY i (fun z => ∑ a ∈ s, F a z)) (fun z => ∑ a ∈ s, f1DY i (F a) z) U :=
    fun z hz => s2DirD_finset_sum s (s2DirY i) F fun a ha => (hF a ha z hz).differentiableAt
  rw [s2DP_congr i hU hdy hq]
  exact s2DirD_finset_sum s (s2DirP i) (fun a => f1DY i (F a))
    fun a ha => (s2DY_analyticOnNhd i (hF a ha) q hq).differentiableAt

private theorem s2LapD_comm_dir (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (s2DirD v f) q = s2DirD v (s2LapD f) q := by
  unfold s2LapD
  rw [s2DirD_finset_sum Finset.univ v (fun i => f1DP i (f1DY i f))
    fun i _ => (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hf) q hq).differentiableAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdy : Set.EqOn (f1DY i (s2DirD v f)) (s2DirD v (f1DY i f)) U :=
    fun z hz => s2DirD_comm (s2DirY i) v (hf z hz)
  rw [s2DP_congr i hU hdy hq]
  exact s2DirD_comm (s2DirP i) v (s2DY_analyticOnNhd i hf q hq)

private theorem s2LapD_mul {U : Set F1PhasePt} (hU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (fun z => f z * g z) q =
      (∑ i : Fin 3, f1DP i (f1DY i f) q * g q) +
      (∑ i : Fin 3, f q * f1DP i (f1DY i g) q) +
      (∑ i : Fin 3, f1DP i f q * f1DY i g q) +
      (∑ i : Fin 3, f1DY i f q * f1DP i g q) := by
  unfold s2LapD
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdy : Set.EqOn (f1DY i (fun z => f z * g z))
      (fun z => f1DY i f z * g z + f z * f1DY i g z) U :=
    fun z hz => s2DirD_mul (s2DirY i) (hf z hz).differentiableAt (hg z hz).differentiableAt
  rw [s2DP_congr i hU hdy hq, s2DP_eq,
    s2DirD_add (s2DirP i) (((s2DY_analyticOnNhd i hf).mul hg) q hq).differentiableAt
      ((hf.mul (s2DY_analyticOnNhd i hg)) q hq).differentiableAt,
    s2DirD_mul (s2DirP i) (s2DY_analyticOnNhd i hf q hq).differentiableAt (hg q hq).differentiableAt,
    s2DirD_mul (s2DirP i) (hf q hq).differentiableAt (s2DY_analyticOnNhd i hg q hq).differentiableAt]
  simp only [← s2DP_eq]
  ring

/-- Four commuting bilinear differential combinators `(opA, opB, opL, opR)` acting on
`opMul f g = f * g`, used to compute the Weyl product through drop 3 with zero combinatorial blowup. -/
private def s2OpMul (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ := fun q => f q * g q

private def s2OpA (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, F (f1DP i f) (f1DY i g) q

private def s2OpB (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, F (f1DY i f) (f1DP i g) q

private def s2OpL (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, F (f1DP i (f1DY i f)) g q

private def s2OpR (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, F f (f1DP i (f1DY i g)) q

private theorem s2OpA_apply (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) (q : F1PhasePt) :
    s2OpA F f g q = ∑ i : Fin 3, F (f1DP i f) (f1DY i g) q := rfl

private theorem s2OpB_apply (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) (q : F1PhasePt) :
    s2OpB F f g q = ∑ i : Fin 3, F (f1DY i f) (f1DP i g) q := rfl

private theorem s2OpL_apply (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) (q : F1PhasePt) :
    s2OpL F f g q = ∑ i : Fin 3, F (f1DP i (f1DY i f)) g q := rfl

private theorem s2OpR_apply (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (f g : F1PhasePt → ℂ) (q : F1PhasePt) :
    s2OpR F f g q = ∑ i : Fin 3, F f (f1DP i (f1DY i g)) q := rfl

private def s2Mon (a b l r : ℕ) (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  s2OpA^[a] (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul))) f g

private theorem s2Mon_analyticOnNhd (a b l r : ℕ) {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (s2Mon a b l r f g) U := by
  have hR : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ (F u v) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
        AnalyticOnNhd ℂ (s2OpR^[n] F u v) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv
      rw [Function.iterate_succ_apply']
      exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
        ih u _ hu (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hv))
  have hL : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ (F u v) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
        AnalyticOnNhd ℂ (s2OpL^[n] F u v) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv
      rw [Function.iterate_succ_apply']
      exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
        ih _ v (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hu)) hv
  have hB : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ (F u v) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
        AnalyticOnNhd ℂ (s2OpB^[n] F u v) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv
      rw [Function.iterate_succ_apply']
      exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
        ih _ _ (s2DY_analyticOnNhd i hu) (s2DP_analyticOnNhd i hv)
  have hA : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ (F u v) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
        AnalyticOnNhd ℂ (s2OpA^[n] F u v) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv
      rw [Function.iterate_succ_apply']
      exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
        ih _ _ (s2DP_analyticOnNhd i hu) (s2DY_analyticOnNhd i hv)
  unfold s2Mon
  exact hA a _ (hB b _ (hL l _ (hR r _ (fun u v hu hv => hu.mul hv)))) f g hf hg

private theorem s2Mon_congr (a b l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f₁ f₂ g₁ g₂ : F1PhasePt → ℂ} (hf : Set.EqOn f₁ f₂ U) (hg : Set.EqOn g₁ g₂ U) :
    Set.EqOn (s2Mon a b l r f₁ g₁) (s2Mon a b l r f₂ g₂) U := by
  have hR : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
        Set.EqOn (s2OpR^[n] F u₁ v₁) (s2OpR^[n] F u₂ v₂) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u₁ u₂ v₁ v₂ hu hv q hq
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ _ _ hu (fun z hz => s2DP_congr i hU (fun w hw => s2DY_congr i hU hv hw) hz) hq
  have hL : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
        Set.EqOn (s2OpL^[n] F u₁ v₁) (s2OpL^[n] F u₂ v₂) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u₁ u₂ v₁ v₂ hu hv q hq
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ _ _ (fun z hz => s2DP_congr i hU (fun w hw => s2DY_congr i hU hu hw) hz) hv hq
  have hB : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
        Set.EqOn (s2OpB^[n] F u₁ v₁) (s2OpB^[n] F u₂ v₂) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u₁ u₂ v₁ v₂ hu hv q hq
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ _ _ (fun z hz => s2DY_congr i hU hu hz) (fun z hz => s2DP_congr i hU hv hz) hq
  have hA : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
        Set.EqOn (s2OpA^[n] F u₁ v₁) (s2OpA^[n] F u₂ v₂) U := by
    intro n F hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u₁ u₂ v₁ v₂ hu hv q hq
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ _ _ (fun z hz => s2DP_congr i hU hu hz) (fun z hz => s2DY_congr i hU hv hz) hq
  unfold s2Mon
  exact hA a _ (hB b _ (hL l _ (hR r _ (fun _ _ _ _ hu hv q hq => by
    change _ * _ = _ * _; rw [hu hq, hv hq])))) f₁ f₂ g₁ g₂ hf hg

private theorem s2Mon_opR_succ (a b l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2OpR (s2Mon a b l r) f g q = s2Mon a b l (r + 1) f g q := by
  -- Push s2OpR past s2OpA^a, s2OpB^b, s2OpL^l using commutativity of directional derivatives.
  have hpushA : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpR (s2OpA^[n] F) u v z = s2OpA^[n] (s2OpR F) u v z := by
    intro n F hF
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      simp only [s2OpR_apply, s2OpA_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := ih (f1DP j u) (f1DY j v) (s2DP_analyticOnNhd j hu) (s2DY_analyticOnNhd j hv) z hz
      rw [← h1]
      simp only [s2OpR_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : Set.EqOn (f1DY j (f1DP i (f1DY i v))) (f1DP i (f1DY i (f1DY j v))) U := fun w hw => by
        rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hv w hw)]
        exact s2DP_congr i hU (fun x hx => s2DY_DY_comm j i (hv x hx)) hw
      have hcongr_n : ∀ m (G : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
          (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (G u₁ v₁) (G u₂ v₂) U) →
          ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
            Set.EqOn (s2OpA^[m] G u₁ v₁) (s2OpA^[m] G u₂ v₂) U := by
        intro m G hG; induction m with
        | zero => exact hG
        | succ m ihm =>
          intro u₁ u₂ v₁ v₂ hu' hv' w hw
          simp only [Function.iterate_succ_apply']
          exact Finset.sum_congr rfl fun k _ =>
            ihm _ _ _ _ (fun x hx => s2DP_congr k hU hu' hx) (fun x hx => s2DY_congr k hU hv' hx) hw
      exact hcongr_n n F hF _ _ _ _ (fun _ _ => rfl) hcomm hz
  have hpushB : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpR (s2OpB^[n] F) u v z = s2OpB^[n] (s2OpR F) u v z := by
    intro n F hF
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      simp only [s2OpR_apply, s2OpB_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := ih (f1DY j u) (f1DP j v) (s2DY_analyticOnNhd j hu) (s2DP_analyticOnNhd j hv) z hz
      rw [← h1]
      simp only [s2OpR_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : Set.EqOn (f1DP j (f1DP i (f1DY i v))) (f1DP i (f1DY i (f1DP j v))) U := fun w hw => by
        rw [s2DP_DP_comm j i (s2DY_analyticOnNhd i hv w hw)]
        exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (hv x hx)) hw
      have hcongr_n : ∀ m (G : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
          (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (G u₁ v₁) (G u₂ v₂) U) →
          ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
            Set.EqOn (s2OpB^[m] G u₁ v₁) (s2OpB^[m] G u₂ v₂) U := by
        intro m G hG; induction m with
        | zero => exact hG
        | succ m ihm =>
          intro u₁ u₂ v₁ v₂ hu' hv' w hw
          simp only [Function.iterate_succ_apply']
          exact Finset.sum_congr rfl fun k _ =>
            ihm _ _ _ _ (fun x hx => s2DY_congr k hU hu' hx) (fun x hx => s2DP_congr k hU hv' hx) hw
      exact hcongr_n n F hF _ _ _ _ (fun _ _ => rfl) hcomm hz
  have hpushL : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      ∀ u v z, s2OpR (s2OpL^[n] F) u v z = s2OpL^[n] (s2OpR F) u v z := by
    intro n F
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro u v z
      simp only [Function.iterate_succ_apply']
      simp only [s2OpR_apply, s2OpL_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ih (f1DP j (f1DY j u)) v z
  have hcongr_LR : ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
      Set.EqOn (s2OpL^[l] (s2OpR^[r] s2OpMul) u₁ v₁) (s2OpL^[l] (s2OpR^[r] s2OpMul) u₂ v₂) U :=
    fun u₁ u₂ v₁ v₂ hu hv => s2Mon_congr 0 0 l r hU hu hv
  have hcongr_BLR : ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
      Set.EqOn (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₁ v₁)
        (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₂ v₂) U :=
    fun u₁ u₂ v₁ v₂ hu hv => s2Mon_congr 0 b l r hU hu hv
  unfold s2Mon
  rw [hpushA a _ hcongr_BLR f g hf hg q hq]
  have hA_eq : ∀ n (F₁ F₂ : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U, F₁ u v z = F₂ u v z) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpA^[n] F₁ u v z = s2OpA^[n] F₂ u v z := by
    intro n F₁ F₂ hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ (s2DP_analyticOnNhd i hu) (s2DY_analyticOnNhd i hv) z hz
  refine hA_eq a _ _ (fun u v hu hv z hz => ?_) f g hf hg q hq
  rw [hpushB b _ hcongr_LR u v hu hv z hz]
  have hB_eq : ∀ n (F₁ F₂ : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U, F₁ u v z = F₂ u v z) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpB^[n] F₁ u v z = s2OpB^[n] F₂ u v z := by
    intro n F₁ F₂ hF
    induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ (s2DY_analyticOnNhd i hu) (s2DP_analyticOnNhd i hv) z hz
  refine hB_eq b _ _ (fun u' v' _ _ z' _ => ?_) u v hu hv z hz
  rw [hpushL l _ u' v' z', Function.iterate_succ_apply']

private theorem s2Mon_opL_succ (a b l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2OpL (s2Mon a b l r) f g q = s2Mon a b (l + 1) r f g q := by
  have hpushA : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpL (s2OpA^[n] F) u v z = s2OpA^[n] (s2OpL F) u v z := by
    intro n F hF
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      simp only [s2OpL_apply, s2OpA_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := ih (f1DP j u) (f1DY j v) (s2DP_analyticOnNhd j hu) (s2DY_analyticOnNhd j hv) z hz
      rw [← h1]
      simp only [s2OpL_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : Set.EqOn (f1DP j (f1DP i (f1DY i u))) (f1DP i (f1DY i (f1DP j u))) U := fun w hw => by
        rw [s2DP_DP_comm j i (s2DY_analyticOnNhd i hu w hw)]
        exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (hu x hx)) hw
      have hcongr_n : ∀ m (G : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
          (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (G u₁ v₁) (G u₂ v₂) U) →
          ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
            Set.EqOn (s2OpA^[m] G u₁ v₁) (s2OpA^[m] G u₂ v₂) U := by
        intro m G hG; induction m with
        | zero => exact hG
        | succ m ihm =>
          intro u₁ u₂ v₁ v₂ hu' hv' w hw
          simp only [Function.iterate_succ_apply']
          exact Finset.sum_congr rfl fun k _ =>
            ihm _ _ _ _ (fun x hx => s2DP_congr k hU hu' hx) (fun x hx => s2DY_congr k hU hv' hx) hw
      exact hcongr_n n F hF _ _ _ _ hcomm (fun _ _ => rfl) hz
  have hpushB : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpL (s2OpB^[n] F) u v z = s2OpB^[n] (s2OpL F) u v z := by
    intro n F hF
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      simp only [s2OpL_apply, s2OpB_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := ih (f1DY j u) (f1DP j v) (s2DY_analyticOnNhd j hu) (s2DP_analyticOnNhd j hv) z hz
      rw [← h1]
      simp only [s2OpL_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : Set.EqOn (f1DY j (f1DP i (f1DY i u))) (f1DP i (f1DY i (f1DY j u))) U := fun w hw => by
        rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hu w hw)]
        exact s2DP_congr i hU (fun x hx => s2DY_DY_comm j i (hu x hx)) hw
      have hcongr_n : ∀ m (G : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
          (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (G u₁ v₁) (G u₂ v₂) U) →
          ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
            Set.EqOn (s2OpB^[m] G u₁ v₁) (s2OpB^[m] G u₂ v₂) U := by
        intro m G hG; induction m with
        | zero => exact hG
        | succ m ihm =>
          intro u₁ u₂ v₁ v₂ hu' hv' w hw
          simp only [Function.iterate_succ_apply']
          exact Finset.sum_congr rfl fun k _ =>
            ihm _ _ _ _ (fun x hx => s2DY_congr k hU hu' hx) (fun x hx => s2DP_congr k hU hv' hx) hw
      exact hcongr_n n F hF _ _ _ _ hcomm (fun _ _ => rfl) hz
  have hcongr_LR : ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
      Set.EqOn (s2OpL^[l] (s2OpR^[r] s2OpMul) u₁ v₁) (s2OpL^[l] (s2OpR^[r] s2OpMul) u₂ v₂) U :=
    fun u₁ u₂ v₁ v₂ hu hv => s2Mon_congr 0 0 l r hU hu hv
  have hcongr_BLR : ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
      Set.EqOn (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₁ v₁)
        (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₂ v₂) U :=
    fun u₁ u₂ v₁ v₂ hu hv => s2Mon_congr 0 b l r hU hu hv
  unfold s2Mon
  rw [hpushA a _ hcongr_BLR f g hf hg q hq]
  have hA_eq : ∀ n (F₁ F₂ : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U, F₁ u v z = F₂ u v z) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpA^[n] F₁ u v z = s2OpA^[n] F₂ u v z := by
    intro n F₁ F₂ hF; induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ (s2DP_analyticOnNhd i hu) (s2DY_analyticOnNhd i hv) z hz
  refine hA_eq a _ _ (fun u v hu hv z hz => ?_) f g hf hg q hq
  rw [hpushB b _ hcongr_LR u v hu hv z hz]
  have hB_eq : ∀ n (F₁ F₂ : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U, F₁ u v z = F₂ u v z) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpB^[n] F₁ u v z = s2OpB^[n] F₂ u v z := by
    intro n F₁ F₂ hF; induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ =>
        ih _ _ (s2DY_analyticOnNhd i hu) (s2DP_analyticOnNhd i hv) z hz
  refine hB_eq b _ _ (fun u' v' _ _ z' _ => ?_) u v hu hv z hz
  rw [Function.iterate_succ_apply']

private theorem s2Mon_opB_succ (a b l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2OpB (s2Mon a b l r) f g q = s2Mon a (b + 1) l r f g q := by
  have hpushA : ∀ n (F : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (F u₁ v₁) (F u₂ v₂) U) →
      ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2OpB (s2OpA^[n] F) u v z = s2OpA^[n] (s2OpB F) u v z := by
    intro n F hF
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro u v hu hv z hz
      simp only [Function.iterate_succ_apply']
      simp only [s2OpB_apply, s2OpA_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := ih (f1DP j u) (f1DY j v) (s2DP_analyticOnNhd j hu) (s2DY_analyticOnNhd j hv) z hz
      rw [← h1]
      simp only [s2OpB_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc1 : Set.EqOn (f1DP j (f1DY i u)) (f1DY i (f1DP j u)) U :=
        fun w hw => s2DP_DY_comm j i (hu w hw)
      have hc2 : Set.EqOn (f1DY j (f1DP i v)) (f1DP i (f1DY j v)) U :=
        fun w hw => s2DY_DP_comm j i (hv w hw)
      have hcongr_n : ∀ m (G : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
          (∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U → Set.EqOn (G u₁ v₁) (G u₂ v₂) U) →
          ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
            Set.EqOn (s2OpA^[m] G u₁ v₁) (s2OpA^[m] G u₂ v₂) U := by
        intro m G hG; induction m with
        | zero => exact hG
        | succ m ihm =>
          intro u₁ u₂ v₁ v₂ hu' hv' w hw
          simp only [Function.iterate_succ_apply']
          exact Finset.sum_congr rfl fun k _ =>
            ihm _ _ _ _ (fun x hx => s2DP_congr k hU hu' hx) (fun x hx => s2DY_congr k hU hv' hx) hw
      exact hcongr_n n F hF _ _ _ _ hc1 hc2 hz
  have hcongr_BLR : ∀ u₁ u₂ v₁ v₂, Set.EqOn u₁ u₂ U → Set.EqOn v₁ v₂ U →
      Set.EqOn (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₁ v₁)
        (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)) u₂ v₂) U :=
    fun u₁ u₂ v₁ v₂ hu hv => s2Mon_congr 0 b l r hU hu hv
  unfold s2Mon
  rw [hpushA a _ hcongr_BLR f g hf hg q hq]
  have hA_eq : ∀ n (F₁ F₂ : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      (∀ u v z, F₁ u v z = F₂ u v z) →
      ∀ u v z, s2OpA^[n] F₁ u v z = s2OpA^[n] F₂ u v z := by
    intro n F₁ F₂ hF; induction n with
    | zero => exact hF
    | succ n ih =>
      intro u v z
      simp only [Function.iterate_succ_apply']
      exact Finset.sum_congr rfl fun i _ => ih _ _ z
  exact hA_eq a _ _ (fun u v z => by rw [Function.iterate_succ_apply']) f g q

private theorem s2LapD_s2Mon (a b l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2LapD (s2Mon a b l r f g) q =
      s2Mon (a + 1) b l r f g q + s2Mon a (b + 1) l r f g q +
      s2Mon a b (l + 1) r f g q + s2Mon a b l (r + 1) f g q := by
  -- Prove the general push-down for any monomial `s2OpA^[a] (s2OpB^[b] (s2OpL^[l] (s2OpR^[r] s2OpMul)))`:
  have hstep : ∀ (a b l r : ℕ) (u v : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
        s2LapD (s2Mon a b l r u v) z =
          s2OpA (s2Mon a b l r) u v z + s2OpB (s2Mon a b l r) u v z +
          s2OpL (s2Mon a b l r) u v z + s2OpR (s2Mon a b l r) u v z := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro l
        induction l with
        | zero =>
          intro r
          induction r with
          | zero =>
            intro u v hu hv z hz
            change s2LapD (fun w => u w * v w) z = _
            rw [s2LapD_mul hU hu hv hz]
            unfold s2OpA s2OpB s2OpL s2OpR s2Mon s2OpMul
            simp only [Function.iterate_zero_apply]
            ring
          | succ r ihr =>
            intro u v hu hv z hz
            have hdef : s2Mon 0 0 0 (r + 1) u v =
                fun w => ∑ i : Fin 3, s2Mon 0 0 0 r u (f1DP i (f1DY i v)) w := by
              ext w; unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
            rw [hdef, s2LapD_finset_sum Finset.univ hU _
              (fun i _ => s2Mon_analyticOnNhd 0 0 0 r hu (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hv))) hz]
            have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
              ihr u (f1DP i (f1DY i v)) hu (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hv)) z hz
            rw [hsum]
            simp only [Finset.sum_add_distrib]
            have hA : (∑ i : Fin 3, s2OpA (s2Mon 0 0 0 r) u (f1DP i (f1DY i v)) z) =
                s2OpA (s2Mon 0 0 0 (r + 1)) u v z := by
              unfold s2OpA
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdef2 : s2Mon 0 0 0 (r + 1) (f1DP j u) (f1DY j v) z =
                  ∑ i : Fin 3, s2Mon 0 0 0 r (f1DP j u) (f1DP i (f1DY i (f1DY j v))) z := by
                unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
              rw [hdef2]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hc : Set.EqOn (f1DY j (f1DP i (f1DY i v))) (f1DP i (f1DY i (f1DY j v))) U := fun w hw => by
                rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hv w hw)]
                exact s2DP_congr i hU (fun x hx => s2DY_DY_comm j i (hv x hx)) hw
              exact s2Mon_congr 0 0 0 r hU (fun _ _ => rfl) hc hz
            have hB : (∑ i : Fin 3, s2OpB (s2Mon 0 0 0 r) u (f1DP i (f1DY i v)) z) =
                s2OpB (s2Mon 0 0 0 (r + 1)) u v z := by
              unfold s2OpB
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdef2 : s2Mon 0 0 0 (r + 1) (f1DY j u) (f1DP j v) z =
                  ∑ i : Fin 3, s2Mon 0 0 0 r (f1DY j u) (f1DP i (f1DY i (f1DP j v))) z := by
                unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
              rw [hdef2]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hc : Set.EqOn (f1DP j (f1DP i (f1DY i v))) (f1DP i (f1DY i (f1DP j v))) U := fun w hw => by
                rw [s2DP_DP_comm j i (s2DY_analyticOnNhd i hv w hw)]
                exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (hv x hx)) hw
              exact s2Mon_congr 0 0 0 r hU (fun _ _ => rfl) hc hz
            have hL : (∑ i : Fin 3, s2OpL (s2Mon 0 0 0 r) u (f1DP i (f1DY i v)) z) =
                s2OpL (s2Mon 0 0 0 (r + 1)) u v z := by
              unfold s2OpL; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
            have hR : (∑ i : Fin 3, s2OpR (s2Mon 0 0 0 r) u (f1DP i (f1DY i v)) z) =
                s2OpR (s2Mon 0 0 0 (r + 1)) u v z := by
              unfold s2OpR; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdef2 : s2Mon 0 0 0 (r + 1) u (f1DP j (f1DY j v)) z =
                  ∑ i : Fin 3, s2Mon 0 0 0 r u (f1DP i (f1DY i (f1DP j (f1DY j v)))) z := by
                unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
              rw [hdef2]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hc : Set.EqOn (f1DP j (f1DY j (f1DP i (f1DY i v))))
                  (f1DP i (f1DY i (f1DP j (f1DY j v)))) U := fun w hw => by
                have h2 : Set.EqOn (f1DY j (f1DP i (f1DY i v))) (f1DP i (f1DY i (f1DY j v))) U := fun x hx => by
                  rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hv x hx)]
                  exact s2DP_congr i hU (fun y hy => s2DY_DY_comm j i (hv y hy)) hx
                rw [s2DP_congr j hU h2 hw, s2DP_DP_comm j i (s2DY_analyticOnNhd i (s2DY_analyticOnNhd j hv) w hw)]
                exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (s2DY_analyticOnNhd j hv x hx)) hw
              exact s2Mon_congr 0 0 0 r hU (fun _ _ => rfl) hc hz
            rw [hA, hB, hL, hR]
        | succ l ihl =>
          intro r u v hu hv z hz
          have hdef : s2Mon 0 0 (l + 1) r u v =
              fun w => ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i u)) v w := by
            ext w; unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hdef, s2LapD_finset_sum Finset.univ hU _
            (fun i _ => s2Mon_analyticOnNhd 0 0 l r (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hu)) hv) hz]
          have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
            ihl r (f1DP i (f1DY i u)) v (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hu)) hv z hz
          rw [hsum]
          simp only [Finset.sum_add_distrib]
          have hA : (∑ i : Fin 3, s2OpA (s2Mon 0 0 l r) (f1DP i (f1DY i u)) v z) =
              s2OpA (s2Mon 0 0 (l + 1) r) u v z := by
            unfold s2OpA; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hdef2 : s2Mon 0 0 (l + 1) r (f1DP j u) (f1DY j v) z =
                ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i (f1DP j u))) (f1DY j v) z := by
              unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
            rw [hdef2]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : Set.EqOn (f1DP j (f1DP i (f1DY i u))) (f1DP i (f1DY i (f1DP j u))) U := fun w hw => by
              rw [s2DP_DP_comm j i (s2DY_analyticOnNhd i hu w hw)]
              exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (hu x hx)) hw
            exact s2Mon_congr 0 0 l r hU hc (fun _ _ => rfl) hz
          have hB : (∑ i : Fin 3, s2OpB (s2Mon 0 0 l r) (f1DP i (f1DY i u)) v z) =
              s2OpB (s2Mon 0 0 (l + 1) r) u v z := by
            unfold s2OpB; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hdef2 : s2Mon 0 0 (l + 1) r (f1DY j u) (f1DP j v) z =
                ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i (f1DY j u))) (f1DP j v) z := by
              unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
            rw [hdef2]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : Set.EqOn (f1DY j (f1DP i (f1DY i u))) (f1DP i (f1DY i (f1DY j u))) U := fun w hw => by
              rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hu w hw)]
              exact s2DP_congr i hU (fun x hx => s2DY_DY_comm j i (hu x hx)) hw
            exact s2Mon_congr 0 0 l r hU hc (fun _ _ => rfl) hz
          have hL : (∑ i : Fin 3, s2OpL (s2Mon 0 0 l r) (f1DP i (f1DY i u)) v z) =
              s2OpL (s2Mon 0 0 (l + 1) r) u v z := by
            unfold s2OpL; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hdef2 : s2Mon 0 0 (l + 1) r (f1DP j (f1DY j u)) v z =
                ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i (f1DP j (f1DY j u)))) v z := by
              unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
            rw [hdef2]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : Set.EqOn (f1DP j (f1DY j (f1DP i (f1DY i u))))
                (f1DP i (f1DY i (f1DP j (f1DY j u)))) U := fun w hw => by
              have h2 : Set.EqOn (f1DY j (f1DP i (f1DY i u))) (f1DP i (f1DY i (f1DY j u))) U := fun x hx => by
                rw [s2DY_DP_comm j i (s2DY_analyticOnNhd i hu x hx)]
                exact s2DP_congr i hU (fun y hy => s2DY_DY_comm j i (hu y hy)) hx
              rw [s2DP_congr j hU h2 hw, s2DP_DP_comm j i (s2DY_analyticOnNhd i (s2DY_analyticOnNhd j hu) w hw)]
              exact s2DP_congr i hU (fun x hx => s2DP_DY_comm j i (s2DY_analyticOnNhd j hu x hx)) hw
            exact s2Mon_congr 0 0 l r hU hc (fun _ _ => rfl) hz
          have hR : (∑ i : Fin 3, s2OpR (s2Mon 0 0 l r) (f1DP i (f1DY i u)) v z) =
              s2OpR (s2Mon 0 0 (l + 1) r) u v z := by
            unfold s2OpR; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hA, hB, hL, hR]
      | succ b ihb =>
        intro l r u v hu hv z hz
        have hdef : s2Mon 0 (b + 1) l r u v =
            fun w => ∑ i : Fin 3, s2Mon 0 b l r (f1DY i u) (f1DP i v) w := by
          ext w; unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [hdef, s2LapD_finset_sum Finset.univ hU _
          (fun i _ => s2Mon_analyticOnNhd 0 b l r (s2DY_analyticOnNhd i hu) (s2DP_analyticOnNhd i hv)) hz]
        have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
          ihb l r (f1DY i u) (f1DP i v) (s2DY_analyticOnNhd i hu) (s2DP_analyticOnNhd i hv) z hz
        rw [hsum]
        simp only [Finset.sum_add_distrib]
        have hA : (∑ i : Fin 3, s2OpA (s2Mon 0 b l r) (f1DY i u) (f1DP i v) z) =
            s2OpA (s2Mon 0 (b + 1) l r) u v z := by
          unfold s2OpA; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdef2 : s2Mon 0 (b + 1) l r (f1DP j u) (f1DY j v) z =
              ∑ i : Fin 3, s2Mon 0 b l r (f1DY i (f1DP j u)) (f1DP i (f1DY j v)) z := by
            unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hdef2]
          refine Finset.sum_congr rfl fun i _ =>
            s2Mon_congr 0 b l r hU (fun w hw => s2DP_DY_comm j i (hu w hw))
              (fun w hw => s2DY_DP_comm j i (hv w hw)) hz
        have hB : (∑ i : Fin 3, s2OpB (s2Mon 0 b l r) (f1DY i u) (f1DP i v) z) =
            s2OpB (s2Mon 0 (b + 1) l r) u v z := by
          unfold s2OpB; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdef2 : s2Mon 0 (b + 1) l r (f1DY j u) (f1DP j v) z =
              ∑ i : Fin 3, s2Mon 0 b l r (f1DY i (f1DY j u)) (f1DP i (f1DP j v)) z := by
            unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hdef2]
          refine Finset.sum_congr rfl fun i _ =>
            s2Mon_congr 0 b l r hU (fun w hw => s2DY_DY_comm j i (hu w hw))
              (fun w hw => s2DP_DP_comm j i (hv w hw)) hz
        have hL : (∑ i : Fin 3, s2OpL (s2Mon 0 b l r) (f1DY i u) (f1DP i v) z) =
            s2OpL (s2Mon 0 (b + 1) l r) u v z := by
          unfold s2OpL; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdef2 : s2Mon 0 (b + 1) l r (f1DP j (f1DY j u)) v z =
              ∑ i : Fin 3, s2Mon 0 b l r (f1DY i (f1DP j (f1DY j u))) (f1DP i v) z := by
            unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hdef2]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hc : Set.EqOn (f1DP j (f1DY j (f1DY i u))) (f1DY i (f1DP j (f1DY j u))) U := fun w hw => by
            rw [s2DP_congr j hU (fun x hx => s2DY_DY_comm j i (hu x hx)) hw]
            exact s2DP_DY_comm j i (s2DY_analyticOnNhd j hu w hw)
          exact s2Mon_congr 0 b l r hU hc (fun _ _ => rfl) hz
        have hR : (∑ i : Fin 3, s2OpR (s2Mon 0 b l r) (f1DY i u) (f1DP i v) z) =
            s2OpR (s2Mon 0 (b + 1) l r) u v z := by
          unfold s2OpR; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdef2 : s2Mon 0 (b + 1) l r u (f1DP j (f1DY j v)) z =
              ∑ i : Fin 3, s2Mon 0 b l r (f1DY i u) (f1DP i (f1DP j (f1DY j v))) z := by
            unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [hdef2]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hc : Set.EqOn (f1DP j (f1DY j (f1DP i v))) (f1DP i (f1DP j (f1DY j v))) U := fun w hw => by
            rw [s2DP_congr j hU (fun x hx => s2DY_DP_comm j i (hv x hx)) hw]
            exact s2DP_DP_comm j i (s2DY_analyticOnNhd j hv w hw)
          exact s2Mon_congr 0 b l r hU (fun _ _ => rfl) hc hz
        rw [hA, hB, hL, hR]
    | succ a iha =>
      intro b l r u v hu hv z hz
      have hdef : s2Mon (a + 1) b l r u v =
          fun w => ∑ i : Fin 3, s2Mon a b l r (f1DP i u) (f1DY i v) w := by
        ext w; unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [hdef, s2LapD_finset_sum Finset.univ hU _
        (fun i _ => s2Mon_analyticOnNhd a b l r (s2DP_analyticOnNhd i hu) (s2DY_analyticOnNhd i hv)) hz]
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
        iha b l r (f1DP i u) (f1DY i v) (s2DP_analyticOnNhd i hu) (s2DY_analyticOnNhd i hv) z hz
      rw [hsum]
      simp only [Finset.sum_add_distrib]
      have hA : (∑ i : Fin 3, s2OpA (s2Mon a b l r) (f1DP i u) (f1DY i v) z) =
          s2OpA (s2Mon (a + 1) b l r) u v z := by
        unfold s2OpA; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdef2 : s2Mon (a + 1) b l r (f1DP j u) (f1DY j v) z =
            ∑ i : Fin 3, s2Mon a b l r (f1DP i (f1DP j u)) (f1DY i (f1DY j v)) z := by
          unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [hdef2]
        refine Finset.sum_congr rfl fun i _ =>
          s2Mon_congr a b l r hU (fun w hw => s2DP_DP_comm j i (hu w hw))
            (fun w hw => s2DY_DY_comm j i (hv w hw)) hz
      have hB : (∑ i : Fin 3, s2OpB (s2Mon a b l r) (f1DP i u) (f1DY i v) z) =
          s2OpB (s2Mon (a + 1) b l r) u v z := by
        unfold s2OpB; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdef2 : s2Mon (a + 1) b l r (f1DY j u) (f1DP j v) z =
            ∑ i : Fin 3, s2Mon a b l r (f1DP i (f1DY j u)) (f1DY i (f1DP j v)) z := by
          unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [hdef2]
        refine Finset.sum_congr rfl fun i _ =>
          s2Mon_congr a b l r hU (fun w hw => s2DY_DP_comm j i (hu w hw))
            (fun w hw => s2DP_DY_comm j i (hv w hw)) hz
      have hL : (∑ i : Fin 3, s2OpL (s2Mon a b l r) (f1DP i u) (f1DY i v) z) =
          s2OpL (s2Mon (a + 1) b l r) u v z := by
        unfold s2OpL; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdef2 : s2Mon (a + 1) b l r (f1DP j (f1DY j u)) v z =
            ∑ i : Fin 3, s2Mon a b l r (f1DP i (f1DP j (f1DY j u))) (f1DY i v) z := by
          unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [hdef2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : Set.EqOn (f1DP j (f1DY j (f1DP i u))) (f1DP i (f1DP j (f1DY j u))) U := fun w hw => by
          rw [s2DP_congr j hU (fun x hx => s2DY_DP_comm j i (hu x hx)) hw]
          exact s2DP_DP_comm j i (s2DY_analyticOnNhd j hu w hw)
        exact s2Mon_congr a b l r hU hc (fun _ _ => rfl) hz
      have hR : (∑ i : Fin 3, s2OpR (s2Mon a b l r) (f1DP i u) (f1DY i v) z) =
          s2OpR (s2Mon (a + 1) b l r) u v z := by
        unfold s2OpR; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdef2 : s2Mon (a + 1) b l r u (f1DP j (f1DY j v)) z =
            ∑ i : Fin 3, s2Mon a b l r (f1DP i u) (f1DY i (f1DP j (f1DY j v))) z := by
          unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [hdef2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : Set.EqOn (f1DP j (f1DY j (f1DY i v))) (f1DY i (f1DP j (f1DY j v))) U := fun w hw => by
          rw [s2DP_congr j hU (fun x hx => s2DY_DY_comm j i (hv x hx)) hw]
          exact s2DP_DY_comm j i (s2DY_analyticOnNhd j hv w hw)
        exact s2Mon_congr a b l r hU (fun _ _ => rfl) hc hz
      rw [hA, hB, hL, hR]
  rw [hstep a b l r f g hf hg q hq, s2Mon_opB_succ a b l r hU hf hg hq,
    s2Mon_opL_succ a b l r hU hf hg hq, s2Mon_opR_succ a b l r hU hf hg hq]
  have hA : s2OpA (s2Mon a b l r) f g q = s2Mon (a + 1) b l r f g q := by
    unfold s2Mon; rw [Function.iterate_succ_apply']
  rw [hA]

private theorem s2Mon_swap (a b : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a b 0 0 g f q = s2Mon b a 0 0 f g q := by
  induction a generalizing b f g with
  | zero =>
    induction b generalizing f g with
    | zero => exact mul_comm (g q) (f q)
    | succ b ihb =>
      have h1 : s2Mon 0 (b + 1) 0 0 g f q = ∑ i : Fin 3, s2Mon 0 b 0 0 (f1DY i g) (f1DP i f) q := by
        unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      have h2 : s2Mon (b + 1) 0 0 0 f g q = ∑ i : Fin 3, s2Mon b 0 0 0 (f1DP i f) (f1DY i g) q := by
        unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [h1, h2]
      exact Finset.sum_congr rfl fun i _ =>
        ihb (s2DP_analyticOnNhd i hf) (s2DY_analyticOnNhd i hg)
  | succ a iha =>
    have h1 : s2Mon (a + 1) b 0 0 g f q = ∑ i : Fin 3, s2Mon a b 0 0 (f1DP i g) (f1DY i f) q := by
      unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    rw [h1, ← s2Mon_opB_succ b a 0 0 hU hf hg hq]
    unfold s2OpB
    exact Finset.sum_congr rfl fun i _ =>
      iha b (s2DY_analyticOnNhd i hf) (s2DP_analyticOnNhd i hg)

private theorem s2LapD_iter_eq_multiSum (k : ℕ) (hk : k ≤ 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α f) q) =
      ((k.factorial : ℂ))⁻¹ * (s2LapD^[k] f) q := by
  have hcomm : ∀ i j : Fin 3, ∀ g, AnalyticOnNhd ℂ g U → ∀ z ∈ U,
      f1DP i (f1DY i (f1DP j (f1DY j g))) z = f1DP j (f1DY j (f1DP i (f1DY i g))) z := by
    intro i j g hg z hz
    have h1 : Set.EqOn (f1DY i (f1DP j (f1DY j g))) (f1DP j (f1DY j (f1DY i g))) U := fun w hw => by
      rw [s2DY_DP_comm i j (s2DY_analyticOnNhd j hg w hw)]
      exact s2DP_congr j hU (fun x hx => s2DY_DY_comm i j (hg x hx)) hw
    rw [s2DP_congr i hU h1 hz, s2DP_DP_comm i j (s2DY_analyticOnNhd j (s2DY_analyticOnNhd i hg) z hz)]
    exact s2DP_congr j hU (fun x hx => s2DP_DY_comm i j (s2DY_analyticOnNhd i hg x hx)) hz
  -- Rewrite `f1IterP α (f1IterY α f)` into iterated `D_i = f1DP i ∘ f1DY i`.
  let D : Fin 3 → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i g => f1DP i (f1DY i g)
  have hD_ana : ∀ i g, AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ (D i g) U :=
    fun i _ hg => s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hg)
  have hD_congr : ∀ i {g₁ g₂}, Set.EqOn g₁ g₂ U → Set.EqOn (D i g₁) (D i g₂) U :=
    fun i _ _ h z hz => s2DP_congr i hU (fun w hw => s2DY_congr i hU h hw) hz
  have hD_step : ∀ (i : Fin 3) (n : ℕ) g, AnalyticOnNhd ℂ g U → ∀ z ∈ U,
      (f1DP i)^[n] ((f1DY i)^[n] g) z = (D i)^[n] g z := by
    intro i n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro g hg z hz
      have hpush : ∀ m u, AnalyticOnNhd ℂ u U → ∀ w ∈ U,
          (f1DP i)^[m] (f1DY i u) w = f1DY i ((f1DP i)^[m] u) w := by
        intro m; induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro u hu w hw
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          rw [s2DP_congr i hU (ihm u hu) hw]
          have hiter_ana : ∀ k' v, AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ ((f1DP i)^[k'] v) U := by
            intro k'; induction k' with
            | zero => intro _ h; exact h
            | succ k' ihk => intro v hv; rw [Function.iterate_succ_apply']; exact s2DP_analyticOnNhd i (ihk v hv)
          exact s2DP_DY_comm i i (hiter_ana m u hu w hw)
      have hiterY_ana : ∀ m v, AnalyticOnNhd ℂ v U → AnalyticOnNhd ℂ ((f1DY i)^[m] v) U := by
        intro m; induction m with
        | zero => intro _ h; exact h
        | succ m ihm => intro v hv; rw [Function.iterate_succ_apply']; exact s2DY_analyticOnNhd i (ihm v hv)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [s2DP_congr i hU (hpush n _ (hiterY_ana n g hg)) hz]
      exact s2DP_congr i hU (fun w hw => s2DY_congr i hU (ih g hg) hw) hz
  have hIter_eq : ∀ a0 a1 a2 : ℕ, a0 + a1 + a2 ≤ 3 →
      f1IterP ![a0, a1, a2] (f1IterY ![a0, a1, a2] f) q =
        (D 2)^[a2] ((D 1)^[a1] ((D 0)^[a0] f)) q := by
    intro a0 a1 a2 _
    -- Prove by commuting DP_j past DY_i for i ≠ j and applying hD_step.
    have hcomm_iter : ∀ (v w : F1PhasePt) (m n : ℕ) g, AnalyticOnNhd ℂ g U → ∀ z ∈ U,
        (s2DirD v)^[m] ((s2DirD w)^[n] g) z = (s2DirD w)^[n] ((s2DirD v)^[m] g) z := by
      have h1 : ∀ (v w : F1PhasePt) (n : ℕ) g, AnalyticOnNhd ℂ g U → ∀ z ∈ U,
          s2DirD v ((s2DirD w)^[n] g) z = (s2DirD w)^[n] (s2DirD v g) z := by
        intro v w n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg z hz
          have ha : ∀ m u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ ((s2DirD w)^[m] u) U := by
            intro m; induction m with
            | zero => intro _ h; exact h
            | succ m ihm => intro u hu; rw [Function.iterate_succ_apply']; exact s2DirD_analyticOnNhd w (ihm u hu)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            s2DirD_comm v w (ha n g hg z hz)]
          exact s2DirD_congr w hU (ihn g hg) hz
      intro v w m; induction m with
      | zero => intro _ _ _ _ _; rfl
      | succ m ihm =>
        intro n g hg z hz
        have ha : ∀ k' u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ ((s2DirD v)^[k'] u) U := by
          intro k'; induction k' with
          | zero => intro _ h; exact h
          | succ k' ihk => intro u hu; rw [Function.iterate_succ_apply']; exact s2DirD_analyticOnNhd v (ihk u hu)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          s2DirD_congr v hU (ihm n g hg) hz]
        exact h1 v w n _ (ha m g hg) z hz
    have hiter_congr : ∀ (v : F1PhasePt) (n : ℕ) {g₁ g₂}, Set.EqOn g₁ g₂ U →
        Set.EqOn ((s2DirD v)^[n] g₁) ((s2DirD v)^[n] g₂) U := by
      intro v n; induction n with
      | zero => intro _ _ h; exact h
      | succ n ihn =>
        intro g₁ g₂ h z hz
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact s2DirD_congr v hU (ihn h) hz
    have hiter_ana : ∀ (v : F1PhasePt) (n : ℕ) g, AnalyticOnNhd ℂ g U →
        AnalyticOnNhd ℂ ((s2DirD v)^[n] g) U := by
      intro v n; induction n with
      | zero => intro _ h; exact h
      | succ n ihn => intro g hg; rw [Function.iterate_succ_apply']; exact s2DirD_analyticOnNhd v (ihn g hg)
    unfold f1IterP f1IterY
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s2DP_eq_fun, s2DY_eq_fun]
    have h0 : Set.EqOn ((s2DirD (s2DirP 0))^[a0] ((s2DirD (s2DirY 2))^[a2]
        ((s2DirD (s2DirY 1))^[a1] ((s2DirD (s2DirY 0))^[a0] f))))
        ((s2DirD (s2DirY 2))^[a2] ((s2DirD (s2DirY 1))^[a1] ((D 0)^[a0] f))) U := fun z hz => by
      rw [hcomm_iter (s2DirP 0) (s2DirY 2) a0 a2 _ (hiter_ana _ _ _ (hiter_ana _ _ _ hf)) z hz]
      refine hiter_congr (s2DirY 2) a2 (fun w hw => ?_) hz
      rw [hcomm_iter (s2DirP 0) (s2DirY 1) a0 a1 _ (hiter_ana _ _ _ hf) w hw]
      exact hiter_congr (s2DirY 1) a1 (fun x hx => hD_step 0 a0 f hf x hx) hw
    have ha0 : AnalyticOnNhd ℂ ((D 0)^[a0] f) U := by
      have : ∀ n g, AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((D 0)^[n] g) U := by
        intro n; induction n with
        | zero => intro _ h; exact h
        | succ n ihn => intro g hg; rw [Function.iterate_succ_apply']; exact hD_ana 0 _ (ihn g hg)
      exact this a0 f hf
    have h1 : Set.EqOn ((s2DirD (s2DirP 1))^[a1] ((s2DirD (s2DirY 2))^[a2]
        ((s2DirD (s2DirY 1))^[a1] ((D 0)^[a0] f))))
        ((s2DirD (s2DirY 2))^[a2] ((D 1)^[a1] ((D 0)^[a0] f))) U := fun z hz => by
      rw [hcomm_iter (s2DirP 1) (s2DirY 2) a1 a2 _ (hiter_ana _ _ _ ha0) z hz]
      exact hiter_congr (s2DirY 2) a2 (fun w hw => hD_step 1 a1 _ ha0 w hw) hz
    have ha1 : AnalyticOnNhd ℂ ((D 1)^[a1] ((D 0)^[a0] f)) U := by
      have : ∀ n g, AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((D 1)^[n] g) U := by
        intro n; induction n with
        | zero => intro _ h; exact h
        | succ n ihn => intro g hg; rw [Function.iterate_succ_apply']; exact hD_ana 1 _ (ihn g hg)
      exact this a1 _ ha0
    rw [hiter_congr (s2DirP 2) a2 (hiter_congr (s2DirP 1) a1 h0) hq,
      hiter_congr (s2DirP 2) a2 h1 hq]
    exact hD_step 2 a2 _ ha1 q hq
  -- Now verify k = 0, 1, 2, 3 directly!
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [s2MultiSum_zero, f1MultiFact, f1IterP, f1IterY]
  · rw [s2MultiSum_one]
    simp only [hIter_eq 1 0 0 (by omega), hIter_eq 0 1 0 (by omega), hIter_eq 0 0 1 (by omega),
      f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero, Nat.factorial_one,
      mul_one, one_mul, Nat.cast_one, inv_one, s2LapD, Fin.sum_univ_three, D]
  · have hL2 : (s2LapD^[2] f) q =
        ∑ i : Fin 3, ∑ j : Fin 3, D i (D j f) q := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      change s2LapD (fun z => ∑ j : Fin 3, D j f z) q = _
      rw [s2LapD_finset_sum Finset.univ hU (fun j => D j f) (fun j _ => hD_ana j f hf) hq,
        Finset.sum_comm]
      rfl
    rw [s2MultiSum_two, hL2]
    simp only [hIter_eq 0 0 2 (by omega), hIter_eq 0 1 1 (by omega), hIter_eq 0 2 0 (by omega),
      hIter_eq 1 0 1 (by omega), hIter_eq 1 1 0 (by omega), hIter_eq 2 0 0 (by omega),
      f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_succ_apply',
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    have c10 := hcomm 0 1 f hf q hq
    have c20 := hcomm 0 2 f hf q hq
    have c21 := hcomm 1 2 f hf q hq
    change D 0 (D 1 f) q = D 1 (D 0 f) q at c10
    change D 0 (D 2 f) q = D 2 (D 0 f) q at c20
    change D 1 (D 2 f) q = D 2 (D 1 f) q at c21
    rw [c10, c20, c21]
    push_cast
    ring
  · have hL3' : (s2LapD^[3] f) q =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, D i (D j (D l f)) q := by
      have hL2_fn : Set.EqOn (s2LapD^[2] f) (fun z => ∑ j : Fin 3, ∑ l : Fin 3, D j (D l f) z) U := by
        intro z hz
        rw [Function.iterate_succ_apply', Function.iterate_one]
        change s2LapD (fun w => ∑ l : Fin 3, D l f w) z = _
        rw [s2LapD_finset_sum Finset.univ hU (fun l => D l f) (fun l _ => hD_ana l f hf) hz]
        change ∑ l : Fin 3, ∑ j : Fin 3, D j (D l f) z = ∑ j : Fin 3, ∑ l : Fin 3, D j (D l f) z
        rw [Finset.sum_comm]
      rw [Function.iterate_succ_apply', s2LapD_congr hU hL2_fn hq,
        s2LapD_finset_sum Finset.univ hU _
          (fun j _ => Finset.analyticOnNhd_fun_sum _ fun l _ => hD_ana j _ (hD_ana l f hf)) hq]
      have h1 : ∀ j : Fin 3, s2LapD (fun z => ∑ l : Fin 3, D j (D l f) z) q =
          ∑ l : Fin 3, ∑ i : Fin 3, D i (D j (D l f)) q := fun j =>
        s2LapD_finset_sum Finset.univ hU (fun l => D j (D l f))
          (fun l _ => hD_ana j _ (hD_ana l f hf)) hq
      simp_rw [h1]
      trans (∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, D i (D j (D l f)) q)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    -- Normalize every triple D i (D j (D l f)) to descending order i ≥ j ≥ l:
    have hsort : ∀ (i j l : Fin 3),
        D i (D j (D l f)) q =
        if i = 0 ∧ j = 0 ∧ l = 0 then D 0 (D 0 (D 0 f)) q
        else if i = 1 ∧ j = 1 ∧ l = 1 then D 1 (D 1 (D 1 f)) q
        else if i = 2 ∧ j = 2 ∧ l = 2 then D 2 (D 2 (D 2 f)) q
        else if (i.1 + j.1 + l.1 = 1) then D 1 (D 0 (D 0 f)) q
        else if (i.1 + j.1 + l.1 = 2 ∧ (i = 2 ∨ j = 2 ∨ l = 2)) then D 2 (D 0 (D 0 f)) q
        else if (i.1 + j.1 + l.1 = 2) then D 1 (D 1 (D 0 f)) q
        else if (i.1 + j.1 + l.1 = 3 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then D 2 (D 1 (D 0 f)) q
        else if (i.1 + j.1 + l.1 = 4 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then D 2 (D 2 (D 0 f)) q
        else if (i.1 + j.1 + l.1 = 4) then D 2 (D 1 (D 1 f)) q
        else D 2 (D 2 (D 1 f)) q := by
      have c01 : ∀ g, AnalyticOnNhd ℂ g U → D 0 (D 1 g) q = D 1 (D 0 g) q := fun g hg => hcomm 0 1 g hg q hq
      have c02 : ∀ g, AnalyticOnNhd ℂ g U → D 0 (D 2 g) q = D 2 (D 0 g) q := fun g hg => hcomm 0 2 g hg q hq
      have c12 : ∀ g, AnalyticOnNhd ℂ g U → D 1 (D 2 g) q = D 2 (D 1 g) q := fun g hg => hcomm 1 2 g hg q hq
      have c01_in : ∀ k : Fin 3, D k (D 0 (D 1 f)) q = D k (D 1 (D 0 f)) q := fun k =>
        hD_congr k (fun z hz => hcomm 0 1 f hf z hz) hq
      have c02_in : ∀ k : Fin 3, D k (D 0 (D 2 f)) q = D k (D 2 (D 0 f)) q := fun k =>
        hD_congr k (fun z hz => hcomm 0 2 f hf z hz) hq
      have c12_in : ∀ k : Fin 3, D k (D 1 (D 2 f)) q = D k (D 2 (D 1 f)) q := fun k =>
        hD_congr k (fun z hz => hcomm 1 2 f hf z hz) hq
      intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        dsimp only <;>
        simp only [show ∀ h, (⟨0, h⟩ : Fin 3) = 0 from fun _ => rfl,
          show ∀ h, (⟨1, h⟩ : Fin 3) = 1 from fun _ => rfl,
          show ∀ h, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl] <;>
        norm_num
      all_goals (
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in])
        (try rw [c01 _ (hD_ana _ f hf)])
        (try rw [c02 _ (hD_ana _ f hf)])
        (try rw [c12 _ (hD_ana _ f hf)])
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in]))
    rw [s2MultiSum_three, hL3']
    simp only [hIter_eq 0 0 3 (by omega), hIter_eq 0 1 2 (by omega), hIter_eq 0 2 1 (by omega),
      hIter_eq 0 3 0 (by omega), hIter_eq 1 0 2 (by omega), hIter_eq 1 1 1 (by omega),
      hIter_eq 1 2 0 (by omega), hIter_eq 2 0 1 (by omega), hIter_eq 2 1 0 (by omega),
      hIter_eq 3 0 0 (by omega), f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Function.iterate_zero_apply, Function.iterate_succ_apply',
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by rfl]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => hsort i j l]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring

private theorem s2MultiSum_APow_eq (k : ℕ) (hk : k ≤ 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α g q) =
      ((k.factorial : ℂ))⁻¹ * s2Mon k 0 0 0 f g q := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [s2MultiSum_zero, f1MultiFact, f1IterP, f1IterY, s2Mon, s2OpMul]
  · rw [s2MultiSum_one]
    simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
      Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one, s2Mon, s2OpA, s2OpMul,
      Fin.sum_univ_three]
  · rw [s2MultiSum_two]
    simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Function.iterate_zero_apply,
      Function.iterate_succ_apply', Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      s2Mon, s2OpA, s2OpMul, Fin.sum_univ_three]
    have cp01 := s2DP_DP_comm 0 1 (hf q hq)
    have cp02 := s2DP_DP_comm 0 2 (hf q hq)
    have cp12 := s2DP_DP_comm 1 2 (hf q hq)
    have cy01 := s2DY_DY_comm 0 1 (hg q hq)
    have cy02 := s2DY_DY_comm 0 2 (hg q hq)
    have cy12 := s2DY_DY_comm 1 2 (hg q hq)
    change f1DP 0 (f1DP 1 f) q = f1DP 1 (f1DP 0 f) q at cp01
    change f1DP 0 (f1DP 2 f) q = f1DP 2 (f1DP 0 f) q at cp02
    change f1DP 1 (f1DP 2 f) q = f1DP 2 (f1DP 1 f) q at cp12
    change f1DY 0 (f1DY 1 g) q = f1DY 1 (f1DY 0 g) q at cy01
    change f1DY 0 (f1DY 2 g) q = f1DY 2 (f1DY 0 g) q at cy02
    change f1DY 1 (f1DY 2 g) q = f1DY 2 (f1DY 1 g) q at cy12
    rw [cp01, cp02, cp12, cy01, cy02, cy12]
    push_cast
    ring
  · rw [s2MultiSum_three]
    simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Function.iterate_zero_apply,
      Function.iterate_succ_apply', Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by rfl]
    have hM3 : s2Mon 3 0 0 0 f g q =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          f1DP l (f1DP j (f1DP i f)) q * f1DY l (f1DY j (f1DY i g)) q := by
      unfold s2Mon
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s2OpA, s2OpMul]
    -- Normalize any triple of DP's or DY's to descending order (2 ≥ 1 ≥ 0):
    have hnormP : ∀ i j l : Fin 3,
        f1DP i (f1DP j (f1DP l f)) q =
        if i = 0 ∧ j = 0 ∧ l = 0 then f1DP 0 (f1DP 0 (f1DP 0 f)) q
        else if i = 1 ∧ j = 1 ∧ l = 1 then f1DP 1 (f1DP 1 (f1DP 1 f)) q
        else if i = 2 ∧ j = 2 ∧ l = 2 then f1DP 2 (f1DP 2 (f1DP 2 f)) q
        else if (i.1 + j.1 + l.1 = 1) then f1DP 1 (f1DP 0 (f1DP 0 f)) q
        else if (i.1 + j.1 + l.1 = 2 ∧ (i = 2 ∨ j = 2 ∨ l = 2)) then f1DP 2 (f1DP 0 (f1DP 0 f)) q
        else if (i.1 + j.1 + l.1 = 2) then f1DP 1 (f1DP 1 (f1DP 0 f)) q
        else if (i.1 + j.1 + l.1 = 3 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then f1DP 2 (f1DP 1 (f1DP 0 f)) q
        else if (i.1 + j.1 + l.1 = 4 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then f1DP 2 (f1DP 2 (f1DP 0 f)) q
        else if (i.1 + j.1 + l.1 = 4) then f1DP 2 (f1DP 1 (f1DP 1 f)) q
        else f1DP 2 (f1DP 2 (f1DP 1 f)) q := by
      have c01 : ∀ u, AnalyticOnNhd ℂ u U → f1DP 0 (f1DP 1 u) q = f1DP 1 (f1DP 0 u) q :=
        fun u hu => s2DP_DP_comm 0 1 (hu q hq)
      have c02 : ∀ u, AnalyticOnNhd ℂ u U → f1DP 0 (f1DP 2 u) q = f1DP 2 (f1DP 0 u) q :=
        fun u hu => s2DP_DP_comm 0 2 (hu q hq)
      have c12 : ∀ u, AnalyticOnNhd ℂ u U → f1DP 1 (f1DP 2 u) q = f1DP 2 (f1DP 1 u) q :=
        fun u hu => s2DP_DP_comm 1 2 (hu q hq)
      have c01_in : ∀ k : Fin 3, f1DP k (f1DP 0 (f1DP 1 f)) q = f1DP k (f1DP 1 (f1DP 0 f)) q :=
        fun k => s2DP_congr k hU (fun z hz => s2DP_DP_comm 0 1 (hf z hz)) hq
      have c02_in : ∀ k : Fin 3, f1DP k (f1DP 0 (f1DP 2 f)) q = f1DP k (f1DP 2 (f1DP 0 f)) q :=
        fun k => s2DP_congr k hU (fun z hz => s2DP_DP_comm 0 2 (hf z hz)) hq
      have c12_in : ∀ k : Fin 3, f1DP k (f1DP 1 (f1DP 2 f)) q = f1DP k (f1DP 2 (f1DP 1 f)) q :=
        fun k => s2DP_congr k hU (fun z hz => s2DP_DP_comm 1 2 (hf z hz)) hq
      intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        dsimp only <;>
        simp only [show ∀ h, (⟨0, h⟩ : Fin 3) = 0 from fun _ => rfl,
          show ∀ h, (⟨1, h⟩ : Fin 3) = 1 from fun _ => rfl,
          show ∀ h, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl] <;>
        norm_num
      all_goals (
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in])
        (try rw [c01 _ (s2DP_analyticOnNhd _ hf)])
        (try rw [c02 _ (s2DP_analyticOnNhd _ hf)])
        (try rw [c12 _ (s2DP_analyticOnNhd _ hf)])
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in]))
    have hnormY : ∀ i j l : Fin 3,
        f1DY i (f1DY j (f1DY l g)) q =
        if i = 0 ∧ j = 0 ∧ l = 0 then f1DY 0 (f1DY 0 (f1DY 0 g)) q
        else if i = 1 ∧ j = 1 ∧ l = 1 then f1DY 1 (f1DY 1 (f1DY 1 g)) q
        else if i = 2 ∧ j = 2 ∧ l = 2 then f1DY 2 (f1DY 2 (f1DY 2 g)) q
        else if (i.1 + j.1 + l.1 = 1) then f1DY 1 (f1DY 0 (f1DY 0 g)) q
        else if (i.1 + j.1 + l.1 = 2 ∧ (i = 2 ∨ j = 2 ∨ l = 2)) then f1DY 2 (f1DY 0 (f1DY 0 g)) q
        else if (i.1 + j.1 + l.1 = 2) then f1DY 1 (f1DY 1 (f1DY 0 g)) q
        else if (i.1 + j.1 + l.1 = 3 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then f1DY 2 (f1DY 1 (f1DY 0 g)) q
        else if (i.1 + j.1 + l.1 = 4 ∧ (i = 0 ∨ j = 0 ∨ l = 0)) then f1DY 2 (f1DY 2 (f1DY 0 g)) q
        else if (i.1 + j.1 + l.1 = 4) then f1DY 2 (f1DY 1 (f1DY 1 g)) q
        else f1DY 2 (f1DY 2 (f1DY 1 g)) q := by
      have c01 : ∀ u, AnalyticOnNhd ℂ u U → f1DY 0 (f1DY 1 u) q = f1DY 1 (f1DY 0 u) q :=
        fun u hu => s2DY_DY_comm 0 1 (hu q hq)
      have c02 : ∀ u, AnalyticOnNhd ℂ u U → f1DY 0 (f1DY 2 u) q = f1DY 2 (f1DY 0 u) q :=
        fun u hu => s2DY_DY_comm 0 2 (hu q hq)
      have c12 : ∀ u, AnalyticOnNhd ℂ u U → f1DY 1 (f1DY 2 u) q = f1DY 2 (f1DY 1 u) q :=
        fun u hu => s2DY_DY_comm 1 2 (hu q hq)
      have c01_in : ∀ k : Fin 3, f1DY k (f1DY 0 (f1DY 1 g)) q = f1DY k (f1DY 1 (f1DY 0 g)) q :=
        fun k => s2DY_congr k hU (fun z hz => s2DY_DY_comm 0 1 (hg z hz)) hq
      have c02_in : ∀ k : Fin 3, f1DY k (f1DY 0 (f1DY 2 g)) q = f1DY k (f1DY 2 (f1DY 0 g)) q :=
        fun k => s2DY_congr k hU (fun z hz => s2DY_DY_comm 0 2 (hg z hz)) hq
      have c12_in : ∀ k : Fin 3, f1DY k (f1DY 1 (f1DY 2 g)) q = f1DY k (f1DY 2 (f1DY 1 g)) q :=
        fun k => s2DY_congr k hU (fun z hz => s2DY_DY_comm 1 2 (hg z hz)) hq
      intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        dsimp only <;>
        simp only [show ∀ h, (⟨0, h⟩ : Fin 3) = 0 from fun _ => rfl,
          show ∀ h, (⟨1, h⟩ : Fin 3) = 1 from fun _ => rfl,
          show ∀ h, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl] <;>
        norm_num
      all_goals (
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in])
        (try rw [c01 _ (s2DY_analyticOnNhd _ hg)])
        (try rw [c02 _ (s2DY_analyticOnNhd _ hg)])
        (try rw [c12 _ (s2DY_analyticOnNhd _ hg)])
        (try rw [c01_in])
        (try rw [c02_in])
        (try rw [c12_in]))
    rw [hM3]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [hnormP l j i, hnormY l j i]]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring

private theorem s2Mon_smul_left (a b l r : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a b l r (fun z => c * f z) g q = c * s2Mon a b l r f g q := by
  induction a generalizing b l r f g with
  | zero =>
    induction b generalizing l r f g with
    | zero =>
      induction l generalizing r f g with
      | zero =>
        induction r generalizing f g with
        | zero => change (c * f q) * g q = c * (f q * g q); ring
        | succ r ihr =>
          have h1 : ∀ u v, s2Mon 0 0 0 (r + 1) u v q = ∑ i : Fin 3, s2Mon 0 0 0 r u (f1DP i (f1DY i v)) q :=
            fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [h1, h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => ihr hf (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hg))
      | succ l ihl =>
        have h1 : ∀ u v, s2Mon 0 0 (l + 1) r u v q = ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i u)) v q :=
          fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [h1, h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdy : Set.EqOn (f1DY i (fun z => c * f z)) (fun z => c * f1DY i f z) U :=
          fun z hz => s2DirD_smul (s2DirY i) c (hf z hz).differentiableAt
        have hdp : Set.EqOn (f1DP i (f1DY i (fun z => c * f z))) (fun z => c * f1DP i (f1DY i f) z) U :=
          fun z hz => by
            rw [s2DP_congr i hU hdy hz]
            exact s2DirD_smul (s2DirP i) c (s2DY_analyticOnNhd i hf z hz).differentiableAt
        rw [s2Mon_congr 0 0 l r hU hdp (fun _ _ => rfl) hq]
        exact ihl r (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hf)) hg
    | succ b ihb =>
      have h1 : ∀ u v, s2Mon 0 (b + 1) l r u v q = ∑ i : Fin 3, s2Mon 0 b l r (f1DY i u) (f1DP i v) q :=
        fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [h1, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdy : Set.EqOn (f1DY i (fun z => c * f z)) (fun z => c * f1DY i f z) U :=
        fun z hz => s2DirD_smul (s2DirY i) c (hf z hz).differentiableAt
      rw [s2Mon_congr 0 b l r hU hdy (fun _ _ => rfl) hq]
      exact ihb l r (s2DY_analyticOnNhd i hf) (s2DP_analyticOnNhd i hg)
  | succ a iha =>
    have h1 : ∀ u v, s2Mon (a + 1) b l r u v q = ∑ i : Fin 3, s2Mon a b l r (f1DP i u) (f1DY i v) q :=
      fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    rw [h1, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdp : Set.EqOn (f1DP i (fun z => c * f z)) (fun z => c * f1DP i f z) U :=
      fun z hz => s2DirD_smul (s2DirP i) c (hf z hz).differentiableAt
    rw [s2Mon_congr a b l r hU hdp (fun _ _ => rfl) hq]
    exact iha b l r (s2DP_analyticOnNhd i hf) (s2DY_analyticOnNhd i hg)

private theorem s2Mon_smul_right (a b l r : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a b l r f (fun z => c * g z) q = c * s2Mon a b l r f g q := by
  induction a generalizing b l r f g with
  | zero =>
    induction b generalizing l r f g with
    | zero =>
      induction l generalizing r f g with
      | zero =>
        induction r generalizing f g with
        | zero => change f q * (c * g q) = c * (f q * g q); ring
        | succ r ihr =>
          have h1 : ∀ u v, s2Mon 0 0 0 (r + 1) u v q = ∑ i : Fin 3, s2Mon 0 0 0 r u (f1DP i (f1DY i v)) q :=
            fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [h1, h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdy : Set.EqOn (f1DY i (fun z => c * g z)) (fun z => c * f1DY i g z) U :=
            fun z hz => s2DirD_smul (s2DirY i) c (hg z hz).differentiableAt
          have hdp : Set.EqOn (f1DP i (f1DY i (fun z => c * g z))) (fun z => c * f1DP i (f1DY i g) z) U :=
            fun z hz => by
              rw [s2DP_congr i hU hdy hz]
              exact s2DirD_smul (s2DirP i) c (s2DY_analyticOnNhd i hg z hz).differentiableAt
          rw [s2Mon_congr 0 0 0 r hU (fun _ _ => rfl) hdp hq]
          exact ihr hf (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hg))
      | succ l ihl =>
        have h1 : ∀ u v, s2Mon 0 0 (l + 1) r u v q = ∑ i : Fin 3, s2Mon 0 0 l r (f1DP i (f1DY i u)) v q :=
          fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [h1, h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => ihl r (s2DP_analyticOnNhd i (s2DY_analyticOnNhd i hf)) hg
    | succ b ihb =>
      have h1 : ∀ u v, s2Mon 0 (b + 1) l r u v q = ∑ i : Fin 3, s2Mon 0 b l r (f1DY i u) (f1DP i v) q :=
        fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [h1, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdp : Set.EqOn (f1DP i (fun z => c * g z)) (fun z => c * f1DP i g z) U :=
        fun z hz => s2DirD_smul (s2DirP i) c (hg z hz).differentiableAt
      rw [s2Mon_congr 0 b l r hU (fun _ _ => rfl) hdp hq]
      exact ihb l r (s2DY_analyticOnNhd i hf) (s2DP_analyticOnNhd i hg)
  | succ a iha =>
    have h1 : ∀ u v, s2Mon (a + 1) b l r u v q = ∑ i : Fin 3, s2Mon a b l r (f1DP i u) (f1DY i v) q :=
      fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    rw [h1, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdy : Set.EqOn (f1DY i (fun z => c * g z)) (fun z => c * f1DY i g z) U :=
      fun z hz => s2DirD_smul (s2DirY i) c (hg z hz).differentiableAt
    rw [s2Mon_congr a b l r hU (fun _ _ => rfl) hdy hq]
    exact iha b l r (s2DP_analyticOnNhd i hf) (s2DY_analyticOnNhd i hg)

private theorem s2Mon_sum_left {ι : Type} (s : Finset ι) (a b l r : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) (F : ι → F1PhasePt → ℂ) (g : F1PhasePt → ℂ)
    (hF : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a b l r (fun z => ∑ i ∈ s, F i z) g q = ∑ i ∈ s, s2Mon a b l r (F i) g q := by
  induction a generalizing b l r F g with
  | zero =>
    induction b generalizing l r F g with
    | zero =>
      induction l generalizing r F g with
      | zero =>
        induction r generalizing F g with
        | zero => change (∑ i ∈ s, F i q) * g q = ∑ i ∈ s, F i q * g q; rw [Finset.sum_mul]
        | succ r ihr =>
          have h1 : ∀ u v, s2Mon 0 0 0 (r + 1) u v q = ∑ j : Fin 3, s2Mon 0 0 0 r u (f1DP j (f1DY j v)) q :=
            fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [h1]
          simp_rw [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => ihr F _ hF (s2DP_analyticOnNhd j (s2DY_analyticOnNhd j hg))
      | succ l ihl =>
        have h1 : ∀ u v, s2Mon 0 0 (l + 1) r u v q = ∑ j : Fin 3, s2Mon 0 0 l r (f1DP j (f1DY j u)) v q :=
          fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdy : Set.EqOn (f1DY j (fun z => ∑ i ∈ s, F i z)) (fun z => ∑ i ∈ s, f1DY j (F i) z) U :=
          fun z hz => s2DirD_finset_sum s (s2DirY j) F fun i hi => (hF i hi z hz).differentiableAt
        have hdp : Set.EqOn (f1DP j (f1DY j (fun z => ∑ i ∈ s, F i z)))
            (fun z => ∑ i ∈ s, f1DP j (f1DY j (F i)) z) U := fun z hz => by
          rw [s2DP_congr j hU hdy hz]
          exact s2DirD_finset_sum s (s2DirP j) (fun i => f1DY j (F i))
            fun i hi => (s2DY_analyticOnNhd j (hF i hi) z hz).differentiableAt
        rw [s2Mon_congr 0 0 l r hU hdp (fun _ _ => rfl) hq]
        exact ihl r (fun i => f1DP j (f1DY j (F i))) g
          (fun i hi => s2DP_analyticOnNhd j (s2DY_analyticOnNhd j (hF i hi))) hg
    | succ b ihb =>
      have h1 : ∀ u v, s2Mon 0 (b + 1) l r u v q = ∑ j : Fin 3, s2Mon 0 b l r (f1DY j u) (f1DP j v) q :=
        fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdy : Set.EqOn (f1DY j (fun z => ∑ i ∈ s, F i z)) (fun z => ∑ i ∈ s, f1DY j (F i) z) U :=
        fun z hz => s2DirD_finset_sum s (s2DirY j) F fun i hi => (hF i hi z hz).differentiableAt
      rw [s2Mon_congr 0 b l r hU hdy (fun _ _ => rfl) hq]
      exact ihb l r (fun i => f1DY j (F i)) (f1DP j g)
        (fun i hi => s2DY_analyticOnNhd j (hF i hi)) (s2DP_analyticOnNhd j hg)
  | succ a iha =>
    have h1 : ∀ u v, s2Mon (a + 1) b l r u v q = ∑ j : Fin 3, s2Mon a b l r (f1DP j u) (f1DY j v) q :=
      fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdp : Set.EqOn (f1DP j (fun z => ∑ i ∈ s, F i z)) (fun z => ∑ i ∈ s, f1DP j (F i) z) U :=
      fun z hz => s2DirD_finset_sum s (s2DirP j) F fun i hi => (hF i hi z hz).differentiableAt
    rw [s2Mon_congr a b l r hU hdp (fun _ _ => rfl) hq]
    exact iha b l r (fun i => f1DP j (F i)) (f1DY j g)
      (fun i hi => s2DP_analyticOnNhd j (hF i hi)) (s2DY_analyticOnNhd j hg)

private theorem s2Mon_sum_right {ι : Type} (s : Finset ι) (a b l r : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) (f : F1PhasePt → ℂ) (G : ι → F1PhasePt → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hG : ∀ i ∈ s, AnalyticOnNhd ℂ (G i) U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a b l r f (fun z => ∑ i ∈ s, G i z) q = ∑ i ∈ s, s2Mon a b l r f (G i) q := by
  induction a generalizing b l r f G with
  | zero =>
    induction b generalizing l r f G with
    | zero =>
      induction l generalizing r f G with
      | zero =>
        induction r generalizing f G with
        | zero => change f q * (∑ i ∈ s, G i q) = ∑ i ∈ s, f q * G i q; rw [Finset.mul_sum]
        | succ r ihr =>
          have h1 : ∀ u v, s2Mon 0 0 0 (r + 1) u v q = ∑ j : Fin 3, s2Mon 0 0 0 r u (f1DP j (f1DY j v)) q :=
            fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
          rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdy : Set.EqOn (f1DY j (fun z => ∑ i ∈ s, G i z)) (fun z => ∑ i ∈ s, f1DY j (G i) z) U :=
            fun z hz => s2DirD_finset_sum s (s2DirY j) G fun i hi => (hG i hi z hz).differentiableAt
          have hdp : Set.EqOn (f1DP j (f1DY j (fun z => ∑ i ∈ s, G i z)))
              (fun z => ∑ i ∈ s, f1DP j (f1DY j (G i)) z) U := fun z hz => by
            rw [s2DP_congr j hU hdy hz]
            exact s2DirD_finset_sum s (s2DirP j) (fun i => f1DY j (G i))
              fun i hi => (s2DY_analyticOnNhd j (hG i hi) z hz).differentiableAt
          rw [s2Mon_congr 0 0 0 r hU (fun _ _ => rfl) hdp hq]
          exact ihr f (fun i => f1DP j (f1DY j (G i))) hf
            (fun i hi => s2DP_analyticOnNhd j (s2DY_analyticOnNhd j (hG i hi)))
      | succ l ihl =>
        have h1 : ∀ u v, s2Mon 0 0 (l + 1) r u v q = ∑ j : Fin 3, s2Mon 0 0 l r (f1DP j (f1DY j u)) v q :=
          fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
        rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => ihl r (f1DP j (f1DY j f)) G
          (s2DP_analyticOnNhd j (s2DY_analyticOnNhd j hf)) hG
    | succ b ihb =>
      have h1 : ∀ u v, s2Mon 0 (b + 1) l r u v q = ∑ j : Fin 3, s2Mon 0 b l r (f1DY j u) (f1DP j v) q :=
        fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
      rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdp : Set.EqOn (f1DP j (fun z => ∑ i ∈ s, G i z)) (fun z => ∑ i ∈ s, f1DP j (G i) z) U :=
        fun z hz => s2DirD_finset_sum s (s2DirP j) G fun i hi => (hG i hi z hz).differentiableAt
      rw [s2Mon_congr 0 b l r hU (fun _ _ => rfl) hdp hq]
      exact ihb l r (f1DY j f) (fun i => f1DP j (G i))
        (s2DY_analyticOnNhd j hf) (fun i hi => s2DP_analyticOnNhd j (hG i hi))
  | succ a iha =>
    have h1 : ∀ u v, s2Mon (a + 1) b l r u v q = ∑ j : Fin 3, s2Mon a b l r (f1DP j u) (f1DY j v) q :=
      fun u v => by unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    rw [h1]; simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdy : Set.EqOn (f1DY j (fun z => ∑ i ∈ s, G i z)) (fun z => ∑ i ∈ s, f1DY j (G i) z) U :=
      fun z hz => s2DirD_finset_sum s (s2DirY j) G fun i hi => (hG i hi z hz).differentiableAt
    rw [s2Mon_congr a b l r hU (fun _ _ => rfl) hdy hq]
    exact iha b l r (f1DP j f) (fun i => f1DY j (G i))
      (s2DP_analyticOnNhd j hf) (fun i hi => s2DY_analyticOnNhd j (hG i hi))

private theorem s2LapD_iter_analyticOnNhd (n : ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s2LapD^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact s2LapD_analyticOnNhd ih

private theorem s2Mon_of_lapD_iter (a l r : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    s2Mon a 0 0 0 (s2LapD^[l] f) (s2LapD^[r] g) q = s2Mon a 0 l r f g q := by
  have hL : ∀ l' k' (u v : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      s2Mon a 0 k' 0 (s2LapD^[l'] u) v q = s2Mon a 0 (k' + l') 0 u v q := by
    intro l'; induction l' with
    | zero => intro k' _ _ _ _; simp
    | succ l' ihl =>
      intro k' u v hu hv
      rw [Function.iterate_succ_apply']
      have hstep : s2Mon a 0 k' 0 (s2LapD (s2LapD^[l'] u)) v q =
          s2Mon a 0 (k' + 1) 0 (s2LapD^[l'] u) v q := by
        change s2Mon a 0 k' 0 (fun z => ∑ i : Fin 3, f1DP i (f1DY i (s2LapD^[l'] u)) z) v q = _
        rw [s2Mon_sum_left Finset.univ a 0 k' 0 hU (fun i => f1DP i (f1DY i (s2LapD^[l'] u))) v
          (fun i _ => s2DP_analyticOnNhd i (s2DY_analyticOnNhd i (s2LapD_iter_analyticOnNhd l' hu))) hv hq]
        exact s2Mon_opL_succ a 0 k' 0 hU (s2LapD_iter_analyticOnNhd l' hu) hv hq
      rw [hstep, ihl (k' + 1) u v hu hv]
      have : k' + 1 + l' = k' + (l' + 1) := by omega
      rw [this]
  have hR : ∀ r' k' (u v : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      s2Mon a 0 l k' u (s2LapD^[r'] v) q = s2Mon a 0 l (k' + r') u v q := by
    intro r'; induction r' with
    | zero => intro k' _ _ _ _; simp
    | succ r' ihr =>
      intro k' u v hu hv
      rw [Function.iterate_succ_apply']
      have hstep : s2Mon a 0 l k' u (s2LapD (s2LapD^[r'] v)) q =
          s2Mon a 0 l (k' + 1) u (s2LapD^[r'] v) q := by
        change s2Mon a 0 l k' u (fun z => ∑ i : Fin 3, f1DP i (f1DY i (s2LapD^[r'] v)) z) q = _
        rw [s2Mon_sum_right Finset.univ a 0 l k' hU u (fun i => f1DP i (f1DY i (s2LapD^[r'] v)))
          hu (fun i _ => s2DP_analyticOnNhd i (s2DY_analyticOnNhd i (s2LapD_iter_analyticOnNhd r' hv))) hq]
        exact s2Mon_opR_succ a 0 l k' hU hu (s2LapD_iter_analyticOnNhd r' hv) hq
      rw [hstep, ihr (k' + 1) u v hu hv]
      have : k' + 1 + r' = k' + (r' + 1) := by omega
      rw [this]
  rw [hL l 0 f (s2LapD^[r] g) hf (s2LapD_iter_analyticOnNhd r hg), zero_add, hR r 0 f g hf hg, zero_add]

private theorem s2PiPow_eq_s2Mon {U : Set F1PhasePt} (hU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1PiPow 1 f g q = s2Mon 1 0 0 0 f g q - s2Mon 0 1 0 0 f g q ∧
    f1PiPow 3 f g q =
      s2Mon 3 0 0 0 f g q - 3 * s2Mon 2 1 0 0 f g q +
      3 * s2Mon 1 2 0 0 f g q - s2Mon 0 3 0 0 f g q := by
  have h1 : ∀ u v, f1PiPow 1 u v q = s2Mon 1 0 0 0 u v q - s2Mon 0 1 0 0 u v q := fun u v => by
    unfold f1PiPow s2Mon s2OpA s2OpB s2OpMul
    simp only [f1PiPow, Function.iterate_zero_apply, Function.iterate_one, Finset.sum_sub_distrib]
  have h2 : ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U → ∀ z ∈ U,
      f1PiPow 2 u v z = s2Mon 2 0 0 0 u v z - 2 * s2Mon 1 1 0 0 u v z + s2Mon 0 2 0 0 u v z := by
    intro u v hu hv z hz
    unfold f1PiPow
    have h1' : ∀ u' v', f1PiPow 1 u' v' z = s2Mon 1 0 0 0 u' v' z - s2Mon 0 1 0 0 u' v' z := fun u' v' => by
      unfold f1PiPow s2Mon s2OpA s2OpB s2OpMul
      simp only [f1PiPow, Function.iterate_zero_apply, Function.iterate_one, Finset.sum_sub_distrib]
    change ∑ i : Fin 3, (f1PiPow 1 (f1DP i u) (f1DY i v) z - f1PiPow 1 (f1DY i u) (f1DP i v) z) = _
    simp_rw [h1', Finset.sum_sub_distrib]
    have hA1 : (∑ i : Fin 3, s2Mon 1 0 0 0 (f1DP i u) (f1DY i v) z) = s2Mon 2 0 0 0 u v z := by
      unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    have hA2 : (∑ i : Fin 3, s2Mon 0 1 0 0 (f1DP i u) (f1DY i v) z) = s2Mon 1 1 0 0 u v z := by
      unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
    have hB1 : (∑ i : Fin 3, s2Mon 1 0 0 0 (f1DY i u) (f1DP i v) z) = s2Mon 1 1 0 0 u v z :=
      s2Mon_opB_succ 1 0 0 0 hU hu hv hz
    have hB2 : (∑ i : Fin 3, s2Mon 0 1 0 0 (f1DY i u) (f1DP i v) z) = s2Mon 0 2 0 0 u v z :=
      s2Mon_opB_succ 0 1 0 0 hU hu hv hz
    rw [hA1, hA2, hB1, hB2]
    ring
  refine ⟨h1 f g, ?_⟩
  change ∑ i : Fin 3, (f1PiPow 2 (f1DP i f) (f1DY i g) q - f1PiPow 2 (f1DY i f) (f1DP i g) q) = _
  have hstep : ∀ i : Fin 3,
      f1PiPow 2 (f1DP i f) (f1DY i g) q - f1PiPow 2 (f1DY i f) (f1DP i g) q =
        (s2Mon 2 0 0 0 (f1DP i f) (f1DY i g) q - 2 * s2Mon 1 1 0 0 (f1DP i f) (f1DY i g) q +
          s2Mon 0 2 0 0 (f1DP i f) (f1DY i g) q) -
        (s2Mon 2 0 0 0 (f1DY i f) (f1DP i g) q - 2 * s2Mon 1 1 0 0 (f1DY i f) (f1DP i g) q +
          s2Mon 0 2 0 0 (f1DY i f) (f1DP i g) q) := fun i => by
    rw [h2 _ _ (s2DP_analyticOnNhd i hf) (s2DY_analyticOnNhd i hg) q hq,
      h2 _ _ (s2DY_analyticOnNhd i hf) (s2DP_analyticOnNhd i hg) q hq]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA20 : (∑ i : Fin 3, s2Mon 2 0 0 0 (f1DP i f) (f1DY i g) q) = s2Mon 3 0 0 0 f g q := by
    unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
  have hA11 : (∑ i : Fin 3, s2Mon 1 1 0 0 (f1DP i f) (f1DY i g) q) = s2Mon 2 1 0 0 f g q := by
    unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
  have hA02 : (∑ i : Fin 3, s2Mon 0 2 0 0 (f1DP i f) (f1DY i g) q) = s2Mon 1 2 0 0 f g q := by
    unfold s2Mon; rw [Function.iterate_succ_apply']; rfl
  have hB20 : (∑ i : Fin 3, s2Mon 2 0 0 0 (f1DY i f) (f1DP i g) q) = s2Mon 2 1 0 0 f g q :=
    s2Mon_opB_succ 2 0 0 0 hU hf hg hq
  have hB11 : (∑ i : Fin 3, s2Mon 1 1 0 0 (f1DY i f) (f1DP i g) q) = s2Mon 1 2 0 0 f g q :=
    s2Mon_opB_succ 1 1 0 0 hU hf hg hq
  have hB02 : (∑ i : Fin 3, s2Mon 0 2 0 0 (f1DY i f) (f1DP i g) q) = s2Mon 0 3 0 0 f g q :=
    s2Mon_opB_succ 0 2 0 0 hU hf hg hq
  rw [hA20, hA11, hA02, hB20, hB11, hB02]
  ring

private theorem s2WeylProd_Q0_low {U : Set F1PhasePt} (hU : IsOpen U) {H K : F1PhasePt → ℂ}
    (hH : AnalyticOnNhd ℂ H U) (hK : AnalyticOnNhd ℂ K U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropWeylProd (f1DropQ0 H) (f1DropQ0 K) 0 q.1 q.2 = s2Mon 0 0 0 0 H K q ∧
    f1DropWeylProd (f1DropQ0 H) (f1DropQ0 K) 1 q.1 q.2 =
      (1 / 2 : ℂ) * (s2Mon 1 0 0 0 H K q - s2Mon 0 1 0 0 H K q) ∧
    f1DropWeylProd (f1DropQ0 H) (f1DropQ0 K) 2 q.1 q.2 =
      (1 / 8 : ℂ) * (s2Mon 2 0 0 0 H K q - 2 * s2Mon 1 1 0 0 H K q + s2Mon 0 2 0 0 H K q) ∧
    f1DropWeylProd (f1DropQ0 H) (f1DropQ0 K) 3 q.1 q.2 =
      (1 / 48 : ℂ) * (s2Mon 3 0 0 0 H K q - 3 * s2Mon 2 1 0 0 H K q +
        3 * s2Mon 1 2 0 0 H K q - s2Mon 0 3 0 0 H K q) := by
  -- Step 1: Identify f1WeylToNormal (f1DropQ0 f) r on U for r ≤ 3.
  have hW2N : ∀ (f : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U → ∀ (r : ℕ), r ≤ 3 →
      Set.EqOn (f1Piece (f1WeylToNormal (f1DropQ0 f)) r)
        (fun z => (1 / 2 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹ * (s2LapD^[r] f) z) U := by
    intro f hf r hr z hz
    change f1DropWeylConv (1 / 2 : ℂ) (f1DropQ0 f) r z.1 z.2 = _
    unfold f1DropWeylConv
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]
      have hconst : f1MultiSum r (fun α => ((1 / 2 : ℂ) ^ r * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (f1DropQ0 f) 0)) z) =
          (1 / 2 : ℂ) ^ r * f1MultiSum r (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α f) z) := by
        unfold f1MultiSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        have hp0 : f1Piece (f1DropQ0 f) 0 = f := rfl
        rw [hp0]; ring
      rw [hconst, s2LapD_iter_eq_multiSum r hr hU hf hz]
      ring
    · intro j _ hj0
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      have hpj : f1Piece (f1DropQ0 f) j = fun _ => 0 := by ext w; simp [f1Piece, f1DropQ0, hj0]
      rw [hpj]
      have hy0 : ∀ α : Fin 3 → ℕ, Set.EqOn (f1IterY α (fun _ => (0 : ℂ))) (fun _ => 0) U := by
        intro α w hw
        by_cases hpos : α 0 + α 1 + α 2 = 0
        · have h0 : α 0 = 0 := by omega
          have h1 : α 1 = 0 := by omega
          have h2 : α 2 = 0 := by omega
          unfold f1IterY; rw [h0, h1, h2]; rfl
        · exact s2IterY_const_zero_of_pos α hpos 0 hU (fun _ _ => rfl) hw
      have hp0' : ∀ α : Fin 3 → ℕ, f1IterP α (f1IterY α (fun _ => (0 : ℂ))) z = 0 := by
        intro α
        by_cases hpos : α 0 + α 1 + α 2 = 0
        · have h0 : α 0 = 0 := by omega
          have h1 : α 1 = 0 := by omega
          have h2 : α 2 = 0 := by omega
          unfold f1IterP; rw [h0, h1, h2]; exact hy0 α hz
        · exact s2IterP_const_zero_of_pos α hpos 0 hU (hy0 α) hz
      dsimp only
      rw [hp0', mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
  -- Step 2: Identify P := f1DropProd (W2N Q0 H) (W2N Q0 K) at drops 0, 1, 2, 3 on U.
  let P := f1DropProd (f1WeylToNormal (f1DropQ0 H)) (f1WeylToNormal (f1DropQ0 K))
  have hP_term : ∀ (r s a : ℕ), r + s + a ≤ 3 → ∀ z ∈ U,
      f1MultiSum a (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1WeylToNormal (f1DropQ0 H)) r) z *
        f1IterY α (f1Piece (f1WeylToNormal (f1DropQ0 K)) s) z) =
      (1 / 2 : ℂ) ^ (r + s) * ((r.factorial : ℂ))⁻¹ * ((s.factorial : ℂ))⁻¹ * ((a.factorial : ℂ))⁻¹ *
        s2Mon a 0 r s H K z := by
    intro r s a hrsa z hz
    have hcongr_iterP : ∀ α : Fin 3 → ℕ, ∀ w ∈ U,
        f1IterP α (f1Piece (f1WeylToNormal (f1DropQ0 H)) r) w =
        f1IterP α (fun x => (1 / 2 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹ * (s2LapD^[r] H) x) w := by
      have hiter : ∀ (i : Fin 3) (n : ℕ) {u₁ u₂}, Set.EqOn u₁ u₂ U →
          Set.EqOn ((f1DP i)^[n] u₁) ((f1DP i)^[n] u₂) U := by
        intro i n; induction n with
        | zero => intro _ _ h; exact h
        | succ n ihn =>
          intro _ _ h x hx
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact s2DP_congr i hU (ihn h) hx
      intro α w hw
      exact hiter 2 (α 2) (hiter 1 (α 1) (hiter 0 (α 0) (hW2N H hH r (by omega)))) hw
    have hcongr_iterY : ∀ α : Fin 3 → ℕ, ∀ w ∈ U,
        f1IterY α (f1Piece (f1WeylToNormal (f1DropQ0 K)) s) w =
        f1IterY α (fun x => (1 / 2 : ℂ) ^ s * ((s.factorial : ℂ))⁻¹ * (s2LapD^[s] K) x) w := by
      have hiter : ∀ (i : Fin 3) (n : ℕ) {u₁ u₂}, Set.EqOn u₁ u₂ U →
          Set.EqOn ((f1DY i)^[n] u₁) ((f1DY i)^[n] u₂) U := by
        intro i n; induction n with
        | zero => intro _ _ h; exact h
        | succ n ihn =>
          intro _ _ h x hx
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact s2DY_congr i hU (ihn h) hx
      intro α w hw
      exact hiter 2 (α 2) (hiter 1 (α 1) (hiter 0 (α 0) (hW2N K hK s (by omega)))) hw
    have hrew : f1MultiSum a (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1WeylToNormal (f1DropQ0 H)) r) z *
        f1IterY α (f1Piece (f1WeylToNormal (f1DropQ0 K)) s) z) =
      f1MultiSum a (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (fun x => (1 / 2 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹ * (s2LapD^[r] H) x) z *
        f1IterY α (fun x => (1 / 2 : ℂ) ^ s * ((s.factorial : ℂ))⁻¹ * (s2LapD^[s] K) x) z) := by
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      rw [hcongr_iterP _ z hz, hcongr_iterY _ z hz]
    rw [hrew, s2MultiSum_APow_eq a (by omega) hU
      ((s2AnaConst ((1 / 2 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹) U).mul (s2LapD_iter_analyticOnNhd r hH))
      ((s2AnaConst ((1 / 2 : ℂ) ^ s * ((s.factorial : ℂ))⁻¹) U).mul (s2LapD_iter_analyticOnNhd s hK)) hz,
      s2Mon_smul_left a 0 0 0 _ hU (s2LapD_iter_analyticOnNhd r hH)
        ((s2AnaConst ((1 / 2 : ℂ) ^ s * ((s.factorial : ℂ))⁻¹) U).mul (s2LapD_iter_analyticOnNhd s hK)) hz,
      s2Mon_smul_right a 0 0 0 _ hU (s2LapD_iter_analyticOnNhd r hH)
        (s2LapD_iter_analyticOnNhd s hK) hz,
      s2Mon_of_lapD_iter a r s hU hH hK hz, pow_add]
    ring
  have hP0 : Set.EqOn (f1Piece P 0) (s2Mon 0 0 0 0 H K) U := fun z hz => by
    change f1DropProd _ _ 0 z.1 z.2 = _
    unfold f1DropProd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
    rw [hP_term 0 0 0 (by omega) z hz]
    simp
  have hP1 : Set.EqOn (f1Piece P 1)
      (fun z => s2Mon 1 0 0 0 H K z + (1 / 2 : ℂ) * s2Mon 0 0 1 0 H K z +
        (1 / 2 : ℂ) * s2Mon 0 0 0 1 H K z) U := fun z hz => by
    change f1DropProd _ _ 1 z.1 z.2 = _
    unfold f1DropProd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl]
    rw [hP_term 0 0 1 (by omega) z hz, hP_term 0 1 0 (by omega) z hz, hP_term 1 0 0 (by omega) z hz]
    norm_num; ring
  have hP2 : Set.EqOn (f1Piece P 2)
      (fun z => (1 / 2 : ℂ) * s2Mon 2 0 0 0 H K z + (1 / 2 : ℂ) * s2Mon 1 0 1 0 H K z +
        (1 / 2 : ℂ) * s2Mon 1 0 0 1 H K z + (1 / 8 : ℂ) * s2Mon 0 0 2 0 H K z +
        (1 / 4 : ℂ) * s2Mon 0 0 1 1 H K z + (1 / 8 : ℂ) * s2Mon 0 0 0 2 H K z) U := fun z hz => by
    change f1DropProd _ _ 2 z.1 z.2 = _
    unfold f1DropProd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl]
    rw [hP_term 0 0 2 (by omega) z hz, hP_term 0 1 1 (by omega) z hz, hP_term 0 2 0 (by omega) z hz,
      hP_term 1 0 1 (by omega) z hz, hP_term 1 1 0 (by omega) z hz, hP_term 2 0 0 (by omega) z hz]
    norm_num; ring
  have hP3 : Set.EqOn (f1Piece P 3)
      (fun z => (1 / 6 : ℂ) * s2Mon 3 0 0 0 H K z + (1 / 4 : ℂ) * s2Mon 2 0 1 0 H K z +
        (1 / 4 : ℂ) * s2Mon 2 0 0 1 H K z + (1 / 8 : ℂ) * s2Mon 1 0 2 0 H K z +
        (1 / 4 : ℂ) * s2Mon 1 0 1 1 H K z + (1 / 8 : ℂ) * s2Mon 1 0 0 2 H K z +
        (1 / 48 : ℂ) * s2Mon 0 0 3 0 H K z + (1 / 16 : ℂ) * s2Mon 0 0 2 1 H K z +
        (1 / 16 : ℂ) * s2Mon 0 0 1 2 H K z + (1 / 48 : ℂ) * s2Mon 0 0 0 3 H K z) U := fun z hz => by
    change f1DropProd _ _ 3 z.1 z.2 = _
    unfold f1DropProd
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl,
      show (4 : ℕ) - 3 = 1 by rfl]
    rw [hP_term 0 0 3 (by omega) z hz, hP_term 0 1 2 (by omega) z hz, hP_term 0 2 1 (by omega) z hz,
      hP_term 0 3 0 (by omega) z hz, hP_term 1 0 2 (by omega) z hz, hP_term 1 1 1 (by omega) z hz,
      hP_term 1 2 0 (by omega) z hz, hP_term 2 0 1 (by omega) z hz, hP_term 2 1 0 (by omega) z hz,
      hP_term 3 0 0 (by omega) z hz]
    norm_num [Nat.factorial]; ring
  -- Step 3: Evaluate s2LapD^[m] (f1Piece P r) for r + m ≤ 3 using s2LapD_s2Mon.
  have hM := fun a b l r => s2Mon_analyticOnNhd a b l r hH hK
  have hDP0 : ∀ z ∈ U, s2LapD (f1Piece P 0) z =
      s2Mon 1 0 0 0 H K z + s2Mon 0 1 0 0 H K z + s2Mon 0 0 1 0 H K z + s2Mon 0 0 0 1 H K z := by
    intro z hz
    rw [s2LapD_congr hU hP0 hz, s2LapD_s2Mon 0 0 0 0 hU hH hK hz]
  have hD2P0 : ∀ z ∈ U, (s2LapD^[2] (f1Piece P 0)) z =
      s2Mon 2 0 0 0 H K z + s2Mon 0 2 0 0 H K z + s2Mon 0 0 2 0 H K z + s2Mon 0 0 0 2 H K z +
      2 * s2Mon 1 1 0 0 H K z + 2 * s2Mon 1 0 1 0 H K z + 2 * s2Mon 1 0 0 1 H K z +
      2 * s2Mon 0 1 1 0 H K z + 2 * s2Mon 0 1 0 1 H K z + 2 * s2Mon 0 0 1 1 H K z := by
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_one, s2LapD_congr hU hDP0 hz]
    rw [s2LapD_add hU (s2AnaAdd (s2AnaAdd (hM 1 0 0 0) (hM 0 1 0 0)) (hM 0 0 1 0)) (hM 0 0 0 1) hz,
      s2LapD_add hU (s2AnaAdd (hM 1 0 0 0) (hM 0 1 0 0)) (hM 0 0 1 0) hz,
      s2LapD_add hU (hM 1 0 0 0) (hM 0 1 0 0) hz,
      s2LapD_s2Mon 1 0 0 0 hU hH hK hz, s2LapD_s2Mon 0 1 0 0 hU hH hK hz,
      s2LapD_s2Mon 0 0 1 0 hU hH hK hz, s2LapD_s2Mon 0 0 0 1 hU hH hK hz]
    ring
  have hD3P0 : (s2LapD^[3] (f1Piece P 0)) q =
      s2Mon 3 0 0 0 H K q + s2Mon 0 3 0 0 H K q + s2Mon 0 0 3 0 H K q + s2Mon 0 0 0 3 H K q +
      3 * s2Mon 2 1 0 0 H K q + 3 * s2Mon 2 0 1 0 H K q + 3 * s2Mon 2 0 0 1 H K q +
      3 * s2Mon 1 2 0 0 H K q + 3 * s2Mon 0 2 1 0 H K q + 3 * s2Mon 0 2 0 1 H K q +
      3 * s2Mon 1 0 2 0 H K q + 3 * s2Mon 0 1 2 0 H K q + 3 * s2Mon 0 0 2 1 H K q +
      3 * s2Mon 1 0 0 2 H K q + 3 * s2Mon 0 1 0 2 H K q + 3 * s2Mon 0 0 1 2 H K q +
      6 * s2Mon 1 1 1 0 H K q + 6 * s2Mon 1 1 0 1 H K q + 6 * s2Mon 1 0 1 1 H K q +
      6 * s2Mon 0 1 1 1 H K q := by
    rw [Function.iterate_succ_apply', s2LapD_congr hU hD2P0 hq]
    have hA1 := s2AnaAdd (s2AnaAdd (hM 2 0 0 0) (hM 0 2 0 0)) (hM 0 0 2 0)
    have hA2 := s2AnaAdd hA1 (hM 0 0 0 2)
    have hA3 := s2AnaAdd hA2 (s2AnaMul (s2AnaConst 2 U) (hM 1 1 0 0))
    have hA4 := s2AnaAdd hA3 (s2AnaMul (s2AnaConst 2 U) (hM 1 0 1 0))
    have hA5 := s2AnaAdd hA4 (s2AnaMul (s2AnaConst 2 U) (hM 1 0 0 1))
    have hA6 := s2AnaAdd hA5 (s2AnaMul (s2AnaConst 2 U) (hM 0 1 1 0))
    have hA7 := s2AnaAdd hA6 (s2AnaMul (s2AnaConst 2 U) (hM 0 1 0 1))
    rw [s2LapD_add hU hA7 (s2AnaMul (s2AnaConst 2 U) (hM 0 0 1 1)) hq,
      s2LapD_add hU hA6 (s2AnaMul (s2AnaConst 2 U) (hM 0 1 0 1)) hq,
      s2LapD_add hU hA5 (s2AnaMul (s2AnaConst 2 U) (hM 0 1 1 0)) hq,
      s2LapD_add hU hA4 (s2AnaMul (s2AnaConst 2 U) (hM 1 0 0 1)) hq,
      s2LapD_add hU hA3 (s2AnaMul (s2AnaConst 2 U) (hM 1 0 1 0)) hq,
      s2LapD_add hU hA2 (s2AnaMul (s2AnaConst 2 U) (hM 1 1 0 0)) hq,
      s2LapD_add hU hA1 (hM 0 0 0 2) hq,
      s2LapD_add hU (s2AnaAdd (hM 2 0 0 0) (hM 0 2 0 0)) (hM 0 0 2 0) hq,
      s2LapD_add hU (hM 2 0 0 0) (hM 0 2 0 0) hq,
      s2LapD_smul 2 hU (hM 1 1 0 0) hq, s2LapD_smul 2 hU (hM 1 0 1 0) hq,
      s2LapD_smul 2 hU (hM 1 0 0 1) hq, s2LapD_smul 2 hU (hM 0 1 1 0) hq,
      s2LapD_smul 2 hU (hM 0 1 0 1) hq, s2LapD_smul 2 hU (hM 0 0 1 1) hq,
      s2LapD_s2Mon 2 0 0 0 hU hH hK hq, s2LapD_s2Mon 0 2 0 0 hU hH hK hq,
      s2LapD_s2Mon 0 0 2 0 hU hH hK hq, s2LapD_s2Mon 0 0 0 2 hU hH hK hq,
      s2LapD_s2Mon 1 1 0 0 hU hH hK hq, s2LapD_s2Mon 1 0 1 0 hU hH hK hq,
      s2LapD_s2Mon 1 0 0 1 hU hH hK hq, s2LapD_s2Mon 0 1 1 0 hU hH hK hq,
      s2LapD_s2Mon 0 1 0 1 hU hH hK hq, s2LapD_s2Mon 0 0 1 1 hU hH hK hq]
    ring
  have hDP1 : ∀ z ∈ U, s2LapD (f1Piece P 1) z =
      s2Mon 2 0 0 0 H K z + s2Mon 1 1 0 0 H K z +
      (3 / 2 : ℂ) * s2Mon 1 0 1 0 H K z + (3 / 2 : ℂ) * s2Mon 1 0 0 1 H K z +
      (1 / 2 : ℂ) * s2Mon 0 1 1 0 H K z + (1 / 2 : ℂ) * s2Mon 0 1 0 1 H K z +
      (1 / 2 : ℂ) * s2Mon 0 0 2 0 H K z + s2Mon 0 0 1 1 H K z + (1 / 2 : ℂ) * s2Mon 0 0 0 2 H K z := by
    intro z hz
    rw [s2LapD_congr hU hP1 hz]
    rw [s2LapD_add hU (s2AnaAdd (hM 1 0 0 0) (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 1 0)))
        (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 0 1)) hz,
      s2LapD_add hU (hM 1 0 0 0) (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 1 0)) hz,
      s2LapD_smul (1 / 2) hU (hM 0 0 1 0) hz, s2LapD_smul (1 / 2) hU (hM 0 0 0 1) hz,
      s2LapD_s2Mon 1 0 0 0 hU hH hK hz, s2LapD_s2Mon 0 0 1 0 hU hH hK hz,
      s2LapD_s2Mon 0 0 0 1 hU hH hK hz]
    ring
  have hD2P1 : (s2LapD^[2] (f1Piece P 1)) q =
      s2Mon 3 0 0 0 H K q + 2 * s2Mon 2 1 0 0 H K q + s2Mon 1 2 0 0 H K q +
      (5 / 2 : ℂ) * s2Mon 2 0 1 0 H K q + (5 / 2 : ℂ) * s2Mon 2 0 0 1 H K q +
      3 * s2Mon 1 1 1 0 H K q + 3 * s2Mon 1 1 0 1 H K q +
      (1 / 2 : ℂ) * s2Mon 0 2 1 0 H K q + (1 / 2 : ℂ) * s2Mon 0 2 0 1 H K q +
      2 * s2Mon 1 0 2 0 H K q + 4 * s2Mon 1 0 1 1 H K q + 2 * s2Mon 1 0 0 2 H K q +
      s2Mon 0 1 2 0 H K q + 2 * s2Mon 0 1 1 1 H K q + s2Mon 0 1 0 2 H K q +
      (1 / 2 : ℂ) * s2Mon 0 0 3 0 H K q + (3 / 2 : ℂ) * s2Mon 0 0 2 1 H K q +
      (3 / 2 : ℂ) * s2Mon 0 0 1 2 H K q + (1 / 2 : ℂ) * s2Mon 0 0 0 3 H K q := by
    rw [Function.iterate_succ_apply', Function.iterate_one, s2LapD_congr hU hDP1 hq]
    have hB1 := s2AnaAdd (hM 2 0 0 0) (hM 1 1 0 0)
    have hB2 := s2AnaAdd hB1 (s2AnaMul (s2AnaConst (3 / 2) U) (hM 1 0 1 0))
    have hB3 := s2AnaAdd hB2 (s2AnaMul (s2AnaConst (3 / 2) U) (hM 1 0 0 1))
    have hB4 := s2AnaAdd hB3 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 1 1 0))
    have hB5 := s2AnaAdd hB4 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 1 0 1))
    have hB6 := s2AnaAdd hB5 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 2 0))
    have hB7 := s2AnaAdd hB6 (hM 0 0 1 1)
    rw [s2LapD_add hU hB7 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 0 2)) hq,
      s2LapD_add hU hB6 (hM 0 0 1 1) hq,
      s2LapD_add hU hB5 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 0 2 0)) hq,
      s2LapD_add hU hB4 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 1 0 1)) hq,
      s2LapD_add hU hB3 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 0 1 1 0)) hq,
      s2LapD_add hU hB2 (s2AnaMul (s2AnaConst (3 / 2) U) (hM 1 0 0 1)) hq,
      s2LapD_add hU hB1 (s2AnaMul (s2AnaConst (3 / 2) U) (hM 1 0 1 0)) hq,
      s2LapD_add hU (hM 2 0 0 0) (hM 1 1 0 0) hq,
      s2LapD_smul (3 / 2) hU (hM 1 0 1 0) hq, s2LapD_smul (3 / 2) hU (hM 1 0 0 1) hq,
      s2LapD_smul (1 / 2) hU (hM 0 1 1 0) hq, s2LapD_smul (1 / 2) hU (hM 0 1 0 1) hq,
      s2LapD_smul (1 / 2) hU (hM 0 0 2 0) hq, s2LapD_smul (1 / 2) hU (hM 0 0 0 2) hq,
      s2LapD_s2Mon 2 0 0 0 hU hH hK hq, s2LapD_s2Mon 1 1 0 0 hU hH hK hq,
      s2LapD_s2Mon 1 0 1 0 hU hH hK hq, s2LapD_s2Mon 1 0 0 1 hU hH hK hq,
      s2LapD_s2Mon 0 1 1 0 hU hH hK hq, s2LapD_s2Mon 0 1 0 1 hU hH hK hq,
      s2LapD_s2Mon 0 0 2 0 hU hH hK hq, s2LapD_s2Mon 0 0 1 1 hU hH hK hq,
      s2LapD_s2Mon 0 0 0 2 hU hH hK hq]
    ring
  have hDP2 : s2LapD (f1Piece P 2) q =
      (1 / 2 : ℂ) * s2Mon 3 0 0 0 H K q + (1 / 2 : ℂ) * s2Mon 2 1 0 0 H K q +
      s2Mon 2 0 1 0 H K q + s2Mon 2 0 0 1 H K q +
      (1 / 2 : ℂ) * s2Mon 1 1 1 0 H K q + (1 / 2 : ℂ) * s2Mon 1 1 0 1 H K q +
      (5 / 8 : ℂ) * s2Mon 1 0 2 0 H K q + (5 / 4 : ℂ) * s2Mon 1 0 1 1 H K q +
      (5 / 8 : ℂ) * s2Mon 1 0 0 2 H K q +
      (1 / 8 : ℂ) * s2Mon 0 1 2 0 H K q + (1 / 4 : ℂ) * s2Mon 0 1 1 1 H K q +
      (1 / 8 : ℂ) * s2Mon 0 1 0 2 H K q +
      (1 / 8 : ℂ) * s2Mon 0 0 3 0 H K q + (3 / 8 : ℂ) * s2Mon 0 0 2 1 H K q +
      (3 / 8 : ℂ) * s2Mon 0 0 1 2 H K q + (1 / 8 : ℂ) * s2Mon 0 0 0 3 H K q := by
    rw [s2LapD_congr hU hP2 hq]
    have hC1 := s2AnaAdd (s2AnaMul (s2AnaConst (1 / 2) U) (hM 2 0 0 0)) (s2AnaMul (s2AnaConst (1 / 2) U) (hM 1 0 1 0))
    have hC2 := s2AnaAdd hC1 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 1 0 0 1))
    have hC3 := s2AnaAdd hC2 (s2AnaMul (s2AnaConst (1 / 8) U) (hM 0 0 2 0))
    have hC4 := s2AnaAdd hC3 (s2AnaMul (s2AnaConst (1 / 4) U) (hM 0 0 1 1))
    rw [s2LapD_add hU hC4 (s2AnaMul (s2AnaConst (1 / 8) U) (hM 0 0 0 2)) hq,
      s2LapD_add hU hC3 (s2AnaMul (s2AnaConst (1 / 4) U) (hM 0 0 1 1)) hq,
      s2LapD_add hU hC2 (s2AnaMul (s2AnaConst (1 / 8) U) (hM 0 0 2 0)) hq,
      s2LapD_add hU hC1 (s2AnaMul (s2AnaConst (1 / 2) U) (hM 1 0 0 1)) hq,
      s2LapD_add hU (s2AnaMul (s2AnaConst (1 / 2) U) (hM 2 0 0 0)) (s2AnaMul (s2AnaConst (1 / 2) U) (hM 1 0 1 0)) hq,
      s2LapD_smul (1 / 2) hU (hM 2 0 0 0) hq, s2LapD_smul (1 / 2) hU (hM 1 0 1 0) hq,
      s2LapD_smul (1 / 2) hU (hM 1 0 0 1) hq, s2LapD_smul (1 / 8) hU (hM 0 0 2 0) hq,
      s2LapD_smul (1 / 4) hU (hM 0 0 1 1) hq, s2LapD_smul (1 / 8) hU (hM 0 0 0 2) hq,
      s2LapD_s2Mon 2 0 0 0 hU hH hK hq, s2LapD_s2Mon 1 0 1 0 hU hH hK hq,
      s2LapD_s2Mon 1 0 0 1 hU hH hK hq, s2LapD_s2Mon 0 0 2 0 hU hH hK hq,
      s2LapD_s2Mon 0 0 1 1 hU hH hK hq, s2LapD_s2Mon 0 0 0 2 hU hH hK hq]
    ring
  -- Step 4: Expand f1NormalToWeyl P k for k = 0, 1, 2, 3!
  have hP_ana : ∀ r : ℕ, r ≤ 3 → AnalyticOnNhd ℂ (f1Piece P r) U := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact fun z hz => (hM 0 0 0 0 z hz).congr (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (hP0 hw).symm)
    · exact fun z hz => (((hM 1 0 0 0).add ((s2AnaConst (1 / 2) U).mul (hM 0 0 1 0))).add
        ((s2AnaConst (1 / 2) U).mul (hM 0 0 0 1)) z hz).congr
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (hP1 hw).symm)
    · exact fun z hz => (((((((s2AnaConst (1 / 2) U).mul (hM 2 0 0 0)).add ((s2AnaConst (1 / 2) U).mul (hM 1 0 1 0))).add
        ((s2AnaConst (1 / 2) U).mul (hM 1 0 0 1))).add ((s2AnaConst (1 / 8) U).mul (hM 0 0 2 0))).add
        ((s2AnaConst (1 / 4) U).mul (hM 0 0 1 1))).add ((s2AnaConst (1 / 8) U).mul (hM 0 0 0 2)) z hz).congr
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (hP2 hw).symm)
    · exact fun z hz => (((((((((((s2AnaConst (1 / 6) U).mul (hM 3 0 0 0)).add ((s2AnaConst (1 / 4) U).mul (hM 2 0 1 0))).add
        ((s2AnaConst (1 / 4) U).mul (hM 2 0 0 1))).add ((s2AnaConst (1 / 8) U).mul (hM 1 0 2 0))).add
        ((s2AnaConst (1 / 4) U).mul (hM 1 0 1 1))).add ((s2AnaConst (1 / 8) U).mul (hM 1 0 0 2))).add
        ((s2AnaConst (1 / 48) U).mul (hM 0 0 3 0))).add ((s2AnaConst (1 / 16) U).mul (hM 0 0 2 1))).add
        ((s2AnaConst (1 / 16) U).mul (hM 0 0 1 2))).add ((s2AnaConst (1 / 48) U).mul (hM 0 0 0 3)) z hz).congr
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (hP3 hw).symm)
  have hN2W_term : ∀ r m : ℕ, r + m ≤ 3 →
      f1MultiSum m (fun α => ((-(1 / 2 : ℂ)) ^ m * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece P r)) q) =
      (-(1 / 2 : ℂ)) ^ m * ((m.factorial : ℂ))⁻¹ * (s2LapD^[m] (f1Piece P r)) q := by
    intro r m hrm
    have hpull : f1MultiSum m (fun α => ((-(1 / 2 : ℂ)) ^ m * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece P r)) q) =
        (-(1 / 2 : ℂ)) ^ m * f1MultiSum m (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1Piece P r)) q) := by
      unfold f1MultiSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => by ring
    rw [hpull, s2LapD_iter_eq_multiSum m (by omega) hU (hP_ana r (by omega)) hq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f1DropWeylConv (-(1 / 2 : ℂ)) P 0 q.1 q.2 = _
    unfold f1DropWeylConv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
    rw [hN2W_term 0 0 (by omega)]
    simpa using hP0 hq
  · change f1DropWeylConv (-(1 / 2 : ℂ)) P 1 q.1 q.2 = _
    unfold f1DropWeylConv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self]
    rw [hN2W_term 0 1 (by omega), hN2W_term 1 0 (by omega)]
    simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, mul_one]
    rw [hDP0 q hq, hP1 hq]
    ring
  · change f1DropWeylConv (-(1 / 2 : ℂ)) P 2 q.1 q.2 = _
    unfold f1DropWeylConv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl]
    rw [hN2W_term 0 2 (by omega), hN2W_term 1 1 (by omega), hN2W_term 2 0 (by omega)]
    simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two]
    rw [hD2P0 q hq, hDP1 q hq, hP2 hq]
    norm_num; ring
  · change f1DropWeylConv (-(1 / 2 : ℂ)) P 3 q.1 q.2 = _
    unfold f1DropWeylConv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl]
    rw [hN2W_term 0 3 (by omega), hN2W_term 1 2 (by omega), hN2W_term 2 1 (by omega),
      hN2W_term 3 0 (by omega)]
    simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, show (3 : ℕ).factorial = 6 by rfl]
    rw [hD3P0, hD2P1, hDP2, hP3 hq]
    norm_num; ring

private theorem s2WeylComm_Q0_low (U : Set F1PhasePt) (H K : F1PhasePt → ℂ)
    (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (hK : AnalyticOnNhd ℂ K U)
    (q : F1PhasePt) (hq : q ∈ U) :
    f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 0 q.1 q.2 = 0 ∧
    f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 1 q.1 q.2 = f1Poisson H K q ∧
    f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 2 q.1 q.2 = 0 ∧
    f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 3 q.1 q.2 = f1Moyal3 H K q := by
  have hHK := s2WeylProd_Q0_low hU hH hK hq
  have hKH := s2WeylProd_Q0_low hU hK hH hq
  have hPi := s2PiPow_eq_s2Mon hU hH hK hq
  have s00 := s2Mon_swap 0 0 hU hH hK hq
  have s10 := s2Mon_swap 1 0 hU hH hK hq
  have s01 := s2Mon_swap 0 1 hU hH hK hq
  have s20 := s2Mon_swap 2 0 hU hH hK hq
  have s11 := s2Mon_swap 1 1 hU hH hK hq
  have s02 := s2Mon_swap 0 2 hU hH hK hq
  have s30 := s2Mon_swap 3 0 hU hH hK hq
  have s21 := s2Mon_swap 2 1 hU hH hK hq
  have s12 := s2Mon_swap 1 2 hU hH hK hq
  have s03 := s2Mon_swap 0 3 hU hH hK hq
  unfold f1DropWeylComm f1Moyal3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hHK.1, hKH.1, s00, sub_self]
  · rw [hHK.2.1, hKH.2.1, s10, s01]
    have hPois : f1Poisson H K q = f1PiPow 1 H K q := rfl
    rw [hPois, hPi.1]
    ring
  · rw [hHK.2.2.1, hKH.2.2.1, s20, s11, s02]
    ring
  · rw [hHK.2.2.2, hKH.2.2.2, s30, s21, s12, s03, hPi.2]
    ring

/-! ### Part E.2: Explicit Moyal Witness Derivatives and Evaluation (`48 a³ / p₀ ≠ 0`) -/

private def s2WitnessOpen : Set F1PhasePt :=
  {q | q.1 2 ≠ 0 ∧ q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}

private theorem s2WitnessOpen_isOpen : IsOpen s2WitnessOpen := by
  have h1 : IsOpen {q : F1PhasePt | q.1 2 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h2 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h3 : IsOpen {q : F1PhasePt | q.2 1 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (1 : Fin 3)).comp continuous_snd)
  exact h1.inter (h2.inter h3)

private theorem s2CoordY_hasFDerivAt (i : Fin 3) (q : F1PhasePt) :
    HasFDerivAt (fun z : F1PhasePt => z.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt

private theorem s2CoordP_hasFDerivAt (i : Fin 3) (q : F1PhasePt) :
    HasFDerivAt (fun z : F1PhasePt => z.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt

private theorem s2CoordY_analyticOnNhd (i : Fin 3) (U : Set F1PhasePt) :
    AnalyticOnNhd ℂ (fun z : F1PhasePt => z.1 i) U :=
  fun _ _ => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _

private theorem s2CoordP_analyticOnNhd (i : Fin 3) (U : Set F1PhasePt) :
    AnalyticOnNhd ℂ (fun z : F1PhasePt => z.2 i) U :=
  fun _ _ => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _

private theorem s2DirD_coordY (i : Fin 3) (v : F1PhasePt) (q : F1PhasePt) :
    s2DirD v (fun z : F1PhasePt => z.1 i) q = v.1 i := by
  change fderiv ℂ (fun z : F1PhasePt => z.1 i) q v = v.1 i
  rw [(s2CoordY_hasFDerivAt i q).fderiv]; rfl

private theorem s2DirD_coordP (i : Fin 3) (v : F1PhasePt) (q : F1PhasePt) :
    s2DirD v (fun z : F1PhasePt => z.2 i) q = v.2 i := by
  change fderiv ℂ (fun z : F1PhasePt => z.2 i) q v = v.2 i
  rw [(s2CoordP_hasFDerivAt i q).fderiv]; rfl

private theorem s2DirD_pow (v : F1PhasePt) (n : ℕ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) :
    s2DirD v (fun z => f z ^ n) q = (n : ℂ) * f q ^ (n - 1) * s2DirD v f q := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact s2DirD_const v 1 q
  | succ n ih =>
    have hrew : (fun z => f z ^ (n + 1)) = fun z => f z ^ n * f z := funext fun z => pow_succ (f z) n
    rw [hrew, s2DirD_mul v (hf.fun_pow n) hf, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      push_cast
      ring

private theorem s2DirD_inv (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (h0 : f q ≠ 0) :
    s2DirD v (fun z => (f z)⁻¹) q = -(f q ^ 2)⁻¹ * s2DirD v f q := by
  have h1 := (hasDerivAt_inv h0).hasFDerivAt.comp q hf.hasFDerivAt
  change fderiv ℂ (Inv.inv ∘ f) q v = -(f q ^ 2)⁻¹ * fderiv ℂ f q v
  rw [h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem s2DirD_div (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) (h0 : g q ≠ 0) :
    s2DirD v (fun z => f z / g z) q =
      (s2DirD v f q * g q - f q * s2DirD v g q) / g q ^ 2 := by
  have hrew : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
  have hginv : DifferentiableAt ℂ (fun z => (g z)⁻¹) q :=
    ((hasDerivAt_inv h0).hasFDerivAt.comp q hg.hasFDerivAt).differentiableAt
  rw [hrew, s2DirD_mul v hf hginv, s2DirD_inv v hg h0]
  field_simp [h0]
  ring

private theorem s2MoyalWitness_eval (q : F1PhasePt)
    (hb : q.1 1 = 0) (hp2 : q.2 2 = 0) (hζ : q.1 2 ≠ 0) (hp0 : q.2 0 ≠ 0) (hp1 : q.2 1 ≠ 0) :
    (f1DY 2)^[3] f1MoyalWitnessH q = 24 * (q.1 0) ^ 3 * q.2 1 / (q.1 2) ^ 4 ∧
    (f1DP 2)^[3] f1MoyalWitnessK q = -24 * (q.1 2) ^ 4 / (q.2 0 * q.2 1) ∧
    f1DP 1 ((f1DY 2)^[2] f1MoyalWitnessH) q = -8 * (q.1 0) ^ 3 / (q.1 2) ^ 3 ∧
    f1DY 1 ((f1DP 2)^[2] f1MoyalWitnessK) q = -24 * (q.1 2) ^ 3 / q.2 0 ∧
    f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q = 48 * (q.1 0) ^ 3 / q.2 0 ∧
    (q.1 0 ≠ 0 → f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q ≠ 0) := by
  let U := s2WitnessOpen
  have hU : IsOpen U := s2WitnessOpen_isOpen
  have hqU : q ∈ U := ⟨hζ, hp0, hp1⟩
  have hY := fun i => s2CoordY_analyticOnNhd i U
  have hP := fun i => s2CoordP_analyticOnNhd i U
  -- Analyticity of H and K on U:
  have hH_ana : AnalyticOnNhd ℂ f1MoyalWitnessH U :=
    (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 1)).div (hY 2) fun z hz => hz.1)
  have hEuler_ana : AnalyticOnNhd ℂ f1EulerK U :=
    (((hY 0).mul (hP 0)).add ((hY 1).mul (hP 1))).add ((hY 2).mul (hP 2))
  have hK_ana : AnalyticOnNhd ℂ f1MoyalWitnessK U :=
    ((analyticOnNhd_const.mul (hY 2)).mul (s2AnaPow hEuler_ana 3)).div ((hP 0).mul (hP 1))
      fun z hz => mul_ne_zero hz.2.1 hz.2.2
  -- Helper: derivative of c * (y_2)^(-n) along v on U
  have hH_dir : ∀ (v : F1PhasePt) (z : F1PhasePt), z ∈ U →
      s2DirD v f1MoyalWitnessH z =
        ((-4 * (3 * (z.1 0) ^ 2 * v.1 0 * z.2 1 + (z.1 0) ^ 3 * v.2 1)) * z.1 2 -
          (-4 * (z.1 0) ^ 3 * z.2 1) * v.1 2) / (z.1 2) ^ 2 := by
    intro v z hz
    have hnum_diff : DifferentiableAt ℂ (fun w : F1PhasePt => -4 * (w.1 0) ^ 3 * w.2 1) z :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 1)) z hz).differentiableAt
    have hnum : s2DirD v (fun w : F1PhasePt => -4 * (w.1 0) ^ 3 * w.2 1) z =
        -4 * (3 * (z.1 0) ^ 2 * v.1 0 * z.2 1 + (z.1 0) ^ 3 * v.2 1) := by
      rw [s2DirD_mul v ((s2AnaMul (s2AnaConst (-4) U) (s2AnaPow (hY 0) 3)) z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_smul v (-4) ((s2AnaPow (hY 0) 3) z hz).differentiableAt,
        s2DirD_pow v 3 (hY 0 z hz).differentiableAt, s2DirD_coordY 0 v z, s2DirD_coordP 1 v z]
      norm_num; ring
    change s2DirD v (fun w : F1PhasePt => (-4 * (w.1 0) ^ 3 * w.2 1) / w.1 2) z = _
    rw [s2DirD_div v hnum_diff (hY 2 z hz).differentiableAt hz.1, hnum, s2DirD_coordY 2 v z]
  -- Exact low partials of H on U:
  have hDP0_H : Set.EqOn (f1DP 0 f1MoyalWitnessH) (fun _ => 0) U := fun z hz => by
    rw [s2DP_eq, hH_dir (s2DirP 0) z hz]; simp [s2DirP]
  have hDP2_H : Set.EqOn (f1DP 2 f1MoyalWitnessH) (fun _ => 0) U := fun z hz => by
    rw [s2DP_eq, hH_dir (s2DirP 2) z hz]; simp [s2DirP]
  have hDY1_H : Set.EqOn (f1DY 1 f1MoyalWitnessH) (fun _ => 0) U := fun z hz => by
    rw [s2DY_eq, hH_dir (s2DirY 1) z hz]; simp [s2DirY]
  have hDP1_H : Set.EqOn (f1DP 1 f1MoyalWitnessH) (fun z => -4 * (z.1 0) ^ 3 / z.1 2) U := fun z hz => by
    rw [s2DP_eq, hH_dir (s2DirP 1) z hz]
    simp only [s2DirP, Pi.zero_apply, Pi.single_eq_same]
    have hζz := hz.1; field_simp [hζz]; ring
  have hDY2_H : Set.EqOn (f1DY 2 f1MoyalWitnessH) (fun z => 4 * (z.1 0) ^ 3 * z.2 1 / (z.1 2) ^ 2) U := fun z hz => by
    rw [s2DY_eq, hH_dir (s2DirY 2) z hz]
    simp [s2DirY]
  have hDY2_2_H : Set.EqOn ((f1DY 2)^[2] f1MoyalWitnessH)
      (fun z => -8 * (z.1 0) ^ 3 * z.2 1 / (z.1 2) ^ 3) U := fun z hz => by
    rw [Function.iterate_succ_apply', Function.iterate_one, s2DY_congr 2 hU hDY2_H hz, s2DY_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => 4 * (w.1 0) ^ 3 * w.2 1) z :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 1)) z hz).differentiableAt
    have hnum_z : s2DirD (s2DirY 2) (fun w : F1PhasePt => 4 * (w.1 0) ^ 3 * w.2 1) z = 0 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst 4 U) (s2AnaPow (hY 0) 3)) z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_smul _ 4 ((s2AnaPow (hY 0) 3) z hz).differentiableAt,
        s2DirD_pow _ 3 (hY 0 z hz).differentiableAt, s2DirD_coordY 0 _ z, s2DirD_coordP 1 _ z]
      simp [s2DirY]
    rw [s2DirD_div _ hnum_d ((s2AnaPow (hY 2) 2) z hz).differentiableAt (pow_ne_zero 2 hz.1),
      hnum_z, s2DirD_pow _ 2 (hY 2 z hz).differentiableAt, s2DirD_coordY 2 _ z]
    simp only [s2DirY, Pi.single_eq_same]
    have hζz := hz.1; field_simp [hζz]; ring
  have hDY2_3_H : (f1DY 2)^[3] f1MoyalWitnessH q = 24 * (q.1 0) ^ 3 * q.2 1 / (q.1 2) ^ 4 := by
    rw [Function.iterate_succ_apply', s2DY_congr 2 hU hDY2_2_H hqU, s2DY_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -8 * (w.1 0) ^ 3 * w.2 1) q :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 1)) q hqU).differentiableAt
    have hnum_z : s2DirD (s2DirY 2) (fun w : F1PhasePt => -8 * (w.1 0) ^ 3 * w.2 1) q = 0 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-8) U) (s2AnaPow (hY 0) 3)) q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_smul _ (-8) ((s2AnaPow (hY 0) 3) q hqU).differentiableAt,
        s2DirD_pow _ 3 (hY 0 q hqU).differentiableAt, s2DirD_coordY 0 _ q, s2DirD_coordP 1 _ q]
      simp [s2DirY]
    rw [s2DirD_div _ hnum_d ((s2AnaPow (hY 2) 3) q hqU).differentiableAt (pow_ne_zero 3 hζ),
      hnum_z, s2DirD_pow _ 3 (hY 2 q hqU).differentiableAt, s2DirD_coordY 2 _ q]
    simp only [s2DirY, Pi.single_eq_same]
    field_simp [hζ]; ring
  have hDP1_DY2_2_H : f1DP 1 ((f1DY 2)^[2] f1MoyalWitnessH) q = -8 * (q.1 0) ^ 3 / (q.1 2) ^ 3 := by
    rw [s2DP_congr 1 hU hDY2_2_H hqU, s2DP_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -8 * (w.1 0) ^ 3 * w.2 1) q :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 1)) q hqU).differentiableAt
    have hnum_p : s2DirD (s2DirP 1) (fun w : F1PhasePt => -8 * (w.1 0) ^ 3 * w.2 1) q =
        -8 * (q.1 0) ^ 3 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-8) U) (s2AnaPow (hY 0) 3)) q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_smul _ (-8) ((s2AnaPow (hY 0) 3) q hqU).differentiableAt,
        s2DirD_pow _ 3 (hY 0 q hqU).differentiableAt, s2DirD_coordY 0 _ q, s2DirD_coordP 1 _ q]
      simp [s2DirP]
    have hden_p : s2DirD (s2DirP 1) (fun w : F1PhasePt => (w.1 2) ^ 3) q = 0 := by
      rw [s2DirD_pow _ 3 (hY 2 q hqU).differentiableAt, s2DirD_coordY 2 _ q]; simp [s2DirP]
    rw [s2DirD_div _ hnum_d ((s2AnaPow (hY 2) 3) q hqU).differentiableAt (pow_ne_zero 3 hζ), hnum_p, hden_p]
    field_simp [hζ]; ring
  -- Also note all DP i (DP 1 H) = 0 and DY 1 (DP 1 H) = 0 on U!
  have hDP_DP1_H : ∀ i : Fin 3, Set.EqOn (f1DP i (f1DP 1 f1MoyalWitnessH)) (fun _ => 0) U := by
    intro i z hz
    rw [s2DP_congr i hU hDP1_H hz, s2DP_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -4 * (w.1 0) ^ 3) z :=
      ((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)) z hz).differentiableAt
    have hnum : s2DirD (s2DirP i) (fun w : F1PhasePt => -4 * (w.1 0) ^ 3) z = 0 := by
      rw [s2DirD_smul _ (-4) ((s2AnaPow (hY 0) 3) z hz).differentiableAt,
        s2DirD_pow _ 3 (hY 0 z hz).differentiableAt, s2DirD_coordY 0 _ z]; simp [s2DirP]
    have hden : s2DirD (s2DirP i) (fun w : F1PhasePt => w.1 2) z = 0 := by
      rw [s2DirD_coordY 2 _ z]; rfl
    rw [s2DirD_div _ hnum_d (hY 2 z hz).differentiableAt hz.1, hnum, hden]; ring
  have hDY1_DP1_H : Set.EqOn (f1DY 1 (f1DP 1 f1MoyalWitnessH)) (fun _ => 0) U := by
    intro z hz
    rw [s2DY_congr 1 hU hDP1_H hz, s2DY_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -4 * (w.1 0) ^ 3) z :=
      ((analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)) z hz).differentiableAt
    have hnum : s2DirD (s2DirY 1) (fun w : F1PhasePt => -4 * (w.1 0) ^ 3) z = 0 := by
      rw [s2DirD_smul _ (-4) ((s2AnaPow (hY 0) 3) z hz).differentiableAt,
        s2DirD_pow _ 3 (hY 0 z hz).differentiableAt, s2DirD_coordY 0 _ z]
      simp [s2DirY]
    have hden : s2DirD (s2DirY 1) (fun w : F1PhasePt => w.1 2) z = 0 := by
      rw [s2DirD_coordY 2 _ z]; simp [s2DirY]
    rw [s2DirD_div _ hnum_d (hY 2 z hz).differentiableAt hz.1, hnum, hden]; ring
  -- Now compute the derivatives of K!
  -- First, exact DP 2 derivatives of K on U:
  have hDP2_K : Set.EqOn (f1DP 2 f1MoyalWitnessK)
      (fun z => -12 * (z.1 2) ^ 2 * f1EulerK z ^ 2 / (z.2 0 * z.2 1)) U := by
    intro z hz
    rw [s2DP_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -4 * w.1 2 * f1EulerK w ^ 3) z :=
      (((analyticOnNhd_const.mul (hY 2)).mul (s2AnaPow hEuler_ana 3)) z hz).differentiableAt
    have hden_d : DifferentiableAt ℂ (fun w : F1PhasePt => w.2 0 * w.2 1) z :=
      (((hP 0).mul (hP 1)) z hz).differentiableAt
    have hEk : s2DirD (s2DirP 2) f1EulerK z = z.1 2 := by
      unfold f1EulerK
      rw [s2DirD_add _ ((s2AnaAdd (s2AnaMul (hY 0) (hP 0)) (s2AnaMul (hY 1) (hP 1))) z hz).differentiableAt
          ((s2AnaMul (hY 2) (hP 2)) z hz).differentiableAt,
        s2DirD_add _ ((s2AnaMul (hY 0) (hP 0)) z hz).differentiableAt ((s2AnaMul (hY 1) (hP 1)) z hz).differentiableAt,
        s2DirD_mul _ (hY 0 z hz).differentiableAt (hP 0 z hz).differentiableAt,
        s2DirD_mul _ (hY 1 z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_mul _ (hY 2 z hz).differentiableAt (hP 2 z hz).differentiableAt,
        s2DirD_coordY 0, s2DirD_coordY 1, s2DirD_coordY 2,
        s2DirD_coordP 0, s2DirD_coordP 1, s2DirD_coordP 2]
      simp [s2DirP]
    have hnum : s2DirD (s2DirP 2) (fun w : F1PhasePt => -4 * w.1 2 * f1EulerK w ^ 3) z =
        -12 * (z.1 2) ^ 2 * f1EulerK z ^ 2 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-4) U) (hY 2)) z hz).differentiableAt ((s2AnaPow hEuler_ana 3) z hz).differentiableAt,
        s2DirD_smul _ (-4) (hY 2 z hz).differentiableAt, s2DirD_coordY 2,
        s2DirD_pow _ 3 (hEuler_ana z hz).differentiableAt, hEk]
      simp only [s2DirP, Pi.zero_apply]
      norm_num; ring
    have hden : s2DirD (s2DirP 2) (fun w : F1PhasePt => w.2 0 * w.2 1) z = 0 := by
      rw [s2DirD_mul _ (hP 0 z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_coordP 0, s2DirD_coordP 1]
      simp [s2DirP]
    change s2DirD (s2DirP 2) (fun w : F1PhasePt => (-4 * w.1 2 * f1EulerK w ^ 3) / (w.2 0 * w.2 1)) z = _
    rw [s2DirD_div _ hnum_d hden_d (mul_ne_zero hz.2.1 hz.2.2), hnum, hden]
    have hz0 := hz.2.1; have hz1 := hz.2.2
    field_simp [hz0, hz1]; ring
  have hDP2_2_K : Set.EqOn ((f1DP 2)^[2] f1MoyalWitnessK)
      (fun z => -24 * (z.1 2) ^ 3 * f1EulerK z / (z.2 0 * z.2 1)) U := by
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_one, s2DP_congr 2 hU hDP2_K hz, s2DP_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -12 * (w.1 2) ^ 2 * f1EulerK w ^ 2) z :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 2) 2)).mul (s2AnaPow hEuler_ana 2)) z hz).differentiableAt
    have hden_d : DifferentiableAt ℂ (fun w : F1PhasePt => w.2 0 * w.2 1) z :=
      (((hP 0).mul (hP 1)) z hz).differentiableAt
    have hEk : s2DirD (s2DirP 2) f1EulerK z = z.1 2 := by
      unfold f1EulerK
      rw [s2DirD_add _ ((s2AnaAdd (s2AnaMul (hY 0) (hP 0)) (s2AnaMul (hY 1) (hP 1))) z hz).differentiableAt
          ((s2AnaMul (hY 2) (hP 2)) z hz).differentiableAt,
        s2DirD_add _ ((s2AnaMul (hY 0) (hP 0)) z hz).differentiableAt ((s2AnaMul (hY 1) (hP 1)) z hz).differentiableAt,
        s2DirD_mul _ (hY 0 z hz).differentiableAt (hP 0 z hz).differentiableAt,
        s2DirD_mul _ (hY 1 z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_mul _ (hY 2 z hz).differentiableAt (hP 2 z hz).differentiableAt,
        s2DirD_coordY 0, s2DirD_coordY 1, s2DirD_coordY 2,
        s2DirD_coordP 0, s2DirD_coordP 1, s2DirD_coordP 2]
      simp [s2DirP]
    have hnum : s2DirD (s2DirP 2) (fun w : F1PhasePt => -12 * (w.1 2) ^ 2 * f1EulerK w ^ 2) z =
        -24 * (z.1 2) ^ 3 * f1EulerK z := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-12) U) (s2AnaPow (hY 2) 2)) z hz).differentiableAt ((s2AnaPow hEuler_ana 2) z hz).differentiableAt,
        s2DirD_smul _ (-12) ((s2AnaPow (hY 2) 2) z hz).differentiableAt,
        s2DirD_pow _ 2 (hY 2 z hz).differentiableAt, s2DirD_coordY 2,
        s2DirD_pow _ 2 (hEuler_ana z hz).differentiableAt, hEk]
      simp only [s2DirP, Pi.zero_apply]
      norm_num; ring
    have hden : s2DirD (s2DirP 2) (fun w : F1PhasePt => w.2 0 * w.2 1) z = 0 := by
      rw [s2DirD_mul _ (hP 0 z hz).differentiableAt (hP 1 z hz).differentiableAt,
        s2DirD_coordP 0, s2DirD_coordP 1]
      simp [s2DirP]
    rw [s2DirD_div _ hnum_d hden_d (mul_ne_zero hz.2.1 hz.2.2), hnum, hden]
    have hz0 := hz.2.1; have hz1 := hz.2.2
    field_simp [hz0, hz1]; ring
  have hDP2_3_K : (f1DP 2)^[3] f1MoyalWitnessK q = -24 * (q.1 2) ^ 4 / (q.2 0 * q.2 1) := by
    rw [Function.iterate_succ_apply', s2DP_congr 2 hU hDP2_2_K hqU, s2DP_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -24 * (w.1 2) ^ 3 * f1EulerK w) q :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 2) 3)).mul hEuler_ana) q hqU).differentiableAt
    have hden_d : DifferentiableAt ℂ (fun w : F1PhasePt => w.2 0 * w.2 1) q :=
      (((hP 0).mul (hP 1)) q hqU).differentiableAt
    have hEk : s2DirD (s2DirP 2) f1EulerK q = q.1 2 := by
      unfold f1EulerK
      rw [s2DirD_add _ ((s2AnaAdd (s2AnaMul (hY 0) (hP 0)) (s2AnaMul (hY 1) (hP 1))) q hqU).differentiableAt
          ((s2AnaMul (hY 2) (hP 2)) q hqU).differentiableAt,
        s2DirD_add _ ((s2AnaMul (hY 0) (hP 0)) q hqU).differentiableAt ((s2AnaMul (hY 1) (hP 1)) q hqU).differentiableAt,
        s2DirD_mul _ (hY 0 q hqU).differentiableAt (hP 0 q hqU).differentiableAt,
        s2DirD_mul _ (hY 1 q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_mul _ (hY 2 q hqU).differentiableAt (hP 2 q hqU).differentiableAt,
        s2DirD_coordY 0, s2DirD_coordY 1, s2DirD_coordY 2,
        s2DirD_coordP 0, s2DirD_coordP 1, s2DirD_coordP 2]
      simp [s2DirP]
    have hnum : s2DirD (s2DirP 2) (fun w : F1PhasePt => -24 * (w.1 2) ^ 3 * f1EulerK w) q =
        -24 * (q.1 2) ^ 4 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-24) U) (s2AnaPow (hY 2) 3)) q hqU).differentiableAt (hEuler_ana q hqU).differentiableAt,
        s2DirD_smul _ (-24) ((s2AnaPow (hY 2) 3) q hqU).differentiableAt,
        s2DirD_pow _ 3 (hY 2 q hqU).differentiableAt, s2DirD_coordY 2, hEk]
      simp only [s2DirP, Pi.zero_apply]
      ring
    have hden : s2DirD (s2DirP 2) (fun w : F1PhasePt => w.2 0 * w.2 1) q = 0 := by
      rw [s2DirD_mul _ (hP 0 q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_coordP 0, s2DirD_coordP 1]
      simp [s2DirP]
    rw [s2DirD_div _ hnum_d hden_d (mul_ne_zero hp0 hp1), hnum, hden]
    field_simp [hp0, hp1]; ring
  have hDY1_DP2_2_K : f1DY 1 ((f1DP 2)^[2] f1MoyalWitnessK) q = -24 * (q.1 2) ^ 3 / q.2 0 := by
    rw [s2DY_congr 1 hU hDP2_2_K hqU, s2DY_eq]
    have hnum_d : DifferentiableAt ℂ (fun w : F1PhasePt => -24 * (w.1 2) ^ 3 * f1EulerK w) q :=
      (((analyticOnNhd_const.mul (s2AnaPow (hY 2) 3)).mul hEuler_ana) q hqU).differentiableAt
    have hden_d : DifferentiableAt ℂ (fun w : F1PhasePt => w.2 0 * w.2 1) q :=
      (((hP 0).mul (hP 1)) q hqU).differentiableAt
    have hEk : s2DirD (s2DirY 1) f1EulerK q = q.2 1 := by
      unfold f1EulerK
      rw [s2DirD_add _ ((s2AnaAdd (s2AnaMul (hY 0) (hP 0)) (s2AnaMul (hY 1) (hP 1))) q hqU).differentiableAt
          ((s2AnaMul (hY 2) (hP 2)) q hqU).differentiableAt,
        s2DirD_add _ ((s2AnaMul (hY 0) (hP 0)) q hqU).differentiableAt ((s2AnaMul (hY 1) (hP 1)) q hqU).differentiableAt,
        s2DirD_mul _ (hY 0 q hqU).differentiableAt (hP 0 q hqU).differentiableAt,
        s2DirD_mul _ (hY 1 q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_mul _ (hY 2 q hqU).differentiableAt (hP 2 q hqU).differentiableAt,
        s2DirD_coordY 0, s2DirD_coordY 1, s2DirD_coordY 2,
        s2DirD_coordP 0, s2DirD_coordP 1, s2DirD_coordP 2]
      simp [s2DirY]
    have hnum : s2DirD (s2DirY 1) (fun w : F1PhasePt => -24 * (w.1 2) ^ 3 * f1EulerK w) q =
        -24 * (q.1 2) ^ 3 * q.2 1 := by
      rw [s2DirD_mul _ ((s2AnaMul (s2AnaConst (-24) U) (s2AnaPow (hY 2) 3)) q hqU).differentiableAt (hEuler_ana q hqU).differentiableAt,
        s2DirD_smul _ (-24) ((s2AnaPow (hY 2) 3) q hqU).differentiableAt,
        s2DirD_pow _ 3 (hY 2 q hqU).differentiableAt, s2DirD_coordY 2, hEk]
      simp [s2DirY]
    have hden : s2DirD (s2DirY 1) (fun w : F1PhasePt => w.2 0 * w.2 1) q = 0 := by
      rw [s2DirD_mul _ (hP 0 q hqU).differentiableAt (hP 1 q hqU).differentiableAt,
        s2DirD_coordP 0, s2DirD_coordP 1]
      simp [s2DirY]
    rw [s2DirD_div _ hnum_d hden_d (mul_ne_zero hp0 hp1), hnum, hden]
    field_simp [hp0, hp1]; ring
  -- Now prove ALL 3rd derivatives of K in {DP 0, DY 1, DP 2} containing at least one DP 0 vanish at q!
  -- Decompose K on U as K_low + K_high with u(z) = z.1 1 * z.2 1 + z.1 2 * z.2 2:
  let u : F1PhasePt → ℂ := fun z => z.1 1 * z.2 1 + z.1 2 * z.2 2
  have hu_ana : AnalyticOnNhd ℂ u U := ((hY 1).mul (hP 1)).add ((hY 2).mul (hP 2))
  have hu_q : u q = 0 := by simp [u, hb, hp2]
  have hu_DP0 : Set.EqOn (f1DP 0 u) (fun _ => 0) U := fun z hz => by
    rw [s2DP_eq]
    rw [s2DirD_add _ ((s2AnaMul (hY 1) (hP 1)) z hz).differentiableAt ((s2AnaMul (hY 2) (hP 2)) z hz).differentiableAt,
      s2DirD_mul _ (hY 1 z hz).differentiableAt (hP 1 z hz).differentiableAt,
      s2DirD_mul _ (hY 2 z hz).differentiableAt (hP 2 z hz).differentiableAt,
      s2DirD_coordY 1, s2DirD_coordY 2, s2DirD_coordP 1, s2DirD_coordP 2]
    simp [s2DirP]
  let c0 : F1PhasePt → ℂ := fun z => -4 * z.1 2 / z.2 1
  have hc0_ana : AnalyticOnNhd ℂ c0 U := (analyticOnNhd_const.mul (hY 2)).div (hP 1) fun z hz => hz.2.2
  have hc0_kill : ∀ v : F1PhasePt, v = s2DirP 0 ∨ v = s2DirY 1 ∨ v = s2DirP 2 →
      Set.EqOn (s2DirD v c0) (fun _ => 0) U := by
    intro v hv z hz
    rw [s2DirD_div v ((s2AnaMul (s2AnaConst (-4) U) (hY 2)) z hz).differentiableAt (hP 1 z hz).differentiableAt hz.2.2,
      s2DirD_smul v (-4) (hY 2 z hz).differentiableAt, s2DirD_coordY 2, s2DirD_coordP 1]
    rcases hv with rfl | rfl | rfl <;>
      simp [s2DirP, s2DirY]
  let K_low : F1PhasePt → ℂ := fun z =>
    c0 z * ((z.1 0) ^ 3 * (z.2 0) ^ 2 + 3 * (z.1 0) ^ 2 * z.2 0 * u z + 3 * z.1 0 * u z ^ 2)
  let K_high : F1PhasePt → ℂ := fun z => (c0 z / z.2 0) * u z ^ 3
  have hK_split : Set.EqOn f1MoyalWitnessK (fun z => K_low z + K_high z) U := fun z hz => by
    unfold f1MoyalWitnessK f1NegExampleSym f1EulerK
    dsimp only [K_low, K_high, c0, u]
    have hp0z := hz.2.1; have hp1z := hz.2.2
    field_simp [hp0z, hp1z]
    ring
  -- Any v ∈ {DP 0, DY 1, DP 2} kills K_low after 3 applications (total degree ≤ 2 in (p₀, b, p₂)):
  have hK_low_DP0 : Set.EqOn (f1DP 0 K_low)
      (fun z => c0 z * (2 * (z.1 0) ^ 3 * z.2 0 + 3 * (z.1 0) ^ 2 * u z)) U := by
    intro z hz
    have hP0_u : s2DirD (s2DirP 0) u z = 0 := hu_DP0 hz
    have hA1 : AnalyticOnNhd ℂ (fun w : F1PhasePt => (w.1 0) ^ 3 * (w.2 0) ^ 2) U :=
      (s2AnaPow (hY 0) 3).mul (s2AnaPow (hP 0) 2)
    have hA2 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 3 * (w.1 0) ^ 2 * w.2 0 * u w) U :=
      ((analyticOnNhd_const.mul (s2AnaPow (hY 0) 2)).mul (hP 0)).mul hu_ana
    have hA3 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 3 * w.1 0 * u w ^ 2) U :=
      (analyticOnNhd_const.mul (hY 0)).mul (s2AnaPow hu_ana 2)
    rw [s2DP_eq, s2DirD_mul _ (hc0_ana z hz).differentiableAt ((s2AnaAdd (s2AnaAdd hA1 hA2) hA3) z hz).differentiableAt,
      hc0_kill _ (Or.inl rfl) hz, zero_mul, zero_add,
      s2DirD_add _ ((s2AnaAdd hA1 hA2) z hz).differentiableAt (hA3 z hz).differentiableAt,
      s2DirD_add _ (hA1 z hz).differentiableAt (hA2 z hz).differentiableAt,
      s2DirD_mul _ ((s2AnaPow (hY 0) 3) z hz).differentiableAt ((s2AnaPow (hP 0) 2) z hz).differentiableAt,
      s2DirD_pow _ 3 (hY 0 z hz).differentiableAt, s2DirD_pow _ 2 (hP 0 z hz).differentiableAt,
      s2DirD_mul _ ((s2AnaMul (s2AnaMul (s2AnaConst 3 U) (s2AnaPow (hY 0) 2)) (hP 0)) z hz).differentiableAt (hu_ana z hz).differentiableAt,
      s2DirD_mul _ ((s2AnaMul (s2AnaConst 3 U) (s2AnaPow (hY 0) 2)) z hz).differentiableAt (hP 0 z hz).differentiableAt,
      s2DirD_smul _ 3 ((s2AnaPow (hY 0) 2) z hz).differentiableAt,
      s2DirD_pow _ 2 (hY 0 z hz).differentiableAt,
      s2DirD_mul _ ((s2AnaMul (s2AnaConst 3 U) (hY 0)) z hz).differentiableAt ((s2AnaPow hu_ana 2) z hz).differentiableAt,
      s2DirD_smul _ 3 (hY 0 z hz).differentiableAt,
      s2DirD_pow _ 2 (hu_ana z hz).differentiableAt,
      s2DirD_coordY 0, s2DirD_coordP 0, hP0_u]
    simp only [s2DirP, Pi.zero_apply, Pi.single_eq_same, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hK_low_kill : ∀ (v₁ v₂ : F1PhasePt),
      (v₁ = s2DirP 0 ∨ v₁ = s2DirY 1 ∨ v₁ = s2DirP 2) →
      (v₂ = s2DirP 0 ∨ v₂ = s2DirY 1 ∨ v₂ = s2DirP 2) →
      s2DirD v₁ (s2DirD v₂ (f1DP 0 K_low)) q = 0 := by
    intro v₁ v₂ hv₁ hv₂
    have hstep1 : Set.EqOn (s2DirD v₂ (f1DP 0 K_low))
        (fun z => c0 z * (2 * (z.1 0) ^ 3 * v₂.2 0 + 3 * (z.1 0) ^ 2 * (v₂.1 1 * z.2 1 + z.1 2 * v₂.2 2))) U := by
      intro z hz
      rw [s2DirD_congr v₂ hU hK_low_DP0 hz]
      have hB1 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 2 * (w.1 0) ^ 3 * w.2 0) U :=
        (analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul (hP 0)
      have hB2 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 3 * (w.1 0) ^ 2 * u w) U :=
        (analyticOnNhd_const.mul (s2AnaPow (hY 0) 2)).mul hu_ana
      have hvy0 : v₂.1 0 = 0 := by rcases hv₂ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
      have hvy2 : v₂.1 2 = 0 := by rcases hv₂ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
      have hvp1 : v₂.2 1 = 0 := by rcases hv₂ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
      have hdu : s2DirD v₂ u z = v₂.1 1 * z.2 1 + z.1 2 * v₂.2 2 := by
        unfold u
        rw [s2DirD_add _ ((s2AnaMul (hY 1) (hP 1)) z hz).differentiableAt ((s2AnaMul (hY 2) (hP 2)) z hz).differentiableAt,
          s2DirD_mul _ (hY 1 z hz).differentiableAt (hP 1 z hz).differentiableAt,
          s2DirD_mul _ (hY 2 z hz).differentiableAt (hP 2 z hz).differentiableAt,
          s2DirD_coordY 1, s2DirD_coordY 2, s2DirD_coordP 1, s2DirD_coordP 2, hvy2, hvp1]
        ring
      rw [s2DirD_mul v₂ (hc0_ana z hz).differentiableAt ((s2AnaAdd hB1 hB2) z hz).differentiableAt,
        hc0_kill v₂ hv₂ hz, zero_mul, zero_add,
        s2DirD_add v₂ (hB1 z hz).differentiableAt (hB2 z hz).differentiableAt,
        s2DirD_mul v₂ ((s2AnaMul (s2AnaConst 2 U) (s2AnaPow (hY 0) 3)) z hz).differentiableAt (hP 0 z hz).differentiableAt,
        s2DirD_smul v₂ 2 ((s2AnaPow (hY 0) 3) z hz).differentiableAt,
        s2DirD_pow v₂ 3 (hY 0 z hz).differentiableAt, s2DirD_coordY 0, s2DirD_coordP 0,
        s2DirD_mul v₂ ((s2AnaMul (s2AnaConst 3 U) (s2AnaPow (hY 0) 2)) z hz).differentiableAt (hu_ana z hz).differentiableAt,
        s2DirD_smul v₂ 3 ((s2AnaPow (hY 0) 2) z hz).differentiableAt,
        s2DirD_pow v₂ 2 (hY 0 z hz).differentiableAt, s2DirD_coordY 0, hdu, hvy0]
      ring
    rw [s2DirD_congr v₁ hU hstep1 hqU]
    have hC1 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 2 * (w.1 0) ^ 3 * v₂.2 0) U :=
      (analyticOnNhd_const.mul (s2AnaPow (hY 0) 3)).mul analyticOnNhd_const
    have hC2 : AnalyticOnNhd ℂ (fun w : F1PhasePt => 3 * (w.1 0) ^ 2 * (v₂.1 1 * w.2 1 + w.1 2 * v₂.2 2)) U :=
      (analyticOnNhd_const.mul (s2AnaPow (hY 0) 2)).mul
        ((analyticOnNhd_const.mul (hP 1)).add ((hY 2).mul analyticOnNhd_const))
    have hvy0 : v₁.1 0 = 0 := by rcases hv₁ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
    have hvy2 : v₁.1 2 = 0 := by rcases hv₁ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
    have hvp1 : v₁.2 1 = 0 := by rcases hv₁ with rfl | rfl | rfl <;> simp [s2DirP, s2DirY]
    rw [s2DirD_mul v₁ (hc0_ana q hqU).differentiableAt ((s2AnaAdd hC1 hC2) q hqU).differentiableAt,
      hc0_kill v₁ hv₁ hqU, zero_mul, zero_add,
      s2DirD_add v₁ (hC1 q hqU).differentiableAt (hC2 q hqU).differentiableAt,
      s2DirD_mul v₁ ((s2AnaMul (s2AnaConst 2 U) (s2AnaPow (hY 0) 3)) q hqU).differentiableAt (differentiableAt_const _),
      s2DirD_const,
      s2DirD_smul v₁ 2 ((s2AnaPow (hY 0) 3) q hqU).differentiableAt,
      s2DirD_pow v₁ 3 (hY 0 q hqU).differentiableAt, s2DirD_coordY 0,
      s2DirD_mul v₁ ((s2AnaMul (s2AnaConst 3 U) (s2AnaPow (hY 0) 2)) q hqU).differentiableAt
        ((s2AnaAdd (s2AnaMul (s2AnaConst (v₂.1 1) U) (hP 1)) (s2AnaMul (hY 2) (s2AnaConst (v₂.2 2) U))) q hqU).differentiableAt,
      s2DirD_smul v₁ 3 ((s2AnaPow (hY 0) 2) q hqU).differentiableAt,
      s2DirD_pow v₁ 2 (hY 0 q hqU).differentiableAt, s2DirD_coordY 0,
      s2DirD_add v₁ ((s2AnaMul (s2AnaConst (v₂.1 1) U) (hP 1)) q hqU).differentiableAt ((s2AnaMul (hY 2) (s2AnaConst (v₂.2 2) U)) q hqU).differentiableAt,
      s2DirD_smul v₁ _ (hP 1 q hqU).differentiableAt, s2DirD_coordP 1,
      s2DirD_mul v₁ (hY 2 q hqU).differentiableAt (differentiableAt_const _), s2DirD_const, s2DirD_coordY 2,
      hvy0, hvy2, hvp1]
    ring
  -- On K_high = (c0 / p0) * u^3, any derivative starting with DP 0 keeps u^3, and 2 more derivatives still leave a factor of u = 0!
  have hK_high_kill : ∀ (v₁ v₂ : F1PhasePt),
      s2DirD v₁ (s2DirD v₂ (f1DP 0 K_high)) q = 0 := by
    intro v₁ v₂
    have hK_high_DP0 : Set.EqOn (f1DP 0 K_high) (fun z => (-(c0 z / (z.2 0) ^ 2)) * u z ^ 3) U := by
      intro z hz
      have hP0_u : s2DirD (s2DirP 0) u z = 0 := hu_DP0 hz
      rw [s2DP_eq, s2DirD_mul _ ((s2AnaDiv hc0_ana (hP 0) fun w hw => hw.2.1) z hz).differentiableAt
          ((s2AnaPow hu_ana 3) z hz).differentiableAt,
        s2DirD_pow _ 3 (hu_ana z hz).differentiableAt, hP0_u,
        s2DirD_div _ (hc0_ana z hz).differentiableAt (hP 0 z hz).differentiableAt hz.2.1,
        hc0_kill _ (Or.inl rfl) hz, s2DirD_coordP 0]
      simp only [s2DirP, Pi.single_eq_same]
      ring
    -- Product rule twice on g * u^3 where u q = 0 gives 0!
    let g : F1PhasePt → ℂ := fun z => -(c0 z / (z.2 0) ^ 2)
    have hg_ana : AnalyticOnNhd ℂ g U := (hc0_ana.div (s2AnaPow (hP 0) 2) fun w hw => pow_ne_zero 2 hw.2.1).neg
    have hstep1 : Set.EqOn (s2DirD v₂ (f1DP 0 K_high))
        (fun z => s2DirD v₂ g z * u z ^ 3 + g z * (3 * u z ^ 2 * s2DirD v₂ u z)) U := fun z hz => by
      rw [s2DirD_congr v₂ hU hK_high_DP0 hz,
        s2DirD_mul v₂ (hg_ana z hz).differentiableAt ((s2AnaPow hu_ana 3) z hz).differentiableAt,
        s2DirD_pow v₂ 3 (hu_ana z hz).differentiableAt]
      norm_num
    rw [s2DirD_congr v₁ hU hstep1 hqU]
    have ht1_ana : AnalyticOnNhd ℂ (fun z => s2DirD v₂ g z * u z ^ 3) U :=
      (s2DirD_analyticOnNhd v₂ hg_ana).mul (s2AnaPow hu_ana 3)
    have ht2_ana : AnalyticOnNhd ℂ (fun z => g z * (3 * u z ^ 2 * s2DirD v₂ u z)) U :=
      hg_ana.mul ((analyticOnNhd_const.mul (s2AnaPow hu_ana 2)).mul (s2DirD_analyticOnNhd v₂ hu_ana))
    rw [s2DirD_add v₁ (ht1_ana q hqU).differentiableAt (ht2_ana q hqU).differentiableAt,
      s2DirD_mul v₁ (s2DirD_analyticOnNhd v₂ hg_ana q hqU).differentiableAt ((s2AnaPow hu_ana 3) q hqU).differentiableAt,
      s2DirD_pow v₁ 3 (hu_ana q hqU).differentiableAt,
      s2DirD_mul v₁ (hg_ana q hqU).differentiableAt ((s2AnaMul (s2AnaMul (s2AnaConst 3 U) (s2AnaPow hu_ana 2)) (s2DirD_analyticOnNhd v₂ hu_ana)) q hqU).differentiableAt,
      s2DirD_mul v₁ ((s2AnaMul (s2AnaConst 3 U) (s2AnaPow hu_ana 2)) q hqU).differentiableAt (s2DirD_analyticOnNhd v₂ hu_ana q hqU).differentiableAt,
      s2DirD_smul v₁ 3 ((s2AnaPow hu_ana 2) q hqU).differentiableAt,
      s2DirD_pow v₁ 2 (hu_ana q hqU).differentiableAt, hu_q]
    norm_num
  have hK_low_ana : AnalyticOnNhd ℂ K_low U :=
    hc0_ana.mul ((((s2AnaPow (hY 0) 3).mul (s2AnaPow (hP 0) 2)).add
      (((analyticOnNhd_const.mul (s2AnaPow (hY 0) 2)).mul (hP 0)).mul hu_ana)).add
      ((analyticOnNhd_const.mul (hY 0)).mul (s2AnaPow hu_ana 2)))
  have hK_high_ana : AnalyticOnNhd ℂ K_high U :=
    (hc0_ana.div (hP 0) fun w hw => hw.2.1).mul (s2AnaPow hu_ana 3)
  have hK_DP0_kill : ∀ (v₁ v₂ : F1PhasePt),
      (v₁ = s2DirP 0 ∨ v₁ = s2DirY 1 ∨ v₁ = s2DirP 2) →
      (v₂ = s2DirP 0 ∨ v₂ = s2DirY 1 ∨ v₂ = s2DirP 2) →
      s2DirD v₁ (s2DirD v₂ (f1DP 0 f1MoyalWitnessK)) q = 0 := by
    intro v₁ v₂ hv₁ hv₂
    have h0 : Set.EqOn (f1DP 0 f1MoyalWitnessK) (fun z => f1DP 0 K_low z + f1DP 0 K_high z) U := fun z hz => by
      rw [s2DP_congr 0 hU hK_split hz, s2DP_eq]
      exact s2DirD_add (s2DirP 0) (hK_low_ana z hz).differentiableAt (hK_high_ana z hz).differentiableAt
    have h1 : Set.EqOn (s2DirD v₂ (f1DP 0 f1MoyalWitnessK))
        (fun z => s2DirD v₂ (f1DP 0 K_low) z + s2DirD v₂ (f1DP 0 K_high) z) U := fun z hz => by
      rw [s2DirD_congr v₂ hU h0 hz]
      exact s2DirD_add v₂ (s2DP_analyticOnNhd 0 hK_low_ana z hz).differentiableAt
        (s2DP_analyticOnNhd 0 hK_high_ana z hz).differentiableAt
    rw [s2DirD_congr v₁ hU h1 hqU,
      s2DirD_add v₁ (s2DirD_analyticOnNhd v₂ (s2DP_analyticOnNhd 0 hK_low_ana) q hqU).differentiableAt
        (s2DirD_analyticOnNhd v₂ (s2DP_analyticOnNhd 0 hK_high_ana) q hqU).differentiableAt,
      hK_low_kill v₁ v₂ hv₁ hv₂, hK_high_kill v₁ v₂, add_zero]
  -- Now evaluate f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q!
  have hMoyal_eq : f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q = 48 * (q.1 0) ^ 3 / q.2 0 := by
    unfold f1Moyal3
    rw [(s2PiPow_eq_s2Mon hU hH_ana hK_ana hqU).2]
    -- Show M(3,0,0,0) = 0 and M(2,1,0,0) = 0 because every term has ≥ 2 DP's on H!
    have hM30 : s2Mon 3 0 0 0 f1MoyalWitnessH f1MoyalWitnessK q = 0 := by
      unfold s2Mon; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s2OpA, s2OpMul]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
      have hzero : f1DP l (f1DP j (f1DP i f1MoyalWitnessH)) q = 0 := by
        fin_cases i
        · change f1DP l (f1DP j (f1DP 0 f1MoyalWitnessH)) q = 0
          rw [s2DP_congr l hU (fun z hz => by rw [s2DP_congr j hU hDP0_H hz, s2DP_const]) hqU, s2DP_const]
        · change f1DP l (f1DP j (f1DP 1 f1MoyalWitnessH)) q = 0
          rw [s2DP_congr l hU (hDP_DP1_H j) hqU, s2DP_const]
        · change f1DP l (f1DP j (f1DP 2 f1MoyalWitnessH)) q = 0
          rw [s2DP_congr l hU (fun z hz => by rw [s2DP_congr j hU hDP2_H hz, s2DP_const]) hqU, s2DP_const]
      rw [hzero, zero_mul]
    have hM21 : s2Mon 2 1 0 0 f1MoyalWitnessH f1MoyalWitnessK q = 0 := by
      unfold s2Mon; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s2OpA, s2OpB, s2OpMul]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
      have hzero : f1DY l (f1DP j (f1DP i f1MoyalWitnessH)) q = 0 := by
        fin_cases i
        · change f1DY l (f1DP j (f1DP 0 f1MoyalWitnessH)) q = 0
          rw [s2DY_congr l hU (fun z hz => by rw [s2DP_congr j hU hDP0_H hz, s2DP_const]) hqU, s2DY_const]
        · change f1DY l (f1DP j (f1DP 1 f1MoyalWitnessH)) q = 0
          rw [s2DY_congr l hU (hDP_DP1_H j) hqU, s2DY_const]
        · change f1DY l (f1DP j (f1DP 2 f1MoyalWitnessH)) q = 0
          rw [s2DY_congr l hU (fun z hz => by rw [s2DP_congr j hU hDP2_H hz, s2DP_const]) hqU, s2DY_const]
      rw [hzero, zero_mul]
    -- Show M(1,2,0,0) = (DP 1 (DY 2 (DY 2 H))) * (DY 1 (DP 2 (DP 2 K)))!
    have hM12 : s2Mon 1 2 0 0 f1MoyalWitnessH f1MoyalWitnessK q =
        f1DP 1 ((f1DY 2)^[2] f1MoyalWitnessH) q * f1DY 1 ((f1DP 2)^[2] f1MoyalWitnessK) q := by
      unfold s2Mon; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s2OpA, s2OpB, s2OpMul]
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · rw [Finset.sum_eq_single (2 : Fin 3)]
        · rw [Finset.sum_eq_single (2 : Fin 3)]
          · have hHcomm : f1DY 2 (f1DY 2 (f1DP 1 f1MoyalWitnessH)) q =
                f1DP 1 (f1DY 2 (f1DY 2 f1MoyalWitnessH)) q := by
              have hc : Set.EqOn (f1DY 2 (f1DP 1 f1MoyalWitnessH)) (f1DP 1 (f1DY 2 f1MoyalWitnessH)) U :=
                fun z hz => s2DY_DP_comm 2 1 (hH_ana z hz)
              rw [s2DY_congr 2 hU hc hqU, s2DY_DP_comm 2 1 (s2DY_analyticOnNhd 2 hH_ana q hqU)]
            have hKcomm : f1DP 2 (f1DP 2 (f1DY 1 f1MoyalWitnessK)) q =
                f1DY 1 (f1DP 2 (f1DP 2 f1MoyalWitnessK)) q := by
              have hc : Set.EqOn (f1DP 2 (f1DY 1 f1MoyalWitnessK)) (f1DY 1 (f1DP 2 f1MoyalWitnessK)) U :=
                fun z hz => s2DP_DY_comm 2 1 (hK_ana z hz)
              rw [s2DP_congr 2 hU hc hqU, s2DP_DY_comm 2 1 (s2DP_analyticOnNhd 2 hK_ana q hqU)]
            rw [hHcomm, hKcomm]
          · intro l _ hl
            fin_cases l
            · change f1DY 0 (f1DY 2 (f1DP 1 f1MoyalWitnessH)) q *
                  f1DP 0 (f1DP 2 (f1DY 1 f1MoyalWitnessK)) q = 0
              have hK0 : f1DP 0 (f1DP 2 (f1DY 1 f1MoyalWitnessK)) q = 0 := by
                have hc1 : Set.EqOn (f1DP 2 (f1DY 1 f1MoyalWitnessK)) (f1DY 1 (f1DP 2 f1MoyalWitnessK)) U :=
                  fun z hz => s2DP_DY_comm 2 1 (hK_ana z hz)
                have hc2 : Set.EqOn (f1DP 0 (f1DP 2 f1MoyalWitnessK)) (f1DP 2 (f1DP 0 f1MoyalWitnessK)) U :=
                  fun z hz => s2DP_DP_comm 0 2 (hK_ana z hz)
                rw [s2DP_congr 0 hU hc1 hqU, s2DP_DY_comm 0 1 (s2DP_analyticOnNhd 2 hK_ana q hqU),
                  s2DY_congr 1 hU hc2 hqU]
                exact hK_DP0_kill (s2DirY 1) (s2DirP 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
              rw [hK0, mul_zero]
            · change f1DY 1 (f1DY 2 (f1DP 1 f1MoyalWitnessH)) q *
                  f1DP 1 (f1DP 2 (f1DY 1 f1MoyalWitnessK)) q = 0
              have hH0 : f1DY 1 (f1DY 2 (f1DP 1 f1MoyalWitnessH)) q = 0 := by
                rw [s2DY_DY_comm 1 2 (s2DP_analyticOnNhd 1 hH_ana q hqU),
                  s2DY_congr 2 hU hDY1_DP1_H hqU, s2DY_const]
              rw [hH0, zero_mul]
            · exact absurd rfl hl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro j _ hj
          refine Finset.sum_eq_zero fun l _ => ?_
          fin_cases j
          · fin_cases l
            · change f1DY 0 (f1DY 0 (f1DP 1 f1MoyalWitnessH)) q *
                  f1DP 0 (f1DP 0 (f1DY 1 f1MoyalWitnessK)) q = 0
              have hK0 : f1DP 0 (f1DP 0 (f1DY 1 f1MoyalWitnessK)) q = 0 := by
                have hc1 : Set.EqOn (f1DP 0 (f1DY 1 f1MoyalWitnessK)) (f1DY 1 (f1DP 0 f1MoyalWitnessK)) U :=
                  fun z hz => s2DP_DY_comm 0 1 (hK_ana z hz)
                rw [s2DP_congr 0 hU hc1 hqU, s2DP_DY_comm 0 1 (s2DP_analyticOnNhd 0 hK_ana q hqU)]
                exact hK_DP0_kill (s2DirY 1) (s2DirP 0) (Or.inr (Or.inl rfl)) (Or.inl rfl)
              rw [hK0, mul_zero]
            · change f1DY 1 (f1DY 0 (f1DP 1 f1MoyalWitnessH)) q *
                  f1DP 1 (f1DP 0 (f1DY 1 f1MoyalWitnessK)) q = 0
              have hH0 : f1DY 1 (f1DY 0 (f1DP 1 f1MoyalWitnessH)) q = 0 := by
                rw [s2DY_DY_comm 1 0 (s2DP_analyticOnNhd 1 hH_ana q hqU),
                  s2DY_congr 0 hU hDY1_DP1_H hqU, s2DY_const]
              rw [hH0, zero_mul]
            · change f1DY 2 (f1DY 0 (f1DP 1 f1MoyalWitnessH)) q *
                  f1DP 2 (f1DP 0 (f1DY 1 f1MoyalWitnessK)) q = 0
              have hK0 : f1DP 2 (f1DP 0 (f1DY 1 f1MoyalWitnessK)) q = 0 := by
                have hc1 : Set.EqOn (f1DP 0 (f1DY 1 f1MoyalWitnessK)) (f1DY 1 (f1DP 0 f1MoyalWitnessK)) U :=
                  fun z hz => s2DP_DY_comm 0 1 (hK_ana z hz)
                rw [s2DP_congr 2 hU hc1 hqU, s2DP_DY_comm 2 1 (s2DP_analyticOnNhd 0 hK_ana q hqU)]
                exact hK_DP0_kill (s2DirY 1) (s2DirP 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
              rw [hK0, mul_zero]
          · change f1DY l (f1DY 1 (f1DP 1 f1MoyalWitnessH)) q *
                f1DP l (f1DP 1 (f1DY 1 f1MoyalWitnessK)) q = 0
            have hH0 : f1DY l (f1DY 1 (f1DP 1 f1MoyalWitnessH)) q = 0 := by
              rw [s2DY_congr l hU hDY1_DP1_H hqU, s2DY_const]
            rw [hH0, zero_mul]
          · exact absurd rfl hj
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
        fin_cases i
        · change f1DY l (f1DY j (f1DP 0 f1MoyalWitnessH)) q *
              f1DP l (f1DP j (f1DY 0 f1MoyalWitnessK)) q = 0
          have hH0 : f1DY l (f1DY j (f1DP 0 f1MoyalWitnessH)) q = 0 := by
            rw [s2DY_congr l hU (fun z hz => by rw [s2DY_congr j hU hDP0_H hz, s2DY_const]) hqU, s2DY_const]
          rw [hH0, zero_mul]
        · exact absurd rfl hi
        · change f1DY l (f1DY j (f1DP 2 f1MoyalWitnessH)) q *
              f1DP l (f1DP j (f1DY 2 f1MoyalWitnessK)) q = 0
          have hH0 : f1DY l (f1DY j (f1DP 2 f1MoyalWitnessH)) q = 0 := by
            rw [s2DY_congr l hU (fun z hz => by rw [s2DY_congr j hU hDP2_H hz, s2DY_const]) hqU, s2DY_const]
          rw [hH0, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Show M(0,3,0,0) = (DY 2^3 H) * (DP 2^3 K)!
    have hM03 : s2Mon 0 3 0 0 f1MoyalWitnessH f1MoyalWitnessK q =
        (f1DY 2)^[3] f1MoyalWitnessH q * (f1DP 2)^[3] f1MoyalWitnessK q := by
      unfold s2Mon; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s2OpB, s2OpMul]
      have hkill_triple : ∀ i j l : Fin 3, ¬ (i = 2 ∧ j = 2 ∧ l = 2) →
          f1DY l (f1DY j (f1DY i f1MoyalWitnessH)) q * f1DP l (f1DP j (f1DP i f1MoyalWitnessK)) q = 0 := by
        intro i j l hne
        -- If any index is 1, DY 1 kills H; otherwise some index is 0, and DP 0 kills K at q!
        by_cases h1 : i = 1 ∨ j = 1 ∨ l = 1
        · have hH0 : f1DY l (f1DY j (f1DY i f1MoyalWitnessH)) q = 0 := by
            rcases h1 with rfl | rfl | rfl
            · rw [s2DY_congr l hU (fun z hz => by rw [s2DY_congr j hU hDY1_H hz, s2DY_const]) hqU, s2DY_const]
            · rw [s2DY_congr l hU (fun z hz => by
                rw [s2DY_DY_comm 1 i (hH_ana z hz),
                  s2DY_congr i hU hDY1_H hz, s2DY_const]) hqU, s2DY_const]
            · rw [s2DY_DY_comm 1 j (s2DY_analyticOnNhd i hH_ana q hqU),
                s2DY_congr j hU (fun z hz => by
                  rw [s2DY_DY_comm 1 i (hH_ana z hz),
                    s2DY_congr i hU hDY1_H hz, s2DY_const]) hqU, s2DY_const]
          rw [hH0, zero_mul]
        · have h0 : i = 0 ∨ j = 0 ∨ l = 0 := by
            have hne2 : i.1 ≠ 2 ∨ j.1 ≠ 2 ∨ l.1 ≠ 2 := by
              by_contra h
              push Not at h
              exact hne ⟨Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
            have hi1 : i.1 ≠ 1 := fun heq => h1 (Or.inl (Fin.ext heq))
            have hj1 : j.1 ≠ 1 := fun heq => h1 (Or.inr (Or.inl (Fin.ext heq)))
            have hl1 : l.1 ≠ 1 := fun heq => h1 (Or.inr (Or.inr (Fin.ext heq)))
            rcases hne2 with hi | hj | hl
            · exact Or.inl (Fin.ext (by omega))
            · exact Or.inr (Or.inl (Fin.ext (by omega)))
            · exact Or.inr (Or.inr (Fin.ext (by omega)))
          have hmem : ∀ a : Fin 3, a ≠ 1 → s2DirP a = s2DirP 0 ∨ s2DirP a = s2DirY 1 ∨ s2DirP a = s2DirP 2 := by
            intro a ha; fin_cases a
            · exact Or.inl rfl
            · exact absurd rfl ha
            · exact Or.inr (Or.inr rfl)
          have hi1 : i ≠ 1 := fun h => h1 (Or.inl h)
          have hj1 : j ≠ 1 := fun h => h1 (Or.inr (Or.inl h))
          have hl1 : l ≠ 1 := fun h => h1 (Or.inr (Or.inr h))
          have hK0 : f1DP l (f1DP j (f1DP i f1MoyalWitnessK)) q = 0 := by
            rcases h0 with rfl | rfl | rfl
            · exact hK_DP0_kill (s2DirP l) (s2DirP j) (hmem l hl1) (hmem j hj1)
            · rw [s2DP_congr l hU (fun z hz => s2DP_DP_comm 0 i (hK_ana z hz)) hqU]
              exact hK_DP0_kill (s2DirP l) (s2DirP i) (hmem l hl1) (hmem i hi1)
            · rw [s2DP_DP_comm 0 j (s2DP_analyticOnNhd i hK_ana q hqU),
                s2DP_congr j hU (fun z hz => s2DP_DP_comm 0 i (hK_ana z hz)) hqU]
              exact hK_DP0_kill (s2DirP j) (s2DirP i) (hmem j hj1) (hmem i hi1)
          rw [hK0, mul_zero]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · rw [Finset.sum_eq_single (2 : Fin 3)]
        · rw [Finset.sum_eq_single (2 : Fin 3)]
          · intro l _ hl; exact hkill_triple 2 2 l fun h => hl h.2.2
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro j _ hj; exact Finset.sum_eq_zero fun l _ => hkill_triple 2 j l fun h => hj h.2.1
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => hkill_triple i j l fun h => hi h.1
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hM30, hM21, hM12, hM03, hDY2_3_H, hDP2_3_K, hDP1_DY2_2_H, hDY1_DP2_2_K]
    field_simp [hζ, hp0, hp1]
    ring
  refine ⟨hDY2_3_H, hDP2_3_K, hDP1_DY2_2_H, hDY1_DP2_2_K, hMoyal_eq, fun ha => ?_⟩
  rw [hMoyal_eq]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)) hp0

/-! ### Part F: Clause (6) — Unit Neutralization vs. Homogeneous Cocycle and All-Orders Witness -/

private theorem s2UnitNeutralization_clause (ι : Type)
    (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
    (act : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (_hO : ∀ i j, IsOpen (O i j))
    (hO3 : ∀ i j k, IsOpen (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k)
    (hO4 : ∀ i j k l, IsOpen (O4 i j k l) ∧ O4 i j k l ⊆ O3 i j k ∧
      O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l)
    (hC : ∀ i j k, f1FirstUnitClass (O3 i j k) (C i j k))
    (hφ3 : ∀ i j k P, f1FirstUnitClass (O j k) P →
      f1FirstUnitClass (O3 i j k) (φ i j P) ∧
      ∀ q ∈ O3 i j k, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q)
    (hφ4 : ∀ i j k l P, f1FirstUnitClass (O3 j k l) P →
      f1FirstUnitClass (O4 i j k l) (φ i j P) ∧
      ∀ q ∈ O4 i j k l, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q)
    (hquad : ∀ i j k l, f1ZEqOn (O4 i j k l)
      (f1ZProd 0 0 (C i j k) (C i k l))
      (f1ZProd 0 0 (φ i j (C j k l)) (C i j l))) :
    let c1 : ι → ι → ι → F1PhasePt → ℂ := fun i j k => f1UnitLog (C i j k)
    (∀ i j k l, ∀ q ∈ O4 i j k l, f1CechDelta2 act c1 i j k l q = 0) ∧
    (∀ g : ι → ι → F1ZSym, f1UnitNeutralizes O O3 φ C g →
      ∀ i j k, ∀ q ∈ O3 i j k,
        f1CechDelta1 act (fun u v => f1UnitLog (g u v)) i j k q = -c1 i j k q) ∧
    (∀ (a a' : ι → ι → F1PhasePt → ℂ),
      (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q) →
      (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a' i j k q = -c1 i j k q) →
      ∀ i j k, ∀ q ∈ O3 i j k,
        act i j (a j k) q - act i j (a' j k) q - (a i k q - a' i k q) + (a i j q - a' i j q) = 0) ∧
    (∀ (a b : ι → ι → F1PhasePt → ℂ),
      (∀ i j k f₁ f₂, ∀ q ∈ O3 i j k,
        act i j (fun z => f₁ z + f₂ z) q = act i j f₁ q + act i j f₂ q) →
      (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q) →
      (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act b i j k q = 0) →
      ∀ i j k, ∀ q ∈ O3 i j k,
        f1CechDelta1 act (fun u v z => a u v z + b u v z) i j k q = -c1 i j k q) ∧
    ((∃ i j k, ∃ q ∈ O3 i j k, c1 i j k q ≠ 0) →
      ∀ a : ι → ι → F1PhasePt → ℂ,
        (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = 0) →
        ¬ (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q)) := by
  have hsub : ∀ {U V : Set F1PhasePt} {P : F1ZSym}, V ⊆ U → f1FirstUnitClass U P → f1FirstUnitClass V P :=
    fun hVU hP => ⟨fun d hd q hq => hP.1 d hd q (hVU hq), fun q hq => hP.2 q (hVU hq)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l q hq
    have hL := (s2FirstUnit_prod (O4 i j k l) (C i j k) (C i k l) (hO4 i j k l).1
      (hsub (hO4 i j k l).2.1 (hC i j k)) (hsub (hO4 i j k l).2.2.1 (hC i k l))).2 q hq
    have hφC := hφ4 i j k l (C j k l) (hC j k l)
    have hR := (s2FirstUnit_prod (O4 i j k l) (φ i j (C j k l)) (C i j l) (hO4 i j k l).1
      hφC.1 (hsub (hO4 i j k l).2.2.2 (hC i j l))).2 q hq
    have heq : f1UnitLog (f1ZProd 0 0 (C i j k) (C i k l)) q =
        f1UnitLog (f1ZProd 0 0 (φ i j (C j k l)) (C i j l)) q := by
      simpa [f1UnitLog, f1Principal] using hquad i j k l (-1) q hq
    rw [hL, hR, hφC.2 q hq] at heq
    unfold f1CechDelta2
    linear_combination -heq
  · intro g hg i j k q hq
    have hφg := hφ3 i j k (g j k) (hg.1 j k)
    have hg1 := s2FirstUnit_prod (O3 i j k) (g i j) (φ i j (g j k)) (hO3 i j k).1
      (hsub (hO3 i j k).2.1 (hg.1 i j)) hφg.1
    have hg2 := s2FirstUnit_prod (O3 i j k) (f1ZProd 0 0 (g i j) (φ i j (g j k))) (C i j k)
      (hO3 i j k).1 hg1.1 (hC i j k)
    have heq : f1UnitLog (f1ZProd 0 0 (f1ZProd 0 0 (g i j) (φ i j (g j k))) (C i j k)) q =
        f1UnitLog (g i k) q := by
      simpa [f1UnitLog, f1Principal] using hg.2 i j k (-1) q hq
    rw [hg2.2 q hq, hg1.2 q hq, hφg.2 q hq] at heq
    unfold f1CechDelta1
    linear_combination heq
  · intro a a' ha ha' i j k q hq
    have h1 := ha i j k q hq
    have h2 := ha' i j k q hq
    unfold f1CechDelta1 at h1 h2
    linear_combination h1 - h2
  · intro a b hadd ha hb i j k q hq
    unfold f1CechDelta1
    rw [hadd i j k (a j k) (b j k) q hq]
    have h1 := ha i j k q hq
    have h2 := hb i j k q hq
    unfold f1CechDelta1 at h1 h2
    linear_combination h1 + h2
  · rintro ⟨i, j, k, q, hq, hne⟩ a h0 hneg
    have h1 := h0 i j k q hq
    have h2 := hneg i j k q hq
    exact hne (by rw [h1] at h2; exact neg_eq_zero.mp h2.symm)

/-- Momentum-only exponential `exp(c / p₀)` in `F1ZSym`, satisfying `exp(c₁/p₀) ∘ exp(c₂/p₀) = exp((c₁+c₂)/p₀)`
identically to ALL orders `d : ℤ` on `f1ConicSector`. -/
private def s2ExpInvP0 (c : ℂ) : F1ZSym :=
  fun d _ p => if d ≤ 0 then (((-d).toNat.factorial : ℂ))⁻¹ * c ^ (-d).toNat * (p 0) ^ d else 0

private theorem s2ExpInvP0_firstUnit (c : ℂ) :
    f1FirstUnitClass f1ConicSector (s2ExpInvP0 c) := by
  refine ⟨fun d hd q _ => by unfold s2ExpInvP0; exact ite_eq_right (by omega), fun q _ => ?_⟩
  simp [s2ExpInvP0]

private theorem s2ExpInvP0_prod (c₁ c₂ : ℂ) :
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (s2ExpInvP0 c₁) (s2ExpInvP0 c₂)) (s2ExpInvP0 (c₁ + c₂)) := by
  intro d q hq
  have hp0 : q.2 0 ≠ 0 := hq
  unfold f1ZProd f1OfDrop
  simp only [add_zero]
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    have hRHS : s2ExpInvP0 (c₁ + c₂) d q.1 q.2 =
        ((((-d).toNat).factorial : ℂ))⁻¹ * (c₁ + c₂) ^ (-d).toNat * (q.2 0) ^ d := by
      unfold s2ExpInvP0; exact ite_eq_left hd
    rw [hRHS]
    set k : ℕ := (-d).toNat
    have hkto : ((0 : ℤ) - d).toNat = k := by omega
    rw [hkto]
    -- Every α with |α| > 0 kills s2ExpInvP0 because it is independent of y!
    have hYkill : ∀ (s : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
        f1IterY α (f1Piece (f1ToDrop 0 (s2ExpInvP0 c₂)) s) q = 0 := by
      intro s α hpos
      have hdy0 : ∀ (i : Fin 3) (f : F1PhasePt → ℂ), (∀ y₁ y₂ p, f (y₁, p) = f (y₂, p)) →
          ∀ z : F1PhasePt, f1DY i f z = 0 := by
        intro i f hind z
        have hconst : ∀ t : ℂ, f (z + t • s2DirY i) = f z := fun t => by
          change f (z.1 + t • Pi.single i 1, z.2 + t • 0) = f (z.1, z.2)
          rw [smul_zero, add_zero]
          exact hind _ _ _
        have hL : HasDerivAt (fun t : ℂ => z + t • s2DirY i) (s2DirY i) 0 := by
          let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (s2DirY i)
          have hM : HasDerivAt (fun t : ℂ => z + M t) (M 1) 0 :=
            ((M.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
          have hMeq : (fun t : ℂ => z + M t) = fun t : ℂ => z + t • s2DirY i := funext fun t => by simp [M]
          have hM1 : M 1 = s2DirY i := by simp [M]
          rwa [hMeq, hM1] at hM
        by_cases hdiff : DifferentiableAt ℂ f z
        · have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
          have h0 : HasDerivAt (fun _ : ℂ => f z) 0 0 := hasDerivAt_const 0 (f z)
          have heq : (f ∘ fun t : ℂ => z + t • s2DirY i) = fun _ : ℂ => f z := funext hconst
          rw [heq] at hcomp
          exact hcomp.unique h0
        · change fderiv ℂ f z (s2DirY i) = 0
          rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl
      have hzero_all : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        intro i n; induction n with
        | zero => rfl
        | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s2DY_const]
      have hiter_pos : ∀ (i : Fin 3) (n : ℕ) (f : F1PhasePt → ℂ), 0 < n →
          (∀ y₁ y₂ p, f (y₁, p) = f (y₂, p)) → (f1DY i)^[n] f = fun _ => 0 := by
        intro i n f hn hind
        cases n with
        | zero => omega
        | succ m =>
          have h1 : f1DY i f = fun _ => 0 := funext (hdy0 i f hind)
          rw [Function.iterate_succ_apply, h1, hzero_all]
      have hind : ∀ y₁ y₂ p, f1Piece (f1ToDrop 0 (s2ExpInvP0 c₂)) s (y₁, p) =
          f1Piece (f1ToDrop 0 (s2ExpInvP0 c₂)) s (y₂, p) := fun _ _ _ => rfl
      unfold f1IterY
      by_cases h0 : 0 < α 0
      · rw [hiter_pos 0 (α 0) _ h0 hind, hzero_all, hzero_all]
      · have h0' : α 0 = 0 := by omega
        rw [h0', Function.iterate_zero_apply]
        by_cases h1 : 0 < α 1
        · rw [hiter_pos 1 (α 1) _ h1 hind, hzero_all]
        · have h1' : α 1 = 0 := by omega
          rw [h1', Function.iterate_zero_apply]
          rw [hiter_pos 2 (α 2) _ (by omega) hind]
    unfold f1DropProd
    have hinner : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s2ExpInvP0 c₁)) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (s2ExpInvP0 c₂)) s) q) =
        f1ToDrop 0 (s2ExpInvP0 c₁) r q.1 q.2 * f1ToDrop 0 (s2ExpInvP0 c₂) (k - r) q.1 q.2 := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single (k - r)]
      · rw [Nat.sub_self, s2MultiSum_zero]
        simp [f1MultiFact, f1IterP, f1IterY, f1Piece]
      · intro s hs hsr
        have hlt : s < k - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hsr
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
        have hpos : ![a0, a1, k - r - s - a0 - a1] 0 + ![a0, a1, k - r - s - a0 - a1] 1 +
            ![a0, a1, k - r - s - a0 - a1] 2 ≠ 0 := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        dsimp only
        rw [hYkill s _ hpos, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hinner]
    have hterm : ∀ r ∈ Finset.range (k + 1),
        f1ToDrop 0 (s2ExpInvP0 c₁) r q.1 q.2 * f1ToDrop 0 (s2ExpInvP0 c₂) (k - r) q.1 q.2 =
        ((k.factorial : ℂ))⁻¹ * (q.2 0) ^ d * ((k.choose r : ℂ) * c₁ ^ r * c₂ ^ (k - r)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      unfold f1ToDrop s2ExpInvP0
      rw [ite_eq_left (by omega : (0 : ℤ) - r ≤ 0), ite_eq_left (by omega : (0 : ℤ) - (k - r : ℕ) ≤ 0)]
      have ht1 : (-((0 : ℤ) - r)).toNat = r := by omega
      have ht2 : (-((0 : ℤ) - (k - r : ℕ))).toNat = k - r := by omega
      rw [ht1, ht2]
      have hpow : (q.2 0) ^ ((0 : ℤ) - r) * (q.2 0) ^ ((0 : ℤ) - (k - r : ℕ)) = (q.2 0) ^ d := by
        rw [← zpow_add₀ hp0]; congr 1; omega
      have hch : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc
        ((r.factorial : ℂ))⁻¹ * c₁ ^ r * (q.2 0) ^ ((0 : ℤ) - r) *
            (((k - r).factorial : ℂ)⁻¹ * c₂ ^ (k - r) * (q.2 0) ^ ((0 : ℤ) - (k - r : ℕ)))
            = ((r.factorial : ℂ))⁻¹ * ((k - r).factorial : ℂ)⁻¹ *
              ((q.2 0) ^ ((0 : ℤ) - r) * (q.2 0) ^ ((0 : ℤ) - (k - r : ℕ))) * (c₁ ^ r * c₂ ^ (k - r)) := by ring
        _ = ((r.factorial : ℂ))⁻¹ * ((k - r).factorial : ℂ)⁻¹ * (q.2 0) ^ d * (c₁ ^ r * c₂ ^ (k - r)) := by
              rw [hpow]
        _ = ((k.factorial : ℂ))⁻¹ * (q.2 0) ^ d * ((k.choose r : ℂ) * c₁ ^ r * c₂ ^ (k - r)) := by
              have hinv : ((r.factorial : ℂ))⁻¹ * ((k - r).factorial : ℂ)⁻¹ =
                  ((k.factorial : ℂ))⁻¹ * (k.choose r : ℂ) := by
                field_simp [hrf, hkrf, hkf]; linear_combination -hch
              rw [hinv]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) * c₁ ^ r * c₂ ^ (k - r) = (c₁ + c₂) ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbin]
    ring
  · rw [ite_eq_right hd]
    unfold s2ExpInvP0
    exact (ite_eq_right hd).symm

private theorem s2UnitNeutralization_witness :
    ∃ (O : Bool → Bool → Set F1PhasePt)
      (O3 : Bool → Bool → Bool → Set F1PhasePt) (O4 : Bool → Bool → Bool → Bool → Set F1PhasePt)
      (φ : Bool → Bool → F1ZSym → F1ZSym) (C : Bool → Bool → Bool → F1ZSym)
      (act : Bool → Bool → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (g : Bool → Bool → F1ZSym),
      (∀ i j, IsOpen (O i j)) ∧
      (∀ i j k, IsOpen (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k) ∧
      (∀ i j k l, IsOpen (O4 i j k l) ∧ O4 i j k l ⊆ O3 i j k ∧
        O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l) ∧
      (∀ i j k, f1FirstUnitClass (O3 i j k) (C i j k)) ∧
      (∀ i j k P, f1FirstUnitClass (O j k) P →
        f1FirstUnitClass (O3 i j k) (φ i j P) ∧
        ∀ q ∈ O3 i j k, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) ∧
      (∀ i j k l P, f1FirstUnitClass (O3 j k l) P →
        f1FirstUnitClass (O4 i j k l) (φ i j P) ∧
        ∀ q ∈ O4 i j k l, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) ∧
      (∀ i j k l, f1ZEqOn (O4 i j k l)
        (f1ZProd 0 0 (C i j k) (C i k l))
        (f1ZProd 0 0 (φ i j (C j k l)) (C i j l))) ∧
      f1UnitNeutralizes O O3 φ C g ∧
      (∃ i j k, ∃ q ∈ O3 i j k, f1UnitLog (C i j k) q ≠ 0) := by
  have hSecOpen : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  let a : Bool → Bool → ℂ := fun i j => if i = false ∧ j = true then 1 else 0
  let g : Bool → Bool → F1ZSym := fun i j => s2ExpInvP0 (a i j)
  let C : Bool → Bool → Bool → F1ZSym := fun i j k => s2ExpInvP0 (a i k - a i j - a j k)
  refine ⟨fun _ _ => f1ConicSector, fun _ _ _ => f1ConicSector, fun _ _ _ _ => f1ConicSector,
    fun _ _ P => P, C, fun _ _ f => f, g,
    fun _ _ => hSecOpen,
    fun _ _ _ => ⟨hSecOpen, subset_rfl, subset_rfl⟩,
    fun _ _ _ _ => ⟨hSecOpen, subset_rfl, subset_rfl, subset_rfl⟩,
    fun i j k => s2ExpInvP0_firstUnit _,
    fun _ _ _ _ hP => ⟨hP, fun _ _ => rfl⟩,
    fun _ _ _ _ _ hP => ⟨hP, fun _ _ => rfl⟩,
    fun i j k l d q hq => ?_,
    ⟨fun i j => s2ExpInvP0_firstUnit _, fun i j k d q hq => ?_⟩,
    ⟨false, true, false, (0, ![1, 0, 0]), by simp [f1ConicSector], ?_⟩⟩
  · rw [s2ExpInvP0_prod _ _ d q hq, s2ExpInvP0_prod _ _ d q hq]
    have hsum : (a i k - a i j - a j k) + (a i l - a i k - a k l) =
        (a j l - a j k - a k l) + (a i l - a i j - a j l) := by ring
    rw [hsum]
  · have h1 : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g i j) (g j k)) (s2ExpInvP0 (a i j + a j k)) :=
      s2ExpInvP0_prod (a i j) (a j k)
    have hcongr : f1ZProd 0 0 (f1ZProd 0 0 (g i j) (g j k)) (C i j k) d q.1 q.2 =
        f1ZProd 0 0 (s2ExpInvP0 (a i j + a j k)) (C i j k) d q.1 q.2 := by
      change (if d ≤ 0 + 0 then
          f1DropProd (f1ToDrop 0 (f1ZProd 0 0 (g i j) (g j k))) (f1ToDrop 0 (C i j k)) (0 + 0 - d).toNat q.1 q.2
        else 0) =
        (if d ≤ 0 + 0 then
          f1DropProd (f1ToDrop 0 (s2ExpInvP0 (a i j + a j k))) (f1ToDrop 0 (C i j k)) (0 + 0 - d).toNat q.1 q.2
        else 0)
      split_ifs with hd
      · unfold f1DropProd f1MultiSum
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only
        have hiter : ∀ (α : Fin 3 → ℕ),
            f1IterP α (f1Piece (f1ToDrop 0 (f1ZProd 0 0 (g i j) (g j k))) r) (q.1, q.2) =
            f1IterP α (f1Piece (f1ToDrop 0 (s2ExpInvP0 (a i j + a j k))) r) (q.1, q.2) := by
          have hiter1 : ∀ (idx : Fin 3) (n : ℕ) {u₁ u₂ : F1PhasePt → ℂ}, Set.EqOn u₁ u₂ f1ConicSector →
              Set.EqOn ((f1DP idx)^[n] u₁) ((f1DP idx)^[n] u₂) f1ConicSector := by
            intro idx n; induction n with
            | zero => intro _ _ h; exact h
            | succ n ihn =>
              intro _ _ h z hz
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact s2DP_congr idx hSecOpen (ihn h) hz
          intro α
          exact hiter1 2 (α 2) (hiter1 1 (α 1) (hiter1 0 (α 0) fun z hz => h1 _ z hz)) hq
        rw [hiter]
      · rfl
    rw [hcongr, s2ExpInvP0_prod _ _ d q hq]
    have hsum : a i j + a j k + (a i k - a i j - a j k) = a i k := by ring
    rw [hsum]
  · change s2ExpInvP0 (a false false - a false true - a true false) (-1) 0 ![1, 0, 0] ≠ 0
    simp [s2ExpInvP0, a]

/-! ### Main Theorem Assembly -/

/-- Full proof of Proposition F.2 and §F.3 (`T_f_2_first_unit_torsor_and_moyal_v1`). -/
theorem S_f_2_first_unit_torsor_and_moyal_v1_v1 :
    T_f_2_first_unit_torsor_and_moyal_v1 := by
  refine ⟨s2FNeg2_ideal_of_F0, s2FNeg2_not_ideal_in_E, s2FirstUnit_group,
    s2FirstUnit_inner_trivial, s2ContactTransport_prop57, s2P81SourceComparison_compat,
    s2Poisson_homLift_invHomLift, s2SkewSection_indep, s2WeylComm_Q0_low,
    s2MoyalWitness_eval, ?_, s2UnitNeutralization_clause, s2UnitNeutralization_witness⟩
  refine ⟨(![1, 0, 1], ![1, 1, 0]), by simp, by simp, by simp, by simp, by simp, ?_⟩
  have hev := s2MoyalWitness_eval (![1, 0, 1], ![1, 1, 0]) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  exact hev.2.2.2.2.2 (by simp)

end ProjectiveTwistorEinsteinGerms.Cards
