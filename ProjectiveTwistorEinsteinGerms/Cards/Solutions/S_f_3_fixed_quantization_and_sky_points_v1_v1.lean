module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Appendix F.4 Structured Quantization Uniqueness and Proposition F.3
(`S_f_3_fixed_quantization_and_sky_points_v1_v1`)

Constructive proof of `T_f_3_fixed_quantization_and_sky_points_v1` from
`T_f_1_local_model_and_finite_descent_v1`:
1. Truncation bridge lifting normal-product associativity/unitality and formal-adjoint
   product reversal/involutivity from Gevrey-analytic symbols (`hF1`) to all formal-analytic
   symbols `f1ZIsFormalAnalytic`.
2. Formal normalized inverse `f1NormUnitInv` and Euler homogeneity uniqueness (`[W, y_i] = 0`).
3. Structured local quantization uniqueness via the corrected Euler recursion `P_{-k} =
   -k⁻¹ ∑_i p_i (Δ_i ∘ P)_{-(k+1)}`, unitarity `P^* ∘ P = 1`, coordinate rigidity on `y_i, p_i`,
   and full-symbol equality via Hadamard power-series factorization on contact sub-balls.
4. Structured quantization atlas gauge transport and a nontrivial sheaf-local inner automorphism
   witness via `exp(1 / p₀)`.
5. Complete-sky cone `𝒬̂ = 𝒪(-1,-1)^\times` 4-chart atlas, transitions, half-form pairing,
   homotopy boundary surjectivity, path-connectedness, explicit fiber-loop null-homotopy,
   unique rank-1 local system on the 8-chart slit cover, `Aut ≅ ℂ^\times`, framing rigidity,
   and D'Agnolo–Schapira Example 6.5 contrast on `ℂ^\times`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators ENNReal

/-! ### Part 1: Differential Operators, Euler Identity, and Formal-Analytic Bridge from `T_f_1` -/

private def s3DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s3DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private theorem s3DY_eq (i : Fin 3) (f : F1PhasePt → ℂ) (q : F1PhasePt) :
    f1DY i f q = fderiv ℂ f q (s3DirY i) := rfl

private theorem s3DP_eq (i : Fin 3) (f : F1PhasePt → ℂ) (q : F1PhasePt) :
    f1DP i f q = fderiv ℂ f q (s3DirP i) := rfl

private theorem s3DY_congr (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1DY i f) (f1DY i g) U := by
  intro q hq
  change fderiv ℂ f q (s3DirY i) = fderiv ℂ g q (s3DirY i)
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hq, hfg⟩)]

private theorem s3DP_congr (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1DP i f) (f1DP i g) U := by
  intro q hq
  change fderiv ℂ f q (s3DirP i) = fderiv ℂ g q (s3DirP i)
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hq, hfg⟩)]

private theorem s3DY_analyticOnNhd (i : Fin 3) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1DY i f) U := by
  intro q hq
  change AnalyticAt ℂ (fun z => (ContinuousLinearMap.apply ℂ ℂ (s3DirY i)) (fderiv ℂ f z)) q
  exact ((ContinuousLinearMap.apply ℂ ℂ (s3DirY i)).analyticAt _).comp (hf q hq).fderiv

private theorem s3DP_analyticOnNhd (i : Fin 3) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1DP i f) U := by
  intro q hq
  change AnalyticAt ℂ (fun z => (ContinuousLinearMap.apply ℂ ℂ (s3DirP i)) (fderiv ℂ f z)) q
  exact ((ContinuousLinearMap.apply ℂ ℂ (s3DirP i)).analyticAt _).comp (hf q hq).fderiv

private theorem s3IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u v : F1PhasePt → ℂ}, Set.EqOn u v U →
      Set.EqOn ((f1DY i)^[n] u) ((f1DY i)^[n] v) U := by
    intro i n; induction n with
    | zero => intro _ _ h; exact h
    | succ n ihn =>
      intro _ _ h q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact s3DY_congr i hU (ihn h) hq
  exact h1 2 (α 2) (h1 1 (α 1) (h1 0 (α 0) hfg))

private theorem s3IterP_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP α f) (f1IterP α g) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u v : F1PhasePt → ℂ}, Set.EqOn u v U →
      Set.EqOn ((f1DP i)^[n] u) ((f1DP i)^[n] v) U := by
    intro i n; induction n with
    | zero => intro _ _ h; exact h
    | succ n ihn =>
      intro _ _ h q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact s3DP_congr i hU (ihn h) hq
  exact h1 2 (α 2) (h1 1 (α 1) (h1 0 (α 0) hfg))

private theorem s3IterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      AnalyticOnNhd ℂ ((f1DY i)^[n] u) U := by
    intro i n; induction n with
    | zero => intro _ h; exact h
    | succ n ihn =>
      intro _ h; rw [Function.iterate_succ']; exact s3DY_analyticOnNhd i (ihn h)
  exact h1 2 (α 2) (h1 1 (α 1) (h1 0 (α 0) hf))

private theorem s3IterP_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterP α f) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      AnalyticOnNhd ℂ ((f1DP i)^[n] u) U := by
    intro i n; induction n with
    | zero => intro _ h; exact h
    | succ n ihn =>
      intro _ h; rw [Function.iterate_succ']; exact s3DP_analyticOnNhd i (ihn h)
  exact h1 2 (α 2) (h1 1 (α 1) (h1 0 (α 0) hf))

private theorem s3DY_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DY i (fun _ => c) q = 0 := by
  change fderiv ℂ (fun _ : F1PhasePt => c) q (s3DirY i) = 0
  simp

private theorem s3DP_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DP i (fun _ => c) q = 0 := by
  change fderiv ℂ (fun _ : F1PhasePt => c) q (s3DirP i) = 0
  simp

private theorem s3IterY_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterY α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
  have hpos : ∀ (i : Fin 3) (n : ℕ) (d : ℂ), 0 < n → (f1DY i)^[n] (fun _ : F1PhasePt => d) = fun _ => 0 := by
    intro i n d hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DY i (fun _ => d) = fun _ => 0 := funext (s3DY_const i d)
      rw [Function.iterate_succ_apply, h1, hzero]
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hpos 2 (α 2) c (Nat.pos_of_ne_zero h2)]; simp [h2]
    · rw [hpos 1 (α 1) c (Nat.pos_of_ne_zero h1), hzero]; simp [h1]
  · rw [hpos 0 (α 0) c (Nat.pos_of_ne_zero h0), hzero, hzero]; simp [h0]

private theorem s3IterP_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterP α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DP_const]
  have hpos : ∀ (i : Fin 3) (n : ℕ) (d : ℂ), 0 < n → (f1DP i)^[n] (fun _ : F1PhasePt => d) = fun _ => 0 := by
    intro i n d hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DP i (fun _ => d) = fun _ => 0 := funext (s3DP_const i d)
      rw [Function.iterate_succ_apply, h1, hzero]
  unfold f1IterP
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hpos 2 (α 2) c (Nat.pos_of_ne_zero h2)]; simp [h2]
    · rw [hpos 1 (α 1) c (Nat.pos_of_ne_zero h1), hzero]; simp [h1]
  · rw [hpos 0 (α 0) c (Nat.pos_of_ne_zero h0), hzero, hzero]; simp [h0]

private theorem s3DP_add (i : Fin 3) {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (fun z => f z + g z) q = f1DP i f q + f1DP i g q := by
  change fderiv ℂ (fun z => f z + g z) q (s3DirP i) = _
  rw [((hf q hq).differentiableAt.hasFDerivAt.fun_add (hg q hq).differentiableAt.hasFDerivAt).fderiv]
  rfl

private theorem s3DP_smul (i : Fin 3) (c : ℂ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (fun z => c * f z) q = c * f1DP i f q := by
  change fderiv ℂ (fun z => c * f z) q (s3DirP i) = _
  rw [((hf q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private theorem s3DP_mul (i : Fin 3) {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (fun z => f z * g z) q = f q * f1DP i g q + f1DP i f q * g q := by
  change fderiv ℂ (fun z => f z * g z) q (s3DirP i) = _
  rw [((hf q hq).differentiableAt.hasFDerivAt.fun_mul (hg q hq).differentiableAt.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change f q * f1DP i g q + g q * f1DP i f q = _
  ring

private theorem s3DP_finset_sum {ι : Type} (s : Finset ι) (i : Fin 3) {U : Set F1PhasePt}
    (f : ι → F1PhasePt → ℂ) (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U)
    {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (fun z => ∑ a ∈ s, f a z) q = ∑ a ∈ s, f1DP i (f a) q := by
  classical
  induction s using Finset.induction with
  | empty => simp [s3DP_const]
  | insert a s ha ih =>
    have hf1 : AnalyticOnNhd ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have hf2 : AnalyticOnNhd ℂ (fun z => ∑ b ∈ s, f b z) U :=
      Finset.analyticOnNhd_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z :=
      funext fun z => Finset.sum_insert ha
    rw [hfun, s3DP_add i hf1 hf2 hq, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha]

private theorem s3DP_coordP (i j : Fin 3) (q : F1PhasePt) :
    f1DP i (fun z : F1PhasePt => z.2 j) q = if j = i then 1 else 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirP i) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L, s3DirP, Pi.single_apply]

private theorem s3DP_coordY (i j : Fin 3) (q : F1PhasePt) :
    f1DP i (fun z : F1PhasePt => z.1 j) q = 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirP i) = 0
  rw [L.hasFDerivAt.fderiv]
  rfl

private theorem s3DY_coordY (i j : Fin 3) (q : F1PhasePt) :
    f1DY i (fun z : F1PhasePt => z.1 j) q = if j = i then 1 else 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirY i) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L, s3DirY, Pi.single_apply]

private theorem s3DY_coordP (i j : Fin 3) (q : F1PhasePt) :
    f1DY i (fun z : F1PhasePt => z.2 j) q = 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirY i) = 0
  rw [L.hasFDerivAt.fderiv]
  rfl

private theorem s3AnaAdd {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => f z + g z) U := fun q hq => (hf q hq).add (hg q hq)

private theorem s3AnaSub {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => f z - g z) U := fun q hq => (hf q hq).sub (hg q hq)

private theorem s3AnaMul {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => f z * g z) U := fun q hq => (hf q hq).mul (hg q hq)

private theorem s3AnaCoordY (i : Fin 3) (U : Set F1PhasePt) :
    AnalyticOnNhd ℂ (fun z : F1PhasePt => z.1 i) U := fun q _ =>
  ((ContinuousLinearMap.proj (R := ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem s3AnaCoordP (i : Fin 3) (U : Set F1PhasePt) :
    AnalyticOnNhd ℂ (fun z : F1PhasePt => z.2 i) U := fun q _ =>
  ((ContinuousLinearMap.proj (R := ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private theorem s3AnalyticAt_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {f : E → (Fin k → ℂ)} {x : E}
    (hf : ∀ i : Fin k, AnalyticAt ℂ (fun z => f z i) x) :
    AnalyticAt ℂ f x := by
  have hEq : f = fun z => ∑ i : Fin k,
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (Pi.single i (1 : ℂ) : Fin k → ℂ)) (f z i) := by
    ext z j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (Pi.single i (1 : ℂ) : Fin k → ℂ)).analyticAt _).comp (hf i)

/-- Euler's homogeneous function identity on a conic open set:
`∑_i p_i ∂_{p_i} f(y, p) = d * f(y, p)`. -/
private theorem s3Euler_homog {U : Set F1PhasePt} {d : ℤ} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) {q : F1PhasePt} (hq : q ∈ U) :
    ∑ i : Fin 3, q.2 i * f1DP i f q = (d : ℂ) * f q := by
  let L : ℂ →L[ℂ] F1PhasePt :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (0, q.2)
  have hcurve : HasDerivAt (fun c : ℂ => (q.1, c • q.2)) (0, q.2) 1 := by
    have hL : HasDerivAt (fun c : ℂ => (q.1, (0 : F1Coord)) + L c) (L 1) 1 :=
      ((L.hasFDerivAt (x := (1 : ℂ))).const_add (q.1, (0 : F1Coord))).hasDerivAt
    have hfun : (fun c : ℂ => (q.1, (0 : F1Coord)) + L c) = fun c : ℂ => (q.1, c • q.2) := by
      ext c : 1
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    have hL1 : L 1 = (0, q.2) := by simp [L]
    rwa [hfun, hL1] at hL
  have hcomp : HasDerivAt (fun c : ℂ => f (q.1, c • q.2)) (fderiv ℂ f q (0, q.2)) 1 :=
    (hf q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 hcurve (by simp)
  have hpow : HasDerivAt (fun c : ℂ => c ^ d * f q) ((d : ℂ) * f q) 1 := by
    have hz := (hasDerivAt_zpow d (1 : ℂ) (Or.inl one_ne_zero)).mul_const (f q)
    simpa [one_zpow] using hz
  have hev : (fun c : ℂ => f (q.1, c • q.2)) =ᶠ[nhds (1 : ℂ)] fun c : ℂ => c ^ d * f q := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with c hc
    exact hh q hq c hc
  have hder : fderiv ℂ f q (0, q.2) = (d : ℂ) * f q :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique hpow
  have hdecomp : (0, q.2) = ∑ i : Fin 3, q.2 i • s3DirP i := by
    ext j
    · simp [s3DirP, Prod.fst_sum]
    · simp [s3DirP, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [← hder, hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, s3DP_eq]

private theorem s3MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  unfold f1MultiSum; simp

private theorem s3MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
  unfold f1MultiSum
  simp [Finset.sum_range_succ, add_assoc]

/-! ### Truncation Bridge: Lifting `T_f_1` to Formal-Analytic Symbols -/

private def s3DropTrunc (k : ℕ) (P : F1DropSym) : F1DropSym :=
  fun r y p => if r ≤ k then P r y p else 0

private theorem s3DropTrunc_isAnalytic (k : ℕ) (m : ℤ) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) {P : F1DropSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m - r) U (f1Piece P r)) :
    f1DropIsAnalytic m U (s3DropTrunc k P) := by
  refine ⟨hU, hUc, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r ≤ k
    · have hEq : f1Piece (s3DropTrunc k P) r = f1Piece P r :=
        funext fun z => ite_eq_left hr
      rw [hEq]; exact hP r
    · have hEq : f1Piece (s3DropTrunc k P) r = fun _ => 0 :=
        funext fun z => ite_eq_right hr
      rw [hEq]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩
  · have hbound_r : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖P r q.1 q.2‖ ≤ M := by
      intro r
      by_cases hKne : K.Nonempty
      · have hcont : ContinuousOn (fun z => ‖f1Piece P r z‖) K :=
          ((hP r).1.continuousOn.mono hKU).norm
        obtain ⟨q₀, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
        exact ⟨‖f1Piece P r q₀‖, norm_nonneg _, fun q hq => hmax hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨0, le_refl _, fun q hq => by simp [hKne] at hq⟩
    choose M_fn hMnn hMb using hbound_r
    let M : ℝ := ∑ r ∈ Finset.range (k + 1), M_fn r
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun r _ => hMnn r
    refine ⟨M, 1, hM0, one_pos, fun r q hq => ?_⟩
    rw [one_pow, mul_one]
    have h1le : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    by_cases hr : r ≤ k
    · unfold s3DropTrunc
      rw [ite_eq_left hr]
      have hMr : M_fn r ≤ M :=
        Finset.single_le_sum (fun j _ => hMnn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      calc
        ‖P r q.1 q.2‖ ≤ M_fn r := hMb r q hq
        _ ≤ M := hMr
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (r.factorial : ℝ) := mul_le_mul_of_nonneg_left h1le hM0
    · unfold s3DropTrunc
      rw [ite_eq_right hr, norm_zero]
      exact mul_nonneg hM0 (Nat.cast_nonneg _)

private theorem s3DropProd_trunc (k r : ℕ) (hrk : r ≤ k) (P Q : F1DropSym) (y p : F1Coord) :
    f1DropProd P Q r y p = f1DropProd (s3DropTrunc k P) (s3DropTrunc k Q) r y p := by
  unfold f1DropProd
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hak : a ≤ k := by have := Finset.mem_range.mp ha; omega
  have hbk : b ≤ k := by have := Finset.mem_range.mp hb; omega
  have hP : f1Piece (s3DropTrunc k P) a = f1Piece P a := funext fun z => ite_eq_left hak
  have hQ : f1Piece (s3DropTrunc k Q) b = f1Piece Q b := funext fun z => ite_eq_left hbk
  rw [hP, hQ]

private theorem s3DropAdjoint_trunc (k r : ℕ) (hrk : r ≤ k) (P : F1DropSym) (y p : F1Coord) :
    f1DropAdjoint P r y p = f1DropAdjoint (s3DropTrunc k P) r y p := by
  unfold f1DropAdjoint
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := by have := Finset.mem_range.mp ha; omega
  have hP : f1Piece (s3DropTrunc k P) a = f1Piece P a := funext fun z => ite_eq_left hak
  rw [hP]

private theorem s3Formal_toDrop {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) :
    ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U ∧
      f1IsHomog (m - r) U (f1Piece (f1ToDrop m P) r) :=
  hP.2.2.2

private theorem s3Formal_of_le {m m' : ℤ} (hm : m ≤ m') {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) : f1ZIsFormalAnalytic m' U P := by
  refine ⟨hP.1, hP.2.1, fun d hd q hq => hP.2.2.1 d (by omega) q hq, fun r => ?_⟩
  by_cases hgt : m < m' - r
  · have hz : Set.EqOn (f1ZPiece P (m' - r)) (fun _ => 0) U :=
      fun q hq => hP.2.2.1 (m' - r) hgt q hq
    refine ⟨analyticOnNhd_const.congr hP.1 hz.symm, fun q hq c hc => ?_⟩
    rw [hz hq, hz (hP.2.1 q hq c hc), mul_zero]
  · have heq : m' - (r : ℤ) = m - ((m - (m' - r)).toNat : ℤ) := by omega
    rw [heq]
    exact hP.2.2.2 (m - (m' - r)).toNat

private theorem s3Formal_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hPQ : f1ZEqOn U P Q) : f1ZIsFormalAnalytic m U Q := by
  refine ⟨hP.1, hP.2.1, fun d hd q hq => (hPQ d q hq).symm.trans (hP.2.2.1 d hd q hq), fun r => ?_⟩
  have hEq : Set.EqOn (f1ZPiece P (m - r)) (f1ZPiece Q (m - r)) U := fun q hq => hPQ (m - r) q hq
  refine ⟨(hP.2.2.2 r).1.congr hP.1 hEq, fun q hq c hc => ?_⟩
  rw [← hEq (hP.2.1 q hq c hc), ← hEq hq]
  exact (hP.2.2.2 r).2 q hq c hc

private theorem s3Formal_mono {m : ℤ} {V U : Set F1PhasePt} (hVU : V ⊆ U) (hV : IsOpen V)
    (hVc : f1IsConic V) {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m V P :=
  ⟨hV, hVc, fun d hd q hq => hP.2.2.1 d hd q (hVU hq),
    fun r => ⟨(hP.2.2.2 r).1.mono hVU, fun q hq c hc => (hP.2.2.2 r).2 q (hVU hq) c hc⟩⟩

private theorem s3Formal_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic m U Q) :
    f1ZIsFormalAnalytic m U (f1ZAdd P Q) := by
  refine ⟨hP.1, hP.2.1, fun d hd q hq => ?_, fun r => ?_⟩
  · unfold f1ZAdd; rw [hP.2.2.1 d hd q hq, hQ.2.2.1 d hd q hq, add_zero]
  · refine ⟨s3AnaAdd (hP.2.2.2 r).1 (hQ.2.2.2 r).1, fun q hq c hc => ?_⟩
    change f1ZPiece P (m - r) (q.1, c • q.2) + f1ZPiece Q (m - r) (q.1, c • q.2) =
      c ^ (m - r) * (f1ZPiece P (m - r) q + f1ZPiece Q (m - r) q)
    rw [(hP.2.2.2 r).2 q hq c hc, (hQ.2.2.2 r).2 q hq c hc]; ring

private theorem s3Formal_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic m U Q) :
    f1ZIsFormalAnalytic m U (f1ZSub P Q) := by
  refine ⟨hP.1, hP.2.1, fun d hd q hq => ?_, fun r => ?_⟩
  · unfold f1ZSub; rw [hP.2.2.1 d hd q hq, hQ.2.2.1 d hd q hq, sub_zero]
  · refine ⟨s3AnaSub (hP.2.2.2 r).1 (hQ.2.2.2 r).1, fun q hq c hc => ?_⟩
    change f1ZPiece P (m - r) (q.1, c • q.2) - f1ZPiece Q (m - r) (q.1, c • q.2) =
      c ^ (m - r) * (f1ZPiece P (m - r) q - f1ZPiece Q (m - r) q)
    rw [(hP.2.2.2 r).2 q hq c hc, (hQ.2.2.2 r).2 q hq c hc]; ring

private theorem s3Formal_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) : f1ZIsFormalAnalytic m U (f1ZSmul c P) := by
  refine ⟨hP.1, hP.2.1, fun d hd q hq => ?_, fun r => ?_⟩
  · unfold f1ZSmul; rw [hP.2.2.1 d hd q hq, mul_zero]
  · refine ⟨s3AnaMul analyticOnNhd_const (hP.2.2.2 r).1, fun q hq a ha => ?_⟩
    change c * f1ZPiece P (m - r) (q.1, a • q.2) = a ^ (m - r) * (c * f1ZPiece P (m - r) q)
    rw [(hP.2.2.2 r).2 q hq a ha]; ring

private theorem s3Formal_zero (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic m U f1ZZero :=
  ⟨hU, hUc, fun _ _ _ _ => rfl, fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1ZPiece, f1ZZero]⟩⟩

private theorem s3Formal_one {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic 0 U f1ZOne := by
  refine ⟨hU, hUc, fun d hd q _ => by unfold f1ZOne f1OfDrop; exact ite_eq_right (by omega), fun r => ?_⟩
  cases r with
  | zero =>
    have hEq : f1ZPiece f1ZOne (0 - (0 : ℕ)) = fun _ => 1 := by
      ext z; simp [f1ZPiece, f1ZOne, f1OfDrop, f1DropOne]
    rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  | succ r =>
    have hEq : f1ZPiece f1ZOne (0 - ((r + 1 : ℕ) : ℤ)) = fun _ => 0 := by
      ext z
      have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hto : ((0 : ℤ) - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
      simp only [f1ZPiece, f1ZOne, f1OfDrop, ite_eq_left hle, hto, f1DropOne]; simp
    rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩

private theorem s3Formal_ofQ0 (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog m U f) :
    f1ZIsFormalAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  refine ⟨hU, hUc, fun d hd q _ => ite_eq_right (by omega), fun r => ?_⟩
  cases r with
  | zero =>
    have hEq : f1ZPiece (f1OfDrop m (f1DropQ0 f)) (m - (0 : ℕ)) = f := by
      ext z; simp [f1ZPiece, f1OfDrop, f1DropQ0]
    rw [hEq]; simpa using ⟨hf, hh⟩
  | succ r =>
    have hEq : f1ZPiece (f1OfDrop m (f1DropQ0 f)) (m - ((r + 1 : ℕ) : ℤ)) = fun _ => 0 := by
      ext z
      have hle : m - ((r + 1 : ℕ) : ℤ) ≤ m := by omega
      have hto : (m - (m - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
      simp only [f1ZPiece, f1OfDrop, ite_eq_left hle, hto, f1DropQ0]; simp
    rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩

private theorem s3ZProd_formalAnalytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZIsFormalAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨hP.1, hP.2.1, fun d hd q _ => ite_eq_right (by omega), fun r => ?_⟩
  have hPt := s3DropTrunc_isAnalytic r m hP.1 hP.2.1 (s3Formal_toDrop hP)
  have hQt := s3DropTrunc_isAnalytic r n hQ.1 hQ.2.1 (s3Formal_toDrop hQ)
  have hprod := (hF1.1 U m n m _ _ _ hPt hQt hPt).2.2.2
  have hEq : f1ZPiece (f1ZProd m n P Q) (m + n - r) =
      f1Piece (f1DropProd (s3DropTrunc r (f1ToDrop m P)) (s3DropTrunc r (f1ToDrop n Q))) r := by
    ext z
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    have hto : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
    simp only [f1ZPiece, f1ZProd, f1OfDrop, ite_eq_left hle, hto, f1Piece]
    exact s3DropProd_trunc r r (le_refl r) (f1ToDrop m P) (f1ToDrop n Q) z.1 z.2
  rw [hEq]
  exact hprod.2.2.1 r

private theorem s3ZAdjoint_formalAnalytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨hP.1, hP.2.1, fun d hd q _ => ite_eq_right (by omega), fun r => ?_⟩
  have hPt := s3DropTrunc_isAnalytic r m hP.1 hP.2.1 (s3Formal_toDrop hP)
  have hadj := (hF1.2.2.1 U m m _ _ hPt hPt).1
  have hEq : f1ZPiece (f1ZAdjoint m P) (m - r) =
      f1Piece (f1DropAdjoint (s3DropTrunc r (f1ToDrop m P))) r := by
    ext z
    have hle : m - (r : ℤ) ≤ m := by omega
    have hto : (m - (m - (r : ℤ))).toNat = r := by omega
    simp only [f1ZPiece, f1ZAdjoint, f1OfDrop, ite_eq_left hle, hto, f1Piece]
    exact s3DropAdjoint_trunc r r (le_refl r) (f1ToDrop m P) z.1 z.2
  rw [hEq]
  exact hadj.2.2.1 r

private theorem s3ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P₁ P₂ Q₁ Q₂ : F1ZSym} (hP : f1ZEqOn U P₁ P₂) (hQ : f1ZEqOn U Q₁ Q₂) :
    f1ZEqOn U (f1ZProd m n P₁ Q₁) (f1ZProd m n P₂ Q₂) := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only; simp only [Prod.mk.eta]
    have hPr : Set.EqOn (f1Piece (f1ToDrop m P₁) r) (f1Piece (f1ToDrop m P₂) r) U :=
      fun z hz => hP (m - r) z hz
    have hQs : Set.EqOn (f1Piece (f1ToDrop n Q₁) s) (f1Piece (f1ToDrop n Q₂) s) U :=
      fun z hz => hQ (n - s) z hz
    rw [s3IterP_congr _ hU hPr hq, s3IterY_congr _ hU hQs hq]
  · rfl

private theorem s3ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P₁ P₂ : F1ZSym} (hP : f1ZEqOn U P₁ P₂) :
    f1ZEqOn U (f1ZAdjoint m P₁) (f1ZAdjoint m P₂) := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  split_ifs
  · unfold f1DropAdjoint f1MultiSum
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only; simp only [Prod.mk.eta]
    have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P₁) r))
        (f1NegMom (f1Piece (f1ToDrop m P₂) r)) U := by
      intro z hz
      have hzm : (z.1, -z.2) ∈ U := by
        have := hUc z hz (-1) (by norm_num)
        simpa using this
      exact hP (m - r) (z.1, -z.2) hzm
    rw [s3IterP_congr _ hU (s3IterY_congr _ hU hneg) hq]
  · rfl

private theorem s3ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ 0 + m
  · rw [ite_eq_left hd]
    set k := (0 + m - d).toNat
    have hdm : d = m - k := by omega
    have hPt := s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by
      ext r y p; cases r with
      | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      | succ r =>
        have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        simp only [f1ToDrop, f1ZOne, f1OfDrop, ite_eq_left hle, hto, f1DropOne]
    have h1t : s3DropTrunc k f1DropOne = f1DropOne := by
      ext r y p; unfold s3DropTrunc f1DropOne
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0]
    rw [h1, s3DropProd_trunc k k (le_refl k), h1t, (hF1.1 U m m m _ _ _ hPt hPt hPt).1 k q hq]
    unfold s3DropTrunc f1ToDrop
    rw [ite_eq_left (le_refl k), ← hdm]
  · rw [ite_eq_right hd]
    exact (hP.2.2.1 d (by omega) q hq).symm

private theorem s3ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + 0
  · rw [ite_eq_left hd]
    set k := (m + 0 - d).toNat
    have hdm : d = m - k := by omega
    have hPt := s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by
      ext r y p; cases r with
      | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      | succ r =>
        have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        simp only [f1ToDrop, f1ZOne, f1OfDrop, ite_eq_left hle, hto, f1DropOne]
    have h1t : s3DropTrunc k f1DropOne = f1DropOne := by
      ext r y p; unfold s3DropTrunc f1DropOne
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0]
    rw [h1, s3DropProd_trunc k k (le_refl k), h1t, (hF1.1 U m m m _ _ _ hPt hPt hPt).2.1 k q hq]
    unfold s3DropTrunc f1ToDrop
    rw [ite_eq_left (le_refl k), ← hdm]
  · rw [ite_eq_right hd]
    exact (hP.2.2.1 d (by omega) q hq).symm

private theorem s3DropProd_def (A B : F1DropSym) (k : ℕ) (y p : F1Coord) :
    f1DropProd A B k y p =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece A r) (y, p) * f1IterY α (f1Piece B s) (y, p) := rfl

private theorem s3DropAdjoint_def (A : F1DropSym) (k : ℕ) (y p : F1Coord) :
    f1DropAdjoint A k y p =
      ∑ r ∈ Finset.range (k + 1),
        f1MultiSum (k - r) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (f1Piece A r))) (y, p) := rfl

private theorem s3ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q)
    (hR : f1ZIsFormalAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  change (if d ≤ m + n + l then
      f1DropProd (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))))
        (f1ToDrop l R) (m + n + l - d).toNat q.1 q.2 else 0) =
    (if d ≤ m + (n + l) then
      f1DropProd (f1ToDrop m P)
        (f1ToDrop (n + l) (f1OfDrop (n + l) (f1DropProd (f1ToDrop n Q) (f1ToDrop l R))))
        (m + (n + l) - d).toNat q.1 q.2 else 0)
  by_cases hd : d ≤ m + n + l
  · have hd' : d ≤ m + (n + l) := by omega
    rw [ite_eq_left hd, ite_eq_left hd']
    set k := (m + n + l - d).toNat
    have hk' : (m + (n + l) - d).toNat = k := by omega
    rw [hk']
    have hPt := s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have hQt := s3DropTrunc_isAnalytic k n hQ.1 hQ.2.1 (s3Formal_toDrop hQ)
    have hRt := s3DropTrunc_isAnalytic k l hR.1 hR.2.1 (s3Formal_toDrop hR)
    have hPQ : ∀ r ≤ k,
        f1Piece (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q)))) r =
        f1Piece (f1DropProd (s3DropTrunc k (f1ToDrop m P)) (s3DropTrunc k (f1ToDrop n Q))) r := by
      intro r hr; ext z
      have hle : m + n - (r : ℤ) ≤ m + n := by omega
      have hto : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
      simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
      exact s3DropProd_trunc k r hr (f1ToDrop m P) (f1ToDrop n Q) z.1 z.2
    have hQR : ∀ r ≤ k,
        f1Piece (f1ToDrop (n + l) (f1OfDrop (n + l) (f1DropProd (f1ToDrop n Q) (f1ToDrop l R)))) r =
        f1Piece (f1DropProd (s3DropTrunc k (f1ToDrop n Q)) (s3DropTrunc k (f1ToDrop l R))) r := by
      intro r hr; ext z
      have hle : n + l - (r : ℤ) ≤ n + l := by omega
      have hto : (n + l - (n + l - (r : ℤ))).toNat = r := by omega
      simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
      exact s3DropProd_trunc k r hr (f1ToDrop n Q) (f1ToDrop l R) z.1 z.2
    have hL : f1DropProd
        (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))))
        (f1ToDrop l R) k q.1 q.2 =
        f1DropProd (f1DropProd (s3DropTrunc k (f1ToDrop m P)) (s3DropTrunc k (f1ToDrop n Q)))
          (s3DropTrunc k (f1ToDrop l R)) k q.1 q.2 := by
      rw [s3DropProd_def, s3DropProd_def]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hsk : s ≤ k := by have := Finset.mem_range.mp hs; omega
      have hRs : f1Piece (s3DropTrunc k (f1ToDrop l R)) s = f1Piece (f1ToDrop l R) s :=
        funext fun z => ite_eq_left hsk
      rw [hPQ r hrk, hRs]
    have hR' : f1DropProd (f1ToDrop m P)
        (f1ToDrop (n + l) (f1OfDrop (n + l) (f1DropProd (f1ToDrop n Q) (f1ToDrop l R)))) k q.1 q.2 =
        f1DropProd (s3DropTrunc k (f1ToDrop m P))
          (f1DropProd (s3DropTrunc k (f1ToDrop n Q)) (s3DropTrunc k (f1ToDrop l R))) k q.1 q.2 := by
      rw [s3DropProd_def, s3DropProd_def]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hsk : s ≤ k := by have := Finset.mem_range.mp hs; omega
      have hPr : f1Piece (s3DropTrunc k (f1ToDrop m P)) r = f1Piece (f1ToDrop m P) r :=
        funext fun z => ite_eq_left hrk
      rw [hQR s hsk, hPr]
    rw [hL, hR']
    exact (hF1.1 U m n l _ _ _ hPt hQt hRt).2.2.1 k q hq
  · have hd' : ¬ d ≤ m + (n + l) := by omega
    rw [ite_eq_right hd, ite_eq_right hd']

private theorem s3ZProd_order_indep (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m m' n n' : ℤ} (hm : m ≤ m') (hn : n ≤ n')
    {P Q : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZEqOn U (f1ZProd m' n' P Q) (f1ZProd m n P Q) := by
  intro d q hq
  by_cases hd : d ≤ m' + n'
  · set k := (m' + n' - d).toNat
    let P_tr : F1ZSym := f1OfDrop m (s3DropTrunc k (f1ToDrop m P))
    let Q_tr : F1ZSym := f1OfDrop n (s3DropTrunc k (f1ToDrop n Q))
    have hPa : f1ZIsAnalytic m U P_tr := by
      refine ⟨fun e he _ _ => ite_eq_right (by omega), ?_⟩
      have hEq : f1ToDrop m P_tr = s3DropTrunc k (f1ToDrop m P) := by
        ext r y p
        have hle : m - (r : ℤ) ≤ m := by omega
        have hto : (m - (m - (r : ℤ))).toNat = r := by omega
        simp only [f1ToDrop, P_tr, f1OfDrop, ite_eq_left hle, hto]
      rw [hEq]; exact s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have hQa : f1ZIsAnalytic n U Q_tr := by
      refine ⟨fun e he _ _ => ite_eq_right (by omega), ?_⟩
      have hEq : f1ToDrop n Q_tr = s3DropTrunc k (f1ToDrop n Q) := by
        ext r y p
        have hle : n - (r : ℤ) ≤ n := by omega
        have hto : (n - (n - (r : ℤ))).toNat = r := by omega
        simp only [f1ToDrop, Q_tr, f1OfDrop, ite_eq_left hle, hto]
      rw [hEq]; exact s3DropTrunc_isAnalytic k n hQ.1 hQ.2.1 (s3Formal_toDrop hQ)
    have hPeq : ∀ e : ℤ, m' - k ≤ e → ∀ z ∈ U, P_tr e z.1 z.2 = P e z.1 z.2 := by
      intro e he z hz
      by_cases hem : e ≤ m
      · have hle : (m - e).toNat ≤ k := by omega
        have hsub : m - ((m - e).toNat : ℤ) = e := by omega
        simp only [P_tr, f1OfDrop, ite_eq_left hem, s3DropTrunc, ite_eq_left hle, f1ToDrop, hsub]
      · rw [show P_tr e z.1 z.2 = 0 from ite_eq_right hem, hP.2.2.1 e (by omega) z hz]
    have hQeq : ∀ e : ℤ, n' - k ≤ e → ∀ z ∈ U, Q_tr e z.1 z.2 = Q e z.1 z.2 := by
      intro e he z hz
      by_cases hen : e ≤ n
      · have hle : (n - e).toNat ≤ k := by omega
        have hsub : n - ((n - e).toNat : ℤ) = e := by omega
        simp only [Q_tr, f1OfDrop, ite_eq_left hen, s3DropTrunc, ite_eq_left hle, f1ToDrop, hsub]
      · rw [show Q_tr e z.1 z.2 = 0 from ite_eq_right hen, hQ.2.2.1 e (by omega) z hz]
    have hL : f1ZProd m' n' P Q d q.1 q.2 = f1ZProd m' n' P_tr Q_tr d q.1 q.2 := by
      unfold f1ZProd f1OfDrop
      rw [ite_eq_left hd, ite_eq_left hd]
      unfold f1DropProd f1MultiSum
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
        Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hsk : s ≤ k := by have := Finset.mem_range.mp hs; omega
      dsimp only; simp only [Prod.mk.eta]
      have hPr : Set.EqOn (f1Piece (f1ToDrop m' P) r) (f1Piece (f1ToDrop m' P_tr) r) U :=
        fun z hz => (hPeq (m' - r) (by omega) z hz).symm
      have hQs : Set.EqOn (f1Piece (f1ToDrop n' Q) s) (f1Piece (f1ToDrop n' Q_tr) s) U :=
        fun z hz => (hQeq (n' - s) (by omega) z hz).symm
      rw [s3IterP_congr _ hP.1 hPr hq, s3IterY_congr _ hP.1 hQs hq]
    have hR : f1ZProd m n P Q d q.1 q.2 = f1ZProd m n P_tr Q_tr d q.1 q.2 := by
      unfold f1ZProd f1OfDrop
      split_ifs with hd0
      · unfold f1DropProd f1MultiSum
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        have hr0 : r ≤ (m + n - d).toNat := by have := Finset.mem_range.mp hr; omega
        have hs0 : s ≤ (m + n - d).toNat := by have := Finset.mem_range.mp hs; omega
        dsimp only; simp only [Prod.mk.eta]
        have hPr : Set.EqOn (f1Piece (f1ToDrop m P) r) (f1Piece (f1ToDrop m P_tr) r) U :=
          fun z hz => (hPeq (m - r) (by omega) z hz).symm
        have hQs : Set.EqOn (f1Piece (f1ToDrop n Q) s) (f1Piece (f1ToDrop n Q_tr) s) U :=
          fun z hz => (hQeq (n - s) (by omega) z hz).symm
        rw [s3IterP_congr _ hP.1 hPr hq, s3IterY_congr _ hP.1 hQs hq]
      · rfl
    rw [hL, hR]
    exact (hF1.2.1 U m m' n n' P_tr Q_tr hm hn hPa hQa).1 d q hq
  · have hd0 : ¬ d ≤ m + n := by omega
    unfold f1ZProd f1OfDrop
    rw [ite_eq_right hd, ite_eq_right hd0]

private theorem s3ZAdjoint_order_indep (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m' P) (f1ZAdjoint m P) := by
  intro d q hq
  by_cases hd : d ≤ m'
  · set k := (m' - d).toNat
    let P_tr : F1ZSym := f1OfDrop m (s3DropTrunc k (f1ToDrop m P))
    have hPa : f1ZIsAnalytic m U P_tr := by
      refine ⟨fun e he _ _ => ite_eq_right (by omega), ?_⟩
      have hEq : f1ToDrop m P_tr = s3DropTrunc k (f1ToDrop m P) := by
        ext r y p
        have hle : m - (r : ℤ) ≤ m := by omega
        have hto : (m - (m - (r : ℤ))).toNat = r := by omega
        simp only [f1ToDrop, P_tr, f1OfDrop, ite_eq_left hle, hto]
      rw [hEq]; exact s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have hPeq : ∀ e : ℤ, m' - k ≤ e → ∀ z ∈ U, P_tr e z.1 z.2 = P e z.1 z.2 := by
      intro e he z hz
      by_cases hem : e ≤ m
      · have hle : (m - e).toNat ≤ k := by omega
        have hsub : m - ((m - e).toNat : ℤ) = e := by omega
        simp only [P_tr, f1OfDrop, ite_eq_left hem, s3DropTrunc, ite_eq_left hle, f1ToDrop, hsub]
      · rw [show P_tr e z.1 z.2 = 0 from ite_eq_right hem, hP.2.2.1 e (by omega) z hz]
    have hL : f1ZAdjoint m' P d q.1 q.2 = f1ZAdjoint m' P_tr d q.1 q.2 := by
      unfold f1ZAdjoint f1OfDrop
      rw [ite_eq_left hd, ite_eq_left hd]
      unfold f1DropAdjoint f1MultiSum
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun a0 _ =>
        Finset.sum_congr rfl fun a1 _ => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      dsimp only; simp only [Prod.mk.eta]
      have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m' P) r))
          (f1NegMom (f1Piece (f1ToDrop m' P_tr) r)) U := fun z hz => by
        have hzm : (z.1, -z.2) ∈ U := by simpa using hP.2.1 z hz (-1) (by norm_num)
        exact (hPeq (m' - r) (by omega) (z.1, -z.2) hzm).symm
      rw [s3IterP_congr _ hP.1 (s3IterY_congr _ hP.1 hneg) hq]
    have hR : f1ZAdjoint m P d q.1 q.2 = f1ZAdjoint m P_tr d q.1 q.2 := by
      unfold f1ZAdjoint f1OfDrop
      split_ifs with hd0
      · unfold f1DropAdjoint f1MultiSum
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun a0 _ =>
          Finset.sum_congr rfl fun a1 _ => ?_
        have hr0 : r ≤ (m - d).toNat := by have := Finset.mem_range.mp hr; omega
        dsimp only; simp only [Prod.mk.eta]
        have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P) r))
            (f1NegMom (f1Piece (f1ToDrop m P_tr) r)) U := fun z hz => by
          have hzm : (z.1, -z.2) ∈ U := by simpa using hP.2.1 z hz (-1) (by norm_num)
          exact (hPeq (m - r) (by omega) (z.1, -z.2) hzm).symm
        rw [s3IterP_congr _ hP.1 (s3IterY_congr _ hP.1 hneg) hq]
      · rfl
    rw [hL, hR]
    exact (hF1.2.1 U m m' m m' P_tr P_tr hm hm hPa hPa).2.1 d q hq
  · have hd0 : ¬ d ≤ m := by omega
    unfold f1ZAdjoint f1OfDrop
    rw [ite_eq_right hd, ite_eq_right hd0]

private theorem s3ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by
      ext r y p; cases r with
      | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      | succ r =>
        have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        simp only [f1ToDrop, f1ZOne, f1OfDrop, ite_eq_left hle, hto, f1DropOne]
    have h1a : f1DropIsAnalytic 0 U f1DropOne := by
      have h0 := s3DropTrunc_isAnalytic 0 0 hU hUc (s3Formal_toDrop (s3Formal_one hU hUc))
      have hEq : s3DropTrunc 0 (f1ToDrop 0 f1ZOne) = f1DropOne := by
        rw [h1]; ext r y p; cases r <;> simp [s3DropTrunc, f1DropOne]
      rwa [hEq] at h0
    rw [h1, (hF1.2.2.1 U 0 0 f1DropOne f1DropOne h1a h1a).2.1 _ q hq]
    unfold f1ZOne f1OfDrop; rw [ite_eq_left hd]
  · unfold f1ZOne f1OfDrop; rw [ite_eq_right hd]

private theorem s3ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  change (if d ≤ m then
      f1DropAdjoint (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P)))) (m - d).toNat q.1 q.2 else 0) = P d q.1 q.2
  by_cases hd : d ≤ m
  · rw [ite_eq_left hd]
    set k := (m - d).toNat
    have hdm : d = m - k := by omega
    have hPt := s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have hinner : ∀ r ≤ k,
        f1Piece (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P)))) r =
        f1Piece (f1DropAdjoint (s3DropTrunc k (f1ToDrop m P))) r := by
      intro r hr; ext z
      have hle : m - (r : ℤ) ≤ m := by omega
      have hto : (m - (m - (r : ℤ))).toNat = r := by omega
      simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
      exact s3DropAdjoint_trunc k r hr (f1ToDrop m P) z.1 z.2
    have hrew : f1DropAdjoint (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P)))) k q.1 q.2 =
        f1DropAdjoint (f1DropAdjoint (s3DropTrunc k (f1ToDrop m P))) k q.1 q.2 := by
      rw [s3DropAdjoint_def, s3DropAdjoint_def]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      rw [hinner r hrk]
    rw [hrew, (hF1.2.2.1 U m m _ _ hPt hPt).2.2.1 k q hq]
    unfold s3DropTrunc f1ToDrop
    rw [ite_eq_left (le_refl k), ← hdm]
  · rw [ite_eq_right hd]
    exact (hP.2.2.1 d (by omega) q hq).symm

private theorem s3ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  change (if d ≤ m + n then
      f1DropAdjoint (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))))
        (m + n - d).toNat q.1 q.2 else 0) =
    (if d ≤ n + m then
      f1DropProd (f1ToDrop n (f1OfDrop n (f1DropAdjoint (f1ToDrop n Q))))
        (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P))))
        (n + m - d).toNat q.1 q.2 else 0)
  by_cases hd : d ≤ m + n
  · have hd' : d ≤ n + m := by omega
    rw [ite_eq_left hd, ite_eq_left hd']
    set k := (m + n - d).toNat
    have hk' : (n + m - d).toNat = k := by omega
    rw [hk']
    have hPt := s3DropTrunc_isAnalytic k m hP.1 hP.2.1 (s3Formal_toDrop hP)
    have hQt := s3DropTrunc_isAnalytic k n hQ.1 hQ.2.1 (s3Formal_toDrop hQ)
    have hL : f1DropAdjoint (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q)))) k q.1 q.2 =
        f1DropAdjoint (f1DropProd (s3DropTrunc k (f1ToDrop m P)) (s3DropTrunc k (f1ToDrop n Q))) k q.1 q.2 := by
      rw [s3DropAdjoint_def, s3DropAdjoint_def]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hEq : f1Piece (f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q)))) r =
          f1Piece (f1DropProd (s3DropTrunc k (f1ToDrop m P)) (s3DropTrunc k (f1ToDrop n Q))) r := by
        ext z
        have hle : m + n - (r : ℤ) ≤ m + n := by omega
        have hto : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
        simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
        exact s3DropProd_trunc k r hrk (f1ToDrop m P) (f1ToDrop n Q) z.1 z.2
      rw [hEq]
    have hR : f1DropProd (f1ToDrop n (f1OfDrop n (f1DropAdjoint (f1ToDrop n Q))))
        (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P)))) k q.1 q.2 =
        f1DropProd (f1DropAdjoint (s3DropTrunc k (f1ToDrop n Q)))
          (f1DropAdjoint (s3DropTrunc k (f1ToDrop m P))) k q.1 q.2 := by
      rw [s3DropProd_def, s3DropProd_def]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hsk : s ≤ k := by have := Finset.mem_range.mp hs; omega
      have hEqQ : f1Piece (f1ToDrop n (f1OfDrop n (f1DropAdjoint (f1ToDrop n Q)))) r =
          f1Piece (f1DropAdjoint (s3DropTrunc k (f1ToDrop n Q))) r := by
        ext z
        have hle : n - (r : ℤ) ≤ n := by omega
        have hto : (n - (n - (r : ℤ))).toNat = r := by omega
        simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
        exact s3DropAdjoint_trunc k r hrk (f1ToDrop n Q) z.1 z.2
      have hEqP : f1Piece (f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P)))) s =
          f1Piece (f1DropAdjoint (s3DropTrunc k (f1ToDrop m P))) s := by
        ext z
        have hle : m - (s : ℤ) ≤ m := by omega
        have hto : (m - (m - (s : ℤ))).toNat = s := by omega
        simp only [f1Piece, f1ToDrop, f1OfDrop, ite_eq_left hle, hto]
        exact s3DropAdjoint_trunc k s hsk (f1ToDrop m P) z.1 z.2
      rw [hEqQ, hEqP]
    rw [hL, hR]
    exact (hF1.2.2.1 U m n _ _ hPt hQt).2.2.2.1 k q hq
  · have hd' : ¬ d ≤ n + m := by omega
    rw [ite_eq_right hd, ite_eq_right hd']

private theorem s3ZAdjoint_principal {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) {q : F1PhasePt} (hq : q ∈ U) :
    f1Principal m (f1ZAdjoint m P) q = (-1 : ℂ) ^ m * f1Principal m P q := by
  have h0 : f1Principal m (f1ZAdjoint m P) q = P m q.1 (-q.2) := by
    unfold f1Principal f1ZAdjoint f1OfDrop f1DropAdjoint f1MultiSum
    simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]
  rw [h0]
  have hh := (hP.2.2.2 0).2 q hq (-1) (by norm_num)
  have hneg : (q.1, (-1 : ℂ) • q.2) = (q.1, -q.2) := by simp
  rw [hneg] at hh
  simpa [f1ZPiece, f1Principal] using hh

private theorem s3IterY_add (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (f1IterY α (fun z => f z + g z)) (fun z => f1IterY α f z + f1IterY α g z) U := by
  have hdy : ∀ (i : Fin 3) {u v : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (f1DY i (fun z => u z + v z)) (fun z => f1DY i u z + f1DY i v z) U := by
    intro i u v hu hv z hz
    change fderiv ℂ (fun w => u w + v w) z (s3DirY i) = _
    rw [((hu z hz).differentiableAt.hasFDerivAt.fun_add (hv z hz).differentiableAt.hasFDerivAt).fderiv]
    rfl
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u v : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn ((f1DY i)^[n] (fun z => u z + v z)) (fun z => (f1DY i)^[n] u z + (f1DY i)^[n] v z) U := by
    intro i n; induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ihn =>
      intro u v hu hv z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu' : AnalyticOnNhd ℂ ((f1DY i)^[n] u) U := by
        clear ihn hv; induction n with
        | zero => exact hu
        | succ k ihk => rw [Function.iterate_succ']; exact s3DY_analyticOnNhd i ihk
      have hv' : AnalyticOnNhd ℂ ((f1DY i)^[n] v) U := by
        clear ihn hu'; induction n with
        | zero => exact hv
        | succ k ihk => rw [Function.iterate_succ']; exact s3DY_analyticOnNhd i ihk
      exact (s3DY_congr i hU (ihn hu hv) hz).trans (hdy i hu' hv' hz)
  have hf0 : AnalyticOnNhd ℂ ((f1DY 0)^[α 0] f) U := s3IterY_analyticOnNhd ![α 0, 0, 0] hf
  have hg0 : AnalyticOnNhd ℂ ((f1DY 0)^[α 0] g) U := s3IterY_analyticOnNhd ![α 0, 0, 0] hg
  have hf1 : AnalyticOnNhd ℂ ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) U := s3IterY_analyticOnNhd ![α 0, α 1, 0] hf
  have hg1 : AnalyticOnNhd ℂ ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] g)) U := s3IterY_analyticOnNhd ![α 0, α 1, 0] hg
  intro z hz
  unfold f1IterY
  have hstep0 : Set.EqOn ((f1DY 0)^[α 0] (fun w => f w + g w))
      (fun w => (f1DY 0)^[α 0] f w + (f1DY 0)^[α 0] g w) U := h1 0 (α 0) hf hg
  have hstep1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (fun w => f w + g w)))
      (fun w => (f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w + (f1DY 1)^[α 1] ((f1DY 0)^[α 0] g) w) U :=
    (s3IterY_congr ![0, α 1, 0] hU hstep0).trans (h1 1 (α 1) hf0 hg0)
  exact ((s3IterY_congr ![0, 0, α 2] hU hstep1).trans (h1 2 (α 2) hf1 hg1)) hz

private theorem s3IterP_add (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (f1IterP α (fun z => f z + g z)) (fun z => f1IterP α f z + f1IterP α g z) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u v : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn ((f1DP i)^[n] (fun z => u z + v z)) (fun z => (f1DP i)^[n] u z + (f1DP i)^[n] v z) U := by
    intro i n; induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ihn =>
      intro u v hu hv z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu' : AnalyticOnNhd ℂ ((f1DP i)^[n] u) U := by
        clear ihn hv; induction n with
        | zero => exact hu
        | succ k ihk => rw [Function.iterate_succ']; exact s3DP_analyticOnNhd i ihk
      have hv' : AnalyticOnNhd ℂ ((f1DP i)^[n] v) U := by
        clear ihn hu'; induction n with
        | zero => exact hv
        | succ k ihk => rw [Function.iterate_succ']; exact s3DP_analyticOnNhd i ihk
      exact (s3DP_congr i hU (ihn hu hv) hz).trans (s3DP_add i hu' hv' hz)
  have hf0 : AnalyticOnNhd ℂ ((f1DP 0)^[α 0] f) U := s3IterP_analyticOnNhd ![α 0, 0, 0] hf
  have hg0 : AnalyticOnNhd ℂ ((f1DP 0)^[α 0] g) U := s3IterP_analyticOnNhd ![α 0, 0, 0] hg
  have hf1 : AnalyticOnNhd ℂ ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) U := s3IterP_analyticOnNhd ![α 0, α 1, 0] hf
  have hg1 : AnalyticOnNhd ℂ ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] g)) U := s3IterP_analyticOnNhd ![α 0, α 1, 0] hg
  intro z hz
  unfold f1IterP
  have hstep0 : Set.EqOn ((f1DP 0)^[α 0] (fun w => f w + g w))
      (fun w => (f1DP 0)^[α 0] f w + (f1DP 0)^[α 0] g w) U := h1 0 (α 0) hf hg
  have hstep1 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (fun w => f w + g w)))
      (fun w => (f1DP 1)^[α 1] ((f1DP 0)^[α 0] f) w + (f1DP 1)^[α 1] ((f1DP 0)^[α 0] g) w) U :=
    (s3IterP_congr ![0, α 1, 0] hU hstep0).trans (h1 1 (α 1) hf0 hg0)
  exact ((s3IterP_congr ![0, 0, α 2] hU hstep1).trans (h1 2 (α 2) hf1 hg1)) hz

private theorem s3IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY α (fun z => c * f z)) (fun z => c * f1IterY α f z) U := by
  have hdy : ∀ (i : Fin 3) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      Set.EqOn (f1DY i (fun z => c * u z)) (fun z => c * f1DY i u z) U := by
    intro i u hu z hz
    change fderiv ℂ (fun w => c * u w) z (s3DirY i) = _
    rw [((hu z hz).differentiableAt.hasFDerivAt.const_mul c).fderiv]
    rfl
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      Set.EqOn ((f1DY i)^[n] (fun z => c * u z)) (fun z => c * (f1DY i)^[n] u z) U := by
    intro i n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ihn =>
      intro u hu z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu' : AnalyticOnNhd ℂ ((f1DY i)^[n] u) U := by
        clear ihn; induction n with
        | zero => exact hu
        | succ k ihk => rw [Function.iterate_succ']; exact s3DY_analyticOnNhd i ihk
      exact (s3DY_congr i hU (ihn hu) hz).trans (hdy i hu' hz)
  have hf0 : AnalyticOnNhd ℂ ((f1DY 0)^[α 0] f) U := s3IterY_analyticOnNhd ![α 0, 0, 0] hf
  have hf1 : AnalyticOnNhd ℂ ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) U := s3IterY_analyticOnNhd ![α 0, α 1, 0] hf
  intro z hz
  unfold f1IterY
  have h0 := h1 0 (α 0) hf
  have h1' := (s3IterY_congr ![0, α 1, 0] hU h0).trans (h1 1 (α 1) hf0)
  exact ((s3IterY_congr ![0, 0, α 2] hU h1').trans (h1 2 (α 2) hf1)) hz

private theorem s3IterP_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterP α (fun z => c * f z)) (fun z => c * f1IterP α f z) U := by
  have h1 : ∀ (i : Fin 3) (n : ℕ) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      Set.EqOn ((f1DP i)^[n] (fun z => c * u z)) (fun z => c * (f1DP i)^[n] u z) U := by
    intro i n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ihn =>
      intro u hu z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu' : AnalyticOnNhd ℂ ((f1DP i)^[n] u) U := by
        clear ihn; induction n with
        | zero => exact hu
        | succ k ihk => rw [Function.iterate_succ']; exact s3DP_analyticOnNhd i ihk
      exact (s3DP_congr i hU (ihn hu) hz).trans (s3DP_smul i c hu' hz)
  have hf0 : AnalyticOnNhd ℂ ((f1DP 0)^[α 0] f) U := s3IterP_analyticOnNhd ![α 0, 0, 0] hf
  have hf1 : AnalyticOnNhd ℂ ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) U := s3IterP_analyticOnNhd ![α 0, α 1, 0] hf
  intro z hz
  unfold f1IterP
  have h0 := h1 0 (α 0) hf
  have h1' := (s3IterP_congr ![0, α 1, 0] hU h0).trans (h1 1 (α 1) hf0)
  exact ((s3IterP_congr ![0, 0, α 2] hU h1').trans (h1 2 (α 2) hf1)) hz

private theorem s3ZProd_add_left {U : Set F1PhasePt} {m n : ℤ} {P₁ P₂ Q : F1ZSym}
    (hP₁ : f1ZIsFormalAnalytic m U P₁) (hP₂ : f1ZIsFormalAnalytic m U P₂) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P₁ P₂) Q) (f1ZAdd (f1ZProd m n P₁ Q) (f1ZProd m n P₂ Q)) := by
  intro d q hq
  change f1ZProd m n (f1ZAdd P₁ P₂) Q d q.1 q.2 = f1ZProd m n P₁ Q d q.1 q.2 + f1ZProd m n P₂ Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Prod.mk.eta]
    have hP : f1Piece (f1ToDrop m (f1ZAdd P₁ P₂)) r =
        fun z => f1Piece (f1ToDrop m P₁) r z + f1Piece (f1ToDrop m P₂) r z := rfl
    have h1a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P₁) r) U := (hP₁.2.2.2 r).1
    have h2a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P₂) r) U := (hP₂.2.2.2 r).1
    rw [hP, s3IterP_add _ hP₁.1 h1a h2a hq]
    ring
  · ring

private theorem s3ZProd_add_right {U : Set F1PhasePt} {m n : ℤ} {P Q₁ Q₂ : F1ZSym}
    (hQ₁ : f1ZIsFormalAnalytic n U Q₁) (hQ₂ : f1ZIsFormalAnalytic n U Q₂) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q₁ Q₂)) (f1ZAdd (f1ZProd m n P Q₁) (f1ZProd m n P Q₂)) := by
  intro d q hq
  change f1ZProd m n P (f1ZAdd Q₁ Q₂) d q.1 q.2 = f1ZProd m n P Q₁ d q.1 q.2 + f1ZProd m n P Q₂ d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Prod.mk.eta]
    have hQ : f1Piece (f1ToDrop n (f1ZAdd Q₁ Q₂)) s =
        fun z => f1Piece (f1ToDrop n Q₁) s z + f1Piece (f1ToDrop n Q₂) s z := rfl
    have h1a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q₁) s) U := (hQ₁.2.2.2 s).1
    have h2a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q₂) s) U := (hQ₂.2.2.2 s).1
    rw [hQ, s3IterY_add _ hQ₁.1 h1a h2a hq]
    ring
  · ring

private theorem s3ZProd_smul_left {U : Set F1PhasePt} {m n : ℤ} (c : ℂ) {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  change f1ZProd m n (f1ZSmul c P) Q d q.1 q.2 = c * f1ZProd m n P Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Prod.mk.eta]
    have hP' : f1Piece (f1ToDrop m (f1ZSmul c P)) r = fun z => c * f1Piece (f1ToDrop m P) r z := rfl
    have h1a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U := (hP.2.2.2 r).1
    rw [hP', s3IterP_smul _ c hP.1 h1a hq]
    ring
  · ring

private theorem s3ZProd_smul_right {U : Set F1PhasePt} {m n : ℤ} (c : ℂ) {P Q : F1ZSym}
    (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  change f1ZProd m n P (f1ZSmul c Q) d q.1 q.2 = c * f1ZProd m n P Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Prod.mk.eta]
    have hQ' : f1Piece (f1ToDrop n (f1ZSmul c Q)) s = fun z => c * f1Piece (f1ToDrop n Q) s z := rfl
    have h1a : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) U := (hQ.2.2.2 s).1
    rw [hQ', s3IterY_smul _ c hQ.1 h1a hq]
    ring
  · ring

private theorem s3ZProd_sub_left {U : Set F1PhasePt} {m n : ℤ} {P₁ P₂ Q : F1ZSym}
    (hP₁ : f1ZIsFormalAnalytic m U P₁) (hP₂ : f1ZIsFormalAnalytic m U P₂) :
    f1ZEqOn U (f1ZProd m n (f1ZSub P₁ P₂) Q) (f1ZSub (f1ZProd m n P₁ Q) (f1ZProd m n P₂ Q)) := by
  have hsub : f1ZSub P₁ P₂ = f1ZAdd P₁ (f1ZSmul (-1) P₂) := by
    ext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul]; ring
  intro d q hq
  rw [hsub, s3ZProd_add_left hP₁ (s3Formal_smul (-1) hP₂) d q hq]
  unfold f1ZAdd f1ZSub
  rw [s3ZProd_smul_left (-1) hP₂ d q hq]
  unfold f1ZSmul; ring

private theorem s3ZProd_sub_right {U : Set F1PhasePt} {m n : ℤ} {P Q₁ Q₂ : F1ZSym}
    (hQ₁ : f1ZIsFormalAnalytic n U Q₁) (hQ₂ : f1ZIsFormalAnalytic n U Q₂) :
    f1ZEqOn U (f1ZProd m n P (f1ZSub Q₁ Q₂)) (f1ZSub (f1ZProd m n P Q₁) (f1ZProd m n P Q₂)) := by
  have hsub : f1ZSub Q₁ Q₂ = f1ZAdd Q₁ (f1ZSmul (-1) Q₂) := by
    ext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul]; ring
  intro d q hq
  rw [hsub, s3ZProd_add_right hQ₁ (s3Formal_smul (-1) hQ₂) d q hq]
  unfold f1ZAdd f1ZSub
  rw [s3ZProd_smul_right (-1) hQ₂ d q hq]
  unfold f1ZSmul; ring

private theorem s3NegMom_analytic {U : Set F1PhasePt} (hUc : f1IsConic U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1NegMom f) U := by
  let L : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
  intro q hq
  have hqm : (q.1, -q.2) ∈ U := by simpa using hUc q hq (-1) (by norm_num)
  have hcomp : AnalyticAt ℂ (f ∘ L) q := (hf (L q) hqm).comp (L.analyticAt q)
  exact hcomp

private theorem s3ZAdjoint_sub {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic m U Q) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSub P Q)) (f1ZSub (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  intro d q hq
  change f1ZAdjoint m (f1ZSub P Q) d q.1 q.2 = f1ZAdjoint m P d q.1 q.2 - f1ZAdjoint m Q d q.1 q.2
  unfold f1ZAdjoint f1OfDrop
  split_ifs
  · unfold f1DropAdjoint f1MultiSum
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    simp only [Prod.mk.eta]
    have hPn : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U :=
      s3NegMom_analytic hP.2.1 (hP.2.2.2 r).1
    have hQn : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m Q) r)) U :=
      s3NegMom_analytic hQ.2.1 (hQ.2.2.2 r).1
    have hsub : f1NegMom (f1Piece (f1ToDrop m (f1ZSub P Q)) r) =
        fun z => f1NegMom (f1Piece (f1ToDrop m P) r) z +
          (-1 : ℂ) * f1NegMom (f1Piece (f1ToDrop m Q) r) z := by
      ext z; simp [f1NegMom, f1Piece, f1ToDrop, f1ZSub]; ring
    rw [hsub]
    have hY : Set.EqOn
        (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1]
          (fun z => f1NegMom (f1Piece (f1ToDrop m P) r) z +
            (-1 : ℂ) * f1NegMom (f1Piece (f1ToDrop m Q) r) z))
        (fun z => f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop m P) r)) z +
          (-1 : ℂ) * f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop m Q) r)) z) U := fun z hz => by
      rw [s3IterY_add _ hP.1 hPn (s3AnaMul analyticOnNhd_const hQn) hz]
      dsimp only
      rw [s3IterY_smul _ (-1) hP.1 hQn hz]
    rw [s3IterP_congr _ hP.1 hY hq,
        s3IterP_add _ hP.1 (s3IterY_analyticOnNhd _ hPn)
          (s3AnaMul analyticOnNhd_const (s3IterY_analyticOnNhd _ hQn)) hq]
    dsimp only
    rw [s3IterP_smul _ (-1) hP.1 (s3IterY_analyticOnNhd _ hQn) hq]
    ring
  · ring

private theorem s3ZProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  unfold f1Principal f1ZProd f1OfDrop f1DropProd f1MultiSum
  simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]

/-! ### Part 2: Coordinate Generators, Formal Inverse, and Euler Uniqueness (Clause 1) -/

private theorem s3ZCoordY_formal (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic 0 U (f1ZCoordY i) :=
  s3Formal_ofQ0 0 hU hUc (s3AnaCoordY i U) (fun _ _ _ _ => by simp)

private theorem s3ZCoordP_formal (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic 1 U (f1ZCoordP i) :=
  s3Formal_ofQ0 1 hU hUc (s3AnaCoordP i U) (fun _ _ _ _ => by simp)

private theorem s3IterY_coordY (i : Fin 3) (α : Fin 3 → ℕ) (q : F1PhasePt) :
    f1IterY α (fun z : F1PhasePt => z.1 i) q =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 i
      else if α = Pi.single i 1 then 1 else 0 := by
  have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DY j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro j n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
  have hstep1 : ∀ (j : Fin 3) (n : ℕ), 0 < n →
      (f1DY j)^[n] (fun z : F1PhasePt => z.1 i) =
        if n = 1 ∧ j = i then fun _ => 1 else fun _ => 0 := by
    intro j n hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DY j (fun z : F1PhasePt => z.1 i) = fun _ => if i = j then 1 else 0 :=
        funext (s3DY_coordY j i)
      rw [Function.iterate_succ_apply, h1]
      cases m with
      | zero =>
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      | succ m' =>
        rw [Function.iterate_succ_apply,
          show f1DY j (fun _ : F1PhasePt => if i = j then (1 : ℂ) else 0) = fun _ => 0 from
            funext (s3DY_const j _), hzero]
        simp
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hstep1 2 (α 2) (Nat.pos_of_ne_zero h2)]
        have hnot0 : ¬ (0 = 0 ∧ 0 = 0 ∧ α 2 = 0) := fun h => h2 h.2.2
        by_cases h21 : α 2 = 1 ∧ 2 = i
        · rw [ite_eq_left h21, ite_eq_right hnot0]
          have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h0, h1, h21.1, ← h21.2]
          rw [ite_eq_left hα]
        · rw [ite_eq_right h21, ite_eq_right hnot0]
          have hα : α ≠ Pi.single i 1 := by
            intro heq; rw [heq] at h0 h1 h21
            fin_cases i
            · simp at h0
            · simp at h1
            · exact h21 ⟨by simp, rfl⟩
          rw [ite_eq_right hα]
    · rw [hstep1 1 (α 1) (Nat.pos_of_ne_zero h1)]
      have hnot0 : ¬ (0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := fun h => h1 h.2.1
      by_cases h11 : α 1 = 1 ∧ 1 = i
      · rw [ite_eq_left h11, ite_eq_right hnot0]
        by_cases h2 : α 2 = 0
        · rw [h2, Function.iterate_zero_apply]
          have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h0, h2, h11.1, ← h11.2]
          rw [ite_eq_left hα]
        · have h2' : (f1DY 2)^[α 2] (fun _ : F1PhasePt => (1 : ℂ)) q = 0 := by
            simpa [f1IterY, h2] using s3IterY_const ![0, 0, α 2] 1 q
          rw [h2']
          have hα : α ≠ Pi.single i 1 := by
            intro heq; rw [heq] at h0 h1 h2
            fin_cases i
            · simp at h0
            · exact h2 (by simp)
            · exact h1 (by simp)
          rw [ite_eq_right hα]
      · rw [ite_eq_right h11, hzero, ite_eq_right hnot0]
        have hα : α ≠ Pi.single i 1 := by
          intro heq; rw [heq] at h0 h1 h11
          fin_cases i
          · simp at h0
          · exact h11 ⟨by simp, rfl⟩
          · exact h1 (by simp)
        rw [ite_eq_right hα]
  · rw [hstep1 0 (α 0) (Nat.pos_of_ne_zero h0)]
    have hnot0 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := fun h => h0 h.1
    by_cases h01 : α 0 = 1 ∧ 0 = i
    · rw [ite_eq_left h01, ite_eq_right hnot0]
      by_cases h12 : α 1 = 0 ∧ α 2 = 0
      · rw [h12.1, h12.2, Function.iterate_zero_apply, Function.iterate_zero_apply]
        have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h12.1, h12.2, h01.1, ← h01.2]
        rw [ite_eq_left hα]
      · have h2' : (f1DY 2)^[α 2] ((f1DY 1)^[α 1] (fun _ : F1PhasePt => (1 : ℂ))) q = 0 := by
          simpa [f1IterY, h12] using s3IterY_const ![0, α 1, α 2] 1 q
        rw [h2']
        have hα : α ≠ Pi.single i 1 := by
          intro heq; rw [heq] at h0 h12
          fin_cases i
          · exact h12 ⟨by simp, by simp⟩
          · exact h0 (by simp)
          · exact h0 (by simp)
        rw [ite_eq_right hα]
    · rw [ite_eq_right h01, hzero, hzero, ite_eq_right hnot0]
      have hα : α ≠ Pi.single i 1 := by
        intro heq; rw [heq] at h0 h01
        fin_cases i
        · exact h01 ⟨by simp, rfl⟩
        · exact h0 (by simp)
        · exact h0 (by simp)
      rw [ite_eq_right hα]

private theorem s3ZCoordY_selfAdjoint (i : Fin 3) {U : Set F1PhasePt} :
    f1ZEqOn U (f1ZAdjoint 0 (f1ZCoordY i)) (f1ZCoordY i) := by
  intro d q _
  change (if d ≤ 0 then f1DropAdjoint (f1ToDrop 0 (f1ZCoordY i)) (0 - d).toNat q.1 q.2 else 0) =
    (if d ≤ 0 then f1DropQ0 (fun z => z.1 i) (0 - d).toNat q.1 q.2 else 0)
  split_ifs with hd
  · set k := (0 - d).toNat
    cases k with
    | zero =>
      unfold f1DropAdjoint f1MultiSum
      simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ k =>
      have hR : f1DropQ0 (fun z : F1PhasePt => z.1 i) (k + 1) q.1 q.2 = 0 := by simp [f1DropQ0]
      rw [hR]
      unfold f1DropAdjoint
      refine Finset.sum_eq_zero fun r hr => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      by_cases hr0 : r = 0
      · subst hr0
        have ha0' : a0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
        have hpos : 0 < a0 + a1 + (k + 1 - a0 - a1) := by omega
        have hEq : f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0) =
            fun z => z.1 i := by
          ext z; simp [f1NegMom, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        dsimp only; simp only [Prod.mk.eta]; rw [hEq]
        have hy_const : ∀ α : Fin 3 → ℕ, 0 < α 0 + α 1 + α 2 →
            f1IterP α (f1IterY α (fun z : F1PhasePt => z.1 i)) q = 0 := by
          intro α hα
          have hnot0 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := by omega
          have hEqY : f1IterY α (fun w : F1PhasePt => w.1 i) = fun _ => if α = Pi.single i 1 then 1 else 0 :=
            funext fun z => by rw [s3IterY_coordY i α z, ite_eq_right hnot0]
          rw [hEqY, s3IterP_const, ite_eq_right hnot0]
        rw [hy_const ![a0, a1, k + 1 - 0 - a0 - a1] (by simp; omega), mul_zero]
      · have hEq : f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) r) = fun _ => 0 := by
          ext z
          have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
          have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
          simp only [f1NegMom, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hr0]
        dsimp only; simp only [Prod.mk.eta]
        rw [hEq, show f1IterY _ (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 from
          funext fun z => by rw [s3IterY_const]; split_ifs <;> rfl, s3IterP_const]
        split_ifs <;> ring
  · rfl

private theorem s3ZCoordP_skewAdjoint (i : Fin 3) {U : Set F1PhasePt} :
    f1ZEqOn U (f1ZAdjoint 1 (f1ZCoordP i)) (f1ZSmul (-1) (f1ZCoordP i)) := by
  intro d q _
  change (if d ≤ 1 then f1DropAdjoint (f1ToDrop 1 (f1ZCoordP i)) (1 - d).toNat q.1 q.2 else 0) =
    -1 * (if d ≤ 1 then f1DropQ0 (fun z => z.2 i) (1 - d).toNat q.1 q.2 else 0)
  split_ifs with hd
  · set k := (1 - d).toNat
    cases k with
    | zero =>
      unfold f1DropAdjoint f1MultiSum
      simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
    | succ k =>
      have hR : f1DropQ0 (fun z : F1PhasePt => z.2 i) (k + 1) q.1 q.2 = 0 := by simp [f1DropQ0]
      rw [hR, mul_zero]
      unfold f1DropAdjoint
      refine Finset.sum_eq_zero fun r hr => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      by_cases hr0 : r = 0
      · subst hr0
        have ha0' : a0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
        have hEq : f1NegMom (f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0) =
            fun z => -z.2 i := by
          ext z; simp [f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
        dsimp only; simp only [Prod.mk.eta]; rw [hEq]
        have hdy0 : ∀ j : Fin 3, f1DY j (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
          intro j; ext z
          have h1 : (fun w : F1PhasePt => -w.2 i) = fun w => (-1 : ℂ) * w.2 i := funext fun w => by ring
          rw [h1]
          change fderiv ℂ (fun w : F1PhasePt => (-1 : ℂ) * w.2 i) z (s3DirY j) = 0
          have hfd : HasFDerivAt (fun w : F1PhasePt => w.2 i)
              ((ContinuousLinearMap.proj (R := ℂ) i).comp
                (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) z :=
            ((ContinuousLinearMap.proj (R := ℂ) i).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := z)
          rw [(hfd.const_mul (-1)).fderiv]; simp [s3DirY]
        have hY0 : f1IterY ![a0, a1, k + 1 - 0 - a0 - a1] (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
          have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DY j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            intro j n; induction n with
            | zero => rfl
            | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
          have hpos : ∀ (j : Fin 3) (n : ℕ), 0 < n → (f1DY j)^[n] (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
            intro j n hn; cases n with
            | zero => omega
            | succ m => rw [Function.iterate_succ_apply, hdy0 j, hzero]
          unfold f1IterY
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases h0 : 0 < a0
          · rw [hpos 0 a0 h0, hzero, hzero]
          · have h0' : a0 = 0 := by omega
            rw [h0', Function.iterate_zero_apply]
            by_cases h1 : 0 < a1
            · rw [hpos 1 a1 h1, hzero]
            · have h1' : a1 = 0 := by omega
              rw [h1', Function.iterate_zero_apply, hpos 2 (k + 1 - 0 - 0 - 0) (by omega)]
        rw [hY0, s3IterP_const]; split_ifs <;> ring
      · have hEq : f1NegMom (f1Piece (f1ToDrop 1 (f1ZCoordP i)) r) = fun _ => 0 := by
          ext z
          have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
          have hto : ((1 : ℤ) - (1 - (r : ℤ))).toNat = r := by omega
          simp only [f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hr0]
        dsimp only; simp only [Prod.mk.eta]
        rw [hEq, show f1IterY _ (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 from
          funext fun z => by rw [s3IterY_const]; split_ifs <;> rfl, s3IterP_const]
        split_ifs <;> ring
  · ring

private theorem s3ZProd_coordY_left (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1InFiltration m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd 0 m (f1ZCoordY i) P d q.1 q.2 = q.1 i * P d q.1 q.2 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ 0 + m
  · rw [ite_eq_left hd]
    set k := (0 + m - d).toNat
    have hdm : m - (k : ℤ) = d := by omega
    unfold f1DropProd
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, Finset.sum_eq_single k]
      · rw [Nat.sub_zero, Nat.sub_self, s3MultiSum_zero]
        simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hdm]
      · intro s hs hsk
        have hlt : s < k := by have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k - s - a0 := by have := Finset.mem_range.mp ha1; omega
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z : F1PhasePt => z.1 i := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        dsimp only; simp only [Prod.mk.eta]
        rw [hEq]
        have hP0 : f1IterP ![a0, a1, k - 0 - s - a0 - a1] (fun z : F1PhasePt => z.1 i) q = 0 := by
          have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DP j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            intro j n; induction n with
            | zero => rfl
            | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DP_const]
          have hpos : ∀ (j : Fin 3) (n : ℕ), 0 < n → (f1DP j)^[n] (fun z : F1PhasePt => z.1 i) = fun _ => 0 := by
            intro j n hn; cases n with
            | zero => omega
            | succ m => rw [Function.iterate_succ_apply, show f1DP j (fun z : F1PhasePt => z.1 i) = fun _ => 0 from funext (s3DP_coordY j i), hzero]
          unfold f1IterP
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases h0 : 0 < a0
          · rw [hpos 0 a0 h0, hzero, hzero]
          · have h0' : a0 = 0 := by omega
            rw [h0', Function.iterate_zero_apply]
            by_cases h1 : 0 < a1
            · rw [hpos 1 a1 h1, hzero]
            · have h1' : a1 = 0 := by omega
              rw [h1', Function.iterate_zero_apply, hpos 2 (k - 0 - s - 0 - 0) (by omega)]
        rw [hP0, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    · intro r _ hr0
      refine Finset.sum_eq_zero fun s _ => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => 0 := by
        ext z
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
        simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hr0]
      dsimp only; simp only [Prod.mk.eta]
      rw [hEq, s3IterP_const]; split_ifs <;> ring
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  · rw [ite_eq_right hd, hP d (by omega) q hq, mul_zero]

private theorem s3ZProd_coordY_right (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd m 0 P (f1ZCoordY i) d q.1 q.2 =
      q.1 i * P d q.1 q.2 + f1DP i (f1ZPiece P (d + 1)) q := by
  have hIterY_coord : ∀ α : Fin 3 → ℕ, f1IterY α (fun z : F1PhasePt => z.1 i) q =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 i else if α = Pi.single i 1 then 1 else 0 :=
    fun α => s3IterY_coordY i α q
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + 0
  · rw [ite_eq_left hd]
    generalize hk : (m + 0 - d).toNat = k
    have hdm : m - (k : ℤ) = d := by omega
    unfold f1DropProd
    have hkill_s : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) s) q) =
        f1MultiSum (k - r) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
            f1IterY α (fun z : F1PhasePt => z.1 i) q := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero]
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z : F1PhasePt => z.1 i := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        rw [hEq]
      · intro s _ hs0
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) s = fun _ => 0 := by
          ext z
          have hle : (0 : ℤ) - (s : ℤ) ≤ 0 := by omega
          have hto : ((0 : ℤ) - (0 - (s : ℤ))).toNat = s := by omega
          simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hs0]
        dsimp only
        rw [hEq, s3IterY_const]; split_ifs <;> ring
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hkill_s]
    cases k with
    | zero =>
      have hdm0 : d = m := by omega
      have hdp0 : f1DP i (f1ZPiece P (d + 1)) q = 0 := by
        have hz : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 0) U := fun z hz => hP.2.2.1 (d + 1) (by omega) z hz
        rw [s3DP_congr i hP.1 hz hq, s3DP_const]
      rw [hdp0, add_zero]
      simp [s3MultiSum_zero, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hdm0]
      ring
    | succ k' =>
      have hdm1 : m - (k' : ℤ) = d + 1 := by omega
      have hsum_split :
          (∑ r ∈ Finset.range (k' + 1 + 1),
            f1MultiSum (k' + 1 - r) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) =
          (f1MultiSum 0 fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) (k' + 1)) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) +
          (f1MultiSum 1 fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) k') q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hzero_lo : ∑ r ∈ Finset.range k',
            f1MultiSum (k' + 1 - r) (fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrlt : r < k' := Finset.mem_range.mp hr
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k' + 1 - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          have ha1' : a1 ≤ k' + 1 - r - a0 := by have := Finset.mem_range.mp ha1; omega
          dsimp only
          rw [hIterY_coord]
          have hsum2 : a0 + a1 + (k' + 1 - r - a0 - a1) ≥ 2 := by omega
          have hnot0 : ¬ (![a0, a1, k' + 1 - r - a0 - a1] 0 = 0 ∧ ![a0, a1, k' + 1 - r - a0 - a1] 1 = 0 ∧
              ![a0, a1, k' + 1 - r - a0 - a1] 2 = 0) := by simp; omega
          have hnot1 : ![a0, a1, k' + 1 - r - a0 - a1] ≠ Pi.single i 1 := by
            intro heq
            have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
            fin_cases i <;> simp at h0 h1 h2 <;> omega
          rw [ite_eq_right hnot0, ite_eq_right hnot1]; ring
        rw [hzero_lo, zero_add, Nat.sub_self, show k' + 1 - k' = 1 by omega, add_comm]
      rw [hsum_split, s3MultiSum_zero, s3MultiSum_one]
      have hT0 : ((f1MultiFact ![0, 0, 0] : ℂ))⁻¹ *
          f1IterP ![0, 0, 0] (f1Piece (f1ToDrop m P) (k' + 1)) q *
          f1IterY ![0, 0, 0] (fun z : F1PhasePt => z.1 i) q = q.1 i * P d q.1 q.2 := by
        simp only [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Function.iterate_zero_apply, Nat.factorial_zero,
          mul_one, Nat.cast_one, inv_one, one_mul]
        rw [hdm]; ring
      have hT1 :
          ((f1MultiFact ![0, 0, 1] : ℂ))⁻¹ * f1IterP ![0, 0, 1] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![0, 0, 1] (fun z : F1PhasePt => z.1 i) q +
          ((f1MultiFact ![0, 1, 0] : ℂ))⁻¹ * f1IterP ![0, 1, 0] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![0, 1, 0] (fun z : F1PhasePt => z.1 i) q +
          ((f1MultiFact ![1, 0, 0] : ℂ))⁻¹ * f1IterP ![1, 0, 0] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![1, 0, 0] (fun z : F1PhasePt => z.1 i) q =
          f1DP i (f1ZPiece P (d + 1)) q := by
        have hPeq : f1Piece (f1ToDrop m P) k' = f1ZPiece P (d + 1) := by
          ext z; unfold f1Piece f1ToDrop f1ZPiece; rw [hdm1]
        rw [hPeq, hIterY_coord ![0, 0, 1], hIterY_coord ![0, 1, 0], hIterY_coord ![1, 0, 0]]
        fin_cases i
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) = Pi.single 0 1 := by ext j; fin_cases j <;> rfl
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          simp [e0, e1, e2, f1MultiFact, f1IterP]
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) = Pi.single 1 1 := by ext j; fin_cases j <;> rfl
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; exact absurd (congrFun h 1) (by decide)
          simp [e0, e1, e2, f1MultiFact, f1IterP]
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; exact absurd (congrFun h 1) (by decide)
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) = Pi.single 2 1 := by ext j; fin_cases j <;> rfl
          simp [e0, e1, e2, f1MultiFact, f1IterP]
      rw [hT0, hT1]
  · rw [ite_eq_right hd]
    have hP0 : P d q.1 q.2 = 0 := hP.2.2.1 d (by omega) q hq
    have hP1 : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 0) U := fun z hz => hP.2.2.1 (d + 1) (by omega) z hz
    rw [hP0, mul_zero, zero_add, s3DP_congr i hP.1 hP1 hq, s3DP_const]

private theorem s3ZComm_coordY (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZComm m 0 P (f1ZCoordY i) d q.1 q.2 = f1DP i (f1ZPiece P (d + 1)) q := by
  unfold f1ZComm f1ZSub
  rw [s3ZProd_coordY_right i hP d hq, s3ZProd_coordY_left i hP.2.2.1 d hq]
  ring

private theorem s3ZComm_coordY_eq_zero {U : Set F1PhasePt} {W : F1ZSym}
    (hW : f1ZIsFormalAnalytic 0 U W) (hW1 : f1FirstUnitClass U W)
    (hcomm : ∀ i : Fin 3, f1ZEqOn U (f1ZProd 0 0 W (f1ZCoordY i)) (f1ZProd 0 0 (f1ZCoordY i) W)) :
    f1ZEqOn U W f1ZOne := by
  intro d q hq
  by_cases hgt : 0 < d
  · rw [hW.2.2.1 d hgt q hq]
    unfold f1ZOne f1OfDrop; exact (ite_eq_right (by omega)).symm
  · by_cases hd0 : d = 0
    · subst hd0
      rw [hW1.2 q hq]
      unfold f1ZOne f1OfDrop f1DropOne; simp
    · have hlt : d < 0 := by omega
      set r : ℕ := (-d).toNat
      have hrpos : 0 < r := by omega
      have hdr : d = 0 - (r : ℤ) := by omega
      have hDP0 : ∀ i : Fin 3, f1DP i (f1ZPiece W d) q = 0 := by
        intro i
        have hc := hcomm i (d - 1) q hq
        have h0 : f1ZComm 0 0 W (f1ZCoordY i) (d - 1) q.1 q.2 = 0 := sub_eq_zero.mpr hc
        rw [s3ZComm_coordY i hW (d - 1) hq, sub_add_cancel] at h0
        exact h0
      have hW_ana : AnalyticOnNhd ℂ (f1ZPiece W d) U := by rw [hdr]; exact (hW.2.2.2 r).1
      have hW_hom : f1IsHomog d U (f1ZPiece W d) := by rw [hdr]; exact (hW.2.2.2 r).2
      have heul := s3Euler_homog hW_ana hW_hom hq
      have hsum0 : ∑ i : Fin 3, q.2 i * f1DP i (f1ZPiece W d) q = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hDP0 i, mul_zero]
      rw [hsum0] at heul
      have hdne : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      have hWd : W d q.1 q.2 = 0 := (mul_eq_zero.mp heul.symm).resolve_left hdne
      rw [hWd]
      unfold f1ZOne f1OfDrop f1DropOne
      have hle : d ≤ 0 := by omega
      have hto : (0 - d).toNat = r := by omega
      simp only [hle, ite_true, hto, Nat.ne_of_gt hrpos, ite_false]

/-! ### Formal Normalized Inverse `f1NormUnitInv` and Clause 1 -/

private theorem s3NormUnitInv_props (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U : Set F1PhasePt) (P : F1ZSym)
    (hP : f1ZIsFormalAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1ZIsFormalAnalytic 0 U (f1NormUnitInv P) ∧
    f1FirstUnitClass U (f1NormUnitInv P) ∧
    f1ZEqOn U (f1ZProd 0 0 P (f1NormUnitInv P)) f1ZOne ∧
    f1ZEqOn U (f1ZProd 0 0 (f1NormUnitInv P) P) f1ZOne := by
  have hright : ∀ (P₀ : F1ZSym), f1ZIsFormalAnalytic 0 U P₀ → f1FirstUnitClass U P₀ →
      f1ZIsFormalAnalytic 0 U (f1NormUnitInv P₀) ∧
      f1FirstUnitClass U (f1NormUnitInv P₀) ∧
      f1ZEqOn U (f1ZProd 0 0 P₀ (f1NormUnitInv P₀)) f1ZOne := by
    intro P₀ hP₀ hP₀1
    let Pd : F1DropSym := f1ToDrop 0 P₀
    have hPd : ∀ r, AnalyticOnNhd ℂ (f1Piece Pd r) U ∧ f1IsHomog (0 - r) U (f1Piece Pd r) :=
      s3Formal_toDrop hP₀
    have hstab : ∀ r k, k ≤ r → f1NormUnitInvPrefix Pd r k = f1NormUnitInvPrefix Pd k k := by
      intro r; induction r with
      | zero => intro k hk; have : k = 0 := (by omega); subst this; rfl
      | succ r ih =>
        intro k hk
        by_cases hkr : k ≤ r
        · ext y p
          conv_lhs => unfold f1NormUnitInvPrefix
          dsimp only
          rw [ite_eq_left hkr]
          exact congrFun (congrFun (ih k hkr) y) p
        · have : k = r + 1 := by omega
          subst this; rfl
    have hpref_ana : ∀ r, ∀ k,
        AnalyticOnNhd ℂ (f1Piece (f1NormUnitInvPrefix Pd r) k) U ∧
        f1IsHomog (0 - k) U (f1Piece (f1NormUnitInvPrefix Pd r) k) := by
      intro r; induction r with
      | zero =>
        intro k; cases k with
        | zero =>
          have hEq : f1Piece (f1NormUnitInvPrefix Pd 0) 0 = fun _ => 1 := by
            ext z; simp [f1Piece, f1NormUnitInvPrefix, f1DropOne]
          rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
        | succ k =>
          have hEq : f1Piece (f1NormUnitInvPrefix Pd 0) (k + 1) = fun _ => 0 := by
            ext z; simp [f1Piece, f1NormUnitInvPrefix, f1DropOne]
          rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩
      | succ r ih =>
        intro k
        by_cases hkr : k ≤ r
        · have hEq : f1Piece (f1NormUnitInvPrefix Pd (r + 1)) k =
              f1Piece (f1NormUnitInvPrefix Pd r) k :=
            funext fun z => ite_eq_left hkr
          rw [hEq]; exact ih k
        · by_cases hkeq : k = r + 1
          · subst hkeq
            have hEq : f1Piece (f1NormUnitInvPrefix Pd (r + 1)) (r + 1) =
                fun z => -f1Piece (f1DropProd Pd (f1NormUnitInvPrefix Pd r)) (r + 1) z := by
              ext z; simp [f1Piece, f1NormUnitInvPrefix]
            rw [hEq]
            have hPta := s3DropTrunc_isAnalytic (r + 1) 0 hP₀.1 hP₀.2.1 hPd
            have hQta := s3DropTrunc_isAnalytic (r + 1) 0 hP₀.1 hP₀.2.1 ih
            have hprod := (hF1.1 U 0 0 0 _ _ _ hPta hQta hPta).2.2.2
            have htr : f1Piece (f1DropProd Pd (f1NormUnitInvPrefix Pd r)) (r + 1) =
                f1Piece (f1DropProd (s3DropTrunc (r + 1) Pd) (s3DropTrunc (r + 1) (f1NormUnitInvPrefix Pd r))) (r + 1) :=
              funext fun z => s3DropProd_trunc (r + 1) (r + 1) (le_refl _) Pd _ z.1 z.2
            rw [htr]
            have h0 := hprod.2.2.1 (r + 1)
            refine ⟨h0.1.neg, fun q hq c hc => ?_⟩
            have hh := h0.2 q hq c hc
            simp only [zero_add] at hh
            dsimp only; rw [hh]; ring
          · have hEq : f1Piece (f1NormUnitInvPrefix Pd (r + 1)) k = fun _ => 0 := by
              ext z; unfold f1Piece f1NormUnitInvPrefix; dsimp only; rw [ite_eq_right hkr, ite_eq_right hkeq]
            rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩
    have hQformal : f1ZIsFormalAnalytic 0 U (f1NormUnitInv P₀) := by
      refine ⟨hP₀.1, hP₀.2.1, fun d hd _ _ => ite_eq_right (by omega), fun r => ?_⟩
      have hEq : f1ZPiece (f1NormUnitInv P₀) (0 - r) = f1Piece (f1NormUnitInvPrefix Pd r) r := by
        ext z
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
        simp only [f1ZPiece, f1NormUnitInv, f1OfDrop, ite_eq_left hle, hto, f1NormUnitInvDrop, f1Piece, Pd]
      rw [hEq]; exact hpref_ana r r
    have hQ1 : f1FirstUnitClass U (f1NormUnitInv P₀) := by
      refine ⟨hQformal.2.2.1, fun q _ => ?_⟩
      simp [f1NormUnitInv, f1OfDrop, f1NormUnitInvDrop, f1NormUnitInvPrefix, f1DropOne]
    have hPQ : f1ZEqOn U (f1ZProd 0 0 P₀ (f1NormUnitInv P₀)) f1ZOne := by
      intro d q hq
      unfold f1ZProd f1OfDrop
      by_cases hd : d ≤ 0 + 0
      · rw [ite_eq_left hd]
        generalize hk : (0 + 0 - d).toNat = k
        have hQdrop : f1ToDrop 0 (f1NormUnitInv P₀) = f1NormUnitInvDrop Pd := by
          ext r y p
          have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
          have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
          simp only [f1ToDrop, f1NormUnitInv, f1OfDrop, ite_eq_left hle, hto, Pd]
        rw [hQdrop]
        cases k with
        | zero =>
          have hd0 : d = 0 := by omega
          subst hd0
          unfold f1DropProd f1MultiSum f1ZOne f1OfDrop f1DropOne
          simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1NormUnitInvDrop, f1NormUnitInvPrefix,
            f1DropOne, Pd, f1ToDrop, hP₀1.2 q hq]
        | succ r =>
          have hdne : d ≠ 0 := by omega
          have hR0 : f1ZOne d q.1 q.2 = 0 := by
            unfold f1ZOne f1OfDrop f1DropOne
            have hle : d ≤ 0 := by omega
            have hto : (0 - d).toNat = r + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
          rw [hR0]
          -- Split off the (a=0, b=r+1, α=0) term from f1DropProd Pd (f1NormUnitInvDrop Pd) (r+1)
          have hSplit : f1DropProd Pd (f1NormUnitInvDrop Pd) (r + 1) q.1 q.2 =
              P₀ 0 q.1 q.2 * f1NormUnitInvDrop Pd (r + 1) q.1 q.2 +
              f1DropProd Pd (f1NormUnitInvPrefix Pd r) (r + 1) q.1 q.2 := by
            unfold f1DropProd
            have hsplit0 : ∀ a ∈ Finset.range (r + 1 + 1),
                (∑ b ∈ Finset.range (r + 1 + 1 - a),
                  f1MultiSum (r + 1 - a - b) fun α =>
                    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece Pd a) q *
                      f1IterY α (f1Piece (f1NormUnitInvDrop Pd) b) q) =
                (if a = 0 then P₀ 0 q.1 q.2 * f1NormUnitInvDrop Pd (r + 1) q.1 q.2 else 0) +
                (∑ b ∈ Finset.range (r + 1 + 1 - a),
                  f1MultiSum (r + 1 - a - b) fun α =>
                    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece Pd a) q *
                      f1IterY α (f1Piece (f1NormUnitInvPrefix Pd r) b) q) := by
              intro a ha
              have har : a ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              by_cases ha0 : a = 0
              · subst ha0
                rw [ite_eq_left rfl, Nat.sub_zero]
                conv_lhs => rw [Finset.sum_range_succ]
                conv_rhs => arg 2; rw [Finset.sum_range_succ]
                have hlo : ∑ b ∈ Finset.range (r + 1),
                    f1MultiSum (r + 1 - 0 - b) (fun α =>
                      ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece Pd 0) q *
                        f1IterY α (f1Piece (f1NormUnitInvDrop Pd) b) q) =
                    ∑ b ∈ Finset.range (r + 1),
                      f1MultiSum (r + 1 - 0 - b) (fun α =>
                        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece Pd 0) q *
                          f1IterY α (f1Piece (f1NormUnitInvPrefix Pd r) b) q) := by
                  refine Finset.sum_congr rfl fun b hb => ?_
                  have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
                  have hEq : f1Piece (f1NormUnitInvPrefix Pd r) b = f1Piece (f1NormUnitInvDrop Pd) b := by
                    ext z; exact congrFun (congrFun (hstab r b hbr) z.1) z.2
                  rw [hEq]
                have hpref_zero : f1Piece (f1NormUnitInvPrefix Pd r) (r + 1) = fun _ => 0 := by
                  ext z; cases r with
                  | zero => simp [f1Piece, f1NormUnitInvPrefix, f1DropOne]
                  | succ r' =>
                    unfold f1Piece f1NormUnitInvPrefix; dsimp only
                    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                rw [hlo, Nat.sub_zero, Nat.sub_self, s3MultiSum_zero, s3MultiSum_zero, hpref_zero]
                simp [f1MultiFact, f1IterP, f1IterY, f1Piece, Pd, f1ToDrop]; ring
              · rw [ite_eq_right ha0, zero_add]
                refine Finset.sum_congr rfl fun b hb => ?_
                have hbr : b ≤ r := by have := Finset.mem_range.mp hb; omega
                have hEq : f1Piece (f1NormUnitInvPrefix Pd r) b = f1Piece (f1NormUnitInvDrop Pd) b := by
                  ext z; exact congrFun (congrFun (hstab r b hbr) z.1) z.2
                rw [hEq]
            rw [Finset.sum_congr rfl hsplit0, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single 0]
            · simp
            · intro a _ ha0; exact ite_eq_right ha0
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
          rw [hSplit, hP₀1.2 q hq, one_mul]
          have hdef : f1NormUnitInvDrop Pd (r + 1) q.1 q.2 =
              -(f1DropProd Pd (f1NormUnitInvPrefix Pd r) (r + 1) q.1 q.2) := by
            conv_lhs => unfold f1NormUnitInvDrop f1NormUnitInvPrefix
            dsimp only
            rw [ite_eq_right (by omega), ite_eq_left rfl]
          rw [hdef, neg_add_cancel]
      · rw [ite_eq_right hd]
        unfold f1ZOne f1OfDrop; exact (ite_eq_right (by omega)).symm
    exact ⟨hQformal, hQ1, hPQ⟩
  obtain ⟨hQ, hQ1, hPQ⟩ := hright P hP hP1
  obtain ⟨hR, _, hQR⟩ := hright (f1NormUnitInv P) hQ hQ1
  have hPR : f1ZEqOn U P (f1NormUnitInv (f1NormUnitInv P)) := fun d q hq => by
    calc
      P d q.1 q.2 = f1ZProd 0 0 P f1ZOne d q.1 q.2 := (s3ZProd_one_right hF1 hP d q hq).symm
      _ = f1ZProd 0 0 P (f1ZProd 0 0 (f1NormUnitInv P) (f1NormUnitInv (f1NormUnitInv P))) d q.1 q.2 :=
          (s3ZProd_congr hP.1 0 0 (fun _ _ _ => rfl) hQR d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 P (f1NormUnitInv P)) (f1NormUnitInv (f1NormUnitInv P)) d q.1 q.2 :=
          (s3ZProd_assoc hF1 hP hQ hR d q hq).symm
      _ = f1ZProd 0 0 f1ZOne (f1NormUnitInv (f1NormUnitInv P)) d q.1 q.2 :=
          s3ZProd_congr hP.1 0 0 hPQ (fun _ _ _ => rfl) d q hq
      _ = f1NormUnitInv (f1NormUnitInv P) d q.1 q.2 := s3ZProd_one_left hF1 hR d q hq
  have hQP : f1ZEqOn U (f1ZProd 0 0 (f1NormUnitInv P) P) f1ZOne := fun d q hq =>
    (s3ZProd_congr hP.1 0 0 (fun _ _ _ => rfl) hPR d q hq).trans (hQR d q hq)
  exact ⟨hQ, hQ1, hPQ, hQP⟩

private theorem s3Euler_uniqueness (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U : Set F1PhasePt) (P₁ P₂ : F1ZSym)
    (hP₁ : f1ZIsFormalAnalytic 0 U P₁) (hP₁1 : f1FirstUnitClass U P₁)
    (hP₂ : f1ZIsFormalAnalytic 0 U P₂) (hP₂1 : f1FirstUnitClass U P₂)
    (hAd : ∀ i : Fin 3,
      f1ZEqOn U
        (f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1ZCoordY i)) (f1NormUnitInv P₁))
        (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂))) :
    f1ZEqOn U P₁ P₂ := by
  obtain ⟨hI1, hI1u, hPI1, hI1P⟩ := s3NormUnitInv_props hF1 U P₁ hP₁ hP₁1
  obtain ⟨hI2, _, hPI2, hI2P⟩ := s3NormUnitInv_props hF1 U P₂ hP₂ hP₂1
  let W : F1ZSym := f1ZProd 0 0 (f1NormUnitInv P₁) P₂
  have hW : f1ZIsFormalAnalytic 0 U W := s3ZProd_formalAnalytic hF1 hI1 hP₂
  have hW1 : f1FirstUnitClass U W := ⟨hW.2.2.1, fun q hq => by
    change f1Principal (0 + 0) (f1ZProd 0 0 (f1NormUnitInv P₁) P₂) q = 1
    rw [s3ZProd_principal, show f1Principal 0 (f1NormUnitInv P₁) q = 1 from hI1u.2 q hq,
        show f1Principal 0 P₂ q = 1 from hP₂1.2 q hq, one_mul]⟩
  have hcomm : ∀ i : Fin 3, f1ZEqOn U (f1ZProd 0 0 W (f1ZCoordY i)) (f1ZProd 0 0 (f1ZCoordY i) W) := by
    intro i d q hq
    have hy := s3ZCoordY_formal i hP₁.1 hP₁.2.1
    -- From P₁ y_i P₁⁻¹ = P₂ y_i P₂⁻¹, multiply on left by P₁⁻¹ and right by P₂:
    have hL : f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁)
        (f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1ZCoordY i)) (f1NormUnitInv P₁))) P₂ d q.1 q.2 =
        f1ZProd 0 0 (f1ZCoordY i) W d q.1 q.2 := by
      have s1 := s3ZProd_assoc hF1 hI1 (s3ZProd_formalAnalytic hF1 hP₁ hy) hI1
      have s2 := s3ZProd_assoc hF1 hI1 hP₁ hy
      have hmid : f1ZEqOn U (f1ZProd 0 0 (f1NormUnitInv P₁)
          (f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1ZCoordY i)) (f1NormUnitInv P₁)))
          (f1ZProd 0 0 (f1ZCoordY i) (f1NormUnitInv P₁)) := fun e z hz => by
        calc
          _ = f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁) (f1ZProd 0 0 P₁ (f1ZCoordY i))) (f1NormUnitInv P₁) e z.1 z.2 := (s1 e z hz).symm
          _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁) P₁) (f1ZCoordY i)) (f1NormUnitInv P₁) e z.1 z.2 :=
              s3ZProd_congr hP₁.1 0 0 (fun e' z' hz' => (s2 e' z' hz').symm) (fun _ _ _ => rfl) e z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (f1ZCoordY i)) (f1NormUnitInv P₁) e z.1 z.2 :=
              s3ZProd_congr hP₁.1 0 0 (s3ZProd_congr hP₁.1 0 0 hI1P (fun _ _ _ => rfl)) (fun _ _ _ => rfl) e z hz
          _ = f1ZProd 0 0 (f1ZCoordY i) (f1NormUnitInv P₁) e z.1 z.2 :=
              s3ZProd_congr hP₁.1 0 0 (s3ZProd_one_left hF1 hy) (fun _ _ _ => rfl) e z hz
      exact (s3ZProd_congr hP₁.1 0 0 hmid (fun _ _ _ => rfl) d q hq).trans
        (s3ZProd_assoc hF1 hy hI1 hP₂ d q hq)
    have hR : f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁)
        (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂))) P₂ d q.1 q.2 =
        f1ZProd 0 0 W (f1ZCoordY i) d q.1 q.2 := by
      have hmid : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂)) P₂)
          (f1ZProd 0 0 P₂ (f1ZCoordY i)) := fun e z hz => by
        calc
          _ = f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1ZProd 0 0 (f1NormUnitInv P₂) P₂) e z.1 z.2 :=
              s3ZProd_assoc hF1 (s3ZProd_formalAnalytic hF1 hP₂ hy) hI2 hP₂ e z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) f1ZOne e z.1 z.2 :=
              s3ZProd_congr hP₁.1 0 0 (fun _ _ _ => rfl) hI2P e z hz
          _ = f1ZProd 0 0 P₂ (f1ZCoordY i) e z.1 z.2 :=
              s3ZProd_one_right hF1 (s3ZProd_formalAnalytic hF1 hP₂ hy) e z hz
      calc
        _ = f1ZProd 0 0 (f1NormUnitInv P₁)
            (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂)) P₂) d q.1 q.2 :=
            s3ZProd_assoc hF1 hI1 (s3ZProd_formalAnalytic hF1 (s3ZProd_formalAnalytic hF1 hP₂ hy) hI2) hP₂ d q hq
        _ = f1ZProd 0 0 (f1NormUnitInv P₁) (f1ZProd 0 0 P₂ (f1ZCoordY i)) d q.1 q.2 :=
            s3ZProd_congr hP₁.1 0 0 (fun _ _ _ => rfl) hmid d q hq
        _ = f1ZProd 0 0 W (f1ZCoordY i) d q.1 q.2 :=
            (s3ZProd_assoc hF1 hI1 hP₂ hy d q hq).symm
    have hEq : f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁)
        (f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1ZCoordY i)) (f1NormUnitInv P₁))) P₂ d q.1 q.2 =
        f1ZProd 0 0 (f1ZProd 0 0 (f1NormUnitInv P₁)
        (f1ZProd 0 0 (f1ZProd 0 0 P₂ (f1ZCoordY i)) (f1NormUnitInv P₂))) P₂ d q.1 q.2 :=
      s3ZProd_congr hP₁.1 0 0 (s3ZProd_congr hP₁.1 0 0 (fun _ _ _ => rfl) (hAd i))
        (fun _ _ _ => rfl) d q hq
    exact hR.symm.trans (hEq.symm.trans hL)
  have hWone : f1ZEqOn U W f1ZOne := s3ZComm_coordY_eq_zero hW hW1 hcomm
  intro d q hq
  calc
    P₁ d q.1 q.2 = f1ZProd 0 0 P₁ f1ZOne d q.1 q.2 := (s3ZProd_one_right hF1 hP₁ d q hq).symm
    _ = f1ZProd 0 0 P₁ W d q.1 q.2 := (s3ZProd_congr hP₁.1 0 0 (fun _ _ _ => rfl) hWone d q hq).symm
    _ = f1ZProd 0 0 (f1ZProd 0 0 P₁ (f1NormUnitInv P₁)) P₂ d q.1 q.2 := (s3ZProd_assoc hF1 hP₁ hI1 hP₂ d q hq).symm
    _ = f1ZProd 0 0 f1ZOne P₂ d q.1 q.2 := s3ZProd_congr hP₁.1 0 0 hPI1 (fun _ _ _ => rfl) d q hq
    _ = P₂ d q.1 q.2 := s3ZProd_one_left hF1 hP₂ d q hq


/-! ### Part 3: Structured Local Quantization Uniqueness (Clause 2) -/

/-- Corrected Euler inner-unit prefix recursion for `Δ_i = ψ(y_i) - y_i ∈ F_{-2}`:
`P_0 = 1`, `P_{-(r+1)} = -(r + 1)⁻¹ ∑_i p_i (Δ_i ∘ P_{≤ r})_{drop r}`. -/
private def s3EulerPrefix (Δ : Fin 3 → F1ZSym) : ℕ → F1DropSym
  | 0 => f1DropOne
  | r + 1 =>
      let prev := s3EulerPrefix Δ r
      fun k y p =>
        if k ≤ r then prev k y p
        else if k = r + 1 then
          -((r + 1 : ℂ))⁻¹ *
            ∑ i : Fin 3, p i * f1DropProd (f1ToDrop (-2) (Δ i)) prev r y p
        else 0

private def s3EulerInnerDrop (Δ : Fin 3 → F1ZSym) : F1DropSym :=
  fun k y p => s3EulerPrefix Δ k k y p

private def s3EulerInnerUnit (Δ : Fin 3 → F1ZSym) : F1ZSym :=
  f1OfDrop 0 (s3EulerInnerDrop Δ)

/-- Analytic Hadamard factorization on a small ball around `x₀` via `FormalMultilinearSeries`. -/
private theorem s3Hadamard_contact_ball {F : P9Pt → ℂ} {x₀ : P9Pt}
    (hF : AnalyticAt ℂ F x₀) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ G : Fin 5 → P9Pt → ℂ,
        (∀ j : Fin 5, AnalyticOnNhd ℂ (G j) (Metric.ball x₀ ρ)) ∧
        ∀ x ∈ Metric.ball x₀ ρ, F x - F x₀ = ∑ j : Fin 5, (x j - x₀ j) * G j x := by
  obtain ⟨p, r, hp⟩ := hF
  have hrpos : (0 : ENNReal) < p.radius := lt_of_lt_of_le hp.r_pos hp.r_le
  have hlt_min : (0 : ENNReal) < min r p.radius := lt_min hp.r_pos hrpos
  obtain ⟨r1, hr1_pos, hr1_lt⟩ := exists_between hlt_min
  have hr1_lt_r : r1 < r := lt_of_lt_of_le hr1_lt (min_le_left _ _)
  have hr1_lt_rad : r1 < p.radius := lt_of_lt_of_le hr1_lt (min_le_right _ _)
  have hne_top : r1 ≠ ⊤ := ne_top_of_lt hr1_lt_rad
  let ρ₁ : NNReal := r1.toNNReal
  have hρ₁_eq : (ρ₁ : ENNReal) = r1 := ENNReal.coe_toNNReal hne_top
  have hρ₁_pos : (0 : NNReal) < ρ₁ := by
    rw [← ENNReal.coe_lt_coe, hρ₁_eq]; exact hr1_pos
  have hρ₁_lt_rad : (ρ₁ : ENNReal) < p.radius := by rw [hρ₁_eq]; exact hr1_lt_rad
  -- Extract bound ‖p n‖ * r2^n ≤ C for some r2 > ρ₁ from definition of p.radius = iSup
  unfold FormalMultilinearSeries.radius at hρ₁_lt_rad
  rw [lt_iSup_iff] at hρ₁_lt_rad
  obtain ⟨r2, hr2⟩ := hρ₁_lt_rad
  rw [lt_iSup_iff] at hr2
  obtain ⟨C, hC⟩ := hr2
  rw [lt_iSup_iff] at hC
  obtain ⟨hbound, hρ₁_lt_r2⟩ := hC
  have hρ₁_lt_r2' : ρ₁ < r2 := ENNReal.coe_lt_coe.mp hρ₁_lt_r2
  have hr2_pos : (0 : ℝ) < (r2 : ℝ) := by exact_mod_cast lt_trans hρ₁_pos hρ₁_lt_r2'
  let qj (j : Fin 5) : FormalMultilinearSeries ℂ P9Pt ℂ := fun n =>
    let pm : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => P9Pt) ℂ := p (n + 1)
    { toFun := fun v => pm (Fin.cons (Pi.single j (1 : ℂ)) v)
      map_update_add' := fun v i a b => by
        have h1 : ∀ w : P9Pt,
            (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i w) : Fin (n + 1) → P9Pt) =
            Function.update (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) v) i.succ w := fun w => by
          ext k; refine Fin.cases ?_ ?_ k
          · simp [Fin.cons_zero, (Fin.succ_ne_zero i).symm]
          · intro l
            simp only [Fin.cons_succ, Function.update_apply]
            by_cases hli : l = i
            · subst hli; simp
            · have hne : l.succ ≠ i.succ := fun h => hli (Fin.succ_inj.mp h)
              simp [hli, hne]
        change pm (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i (a + b))) =
          pm (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i a)) +
          pm (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i b))
        rw [h1 (a + b), h1 a, h1 b]
        exact pm.map_update_add (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) v) i.succ a b
      map_update_smul' := fun v i c a => by
        have h1 : ∀ w : P9Pt,
            (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i w) : Fin (n + 1) → P9Pt) =
            Function.update (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) v) i.succ w := fun w => by
          ext k; refine Fin.cases ?_ ?_ k
          · simp [Fin.cons_zero, (Fin.succ_ne_zero i).symm]
          · intro l
            simp only [Fin.cons_succ, Function.update_apply]
            by_cases hli : l = i
            · subst hli; simp
            · have hne : l.succ ≠ i.succ := fun h => hli (Fin.succ_inj.mp h)
              simp [hli, hne]
        change pm (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i (c • a))) =
          c • pm (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) (Function.update v i a))
        rw [h1 (c • a), h1 a]
        exact pm.map_update_smul (Fin.cons (α := fun _ => P9Pt) (Pi.single j (1 : ℂ)) v) i.succ c a
      cont := pm.cont.comp
        (continuous_pi fun k => Fin.cases continuous_const (fun i => continuous_apply i) k) }
  have hqj_norm : ∀ j n, ‖qj j n‖ ≤ ‖p (n + 1)‖ := by
    intro j n
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    have hle := (p (n + 1)).le_opNorm (Fin.cons (Pi.single j (1 : ℂ)) v)
    rw [Fin.prod_univ_succ] at hle
    have hsn : ‖(Pi.single j (1 : ℂ) : P9Pt)‖ = 1 := by simp [Pi.norm_single]
    change ‖(p (n + 1)) (Fin.cons (Pi.single j (1 : ℂ)) v)‖ ≤ _
    simpa [hsn] using hle
  have hqj_rad : ∀ j, (ρ₁ : ENNReal) ≤ (qj j).radius := by
    intro j
    refine FormalMultilinearSeries.le_radius_of_bound (qj j) (C / (r2 : ℝ)) fun n => ?_
    have hle1 : ‖qj j n‖ * (ρ₁ : ℝ) ^ n ≤ ‖p (n + 1)‖ * (r2 : ℝ) ^ n :=
      mul_le_mul (hqj_norm j n) (pow_le_pow_left₀ (NNReal.coe_nonneg _)
        (by exact_mod_cast hρ₁_lt_r2'.le) n) (by positivity) (norm_nonneg _)
    have hle2 : ‖p (n + 1)‖ * (r2 : ℝ) ^ n * (r2 : ℝ) ≤ C := by
      have hb := hbound (n + 1)
      rw [pow_succ] at hb
      linarith
    exact le_trans hle1 ((le_div_iff₀ hr2_pos).mpr hle2)
  let G (j : Fin 5) (x : P9Pt) : ℂ := (qj j).sum (x - x₀)
  have hG_ser : ∀ j, HasFPowerSeriesOnBall (G j) (qj j) x₀ (ρ₁ : ENNReal) := by
    intro j
    refine ⟨hqj_rad j, ENNReal.coe_pos.mpr hρ₁_pos, fun {y} hy => ?_⟩
    have hy' : ‖y‖ₑ < (ρ₁ : ENNReal) := by rwa [Metric.mem_eball, edist_zero_right] at hy
    have hlt : ‖y‖ₑ < (qj j).radius := lt_of_lt_of_le hy' (hqj_rad j)
    have hs := (qj j).hasSum (by rwa [Metric.mem_eball, edist_zero_right])
    simpa [G, add_sub_cancel_left] using hs
  refine ⟨(ρ₁ : ℝ), by exact_mod_cast hρ₁_pos, G, fun j => ?_, fun x hx => ?_⟩
  · have hball : Metric.ball x₀ (ρ₁ : ℝ) = Metric.eball x₀ (ρ₁ : ENNReal) := by
      rw [Metric.eball_coe]
    rw [hball]
    exact (hG_ser j).analyticOnNhd
  · have hx_eb : x - x₀ ∈ Metric.eball (0 : P9Pt) r := by
      simp only [Metric.mem_eball, edist_zero_right]
      have h1 : ‖x - x₀‖ < (ρ₁ : ℝ) := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      have h2 : ‖x - x₀‖ₑ < (ρ₁ : ENNReal) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ₁_pos)).mpr h1
      exact lt_trans h2 (by rw [hρ₁_eq]; exact hr1_lt_r)
    have hsumF : HasSum (fun n => p n (fun _ => x - x₀)) (F x) := by
      have hs := hp.hasSum hx_eb
      simpa [add_sub_cancel] using hs
    have hF0 : F x₀ = p 0 (fun _ => x - x₀) := by
      have hs0 := hp.coeff_zero (fun _ => x - x₀)
      exact hs0.symm
    have hsumG : ∀ j : Fin 5, HasSum (fun n => (x j - x₀ j) * qj j n (fun _ => x - x₀))
        ((x j - x₀ j) * G j x) := by
      intro j
      have hlt : x - x₀ ∈ Metric.eball (0 : P9Pt) (ρ₁ : ENNReal) := by
        simp only [Metric.mem_eball, edist_zero_right]
        have h1 : ‖x - x₀‖ < (ρ₁ : ℝ) := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ₁_pos)).mpr h1
      have hs := (hG_ser j).hasSum hlt
      simpa [add_sub_cancel] using hs.mul_left (x j - x₀ j)
    have hsum_all : HasSum (fun n => ∑ j : Fin 5, (x j - x₀ j) * qj j n (fun _ => x - x₀))
        (∑ j : Fin 5, (x j - x₀ j) * G j x) :=
      hasSum_sum fun j _ => hsumG j
    have hterm : ∀ n : ℕ, ∑ j : Fin 5, (x j - x₀ j) * qj j n (fun _ => x - x₀) =
        p (n + 1) (fun _ => x - x₀) := by
      intro n
      let v : P9Pt := x - x₀
      have hv : v = ∑ j : Fin 5, (v j) • (Pi.single j (1 : ℂ) : P9Pt) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hlin : p (n + 1) (Fin.cons (∑ j : Fin 5, v j • (Pi.single j (1 : ℂ) : P9Pt)) (fun _ : Fin n => v)) =
          ∑ j : Fin 5, (v j) * p (n + 1) (Fin.cons (Pi.single j (1 : ℂ)) (fun _ => v)) := by
        let pm : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => P9Pt) ℂ := p (n + 1)
        have hsum_upd : ∀ s : Finset (Fin 5),
            pm (Fin.cons (∑ j ∈ s, v j • (Pi.single j (1 : ℂ) : P9Pt)) (fun _ : Fin n => v)) =
            ∑ j ∈ s, (v j) * pm (Fin.cons (Pi.single j (1 : ℂ)) (fun _ => v)) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            have hz : Fin.cons (0 : P9Pt) (fun _ : Fin n => v) =
                Function.update (fun _ : Fin (n + 1) => v) 0 0 := by
              ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp
            rw [hz]; exact pm.map_update_zero (fun _ => v) 0
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have hupd : ∀ w : P9Pt, Fin.cons w (fun _ : Fin n => v) =
                Function.update (fun _ : Fin (n + 1) => v) 0 w := fun w => by
              ext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp
            rw [hupd, pm.map_update_add, ← hupd, ← hupd, ih,
                hupd (v a • _), pm.map_update_smul, ← hupd, smul_eq_mul]
        exact hsum_upd Finset.univ
      have hcons : Fin.cons (∑ j : Fin 5, v j • (Pi.single j (1 : ℂ) : P9Pt)) (fun _ : Fin n => v) =
          fun _ : Fin (n + 1) => v := by
        rw [← hv]; ext k; refine Fin.cases rfl (fun _ => rfl) k
      rw [hcons] at hlin
      exact hlin.symm
    have hshift : HasSum (fun n => p (n + 1) (fun _ => x - x₀)) (F x - F x₀) := by
      rw [hF0]
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hsumF
    have hsum_all' : HasSum (fun n => p (n + 1) (fun _ => x - x₀))
        (∑ j : Fin 5, (x j - x₀ j) * G j x) := by
      simpa [hterm] using hsum_all
    exact hshift.unique hsum_all'

private theorem s3StructuredLocalAuto_unique (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym)
    (hU : IsOpen U) (hUc : f1IsConic U) (hUsec : U ⊆ f1ConicSector)
    (hψ_sheaf : ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V → f1IsStructuredLocalAuto V ψ) :
    ∃ P : F1ZSym,
      f1ZIsFormalAnalytic 0 U P ∧
      f1FirstUnitClass U P ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
      f1ZEqOn U (f1ZAdjoint 0 P) (f1NormUnitInv P) ∧
      (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
        f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P))) ∧
      (∀ P' : F1ZSym,
        f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
        (∀ i : Fin 3,
          f1ZEqOn U (ψ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
        f1ZEqOn U P' P) ∧
      (∀ G : F1ZSym, f1ZIsFormalAnalytic 0 U G → f1FirstUnitClass U G →
        f1ModFNeg2 U (ψ G) G) := by
  have hψU : f1IsStructuredLocalAuto U ψ := hψ_sheaf U subset_rfl hU hUc
  -- Step 1: Δ_i = ψ(y_i) - y_i ∈ F_{-2}, self-adjoint, formal-analytic
  let Δ : Fin 3 → F1ZSym := fun i => f1ZSub (ψ (f1ZCoordY i)) (f1ZCoordY i)
  have hY_f : ∀ i : Fin 3, f1ZIsFormalAnalytic 0 U (f1ZCoordY i) := fun i => s3ZCoordY_formal i hU hUc
  have hψY_f : ∀ i : Fin 3, f1ZIsFormalAnalytic 0 U (ψ (f1ZCoordY i)) := fun i =>
    (hψU.2.2.2.2.2.2.1 0 (f1ZCoordY i) (hY_f i)).1
  have hΔ_f0 : ∀ i : Fin 3, f1ZIsFormalAnalytic 0 U (Δ i) := fun i => s3Formal_sub (hψY_f i) (hY_f i)
  have hΔ_sa0 : ∀ i : Fin 3, f1ZEqOn U (f1ZAdjoint 0 (Δ i)) (Δ i) := by
    intro i d q hq
    have h1 := s3ZAdjoint_sub (hψY_f i) (hY_f i) d q hq
    have h2 : f1ZEqOn U (f1ZAdjoint 0 (ψ (f1ZCoordY i))) (ψ (f1ZCoordY i)) := fun e z hz =>
      ((hψU.2.2.2.2.2.2.2.2 0 (f1ZCoordY i) (hY_f i) e z hz).symm).trans
        (hψU.2.2.1 _ _ (s3ZCoordY_selfAdjoint i) e z hz)
    rw [h1]
    unfold f1ZSub
    rw [h2 d q hq, s3ZCoordY_selfAdjoint i d q hq]; rfl
  have hΔ_fil : ∀ i : Fin 3, f1InFiltration (-2) U (Δ i) := by
    intro i d hd q hq
    by_cases hgt0 : 0 < d
    · exact (hΔ_f0 i).2.2.1 d hgt0 q hq
    · by_cases hd0 : d = 0
      · subst hd0
        unfold Δ f1ZSub
        have hpr := (hψU.2.2.2.2.2.2.1 0 (f1ZCoordY i) (hY_f i)).2 q hq
        exact sub_eq_zero.mpr hpr
      · have hd1 : d = -1 := by omega
        subst hd1
        have hΔ_f1 : f1ZIsFormalAnalytic (-1) U (Δ i) := by
          refine ⟨hU, hUc, fun e he z hz => ?_, fun r => ?_⟩
          · by_cases he0 : e = 0
            · subst he0
              unfold Δ f1ZSub
              exact sub_eq_zero.mpr ((hψU.2.2.2.2.2.2.1 0 (f1ZCoordY i) (hY_f i)).2 z hz)
            · exact (hΔ_f0 i).2.2.1 e (by omega) z hz
          · have heq : (-1 : ℤ) - r = 0 - ((r + 1 : ℕ) : ℤ) := by omega
            rw [heq]; exact (hΔ_f0 i).2.2.2 (r + 1)
        have hsa1 : f1ZEqOn U (f1ZAdjoint (-1) (Δ i)) (Δ i) := fun e z hz =>
          (s3ZAdjoint_order_indep hF1 (by omega : (-1 : ℤ) ≤ 0) hΔ_f1 e z hz).symm.trans (hΔ_sa0 i e z hz)
        have hp1 := s3ZAdjoint_principal hΔ_f1 hq
        have hp2 : f1Principal (-1) (f1ZAdjoint (-1) (Δ i)) q = f1Principal (-1) (Δ i) q := hsa1 (-1) q hq
        rw [hp2, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num] at hp1
        have h0 : (2 : ℂ) * Δ i (-1) q.1 q.2 = 0 := by
          change (2 : ℂ) * f1Principal (-1) (Δ i) q = 0
          linear_combination hp1
        exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hΔ_f2 : ∀ i : Fin 3, f1ZIsFormalAnalytic (-2) U (Δ i) := by
    intro i
    refine ⟨hU, hUc, hΔ_fil i, fun r => ?_⟩
    have heq : (-2 : ℤ) - r = 0 - ((r + 2 : ℕ) : ℤ) := by omega
    rw [heq]; exact (hΔ_f0 i).2.2.2 (r + 2)
  -- Step 2: [ψ(y_i), ψ(y_j)] = 0 on U
  have hψY_comm : ∀ i j : Fin 3,
      f1ZEqOn U (f1ZProd 0 0 (ψ (f1ZCoordY i)) (ψ (f1ZCoordY j)))
        (f1ZProd 0 0 (ψ (f1ZCoordY j)) (ψ (f1ZCoordY i))) := by
    intro i j d q hq
    have hc0 : f1ZEqOn U (f1ZProd 0 0 (f1ZCoordY i) (f1ZCoordY j))
        (f1ZProd 0 0 (f1ZCoordY j) (f1ZCoordY i)) := fun e z hz => by
      rw [s3ZProd_coordY_left i (hY_f j).2.2.1 e hz, s3ZProd_coordY_left j (hY_f i).2.2.1 e hz]
      cases e with
      | ofNat n =>
        cases n with
        | zero => simp [f1ZCoordY, f1OfDrop, f1DropQ0]; ring
        | succ n =>
          have hgt : (0 : ℤ) < Int.ofNat (n + 1) := by change (0 : ℤ) < ((n + 1 : ℕ) : ℤ); omega
          rw [(hY_f j).2.2.1 _ hgt z hz, (hY_f i).2.2.1 _ hgt z hz]; ring
      | negSucc n =>
        have hlt : Int.negSucc n ≤ 0 := Int.le_of_lt (Int.negSucc_lt_zero n)
        have hto : (0 - Int.negSucc n).toNat = n + 1 := by change (0 - (-(n + 1 : ℤ))).toNat = n + 1; omega
        unfold f1ZCoordY f1OfDrop; rw [ite_eq_left hlt, hto]; simp [f1DropQ0]
    calc
      f1ZProd 0 0 (ψ (f1ZCoordY i)) (ψ (f1ZCoordY j)) d q.1 q.2
          = ψ (f1ZProd 0 0 (f1ZCoordY i) (f1ZCoordY j)) d q.1 q.2 :=
          (hψU.2.2.2.2.2.2.2.1 0 0 _ _ (hY_f i) (hY_f j) d q hq).symm
      _ = ψ (f1ZProd 0 0 (f1ZCoordY j) (f1ZCoordY i)) d q.1 q.2 :=
          hψU.2.2.1 _ _ hc0 d q hq
      _ = f1ZProd 0 0 (ψ (f1ZCoordY j)) (ψ (f1ZCoordY i)) d q.1 q.2 :=
          hψU.2.2.2.2.2.2.2.1 0 0 _ _ (hY_f j) (hY_f i) d q hq
  -- Step 3: Build P = s3EulerInnerUnit Δ and prove formal analyticity + [P, y_j] = Δ_j ∘ P
  let P : F1ZSym := s3EulerInnerUnit Δ
  have hstab : ∀ r k, k ≤ r → s3EulerPrefix Δ r k = s3EulerPrefix Δ k k := by
    intro r; induction r with
    | zero => intro k hk; have : k = 0 := (by omega); subst this; rfl
    | succ r ih =>
      intro k hk
      by_cases hkr : k ≤ r
      · ext y p; conv_lhs => unfold s3EulerPrefix
        dsimp only; rw [ite_eq_left hkr]
        exact congrFun (congrFun (ih k hkr) y) p
      · have : k = r + 1 := (by omega); subst this; rfl
  have hpref_ana : ∀ r k,
      AnalyticOnNhd ℂ (f1Piece (s3EulerPrefix Δ r) k) U ∧
      f1IsHomog (0 - k) U (f1Piece (s3EulerPrefix Δ r) k) := by
    intro r; induction r with
    | zero =>
      intro k; cases k with
      | zero =>
        have hEq : f1Piece (s3EulerPrefix Δ 0) 0 = fun _ => 1 := by
          ext z; simp [f1Piece, s3EulerPrefix, f1DropOne]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
      | succ k =>
        have hEq : f1Piece (s3EulerPrefix Δ 0) (k + 1) = fun _ => 0 := by
          ext z; simp [f1Piece, s3EulerPrefix, f1DropOne]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩
    | succ r ih =>
      intro k
      by_cases hkr : k ≤ r
      · have hEq : f1Piece (s3EulerPrefix Δ (r + 1)) k = f1Piece (s3EulerPrefix Δ r) k :=
          funext fun z => ite_eq_left hkr
        rw [hEq]; exact ih k
      · by_cases hkeq : k = r + 1
        · subst hkeq
          have hEq : f1Piece (s3EulerPrefix Δ (r + 1)) (r + 1) =
              fun z => -((r + 1 : ℂ))⁻¹ *
                ∑ i : Fin 3, z.2 i * f1Piece (f1DropProd (f1ToDrop (-2) (Δ i)) (s3EulerPrefix Δ r)) r z := by
            ext z; simp [f1Piece, s3EulerPrefix]
          rw [hEq]
          have hterm : ∀ i : Fin 3,
              AnalyticOnNhd ℂ (fun z => z.2 i * f1Piece (f1DropProd (f1ToDrop (-2) (Δ i)) (s3EulerPrefix Δ r)) r z) U ∧
              f1IsHomog (0 - ((r + 1 : ℕ) : ℤ)) U
                (fun z => z.2 i * f1Piece (f1DropProd (f1ToDrop (-2) (Δ i)) (s3EulerPrefix Δ r)) r z) := by
            intro i
            have hΔt := s3DropTrunc_isAnalytic r (-2) hU hUc (s3Formal_toDrop (hΔ_f2 i))
            have hPt := s3DropTrunc_isAnalytic r 0 hU hUc ih
            have hprod := (hF1.1 U (-2) 0 (-2) _ _ _ hΔt hPt hΔt).2.2.2
            have htr : f1Piece (f1DropProd (f1ToDrop (-2) (Δ i)) (s3EulerPrefix Δ r)) r =
                f1Piece (f1DropProd (s3DropTrunc r (f1ToDrop (-2) (Δ i))) (s3DropTrunc r (s3EulerPrefix Δ r))) r :=
              funext fun z => s3DropProd_trunc r r (le_refl r) _ _ z.1 z.2
            rw [htr]
            have h0 := hprod.2.2.1 r
            refine ⟨s3AnaMul (s3AnaCoordP i U) h0.1, fun q hq c hc => ?_⟩
            dsimp only
            rw [Pi.smul_apply, smul_eq_mul, h0.2 q hq c hc]
            have hzpow : c * c ^ (-2 + 0 - (r : ℤ)) = c ^ (0 - ((r + 1 : ℕ) : ℤ)) := by
              rw [← zpow_one_add₀ hc]; congr 1; omega
            linear_combination (q.2 i * f1Piece
              (f1DropProd (s3DropTrunc r (f1ToDrop (-2) (Δ i))) (s3DropTrunc r (s3EulerPrefix Δ r))) r q) * hzpow
          refine ⟨s3AnaMul analyticOnNhd_const (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (hterm i).1),
            fun q hq c hc => ?_⟩
          dsimp only
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hhi := (hterm i).2 q hq c hc; dsimp only at hhi; rw [hhi]; ring
        · have hEq : f1Piece (s3EulerPrefix Δ (r + 1)) k = fun _ => 0 := by
            ext z; unfold f1Piece s3EulerPrefix; dsimp only; rw [ite_eq_right hkr, ite_eq_right hkeq]
          rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by ring⟩
  have hP_f : f1ZIsFormalAnalytic 0 U P := by
    refine ⟨hU, hUc, fun d hd _ _ => ite_eq_right (by omega), fun r => ?_⟩
    have hEq : f1ZPiece P (0 - r) = f1Piece (s3EulerPrefix Δ r) r := by
      ext z
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
      simp only [f1ZPiece, P, s3EulerInnerUnit, f1OfDrop, ite_eq_left hle, hto, s3EulerInnerDrop, f1Piece]
    rw [hEq]; exact hpref_ana r r
  have hP1 : f1FirstUnitClass U P := ⟨hP_f.2.2.1, fun _ _ => by
    simp [P, s3EulerInnerUnit, f1OfDrop, s3EulerInnerDrop, s3EulerPrefix, f1DropOne]⟩
  -- Key inductive proof that [P, y_j] = Δ_j ∘ P at every degree d:
  have hP_drop_eq : ∀ r, f1Piece (f1ToDrop 0 P) r = f1Piece (s3EulerInnerDrop Δ) r := fun r => by
    ext z
    have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
    have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
    simp only [f1Piece, f1ToDrop, P, s3EulerInnerUnit, f1OfDrop, ite_eq_left hle, hto]
  have hΔP_pref : ∀ i r,
      f1Piece (f1DropProd (f1ToDrop (-2) (Δ i)) (s3EulerPrefix Δ r)) r =
      f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(r + 2 : ℤ)) := by
    intro i r; ext z
    have hle : -(r + 2 : ℤ) ≤ -2 + 0 := by omega
    have hto : (-2 + 0 - -(r + 2 : ℤ)).toNat = r := by omega
    simp only [f1Piece, f1ZPiece, f1ZProd, f1OfDrop, ite_eq_left hle, hto]
    unfold f1DropProd
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hbr : b ≤ r := by have := Finset.mem_range.mp hb; omega
    have hEq : f1Piece (s3EulerPrefix Δ r) b = f1Piece (f1ToDrop 0 P) b := by
      rw [hP_drop_eq b]; ext w; exact congrFun (congrFun (hstab r b hbr) w.1) w.2
    rw [hEq]
  have hcomm_ind : ∀ k : ℕ, ∀ j : Fin 3, ∀ d : ℤ, -(k + 1 : ℤ) ≤ d →
      ∀ q ∈ U, f1ZComm 0 0 P (f1ZCoordY j) d q.1 q.2 = f1ZProd (-2) 0 (Δ j) P d q.1 q.2 := by
    intro k; induction k with
    | zero =>
      intro j d hd q hq
      have hR : f1ZProd (-2) 0 (Δ j) P d q.1 q.2 = 0 :=
        (s3ZProd_formalAnalytic hF1 (hΔ_f2 j) hP_f).2.2.1 d (by omega) q hq
      rw [hR, s3ZComm_coordY j hP_f d hq]
      by_cases hd0 : d + 1 = 0
      · have hconst : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 1) U := fun z hz => by
          rw [hd0]; exact hP1.2 z hz
        rw [s3DP_congr j hU hconst hq, s3DP_const]
      · have hconst : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 0) U := fun z hz =>
          hP_f.2.2.1 (d + 1) (by omega) z hz
        rw [s3DP_congr j hU hconst hq, s3DP_const]
    | succ k ih =>
      intro j d hd q hq
      by_cases hgt : -(k + 1 : ℤ) ≤ d
      · exact ih j d hgt q hq
      · have hdeq : d = -(k + 2 : ℤ) := by omega
        subst hdeq
        -- First show integrability: ∂_{p_j}(Δ_i ∘ P)_{-(k+2)} = ∂_{p_i}(Δ_j ∘ P)_{-(k+2)} on U!
        have hinteg : ∀ i : Fin 3, ∀ z ∈ U,
            f1DP j (f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ))) z =
            f1DP i (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) z := by
          intro i z hz
          -- Write ∂_{p_j}(Δ_i ∘ P)_{-(k+2)} = ([Δ_i ∘ P, y_j])_{-(k+3)}
          have h1 : f1DP j (f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ))) z =
              f1ZComm (-2) 0 (f1ZProd (-2) 0 (Δ i) P) (f1ZCoordY j) (-(k + 3 : ℤ)) z.1 z.2 := by
            have hc := s3ZComm_coordY j (s3ZProd_formalAnalytic hF1 (hΔ_f2 i) hP_f) (-(k + 3 : ℤ)) hz
            rw [show -(k + 3 : ℤ) + 1 = -(k + 2 : ℤ) by omega] at hc
            exact hc.symm
          have h2 : f1DP i (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) z =
              f1ZComm (-2) 0 (f1ZProd (-2) 0 (Δ j) P) (f1ZCoordY i) (-(k + 3 : ℤ)) z.1 z.2 := by
            have hc := s3ZComm_coordY i (s3ZProd_formalAnalytic hF1 (hΔ_f2 j) hP_f) (-(k + 3 : ℤ)) hz
            rw [show -(k + 3 : ℤ) + 1 = -(k + 2 : ℤ) by omega] at hc
            exact hc.symm
          -- Expand [Δ_i ∘ P, y_j] = [Δ_i, y_j] ∘ P + Δ_i ∘ [P, y_j]
          have hleib : ∀ a b : Fin 3,
              f1ZComm (-2) 0 (f1ZProd (-2) 0 (Δ a) P) (f1ZCoordY b) (-(k + 3 : ℤ)) z.1 z.2 =
              f1ZProd (-2) 0 (f1ZComm (-2) 0 (Δ a) (f1ZCoordY b)) P (-(k + 3 : ℤ)) z.1 z.2 +
              f1ZProd (-2) 0 (Δ a) (f1ZComm 0 0 P (f1ZCoordY b)) (-(k + 3 : ℤ)) z.1 z.2 := by
            intro a b
            have hA := hΔ_f2 a; have hYb := hY_f b
            have h1' := s3ZProd_assoc hF1 hA hP_f hYb (-(k + 3 : ℤ)) z hz
            have h2' := s3ZProd_assoc hF1 hYb hA hP_f (-(k + 3 : ℤ)) z hz
            have h3' := s3ZProd_assoc hF1 hA hYb hP_f (-(k + 3 : ℤ)) z hz
            simp only [add_zero, zero_add] at h1' h2' h3'
            have hAYb : f1ZIsFormalAnalytic (-2) U (f1ZProd (-2) 0 (Δ a) (f1ZCoordY b)) := by
              simpa only [add_zero] using s3ZProd_formalAnalytic hF1 hA hYb
            have hYbA : f1ZIsFormalAnalytic (-2) U (f1ZProd 0 (-2) (f1ZCoordY b) (Δ a)) := by
              simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hYb hA
            have hPYb : f1ZIsFormalAnalytic 0 U (f1ZProd 0 0 P (f1ZCoordY b)) := by
              simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hP_f hYb
            have hYbP : f1ZIsFormalAnalytic 0 U (f1ZProd 0 0 (f1ZCoordY b) P) := by
              simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hYb hP_f
            have h4' := s3ZProd_sub_left (n := 0) (Q := P) hAYb hYbA (-(k + 3 : ℤ)) z hz
            have h5' := s3ZProd_sub_right (m := -2) (P := Δ a) hPYb hYbP (-(k + 3 : ℤ)) z hz
            have hord : f1ZProd 0 (-2) (f1ZCoordY b) (f1ZProd (-2) 0 (Δ a) P) (-(k + 3 : ℤ)) z.1 z.2 =
                f1ZProd (-2) 0 (f1ZProd 0 (-2) (f1ZCoordY b) (Δ a)) P (-(k + 3 : ℤ)) z.1 z.2 := h2'.symm
            unfold f1ZComm f1ZSub at h4' h5' ⊢
            rw [h1', hord, h4', h5', h3']
            ring
          -- Because Δ_a ∈ F_{-2}, Δ_a ∘ [P, y_b] at degree -(k+3) only reads [P, y_b] at degrees ≥ -(k+1),
          -- where the induction hypothesis ih gives [P, y_b] = Δ_b ∘ P!
          have hsub_ih : ∀ a b : Fin 3,
              f1ZProd (-2) 0 (Δ a) (f1ZComm 0 0 P (f1ZCoordY b)) (-(k + 3 : ℤ)) z.1 z.2 =
              f1ZProd (-2) (-2) (Δ a) (f1ZProd (-2) 0 (Δ b) P) (-(k + 3 : ℤ)) z.1 z.2 := by
            intro a b
            have hord := s3ZProd_order_indep hF1 (le_refl (-2 : ℤ)) (by omega : (-2 : ℤ) ≤ 0)
              (hΔ_f2 a) (s3ZProd_formalAnalytic hF1 (hΔ_f2 b) hP_f) (-(k + 3 : ℤ)) z hz
            rw [← hord]
            change (if -(k + 3 : ℤ) ≤ -2 + 0 then
                f1DropProd (f1ToDrop (-2) (Δ a)) (f1ToDrop 0 (f1ZComm 0 0 P (f1ZCoordY b))) (-2 + 0 - -(k + 3 : ℤ)).toNat z.1 z.2
              else 0) = (if -(k + 3 : ℤ) ≤ -2 + 0 then
                f1DropProd (f1ToDrop (-2) (Δ a)) (f1ToDrop 0 (f1ZProd (-2) 0 (Δ b) P)) (-2 + 0 - -(k + 3 : ℤ)).toNat z.1 z.2
              else 0)
            have hle : -(k + 3 : ℤ) ≤ -2 + 0 := by omega
            have hto : (-2 + 0 - -(k + 3 : ℤ)).toNat = k + 1 := by omega
            rw [ite_eq_left hle, ite_eq_left hle, hto]
            unfold f1DropProd f1MultiSum
            refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
              Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
            have hsk : s ≤ k + 1 := by have := Finset.mem_range.mp hs; omega
            dsimp only; simp only [Prod.mk.eta]
            have hEqY : Set.EqOn (f1Piece (f1ToDrop 0 (f1ZComm 0 0 P (f1ZCoordY b))) s)
                (f1Piece (f1ToDrop 0 (f1ZProd (-2) 0 (Δ b) P)) s) U :=
              fun w hw => ih b (0 - s) (by omega) w hw
            rw [s3IterY_congr _ hU hEqY hz]
          -- Combine: LHS - RHS = ([ψ(y_i), ψ(y_j)] ∘ P)_{-(k+3)} = 0!
          have hzero : f1ZProd (-2) 0 (f1ZComm (-2) 0 (Δ i) (f1ZCoordY j)) P (-(k + 3 : ℤ)) z.1 z.2 +
              f1ZProd (-2) (-2) (Δ i) (f1ZProd (-2) 0 (Δ j) P) (-(k + 3 : ℤ)) z.1 z.2 -
              (f1ZProd (-2) 0 (f1ZComm (-2) 0 (Δ j) (f1ZCoordY i)) P (-(k + 3 : ℤ)) z.1 z.2 +
               f1ZProd (-2) (-2) (Δ j) (f1ZProd (-2) 0 (Δ i) P) (-(k + 3 : ℤ)) z.1 z.2) = 0 := by
            -- Rewrite everything in order-0 products with P via s3ZProd_order_indep & assoc!
            have hΔi0 : f1ZIsFormalAnalytic 0 U (Δ i) := s3Formal_of_le (by omega) (hΔ_f2 i)
            have hΔj0 : f1ZIsFormalAnalytic 0 U (Δ j) := s3Formal_of_le (by omega) (hΔ_f2 j)
            have hCij : f1ZEqOn U (f1ZComm (-2) 0 (Δ i) (f1ZCoordY j)) (f1ZComm 0 0 (Δ i) (f1ZCoordY j)) :=
              fun e w hw => by
                unfold f1ZComm f1ZSub
                rw [s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (le_refl 0) (hΔ_f2 i) (hY_f j) e w hw,
                    s3ZProd_order_indep hF1 (le_refl 0) (by omega : (-2 : ℤ) ≤ 0) (hY_f j) (hΔ_f2 i) e w hw]
            have hCji : f1ZEqOn U (f1ZComm (-2) 0 (Δ j) (f1ZCoordY i)) (f1ZComm 0 0 (Δ j) (f1ZCoordY i)) :=
              fun e w hw => by
                unfold f1ZComm f1ZSub
                rw [s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (le_refl 0) (hΔ_f2 j) (hY_f i) e w hw,
                    s3ZProd_order_indep hF1 (le_refl 0) (by omega : (-2 : ℤ) ≤ 0) (hY_f i) (hΔ_f2 j) e w hw]
            have hA1 : f1ZProd (-2) 0 (f1ZComm (-2) 0 (Δ i) (f1ZCoordY j)) P (-(k + 3 : ℤ)) z.1 z.2 =
                f1ZProd 0 0 (f1ZComm 0 0 (Δ i) (f1ZCoordY j)) P (-(k + 3 : ℤ)) z.1 z.2 := by
              have hYjΔ : f1ZIsFormalAnalytic (-2 + 0) U (f1ZProd 0 (-2) (f1ZCoordY j) (Δ i)) := by
                rw [add_comm (-2 : ℤ) 0]; exact s3ZProd_formalAnalytic hF1 (hY_f j) (hΔ_f2 i)
              have hCf := s3Formal_sub (s3ZProd_formalAnalytic hF1 (hΔ_f2 i) (hY_f j)) hYjΔ
              exact (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (le_refl 0) hCf hP_f _ z hz).symm.trans
                (s3ZProd_congr hU 0 0 hCij (fun _ _ _ => rfl) _ z hz)
            have hA2 : f1ZProd (-2) 0 (f1ZComm (-2) 0 (Δ j) (f1ZCoordY i)) P (-(k + 3 : ℤ)) z.1 z.2 =
                f1ZProd 0 0 (f1ZComm 0 0 (Δ j) (f1ZCoordY i)) P (-(k + 3 : ℤ)) z.1 z.2 := by
              have hYiΔ : f1ZIsFormalAnalytic (-2 + 0) U (f1ZProd 0 (-2) (f1ZCoordY i) (Δ j)) := by
                rw [add_comm (-2 : ℤ) 0]; exact s3ZProd_formalAnalytic hF1 (hY_f i) (hΔ_f2 j)
              have hCf := s3Formal_sub (s3ZProd_formalAnalytic hF1 (hΔ_f2 j) (hY_f i)) hYiΔ
              exact (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (le_refl 0) hCf hP_f _ z hz).symm.trans
                (s3ZProd_congr hU 0 0 hCji (fun _ _ _ => rfl) _ z hz)
            have hA3 : f1ZProd (-2) (-2) (Δ i) (f1ZProd (-2) 0 (Δ j) P) (-(k + 3 : ℤ)) z.1 z.2 =
                f1ZProd 0 0 (f1ZProd 0 0 (Δ i) (Δ j)) P (-(k + 3 : ℤ)) z.1 z.2 := by
              have h1' : f1ZProd (-2) (-2) (Δ i) (f1ZProd (-2) 0 (Δ j) P) (-(k + 3 : ℤ)) z.1 z.2 =
                  f1ZProd (-2 + -2) 0 (f1ZProd (-2) (-2) (Δ i) (Δ j)) P (-(k + 3 : ℤ)) z.1 z.2 := by
                simpa only [add_zero] using (s3ZProd_assoc hF1 (hΔ_f2 i) (hΔ_f2 j) hP_f (-(k + 3 : ℤ)) z hz).symm
              have h2' := (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) + -2 ≤ 0) (le_refl 0)
                (s3ZProd_formalAnalytic hF1 (hΔ_f2 i) (hΔ_f2 j)) hP_f (-(k + 3 : ℤ)) z hz).symm
              have h3' := s3ZProd_congr hU 0 0 (Q₁ := P) (Q₂ := P)
                (fun e w hw => (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (by omega : (-2 : ℤ) ≤ 0)
                  (hΔ_f2 i) (hΔ_f2 j) e w hw).symm) (fun _ _ _ => rfl) (-(k + 3 : ℤ)) z hz
              exact h1'.trans (h2'.trans h3')
            have hA4 : f1ZProd (-2) (-2) (Δ j) (f1ZProd (-2) 0 (Δ i) P) (-(k + 3 : ℤ)) z.1 z.2 =
                f1ZProd 0 0 (f1ZProd 0 0 (Δ j) (Δ i)) P (-(k + 3 : ℤ)) z.1 z.2 := by
              have h1' : f1ZProd (-2) (-2) (Δ j) (f1ZProd (-2) 0 (Δ i) P) (-(k + 3 : ℤ)) z.1 z.2 =
                  f1ZProd (-2 + -2) 0 (f1ZProd (-2) (-2) (Δ j) (Δ i)) P (-(k + 3 : ℤ)) z.1 z.2 := by
                simpa only [add_zero] using (s3ZProd_assoc hF1 (hΔ_f2 j) (hΔ_f2 i) hP_f (-(k + 3 : ℤ)) z hz).symm
              have h2' := (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) + -2 ≤ 0) (le_refl 0)
                (s3ZProd_formalAnalytic hF1 (hΔ_f2 j) (hΔ_f2 i)) hP_f (-(k + 3 : ℤ)) z hz).symm
              have h3' := s3ZProd_congr hU 0 0 (Q₁ := P) (Q₂ := P)
                (fun e w hw => (s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (by omega : (-2 : ℤ) ≤ 0)
                  (hΔ_f2 j) (hΔ_f2 i) e w hw).symm) (fun _ _ _ => rfl) (-(k + 3 : ℤ)) z hz
              exact h1'.trans (h2'.trans h3')
            rw [hA1, hA2, hA3, hA4]
            -- Now identify the combination with [ψ(y_i), ψ(y_j)] ∘ P!
            have hψ_split : ∀ a : Fin 3, f1ZEqOn U (ψ (f1ZCoordY a)) (f1ZAdd (f1ZCoordY a) (Δ a)) :=
              fun a e w _ => by simp [f1ZAdd, Δ, f1ZSub]
            have hprod_ij : f1ZEqOn U (f1ZProd 0 0 (ψ (f1ZCoordY i)) (ψ (f1ZCoordY j)))
                (f1ZAdd (f1ZAdd (f1ZProd 0 0 (f1ZCoordY i) (f1ZCoordY j)) (f1ZProd 0 0 (f1ZCoordY i) (Δ j)))
                  (f1ZAdd (f1ZProd 0 0 (Δ i) (f1ZCoordY j)) (f1ZProd 0 0 (Δ i) (Δ j)))) := fun e w hw => by
              have s1 := s3ZProd_congr hU 0 0 (hψ_split i) (hψ_split j) e w hw
              have s2 := s3ZProd_add_left (n := 0) (hY_f i) hΔi0 (Q := f1ZAdd (f1ZCoordY j) (Δ j)) e w hw
              have s3 := s3ZProd_add_right (m := 0) (hY_f j) hΔj0 (P := f1ZCoordY i) e w hw
              have s4 := s3ZProd_add_right (m := 0) (hY_f j) hΔj0 (P := Δ i) e w hw
              rw [s1, s2]
              change f1ZProd 0 0 (f1ZCoordY i) (f1ZAdd (f1ZCoordY j) (Δ j)) e w.1 w.2 +
                f1ZProd 0 0 (Δ i) (f1ZAdd (f1ZCoordY j) (Δ j)) e w.1 w.2 = _
              rw [s3, s4]; rfl
            have hprod_ji : f1ZEqOn U (f1ZProd 0 0 (ψ (f1ZCoordY j)) (ψ (f1ZCoordY i)))
                (f1ZAdd (f1ZAdd (f1ZProd 0 0 (f1ZCoordY j) (f1ZCoordY i)) (f1ZProd 0 0 (f1ZCoordY j) (Δ i)))
                  (f1ZAdd (f1ZProd 0 0 (Δ j) (f1ZCoordY i)) (f1ZProd 0 0 (Δ j) (Δ i)))) := fun e w hw => by
              have s1 := s3ZProd_congr hU 0 0 (hψ_split j) (hψ_split i) e w hw
              have s2 := s3ZProd_add_left (n := 0) (hY_f j) hΔj0 (Q := f1ZAdd (f1ZCoordY i) (Δ i)) e w hw
              have s3 := s3ZProd_add_right (m := 0) (hY_f i) hΔi0 (P := f1ZCoordY j) e w hw
              have s4 := s3ZProd_add_right (m := 0) (hY_f i) hΔi0 (P := Δ j) e w hw
              rw [s1, s2]
              change f1ZProd 0 0 (f1ZCoordY j) (f1ZAdd (f1ZCoordY i) (Δ i)) e w.1 w.2 +
                f1ZProd 0 0 (Δ j) (f1ZAdd (f1ZCoordY i) (Δ i)) e w.1 w.2 = _
              rw [s3, s4]; rfl
            have hYcomm : f1ZEqOn U (f1ZProd 0 0 (f1ZCoordY i) (f1ZCoordY j))
                (f1ZProd 0 0 (f1ZCoordY j) (f1ZCoordY i)) := fun e w hw => by
              rw [s3ZProd_coordY_left i (hY_f j).2.2.1 e hw, s3ZProd_coordY_left j (hY_f i).2.2.1 e hw]
              cases e with
              | ofNat n => cases n with
                | zero => simp [f1ZCoordY, f1OfDrop, f1DropQ0]; ring
                | succ n =>
                  have hgt : (0 : ℤ) < Int.ofNat (n + 1) := by change (0 : ℤ) < ((n + 1 : ℕ) : ℤ); omega
                  rw [(hY_f j).2.2.1 _ hgt w hw, (hY_f i).2.2.1 _ hgt w hw]; ring
              | negSucc n =>
                have hlt : Int.negSucc n ≤ 0 := Int.le_of_lt (Int.negSucc_lt_zero n)
                have hto : (0 - Int.negSucc n).toNat = n + 1 := by change (0 - (-(n + 1 : ℤ))).toNat = n + 1; omega
                unfold f1ZCoordY f1OfDrop; rw [ite_eq_left hlt, hto]; simp [f1DropQ0]
            have hcomb0 : f1ZEqOn U
                (f1ZSub (f1ZAdd (f1ZComm 0 0 (Δ i) (f1ZCoordY j)) (f1ZProd 0 0 (Δ i) (Δ j)))
                  (f1ZAdd (f1ZComm 0 0 (Δ j) (f1ZCoordY i)) (f1ZProd 0 0 (Δ j) (Δ i))))
                f1ZZero := fun e w hw => by
              have h0 := hψY_comm i j e w hw
              rw [hprod_ij e w hw, hprod_ji e w hw] at h0
              simp only [f1ZAdd] at h0
              have hy0 := hYcomm e w hw
              simp only [f1ZSub, f1ZAdd, f1ZComm, f1ZZero]
              linear_combination h0 - hy0
            have hP0 := s3ZProd_congr hU 0 0 (Q₁ := P) (Q₂ := P) hcomb0 (fun _ _ _ => rfl) (-(k + 3 : ℤ)) z hz
            have hzprod : f1ZProd 0 0 f1ZZero P (-(k + 3 : ℤ)) z.1 z.2 = 0 := by
              unfold f1ZProd f1OfDrop
              split_ifs
              · unfold f1DropProd f1MultiSum
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
                  Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                have hEq : f1Piece (f1ToDrop 0 f1ZZero) r = fun _ => 0 := rfl
                dsimp only; rw [hEq, s3IterP_const]; split_ifs <;> ring
              · rfl
            have hfL1 : f1ZIsFormalAnalytic 0 U (f1ZComm 0 0 (Δ i) (f1ZCoordY j)) := by
              change f1ZIsFormalAnalytic 0 U (f1ZSub (f1ZProd 0 0 (Δ i) (f1ZCoordY j)) (f1ZProd 0 0 (f1ZCoordY j) (Δ i)))
              simpa only [add_zero] using
                s3Formal_sub (s3ZProd_formalAnalytic hF1 hΔi0 (hY_f j)) (s3ZProd_formalAnalytic hF1 (hY_f j) hΔi0)
            have hfL2 : f1ZIsFormalAnalytic 0 U (f1ZProd 0 0 (Δ i) (Δ j)) := by
              simpa only [add_zero] using s3ZProd_formalAnalytic hF1 hΔi0 hΔj0
            have hfR1 : f1ZIsFormalAnalytic 0 U (f1ZComm 0 0 (Δ j) (f1ZCoordY i)) := by
              change f1ZIsFormalAnalytic 0 U (f1ZSub (f1ZProd 0 0 (Δ j) (f1ZCoordY i)) (f1ZProd 0 0 (f1ZCoordY i) (Δ j)))
              simpa only [add_zero] using
                s3Formal_sub (s3ZProd_formalAnalytic hF1 hΔj0 (hY_f i)) (s3ZProd_formalAnalytic hF1 (hY_f i) hΔj0)
            have hfR2 : f1ZIsFormalAnalytic 0 U (f1ZProd 0 0 (Δ j) (Δ i)) := by
              simpa only [add_zero] using s3ZProd_formalAnalytic hF1 hΔj0 hΔi0
            rw [hzprod, s3ZProd_sub_left (s3Formal_add hfL1 hfL2) (s3Formal_add hfR1 hfR2) _ z hz] at hP0
            change f1ZProd 0 0 (f1ZAdd (f1ZComm 0 0 (Δ i) (f1ZCoordY j)) (f1ZProd 0 0 (Δ i) (Δ j))) P (-(k + 3 : ℤ)) z.1 z.2 -
              f1ZProd 0 0 (f1ZAdd (f1ZComm 0 0 (Δ j) (f1ZCoordY i)) (f1ZProd 0 0 (Δ j) (Δ i))) P (-(k + 3 : ℤ)) z.1 z.2 = 0 at hP0
            rw [s3ZProd_add_left hfL1 hfL2 _ z hz, s3ZProd_add_left hfR1 hfR2 _ z hz] at hP0
            exact hP0
          rw [h1, h2, hleib i j, hleib j i, hsub_ih i j, hsub_ih j i]
          exact sub_eq_zero.mp hzero
        -- Now differentiate P_{-(k+1)} = -(k+1)⁻¹ ∑_i p_i (Δ_i ∘ P)_{-(k+2)} with respect to p_j!
        rw [s3ZComm_coordY j hP_f (-(k + 2 : ℤ)) hq, show -(k + 2 : ℤ) + 1 = -(k + 1 : ℤ) by omega]
        have hP_formula : f1ZPiece P (-(k + 1 : ℤ)) =
            fun z => -((k + 1 : ℂ))⁻¹ *
              ∑ i : Fin 3, z.2 i * f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ)) z := by
          ext z
          have hle : -(k + 1 : ℤ) ≤ 0 := by omega
          have hto : (0 - -(k + 1 : ℤ)).toNat = k + 1 := by omega
          simp only [f1ZPiece, P, s3EulerInnerUnit, f1OfDrop, ite_eq_left hle, hto,
            s3EulerInnerDrop, s3EulerPrefix, show ¬ (k + 1 ≤ k) by omega, ite_false, ite_true]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact congrFun (hΔP_pref i k) z
        rw [hP_formula]
        have hterm_ana : ∀ i : Fin 3, AnalyticOnNhd ℂ
            (fun z => z.2 i * f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ)) z) U := fun i => by
          have hprod := s3ZProd_formalAnalytic hF1 (hΔ_f2 i) hP_f
          have hEq : (-2 + 0 : ℤ) - (k : ℤ) = -(k + 2 : ℤ) := by omega
          refine s3AnaMul (s3AnaCoordP i U) ?_
          rw [← hEq]; exact (hprod.2.2.2 k).1
        rw [s3DP_smul j _ (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => hterm_ana i) hq,
            s3DP_finset_sum Finset.univ j _ (fun i _ => hterm_ana i) hq]
        have hterm_dp : ∀ i : Fin 3,
            f1DP j (fun z => z.2 i * f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ)) z) q =
            (if i = j then f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ)) q else 0) +
            q.2 i * f1DP i (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) q := by
          intro i
          have hprod := s3ZProd_formalAnalytic hF1 (hΔ_f2 i) hP_f
          have hEq : (-2 + 0 : ℤ) - (k : ℤ) = -(k + 2 : ℤ) := by omega
          have hAna : AnalyticOnNhd ℂ (f1ZPiece (f1ZProd (-2) 0 (Δ i) P) (-(k + 2 : ℤ))) U := by
            rw [← hEq]; exact (hprod.2.2.2 k).1
          rw [s3DP_mul j (s3AnaCoordP i U) hAna hq, s3DP_coordP j i q, hinteg i q hq]
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        rw [Finset.sum_congr rfl fun i _ => hterm_dp i, Finset.sum_add_distrib]
        have hdiag : ∑ i : Fin 3,
            (if i = j then f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ)) q else 0) =
            f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ)) q := by
          simp
        have heul : ∑ i : Fin 3, q.2 i * f1DP i (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) q =
            (-(k + 2 : ℤ) : ℂ) * f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ)) q := by
          have hprod := s3ZProd_formalAnalytic hF1 (hΔ_f2 j) hP_f
          have hEq : (-2 + 0 : ℤ) - (k : ℤ) = -(k + 2 : ℤ) := by omega
          have hAna' : AnalyticOnNhd ℂ (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) U := by
            rw [← hEq]; exact (hprod.2.2.2 k).1
          have hHom' : f1IsHomog (-(k + 2 : ℤ)) U (f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ))) := by
            rw [← hEq]; exact (hprod.2.2.2 k).2
          simpa using s3Euler_homog hAna' hHom' hq
        rw [hdiag, heul]
        have hk1ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hcast : (-(k + 2 : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
        rw [hcast]
        change -((k + 1 : ℂ))⁻¹ * _ = f1ZPiece (f1ZProd (-2) 0 (Δ j) P) (-(k + 2 : ℤ)) q
        push_cast at hk1ne ⊢
        field_simp [hk1ne]; ring
  -- Conclude ψ(y_j) ∘ P = P ∘ y_j on U!
  have hψY_intertwine : ∀ j : Fin 3,
      f1ZEqOn U (f1ZProd 0 0 (ψ (f1ZCoordY j)) P) (f1ZProd 0 0 P (f1ZCoordY j)) := by
    intro j d q hq
    have hsplit : f1ZEqOn U (ψ (f1ZCoordY j)) (f1ZAdd (f1ZCoordY j) (Δ j)) := fun e z _ => by
      simp [f1ZAdd, Δ, f1ZSub]
    have hΔj0 : f1ZIsFormalAnalytic 0 U (Δ j) := s3Formal_of_le (by omega) (hΔ_f2 j)
    have hord := s3ZProd_order_indep hF1 (by omega : (-2 : ℤ) ≤ 0) (le_refl 0) (hΔ_f2 j) hP_f d q hq
    rw [s3ZProd_congr hU 0 0 hsplit (fun _ _ _ => rfl) d q hq,
        s3ZProd_add_left (hY_f j) hΔj0 d q hq]
    unfold f1ZAdd
    rw [hord]
    have hcomm_d : f1ZComm 0 0 P (f1ZCoordY j) d q.1 q.2 = f1ZProd (-2) 0 (Δ j) P d q.1 q.2 := by
      by_cases hd : 0 ≤ d
      · exact hcomm_ind 0 j d (by omega) q hq
      · exact hcomm_ind (-d).toNat j d (by omega) q hq
    unfold f1ZComm f1ZSub at hcomm_d
    linear_combination -hcomm_d
  -- Step 4: Unitarity P^* ∘ P = 1 and P ∘ P^* = 1!
  have hPadj_f : f1ZIsFormalAnalytic 0 U (f1ZAdjoint 0 P) := s3ZAdjoint_formalAnalytic hF1 hP_f
  have hPadj1 : f1FirstUnitClass U (f1ZAdjoint 0 P) := ⟨hPadj_f.2.2.1, fun q hq => by
    change f1Principal 0 (f1ZAdjoint 0 P) q = 1
    rw [s3ZAdjoint_principal hP_f hq, zpow_zero, one_mul]
    exact hP1.2 q hq⟩
  have hW_comm : ∀ j : Fin 3,
      f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) (f1ZCoordY j))
        (f1ZProd 0 0 (f1ZCoordY j) (f1ZProd 0 0 (f1ZAdjoint 0 P) P)) := by
    intro j d q hq
    have hψY_sa : f1ZEqOn U (f1ZAdjoint 0 (ψ (f1ZCoordY j))) (ψ (f1ZCoordY j)) := fun e z hz =>
      ((hψU.2.2.2.2.2.2.2.2 0 (f1ZCoordY j) (hY_f j) e z hz).symm).trans
        (hψU.2.2.1 _ _ (s3ZCoordY_selfAdjoint j) e z hz)
    have hPadj_int : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (ψ (f1ZCoordY j)))
        (f1ZProd 0 0 (f1ZCoordY j) (f1ZAdjoint 0 P)) := fun e z hz => by
      have h1 := s3ZAdjoint_prod hF1 (hψY_f j) hP_f e z hz
      have h2 := s3ZAdjoint_prod hF1 hP_f (hY_f j) e z hz
      have h3 := s3ZAdjoint_congr hU hUc 0 (hψY_intertwine j) e z hz
      calc
        f1ZProd 0 0 (f1ZAdjoint 0 P) (ψ (f1ZCoordY j)) e z.1 z.2
            = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZAdjoint 0 (ψ (f1ZCoordY j))) e z.1 z.2 :=
            (s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) hψY_sa e z hz).symm
        _ = f1ZAdjoint 0 (f1ZProd 0 0 (ψ (f1ZCoordY j)) P) e z.1 z.2 := h1.symm
        _ = f1ZAdjoint 0 (f1ZProd 0 0 P (f1ZCoordY j)) e z.1 z.2 := h3
        _ = f1ZProd 0 0 (f1ZAdjoint 0 (f1ZCoordY j)) (f1ZAdjoint 0 P) e z.1 z.2 := h2
        _ = f1ZProd 0 0 (f1ZCoordY j) (f1ZAdjoint 0 P) e z.1 z.2 :=
            s3ZProd_congr hU 0 0 (s3ZCoordY_selfAdjoint j) (fun _ _ _ => rfl) e z hz
    calc
      f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) (f1ZCoordY j) d q.1 q.2
          = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P (f1ZCoordY j)) d q.1 q.2 :=
          s3ZProd_assoc hF1 hPadj_f hP_f (hY_f j) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 (ψ (f1ZCoordY j)) P) d q.1 q.2 :=
          s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) (fun e z hz => (hψY_intertwine j e z hz).symm) d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) (ψ (f1ZCoordY j))) P d q.1 q.2 :=
          (s3ZProd_assoc hF1 hPadj_f (hψY_f j) hP_f d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZCoordY j) (f1ZAdjoint 0 P)) P d q.1 q.2 :=
          s3ZProd_congr hU 0 0 hPadj_int (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0 (f1ZCoordY j) (f1ZProd 0 0 (f1ZAdjoint 0 P) P) d q.1 q.2 :=
          s3ZProd_assoc hF1 (hY_f j) hPadj_f hP_f d q hq
  have hUnitL : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne :=
    s3ZComm_coordY_eq_zero (s3ZProd_formalAnalytic hF1 hPadj_f hP_f)
      ⟨(s3ZProd_formalAnalytic hF1 hPadj_f hP_f).2.2.1, fun q hq => by
        change f1Principal (0 + 0) (f1ZProd 0 0 (f1ZAdjoint 0 P) P) q = 1
        rw [s3ZProd_principal, show f1Principal 0 (f1ZAdjoint 0 P) q = 1 from hPadj1.2 q hq,
            show f1Principal 0 P q = 1 from hP1.2 q hq, one_mul]⟩ hW_comm
  obtain ⟨hInv_f, _, hPInv, hInvP⟩ := s3NormUnitInv_props hF1 U P hP_f hP1
  have hAdj_eq_Inv : f1ZEqOn U (f1ZAdjoint 0 P) (f1NormUnitInv P) := fun d q hq => by
    calc
      f1ZAdjoint 0 P d q.1 q.2 = f1ZProd 0 0 (f1ZAdjoint 0 P) f1ZOne d q.1 q.2 :=
          (s3ZProd_one_right hF1 hPadj_f d q hq).symm
      _ = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P (f1NormUnitInv P)) d q.1 q.2 :=
          (s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) hPInv d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) (f1NormUnitInv P) d q.1 q.2 :=
          (s3ZProd_assoc hF1 hPadj_f hP_f hInv_f d q hq).symm
      _ = f1ZProd 0 0 f1ZOne (f1NormUnitInv P) d q.1 q.2 :=
          s3ZProd_congr hU 0 0 hUnitL (fun _ _ _ => rfl) d q hq
      _ = f1NormUnitInv P d q.1 q.2 := s3ZProd_one_left hF1 hInv_f d q hq
  have hUnitR : f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne := fun d q hq =>
    (s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) hAdj_eq_Inv d q hq).trans (hPInv d q hq)
  -- Step 5: Define conjugated automorphism ψ'(m, A) = P^* ∘ ψ(A) ∘ P and show ψ'(m, A) = A!
  let ψ' (m : ℤ) (A : F1ZSym) : F1ZSym :=
    f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) P
  -- First, ψ'(0, y_j) = y_j on U:
  have hψ'_Y : ∀ j : Fin 3, f1ZEqOn U (ψ' 0 (f1ZCoordY j)) (f1ZCoordY j) := fun j d q hq => by
    unfold ψ'
    calc
      f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) (ψ (f1ZCoordY j))) P d q.1 q.2
          = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 (ψ (f1ZCoordY j)) P) d q.1 q.2 :=
          s3ZProd_assoc hF1 hPadj_f (hψY_f j) hP_f d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P (f1ZCoordY j)) d q.1 q.2 :=
          s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) (hψY_intertwine j) d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 P) P) (f1ZCoordY j) d q.1 q.2 :=
          (s3ZProd_assoc hF1 hPadj_f hP_f (hY_f j) d q hq).symm
      _ = f1ZProd 0 0 f1ZOne (f1ZCoordY j) d q.1 q.2 :=
          s3ZProd_congr hU 0 0 hUnitL (fun _ _ _ => rfl) d q hq
      _ = f1ZCoordY j d q.1 q.2 := s3ZProd_one_left hF1 (hY_f j) d q hq
  -- General functoriality of ψ' on any conic open V ⊆ U:
  have hψ'_formal : ∀ {V : Set F1PhasePt}, V ⊆ U → IsOpen V → f1IsConic V →
      ∀ m A, f1ZIsFormalAnalytic m V A →
        f1ZIsFormalAnalytic m V (ψ' m A) ∧ ∀ q ∈ V, f1Principal m (ψ' m A) q = f1Principal m A q := by
    intro V hVU hV hVc m A hA
    have hψV := hψ_sheaf V hVU hV hVc
    have hPV := s3Formal_mono hVU hV hVc hP_f
    have hPaV := s3Formal_mono hVU hV hVc hPadj_f
    have hψA := hψV.2.2.2.2.2.2.1 m A hA
    have hF := s3ZProd_formalAnalytic hF1 (s3ZProd_formalAnalytic hF1 hPaV hψA.1) hPV
    rw [zero_add, add_zero] at hF
    refine ⟨hF, fun q hq => ?_⟩
    have h1 : f1Principal (m + 0) (ψ' m A) q =
        f1Principal m (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) q * f1Principal 0 P q :=
      s3ZProd_principal m 0 _ _ q
    have h2 : f1Principal (0 + m) (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) q =
        f1Principal 0 (f1ZAdjoint 0 P) q * f1Principal m (ψ A) q :=
      s3ZProd_principal 0 m _ _ q
    simp only [add_zero, zero_add] at h1 h2
    rw [h1, h2, hψA.2 q hq, show f1Principal 0 (f1ZAdjoint 0 P) q = 1 from hPadj1.2 q (hVU hq),
        show f1Principal 0 P q = 1 from hP1.2 q (hVU hq)]
    ring
  have hψ'_prod : ∀ {V : Set F1PhasePt}, V ⊆ U → IsOpen V → f1IsConic V →
      ∀ m n A B, f1ZIsFormalAnalytic m V A → f1ZIsFormalAnalytic n V B →
        f1ZEqOn V (ψ' (m + n) (f1ZProd m n A B)) (f1ZProd m n (ψ' m A) (ψ' n B)) := by
    intro V hVU hV hVc m n A B hA hB d q hq
    have hψV := hψ_sheaf V hVU hV hVc
    have hPV := s3Formal_mono hVU hV hVc hP_f
    have hPaV := s3Formal_mono hVU hV hVc hPadj_f
    have hψA := (hψV.2.2.2.2.2.2.1 m A hA).1
    have hψB := (hψV.2.2.2.2.2.2.1 n B hB).1
    have hULV : f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne := fun e z hz => hUnitL e z (hVU hz)
    have hURV : f1ZEqOn V (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne := fun e z hz => hUnitR e z (hVU hz)
    have hprod_ψ := hψV.2.2.2.2.2.2.2.1 m n A B hA hB
    -- Cancel P ∘ P^* = 1 in the middle of (P^* ∘ ψ A ∘ P) ∘ (P^* ∘ ψ B ∘ P)
    have hmid : f1ZEqOn V (f1ZProd m n (ψ' m A) (ψ' n B))
        (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 P) (f1ZProd m n (ψ A) (ψ B))) P) := by
      intro e z hz
      have hPaA : f1ZIsFormalAnalytic m V (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) := by
        simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaV hψA
      have hPaB : f1ZIsFormalAnalytic n V (f1ZProd 0 n (f1ZAdjoint 0 P) (ψ B)) := by
        simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaV hψB
      have hψ'B : f1ZIsFormalAnalytic n V (ψ' n B) := by
        simpa only [add_zero] using s3ZProd_formalAnalytic hF1 hPaB hPV
      have h1 : f1ZProd m n (ψ' m A) (ψ' n B) e z.1 z.2 =
          f1ZProd m n (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) (f1ZProd 0 n P (ψ' n B)) e z.1 z.2 := by
        simpa only [add_zero, zero_add] using s3ZProd_assoc hF1 hPaA hPV hψ'B e z hz
      have hP_PaB : f1ZEqOn V (f1ZProd 0 n P (ψ' n B)) (f1ZProd n 0 (ψ B) P) := fun e' z' hz' => by
        have hstep1 : f1ZProd 0 n P (ψ' n B) e' z'.1 z'.2 =
            f1ZProd n 0 (f1ZProd 0 n P (f1ZProd 0 n (f1ZAdjoint 0 P) (ψ B))) P e' z'.1 z'.2 := by
          simpa only [zero_add, add_zero] using (s3ZProd_assoc hF1 hPV hPaB hPV e' z' hz').symm
        have hstep2 : f1ZEqOn V (f1ZProd 0 n P (f1ZProd 0 n (f1ZAdjoint 0 P) (ψ B)))
            (f1ZProd 0 n (f1ZProd 0 0 P (f1ZAdjoint 0 P)) (ψ B)) := fun e'' z'' hz'' => by
          simpa only [zero_add] using (s3ZProd_assoc hF1 hPV hPaV hψB e'' z'' hz'').symm
        calc
          f1ZProd 0 n P (ψ' n B) e' z'.1 z'.2
              = f1ZProd n 0 (f1ZProd 0 n P (f1ZProd 0 n (f1ZAdjoint 0 P) (ψ B))) P e' z'.1 z'.2 := hstep1
          _ = f1ZProd n 0 (f1ZProd 0 n (f1ZProd 0 0 P (f1ZAdjoint 0 P)) (ψ B)) P e' z'.1 z'.2 :=
              s3ZProd_congr hV n 0 hstep2 (fun _ _ _ => rfl) e' z' hz'
          _ = f1ZProd n 0 (f1ZProd 0 n f1ZOne (ψ B)) P e' z'.1 z'.2 :=
              s3ZProd_congr hV n 0 (s3ZProd_congr hV 0 n hURV (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e' z' hz'
          _ = f1ZProd n 0 (ψ B) P e' z'.1 z'.2 :=
              s3ZProd_congr hV n 0 (s3ZProd_one_left hF1 hψB) (fun _ _ _ => rfl) e' z' hz'
      calc
        f1ZProd m n (ψ' m A) (ψ' n B) e z.1 z.2
            = f1ZProd m n (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) (f1ZProd 0 n P (ψ' n B)) e z.1 z.2 := h1
        _ = f1ZProd m n (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) (f1ZProd n 0 (ψ B) P) e z.1 z.2 :=
            s3ZProd_congr hV m n (fun _ _ _ => rfl) hP_PaB e z hz
        _ = f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) (ψ B)) P e z.1 z.2 := by
            simpa only [add_zero] using (s3ZProd_assoc hF1 hPaA hψB hPV e z hz).symm
        _ = f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 P) (f1ZProd m n (ψ A) (ψ B))) P e z.1 z.2 :=
            s3ZProd_congr hV (m + n) 0 (fun e' z' hz' => by
              simpa only [zero_add] using s3ZProd_assoc hF1 hPaV hψA hψB e' z' hz')
              (fun _ _ _ => rfl) e z hz
    exact (s3ZProd_congr hV (m + n) 0
      (s3ZProd_congr hV 0 (m + n) (fun _ _ _ => rfl) hprod_ψ) (fun _ _ _ => rfl) d q hq).trans
      (hmid d q hq).symm
  have hψ'_adj : ∀ m A, f1ZIsFormalAnalytic m U A →
      f1ZEqOn U (ψ' m (f1ZAdjoint m A)) (f1ZAdjoint m (ψ' m A)) := by
    intro m A hA d q hq
    have hψA := (hψU.2.2.2.2.2.2.1 m A hA).1
    have h1 := hψU.2.2.2.2.2.2.2.2 m A hA
    have h2 := s3ZAdjoint_prod hF1 (s3ZProd_formalAnalytic hF1 hPadj_f hψA) hP_f d q hq
    have h3 := s3ZAdjoint_prod hF1 hPadj_f hψA
    have h4 := s3ZAdjoint_invol hF1 hP_f
    calc
      ψ' m (f1ZAdjoint m A) d q.1 q.2
          = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZAdjoint m (ψ A))) P d q.1 q.2 :=
          s3ZProd_congr hU m 0 (s3ZProd_congr hU 0 m (fun _ _ _ => rfl) h1) (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZProd m 0 (f1ZAdjoint m (ψ A)) P) d q.1 q.2 := by
          simpa [zero_add, add_zero] using s3ZProd_assoc hF1 hPadj_f (s3ZAdjoint_formalAnalytic hF1 hψA) hP_f d q hq
      _ = f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZProd m 0 (f1ZAdjoint m (ψ A)) (f1ZAdjoint 0 (f1ZAdjoint 0 P))) d q.1 q.2 :=
          s3ZProd_congr hU 0 m (fun _ _ _ => rfl)
            (s3ZProd_congr hU m 0 (fun _ _ _ => rfl) (fun e z hz => (h4 e z hz).symm)) d q hq
      _ = f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZAdjoint m (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A))) d q.1 q.2 :=
          s3ZProd_congr hU 0 m (fun _ _ _ => rfl) (fun e z hz => by
            simpa [zero_add] using (h3 e z hz).symm) d q hq
      _ = f1ZAdjoint m (ψ' m A) d q.1 q.2 := by simpa [add_zero, zero_add] using h2.symm
  -- Step 6: Show ψ'(1, p_j) = p_j on U!
  have hψ'_P : ∀ j : Fin 3, f1ZEqOn U (ψ' 1 (f1ZCoordP j)) (f1ZCoordP j) := by
    intro j
    have hPj := s3ZCoordP_formal j hU hUc
    have hψ'Pj := hψ'_formal subset_rfl hU hUc 1 (f1ZCoordP j) hPj
    let δ : F1ZSym := f1ZSub (ψ' 1 (f1ZCoordP j)) (f1ZCoordP j)
    have hδ_f0 : f1ZIsFormalAnalytic 0 U δ := by
      refine ⟨hU, hUc, fun d hd q hq => ?_, fun r => ?_⟩
      · by_cases hd1 : d = 1
        · subst hd1; exact sub_eq_zero.mpr (hψ'Pj.2 q hq)
        · unfold δ f1ZSub
          rw [hψ'Pj.1.2.2.1 d (by omega) q hq, hPj.2.2.1 d (by omega) q hq, sub_zero]
      · have heq : (0 : ℤ) - r = 1 - ((r + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact (s3Formal_sub hψ'Pj.1 hPj).2.2.2 (r + 1)
    -- [p_j, y_i] = δ_{ji} (a constant!), so ψ'([p_j, y_i]) = [p_j, y_i] -> [δ, y_i] = 0!
    have hδ_comm : ∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 δ (f1ZCoordY i)) f1ZZero := by
      intro i d q hq
      have hord1 := s3ZProd_order_indep hF1 (by omega : (0 : ℤ) ≤ 1) (le_refl 0) hδ_f0 (hY_f i) d q hq
      have hord2 := s3ZProd_order_indep hF1 (le_refl 0) (by omega : (0 : ℤ) ≤ 1) (hY_f i) hδ_f0 d q hq
      -- [p_j, y_i] = (if j = i then 1 else 0) * f1ZOne
      have hcommPY : f1ZEqOn U (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i))
          (f1ZSmul (if j = i then 1 else 0) f1ZOne) := fun e z hz => by
        rw [s3ZComm_coordY i hPj e hz]
        by_cases he0 : e = 0
        · subst he0
          have hP1 : f1ZPiece (f1ZCoordP j) 1 = fun w : F1PhasePt => w.2 j := by
            ext w; simp [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [zero_add, hP1, s3DP_coordP i j z]
          simp [f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
        · have hzero : Set.EqOn (f1ZPiece (f1ZCoordP j) (e + 1)) (fun _ => 0) U := fun w _ => by
            unfold f1ZPiece f1ZCoordP f1OfDrop
            by_cases hle : e + 1 ≤ 1
            · rw [ite_eq_left hle]; unfold f1DropQ0; exact ite_eq_right (by omega)
            · exact ite_eq_right hle
          rw [s3DP_congr i hU hzero hz, s3DP_const]
          unfold f1ZSmul f1ZOne f1OfDrop f1DropOne
          by_cases hle : e ≤ 0
          · rw [ite_eq_left hle, ite_eq_right (by omega : (0 - e).toNat ≠ 0), mul_zero]
          · rw [ite_eq_right hle, mul_zero]
      have hψ'_comm : f1ZEqOn U (f1ZComm 1 0 (ψ' 1 (f1ZCoordP j)) (f1ZCoordY i))
          (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)) := fun e z hz => by
        have hsub : f1ZEqOn U (ψ' 1 (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)))
            (f1ZComm 1 0 (ψ' 1 (f1ZCoordP j)) (f1ZCoordY i)) := fun e' z' hz' => by
          have hlin : f1ZEqOn U (ψ (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)))
              (f1ZSub (ψ (f1ZProd 1 0 (f1ZCoordP j) (f1ZCoordY i)))
                (ψ (f1ZProd 0 1 (f1ZCoordY i) (f1ZCoordP j)))) := fun e'' z'' hz'' => by
            have hneg : f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i) =
                f1ZAdd (f1ZProd 1 0 (f1ZCoordP j) (f1ZCoordY i))
                  (f1ZSmul (-1) (f1ZProd 0 1 (f1ZCoordY i) (f1ZCoordP j))) := by
              ext a b c; simp [f1ZComm, f1ZSub, f1ZAdd, f1ZSmul]; ring
            rw [hneg, hψU.2.2.2.2.1 _ _ e'' z'' hz'']
            unfold f1ZAdd f1ZSub
            rw [hψU.2.2.2.2.2.1 (-1) _ e'' z'' hz'']; unfold f1ZSmul; ring
          have hPY1 : f1ZIsFormalAnalytic 1 U (f1ZProd 1 0 (f1ZCoordP j) (f1ZCoordY i)) := by
            simpa only [add_zero] using s3ZProd_formalAnalytic hF1 hPj (hY_f i)
          have hYP1 : f1ZIsFormalAnalytic 1 U (f1ZProd 0 1 (f1ZCoordY i) (f1ZCoordP j)) := by
            simpa only [zero_add] using s3ZProd_formalAnalytic hF1 (hY_f i) hPj
          have ha1 := (hψU.2.2.2.2.2.2.1 1 _ hPY1).1
          have ha2 := (hψU.2.2.2.2.2.2.1 1 _ hYP1).1
          have hPa1 : f1ZIsFormalAnalytic 1 U (f1ZProd 0 1 (f1ZAdjoint 0 P) (ψ (f1ZProd 1 0 (f1ZCoordP j) (f1ZCoordY i)))) := by
            simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPadj_f ha1
          have hPa2 : f1ZIsFormalAnalytic 1 U (f1ZProd 0 1 (f1ZAdjoint 0 P) (ψ (f1ZProd 0 1 (f1ZCoordY i) (f1ZCoordP j)))) := by
            simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPadj_f ha2
          have hL1 : ψ' 1 (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)) e' z'.1 z'.2 =
              ψ' 1 (f1ZProd 1 0 (f1ZCoordP j) (f1ZCoordY i)) e' z'.1 z'.2 -
              ψ' 1 (f1ZProd 0 1 (f1ZCoordY i) (f1ZCoordP j)) e' z'.1 z'.2 := by
            unfold ψ'
            rw [s3ZProd_congr hU 1 0 (s3ZProd_congr hU 0 1 (fun _ _ _ => rfl) hlin) (fun _ _ _ => rfl) e' z' hz',
                s3ZProd_congr hU 1 0 (s3ZProd_sub_right (m := 0) ha1 ha2) (fun _ _ _ => rfl) e' z' hz',
                s3ZProd_sub_left (n := 0) hPa1 hPa2 e' z' hz']; rfl
          have hp1 := hψ'_prod subset_rfl hU hUc 1 0 (f1ZCoordP j) (f1ZCoordY i) hPj (hY_f i) e' z' hz'
          have hp2 := hψ'_prod subset_rfl hU hUc 0 1 (f1ZCoordY i) (f1ZCoordP j) (hY_f i) hPj e' z' hz'
          have h3' := s3ZProd_congr hU 1 0 (P₁ := ψ' 1 (f1ZCoordP j)) (P₂ := ψ' 1 (f1ZCoordP j))
            (fun _ _ _ => rfl) (hψ'_Y i) e' z' hz'
          have h4' := s3ZProd_congr hU 0 1 (Q₁ := ψ' 1 (f1ZCoordP j)) (Q₂ := ψ' 1 (f1ZCoordP j))
            (hψ'_Y i) (fun _ _ _ => rfl) e' z' hz'
          simp only [add_zero, zero_add] at hp1 hp2
          rw [hL1, hp1, hp2, h3', h4']; rfl
        have hconst : f1ZEqOn U (ψ' 1 (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)))
            (f1ZSmul (if j = i then 1 else 0) f1ZOne) := fun e' z' hz' => by
          have hψc : f1ZEqOn U (ψ (f1ZComm 1 0 (f1ZCoordP j) (f1ZCoordY i)))
              (f1ZSmul (if j = i then 1 else 0) f1ZOne) := fun e'' z'' hz'' => by
            calc
              _ = ψ (f1ZSmul (if j = i then 1 else 0) f1ZOne) e'' z''.1 z''.2 := hψU.2.2.1 _ _ hcommPY e'' z'' hz''
              _ = f1ZSmul (if j = i then 1 else 0) (ψ f1ZOne) e'' z''.1 z''.2 := hψU.2.2.2.2.2.1 _ _ e'' z'' hz''
              _ = f1ZSmul (if j = i then 1 else 0) f1ZOne e'' z''.1 z''.2 := by
                unfold f1ZSmul; rw [hψU.2.2.2.1 e'' z'' hz'']
          have hP1f : f1ZIsFormalAnalytic 1 U (f1ZProd 0 1 (f1ZAdjoint 0 P) f1ZOne) := by
            simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPadj_f
              (s3Formal_of_le (by omega : (0 : ℤ) ≤ 1) (s3Formal_one hU hUc))
          unfold ψ'
          rw [s3ZProd_congr hU 1 0 (s3ZProd_congr hU 0 1 (fun _ _ _ => rfl) hψc) (fun _ _ _ => rfl) e' z' hz',
              s3ZProd_congr hU 1 0 (s3ZProd_smul_right _ (s3Formal_of_le (by omega : (0 : ℤ) ≤ 1) (s3Formal_one hU hUc)))
                (fun _ _ _ => rfl) e' z' hz',
              s3ZProd_smul_left _ hP1f e' z' hz']
          unfold f1ZSmul
          refine congrArg ((if j = i then (1 : ℂ) else 0) * ·) ?_
          have hord' := s3ZProd_order_indep hF1 (le_refl 0) (by omega : (0 : ℤ) ≤ 1) hPadj_f (s3Formal_one hU hUc)
          have hord'' := s3ZProd_order_indep hF1 (by omega : (0 : ℤ) ≤ 1) (le_refl 0)
            (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPadj_f (s3Formal_one hU hUc)) hP_f e' z' hz'
          rw [s3ZProd_congr hU 1 0 hord' (fun _ _ _ => rfl) e' z' hz', hord'',
              s3ZProd_congr hU 0 0 (s3ZProd_one_right hF1 hPadj_f) (fun _ _ _ => rfl) e' z' hz',
              hUnitL e' z' hz']
        exact (hsub e z hz).symm.trans ((hconst e z hz).trans (hcommPY e z hz).symm)
      unfold f1ZComm f1ZSub
      rw [← hord1, ← hord2, s3ZProd_sub_left hψ'Pj.1 hPj d q hq, s3ZProd_sub_right hψ'Pj.1 hPj d q hq]
      unfold f1ZSub
      have hc := hψ'_comm d q hq
      unfold f1ZComm f1ZSub at hc
      change _ = 0
      linear_combination hc
    -- By Euler, δ d = 0 for all d < 0; by skew-adjointness p_j^* = -p_j, δ 0 = 0!
    intro d q hq
    suffices h0 : δ d q.1 q.2 = 0 from sub_eq_zero.mp h0
    by_cases hgt : 0 < d
    · exact hδ_f0.2.2.1 d hgt q hq
    · by_cases hd0 : d = 0
      · subst hd0
        -- Skew-adjointness: δ^* = -δ at order 1 -> at order 0, σ_0(δ^*) = +σ_0(δ) = -σ_0(δ) -> δ 0 = 0!
        have hδ_skew1 : f1ZEqOn U (f1ZAdjoint 1 δ) (f1ZSmul (-1) δ) := fun e z hz => by
          rw [s3ZAdjoint_sub hψ'Pj.1 hPj e z hz]
          unfold f1ZSub f1ZSmul
          have h1 := (hψ'_adj 1 (f1ZCoordP j) hPj e z hz).symm
          have h2 : f1ZEqOn U (ψ' 1 (f1ZAdjoint 1 (f1ZCoordP j))) (f1ZSmul (-1) (ψ' 1 (f1ZCoordP j))) :=
            fun e' z' hz' => by
              have hψs : f1ZEqOn U (ψ (f1ZAdjoint 1 (f1ZCoordP j))) (f1ZSmul (-1) (ψ (f1ZCoordP j))) :=
                fun e'' z'' hz'' => (hψU.2.2.1 _ _ (s3ZCoordP_skewAdjoint j) e'' z'' hz'').trans
                  (hψU.2.2.2.2.2.1 (-1) _ e'' z'' hz'')
              unfold ψ'
              rw [s3ZProd_congr hU 1 0 (s3ZProd_congr hU 0 1 (fun _ _ _ => rfl) hψs) (fun _ _ _ => rfl) e' z' hz',
                  s3ZProd_congr hU 1 0 (s3ZProd_smul_right (-1) (hψU.2.2.2.2.2.2.1 1 _ hPj).1)
                    (fun _ _ _ => rfl) e' z' hz',
                  s3ZProd_smul_left (-1) (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPadj_f (hψU.2.2.2.2.2.2.1 1 _ hPj).1) e' z' hz']
          rw [h1, h2 e z hz, s3ZCoordP_skewAdjoint j e z hz]
          unfold f1ZSmul δ f1ZSub; ring
        have hord := s3ZAdjoint_order_indep hF1 (by omega : (0 : ℤ) ≤ 1) hδ_f0 0 q hq
        have hpr := s3ZAdjoint_principal hδ_f0 hq
        have hsk := hδ_skew1 0 q hq
        rw [hord] at hsk
        change f1Principal 0 (f1ZAdjoint 0 δ) q = -1 * f1Principal 0 δ q at hsk
        rw [hpr, zpow_zero, one_mul] at hsk
        have h2 : (2 : ℂ) * δ 0 q.1 q.2 = 0 := by
          change (2 : ℂ) * f1Principal 0 δ q = 0
          linear_combination hsk
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · set r : ℕ := (-d).toNat
        have hdr : d = 0 - (r : ℤ) := by omega
        have hDP0 : ∀ i : Fin 3, f1DP i (f1ZPiece δ d) q = 0 := by
          intro i
          have hc := hδ_comm i (d - 1) q hq
          rw [s3ZComm_coordY i hδ_f0 (d - 1) hq, sub_add_cancel] at hc
          exact hc
        have hδ_ana_d : AnalyticOnNhd ℂ (f1ZPiece δ d) U := by
          simpa only [← hdr] using (hδ_f0.2.2.2 r).1
        have hδ_hom_d : f1IsHomog d U (f1ZPiece δ d) := by
          simpa only [← hdr] using (hδ_f0.2.2.2 r).2
        have heul := s3Euler_homog hδ_ana_d hδ_hom_d hq
        have hsum0 : ∑ i : Fin 3, q.2 i * f1DP i (f1ZPiece δ d) q = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hDP0 i, mul_zero]
        rw [hsum0] at heul
        exact (mul_eq_zero.mp heul.symm).resolve_left (Int.cast_ne_zero.mpr hd0)
  -- Step 7: Full-symbol equality ψ'(m, A) = A on every conic open V ⊆ U by induction on drop r!
  have hψ'_all_drops : ∀ r : ℕ, ∀ (V : Set F1PhasePt), V ⊆ U → IsOpen V → f1IsConic V →
      ∀ (m : ℤ) (A : F1ZSym), f1ZIsFormalAnalytic m V A →
        ∀ q ∈ V, ψ' m A (m - r) q.1 q.2 = A (m - r) q.1 q.2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro V hVU hV hVc m A hA q hq
      cases r with
      | zero =>
        rw [Nat.cast_zero, sub_zero]
        exact (hψ'_formal hVU hV hVc m A hA).2 q hq
      | succ r' =>
        -- Write A = Q0(σ_m A) + R where R ∈ F_{m-1}; ih handles R at drop r' < r' + 1!
        let f : F1PhasePt → ℂ := f1Principal m A
        have hf_ana : AnalyticOnNhd ℂ f V := by
          have h := (hA.2.2.2 0).1; rw [Nat.cast_zero, sub_zero] at h; exact h
        have hf_hom : f1IsHomog m V f := by
          have h := (hA.2.2.2 0).2; rw [Nat.cast_zero, sub_zero] at h; exact h
        let Q0f : F1ZSym := f1OfDrop m (f1DropQ0 f)
        let R : F1ZSym := f1ZSub A Q0f
        have hQ0f : f1ZIsFormalAnalytic m V Q0f := s3Formal_ofQ0 m hV hVc hf_ana hf_hom
        have hR : f1ZIsFormalAnalytic (m - 1) V R := by
          refine ⟨hV, hVc, fun d hd z hz => ?_, fun s => ?_⟩
          · by_cases hdm : d = m
            · subst hdm; simp [R, f1ZSub, Q0f, f1OfDrop, f1DropQ0, f, f1Principal]
            · unfold R f1ZSub
              rw [hA.2.2.1 d (by omega) z hz, hQ0f.2.2.1 d (by omega) z hz, sub_zero]
          · have heq : m - 1 - (s : ℤ) = m - ((s + 1 : ℕ) : ℤ) := by omega
            rw [heq]; exact (s3Formal_sub hA hQ0f).2.2.2 (s + 1)
        -- Linearity of ψ' splits ψ' m A = ψ' m Q0f + ψ' (m - 1) R!
        have hψ'_add : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W →
            ∀ (k : ℤ) (X Y : F1ZSym), f1ZIsFormalAnalytic k W X → f1ZIsFormalAnalytic k W Y →
              f1ZEqOn W (ψ' k (f1ZAdd X Y)) (f1ZAdd (ψ' k X) (ψ' k Y)) := by
          intro W hWU hW hWc k X Y hX hY e z hz
          have hψW := hψ_sheaf W hWU hW hWc
          have hPaW := s3Formal_mono hWU hW hWc hPadj_f
          have hψX := (hψW.2.2.2.2.2.2.1 k X hX).1
          have hψY := (hψW.2.2.2.2.2.2.1 k Y hY).1
          unfold ψ'
          rw [s3ZProd_congr hW k 0 (s3ZProd_congr hW 0 k (fun _ _ _ => rfl) (hψW.2.2.2.2.1 X Y))
                (fun _ _ _ => rfl) e z hz,
              s3ZProd_congr hW k 0 (s3ZProd_add_right hψX hψY) (fun _ _ _ => rfl) e z hz,
              s3ZProd_add_left (n := 0) (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaW hψX)
                (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaW hψY) e z hz]
        have hψ'_ord : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W →
            ∀ {k k' : ℤ}, k ≤ k' → ∀ X, f1ZIsFormalAnalytic k W X →
              f1ZEqOn W (ψ' k' X) (ψ' k X) := by
          intro W hWU hW hWc k k' hkk' X hX e z hz
          have hψW := hψ_sheaf W hWU hW hWc
          have hPaW := s3Formal_mono hWU hW hWc hPadj_f
          have hPW := s3Formal_mono hWU hW hWc hP_f
          have hψX := (hψW.2.2.2.2.2.2.1 k X hX).1
          unfold ψ'
          have h1 := s3ZProd_order_indep hF1 (le_refl 0) hkk' hPaW hψX
          have h2 := s3ZProd_order_indep hF1 hkk' (le_refl 0)
            (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaW hψX) hPW e z hz
          exact (s3ZProd_congr hW k' 0 h1 (fun _ _ _ => rfl) e z hz).trans h2
        have hA_eq : f1ZEqOn V A (f1ZAdd Q0f R) := fun e z _ => by simp [f1ZAdd, R, f1ZSub]
        have hψ'_R : ψ' (m - 1) R (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = R (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 := by
          have heq : m - ((r' + 1 : ℕ) : ℤ) = (m - 1) - (r' : ℤ) := by omega
          rw [heq]; exact ih r' (Nat.lt_succ_self r') V hVU hV hVc (m - 1) R hR q hq
        -- Therefore it suffices to show the derivation D (m, f) := (ψ' m (Q0f) - Q0f)_{m - (r'+1)} vanishes at q!
        suffices hQ0_van : ψ' m Q0f (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = Q0f (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 by
          have hψW := hψ_sheaf V hVU hV hVc
          have hcon : ψ' m A (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 =
              ψ' m (f1ZAdd Q0f R) (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 :=
            s3ZProd_congr hV m 0 (s3ZProd_congr hV 0 m (fun _ _ _ => rfl) (hψW.2.2.1 A _ hA_eq))
              (fun _ _ _ => rfl) _ q hq
          rw [hcon, hψ'_add hVU hV hVc m Q0f R hQ0f (s3Formal_of_le (by omega) hR) _ q hq]
          unfold f1ZAdd
          rw [hψ'_ord hVU hV hVc (by omega : m - 1 ≤ m) R hR _ q hq, hQ0_van, hψ'_R]
          exact (hA_eq _ q hq).symm
        -- Define D on any conic open W ⊆ U and prove the Leibniz derivation property!
        have hD_leib : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W →
            ∀ (m1 m2 : ℤ) (g1 g2 : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ g1 W → f1IsHomog m1 W g1 →
              AnalyticOnNhd ℂ g2 W → f1IsHomog m2 W g2 →
              ∀ z ∈ W,
                ψ' (m1 + m2) (f1OfDrop (m1 + m2) (f1DropQ0 (fun w => g1 w * g2 w)))
                  (m1 + m2 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                g1 z * ψ' m2 (f1OfDrop m2 (f1DropQ0 g2)) (m2 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 +
                ψ' m1 (f1OfDrop m1 (f1DropQ0 g1)) (m1 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 * g2 z := by
          intro W hWU hW hWc m1 m2 g1 g2 hg1 hhg1 hg2 hhg2 z hz
          let A1 := f1OfDrop m1 (f1DropQ0 g1)
          let A2 := f1OfDrop m2 (f1DropQ0 g2)
          let A12 := f1OfDrop (m1 + m2) (f1DropQ0 (fun w => g1 w * g2 w))
          have hA1 : f1ZIsFormalAnalytic m1 W A1 := s3Formal_ofQ0 m1 hW hWc hg1 hhg1
          have hA2 : f1ZIsFormalAnalytic m2 W A2 := s3Formal_ofQ0 m2 hW hWc hg2 hhg2
          have hA12 : f1ZIsFormalAnalytic (m1 + m2) W A12 :=
            s3Formal_ofQ0 (m1 + m2) hW hWc (s3AnaMul hg1 hg2) (fun w hw c hc => by
              rw [hhg1 w hw c hc, hhg2 w hw c hc, zpow_add₀ hc]; ring)
          let E1 := f1ZSub (ψ' m1 A1) A1
          let E2 := f1ZSub (ψ' m2 A2) A2
          have hψA1 := (hψ'_formal hWU hW hWc m1 A1 hA1).1
          have hψA2 := (hψ'_formal hWU hW hWc m2 A2 hA2).1
          have hE1 : f1ZIsFormalAnalytic (m1 - ((r' + 1 : ℕ) : ℤ)) W E1 := by
            refine ⟨hW, hWc, fun d hd w hw => ?_, fun s => ?_⟩
            · by_cases hgt : m1 < d
              · unfold E1 f1ZSub; rw [hψA1.2.2.1 d hgt w hw, hA1.2.2.1 d hgt w hw, sub_zero]
              · set t : ℕ := (m1 - d).toNat
                have ht : t < r' + 1 := by omega
                have hdt : d = m1 - (t : ℤ) := by omega
                rw [hdt]; exact sub_eq_zero.mpr (ih t ht W hWU hW hWc m1 A1 hA1 w hw)
            · have heq : m1 - ((r' + 1 : ℕ) : ℤ) - s = m1 - ((r' + 1 + s : ℕ) : ℤ) := by omega
              rw [heq]; exact (s3Formal_sub hψA1 hA1).2.2.2 (r' + 1 + s)
          have hE2 : f1ZIsFormalAnalytic (m2 - ((r' + 1 : ℕ) : ℤ)) W E2 := by
            refine ⟨hW, hWc, fun d hd w hw => ?_, fun s => ?_⟩
            · by_cases hgt : m2 < d
              · unfold E2 f1ZSub; rw [hψA2.2.2.1 d hgt w hw, hA2.2.2.1 d hgt w hw, sub_zero]
              · set t : ℕ := (m2 - d).toNat
                have ht : t < r' + 1 := by omega
                have hdt : d = m2 - (t : ℤ) := by omega
                rw [hdt]; exact sub_eq_zero.mpr (ih t ht W hWU hW hWc m2 A2 hA2 w hw)
            · have heq : m2 - ((r' + 1 : ℕ) : ℤ) - s = m2 - ((r' + 1 + s : ℕ) : ℤ) := by omega
              rw [heq]; exact (s3Formal_sub hψA2 hA2).2.2.2 (r' + 1 + s)
          -- Expand ψ'(A1) ∘ ψ'(A2) = (A1 + E1) ∘ (A2 + E2) at degree d := m1 + m2 - (r' + 1):
          let d : ℤ := m1 + m2 - ((r' + 1 : ℕ) : ℤ)
          have hLHS : f1ZProd m1 m2 (ψ' m1 A1) (ψ' m2 A2) d z.1 z.2 =
              f1ZProd m1 m2 A1 A2 d z.1 z.2 +
              g1 z * E2 (m2 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 +
              E1 (m1 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 * g2 z := by
            have hE1_m1 := s3Formal_of_le (by omega : m1 - ((r' + 1 : ℕ) : ℤ) ≤ m1) hE1
            have hE2_m2 := s3Formal_of_le (by omega : m2 - ((r' + 1 : ℕ) : ℤ) ≤ m2) hE2
            have hs1 : f1ZEqOn W (ψ' m1 A1) (f1ZAdd A1 E1) := fun e w _ => by simp [f1ZAdd, E1, f1ZSub]
            have hs2 : f1ZEqOn W (ψ' m2 A2) (f1ZAdd A2 E2) := fun e w _ => by simp [f1ZAdd, E2, f1ZSub]
            rw [s3ZProd_congr hW m1 m2 hs1 hs2 d z hz,
                s3ZProd_add_left hA1 hE1_m1 d z hz]
            change f1ZProd m1 m2 A1 (f1ZAdd A2 E2) d z.1 z.2 + f1ZProd m1 m2 E1 (f1ZAdd A2 E2) d z.1 z.2 = _
            rw [s3ZProd_add_right (P := A1) hA2 hE2_m2 d z hz, s3ZProd_add_right (P := E1) hA2 hE2_m2 d z hz]
            unfold f1ZAdd
            have hA1E2 : f1ZProd m1 m2 A1 E2 d z.1 z.2 = g1 z * E2 (m2 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 := by
              rw [s3ZProd_order_indep hF1 (le_refl m1) (by omega : m2 - ((r' + 1 : ℕ) : ℤ) ≤ m2) hA1 hE2 d z hz]
              have hd_eq : d = m1 + (m2 - ((r' + 1 : ℕ) : ℤ)) := by omega
              rw [hd_eq]
              have hpr := s3ZProd_principal m1 (m2 - ((r' + 1 : ℕ) : ℤ)) A1 E2 z
              simpa [f1Principal, A1, f1OfDrop, f1DropQ0] using hpr
            have hE1A2 : f1ZProd m1 m2 E1 A2 d z.1 z.2 = E1 (m1 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 * g2 z := by
              rw [s3ZProd_order_indep hF1 (by omega : m1 - ((r' + 1 : ℕ) : ℤ) ≤ m1) (le_refl m2) hE1 hA2 d z hz]
              have hd_eq : d = (m1 - ((r' + 1 : ℕ) : ℤ)) + m2 := by omega
              rw [hd_eq]
              have hpr := s3ZProd_principal (m1 - ((r' + 1 : ℕ) : ℤ)) m2 E1 A2 z
              simpa [f1Principal, A2, f1OfDrop, f1DropQ0] using hpr
            have hE1E2 : f1ZProd m1 m2 E1 E2 d z.1 z.2 = 0 := by
              rw [s3ZProd_order_indep hF1 (by omega : m1 - ((r' + 1 : ℕ) : ℤ) ≤ m1)
                (by omega : m2 - ((r' + 1 : ℕ) : ℤ) ≤ m2) hE1 hE2 d z hz]
              exact (s3ZProd_formalAnalytic hF1 hE1 hE2).2.2.1 d (by omega) z hz
            rw [hA1E2, hE1A2, hE1E2]; ring
          -- Expand ψ'(A1 ∘ A2) = ψ'(A12 + Rem) where Rem ∈ F_{m1+m2-1}:
          let Rem := f1ZSub (f1ZProd m1 m2 A1 A2) A12
          have hRem : f1ZIsFormalAnalytic (m1 + m2 - 1) W Rem := by
            refine ⟨hW, hWc, fun e he w hw => ?_, fun s => ?_⟩
            · by_cases hem : e = m1 + m2
              · subst hem
                unfold Rem f1ZSub
                have hpr := s3ZProd_principal m1 m2 A1 A2 w
                simpa [f1Principal, A1, A2, A12, f1OfDrop, f1DropQ0] using sub_eq_zero.mpr hpr
              · unfold Rem f1ZSub
                rw [(s3ZProd_formalAnalytic hF1 hA1 hA2).2.2.1 e (by omega) w hw,
                    hA12.2.2.1 e (by omega) w hw, sub_zero]
            · have heq : m1 + m2 - 1 - (s : ℤ) = m1 + m2 - ((s + 1 : ℕ) : ℤ) := by omega
              rw [heq]; exact (s3Formal_sub (s3ZProd_formalAnalytic hF1 hA1 hA2) hA12).2.2.2 (s + 1)
          have hψRem : ψ' (m1 + m2 - 1) Rem d z.1 z.2 = Rem d z.1 z.2 := by
            have heq : d = (m1 + m2 - 1) - (r' : ℤ) := by omega
            rw [heq]; exact ih r' (Nat.lt_succ_self r') W hWU hW hWc (m1 + m2 - 1) Rem hRem z hz
          have hRHS : ψ' (m1 + m2) (f1ZProd m1 m2 A1 A2) d z.1 z.2 =
              ψ' (m1 + m2) A12 d z.1 z.2 + f1ZProd m1 m2 A1 A2 d z.1 z.2 := by
            have hψW := hψ_sheaf W hWU hW hWc
            have heq : f1ZEqOn W (f1ZProd m1 m2 A1 A2) (f1ZAdd A12 Rem) := fun e w _ => by
              simp [f1ZAdd, Rem, f1ZSub]
            have hcon : ψ' (m1 + m2) (f1ZProd m1 m2 A1 A2) d z.1 z.2 =
                ψ' (m1 + m2) (f1ZAdd A12 Rem) d z.1 z.2 :=
              s3ZProd_congr hW (m1 + m2) 0
                (s3ZProd_congr hW 0 (m1 + m2) (fun _ _ _ => rfl) (hψW.2.2.1 _ _ heq))
                (fun _ _ _ => rfl) d z hz
            rw [hcon, hψ'_add hWU hW hWc (m1 + m2) A12 Rem hA12 (s3Formal_of_le (by omega) hRem) d z hz]
            unfold f1ZAdd
            rw [hψ'_ord hWU hW hWc (by omega : m1 + m2 - 1 ≤ m1 + m2) Rem hRem d z hz, hψRem]
            have hA12_d : A12 d z.1 z.2 = 0 := by
              unfold A12 f1OfDrop f1DropQ0
              have hle : d ≤ m1 + m2 := by omega
              have hto : (m1 + m2 - d).toNat = r' + 1 := by omega
              simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
            unfold Rem f1ZSub; rw [hA12_d, sub_zero]
          have hEq := hψ'_prod hWU hW hWc m1 m2 A1 A2 hA1 hA2 d z hz
          rw [hRHS, hLHS] at hEq
          have hA1_d : A1 (m1 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
            unfold A1 f1OfDrop f1DropQ0
            have hle : m1 - ((r' + 1 : ℕ) : ℤ) ≤ m1 := by omega
            have hto : (m1 - (m1 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
          have hA2_d : A2 (m2 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
            unfold A2 f1OfDrop f1DropQ0
            have hle : m2 - ((r' + 1 : ℕ) : ℤ) ≤ m2 := by omega
            have hto : (m2 - (m2 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
          unfold E1 E2 f1ZSub at hEq
          rw [hA1_d, hA2_d, sub_zero, sub_zero] at hEq
          linear_combination hEq
        -- Helper: D vanishes on constants, y_i, p_i, and p_0^n (for all n : ℤ) on any conic open W ⊆ U!
        have hD_const : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W → ∀ (c : ℂ), ∀ z ∈ W,
            ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun _ => c))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
          intro W hWU hW hWc c z hz
          have hψW := hψ_sheaf W hWU hW hWc
          have hPaW := s3Formal_mono hWU hW hWc hPadj_f
          have hEq : f1OfDrop 0 (f1DropQ0 (fun _ => c)) = f1ZSmul c f1ZOne := by
            ext d y p; unfold f1ZSmul f1ZOne f1OfDrop f1DropQ0 f1DropOne
            by_cases h1 : d ≤ 0
            · rw [ite_eq_left h1, ite_eq_left h1]; split_ifs <;> ring
            · rw [ite_eq_right h1, ite_eq_right h1]; ring
          rw [hEq]
          have hψc : f1ZEqOn W (ψ (f1ZSmul c f1ZOne)) (f1ZSmul c f1ZOne) := fun e w hw => by
            rw [hψW.2.2.2.2.2.1 c f1ZOne e w hw]
            unfold f1ZSmul; rw [hψW.2.2.2.1 e w hw]
          unfold ψ'
          rw [s3ZProd_congr hW 0 0 (s3ZProd_congr hW 0 0 (fun _ _ _ => rfl) hψc) (fun _ _ _ => rfl) _ z hz,
              s3ZProd_congr hW 0 0 (s3ZProd_smul_right c (s3Formal_one hW hWc)) (fun _ _ _ => rfl) _ z hz,
              s3ZProd_smul_left c (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hPaW (s3Formal_one hW hWc)) _ z hz]
          unfold f1ZSmul
          rw [s3ZProd_congr hW 0 0 (s3ZProd_one_right hF1 hPaW) (fun _ _ _ => rfl) _ z hz,
              hUnitL _ z (hWU hz)]
          unfold f1ZOne f1OfDrop f1DropOne
          have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
          have hto : ((0 : ℤ) - (0 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
          rw [ite_eq_left hle, hto, ite_eq_right (Nat.succ_ne_zero r'), mul_zero]
        have hD_add : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W →
            ∀ (k : ℤ) (g1 g2 : F1PhasePt → ℂ),
              AnalyticOnNhd ℂ g1 W → f1IsHomog k W g1 →
              AnalyticOnNhd ℂ g2 W → f1IsHomog k W g2 →
              ∀ z ∈ W,
                ψ' k (f1OfDrop k (f1DropQ0 (fun w => g1 w + g2 w))) (k - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                ψ' k (f1OfDrop k (f1DropQ0 g1)) (k - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 +
                ψ' k (f1OfDrop k (f1DropQ0 g2)) (k - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 := by
          intro W hWU hW hWc k g1 g2 hg1 hhg1 hg2 hhg2 z hz
          have hEq : f1OfDrop k (f1DropQ0 (fun w => g1 w + g2 w)) =
              f1ZAdd (f1OfDrop k (f1DropQ0 g1)) (f1OfDrop k (f1DropQ0 g2)) := by
            ext d y p; unfold f1OfDrop f1DropQ0 f1ZAdd
            by_cases h1 : d ≤ k <;> by_cases h2 : (k - d).toNat = 0 <;> simp [h1, h2]
          rw [hEq, hψ'_add hWU hW hWc k _ _ (s3Formal_ofQ0 k hW hWc hg1 hhg1)
            (s3Formal_ofQ0 k hW hWc hg2 hhg2) _ z hz]
          rfl
        have hD_finset_sum : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W →
            ∀ {ι : Type} (s : Finset ι) (k : ℤ) (g : ι → F1PhasePt → ℂ),
              (∀ a ∈ s, AnalyticOnNhd ℂ (g a) W ∧ f1IsHomog k W (g a)) →
              ∀ z ∈ W,
                ψ' k (f1OfDrop k (f1DropQ0 (fun w => ∑ a ∈ s, g a w))) (k - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                ∑ a ∈ s, ψ' k (f1OfDrop k (f1DropQ0 (g a))) (k - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 := by
          classical
          intro W hWU hW hWc ι s k g hg z hz
          induction s using Finset.induction with
          | empty =>
            have h0 : f1OfDrop k (f1DropQ0 (fun _ : F1PhasePt => (0 : ℂ))) = f1ZZero := by
              ext d y p; unfold f1OfDrop f1DropQ0 f1ZZero; split_ifs <;> rfl
            simp only [Finset.sum_empty, h0]
            have hψW := hψ_sheaf W hWU hW hWc
            have hψ0 : f1ZEqOn W (ψ f1ZZero) f1ZZero := fun e w hw => by
              have hsm : f1ZZero = f1ZSmul 0 f1ZOne := by
                ext a b c; simp [f1ZZero, f1ZSmul]
              rw [hsm, hψW.2.2.2.2.2.1 0 f1ZOne e w hw]; simp [f1ZSmul]
            unfold ψ'
            rw [s3ZProd_congr hW k 0 (s3ZProd_congr hW 0 k (fun _ _ _ => rfl) hψ0) (fun _ _ _ => rfl) _ z hz]
            have hZ : f1ZEqOn W (f1ZProd 0 k (f1ZAdjoint 0 P) f1ZZero) f1ZZero := fun e w hw => by
              have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
              rw [hsm, s3ZProd_smul_right 0 (s3Formal_zero k hW hWc) e w hw]; simp [f1ZSmul]
            rw [s3ZProd_congr hW k 0 hZ (fun _ _ _ => rfl) _ z hz]
            have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
            rw [hsm, s3ZProd_smul_left 0 (s3Formal_zero k hW hWc) _ z hz]; simp [f1ZSmul]
          | insert a s ha ihs =>
            have hfun : (fun w => ∑ b ∈ insert a s, g b w) = fun w => g a w + ∑ b ∈ s, g b w :=
              funext fun w => Finset.sum_insert ha
            have hg1 := hg a (Finset.mem_insert_self a s)
            have hg2a : AnalyticOnNhd ℂ (fun w => ∑ b ∈ s, g b w) W :=
              Finset.analyticOnNhd_fun_sum s fun b hb => (hg b (Finset.mem_insert_of_mem hb)).1
            have hg2h : f1IsHomog k W (fun w => ∑ b ∈ s, g b w) := fun w hw c hc => by
              dsimp only; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b hb => (hg b (Finset.mem_insert_of_mem hb)).2 w hw c hc
            rw [hfun, hD_add hWU hW hWc k _ _ hg1.1 hg1.2 hg2a hg2h z hz,
                ihs (fun b hb => hg b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]
        have hD_p0_zpow : ∀ {W : Set F1PhasePt}, W ⊆ U → IsOpen W → f1IsConic W → ∀ (n : ℤ), ∀ z ∈ W,
            ψ' n (f1OfDrop n (f1DropQ0 (fun w : F1PhasePt => (w.2 0) ^ n)))
              (n - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
          intro W hWU hW hWc n z hz
          have hp0_ne : ∀ w ∈ W, w.2 0 ≠ 0 := fun w hw => hUsec (hWU hw)
          have hana_p0 : ∀ k : ℤ, AnalyticOnNhd ℂ (fun w : F1PhasePt => (w.2 0) ^ k) W := fun k w hw =>
            ((s3AnaCoordP 0 W w hw).zpow (hp0_ne w hw))
          have hhom_p0 : ∀ k : ℤ, f1IsHomog k W (fun w : F1PhasePt => (w.2 0) ^ k) := fun k w _ c _ => by
            dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_zpow]
          have hψW := hψ_sheaf W hWU hW hWc
          have hnat : ∀ k : ℕ, ∀ w ∈ W,
              ψ' (k : ℤ) (f1OfDrop (k : ℤ) (f1DropQ0 (fun u : F1PhasePt => (u.2 0) ^ (k : ℤ))))
                ((k : ℤ) - ((r' + 1 : ℕ) : ℤ)) w.1 w.2 = 0 := by
            intro k; induction k with
            | zero =>
              intro w hw
              have h1 : (fun u : F1PhasePt => (u.2 0) ^ (0 : ℤ)) = fun _ => 1 := funext fun _ => zpow_zero _
              rw [Nat.cast_zero, h1]; exact hD_const hWU hW hWc 1 w hw
            | succ k ihk =>
              intro w hw
              have hEq : f1ZEqOn W
                  (f1OfDrop ((k + 1 : ℕ) : ℤ) (f1DropQ0 (fun u : F1PhasePt => (u.2 0) ^ ((k + 1 : ℕ) : ℤ))))
                  (f1OfDrop ((k : ℤ) + 1) (f1DropQ0 (fun u => (u.2 0) ^ (k : ℤ) * u.2 0))) := by
                intro d u hu
                simp only [Nat.cast_add, Nat.cast_one, f1OfDrop, f1DropQ0]
                split_ifs
                · exact zpow_add_one₀ (hp0_ne u hu) (k : ℤ)
                · rfl
                · rfl
              have hcon : ψ' ((k + 1 : ℕ) : ℤ)
                    (f1OfDrop ((k + 1 : ℕ) : ℤ) (f1DropQ0 (fun u : F1PhasePt => (u.2 0) ^ ((k + 1 : ℕ) : ℤ))))
                    (((k + 1 : ℕ) : ℤ) - ((r' + 1 : ℕ) : ℤ)) w.1 w.2 =
                  ψ' ((k : ℤ) + 1)
                    (f1OfDrop ((k : ℤ) + 1) (f1DropQ0 (fun u => (u.2 0) ^ (k : ℤ) * u.2 0)))
                    (((k : ℤ) + 1) - ((r' + 1 : ℕ) : ℤ)) w.1 w.2 := by
                have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
                rw [hc]
                exact s3ZProd_congr hW ((k : ℤ) + 1) 0
                  (s3ZProd_congr hW 0 ((k : ℤ) + 1) (fun _ _ _ => rfl) (hψW.2.2.1 _ _ hEq))
                  (fun _ _ _ => rfl) _ w hw
              rw [hcon, hD_leib hWU hW hWc (k : ℤ) 1 (fun u => (u.2 0) ^ (k : ℤ)) (fun u => u.2 0)
                (hana_p0 (k : ℤ)) (hhom_p0 (k : ℤ)) (s3AnaCoordP 0 W) (fun _ _ _ _ => by simp) w hw,
                ihk w hw, zero_mul, add_zero]
              have hP0 : f1OfDrop 1 (f1DropQ0 (fun u : F1PhasePt => u.2 0)) = f1ZCoordP 0 := rfl
              rw [hP0, hψ'_P 0 _ w (hWU hw)]
              unfold f1ZCoordP f1OfDrop f1DropQ0
              have hle : (1 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 1 := by omega
              have hto : ((1 : ℤ) - (1 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
              simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false, mul_zero]
          cases n with
          | ofNat k => exact hnat k z hz
          | negSucc k =>
            let m : ℕ := k + 1
            have hm_eq : Int.negSucc k = -(m : ℤ) := rfl
            rw [hm_eq]
            have hm0 : (m : ℤ) + (-(m : ℤ)) = 0 := add_neg_cancel _
            have hEq : f1ZEqOn W
                (f1OfDrop ((m : ℤ) + (-(m : ℤ))) (f1DropQ0 (fun u => (u.2 0) ^ (m : ℤ) * (u.2 0) ^ (-(m : ℤ)))))
                (f1OfDrop 0 (f1DropQ0 (fun _ => 1))) := by
              intro d u hu
              rw [hm0]
              simp only [f1OfDrop, f1DropQ0]
              split_ifs
              · rw [← zpow_add₀ (hp0_ne u hu), add_neg_cancel, zpow_zero]
              · rfl
              · rfl
            have h1 : ψ' ((m : ℤ) + (-(m : ℤ)))
                  (f1OfDrop ((m : ℤ) + (-(m : ℤ))) (f1DropQ0 (fun u => (u.2 0) ^ (m : ℤ) * (u.2 0) ^ (-(m : ℤ)))))
                  ((m : ℤ) + (-(m : ℤ)) - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                ψ' ((m : ℤ) + (-(m : ℤ)))
                  (f1OfDrop 0 (f1DropQ0 (fun _ => 1)))
                  ((m : ℤ) + (-(m : ℤ)) - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 :=
              s3ZProd_congr hW ((m : ℤ) + (-(m : ℤ))) 0
                (s3ZProd_congr hW 0 ((m : ℤ) + (-(m : ℤ))) (fun _ _ _ => rfl) (hψW.2.2.1 _ _ hEq))
                (fun _ _ _ => rfl) ((m : ℤ) + (-(m : ℤ)) - ((r' + 1 : ℕ) : ℤ)) z hz
            have hcon : ψ' ((m : ℤ) + (-(m : ℤ)))
                  (f1OfDrop ((m : ℤ) + (-(m : ℤ))) (f1DropQ0 (fun u => (u.2 0) ^ (m : ℤ) * (u.2 0) ^ (-(m : ℤ)))))
                  ((m : ℤ) + (-(m : ℤ)) - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
              refine h1.trans ?_
              rw [hm0]; exact hD_const hWU hW hWc 1 z hz
            rw [hD_leib hWU hW hWc (m : ℤ) (-(m : ℤ))
              (fun u => (u.2 0) ^ (m : ℤ)) (fun u => (u.2 0) ^ (-(m : ℤ)))
              (hana_p0 (m : ℤ)) (hhom_p0 (m : ℤ)) (hana_p0 (-(m : ℤ))) (hhom_p0 (-(m : ℤ))) z hz,
              hnat m z hz, zero_mul, add_zero] at hcon
            exact (mul_eq_zero.mp hcon).resolve_left (zpow_ne_zero (m : ℤ) (hp0_ne z hz))
        -- Construct small conic open V' ⊆ V around q using s3Hadamard_contact_ball!
        have hq0 : q.2 0 ≠ 0 := hUsec (hVU hq)
        let x₀ : P9Pt := f1PhaseToContact q
        let F : P9Pt → ℂ := fun x => f (f1ContactToPhase x 1)
        have hF_ana : AnalyticAt ℂ F x₀ := by
          have hq_unit : f1ContactToPhase x₀ 1 = (q.1, (q.2 0)⁻¹ • q.2) := by
            ext i
            · fin_cases i <;> rfl
            · fin_cases i
              · simp [f1ContactToPhase, x₀, f1PhaseToContact, inv_mul_cancel₀ hq0]
              · simp [f1ContactToPhase, x₀, f1PhaseToContact, div_eq_inv_mul]
              · simp [f1ContactToPhase, x₀, f1PhaseToContact, div_eq_inv_mul]
          have hmem : f1ContactToPhase x₀ 1 ∈ V := by
            rw [hq_unit]; exact hVc q hq (q.2 0)⁻¹ (inv_ne_zero hq0)
          have hc2p : AnalyticAt ℂ (fun x : P9Pt => f1ContactToPhase x 1) x₀ := by
            refine AnalyticAt.prod ?_ ?_
            · refine s3AnalyticAt_fin fun i => ?_
              fin_cases i
              · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)).analyticAt x₀
              · exact (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)).analyticAt x₀
              · exact (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).analyticAt x₀
            · refine s3AnalyticAt_fin fun i => ?_
              fin_cases i
              · exact analyticAt_const
              · exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).analyticAt x₀)
              · exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)).analyticAt x₀)
          exact AnalyticAt.comp (g := f) (f := fun x : P9Pt => f1ContactToPhase x 1) (hf_ana _ hmem) hc2p
        obtain ⟨ρ, hρ, G, hG_ana, hG_eq⟩ := s3Hadamard_contact_ball hF_ana
        let W : Set F1PhasePt := {z ∈ V | f1PhaseToContact z ∈ Metric.ball x₀ ρ}
        have hW_open : IsOpen W := by
          have hcont : ContinuousOn f1PhaseToContact V := by
            refine continuousOn_pi.mpr fun j => ?_
            have hy : ∀ i : Fin 3, ContinuousOn (fun z : F1PhasePt => z.1 i) V := fun i =>
              ((continuous_apply i).comp continuous_fst).continuousOn
            have hp : ∀ i : Fin 3, ContinuousOn (fun z : F1PhasePt => z.2 i) V := fun i =>
              ((continuous_apply i).comp continuous_snd).continuousOn
            fin_cases j
            · exact hy 0
            · exact hy 1
            · exact (hp 1).div (hp 0) fun z hz => hUsec (hVU hz)
            · exact (hp 2).div (hp 0) fun z hz => hUsec (hVU hz)
            · exact hy 2
          exact hcont.isOpen_inter_preimage hV Metric.isOpen_ball
        have hW_conic : f1IsConic W := fun z hz c hc => by
          refine ⟨hVc z hz.1 c hc, ?_⟩
          have hsc : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
            ext j; fin_cases j <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          rw [hsc]; exact hz.2
        have hWV : W ⊆ V := fun _ hz => hz.1
        have hWU : W ⊆ U := hWV.trans hVU
        have hqW : q ∈ W := ⟨hq, Metric.mem_ball_self hρ⟩
        -- On W: f z = (z.2 0)^m * (F x₀ + ∑ j, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z))!
        have hcoord_ana : AnalyticOnNhd ℂ f1PhaseToContact W := fun z hz => by
          refine s3AnalyticAt_fin fun j => ?_
          fin_cases j
          · exact s3AnaCoordY 0 W z hz
          · exact s3AnaCoordY 1 W z hz
          · exact (s3AnaCoordP 1 W z hz).div (s3AnaCoordP 0 W z hz) (hUsec (hWU hz))
          · exact (s3AnaCoordP 2 W z hz).div (s3AnaCoordP 0 W z hz) (hUsec (hWU hz))
          · exact s3AnaCoordY 2 W z hz
        have hD_coord : ∀ j : Fin 5, ∀ z ∈ W,
            ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w j - x₀ j)))
              (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0 := by
          intro j z hz
          have hsub_eq : (fun w => f1PhaseToContact w j - x₀ j) =
              fun w => f1PhaseToContact w j + (-x₀ j) := funext fun w => by ring
          have hca : AnalyticOnNhd ℂ (fun w => f1PhaseToContact w j) W := fun w hw =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _ |>.comp (hcoord_ana w hw)
          have hch : f1IsHomog 0 W (fun w => f1PhaseToContact w j) := fun w _ c hc => by
            have hsc : f1PhaseToContact (w.1, c • w.2) = f1PhaseToContact w := by
              ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
            simp [hsc]
          rw [hsub_eq, hD_add hWU hW_open hW_conic 0 _ _ hca hch analyticOnNhd_const (fun _ _ _ _ => by simp) z hz,
              hD_const hWU hW_open hW_conic (-x₀ j) z hz, add_zero]
          fin_cases j
          · change ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 0))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0
            have hEq : f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 0)) = f1ZCoordY 0 := rfl
            rw [hEq, hψ'_Y 0 _ z (hWU hz)]
            unfold f1ZCoordY f1OfDrop f1DropQ0
            have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hto : ((0 : ℤ) - (0 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
          · change ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 1))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0
            have hEq : f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 1)) = f1ZCoordY 1 := rfl
            rw [hEq, hψ'_Y 1 _ z (hWU hz)]
            unfold f1ZCoordY f1OfDrop f1DropQ0
            have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hto : ((0 : ℤ) - (0 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
          · -- p_1 / p_0 = p_1 * p_0⁻¹
            change ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 2))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0
            have hEq : f1ZEqOn W (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 2)))
                (f1OfDrop (1 + (-1 : ℤ)) (f1DropQ0 (fun w => w.2 1 * (w.2 0) ^ (-1 : ℤ)))) := fun d w _ => by
              simp [f1OfDrop, f1DropQ0, f1PhaseToContact, div_eq_mul_inv]
            have hψW := hψ_sheaf W hWU hW_open hW_conic
            have hcon : ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 2))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                ψ' (1 + (-1 : ℤ)) (f1OfDrop (1 + (-1 : ℤ)) (f1DropQ0 (fun w => w.2 1 * (w.2 0) ^ (-1 : ℤ))))
                  (1 + (-1 : ℤ) - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 := by
              have h10 : (1 : ℤ) + (-1 : ℤ) = 0 := by omega
              have hEq0 : f1ZEqOn W (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 2)))
                  (f1OfDrop 0 (f1DropQ0 (fun w => w.2 1 * (w.2 0) ^ (-1 : ℤ)))) := by rwa [h10] at hEq
              rw [h10]
              exact s3ZProd_congr hW_open 0 0 (s3ZProd_congr hW_open 0 0 (fun _ _ _ => rfl) (hψW.2.2.1 _ _ hEq0))
                (fun _ _ _ => rfl) (0 - ((r' + 1 : ℕ) : ℤ)) z hz
            rw [hcon, hD_leib hWU hW_open hW_conic 1 (-1) (fun w => w.2 1) (fun w => (w.2 0) ^ (-1 : ℤ))
              (s3AnaCoordP 1 W) (fun _ _ _ _ => by simp)
              (fun w hw => (s3AnaCoordP 0 W w hw).zpow (hUsec (hWU hw)))
              (fun w _ c _ => by dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_zpow]) z hz,
              hD_p0_zpow hWU hW_open hW_conic (-1) z hz, mul_zero, zero_add]
            have hP1 : f1OfDrop 1 (f1DropQ0 (fun w : F1PhasePt => w.2 1)) = f1ZCoordP 1 := rfl
            rw [hP1, hψ'_P 1 _ z (hWU hz)]
            unfold f1ZCoordP f1OfDrop f1DropQ0
            have hle : (1 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 1 := by omega
            have hto : ((1 : ℤ) - (1 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false, zero_mul]
          · change ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 3))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0
            have hEq : f1ZEqOn W (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 3)))
                (f1OfDrop (1 + (-1 : ℤ)) (f1DropQ0 (fun w => w.2 2 * (w.2 0) ^ (-1 : ℤ)))) := fun d w _ => by
              simp [f1OfDrop, f1DropQ0, f1PhaseToContact, div_eq_mul_inv]
            have hψW := hψ_sheaf W hWU hW_open hW_conic
            have hcon : ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 3))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 =
                ψ' (1 + (-1 : ℤ)) (f1OfDrop (1 + (-1 : ℤ)) (f1DropQ0 (fun w => w.2 2 * (w.2 0) ^ (-1 : ℤ))))
                  (1 + (-1 : ℤ) - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 := by
              have h10 : (1 : ℤ) + (-1 : ℤ) = 0 := by omega
              have hEq0 : f1ZEqOn W (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 3)))
                  (f1OfDrop 0 (f1DropQ0 (fun w => w.2 2 * (w.2 0) ^ (-1 : ℤ)))) := by rwa [h10] at hEq
              rw [h10]
              exact s3ZProd_congr hW_open 0 0 (s3ZProd_congr hW_open 0 0 (fun _ _ _ => rfl) (hψW.2.2.1 _ _ hEq0))
                (fun _ _ _ => rfl) (0 - ((r' + 1 : ℕ) : ℤ)) z hz
            rw [hcon, hD_leib hWU hW_open hW_conic 1 (-1) (fun w => w.2 2) (fun w => (w.2 0) ^ (-1 : ℤ))
              (s3AnaCoordP 2 W) (fun _ _ _ _ => by simp)
              (fun w hw => (s3AnaCoordP 0 W w hw).zpow (hUsec (hWU hw)))
              (fun w _ c _ => by dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_zpow]) z hz,
              hD_p0_zpow hWU hW_open hW_conic (-1) z hz, mul_zero, zero_add]
            have hP2 : f1OfDrop 1 (f1DropQ0 (fun w : F1PhasePt => w.2 2)) = f1ZCoordP 2 := rfl
            rw [hP2, hψ'_P 2 _ z (hWU hz)]
            unfold f1ZCoordP f1OfDrop f1DropQ0
            have hle : (1 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 1 := by omega
            have hto : ((1 : ℤ) - (1 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false, zero_mul]
          · change ψ' 0 (f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 4))) (0 - ((r' + 1 : ℕ) : ℤ)) z.1 z.2 = 0
            have hEq : f1OfDrop 0 (f1DropQ0 (fun w => f1PhaseToContact w 4)) = f1ZCoordY 2 := rfl
            rw [hEq, hψ'_Y 2 _ z (hWU hz)]
            unfold f1ZCoordY f1OfDrop f1DropQ0
            have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hto : ((0 : ℤ) - (0 - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
            simp only [hle, ite_true, hto, Nat.succ_ne_zero, ite_false]
        -- Finish Q0f vanishing at q on W!
        let f_had : F1PhasePt → ℂ := fun z =>
          (z.2 0) ^ m * (F x₀ + ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z))
        have hf_eq_W : f1ZEqOn W Q0f (f1OfDrop (m + 0) (f1DropQ0 f_had)) := fun d z hz => by
          have hz0 : z.2 0 ≠ 0 := hUsec (hWU hz)
          have hunit : f1ContactToPhase (f1PhaseToContact z) 1 = (z.1, (z.2 0)⁻¹ • z.2) := by
            ext i
            · fin_cases i <;> rfl
            · fin_cases i
              · simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hz0]
              · simp [f1ContactToPhase, f1PhaseToContact, div_eq_inv_mul]
              · simp [f1ContactToPhase, f1PhaseToContact, div_eq_inv_mul]
          have hf_val : f z = f_had z := by
            have h1 := hf_hom z hz.1 (z.2 0)⁻¹ (inv_ne_zero hz0)
            have h2 : F (f1PhaseToContact z) = (z.2 0)⁻¹ ^ m * f z := by
              change f (f1ContactToPhase (f1PhaseToContact z) 1) = _
              rw [hunit, h1]
            have h3 := hG_eq (f1PhaseToContact z) hz.2
            have h4 : F (f1PhaseToContact z) = F x₀ + ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z) := by
              linear_combination h3
            dsimp only [f_had]
            rw [← h4, h2, ← mul_assoc, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero m hz0), one_mul]
          simp [Q0f, f1OfDrop, f1DropQ0, hf_val]
        have hψW := hψ_sheaf W hWU hW_open hW_conic
        have hcon : ψ' m Q0f (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 =
            ψ' (m + 0) (f1OfDrop (m + 0) (f1DropQ0 f_had)) (m + 0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 := by
          simpa [add_zero] using s3ZProd_congr hW_open m 0
            (s3ZProd_congr hW_open 0 m (fun _ _ _ => rfl) (hψW.2.2.1 _ _ hf_eq_W))
            (fun _ _ _ => rfl) (m - ((r' + 1 : ℕ) : ℤ)) q hqW
        have hQ0f_0 : Q0f (m - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = 0 := by
          unfold Q0f f1OfDrop f1DropQ0
          have hle : m - ((r' + 1 : ℕ) : ℤ) ≤ m := by omega
          have hto : (m - (m - ((r' + 1 : ℕ) : ℤ))).toNat = r' + 1 := by omega
          rw [ite_eq_left hle, hto]; exact ite_eq_right (Nat.succ_ne_zero r')
        rw [hQ0f_0, hcon]
        have hg_term : ∀ j : Fin 5,
            AnalyticOnNhd ℂ (fun z => (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z)) W ∧
            f1IsHomog 0 W (fun z => (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z)) := by
          intro j
          have ha1 : AnalyticOnNhd ℂ (fun z => f1PhaseToContact z j - x₀ j) W := fun z hz =>
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _).comp (hcoord_ana z hz)).sub analyticAt_const
          have ha2 : AnalyticOnNhd ℂ (fun z => G j (f1PhaseToContact z)) W := fun z hz =>
            (hG_ana j _ hz.2).comp (hcoord_ana z hz)
          refine ⟨s3AnaMul ha1 ha2, fun z _ c hc => ?_⟩
          have hsc : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
            ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simp [hsc]
        have hsum_ana : AnalyticOnNhd ℂ
            (fun z => F x₀ + ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z)) W :=
          s3AnaAdd analyticOnNhd_const (Finset.analyticOnNhd_fun_sum Finset.univ fun j _ => (hg_term j).1)
        have hsum_hom : f1IsHomog 0 W
            (fun z => F x₀ + ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z)) :=
          fun z hz c hc => by
            dsimp only; rw [zpow_zero, one_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            simpa using (hg_term j).2 z hz c hc
        rw [hD_leib hWU hW_open hW_conic m 0 (fun z => (z.2 0) ^ m)
              (fun z => F x₀ + ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z))
              (fun z hz => (s3AnaCoordP 0 W z hz).zpow (hUsec (hWU hz)))
              (fun z _ c _ => by dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_zpow])
              hsum_ana hsum_hom q hqW,
            hD_p0_zpow hWU hW_open hW_conic m q hqW, zero_mul, add_zero,
            hD_add hWU hW_open hW_conic 0 (fun _ => F x₀)
              (fun z => ∑ j : Fin 5, (f1PhaseToContact z j - x₀ j) * G j (f1PhaseToContact z))
              analyticOnNhd_const (fun _ _ _ _ => by simp)
              (Finset.analyticOnNhd_fun_sum Finset.univ fun j _ => (hg_term j).1)
              (fun z hz c hc => by
                dsimp only; rw [zpow_zero, one_mul]
                exact Finset.sum_congr rfl fun j _ => by simpa using (hg_term j).2 z hz c hc)
              q hqW,
            hD_const hWU hW_open hW_conic (F x₀) q hqW, zero_add,
            hD_finset_sum hWU hW_open hW_conic Finset.univ 0 _ (fun j _ => hg_term j) q hqW]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
        have ha1 : AnalyticOnNhd ℂ (fun z => f1PhaseToContact z j - x₀ j) W := fun z hz =>
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _).comp (hcoord_ana z hz)).sub analyticAt_const
        have hh1 : f1IsHomog 0 W (fun z => f1PhaseToContact z j - x₀ j) := fun z _ c hc => by
          have hsc : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
            ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simp [hsc]
        have ha2 : AnalyticOnNhd ℂ (fun z => G j (f1PhaseToContact z)) W := fun z hz =>
          (hG_ana j _ hz.2).comp (hcoord_ana z hz)
        have hh2 : f1IsHomog 0 W (fun z => G j (f1PhaseToContact z)) := fun z _ c hc => by
          have hsc : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
            ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
          simp [hsc]
        have hl := hD_leib hWU hW_open hW_conic 0 0 _ _ ha1 hh1 ha2 hh2 q hqW
        rw [add_zero] at hl
        rw [hl, hD_coord j q hqW, sub_self, zero_mul, zero_mul, add_zero]
  -- Now finish all conclusions of Clause 2!
  have hψ_eq_Ad : ∀ (m : ℤ) (A : F1ZSym), f1ZIsFormalAnalytic m U A →
      f1ZEqOn U (ψ A) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) := by
    intro m A hA d q hq
    have hψ'A : f1ZEqOn U (ψ' m A) A := fun e z hz => by
      by_cases hgt : m < e
      · rw [(hψ'_formal subset_rfl hU hUc m A hA).1.2.2.1 e hgt z hz, hA.2.2.1 e hgt z hz]
      · set r : ℕ := (m - e).toNat
        have her : e = m - (r : ℤ) := by omega
        rw [her]; exact hψ'_all_drops r U subset_rfl hU hUc m A hA z hz
    have hψA := (hψU.2.2.2.2.2.2.1 m A hA).1
    have hL : f1ZEqOn U (f1ZProd m 0 (f1ZProd 0 m P (ψ' m A)) (f1ZAdjoint 0 P)) (ψ A) := fun e z hz => by
      have hPaψA := s3ZProd_formalAnalytic hF1 hPadj_f hψA
      have h1 : f1ZEqOn U (f1ZProd 0 m P (ψ' m A)) (f1ZProd m 0 (ψ A) P) := fun e' z' hz' => by
        calc
          f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A)) P) e' z'.1 z'.2
              = f1ZProd m 0 (f1ZProd 0 m P (f1ZProd 0 m (f1ZAdjoint 0 P) (ψ A))) P e' z'.1 z'.2 := by
              simpa [zero_add] using (s3ZProd_assoc hF1 hP_f hPaψA hP_f e' z' hz').symm
          _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P (f1ZAdjoint 0 P)) (ψ A)) P e' z'.1 z'.2 :=
              s3ZProd_congr hU m 0 (fun e'' z'' hz'' => by simpa only [zero_add] using (s3ZProd_assoc hF1 hP_f hPadj_f hψA e'' z'' hz'').symm)
                (fun _ _ _ => rfl) e' z' hz'
          _ = f1ZProd m 0 (f1ZProd 0 m f1ZOne (ψ A)) P e' z'.1 z'.2 :=
              s3ZProd_congr hU m 0 (s3ZProd_congr hU 0 m hUnitR (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e' z' hz'
          _ = f1ZProd m 0 (ψ A) P e' z'.1 z'.2 :=
              s3ZProd_congr hU m 0 (s3ZProd_one_left hF1 hψA) (fun _ _ _ => rfl) e' z' hz'
      calc
        f1ZProd m 0 (f1ZProd 0 m P (ψ' m A)) (f1ZAdjoint 0 P) e z.1 z.2
            = f1ZProd m 0 (f1ZProd m 0 (ψ A) P) (f1ZAdjoint 0 P) e z.1 z.2 :=
            s3ZProd_congr hU m 0 h1 (fun _ _ _ => rfl) e z hz
        _ = f1ZProd m 0 (ψ A) (f1ZProd 0 0 P (f1ZAdjoint 0 P)) e z.1 z.2 := by
            simpa [add_zero] using s3ZProd_assoc hF1 hψA hP_f hPadj_f e z hz
        _ = f1ZProd m 0 (ψ A) f1ZOne e z.1 z.2 :=
            s3ZProd_congr hU m 0 (fun _ _ _ => rfl) hUnitR e z hz
        _ = ψ A e z.1 z.2 := s3ZProd_one_right hF1 hψA e z hz
    exact (hL d q hq).symm.trans
      (s3ZProd_congr hU m 0 (s3ZProd_congr hU 0 m (fun _ _ _ => rfl) hψ'A) (fun _ _ _ => rfl) d q hq)
  refine ⟨P, hP_f, hP1, hUnitL, hUnitR, hAdj_eq_Inv, hψ_eq_Ad, ?_, ?_⟩
  · intro P' hP' hP'1 hP'Ad
    refine s3Euler_uniqueness hF1 U P' P hP' hP'1 hP_f hP1 fun i d q hq => ?_
    exact (hP'Ad i d q hq).symm.trans ((hψ_eq_Ad 0 (f1ZCoordY i) (hY_f i) d q hq).trans
      (s3ZProd_congr hU 0 0 (fun _ _ _ => rfl) hAdj_eq_Inv d q hq))
  · intro G hG hG1
    have hEq := hψ_eq_Ad 0 G hG
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [hEq 0 q hq]
      change f1Principal (0 + 0) (f1ZProd 0 0 (f1ZProd 0 0 P G) (f1ZAdjoint 0 P)) q = G 0 q.1 q.2
      rw [s3ZProd_principal, show f1Principal 0 (f1ZProd 0 0 P G) q = P 0 q.1 q.2 * G 0 q.1 q.2 from
        s3ZProd_principal 0 0 P G q, hP1.2 q hq, hG1.2 q hq,
        show f1Principal 0 (f1ZAdjoint 0 P) q = 1 from hPadj1.2 q hq]; ring
    · -- Compute degree -1 of (P ∘ G) ∘ P^*: equals P_{-1} + G_{-1} + (P^*)_{-1} = G_{-1}!
      rw [hEq (-1) q hq]
      have hPG_0 : ∀ z ∈ U, f1ZProd 0 0 P G 0 z.1 z.2 = 1 := fun z hz => by
        change f1Principal (0 + 0) (f1ZProd 0 0 P G) z = 1
        rw [s3ZProd_principal, show f1Principal 0 P z = 1 from hP1.2 z hz,
            show f1Principal 0 G z = 1 from hG1.2 z hz, one_mul]
      have hneg1 : ∀ (A B : F1ZSym), (∀ z ∈ U, A 0 z.1 z.2 = 1) → (∀ z ∈ U, B 0 z.1 z.2 = 1) →
          f1ZProd 0 0 A B (-1) q.1 q.2 = A (-1) q.1 q.2 + B (-1) q.1 q.2 := by
        intro A B hA0 hB0
        unfold f1ZProd f1OfDrop f1DropProd
        have hle : (-1 : ℤ) ≤ 0 + 0 := by omega
        have hto : (0 + 0 - (-1 : ℤ)).toNat = 1 := by omega
        rw [ite_eq_left hle, hto]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, s3MultiSum_zero, s3MultiSum_one, f1MultiFact,
          Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
          f1IterP, f1IterY, Function.iterate_zero, Function.iterate_one, id_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hAconst : Set.EqOn (f1Piece (f1ToDrop 0 A) 0) (fun _ => 1) U := fun z hz => hA0 z hz
        have hBconst : Set.EqOn (f1Piece (f1ToDrop 0 B) 0) (fun _ => 1) U := fun z hz => hB0 z hz
        have hd0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 A) 0) q = 0 := fun i => by
          rw [s3DP_congr i hU hAconst hq, s3DP_const]
        have hd1 : ∀ i : Fin 3, f1DY i (f1Piece (f1ToDrop 0 B) 0) q = 0 := fun i => by
          rw [s3DY_congr i hU hBconst hq, s3DY_const]
        rw [hd0 0, hd0 1, hd0 2, hd1 0, hd1 1, hd1 2]
        simp only [f1Piece, f1ToDrop, Nat.cast_zero, Nat.cast_one, sub_zero, zero_sub,
          hA0 q hq, hB0 q hq]
        ring
      have hPadj_neg1 : f1ZAdjoint 0 P (-1) q.1 q.2 = -P (-1) q.1 q.2 := by
        have h0 := hneg1 (f1ZAdjoint 0 P) P (fun z hz => hPadj1.2 z hz) (fun z hz => hP1.2 z hz)
        have h1 : f1ZProd 0 0 (f1ZAdjoint 0 P) P (-1) q.1 q.2 = 0 := by
          rw [hUnitL (-1) q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]
        linear_combination h1 - h0
      rw [hneg1 (f1ZProd 0 0 P G) (f1ZAdjoint 0 P) hPG_0 (fun z hz => hPadj1.2 z hz),
          hneg1 P G (fun z hz => hP1.2 z hz) (fun z hz => hG1.2 z hz), hPadj_neg1]
      ring


/-! ### Part 4: Structured Quantization Atlas Gauge Transport and Nontrivial Witness (Clause 3) -/

private theorem s3Analytic_toFormal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private theorem s3ZAnalytic_mono {m : ℤ} {V U : Set F1PhasePt} (hVU : V ⊆ U)
    (hV : IsOpen V) (hVc : f1IsConic V) {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hV, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem s3ZAnalytic_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hdp := (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2
  have hto : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p; unfold f1ToDrop f1ZProd f1OfDrop
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    have hto' : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
    rw [ite_eq_left hle, hto']; rfl
  refine ⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; exact ite_eq_right (by omega), ?_⟩
  rwa [hto]

private theorem s3ZAnalytic_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hda := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1
  have hto : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    ext r y p; unfold f1ToDrop f1ZAdjoint f1OfDrop
    have hle : m - (r : ℤ) ≤ m := by omega
    have hto' : (m - (m - (r : ℤ))).toNat = r := by omega
    rw [ite_eq_left hle, hto']; rfl
  refine ⟨fun d hd q _ => by unfold f1ZAdjoint f1OfDrop; exact ite_eq_right (by omega), ?_⟩
  rwa [hto]

private theorem s3ZAnalytic_sub_drop_clean {m : ℤ} (k : ℕ) {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q)
    (heq : ∀ r : ℕ, r < k → ∀ q ∈ U, P (m - r) q.1 q.2 = Q (m - r) q.1 q.2) :
    f1ZIsAnalytic (m - k) U (f1ZSub P Q) := by
  have hfil : f1InFiltration (m - k) U (f1ZSub P Q) := by
    intro d hd q hq
    unfold f1ZSub
    by_cases hgt : m < d
    · rw [hP.1 d hgt q hq, hQ.1 d hgt q hq, sub_self]
    · set r : ℕ := (m - d).toNat
      have hrk : r < k := by omega
      have hdr : d = m - (r : ℤ) := by omega
      rw [hdr]; exact sub_eq_zero.mpr (heq r hrk q hq)
  refine ⟨hfil, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have hdeg : m - (k : ℤ) - (r : ℤ) = m - ((k + r : ℕ) : ℤ) := by push_cast; ring
    have hEq : f1Piece (f1ToDrop (m - k) (f1ZSub P Q)) r =
        fun z => f1Piece (f1ToDrop m P) (k + r) z - f1Piece (f1ToDrop m Q) (k + r) z := by
      ext z; unfold f1Piece f1ToDrop f1ZSub; rw [hdeg]
    rw [hEq, hdeg]
    refine ⟨s3AnaSub (hP.2.2.2.1 (k + r)).1 (hQ.2.2.2.1 (k + r)).1, fun q hq c hc => ?_⟩
    dsimp only
    rw [(hP.2.2.2.1 (k + r)).2 q hq c hc, (hQ.2.2.2.1 (k + r)).2 q hq c hc]; ring
  · obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hQ.2.2.2.2 K hK hKU
    let A := max A1 A2
    have hA : 0 < A := lt_of_lt_of_le hA1 (le_max_left _ _)
    refine ⟨(M1 + M2) * (2 * A) ^ k * (k.factorial : ℝ), 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
    have hdeg : m - (k : ℤ) - (r : ℤ) = m - ((k + r : ℕ) : ℤ) := by push_cast; ring
    have hEq : f1ToDrop (m - k) (f1ZSub P Q) r q.1 q.2 =
        f1ToDrop m P (k + r) q.1 q.2 - f1ToDrop m Q (k + r) q.1 q.2 := by
      unfold f1ToDrop f1ZSub; rw [hdeg]
    rw [hEq]
    have h1 : ‖f1ToDrop m P (k + r) q.1 q.2‖ ≤ M1 * A ^ (k + r) * ((k + r).factorial : ℝ) :=
      le_trans (hb1 (k + r) q hq) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) (k + r)) hM1)
        (Nat.cast_nonneg _))
    have h2 : ‖f1ToDrop m Q (k + r) q.1 q.2‖ ≤ M2 * A ^ (k + r) * ((k + r).factorial : ℝ) :=
      le_trans (hb2 (k + r) q hq) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) (k + r)) hM2)
        (Nat.cast_nonneg _))
    have hfact : ((k + r).factorial : ℝ) ≤ (2 : ℝ) ^ (k + r) * ((k.factorial : ℝ) * (r.factorial : ℝ)) := by
      have hchoose : Nat.choose (k + r) k ≤ 2 ^ (k + r) := by
        have h := Nat.sum_range_choose (k + r)
        have hmem : k ∈ Finset.range (k + r + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq h)
      have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
      rw [Nat.add_sub_cancel_left] at hmul
      have hnat : (k + r).factorial ≤ 2 ^ (k + r) * (k.factorial * r.factorial) := by
        rw [← hmul]
        calc
          Nat.choose (k + r) k * k.factorial * r.factorial
              = Nat.choose (k + r) k * (k.factorial * r.factorial) := mul_assoc _ _ _
          _ ≤ 2 ^ (k + r) * (k.factorial * r.factorial) := Nat.mul_le_mul_right _ hchoose
      exact_mod_cast hnat
    calc
      ‖f1ToDrop m P (k + r) q.1 q.2 - f1ToDrop m Q (k + r) q.1 q.2‖
          ≤ ‖f1ToDrop m P (k + r) q.1 q.2‖ + ‖f1ToDrop m Q (k + r) q.1 q.2‖ := norm_sub_le _ _
      _ ≤ (M1 + M2) * A ^ (k + r) * ((k + r).factorial : ℝ) := by linarith
      _ ≤ (M1 + M2) * A ^ (k + r) * ((2 : ℝ) ^ (k + r) * ((k.factorial : ℝ) * (r.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = ((M1 + M2) * (2 * A) ^ k * (k.factorial : ℝ)) * (2 * A) ^ r * (r.factorial : ℝ) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring

private theorem s3ModFNeg2_prod_neg1 {U : Set F1PhasePt} (hU : IsOpen U) {A B : F1ZSym}
    (hA0 : ∀ q ∈ U, A 0 q.1 q.2 = 1) (hB0 : ∀ q ∈ U, B 0 q.1 q.2 = 1) :
    (∀ q ∈ U, f1ZProd 0 0 A B 0 q.1 q.2 = 1) ∧
    (∀ q ∈ U, f1ZProd 0 0 A B (-1) q.1 q.2 = A (-1) q.1 q.2 + B (-1) q.1 q.2) := by
  refine ⟨fun q hq => by
    change f1Principal (0 + 0) (f1ZProd 0 0 A B) q = 1
    rw [s3ZProd_principal, show f1Principal 0 A q = 1 from hA0 q hq,
        show f1Principal 0 B q = 1 from hB0 q hq, one_mul],
    fun q hq => ?_⟩
  unfold f1ZProd f1OfDrop f1DropProd
  have hle : (-1 : ℤ) ≤ 0 + 0 := by omega
  have hto : (0 + 0 - (-1 : ℤ)).toNat = 1 := by omega
  rw [ite_eq_left hle, hto]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, s3MultiSum_zero, s3MultiSum_one, f1MultiFact,
    Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
    f1IterP, f1IterY, Function.iterate_zero, Function.iterate_one, id_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hAconst : Set.EqOn (f1Piece (f1ToDrop 0 A) 0) (fun _ => 1) U := fun z hz => hA0 z hz
  have hBconst : Set.EqOn (f1Piece (f1ToDrop 0 B) 0) (fun _ => 1) U := fun z hz => hB0 z hz
  have hd0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 A) 0) q = 0 := fun i => by
    rw [s3DP_congr i hU hAconst hq, s3DP_const]
  have hd1 : ∀ i : Fin 3, f1DY i (f1Piece (f1ToDrop 0 B) 0) q = 0 := fun i => by
    rw [s3DY_congr i hU hBconst hq, s3DY_const]
  rw [hd0 0, hd0 1, hd0 2, hd1 0, hd1 1, hd1 2]
  simp only [f1Piece, f1ToDrop, Nat.cast_zero, Nat.cast_one, sub_zero, zero_sub,
    hA0 q hq, hB0 q hq]
  ring

private theorem s3ModFNeg2_conj {U : Set F1PhasePt} (hU : IsOpen U) {g G : F1ZSym}
    (hg0 : ∀ q ∈ U, g 0 q.1 q.2 = 1) (hga0 : ∀ q ∈ U, f1ZAdjoint 0 g 0 q.1 q.2 = 1)
    (hgun : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 g) g) f1ZOne)
    (hG0 : ∀ q ∈ U, G 0 q.1 q.2 = 1) :
    f1ModFNeg2 U (f1ZProd 0 0 (f1ZProd 0 0 g G) (f1ZAdjoint 0 g)) G ∧
    f1ModFNeg2 U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 g) G) g) G := by
  have h1 := s3ModFNeg2_prod_neg1 hU hg0 hG0
  have h2 := s3ModFNeg2_prod_neg1 hU h1.1 hga0
  have h3 := s3ModFNeg2_prod_neg1 hU hga0 hG0
  have h4 := s3ModFNeg2_prod_neg1 hU h3.1 hg0
  have hga_neg1 : ∀ q ∈ U, f1ZAdjoint 0 g (-1) q.1 q.2 = -g (-1) q.1 q.2 := fun q hq => by
    have hu := (s3ModFNeg2_prod_neg1 hU hga0 hg0).2 q hq
    have h0 : f1ZProd 0 0 (f1ZAdjoint 0 g) g (-1) q.1 q.2 = 0 := by
      rw [hgun (-1) q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]
    linear_combination h0 - hu
  refine ⟨⟨fun q hq => (h2.1 q hq).trans (hG0 q hq).symm, fun q hq => by
      rw [h2.2 q hq, h1.2 q hq, hga_neg1 q hq]; ring⟩,
    ⟨fun q hq => (h4.1 q hq).trans (hG0 q hq).symm, fun q hq => by
      rw [h4.2 q hq, h3.2 q hq, hga_neg1 q hq]; ring⟩⟩

private theorem s3StructuredAtlas_transport (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (ι : Type) (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
    (E : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (g : ι → F1ZSym)
    (hQ : f1IsStructuredQuantization U O O3 O4 φ C E)
    (hg : ∀ i, f1ZIsAnalytic 0 (U i) (g i) ∧ f1FirstUnitClass (U i) (g i) ∧
      f1ZEqOn (U i) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne ∧
      f1ZEqOn (U i) (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (g i))) f1ZOne) :
    let φ' : ι → ι → ℤ → F1ZSym → F1ZSym := fun i j m P =>
      f1ZProd m 0
        (f1ZProd 0 m (g i)
          (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j))))
        (f1ZAdjoint 0 (g i))
    let C' : ι → ι → ι → F1ZSym := fun i j k =>
      f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))
    (∀ i j m m' P, m ≤ m' → f1ZIsAnalytic m (U j) P →
      f1ZEqOn (O i j) (φ' i j m' P) (φ' i j m P)) ∧
    (∀ i j m P, f1ZIsAnalytic m (U j) P →
      f1ZIsAnalytic m (O i j) (φ' i j m P) ∧
      (∀ q ∈ O i j, f1Principal m (φ' i j m P) q = E i j (f1Principal m P) q) ∧
      f1ZEqOn (O i j) (φ' i j m (f1ZAdjoint m P)) (f1ZAdjoint m (φ' i j m P))) ∧
    (∀ i j m n P Q, f1ZIsAnalytic m (U j) P → f1ZIsAnalytic n (U j) Q →
      f1ZEqOn (O i j) (φ' i j (m + n) (f1ZProd m n P Q))
        (f1ZProd m n (φ' i j m P) (φ' i j n Q))) ∧
    (∀ i j k,
      f1FirstUnitClass (O3 i j k) (C' i j k) ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C' i j k)) (C' i j k)) f1ZOne ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C' i j k) (f1ZAdjoint 0 (C' i j k))) f1ZOne ∧
      f1ModFNeg2 (O3 i j k) (C' i j k) (C i j k)) ∧
    (∀ i j k m P, f1ZIsAnalytic m (U k) P →
      f1ZEqOn (O3 i j k) (φ' i j m (φ' j k m P))
        (f1ZProd m 0 (f1ZProd 0 m (C' i j k) (φ' i k m P)) (f1ZAdjoint 0 (C' i j k)))) ∧
    (∀ i j k l,
      f1ZEqOn (O4 i j k l)
        (f1ZProd 0 0 (C' i j k) (C' i k l))
        (f1ZProd 0 0 (φ' i j 0 (C' j k l)) (C' i j l))) ∧
    (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      f1ModFNeg2 (O i j) (φ' i j 0 G) (φ i j G)) := by
  rcases hQ with ⟨hU, hO, hO3, hO4, hφU, hφO, hφO3, hC, hTrip, hQuad⟩
  -- Basic helpers for g_i and g_i^* on U i, O i j, O3 i j k, O4 i j k l:
  have hga : ∀ i, f1ZIsAnalytic 0 (U i) (f1ZAdjoint 0 (g i)) := fun i =>
    s3ZAnalytic_adjoint hF1 (hg i).1
  have hga0 : ∀ i, ∀ q ∈ U i, f1ZAdjoint 0 (g i) 0 q.1 q.2 = 1 := fun i q hq => by
    change f1Principal 0 (f1ZAdjoint 0 (g i)) q = 1
    rw [s3ZAdjoint_principal (s3Analytic_toFormal (hg i).1) hq, zpow_zero, one_mul]
    exact (hg i).2.1.2 q hq
  have hgO : ∀ i j, f1ZIsAnalytic 0 (O i j) (g i) := fun i j =>
    s3ZAnalytic_mono (hO i j).2.2 (hO i j).1 (hO i j).2.1 (hg i).1
  have hgaO : ∀ i j, f1ZIsAnalytic 0 (O i j) (f1ZAdjoint 0 (g i)) := fun i j =>
    s3ZAnalytic_mono (hO i j).2.2 (hO i j).1 (hO i j).2.1 (hga i)
  have hgO3 : ∀ i j k, f1ZIsAnalytic 0 (O3 i j k) (g i) := fun i j k =>
    s3ZAnalytic_mono ((hO3 i j k).2.2.1.trans (hO i j).2.2) (hO3 i j k).1 (hO3 i j k).2.1 (hg i).1
  have hgaO3 : ∀ i j k, f1ZIsAnalytic 0 (O3 i j k) (f1ZAdjoint 0 (g i)) := fun i j k =>
    s3ZAnalytic_mono ((hO3 i j k).2.2.1.trans (hO i j).2.2) (hO3 i j k).1 (hO3 i j k).2.1 (hga i)
  have hO4_U : ∀ i j k l, O4 i j k l ⊆ U i := fun i j k l =>
    ((hO4 i j k l).2.2.1.trans (hO3 i j k).2.2.1).trans (hO i j).2.2
  have hgO4 : ∀ i j k l, f1ZIsAnalytic 0 (O4 i j k l) (g i) := fun i j k l =>
    s3ZAnalytic_mono (hO4_U i j k l) (hO4 i j k l).1 (hO4 i j k l).2.1 (hg i).1
  have hgaO4 : ∀ i j k l, f1ZIsAnalytic 0 (O4 i j k l) (f1ZAdjoint 0 (g i)) := fun i j k l =>
    s3ZAnalytic_mono (hO4_U i j k l) (hO4 i j k l).1 (hO4 i j k l).2.1 (hga i)
  -- Conjugation algebra on any open conic V:
  have hconj_mul : ∀ {V : Set F1PhasePt} {m n : ℤ} {u A B : F1ZSym},
      f1ZIsFormalAnalytic 0 V u →
      f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 u) u) f1ZOne →
      f1ZIsFormalAnalytic m V A → f1ZIsFormalAnalytic n V B →
      f1ZEqOn V
        (f1ZProd m n (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u))
          (f1ZProd n 0 (f1ZProd 0 n u B) (f1ZAdjoint 0 u)))
        (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) u (f1ZProd m n A B)) (f1ZAdjoint 0 u)) := by
    intro V m n u A B hu hun hA hB d q hq
    have hua := s3ZAdjoint_formalAnalytic hF1 hu
    have huA := s3ZProd_formalAnalytic hF1 hu hA
    have huB := s3ZProd_formalAnalytic hF1 hu hB
    have huAB := s3ZProd_formalAnalytic hF1 hu (s3ZProd_formalAnalytic hF1 hA hB)
    have hBu := s3ZProd_formalAnalytic hF1 huB hua
    have hmid : f1ZEqOn V
        (f1ZProd 0 n (f1ZAdjoint 0 u) (f1ZProd n 0 (f1ZProd 0 n u B) (f1ZAdjoint 0 u)))
        (f1ZProd n 0 B (f1ZAdjoint 0 u)) := fun e z hz => by
      calc
        f1ZProd 0 n (f1ZAdjoint 0 u) (f1ZProd n 0 (f1ZProd 0 n u B) (f1ZAdjoint 0 u)) e z.1 z.2
            = f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 u) (f1ZProd 0 n u B)) (f1ZAdjoint 0 u) e z.1 z.2 := by
              simpa [zero_add] using (s3ZProd_assoc hF1 hua huB hua e z hz).symm
        _ = f1ZProd n 0 (f1ZProd 0 n (f1ZProd 0 0 (f1ZAdjoint 0 u) u) B) (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 n 0 (fun e' z' hz' => by simpa only [zero_add] using (s3ZProd_assoc hF1 hua hu hB e' z' hz').symm)
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd n 0 (f1ZProd 0 n f1ZOne B) (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 n 0 (s3ZProd_congr hu.1 0 n hun (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd n 0 B (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 n 0 (s3ZProd_one_left hF1 hB) (fun _ _ _ => rfl) e z hz
    calc
      f1ZProd m n (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u))
          (f1ZProd n 0 (f1ZProd 0 n u B) (f1ZAdjoint 0 u)) d q.1 q.2
          = f1ZProd m n (f1ZProd 0 m u A)
              (f1ZProd 0 n (f1ZAdjoint 0 u) (f1ZProd n 0 (f1ZProd 0 n u B) (f1ZAdjoint 0 u))) d q.1 q.2 := by
            simpa [add_zero, zero_add] using s3ZProd_assoc hF1 huA hua hBu d q hq
      _ = f1ZProd m n (f1ZProd 0 m u A) (f1ZProd n 0 B (f1ZAdjoint 0 u)) d q.1 q.2 :=
            s3ZProd_congr hu.1 m n (fun _ _ _ => rfl) hmid d q hq
      _ = f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m u A) B) (f1ZAdjoint 0 u) d q.1 q.2 := by
            simpa [add_zero] using (s3ZProd_assoc hF1 huA hB hua d q hq).symm
      _ = f1ZProd (m + n) 0 (f1ZProd 0 (m + n) u (f1ZProd m n A B)) (f1ZAdjoint 0 u) d q.1 q.2 :=
            s3ZProd_congr hu.1 (m + n) 0
              (fun e z hz => by simpa [zero_add] using s3ZProd_assoc hF1 hu hA hB e z hz)
              (fun _ _ _ => rfl) d q hq
  have hconj_cancel : ∀ {V : Set F1PhasePt} {m : ℤ} {u A : F1ZSym},
      f1ZIsFormalAnalytic 0 V u →
      f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 u) u) f1ZOne →
      f1ZEqOn V (f1ZProd 0 0 u (f1ZAdjoint 0 u)) f1ZOne →
      f1ZIsFormalAnalytic m V A →
      f1ZEqOn V
        (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 u) (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u))) u) A := by
    intro V m u A hu hunL hunR hA d q hq
    have hua := s3ZAdjoint_formalAnalytic hF1 hu
    have huA := s3ZProd_formalAnalytic hF1 hu hA
    have hinner : f1ZEqOn V
        (f1ZProd 0 m (f1ZAdjoint 0 u) (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u)))
        (f1ZProd m 0 A (f1ZAdjoint 0 u)) := fun e z hz => by
      calc
        f1ZProd 0 m (f1ZAdjoint 0 u) (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u)) e z.1 z.2
            = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 u) (f1ZProd 0 m u A)) (f1ZAdjoint 0 u) e z.1 z.2 := by
              simpa [zero_add] using (s3ZProd_assoc hF1 hua huA hua e z hz).symm
        _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 u) u) A) (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 m 0 (fun e' z' hz' => by simpa only [zero_add] using (s3ZProd_assoc hF1 hua hu hA e' z' hz').symm)
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd m 0 (f1ZProd 0 m f1ZOne A) (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 m 0 (s3ZProd_congr hu.1 0 m hunL (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd m 0 A (f1ZAdjoint 0 u) e z.1 z.2 :=
              s3ZProd_congr hu.1 m 0 (s3ZProd_one_left hF1 hA) (fun _ _ _ => rfl) e z hz
    calc
      f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 u) (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u))) u d q.1 q.2
          = f1ZProd m 0 (f1ZProd m 0 A (f1ZAdjoint 0 u)) u d q.1 q.2 :=
            s3ZProd_congr hu.1 m 0 hinner (fun _ _ _ => rfl) d q hq
      _ = f1ZProd m 0 A (f1ZProd 0 0 (f1ZAdjoint 0 u) u) d q.1 q.2 := by
            simpa [add_zero] using s3ZProd_assoc hF1 hA hua hu d q hq
      _ = f1ZProd m 0 A f1ZOne d q.1 q.2 :=
            s3ZProd_congr hu.1 m 0 (fun _ _ _ => rfl) hunL d q hq
      _ = A d q.1 q.2 := s3ZProd_one_right hF1 hA d q hq
  have hconj_adj : ∀ {V : Set F1PhasePt} {m : ℤ} {u A : F1ZSym},
      f1ZIsFormalAnalytic 0 V u → f1ZIsFormalAnalytic m V A →
      f1ZEqOn V
        (f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u)))
        (f1ZProd m 0 (f1ZProd 0 m u (f1ZAdjoint m A)) (f1ZAdjoint 0 u)) := by
    intro V m u A hu hA d q hq
    have hua := s3ZAdjoint_formalAnalytic hF1 hu
    have huA := s3ZProd_formalAnalytic hF1 hu hA
    have hAa := s3ZAdjoint_formalAnalytic hF1 hA
    calc
      f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m u A) (f1ZAdjoint 0 u)) d q.1 q.2
          = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 u)) (f1ZAdjoint m (f1ZProd 0 m u A)) d q.1 q.2 := by
            simpa [add_zero] using s3ZAdjoint_prod hF1 huA hua d q hq
      _ = f1ZProd 0 m u (f1ZProd m 0 (f1ZAdjoint m A) (f1ZAdjoint 0 u)) d q.1 q.2 :=
            s3ZProd_congr hu.1 0 m (s3ZAdjoint_invol hF1 hu)
              (fun e z hz => by simpa [zero_add] using s3ZAdjoint_prod hF1 hu hA e z hz) d q hq
      _ = f1ZProd m 0 (f1ZProd 0 m u (f1ZAdjoint m A)) (f1ZAdjoint 0 u) d q.1 q.2 := by
            simpa [zero_add] using (s3ZProd_assoc hF1 hu hAa hua d q hq).symm
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Compatibility with filtration inclusions m ≤ m':
    intro i j m m' P hmm' hP d q hq
    have hgj := s3Analytic_toFormal (hg j).1
    have hgja := s3Analytic_toFormal (hga j)
    have hPf := s3Analytic_toFormal hP
    have h1 : f1ZEqOn (U j)
        (f1ZProd m' 0 (f1ZProd 0 m' (f1ZAdjoint 0 (g j)) P) (g j))
        (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j)) := fun e z hz => by
      have ha := s3ZProd_order_indep hF1 (le_refl 0) hmm' hgja hPf
      have hb := s3ZProd_order_indep hF1 hmm' (le_refl 0)
        (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hgja hPf) hgj e z hz
      exact (s3ZProd_congr (hU j).1 m' 0 ha (fun _ _ _ => rfl) e z hz).trans hb
    have hQana : f1ZIsAnalytic m (U j) (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j)) := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga j) hP) (hg j).1
    have hφQ := s3Analytic_toFormal ((hφU i j).2.2.2.2.1 m _ hQana).1
    have hφeq := (hφU i j).1 _ _ h1
    have hgi := s3Analytic_toFormal (hgO i j)
    have hgia := s3Analytic_toFormal (hgaO i j)
    calc
      f1ZProd m' 0 (f1ZProd 0 m' (g i) (φ i j (f1ZProd m' 0 (f1ZProd 0 m' (f1ZAdjoint 0 (g j)) P) (g j))))
          (f1ZAdjoint 0 (g i)) d q.1 q.2
          = f1ZProd m' 0 (f1ZProd 0 m' (g i) (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j))))
              (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
            s3ZProd_congr (hO i j).1 m' 0 (s3ZProd_congr (hO i j).1 0 m' (fun _ _ _ => rfl) hφeq)
              (fun _ _ _ => rfl) d q hq
      _ = f1ZProd m' 0 (f1ZProd 0 m (g i) (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j))))
            (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
            s3ZProd_congr (hO i j).1 m' 0 (s3ZProd_order_indep hF1 (le_refl 0) hmm' hgi hφQ)
              (fun _ _ _ => rfl) d q hq
      _ = f1ZProd m 0 (f1ZProd 0 m (g i) (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j))))
            (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
            s3ZProd_order_indep hF1 hmm' (le_refl 0)
              (by simpa only [zero_add] using s3ZProd_formalAnalytic hF1 hgi hφQ) hgia d q hq
  · -- (b) Analyticity, principal symbol E, and formal adjoint preservation:
    intro i j m P hP
    let Q := f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j)
    have hQana : f1ZIsAnalytic m (U j) Q := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga j) hP) (hg j).1
    have hφQ := (hφU i j).2.2.2.2.1 m Q hQana
    have hφP := (hφU i j).2.2.2.2.1 m P hP
    refine ⟨?_, ?_, ?_⟩
    · simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hgO i j) hφQ.1) (hgaO i j)
    · intro q hq
      have hpr1 : f1Principal m (f1ZProd m 0 (f1ZProd 0 m (g i) (φ i j Q)) (f1ZAdjoint 0 (g i))) q =
          f1Principal m (φ i j Q) q := by
        have hp1 := s3ZProd_principal m 0 (f1ZProd 0 m (g i) (φ i j Q)) (f1ZAdjoint 0 (g i)) q
        have hp2 := s3ZProd_principal 0 m (g i) (φ i j Q) q
        simp only [add_zero, zero_add] at hp1 hp2
        rw [hp1, hp2]
        have hg1 : f1Principal 0 (g i) q = 1 := (hg i).2.1.2 q ((hO i j).2.2 hq)
        have hga1 : f1Principal 0 (f1ZAdjoint 0 (g i)) q = 1 := hga0 i q ((hO i j).2.2 hq)
        rw [hg1, hga1]; ring
      rw [hpr1]
      -- Show φ i j Q and φ i j P have the same principal symbol on O i j via R := Q - P ∈ F_{m-1}(U j)!
      have hQP0 : ∀ r : ℕ, r < 1 → ∀ z ∈ U j, Q (m - r) z.1 z.2 = P (m - r) z.1 z.2 := by
        intro r hr z hz
        have hr0 : r = 0 := by omega
        subst hr0; rw [Nat.cast_zero, sub_zero]
        have hp1 := s3ZProd_principal m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j) z
        have hp2 := s3ZProd_principal 0 m (f1ZAdjoint 0 (g j)) P z
        simp only [add_zero, zero_add] at hp1 hp2
        change f1Principal m Q z = f1Principal m P z
        rw [hp1, hp2]
        have hg1 : f1Principal 0 (g j) z = 1 := (hg j).2.1.2 z hz
        have hga1 : f1Principal 0 (f1ZAdjoint 0 (g j)) z = 1 := hga0 j z hz
        rw [hg1, hga1]; ring
      have hR := s3ZAnalytic_sub_drop_clean 1 hQana hP hQP0
      have hφR := ((hφU i j).2.2.2.2.1 (m - 1) (f1ZSub Q P) hR).1
      have hQ_eq : f1ZEqOn (U j) Q (f1ZAdd P (f1ZSub Q P)) := fun e z _ => by simp [f1ZAdd, f1ZSub]
      have hφ_eq := ((hφU i j).1 Q _ hQ_eq m q hq).trans ((hφU i j).2.2.1 P (f1ZSub Q P) m q hq)
      change φ i j Q m q.1 q.2 = E i j (f1Principal m P) q
      rw [hφ_eq]
      unfold f1ZAdd
      rw [hφR.1 m (by omega) q hq, add_zero]
      exact hφP.2 q hq
    · intro d q hq
      have hgj := s3Analytic_toFormal (hg j).1
      have hPf := s3Analytic_toFormal hP
      have hgi := s3Analytic_toFormal (hgO i j)
      have hQadj : f1ZEqOn (U j)
          (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) (f1ZAdjoint m P)) (g j))
          (f1ZAdjoint m Q) := fun e z hz => by
        have h1 := hconj_adj (s3ZAdjoint_formalAnalytic hF1 hgj) hPf e z hz
        have h2 : f1ZEqOn (U j)
            (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (f1ZAdjoint 0 (f1ZAdjoint 0 (g j)))) Q :=
          s3ZProd_congr (hU j).1 m 0 (fun _ _ _ => rfl) (s3ZAdjoint_invol hF1 hgj)
        have h3 : f1ZEqOn (U j)
            (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) (f1ZAdjoint m P)) (f1ZAdjoint 0 (f1ZAdjoint 0 (g j))))
            (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) (f1ZAdjoint m P)) (g j)) :=
          s3ZProd_congr (hU j).1 m 0 (fun _ _ _ => rfl) (s3ZAdjoint_invol hF1 hgj)
        exact ((h3 e z hz).symm.trans (h1.symm)).trans (s3ZAdjoint_congr (hU j).1 (hU j).2 m h2 e z hz)
      have hφeq : f1ZEqOn (O i j)
          (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) (f1ZAdjoint m P)) (g j)))
          (f1ZAdjoint m (φ i j Q)) := fun e z hz =>
        ((hφU i j).1 _ _ hQadj e z hz).trans ((hφU i j).2.2.2.2.2.2 m Q hQana e z hz)
      calc
        f1ZProd m 0 (f1ZProd 0 m (g i)
            (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) (f1ZAdjoint m P)) (g j))))
            (f1ZAdjoint 0 (g i)) d q.1 q.2
            = f1ZProd m 0 (f1ZProd 0 m (g i) (f1ZAdjoint m (φ i j Q))) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
              s3ZProd_congr (hO i j).1 m 0 (s3ZProd_congr (hO i j).1 0 m (fun _ _ _ => rfl) hφeq)
                (fun _ _ _ => rfl) d q hq
        _ = f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m (g i) (φ i j Q)) (f1ZAdjoint 0 (g i))) d q.1 q.2 :=
              (hconj_adj hgi (s3Analytic_toFormal hφQ.1) d q hq).symm
  · -- (c) Multiplicativity:
    intro i j m n P Q hP hQ d q hq
    let P1 := f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (g j)
    let Q1 := f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 (g j)) Q) (g j)
    have hP1 : f1ZIsAnalytic m (U j) P1 := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga j) hP) (hg j).1
    have hQ1 : f1ZIsAnalytic n (U j) Q1 := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga j) hQ) (hg j).1
    have hgj := s3Analytic_toFormal (hg j).1
    have hgja := s3Analytic_toFormal (hga j)
    have hgj_inv : f1ZEqOn (U j) (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZAdjoint 0 (g j))) (f1ZAdjoint 0 (g j))) f1ZOne :=
      fun e z hz => (s3ZProd_congr (hU j).1 0 0 (s3ZAdjoint_invol hF1 hgj) (fun _ _ _ => rfl) e z hz).trans
        ((hg j).2.2.2 e z hz)
    have hPQ1 : f1ZEqOn (U j)
        (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 (g j)) (f1ZProd m n P Q)) (g j))
        (f1ZProd m n P1 Q1) := fun e z hz => by
      have hm := hconj_mul hgja hgj_inv (s3Analytic_toFormal hP) (s3Analytic_toFormal hQ) e z hz
      have hre1 : f1ZEqOn (U j)
          (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j)) P) (f1ZAdjoint 0 (f1ZAdjoint 0 (g j)))) P1 :=
        s3ZProd_congr (hU j).1 m 0 (fun _ _ _ => rfl) (s3ZAdjoint_invol hF1 hgj)
      have hre2 : f1ZEqOn (U j)
          (f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 (g j)) Q) (f1ZAdjoint 0 (f1ZAdjoint 0 (g j)))) Q1 :=
        s3ZProd_congr (hU j).1 n 0 (fun _ _ _ => rfl) (s3ZAdjoint_invol hF1 hgj)
      have hre3 : f1ZEqOn (U j)
          (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 (g j)) (f1ZProd m n P Q))
            (f1ZAdjoint 0 (f1ZAdjoint 0 (g j))))
          (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 (g j)) (f1ZProd m n P Q)) (g j)) :=
        s3ZProd_congr (hU j).1 (m + n) 0 (fun _ _ _ => rfl) (s3ZAdjoint_invol hF1 hgj)
      exact ((hre3 e z hz).symm.trans hm.symm).trans (s3ZProd_congr (hU j).1 m n hre1 hre2 e z hz)
    have hφmul : f1ZEqOn (O i j)
        (φ i j (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) (f1ZAdjoint 0 (g j)) (f1ZProd m n P Q)) (g j)))
        (f1ZProd m n (φ i j P1) (φ i j Q1)) := fun e z hz =>
      ((hφU i j).1 _ _ hPQ1 e z hz).trans ((hφU i j).2.2.2.2.2.1 m n P1 Q1 hP1 hQ1 e z hz)
    have hφP1 := s3Analytic_toFormal ((hφU i j).2.2.2.2.1 m P1 hP1).1
    have hφQ1 := s3Analytic_toFormal ((hφU i j).2.2.2.2.1 n Q1 hQ1).1
    have hgi_un : f1ZEqOn (O i j) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne :=
      fun e z hz => (hg i).2.2.1 e z ((hO i j).2.2 hz)
    exact (s3ZProd_congr (hO i j).1 (m + n) 0
      (s3ZProd_congr (hO i j).1 0 (m + n) (fun _ _ _ => rfl) hφmul) (fun _ _ _ => rfl) d q hq).trans
      (hconj_mul (s3Analytic_toFormal (hgO i j)) hgi_un hφP1 hφQ1 d q hq).symm
  · -- (d) C' is a normalized unitary associator with the same 𝒰₁-class as C:
    intro i j k
    have hgi := s3Analytic_toFormal (hgO3 i j k)
    have hgi_unL : f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne :=
      fun e z hz => (hg i).2.2.1 e z ((hO i j).2.2 ((hO3 i j k).2.2.1 hz))
    have hgi_unR : f1ZEqOn (O3 i j k) (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (g i))) f1ZOne :=
      fun e z hz => (hg i).2.2.2 e z ((hO i j).2.2 ((hO3 i j k).2.2.1 hz))
    have hCf := s3Analytic_toFormal (hC i j k).1
    have hCmod := s3ModFNeg2_conj (hO3 i j k).1
      (fun z hz => (hg i).2.1.2 z ((hO i j).2.2 ((hO3 i j k).2.2.1 hz)))
      (fun z hz => hga0 i z ((hO i j).2.2 ((hO3 i j k).2.2.1 hz)))
      hgi_unL (hC i j k).2.1.2
    refine ⟨⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; exact ite_eq_right (by omega),
      fun q hq => (hCmod.1.1 q hq).trans ((hC i j k).2.1.2 q hq)⟩, ?_, ?_, hCmod.1⟩
    · intro d q hq
      have hadj := hconj_adj hgi hCf
      have hmul := hconj_mul hgi hgi_unL (s3ZAdjoint_formalAnalytic hF1 hCf) hCf d q hq
      calc
        f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))))
            (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (C i j k))) (f1ZAdjoint 0 (g i)))
                (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0 hadj (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZProd 0 0 (f1ZAdjoint 0 (C i j k)) (C i j k)))
              (f1ZAdjoint 0 (g i)) d q.1 q.2 := hmul
        _ = f1ZProd 0 0 (f1ZProd 0 0 (g i) f1ZOne) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0
                (s3ZProd_congr (hO3 i j k).1 0 0 (fun _ _ _ => rfl) (hC i j k).2.2.1)
                (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (g i) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0 (s3ZProd_one_right hF1 hgi) (fun _ _ _ => rfl) d q hq
        _ = f1ZOne d q.1 q.2 := hgi_unR d q hq
    · intro d q hq
      have hadj := hconj_adj hgi hCf
      have hmul := hconj_mul hgi hgi_unL hCf (s3ZAdjoint_formalAnalytic hF1 hCf) d q hq
      calc
        f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))
            (f1ZAdjoint 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))) d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))
                (f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (C i j k))) (f1ZAdjoint 0 (g i))) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0 (fun _ _ _ => rfl) hadj d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZProd 0 0 (C i j k) (f1ZAdjoint 0 (C i j k))))
              (f1ZAdjoint 0 (g i)) d q.1 q.2 := hmul
        _ = f1ZProd 0 0 (f1ZProd 0 0 (g i) f1ZOne) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0
                (s3ZProd_congr (hO3 i j k).1 0 0 (fun _ _ _ => rfl) (hC i j k).2.2.2)
                (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (g i) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
              s3ZProd_congr (hO3 i j k).1 0 0 (s3ZProd_one_right hF1 hgi) (fun _ _ _ => rfl) d q hq
        _ = f1ZOne d q.1 q.2 := hgi_unR d q hq
  · -- (e) Triple coherence on O3 i j k:
    intro i j k m P hP d q hq
    let Q := f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g k)) P) (g k)
    have hQana : f1ZIsAnalytic m (U k) Q := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga k) hP) (hg k).1
    have hφjkQ : f1ZIsAnalytic m (O j k) (φ j k Q) := ((hφU j k).2.2.2.2.1 m Q hQana).1
    have hφikQ : f1ZIsAnalytic m (O3 i j k) (φ i k Q) :=
      s3ZAnalytic_mono (hO3 i j k).2.2.2 (hO3 i j k).1 (hO3 i j k).2.1 ((hφU i k).2.2.2.2.1 m Q hQana).1
    have hgj_Ojk := s3Analytic_toFormal (hgO j k)
    have hgj_unL : f1ZEqOn (O j k) (f1ZProd 0 0 (f1ZAdjoint 0 (g j)) (g j)) f1ZOne :=
      fun e z hz => (hg j).2.2.1 e z ((hO j k).2.2 hz)
    have hgj_unR : f1ZEqOn (O j k) (f1ZProd 0 0 (g j) (f1ZAdjoint 0 (g j))) f1ZOne :=
      fun e z hz => (hg j).2.2.2 e z ((hO j k).2.2 hz)
    have hcan_j := hconj_cancel hgj_Ojk hgj_unL hgj_unR (s3Analytic_toFormal hφjkQ)
    have hφij_eq : f1ZEqOn (O3 i j k)
        (φ i j (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (g j))
          (f1ZProd m 0 (f1ZProd 0 m (g j) (φ j k Q)) (f1ZAdjoint 0 (g j)))) (g j)))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k) (φ i k Q)) (f1ZAdjoint 0 (C i j k))) := fun e z hz =>
      ((hφO i j k).1 _ _ hcan_j e z hz).trans (hTrip i j k m Q hQana e z hz)
    have hgi := s3Analytic_toFormal (hgO3 i j k)
    have hgi_unL : f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne :=
      fun e z hz => (hg i).2.2.1 e z ((hO i j).2.2 ((hO3 i j k).2.2.1 hz))
    have hCf := s3Analytic_toFormal (hC i j k).1
    have hCaf := s3ZAdjoint_formalAnalytic hF1 hCf
    have hφikf := s3Analytic_toFormal hφikQ
    have hCφf := s3ZProd_formalAnalytic hF1 hCf hφikf
    have hm1 := hconj_mul hgi hgi_unL hCf hφikf
    have hm2 := hconj_mul hgi hgi_unL hCφf hCaf
    have hadjC := hconj_adj hgi hCf
    have hRHS : f1ZEqOn (O3 i j k)
        (f1ZProd m 0 (f1ZProd 0 m (g i) (f1ZProd m 0 (f1ZProd 0 m (C i j k) (φ i k Q)) (f1ZAdjoint 0 (C i j k))))
          (f1ZAdjoint 0 (g i)))
        (f1ZProd m 0
          (f1ZProd 0 m (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))
            (f1ZProd m 0 (f1ZProd 0 m (g i) (φ i k Q)) (f1ZAdjoint 0 (g i))))
          (f1ZAdjoint 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i))))) := fun e z hz => by
      calc
        f1ZProd m 0 (f1ZProd 0 m (g i) (f1ZProd m 0 (f1ZProd 0 m (C i j k) (φ i k Q)) (f1ZAdjoint 0 (C i j k))))
            (f1ZAdjoint 0 (g i)) e z.1 z.2
            = f1ZProd m 0
                (f1ZProd m 0 (f1ZProd 0 m (g i) (f1ZProd 0 m (C i j k) (φ i k Q))) (f1ZAdjoint 0 (g i)))
                (f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZAdjoint 0 (C i j k))) (f1ZAdjoint 0 (g i))) e z.1 z.2 := by
              simpa [add_zero, zero_add] using (hm2 e z hz).symm
        _ = f1ZProd m 0
              (f1ZProd 0 m (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))
                (f1ZProd m 0 (f1ZProd 0 m (g i) (φ i k Q)) (f1ZAdjoint 0 (g i))))
              (f1ZAdjoint 0 (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))) e z.1 z.2 :=
            s3ZProd_congr (hO3 i j k).1 m 0 (fun e' z' hz' => by simpa [zero_add] using (hm1 e' z' hz').symm)
              (fun e' z' hz' => (hadjC e' z' hz').symm) e z hz
    exact (s3ZProd_congr (hO3 i j k).1 m 0
      (s3ZProd_congr (hO3 i j k).1 0 m (fun _ _ _ => rfl) hφij_eq) (fun _ _ _ => rfl) d q hq).trans
      (hRHS d q hq)
  · -- (f) Quadruple coherence on O4 i j k l:
    intro i j k l d q hq
    have hgj_O3 := s3Analytic_toFormal (hgO3 j k l)
    have hgj_unL : f1ZEqOn (O3 j k l) (f1ZProd 0 0 (f1ZAdjoint 0 (g j)) (g j)) f1ZOne :=
      fun e z hz => (hg j).2.2.1 e z ((hO j k).2.2 ((hO3 j k l).2.2.1 hz))
    have hgj_unR : f1ZEqOn (O3 j k l) (f1ZProd 0 0 (g j) (f1ZAdjoint 0 (g j))) f1ZOne :=
      fun e z hz => (hg j).2.2.2 e z ((hO j k).2.2 ((hO3 j k l).2.2.1 hz))
    have hcan_j := hconj_cancel hgj_O3 hgj_unL hgj_unR (s3Analytic_toFormal (hC j k l).1)
    have hφC_eq : f1ZEqOn (O4 i j k l)
        (φ i j (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (g j))
          (f1ZProd 0 0 (f1ZProd 0 0 (g j) (C j k l)) (f1ZAdjoint 0 (g j)))) (g j)))
        (φ i j (C j k l)) := (hφO3 i j k l).1 _ _ hcan_j
    have hgi := s3Analytic_toFormal (hgO4 i j k l)
    have hgi_unL : f1ZEqOn (O4 i j k l) (f1ZProd 0 0 (f1ZAdjoint 0 (g i)) (g i)) f1ZOne :=
      fun e z hz => (hg i).2.2.1 e z (hO4_U i j k l hz)
    have hCijk := s3Analytic_toFormal (s3ZAnalytic_mono (hO4 i j k l).2.2.1 (hO4 i j k l).1 (hO4 i j k l).2.1 (hC i j k).1)
    have hCikl := s3Analytic_toFormal (s3ZAnalytic_mono (hO4 i j k l).2.2.2.1 (hO4 i j k l).1 (hO4 i j k l).2.1 (hC i k l).1)
    have hCijl := s3Analytic_toFormal (s3ZAnalytic_mono (hO4 i j k l).2.2.2.2 (hO4 i j k l).1 (hO4 i j k l).2.1 (hC i j l).1)
    have hφCjkl := s3Analytic_toFormal (((hφO3 i j k l).2.2.2.2.1 0 (C j k l) (hC j k l).1).1)
    calc
      f1ZProd 0 0
          (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j k)) (f1ZAdjoint 0 (g i)))
          (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i k l)) (f1ZAdjoint 0 (g i))) d q.1 q.2
          = f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZProd 0 0 (C i j k) (C i k l))) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
            hconj_mul hgi hgi_unL hCijk hCikl d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (g i) (f1ZProd 0 0 (φ i j (C j k l)) (C i j l))) (f1ZAdjoint 0 (g i)) d q.1 q.2 :=
            s3ZProd_congr (hO4 i j k l).1 0 0
              (s3ZProd_congr (hO4 i j k l).1 0 0 (fun _ _ _ => rfl) (hQuad i j k l))
              (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0
            (f1ZProd 0 0 (f1ZProd 0 0 (g i) (φ i j (C j k l))) (f1ZAdjoint 0 (g i)))
            (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j l)) (f1ZAdjoint 0 (g i))) d q.1 q.2 :=
            (hconj_mul hgi hgi_unL hφCjkl hCijl d q hq).symm
      _ = f1ZProd 0 0
            (f1ZProd 0 0 (f1ZProd 0 0 (g i)
              (φ i j (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (g j))
                (f1ZProd 0 0 (f1ZProd 0 0 (g j) (C j k l)) (f1ZAdjoint 0 (g j)))) (g j))))
              (f1ZAdjoint 0 (g i)))
            (f1ZProd 0 0 (f1ZProd 0 0 (g i) (C i j l)) (f1ZAdjoint 0 (g i))) d q.1 q.2 :=
            s3ZProd_congr (hO4 i j k l).1 0 0
              (s3ZProd_congr (hO4 i j k l).1 0 0
                (s3ZProd_congr (hO4 i j k l).1 0 0 (fun _ _ _ => rfl) (fun e z hz => (hφC_eq e z hz).symm))
                (fun _ _ _ => rfl))
              (fun _ _ _ => rfl) d q hq
  · -- (g) Literal preservation of 𝒰₁-torsor cochains modulo F_{-2}:
    intro i j G hG hG1
    let Q := f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (g j)) G) (g j)
    have hQana : f1ZIsAnalytic 0 (U j) Q := by
      simpa [zero_add, add_zero] using s3ZAnalytic_prod hF1 (s3ZAnalytic_prod hF1 (hga j) hG) (hg j).1
    have hQmod := (s3ModFNeg2_conj (hU j).1 (hg j).2.1.2 (hga0 j) (hg j).2.2.1 hG1.2).2
    have hQG_drop : ∀ r : ℕ, r < 2 → ∀ z ∈ U j, Q (0 - r) z.1 z.2 = G (0 - r) z.1 z.2 := by
      intro r hr z hz
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa using hQmod.1 z hz
      · simpa using hQmod.2 z hz
    have hR := s3ZAnalytic_sub_drop_clean 2 hQana hG hQG_drop
    have hφR := ((hφU i j).2.2.2.2.1 (0 - 2) (f1ZSub Q G) hR).1
    have hQ_eq : f1ZEqOn (U j) Q (f1ZAdd G (f1ZSub Q G)) := fun e z _ => by simp [f1ZAdd, f1ZSub]
    have hφmod : f1ModFNeg2 (O i j) (φ i j Q) (φ i j G) := by
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rw [(hφU i j).1 Q _ hQ_eq 0 q hq, (hφU i j).2.2.1 G (f1ZSub Q G) 0 q hq]
        unfold f1ZAdd; rw [hφR.1 0 (by omega) q hq, add_zero]
      · rw [(hφU i j).1 Q _ hQ_eq (-1) q hq, (hφU i j).2.2.1 G (f1ZSub Q G) (-1) q hq]
        unfold f1ZAdd; rw [hφR.1 (-1) (by omega) q hq, add_zero]
    -- Show (φ i j Q)_0 = 1 on O i j (via G = 1 + (G - 1) with G - 1 ∈ F_{-1}):
    have h1ana : f1ZIsAnalytic 0 (U j) f1ZOne := by
      refine ⟨fun d hd _ _ => by unfold f1ZOne f1OfDrop; exact ite_eq_right (by omega),
        (hU j).1, (hU j).2, fun r => ?_, fun _ _ _ => ⟨1, 1, zero_le_one, one_pos, fun r _ _ => ?_⟩⟩
      · cases r with
        | zero =>
          have h0 : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => 1 := by ext z; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [h0]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
        | succ r =>
          have h0 : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => 0 := by ext z; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [h0]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
      · cases r with
        | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        | succ r =>
          simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    have hG1_drop : ∀ r : ℕ, r < 1 → ∀ z ∈ U j, G (0 - r) z.1 z.2 = f1ZOne (0 - r) z.1 z.2 := by
      intro r hr z hz
      have hr0 : r = 0 := by omega
      subst hr0; simpa [f1ZOne, f1OfDrop, f1DropOne] using hG1.2 z hz
    have hGsub := s3ZAnalytic_sub_drop_clean 1 hG h1ana hG1_drop
    have hφGsub := ((hφU i j).2.2.2.2.1 (0 - 1) (f1ZSub G f1ZOne) hGsub).1
    have hG_eq : f1ZEqOn (U j) G (f1ZAdd f1ZOne (f1ZSub G f1ZOne)) := fun e z _ => by simp [f1ZAdd, f1ZSub]
    have hφQ0 : ∀ q ∈ O i j, φ i j Q 0 q.1 q.2 = 1 := fun q hq => by
      rw [hφmod.1 q hq, (hφU i j).1 G _ hG_eq 0 q hq, (hφU i j).2.2.1 f1ZOne (f1ZSub G f1ZOne) 0 q hq]
      unfold f1ZAdd
      rw [(hφU i j).2.1 0 q hq, hφGsub.1 0 (by omega) q hq, add_zero]
      simp [f1ZOne, f1OfDrop, f1DropOne]
    have hconj_i := (s3ModFNeg2_conj (hO i j).1
      (fun q hq => (hg i).2.1.2 q ((hO i j).2.2 hq))
      (fun q hq => hga0 i q ((hO i j).2.2 hq))
      (fun e z hz => (hg i).2.2.1 e z ((hO i j).2.2 hz)) hφQ0).1
    exact ⟨fun q hq => (hconj_i.1 q hq).trans (hφmod.1 q hq),
           fun q hq => (hconj_i.2 q hq).trans (hφmod.2 q hq)⟩

/-! #### Nontrivial Structured Local Automorphism Witness (`Ad(exp(1/p₀))`) -/

private def s3ExpInvP0 (c : ℂ) : F1ZSym :=
  fun d _ p => if d ≤ 0 then c ^ ((-d).toNat) / (((-d).toNat.factorial : ℂ)) * (p 0) ^ d else 0

private theorem s3ConicSector_open : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)

private theorem s3ConicSector_conic : f1IsConic f1ConicSector := fun q hq c hc => by
  change (c • q.2) 0 ≠ 0
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc hq

private theorem s3DY_of_pOnly (i : Fin 3) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1DY i (fun z : F1PhasePt => g z.2) q = 0 := by
  have h0 : HasDerivAt (fun t : ℂ => g (q + t • s3DirY i).2) 0 0 := by
    have hconst : (fun t : ℂ => g (q + t • s3DirY i).2) = fun _ => g q.2 := by
      ext t; simp [s3DirY]
    rw [hconst]; exact hasDerivAt_const 0 (g q.2)
  -- Directly compute fderiv along s3DirY i via 1D directional derivative or composition!
  by_cases hd : DifferentiableAt ℂ (fun z : F1PhasePt => g z.2) q
  · have hline : HasDerivAt (fun t : ℂ => q + t • s3DirY i) (s3DirY i) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (s3DirY i) |>.const_add q
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hval := hcomp.unique h0
    simpa [s3DY_eq] using hval
  · rw [s3DY_eq, fderiv_zero_of_not_differentiableAt hd]; rfl

private theorem s3IterY_of_pOnly (α : Fin 3 → ℕ) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1IterY α (fun z : F1PhasePt => g z.2) q =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then g q.2 else 0 := by
  have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DY j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro j n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
  have hpos : ∀ (j : Fin 3) (n : ℕ), 0 < n → (f1DY j)^[n] (fun z : F1PhasePt => g z.2) = fun _ => 0 := by
    intro j n hn; cases n with
    | zero => omega
    | succ m => rw [Function.iterate_succ_apply, show f1DY j (fun z : F1PhasePt => g z.2) = fun _ => 0 from
        funext (s3DY_of_pOnly j g), hzero]
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hpos 2 (α 2) (Nat.pos_of_ne_zero h2)]; simp [h2]
    · rw [hpos 1 (α 1) (Nat.pos_of_ne_zero h1), hzero]; simp [h1]
  · rw [hpos 0 (α 0) (Nat.pos_of_ne_zero h0), hzero, hzero]; simp [h0]

private theorem s3ExpInvP0_formal (c : ℂ) : f1ZIsFormalAnalytic 0 f1ConicSector (s3ExpInvP0 c) := by
  refine ⟨s3ConicSector_open, s3ConicSector_conic,
    fun d hd _ _ => ite_eq_right (by omega), fun r => ?_⟩
  have hEq : f1ZPiece (s3ExpInvP0 c) (0 - r) =
      fun z : F1PhasePt => c ^ r / (r.factorial : ℂ) * (z.2 0) ^ (-(r : ℤ)) := by
    ext z
    have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
    have hto : (-(0 - (r : ℤ))).toNat = r := by omega
    unfold f1ZPiece s3ExpInvP0; rw [ite_eq_left hle, hto, zero_sub]
  rw [hEq]
  refine ⟨s3AnaMul analyticOnNhd_const (fun q hq => (s3AnaCoordP 0 f1ConicSector q hq).zpow hq),
    fun q _ t _ => ?_⟩
  dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_zpow, zero_sub]; ring

private theorem s3ExpInvP0_firstUnit (c : ℂ) : f1FirstUnitClass f1ConicSector (s3ExpInvP0 c) :=
  ⟨(s3ExpInvP0_formal c).2.2.1, fun _ _ => by simp [s3ExpInvP0]⟩

private theorem s3ExpInvP0_adjoint (c : ℂ) :
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (s3ExpInvP0 c)) (s3ExpInvP0 (-c)) := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    set k : ℕ := (0 - d).toNat
    have hdk : d = -(k : ℤ) := by omega
    have hneg : (-d).toNat = k := by omega
    unfold f1DropAdjoint
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, s3MultiSum_zero]
      unfold f1MultiFact f1IterP f1IterY f1NegMom f1Piece f1ToDrop s3ExpInvP0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
        Function.iterate_zero, id_eq, zero_sub, Pi.neg_apply]
      have hle : -(k : ℤ) ≤ 0 := by omega
      have hto : (-(-(k : ℤ))).toNat = k := by omega
      rw [ite_eq_left hle, ite_eq_left hd, hneg, hdk, hto]
      have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
      rw [neg_eq_neg_one_mul (q.2 0), mul_zpow, zpow_neg, zpow_natCast, hinv, neg_eq_neg_one_mul c, mul_pow]; ring
    · intro r hr hrk
      have hrlt : r < k := by have := Finset.mem_range.mp hr; omega
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have ha0' : a0 ≤ k - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
      have hponly : f1NegMom (f1Piece (f1ToDrop 0 (s3ExpInvP0 c)) r) =
          fun z : F1PhasePt => s3ExpInvP0 c (0 - r) 0 (-z.2) := by
        ext z; simp [f1NegMom, f1Piece, f1ToDrop, s3ExpInvP0]
      dsimp only
      rw [hponly]
      have hY0 : f1IterY ![a0, a1, k - r - a0 - a1] (fun z : F1PhasePt => s3ExpInvP0 c (0 - r) 0 (-z.2)) =
          fun _ => 0 := funext fun z => by
        rw [s3IterY_of_pOnly _ (fun p => s3ExpInvP0 c (0 - r) 0 (-p))]
        have hnot0 : ¬ (a0 = 0 ∧ a1 = 0 ∧ k - r - a0 - a1 = 0) := by omega
        simp [hnot0]
      rw [hY0, s3IterP_const]; split_ifs <;> ring
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
  · rw [ite_eq_right hd]; unfold s3ExpInvP0; exact (ite_eq_right hd).symm

private theorem s3ExpInvP0_prod (c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (s3ExpInvP0 c1) (s3ExpInvP0 c2)) (s3ExpInvP0 (c1 + c2)) := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ 0 + 0
  · rw [ite_eq_left hd]
    have hd0 : d ≤ 0 := by omega
    set k : ℕ := (0 + 0 - d).toNat
    have hdk : d = -(k : ℤ) := by omega
    have hneg : (-d).toNat = k := by omega
    unfold f1DropProd
    have hinner : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s3ExpInvP0 c1)) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (s3ExpInvP0 c2)) s) q) =
        (c1 ^ r / (r.factorial : ℂ)) * (c2 ^ (k - r) / ((k - r).factorial : ℂ)) * (q.2 0) ^ (-(k : ℤ)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single (k - r)]
      · rw [Nat.sub_self, s3MultiSum_zero]
        unfold f1MultiFact f1IterP f1IterY f1Piece f1ToDrop s3ExpInvP0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
          Function.iterate_zero, id_eq, zero_sub]
        have hle1 : -(r : ℤ) ≤ 0 := by omega
        have hle2 : -((k - r : ℕ) : ℤ) ≤ 0 := by omega
        have hto1 : (-(-(r : ℤ))).toNat = r := by omega
        have hto2 : (-(-((k - r : ℕ) : ℤ))).toNat = k - r := by omega
        rw [ite_eq_left hle1, ite_eq_left hle2, hto1, hto2]
        have hpow : (q.2 0) ^ (-(r : ℤ)) * (q.2 0) ^ (-((k - r : ℕ) : ℤ)) = (q.2 0) ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ hq]; congr 1; omega
        rw [show c1 ^ r / (r.factorial : ℂ) * (q.2 0) ^ (-(r : ℤ)) *
            (c2 ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0) ^ (-((k - r : ℕ) : ℤ))) =
            (c1 ^ r / (r.factorial : ℂ)) * (c2 ^ (k - r) / ((k - r).factorial : ℂ)) *
            ((q.2 0) ^ (-(r : ℤ)) * (q.2 0) ^ (-((k - r : ℕ) : ℤ))) by ring, hpow]
      · intro s hs hsk
        have hslt : s < k - r := by have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
        have hponly : f1Piece (f1ToDrop 0 (s3ExpInvP0 c2)) s =
            fun z : F1PhasePt => s3ExpInvP0 c2 (0 - s) 0 z.2 := by
          ext z; simp [f1Piece, f1ToDrop, s3ExpInvP0]
        dsimp only
        rw [hponly, s3IterY_of_pOnly]
        have hnot0 : ¬ (a0 = 0 ∧ a1 = 0 ∧ k - r - s - a0 - a1 = 0) := by omega
        simp [hnot0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    unfold s3ExpInvP0
    rw [ite_eq_left hd0, hneg, hdk]
    congr 1
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [eq_div_iff hkf, Finset.sum_mul, add_pow]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
    have hch : (Nat.choose k r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) = (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
    field_simp [hrf, hkrf]
    rw [← hch]; ring
  · rw [ite_eq_right hd]; unfold s3ExpInvP0; exact (ite_eq_right (by omega)).symm

private theorem s3ExpInvP0_zero_eq_one : f1ZEqOn f1ConicSector (s3ExpInvP0 0) f1ZOne := by
  intro d q _
  unfold s3ExpInvP0 f1ZOne f1OfDrop f1DropOne
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    by_cases h0 : d = 0
    · subst h0; simp
    · have hpos : (-d).toNat ≠ 0 := by omega
      simp [hpos]
  · rw [ite_eq_right hd, ite_eq_right hd]

private theorem s3StructuredAuto_witness (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    ∃ ψ : F1ZSym → F1ZSym,
      (∀ V : Set F1PhasePt, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V ψ) ∧
      ∃ q ∈ f1ConicSector, ψ (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 := by
  classical
  let P : F1ZSym := s3ExpInvP0 1
  let Pinv : F1ZSym := s3ExpInvP0 (-1)
  have hP_f : f1ZIsFormalAnalytic 0 f1ConicSector P := s3ExpInvP0_formal 1
  have hPinv_f : f1ZIsFormalAnalytic 0 f1ConicSector Pinv := s3ExpInvP0_formal (-1)
  have hPadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 P) Pinv := s3ExpInvP0_adjoint 1
  have hUnitR : f1ZEqOn f1ConicSector (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne := fun d q hq => by
    rw [s3ZProd_congr s3ConicSector_open 0 0 (fun _ _ _ => rfl) hPadj d q hq,
        s3ExpInvP0_prod 1 (-1) d q hq, add_neg_cancel, s3ExpInvP0_zero_eq_one d q hq]
  have hUnitL : f1ZEqOn f1ConicSector (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne := fun d q hq => by
    rw [s3ZProd_congr s3ConicSector_open 0 0 hPadj (fun _ _ _ => rfl) d q hq,
        s3ExpInvP0_prod (-1) 1 d q hq, neg_add_cancel, s3ExpInvP0_zero_eq_one d q hq]
  -- Local order-independence on ANY open U ⊆ f1ConicSector (no conicness needed!):
  have hDropProd_shift_right : ∀ {U : Set F1PhasePt}, IsOpen U → ∀ {q : F1PhasePt}, q ∈ U →
      ∀ {m m' : ℤ}, m ≤ m' → ∀ {A : F1ZSym},
      (∀ d, m < d → ∀ z ∈ U, A d z.1 z.2 = 0) →
      ∀ d : ℤ, f1ZProd 0 m' P A d q.1 q.2 = f1ZProd 0 m P A d q.1 q.2 := by
    intro U hU q hq m m' hmm' A hA d
    set dm : ℕ := (m' - m).toNat
    unfold f1ZProd f1OfDrop
    by_cases hdm : d ≤ 0 + m
    · have hdm' : d ≤ 0 + m' := by omega
      rw [ite_eq_left hdm', ite_eq_left hdm]
      set k : ℕ := (0 + m - d).toNat
      have hk' : (0 + m' - d).toNat = k + dm := by omega
      rw [hk']; unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + dm + 1),
          (∑ s ∈ Finset.range (k + dm + 1 - r),
            f1MultiSum (k + dm - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) r) q *
                f1IterY α (f1Piece (f1ToDrop m' A) s) q) =
          if r ≤ k then
            ∑ s' ∈ Finset.range (k + 1 - r),
              f1MultiSum (k - r - s') fun α =>
                ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) r) q *
                  f1IterY α (f1Piece (f1ToDrop m A) s') q
          else 0 := by
        intro r hr
        have hkill : ∀ s < dm,
            f1MultiSum (k + dm - r - s) (fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) r) q *
                f1IterY α (f1Piece (f1ToDrop m' A) s) q) = 0 := by
          intro s hs
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          have hA0 : Set.EqOn (f1Piece (f1ToDrop m' A) s) (fun _ => 0) U := fun z hz => hA (m' - s) (by omega) z hz
          dsimp only; rw [s3IterY_congr _ hU hA0 hq, s3IterY_const]; split_ifs <;> ring
        by_cases hrk : r ≤ k
        · rw [ite_eq_left hrk]
          have hsplit : k + dm + 1 - r = dm + (k + 1 - r) := by omega
          rw [hsplit, Finset.sum_range_add, Finset.sum_eq_zero (fun s hs => hkill s (Finset.mem_range.mp hs)), zero_add]
          refine Finset.sum_congr rfl fun s' _ => ?_
          have hsub : k + dm - r - (dm + s') = k - r - s' := by omega
          have hpiece : f1Piece (f1ToDrop m' A) (dm + s') = f1Piece (f1ToDrop m A) s' := by
            ext z; unfold f1Piece f1ToDrop; congr 1; omega
          rw [hsub, hpiece]
        · rw [ite_eq_right hrk]
          refine Finset.sum_eq_zero fun s hs => hkill s (by have := Finset.mem_range.mp hs; omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range (k + dm + 1)).filter (fun r => r ≤ k) = Finset.range (k + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    · rw [ite_eq_right hdm]
      by_cases hdm' : d ≤ 0 + m'
      · rw [ite_eq_left hdm']
        set k' : ℕ := (0 + m' - d).toNat
        have hklt : k' < dm := by omega
        unfold f1DropProd
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hslt : s < dm := by have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hA0 : Set.EqOn (f1Piece (f1ToDrop m' A) s) (fun _ => 0) U := fun z hz => hA (m' - s) (by omega) z hz
        dsimp only; simp only [Prod.mk.eta]; rw [s3IterY_congr _ hU hA0 hq, s3IterY_const]; split_ifs <;> ring
      · rw [ite_eq_right hdm']
  have hDropProd_shift_left : ∀ {U : Set F1PhasePt}, IsOpen U → ∀ {q : F1PhasePt}, q ∈ U →
      ∀ {m m' : ℤ}, m ≤ m' → ∀ {B : F1ZSym},
      (∀ d, m < d → ∀ z ∈ U, B d z.1 z.2 = 0) →
      ∀ d : ℤ, f1ZProd m' 0 B Pinv d q.1 q.2 = f1ZProd m 0 B Pinv d q.1 q.2 := by
    intro U hU q hq m m' hmm' B hB d
    set dm : ℕ := (m' - m).toNat
    unfold f1ZProd f1OfDrop
    by_cases hdm : d ≤ m + 0
    · have hdm' : d ≤ m' + 0 := by omega
      rw [ite_eq_left hdm', ite_eq_left hdm]
      set k : ℕ := (m + 0 - d).toNat
      have hk' : (m' + 0 - d).toNat = dm + k := by omega
      rw [hk']; unfold f1DropProd
      have hsplit : dm + k + 1 = dm + (k + 1) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hkill : ∑ r ∈ Finset.range dm,
          ∑ s ∈ Finset.range (dm + (k + 1) - r),
            f1MultiSum (dm + k - r - s) (fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m' B) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 Pinv) s) (q.1, q.2)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s _ => ?_
        have hrlt : r < dm := Finset.mem_range.mp hr
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hB0 : Set.EqOn (f1Piece (f1ToDrop m' B) r) (fun _ => 0) U := fun z hz => hB (m' - r) (by omega) z hz
        dsimp only; simp only [Prod.mk.eta]; rw [s3IterP_congr _ hU hB0 hq, s3IterP_const]; split_ifs <;> ring
      rw [hkill, zero_add]
      refine Finset.sum_congr rfl fun r' _ => ?_
      have hsub1 : dm + (k + 1) - (dm + r') = k + 1 - r' := by omega
      rw [hsub1]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsub2 : dm + k - (dm + r') - s = k - r' - s := by omega
      have hpiece : f1Piece (f1ToDrop m' B) (dm + r') = f1Piece (f1ToDrop m B) r' := by
        ext z; unfold f1Piece f1ToDrop; congr 1; omega
      rw [hsub2, hpiece]
    · rw [ite_eq_right hdm]
      by_cases hdm' : d ≤ m' + 0
      · rw [ite_eq_left hdm']
        set k' : ℕ := (m' + 0 - d).toNat
        have hklt : k' < dm := by omega
        unfold f1DropProd
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s _ => ?_
        have hrlt : r < dm := by have := Finset.mem_range.mp hr; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hB0 : Set.EqOn (f1Piece (f1ToDrop m' B) r) (fun _ => 0) U := fun z hz => hB (m' - r) (by omega) z hz
        dsimp only; simp only [Prod.mk.eta]; rw [s3IterP_congr _ hU hB0 hq, s3IterP_const]; split_ifs <;> ring
      · rw [ite_eq_right hdm']
  -- Define germ-local formal-analytic submodule W_q ≤ F1ZSym at each q ∈ f1ConicSector:
  let isGerm (q : F1PhasePt) (A : F1ZSym) : Prop :=
    ∃ (m : ℤ) (U : Set F1PhasePt),
      IsOpen U ∧ q ∈ U ∧ U ⊆ f1ConicSector ∧
      (∀ d, m < d → ∀ z ∈ U, A d z.1 z.2 = 0) ∧
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U)
  let W (q : F1PhasePt) (hq : q ∈ f1ConicSector) : Submodule ℂ F1ZSym :=
    { carrier := {A | isGerm q A}
      zero_mem' := ⟨0, f1ConicSector, s3ConicSector_open, hq, subset_rfl,
        fun _ _ _ _ => rfl, fun _ _ => analyticOnNhd_const⟩
      add_mem' := by
        rintro A B ⟨m1, U1, hU1, hq1, hU1s, hA1, hA2⟩ ⟨m2, U2, hU2, hq2, _, hB1, hB2⟩
        refine ⟨max m1 m2, U1 ∩ U2, hU1.inter hU2, ⟨hq1, hq2⟩,
          Set.inter_subset_left.trans hU1s, fun d hd z hz => ?_, fun d _ => ?_⟩
        · change A d z.1 z.2 + B d z.1 z.2 = 0
          rw [hA1 d (lt_of_le_of_lt (le_max_left _ _) hd) z hz.1,
              hB1 d (lt_of_le_of_lt (le_max_right _ _) hd) z hz.2, add_zero]
        · have hAa : AnalyticOnNhd ℂ (f1ZPiece A d) (U1 ∩ U2) := by
            by_cases h1 : d ≤ m1
            · exact (hA2 d h1).mono Set.inter_subset_left
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem ((hU1.inter hU2).mem_nhds hz) fun w hw =>
                  (hA1 d (by omega) w hw.1).symm)
          have hBa : AnalyticOnNhd ℂ (f1ZPiece B d) (U1 ∩ U2) := by
            by_cases h2 : d ≤ m2
            · exact (hB2 d h2).mono Set.inter_subset_right
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem ((hU1.inter hU2).mem_nhds hz) fun w hw =>
                  (hB1 d (by omega) w hw.2).symm)
          exact s3AnaAdd hAa hBa
      smul_mem' := by
        rintro c A ⟨m, U, hU, hqU, hUs, hA1, hA2⟩
        refine ⟨m, U, hU, hqU, hUs, fun d hd z hz => by
            change c * A d z.1 z.2 = 0; rw [hA1 d hd z hz, mul_zero],
          fun d hd => s3AnaMul analyticOnNhd_const (hA2 d hd)⟩ }
  -- Helper: on any open U ⊆ f1ConicSector, f1ZProd m 0 (f1ZProd 0 m P A) Pinv is independent of m!
  have hAd_indep : ∀ {q : F1PhasePt} {m1 m2 : ℤ} {U1 U2 : Set F1PhasePt} {A : F1ZSym},
      IsOpen U1 → q ∈ U1 → (∀ d, m1 < d → ∀ z ∈ U1, A d z.1 z.2 = 0) →
      IsOpen U2 → q ∈ U2 → (∀ d, m2 < d → ∀ z ∈ U2, A d z.1 z.2 = 0) →
      ∀ d : ℤ,
        f1ZProd m1 0 (f1ZProd 0 m1 P A) Pinv d q.1 q.2 =
        f1ZProd m2 0 (f1ZProd 0 m2 P A) Pinv d q.1 q.2 := by
    intro q m1 m2 U1 U2 A hU1 hq1 hA1 hU2 hq2 hA2 d
    let M : ℤ := max m1 m2
    have hstep : ∀ {m : ℤ} {U : Set F1PhasePt},
        IsOpen U → q ∈ U → m ≤ M → (∀ e, m < e → ∀ z ∈ U, A e z.1 z.2 = 0) →
        f1ZProd M 0 (f1ZProd 0 M P A) Pinv d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m P A) Pinv d q.1 q.2 := by
      intro m U hU hqU hmM hAm
      have h1 : f1ZEqOn U (f1ZProd 0 M P A) (f1ZProd 0 m P A) := fun e z hz =>
        hDropProd_shift_right hU hz hmM hAm e
      have h2 : ∀ e, m < e → ∀ z ∈ U, f1ZProd 0 m P A e z.1 z.2 = 0 := fun e he _ _ => by
        unfold f1ZProd f1OfDrop; exact ite_eq_right (by omega)
      exact (s3ZProd_congr hU M 0 h1 (fun _ _ _ => rfl) d q hqU).trans
        (hDropProd_shift_left hU hqU hmM h2 d)
    exact (hstep hU1 hq1 (le_max_left _ _) hA1).symm.trans (hstep hU2 hq2 (le_max_right _ _) hA2)
  -- Helper: linearity of f1ZProd m 0 (f1ZProd 0 m P ·) Pinv on open U ⊆ f1ConicSector:
  have hAd_add : ∀ {U : Set F1PhasePt}, IsOpen U → U ⊆ f1ConicSector →
      ∀ {m : ℤ} {A B : F1ZSym},
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece B d) U) →
      ∀ d : ℤ, ∀ q ∈ U,
        f1ZProd m 0 (f1ZProd 0 m P (A + B)) Pinv d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m P A) Pinv d q.1 q.2 +
        f1ZProd m 0 (f1ZProd 0 m P B) Pinv d q.1 q.2 := by
    intro U hU hUs m A B hA hB d q hq
    have hPA_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m P A)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m P A)) r =
          fun z => f1DropProd (f1ToDrop 0 P) (f1ToDrop m A) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        have hle : m - (r : ℤ) ≤ 0 + m := by omega
        have hto : (0 + m - (m - (r : ℤ))).toNat = r := by omega
        rw [ite_eq_left hle, hto]; rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      refine Finset.analyticOnNhd_fun_sum _ fun a _ => Finset.analyticOnNhd_fun_sum _ fun b _ =>
        Finset.analyticOnNhd_fun_sum _ fun a0 _ => Finset.analyticOnNhd_fun_sum _ fun a1 _ => ?_
      exact s3AnaMul (s3AnaMul analyticOnNhd_const
        (s3IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs)))
        (s3IterY_analyticOnNhd _ (hA (m - b) (by omega)))
    have hPB_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m P B)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m P B)) r =
          fun z => f1DropProd (f1ToDrop 0 P) (f1ToDrop m B) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        have hle : m - (r : ℤ) ≤ 0 + m := by omega
        have hto : (0 + m - (m - (r : ℤ))).toNat = r := by omega
        rw [ite_eq_left hle, hto]; rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      refine Finset.analyticOnNhd_fun_sum _ fun a _ => Finset.analyticOnNhd_fun_sum _ fun b _ =>
        Finset.analyticOnNhd_fun_sum _ fun a0 _ => Finset.analyticOnNhd_fun_sum _ fun a1 _ => ?_
      exact s3AnaMul (s3AnaMul analyticOnNhd_const
        (s3IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs)))
        (s3IterY_analyticOnNhd _ (hB (m - b) (by omega)))
    have hPAB : f1ZEqOn U (f1ZProd 0 m P (A + B)) (f1ZAdd (f1ZProd 0 m P A) (f1ZProd 0 m P B)) := by
      intro e z hz
      change f1ZProd 0 m P (A + B) e z.1 z.2 = f1ZProd 0 m P A e z.1 z.2 + f1ZProd 0 m P B e z.1 z.2
      unfold f1ZProd f1OfDrop; split_ifs
      · unfold f1DropProd f1MultiSum; simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        simp only [Prod.mk.eta]
        have hQ : f1Piece (f1ToDrop m (A + B)) b =
            fun w => f1Piece (f1ToDrop m A) b w + f1Piece (f1ToDrop m B) b w := rfl
        have hAa : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m A) b) U := hA (m - b) (by omega)
        have hBa : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m B) b) U := hB (m - b) (by omega)
        rw [hQ, s3IterY_add _ hU hAa hBa hz]; ring
      · ring
    rw [s3ZProd_congr hU m 0 hPAB (fun _ _ _ => rfl) d q hq]
    let PA := f1ZProd 0 m P A
    let PB := f1ZProd 0 m P B
    change (if d ≤ m + 0 then f1DropProd (f1ToDrop m (f1ZAdd PA PB)) (f1ToDrop 0 Pinv) (m + 0 - d).toNat q.1 q.2 else 0) =
      (if d ≤ m + 0 then f1DropProd (f1ToDrop m PA) (f1ToDrop 0 Pinv) (m + 0 - d).toNat q.1 q.2 else 0) +
      (if d ≤ m + 0 then f1DropProd (f1ToDrop m PB) (f1ToDrop 0 Pinv) (m + 0 - d).toNat q.1 q.2 else 0)
    split_ifs
    · unfold f1DropProd f1MultiSum; simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      simp only [Prod.mk.eta]
      have hS : f1Piece (f1ToDrop m (f1ZAdd PA PB)) a =
          fun w => f1Piece (f1ToDrop m PA) a w + f1Piece (f1ToDrop m PB) a w := rfl
      rw [hS, s3IterP_add _ hU (hPA_ana a) (hPB_ana a) hq]; ring
    · ring
  have hAd_smul : ∀ {U : Set F1PhasePt}, IsOpen U → U ⊆ f1ConicSector →
      ∀ {m : ℤ} (c : ℂ) {A : F1ZSym},
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
      ∀ d : ℤ, ∀ q ∈ U,
        f1ZProd m 0 (f1ZProd 0 m P (c • A)) Pinv d q.1 q.2 =
        c * f1ZProd m 0 (f1ZProd 0 m P A) Pinv d q.1 q.2 := by
    intro U hU hUs m c A hA d q hq
    have hPA_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m P A)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m P A)) r =
          fun z => f1DropProd (f1ToDrop 0 P) (f1ToDrop m A) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        have hle : m - (r : ℤ) ≤ 0 + m := by omega
        have hto : (0 + m - (m - (r : ℤ))).toNat = r := by omega
        rw [ite_eq_left hle, hto]; rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      refine Finset.analyticOnNhd_fun_sum _ fun a _ => Finset.analyticOnNhd_fun_sum _ fun b _ =>
        Finset.analyticOnNhd_fun_sum _ fun a0 _ => Finset.analyticOnNhd_fun_sum _ fun a1 _ => ?_
      exact s3AnaMul (s3AnaMul analyticOnNhd_const
        (s3IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs)))
        (s3IterY_analyticOnNhd _ (hA (m - b) (by omega)))
    have hPcA : f1ZEqOn U (f1ZProd 0 m P (c • A)) (f1ZSmul c (f1ZProd 0 m P A)) := by
      intro e z hz
      change f1ZProd 0 m P (c • A) e z.1 z.2 = c * f1ZProd 0 m P A e z.1 z.2
      unfold f1ZProd f1OfDrop; split_ifs
      · unfold f1DropProd f1MultiSum; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        simp only [Prod.mk.eta]
        have hQ : f1Piece (f1ToDrop m (c • A)) b = fun w => c * f1Piece (f1ToDrop m A) b w := rfl
        have hAa : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m A) b) U := hA (m - b) (by omega)
        rw [hQ, s3IterY_smul _ c hU hAa hz]; ring
      · ring
    rw [s3ZProd_congr hU m 0 hPcA (fun _ _ _ => rfl) d q hq]
    let PA := f1ZProd 0 m P A
    change (if d ≤ m + 0 then f1DropProd (f1ToDrop m (f1ZSmul c PA)) (f1ToDrop 0 Pinv) (m + 0 - d).toNat q.1 q.2 else 0) =
      c * (if d ≤ m + 0 then f1DropProd (f1ToDrop m PA) (f1ToDrop 0 Pinv) (m + 0 - d).toNat q.1 q.2 else 0)
    split_ifs
    · unfold f1DropProd f1MultiSum; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      simp only [Prod.mk.eta]
      have hS : f1Piece (f1ToDrop m (f1ZSmul c PA)) a =
          fun w => c * f1Piece (f1ToDrop m PA) a w := rfl
      rw [hS, s3IterP_smul _ c hU (hPA_ana a) hq]; ring
    · ring
  -- Extend L_q : W q →ₗ[ℂ] (ℤ → ℂ) to a linear map F1ZSym →ₗ[ℂ] (ℤ → ℂ) via Submodule.exists_isCompl!
  have hex_ext : ∀ (q : F1PhasePt), q ∈ f1ConicSector →
      ∃ L : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
        ∀ (A : F1ZSym) (m : ℤ) (U : Set F1PhasePt),
          IsOpen U → q ∈ U → U ⊆ f1ConicSector →
          (∀ d, m < d → ∀ z ∈ U, A d z.1 z.2 = 0) →
          (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
          ∀ d : ℤ, L A d = f1ZProd m 0 (f1ZProd 0 m P A) Pinv d q.1 q.2 := by
    intro q hq
    let L0 : W q hq →ₗ[ℂ] (ℤ → ℂ) :=
      { toFun := fun x d =>
          let m := Classical.choose x.2
          f1ZProd m 0 (f1ZProd 0 m P x.1) Pinv d q.1 q.2
        map_add' := by
          intro x y
          ext d
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          have hxy := Classical.choose_spec (x + y).2
          rcases hx with ⟨Ux, hUx, hqx, hUxs, hAx1, hAx2⟩
          rcases hy with ⟨Uy, hUy, hqy, hUys, hAy1, hAy2⟩
          rcases hxy with ⟨Uxy, hUxy, hqxy, _, hAxy1, _⟩
          let mx := Classical.choose x.2
          let my := Classical.choose y.2
          let M := max mx my
          let U0 := Ux ∩ Uy
          have hU0 : IsOpen U0 := hUx.inter hUy
          have hq0 : q ∈ U0 := ⟨hqx, hqy⟩
          have hU0s : U0 ⊆ f1ConicSector := Set.inter_subset_left.trans hUxs
          have hAx_M1 : ∀ e, M < e → ∀ z ∈ U0, x.1 e z.1 z.2 = 0 := fun e he z hz =>
            hAx1 e (lt_of_le_of_lt (le_max_left _ _) he) z hz.1
          have hAy_M1 : ∀ e, M < e → ∀ z ∈ U0, y.1 e z.1 z.2 = 0 := fun e he z hz =>
            hAy1 e (lt_of_le_of_lt (le_max_right _ _) he) z hz.2
          have hAxy_M1 : ∀ e, M < e → ∀ z ∈ U0, (x.1 + y.1) e z.1 z.2 = 0 := fun e he z hz => by
            change x.1 e z.1 z.2 + y.1 e z.1 z.2 = 0; rw [hAx_M1 e he z hz, hAy_M1 e he z hz, add_zero]
          have hAx_M2 : ∀ e, e ≤ M → AnalyticOnNhd ℂ (f1ZPiece x.1 e) U0 := fun e _ => by
            by_cases h1 : e ≤ mx
            · exact (hAx2 e h1).mono Set.inter_subset_left
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem (hU0.mem_nhds hz) fun w hw => (hAx1 e (by omega) w hw.1).symm)
          have hAy_M2 : ∀ e, e ≤ M → AnalyticOnNhd ℂ (f1ZPiece y.1 e) U0 := fun e _ => by
            by_cases h2 : e ≤ my
            · exact (hAy2 e h2).mono Set.inter_subset_right
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem (hU0.mem_nhds hz) fun w hw => (hAy1 e (by omega) w hw.2).symm)
          calc
            f1ZProd (Classical.choose (x + y).2) 0 (f1ZProd 0 (Classical.choose (x + y).2) P (x.1 + y.1)) Pinv d q.1 q.2
                = f1ZProd M 0 (f1ZProd 0 M P (x.1 + y.1)) Pinv d q.1 q.2 :=
                  hAd_indep hUxy hqxy hAxy1 hU0 hq0 hAxy_M1 d
            _ = f1ZProd M 0 (f1ZProd 0 M P x.1) Pinv d q.1 q.2 +
                f1ZProd M 0 (f1ZProd 0 M P y.1) Pinv d q.1 q.2 := hAd_add hU0 hU0s hAx_M2 hAy_M2 d q hq0
            _ = f1ZProd mx 0 (f1ZProd 0 mx P x.1) Pinv d q.1 q.2 +
                f1ZProd my 0 (f1ZProd 0 my P y.1) Pinv d q.1 q.2 := by
                  rw [hAd_indep hU0 hq0 hAx_M1 hUx hqx hAx1 d, hAd_indep hU0 hq0 hAy_M1 hUy hqy hAy1 d]
        map_smul' := by
          intro c x
          ext d
          have hx := Classical.choose_spec x.2
          have hcx := Classical.choose_spec (c • x).2
          rcases hx with ⟨Ux, hUx, hqx, hUxs, hAx1, hAx2⟩
          rcases hcx with ⟨Ucx, hUcx, hqcx, _, hAcx1, _⟩
          let mx := Classical.choose x.2
          have hcx1 : ∀ e, mx < e → ∀ z ∈ Ux, (c • x).1 e z.1 z.2 = 0 := fun e he z hz => by
            change c * x.1 e z.1 z.2 = 0; rw [hAx1 e he z hz, mul_zero]
          change f1ZProd (Classical.choose (c • x).2) 0
              (f1ZProd 0 (Classical.choose (c • x).2) P (c • x).1) Pinv d q.1 q.2 =
            c * f1ZProd mx 0 (f1ZProd 0 mx P x.1) Pinv d q.1 q.2
          rw [hAd_indep hUcx hqcx hAcx1 hUx hqx hcx1 d]
          exact hAd_smul hUx hUxs c hAx2 d q hqx }
    obtain ⟨R, hR⟩ := Submodule.exists_isCompl (W q hq)
    have hex_decomp : ∀ x : F1ZSym, ∃ p : (W q hq) × R, (p.1 : F1ZSym) + (p.2 : F1ZSym) = x := by
      intro x
      have hx : x ∈ W q hq ⊔ R := by rw [hR.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, r, hr, hwr⟩
      exact ⟨(⟨w, hw⟩, ⟨r, hr⟩), hwr⟩
    have huniq_decomp : ∀ (w₁ w₂ : W q hq) (r₁ r₂ : R),
        (w₁ : F1ZSym) + (r₁ : F1ZSym) = (w₂ : F1ZSym) + (r₂ : F1ZSym) → w₁ = w₂ := by
      intro w₁ w₂ r₁ r₂ heq
      have hsub : (w₁ : F1ZSym) - (w₂ : F1ZSym) = (r₂ : F1ZSym) - (r₁ : F1ZSym) :=
        sub_eq_iff_eq_add.mpr (by rw [sub_add_eq_add_sub, add_comm (r₂ : F1ZSym), ← heq, add_sub_cancel_right])
      have hmem : (w₁ : F1ZSym) - (w₂ : F1ZSym) ∈ W q hq ⊓ R :=
        ⟨(W q hq).sub_mem w₁.2 w₂.2, hsub ▸ R.sub_mem r₂.2 r₁.2⟩
      rw [hR.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    let proj : F1ZSym →ₗ[ℂ] W q hq :=
      { toFun := fun x => (Classical.choose (hex_decomp x)).1
        map_add' := fun x y => by
          have hx := Classical.choose_spec (hex_decomp x)
          have hy := Classical.choose_spec (hex_decomp y)
          have hxy := Classical.choose_spec (hex_decomp (x + y))
          refine huniq_decomp _ ((Classical.choose (hex_decomp x)).1 + (Classical.choose (hex_decomp y)).1)
            (Classical.choose (hex_decomp (x + y))).2
            ((Classical.choose (hex_decomp x)).2 + (Classical.choose (hex_decomp y)).2) ?_
          change ((Classical.choose (hex_decomp (x + y))).1 : F1ZSym) + (Classical.choose (hex_decomp (x + y))).2 =
            ((Classical.choose (hex_decomp x)).1 : F1ZSym) + (Classical.choose (hex_decomp y)).1 +
            ((Classical.choose (hex_decomp x)).2 + (Classical.choose (hex_decomp y)).2)
          calc
            ((Classical.choose (hex_decomp (x + y))).1 : F1ZSym) + (Classical.choose (hex_decomp (x + y))).2
                = x + y := hxy
            _ = ((Classical.choose (hex_decomp x)).1 : F1ZSym) + (Classical.choose (hex_decomp x)).2 +
                (((Classical.choose (hex_decomp y)).1 : F1ZSym) + (Classical.choose (hex_decomp y)).2) := by
                  rw [hx, hy]
            _ = ((Classical.choose (hex_decomp x)).1 : F1ZSym) + (Classical.choose (hex_decomp y)).1 +
                ((Classical.choose (hex_decomp x)).2 + (Classical.choose (hex_decomp y)).2) :=
                  add_add_add_comm _ _ _ _
        map_smul' := fun c x => by
          have hx := Classical.choose_spec (hex_decomp x)
          have hcx := Classical.choose_spec (hex_decomp (c • x))
          refine huniq_decomp _ (c • (Classical.choose (hex_decomp x)).1)
            (Classical.choose (hex_decomp (c • x))).2 (c • (Classical.choose (hex_decomp x)).2) ?_
          change ((Classical.choose (hex_decomp (c • x))).1 : F1ZSym) + (Classical.choose (hex_decomp (c • x))).2 =
            c • ((Classical.choose (hex_decomp x)).1 : F1ZSym) + c • (Classical.choose (hex_decomp x)).2
          calc
            ((Classical.choose (hex_decomp (c • x))).1 : F1ZSym) + (Classical.choose (hex_decomp (c • x))).2
                = c • x := hcx
            _ = c • (((Classical.choose (hex_decomp x)).1 : F1ZSym) + (Classical.choose (hex_decomp x)).2) := by
                  rw [hx]
            _ = c • ((Classical.choose (hex_decomp x)).1 : F1ZSym) + c • (Classical.choose (hex_decomp x)).2 :=
                  smul_add _ _ _ }
    let L : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := L0.comp proj
    refine ⟨L, fun A m U hU hqU hUs hA1 hA2 d => ?_⟩
    have hmem : A ∈ W q hq := ⟨m, U, hU, hqU, hUs, hA1, hA2⟩
    have hproj : proj A = ⟨A, hmem⟩ := by
      have hA := Classical.choose_spec (hex_decomp A)
      refine huniq_decomp (proj A) ⟨A, hmem⟩ (Classical.choose (hex_decomp A)).2 0 ?_
      change ((Classical.choose (hex_decomp A)).1 : F1ZSym) + (Classical.choose (hex_decomp A)).2 = A + 0
      rw [hA, add_zero]
    change L0 (proj A) d = _
    rw [hproj]
    have hspec := Classical.choose_spec hmem
    rcases hspec with ⟨Uc, hUc, hqc, _, hAc1, _⟩
    exact hAd_indep hUc hqc hAc1 hU hqU hA1 d
  let ψ : F1ZSym → F1ZSym := fun A d y p =>
    if h : (y, p) ∈ f1ConicSector then (Classical.choose (hex_ext (y, p) h)) A d else 0
  have hψ_eval : ∀ {V : Set F1PhasePt}, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
      ∀ (m : ℤ) (A : F1ZSym), f1ZIsFormalAnalytic m V A →
      f1ZEqOn V (ψ A) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) := by
    intro V hVs hV hVc m A hA d q hq
    have hqsec : q ∈ f1ConicSector := hVs hq
    have hspec := Classical.choose_spec (hex_ext q hqsec)
    have hA_ana : ∀ e, e ≤ m → AnalyticOnNhd ℂ (f1ZPiece A e) V := fun e he => by
      set r : ℕ := (m - e).toNat
      have her : e = m - (r : ℤ) := by omega
      rw [her]; exact (hA.2.2.2 r).1
    have hL : ψ A d q.1 q.2 = f1ZProd m 0 (f1ZProd 0 m P A) Pinv d q.1 q.2 := by
      change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) A d else 0) = _
      simp only [hqsec, ↓reduceDIte]
      exact hspec A m V hV hq hVs hA.2.2.1 hA_ana d
    rw [hL]
    exact s3ZProd_congr hV m 0 (fun _ _ _ => rfl) (fun e z hz => (hPadj e z (hVs hz)).symm) d q hq
  refine ⟨ψ, fun V hVs hV hVc => ?_, ?_⟩
  · have hPV := s3Formal_mono hVs hV hVc hP_f
    have hPaV := s3ZAdjoint_formalAnalytic hF1 hPV
    have hUnitLV : f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne := fun e z hz => hUnitL e z (hVs hz)
    have hUnitRV : f1ZEqOn V (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne := fun e z hz => hUnitR e z (hVs hz)
    refine ⟨hV, hVc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Locality on V:
      intro A B hAB d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      have hspec := Classical.choose_spec (hex_ext q hqsec)
      let L := Classical.choose (hex_ext q hqsec)
      have hdiff0 : L (A - B) d = 0 := by
        have h1 := hspec (A - B) 0 V hV hq hVs
          (fun e _ z hz => sub_eq_zero.mpr (hAB e z hz))
          (fun e _ => fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
            (Filter.eventually_of_mem (hV.mem_nhds hz) fun w hw => (sub_eq_zero.mpr (hAB e w hw)).symm)) d
        rw [h1]
        have hz1 : f1ZEqOn V (f1ZProd 0 0 P (A - B)) f1ZZero := fun e z hz => by
          have hz0 : f1ZEqOn V (A - B) f1ZZero := fun e' z' hz' => sub_eq_zero.mpr (hAB e' z' hz')
          rw [s3ZProd_congr hV 0 0 (fun _ _ _ => rfl) hz0 e z hz]
          have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
          rw [hsm, s3ZProd_smul_right 0 (s3Formal_zero 0 hV hVc) e z hz]; simp [f1ZSmul]
        rw [s3ZProd_congr hV 0 0 hz1 (fun _ _ _ => rfl) d q hq]
        have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
        rw [hsm, s3ZProd_smul_left 0 (s3Formal_zero 0 hV hVc) d q hq]; simp [f1ZSmul]
      change (if h : q ∈ f1ConicSector then L A d else 0) = if h : q ∈ f1ConicSector then L B d else 0
      simp only [hqsec, ↓reduceDIte]
      have hsub : L (A - B) d = L A d - L B d := by rw [map_sub]; rfl
      exact sub_eq_zero.mp (hsub.symm.trans hdiff0)
    · -- Unitality:
      intro d q hq
      rw [hψ_eval hVs hV hVc 0 f1ZOne (s3Formal_one hV hVc) d q hq,
          s3ZProd_congr hV 0 0 (s3ZProd_one_right hF1 hPV) (fun _ _ _ => rfl) d q hq,
          hUnitRV d q hq]
    · -- Additivity:
      intro A B d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) (A + B) d else 0) =
        (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) A d else 0) +
        (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) B d else 0)
      simp only [hqsec, ↓reduceDIte, map_add]; rfl
    · -- Scalar multiplication:
      intro c A d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) (c • A) d else 0) =
        c * (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext q h)) A d else 0)
      simp only [hqsec, ↓reduceDIte, map_smul]; rfl
    · -- Formal analyticity + principal symbol:
      intro m A hA
      have hAd := s3ZProd_formalAnalytic hF1 (s3ZProd_formalAnalytic hF1 hPV hA) hPaV
      have hAd' : f1ZIsFormalAnalytic m V (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) := by
        simpa [zero_add, add_zero] using hAd
      refine ⟨s3Formal_congr hAd' (fun e z hz => (hψ_eval hVs hV hVc m A hA e z hz).symm), fun q hq => ?_⟩
      change ψ A m q.1 q.2 = A m q.1 q.2
      rw [hψ_eval hVs hV hVc m A hA m q hq]
      have hp1 := s3ZProd_principal m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P) q
      have hp2 := s3ZProd_principal 0 m P A q
      simp only [add_zero, zero_add] at hp1 hp2
      change f1Principal m (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) q = f1Principal m A q
      rw [hp1, hp2]
      have hP0 : f1Principal 0 P q = 1 := (s3ExpInvP0_firstUnit 1).2 q (hVs hq)
      have hPa0 : f1Principal 0 (f1ZAdjoint 0 P) q = 1 := by
        rw [show f1Principal 0 (f1ZAdjoint 0 P) q = Pinv 0 q.1 q.2 from hPadj 0 q (hVs hq)]
        exact (s3ExpInvP0_firstUnit (-1)).2 q (hVs hq)
      rw [hP0, hPa0]; ring
    · -- Multiplicativity:
      intro m n A B hA hB d q hq
      have hAB := s3ZProd_formalAnalytic hF1 hA hB
      rw [hψ_eval hVs hV hVc (m + n) (f1ZProd m n A B) hAB d q hq,
          s3ZProd_congr hV m n (hψ_eval hVs hV hVc m A hA) (hψ_eval hVs hV hVc n B hB) d q hq]
      have hPA := s3ZProd_formalAnalytic hF1 hPV hA
      have hPB := s3ZProd_formalAnalytic hF1 hPV hB
      have hPBa := s3ZProd_formalAnalytic hF1 hPB hPaV
      have hmid : f1ZEqOn V
          (f1ZProd 0 n (f1ZAdjoint 0 P) (f1ZProd n 0 (f1ZProd 0 n P B) (f1ZAdjoint 0 P)))
          (f1ZProd n 0 B (f1ZAdjoint 0 P)) := fun e z hz => by
        calc
          f1ZProd 0 n (f1ZAdjoint 0 P) (f1ZProd n 0 (f1ZProd 0 n P B) (f1ZAdjoint 0 P)) e z.1 z.2
              = f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 P) (f1ZProd 0 n P B)) (f1ZAdjoint 0 P) e z.1 z.2 := by
                simpa [zero_add] using (s3ZProd_assoc hF1 hPaV hPB hPaV e z hz).symm
          _ = f1ZProd n 0 (f1ZProd 0 n (f1ZProd 0 0 (f1ZAdjoint 0 P) P) B) (f1ZAdjoint 0 P) e z.1 z.2 :=
                s3ZProd_congr hV n 0 (fun e' z' hz' => by simpa only [zero_add] using (s3ZProd_assoc hF1 hPaV hPV hB e' z' hz').symm)
                  (fun _ _ _ => rfl) e z hz
          _ = f1ZProd n 0 (f1ZProd 0 n f1ZOne B) (f1ZAdjoint 0 P) e z.1 z.2 :=
                s3ZProd_congr hV n 0 (s3ZProd_congr hV 0 n hUnitLV (fun _ _ _ => rfl))
                  (fun _ _ _ => rfl) e z hz
          _ = f1ZProd n 0 B (f1ZAdjoint 0 P) e z.1 z.2 :=
                s3ZProd_congr hV n 0 (s3ZProd_one_left hF1 hB) (fun _ _ _ => rfl) e z hz
      symm
      calc
        f1ZProd m n (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P))
            (f1ZProd n 0 (f1ZProd 0 n P B) (f1ZAdjoint 0 P)) d q.1 q.2
            = f1ZProd m n (f1ZProd 0 m P A)
                (f1ZProd 0 n (f1ZAdjoint 0 P) (f1ZProd n 0 (f1ZProd 0 n P B) (f1ZAdjoint 0 P))) d q.1 q.2 := by
              simpa [add_zero, zero_add] using s3ZProd_assoc hF1 hPA hPaV hPBa d q hq
        _ = f1ZProd m n (f1ZProd 0 m P A) (f1ZProd n 0 B (f1ZAdjoint 0 P)) d q.1 q.2 :=
              s3ZProd_congr hV m n (fun _ _ _ => rfl) hmid d q hq
        _ = f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m P A) B) (f1ZAdjoint 0 P) d q.1 q.2 := by
              simpa [add_zero] using (s3ZProd_assoc hF1 hPA hB hPaV d q hq).symm
        _ = f1ZProd (m + n) 0 (f1ZProd 0 (m + n) P (f1ZProd m n A B)) (f1ZAdjoint 0 P) d q.1 q.2 :=
              s3ZProd_congr hV (m + n) 0
                (fun e z hz => by simpa [zero_add] using s3ZProd_assoc hF1 hPV hA hB e z hz)
                (fun _ _ _ => rfl) d q hq
    · -- Adjoint preservation:
      intro m A hA d q hq
      have hAa := s3ZAdjoint_formalAnalytic hF1 hA
      have hPA := s3ZProd_formalAnalytic hF1 hPV hA
      rw [hψ_eval hVs hV hVc m (f1ZAdjoint m A) hAa d q hq,
          s3ZAdjoint_congr hV hVc m (hψ_eval hVs hV hVc m A hA) d q hq]
      symm
      calc
        f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) d q.1 q.2
            = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 P)) (f1ZAdjoint m (f1ZProd 0 m P A)) d q.1 q.2 := by
              simpa [add_zero] using s3ZAdjoint_prod hF1 hPA hPaV d q hq
        _ = f1ZProd 0 m P (f1ZProd m 0 (f1ZAdjoint m A) (f1ZAdjoint 0 P)) d q.1 q.2 :=
              s3ZProd_congr hV 0 m (s3ZAdjoint_invol hF1 hPV)
                (fun e z hz => by simpa [zero_add] using s3ZAdjoint_prod hF1 hPV hA e z hz) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m P (f1ZAdjoint m A)) (f1ZAdjoint 0 P) d q.1 q.2 := by
              simpa [zero_add] using (s3ZProd_assoc hF1 hPV hAa hPaV d q hq).symm
  · -- Nontriviality witness at q0 := (0, ![1, 0, 0]) ∈ f1ConicSector:
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    have hq0 : q0 ∈ f1ConicSector := by change (![1, 0, 0] : F1Coord) 0 ≠ 0; simp
    refine ⟨q0, hq0, ?_⟩
    rw [hψ_eval subset_rfl s3ConicSector_open s3ConicSector_conic 0 (f1ZCoordY 0)
          (s3ZCoordY_formal 0 s3ConicSector_open s3ConicSector_conic) (-2) q0 hq0,
        s3ZProd_congr s3ConicSector_open 0 0 (fun _ _ _ => rfl) hPadj (-2) q0 hq0]
    -- Compute ((P ∘ y_0) ∘ Pinv) (-2) at q0 = (0, ![1, 0, 0]): equals -1 ≠ 0!
    let PY : F1ZSym := f1ZProd 0 0 P (f1ZCoordY 0)
    have hval : f1ZProd 0 0 PY Pinv (-2) q0.1 q0.2 = -1 := by
      unfold f1ZProd f1OfDrop
      have hle : (-2 : ℤ) ≤ 0 + 0 := by omega
      have hto : (0 + 0 - (-2 : ℤ)).toNat = 2 := by omega
      rw [ite_eq_left hle, hto]
      unfold f1DropProd
      have hkill : ∀ r ∈ Finset.range (2 + 1),
          (∑ s ∈ Finset.range (2 + 1 - r),
            f1MultiSum (2 - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 PY) r) (q0.1, q0.2) *
                f1IterY α (f1Piece (f1ToDrop 0 Pinv) s) (q0.1, q0.2)) =
          f1Piece (f1ToDrop 0 PY) r q0 * f1Piece (f1ToDrop 0 Pinv) (2 - r) q0 := by
        intro r hr
        have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.sum_eq_single (2 - r)]
        · rw [Nat.sub_self, s3MultiSum_zero]
          simp [f1MultiFact, f1IterP, f1IterY]
        · intro s hs hsr
          have hslt : s < 2 - r := by have := Finset.mem_range.mp hs; omega
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ 2 - r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          have ha1' : a1 ≤ 2 - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
          have hponly : f1Piece (f1ToDrop 0 Pinv) s = fun z : F1PhasePt => Pinv (0 - s) 0 z.2 := by
            ext z; simp [f1Piece, f1ToDrop, Pinv, s3ExpInvP0]
          dsimp only; rw [hponly, s3IterY_of_pOnly]
          have hnot0 : ¬ (a0 = 0 ∧ a1 = 0 ∧ 2 - r - s - a0 - a1 = 0) := by omega
          simp [hnot0]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [Finset.sum_congr rfl hkill]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hPy0 : PY 0 q0.1 q0.2 = 0 := by
        dsimp only [PY]
        rw [s3ZProd_coordY_right 0 hP_f 0 hq0]
        have h0 : Set.EqOn (f1ZPiece P 1) (fun _ => 0) f1ConicSector := fun z hz => hP_f.2.2.1 1 (by omega) z hz
        rw [zero_add, s3DP_congr 0 s3ConicSector_open h0 hq0, s3DP_const]; simp [q0]
      have hPy1 : PY (-1) q0.1 q0.2 = 0 := by
        dsimp only [PY]
        rw [s3ZProd_coordY_right 0 hP_f (-1) hq0]
        have h0 : Set.EqOn (f1ZPiece P 0) (fun _ => 1) f1ConicSector := fun z hz => (s3ExpInvP0_firstUnit 1).2 z hz
        rw [show (-1 : ℤ) + 1 = 0 by omega, s3DP_congr 0 s3ConicSector_open h0 hq0, s3DP_const]; simp [q0]
      have hPy2 : PY (-2) q0.1 q0.2 = -1 := by
        dsimp only [PY]
        rw [s3ZProd_coordY_right 0 hP_f (-2) hq0]
        have h0 : Set.EqOn (f1ZPiece P (-1)) (fun z : F1PhasePt => (z.2 0)⁻¹) f1ConicSector := fun z _ => by
          simp [f1ZPiece, P, s3ExpInvP0]
        rw [show (-2 : ℤ) + 1 = -1 by omega, s3DP_congr 0 s3ConicSector_open h0 hq0]
        have hfd := (hasDerivAt_inv hq0).hasFDerivAt.comp q0
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
        have hfeq : (fun z : F1PhasePt => (z.2 0)⁻¹) =
            (fun y : ℂ => y⁻¹) ∘ ⇑((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) := rfl
        rw [s3DP_eq, hfeq, hfd.fderiv]
        simp [s3DirP, q0]
      have hPinv0 : Pinv 0 q0.1 q0.2 = 1 := (s3ExpInvP0_firstUnit (-1)).2 q0 hq0
      simp only [f1Piece, f1ToDrop, Nat.sub_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub]
      rw [hPy0, hPy1, hPy2, hPinv0]; ring
    change f1ZProd 0 0 PY Pinv (-2) q0.1 q0.2 ≠ 0
    rw [hval]; norm_num


/-! ### Part 5: Complete-Sky Cone `𝒬̂ = 𝒪(-1,-1)^\times` 4-Chart Atlas and Half-Form Pairing (Clause 4) -/

private theorem s3SkyCone_atlas :
    (∀ x ∈ f1SkyConeSet, ∃ σ : P1P1Chart, x ∈ f1SkyConeChartDom σ) ∧
    (∀ σ : P1P1Chart, ∀ x ∈ f1SkyConeChartDom σ,
      (f1SkyConeChartCoord σ x).2.2 ≠ 0 ∧
      f1SkyConeChartInv σ (f1SkyConeChartCoord σ x) = x) ∧
    (∀ σ : P1P1Chart, ∀ w : ℂ × ℂ × ℂ, w.2.2 ≠ 0 →
      f1SkyConeChartInv σ w ∈ f1SkyConeChartDom σ ∧
      f1SkyConeChartCoord σ (f1SkyConeChartInv σ w) = w) ∧
    (∀ σ τ : P1P1Chart, ∀ x ∈ f1SkyConeChartDom σ ∩ f1SkyConeChartDom τ,
      f1SkyConeChartCoord τ x = f1SkyConeTrans σ τ (f1SkyConeChartCoord σ x)) ∧
    (∀ z₁ z₂ lam : ℂ,
      f1SkyConeTrans (false, false) (true, false) (z₁, z₂, lam) = (z₁⁻¹, z₂, z₁ * lam) ∧
      f1SkyConeTrans (false, false) (false, true) (z₁, z₂, lam) = (z₁, z₂⁻¹, z₂ * lam)) ∧
    (∀ (l r : Bool → Bool → ℂ × ℂ → ℂ),
      f1IsSkyLineRootPair l r → IsP1P1Section 0 0 (fun a b p => l a b p * r a b p)) ∧
    (∀ (σ τ : P1P1Chart) (z₁ z₂ lam : ℂ),
      (σ.1 ≠ τ.1 → z₁ ≠ 0) → (σ.2 ≠ τ.2 → z₂ ≠ 0) →
      p1p1Mult 1 1 σ τ (z₁, z₂) * p1p1Mult (-1) (-1) σ τ (z₁, z₂) = 1 ∧
      (f1SkyConeTrans σ τ (z₁, z₂, lam)).2.2 = p1p1Mult 1 1 σ τ (z₁, z₂) * lam) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases x with ⟨a, b, c, d⟩
    by_cases ha : a ≠ 0
    · exact ⟨(false, false), hx, ha⟩
    · by_cases hb : b ≠ 0
      · exact ⟨(false, true), hx, hb⟩
      · by_cases hc : c ≠ 0
        · exact ⟨(true, false), hx, hc⟩
        · by_cases hd : d ≠ 0
          · exact ⟨(true, true), hx, hd⟩
          · push Not at ha hb hc hd
            exact absurd (by subst ha hb hc hd; rfl) hx.1
  · intro σ x hx
    rcases x with ⟨a, b, c, d⟩
    rcases hx with ⟨⟨_, hq⟩, hslot⟩
    dsimp only at hq
    rcases σ with ⟨_ | _, _ | _⟩ <;> simp only [f1SkyConeSlot, f1SkyConeChartCoord, f1SkyConeChartInv] at hslot ⊢
    · refine ⟨hslot, Prod.ext rfl (Prod.ext (by field_simp [hslot]) (Prod.ext (by field_simp [hslot]) (by field_simp [hslot]; linear_combination -hq)))⟩
    · refine ⟨hslot, Prod.ext (by field_simp [hslot]) (Prod.ext rfl (Prod.ext (by field_simp [hslot]; linear_combination hq) (by field_simp [hslot])))⟩
    · refine ⟨hslot, Prod.ext (by field_simp [hslot]) (Prod.ext (by field_simp [hslot]; linear_combination hq) (Prod.ext rfl (by field_simp [hslot])))⟩
    · refine ⟨hslot, Prod.ext (by field_simp [hslot]; linear_combination -hq) (Prod.ext (by field_simp [hslot]) (Prod.ext (by field_simp [hslot]) rfl))⟩
  · intro σ w hw
    rcases w with ⟨z1, z2, lam⟩
    dsimp only at hw
    rcases σ with ⟨_ | _, _ | _⟩ <;> simp only [f1SkyConeChartDom, f1SkyConeSet, f1SkyConeSlot,
      f1SkyConeChartInv, f1SkyConeChartCoord, Set.mem_ofPred_eq]
    · refine ⟨⟨⟨fun h => hw (congrArg Prod.fst h), by ring⟩, hw⟩,
        Prod.ext (by field_simp [hw]) (Prod.ext (by field_simp [hw]) rfl)⟩
    · refine ⟨⟨⟨fun h => hw (congrArg (fun p : F1QuadricPt => p.2.1) h), by ring⟩, hw⟩,
        Prod.ext (by field_simp [hw]) (Prod.ext (by field_simp [hw]) rfl)⟩
    · refine ⟨⟨⟨fun h => hw (congrArg (fun p : F1QuadricPt => p.2.2.1) h), by ring⟩, hw⟩,
        Prod.ext (by field_simp [hw]) (Prod.ext (by field_simp [hw]) rfl)⟩
    · refine ⟨⟨⟨fun h => hw (congrArg (fun p : F1QuadricPt => p.2.2.2) h), by ring⟩, hw⟩,
        Prod.ext (by field_simp [hw]) (Prod.ext (by field_simp [hw]) rfl)⟩
  · intro σ τ x ⟨⟨⟨_, hq⟩, hs⟩, ⟨_, ht⟩⟩
    rcases x with ⟨a, b, c, d⟩
    dsimp only at hq
    rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
      simp only [f1SkyConeSlot, f1SkyConeChartCoord, f1SkyConeTrans, p1FactorCoord] at hs ht ⊢ <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, one_mul, mul_one] <;>
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      first
      | (field_simp [hs, ht]; done)
      | (field_simp [hs, ht]; first | linear_combination (0 : ℂ) * hq | linear_combination hq | linear_combination -hq)
      | (have hbc : b * c ≠ 0 := hq ▸ mul_ne_zero hs ht
         field_simp [hs, ht, left_ne_zero_of_mul hbc, right_ne_zero_of_mul hbc]
         first | linear_combination hq | linear_combination -hq)
      | (have hbc : b * c ≠ 0 := hq ▸ mul_ne_zero ht hs
         field_simp [hs, ht, left_ne_zero_of_mul hbc, right_ne_zero_of_mul hbc]
         first | linear_combination hq | linear_combination -hq)
      | (have had : a * d ≠ 0 := hq.symm ▸ mul_ne_zero hs ht
         field_simp [hs, ht, left_ne_zero_of_mul had, right_ne_zero_of_mul had]
         linear_combination hq)
      | (have had : a * d ≠ 0 := hq.symm ▸ mul_ne_zero ht hs
         field_simp [hs, ht, left_ne_zero_of_mul had, right_ne_zero_of_mul had]
         linear_combination hq)
  · intro z1 z2 lam
    simp [f1SkyConeTrans, p1FactorCoord]
  · intro l r ⟨hl, hr⟩
    refine ⟨fun i j => (hl.1 i j).mul (hr.1 i j), fun j p hp => ?_, fun i p hp => ?_⟩
    · dsimp only
      rw [hl.2.1 j p hp, hr.2.1 j p hp, zpow_zero, zpow_one, zpow_neg_one, one_mul]
      field_simp [hp]
    · dsimp only
      rw [hl.2.2 i p hp, hr.2.2 i p hp, zpow_zero, zpow_one, zpow_neg_one, one_mul]
      field_simp [hp]
  · intro σ τ z1 z2 lam h1 h2
    rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
      dsimp only at h1 h2 <;>
      simp only [p1p1Mult, p1FactorMult, f1SkyConeTrans, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, zpow_one, zpow_neg_one, one_mul, mul_one]
    · exact ⟨trivial, trivial⟩
    · exact ⟨mul_inv_cancel₀ (h2 Bool.false_ne_true), trivial⟩
    · exact ⟨mul_inv_cancel₀ (h1 Bool.false_ne_true), trivial⟩
    · have hz1 := h1 Bool.false_ne_true; have hz2 := h2 Bool.false_ne_true
      exact ⟨by field_simp [hz1, hz2], trivial⟩
    · exact ⟨mul_inv_cancel₀ (h2 Bool.false_ne_true.symm), trivial⟩
    · exact ⟨trivial, trivial⟩
    · have hz1 := h1 Bool.false_ne_true; have hz2 := h2 Bool.false_ne_true.symm
      exact ⟨by field_simp [hz1, hz2], trivial⟩
    · exact ⟨mul_inv_cancel₀ (h1 Bool.false_ne_true), trivial⟩
    · exact ⟨mul_inv_cancel₀ (h1 Bool.false_ne_true.symm), trivial⟩
    · have hz1 := h1 Bool.false_ne_true.symm; have hz2 := h2 Bool.false_ne_true
      exact ⟨by field_simp [hz1, hz2], trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨mul_inv_cancel₀ (h2 Bool.false_ne_true), trivial⟩
    · have hz1 := h1 Bool.false_ne_true.symm; have hz2 := h2 Bool.false_ne_true.symm
      exact ⟨by field_simp [hz1, hz2], trivial⟩
    · exact ⟨mul_inv_cancel₀ (h1 Bool.false_ne_true.symm), trivial⟩
    · exact ⟨mul_inv_cancel₀ (h2 Bool.false_ne_true.symm), trivial⟩
    · exact ⟨trivial, trivial⟩

/-! ### Part 6: Path-Connectedness, Homotopy Boundary Map, and Fiber-Loop Null-Homotopy (Clause 5) -/

private def s3ConcatPath {X : Type} (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ (1 / 2 : ℝ) then γ₁ (2 * t) else γ₂ (2 * t - 1)

private theorem s3ConcatPath_props {X : Type} [TopologicalSpace X] {S : Set X}
    {γ₁ γ₂ : ℝ → X} (h₁ : Continuous γ₁) (h₂ : Continuous γ₂)
    (hjoin : γ₁ 1 = γ₂ 0)
    (hS₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ∈ S)
    (hS₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∈ S) :
    Continuous (s3ConcatPath γ₁ γ₂) ∧
    s3ConcatPath γ₁ γ₂ 0 = γ₁ 0 ∧
    s3ConcatPath γ₁ γ₂ 1 = γ₂ 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, s3ConcatPath γ₁ γ₂ t ∈ S := by
  refine ⟨Continuous.if_le (h₁.comp (continuous_const.mul continuous_id))
      (h₂.comp ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_id continuous_const (fun t ht => by
        rw [ht]; norm_num; exact hjoin),
    by unfold s3ConcatPath; norm_num,
    by unfold s3ConcatPath; norm_num, fun t ht => ?_⟩
  unfold s3ConcatPath
  split_ifs with h
  · exact hS₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact hS₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

private def s3SlitCenter (s : Bool) : ℂ := if s then -1 else 1

private theorem s3SlitPlane_ne_zero {s : Bool} {z : ℂ} (hz : z ∈ f1SlitPlane s) : z ≠ 0 := by
  intro h0; subst h0
  cases s <;> simp [f1SlitPlane] at hz

private theorem s3SlitPlane_center (s : Bool) : s3SlitCenter s ∈ f1SlitPlane s := by
  cases s <;> simp [s3SlitCenter, f1SlitPlane]

private theorem s3SlitPlane_star (s : Bool) {z : ℂ} (hz : z ∈ f1SlitPlane s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * s3SlitCenter s ∈ f1SlitPlane s := by
  cases s
  · simp only [s3SlitCenter, Bool.false_eq_true, ↓reduceIte, mul_one, f1SlitPlane, Set.mem_ofPred_eq] at hz ⊢
    rintro ⟨him, hre⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
    rcases mul_eq_zero.mp him with ht1 | hzim
    · have : t = 1 := by linarith
      subst this; linarith
    · have hzre : 0 < z.re := by
        by_contra hle; push Not at hle; exact hz ⟨hzim, hle⟩
      have h1 : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
      have hpos : 0 < (1 - t) * z.re + t := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
      linarith
  · simp only [s3SlitCenter, ↓reduceIte, f1SlitPlane, Set.mem_ofPred_eq] at hz ⊢
    rintro ⟨him, hre⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.neg_im, neg_zero,
      Complex.add_re, Complex.mul_re, Complex.neg_re, mul_neg, mul_one, sub_zero] at him hre
    rcases mul_eq_zero.mp him with ht1 | hzim
    · have : t = 1 := by linarith
      subst this; linarith
    · have hzre : z.re < 0 := by
        by_contra hge; push Not at hge; exact hz ⟨hzim, hge⟩
      have h1 : (1 - t) * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hzre.le
      have hneg : (1 - t) * z.re + -t < 0 := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
      linarith

private theorem s3PathCStar_to_I {z : ℂ} (hz : z ≠ 0) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = z ∧ γ 1 = Complex.I ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
  have hmem : z ∈ f1SlitPlane false ∨ z ∈ f1SlitPlane true := by
    by_cases him : z.im = 0
    · by_cases hre : 0 < z.re
      · left; simp [f1SlitPlane, hre]
      · right
        simp only [f1SlitPlane, Set.mem_ofPred_eq, ↓reduceIte]
        rintro ⟨_, hge⟩
        exact hz (Complex.ext (le_antisymm (not_lt.mp hre) hge) him)
    · left; simp [f1SlitPlane, him]
  rcases hmem with h0 | h1
  · let γ₁ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * s3SlitCenter false
    let γ₂ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * Complex.I
    have hc1 : Continuous γ₁ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hc2 : Continuous γ₂ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have h2ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ≠ 0 := fun t _ h0' => by
      have hre := congrArg Complex.re h0'
      have him := congrArg Complex.im h0'
      simp [γ₂] at hre him; linarith
    have hc := s3ConcatPath_props (S := {w : ℂ | w ≠ 0}) hc1 hc2
      (by simp [γ₁, γ₂, s3SlitCenter])
      (fun t ht => s3SlitPlane_ne_zero (s3SlitPlane_star false h0 ht)) h2ne
    refine ⟨s3ConcatPath γ₁ γ₂, hc.1, ?_, ?_, hc.2.2.2⟩
    · rw [hc.2.1]; simp [γ₁]
    · rw [hc.2.2.1]; simp [γ₂]
  · let γ₁ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * s3SlitCenter true
    let γ₂ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (-1) + (t : ℂ) * Complex.I
    have hc1 : Continuous γ₁ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hc2 : Continuous γ₂ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have h2ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ≠ 0 := fun t _ h0' => by
      have hre := congrArg Complex.re h0'
      have him := congrArg Complex.im h0'
      simp [γ₂] at hre him; linarith
    have hc := s3ConcatPath_props (S := {w : ℂ | w ≠ 0}) hc1 hc2
      (by simp [γ₁, γ₂, s3SlitCenter])
      (fun t ht => s3SlitPlane_ne_zero (s3SlitPlane_star true h1 ht)) h2ne
    refine ⟨s3ConcatPath γ₁ γ₂, hc.1, ?_, ?_, hc.2.2.2⟩
    · rw [hc.2.1]; simp [γ₁]
    · rw [hc.2.2.1]; simp [γ₂]

private theorem s3PathCStar {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = z ∧ γ 1 = w ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
  obtain ⟨γ₁, hc1, h10, h11, h1ne⟩ := s3PathCStar_to_I hz
  obtain ⟨γ₂, hc2, h20, h21, h2ne⟩ := s3PathCStar_to_I hw
  let γ₂r : ℝ → ℂ := fun t => γ₂ (1 - t)
  have hc2r : Continuous γ₂r := hc2.comp (continuous_const.sub continuous_id)
  have hc := s3ConcatPath_props (S := {u : ℂ | u ≠ 0}) hc1 hc2r
    (by simp [γ₂r, h11, h21]) h1ne (fun t ht => h2ne (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  exact ⟨s3ConcatPath γ₁ γ₂r, hc.1, hc.2.1.trans h10, hc.2.2.1.trans (by simp [γ₂r, h20]), hc.2.2.2⟩

private theorem s3ChartInv_continuous (σ : P1P1Chart) : Continuous (f1SkyConeChartInv σ) := by
  have h1 : Continuous (fun w : ℂ × ℂ × ℂ => w.1) := continuous_fst
  have h2 : Continuous (fun w : ℂ × ℂ × ℂ => w.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun w : ℂ × ℂ × ℂ => w.2.2) := continuous_snd.comp continuous_snd
  rcases σ with ⟨_ | _, _ | _⟩
  · exact h3.prodMk ((h2.mul h3).prodMk ((h1.mul h3).prodMk ((h1.mul h2).mul h3)))
  · exact (h2.mul h3).prodMk (h3.prodMk (((h1.mul h2).mul h3).prodMk (h1.mul h3)))
  · exact (h1.mul h3).prodMk (((h1.mul h2).mul h3).prodMk (h3.prodMk (h2.mul h3)))
  · exact ((h1.mul h2).mul h3).prodMk ((h1.mul h3).prodMk ((h2.mul h3).prodMk h3))

private theorem s3SkyCone_homotopy :
    (∀ p q : ℤ × ℤ, f1SkyConeBoundary (p + q) = f1SkyConeBoundary p + f1SkyConeBoundary q) ∧
    (∀ n : ℤ, ∃ p : ℤ × ℤ, f1SkyConeBoundary p = n) ∧
    (∀ x ∈ f1SkyConeSet, ∀ y ∈ f1SkyConeSet,
      ∃ γ : ℝ → F1QuadricPt,
        Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SkyConeSet) ∧
    (∃ H : ℝ × ℝ → F1QuadricPt,
      Continuous H ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ∈ f1SkyConeSet) ∧
      (∀ t : ℝ, H (0, t) = (Complex.exp (2 * Real.pi * Complex.I * t), 0, 0, 0)) ∧
      (∀ t : ℝ, H (1, t) = (0, 0, 1, 0)) ∧
      (∀ s : ℝ, H (s, 0) = H (s, 1))) := by
  have htoBase : ∀ x ∈ f1SkyConeSet,
      ∃ γ : ℝ → F1QuadricPt, Continuous γ ∧ γ 0 = x ∧ γ 1 = f1CalibratedConePt ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SkyConeSet := by
    intro x hx
    obtain ⟨σ, hσ⟩ := s3SkyCone_atlas.1 x hx
    obtain ⟨hlam, hinv⟩ := s3SkyCone_atlas.2.1 σ x hσ
    let w := f1SkyConeChartCoord σ x
    -- Step 1: x = inv σ (w.1, w.2.1, w.2.2) → inv σ (0, 0, w.2.2):
    let γ₁ : ℝ → F1QuadricPt := fun t =>
      f1SkyConeChartInv σ (((1 - t : ℝ) : ℂ) * w.1, ((1 - t : ℝ) : ℂ) * w.2.1, w.2.2)
    have hc1 : Continuous γ₁ := (s3ChartInv_continuous σ).comp
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).prodMk
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).prodMk continuous_const))
    have hS1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ∈ f1SkyConeSet := fun t _ =>
      (s3SkyCone_atlas.2.2.1 σ (((1 - t : ℝ) : ℂ) * w.1, ((1 - t : ℝ) : ℂ) * w.2.1, w.2.2) hlam).1.1
    -- Step 2: inv σ (0, 0, w.2.2) → inv σ (0, 0, 1):
    obtain ⟨α, hαc, hα0, hα1, hαne⟩ := s3PathCStar hlam one_ne_zero
    let γ₂ : ℝ → F1QuadricPt := fun t => f1SkyConeChartInv σ (0, 0, α t)
    have hc2 : Continuous γ₂ := (s3ChartInv_continuous σ).comp
      (continuous_const.prodMk (continuous_const.prodMk hαc))
    have hS2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∈ f1SkyConeSet := fun t ht =>
      (s3SkyCone_atlas.2.2.1 σ (0, 0, α t) (hαne t ht)).1.1
    have h12 := s3ConcatPath_props hc1 hc2 (by simp [γ₁, γ₂, w, hα0]) hS1 hS2
    -- Step 3: inv σ (0, 0, 1) → (1, 0, 0, 0):
    have hstep3 : ∃ γ₃ : ℝ → F1QuadricPt, Continuous γ₃ ∧ γ₃ 0 = f1SkyConeChartInv σ (0, 0, 1) ∧
        γ₃ 1 = f1CalibratedConePt ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₃ t ∈ f1SkyConeSet := by
      rcases σ with ⟨_ | _, _ | _⟩
      · refine ⟨fun _ => (1, 0, 0, 0), continuous_const, by simp [f1SkyConeChartInv], rfl,
          fun _ _ => ⟨fun h => one_ne_zero (congrArg Prod.fst h), by ring⟩⟩
      · refine ⟨fun t => ((t : ℂ), ((1 - t : ℝ) : ℂ), 0, 0),
          Complex.continuous_ofReal.prodMk
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).prodMk
              (continuous_const.prodMk continuous_const)),
          by simp [f1SkyConeChartInv], by simp [f1CalibratedConePt], fun t _ => ⟨fun h => ?_, by ring⟩⟩
        have h1 : (t : ℂ) = 0 := congrArg Prod.fst h
        have h2 : ((1 - t : ℝ) : ℂ) = 0 := congrArg (fun p : F1QuadricPt => p.2.1) h
        have ht0 : t = 0 := Complex.ofReal_eq_zero.mp h1
        have ht1 : 1 - t = 0 := Complex.ofReal_eq_zero.mp h2
        linarith
      · refine ⟨fun t => ((t : ℂ), 0, ((1 - t : ℝ) : ℂ), 0),
          Complex.continuous_ofReal.prodMk
            (continuous_const.prodMk
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).prodMk continuous_const)),
          by simp [f1SkyConeChartInv], by simp [f1CalibratedConePt], fun t _ => ⟨fun h => ?_, by ring⟩⟩
        have h1 : (t : ℂ) = 0 := congrArg Prod.fst h
        have h2 : ((1 - t : ℝ) : ℂ) = 0 := congrArg (fun p : F1QuadricPt => p.2.2.1) h
        have ht0 : t = 0 := Complex.ofReal_eq_zero.mp h1
        have ht1 : 1 - t = 0 := Complex.ofReal_eq_zero.mp h2
        linarith
      · let η₁ : ℝ → F1QuadricPt := fun t => (0, 0, (t : ℂ), ((1 - t : ℝ) : ℂ))
        let η₂ : ℝ → F1QuadricPt := fun t => ((t : ℂ), 0, ((1 - t : ℝ) : ℂ), 0)
        have hη1c : Continuous η₁ := continuous_const.prodMk (continuous_const.prodMk
          (Complex.continuous_ofReal.prodMk (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))))
        have hη2c : Continuous η₂ := Complex.continuous_ofReal.prodMk (continuous_const.prodMk
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).prodMk continuous_const))
        have hη1S : ∀ t ∈ Set.Icc (0 : ℝ) 1, η₁ t ∈ f1SkyConeSet := fun t _ => ⟨fun h => by
          have ht0 : t = 0 := Complex.ofReal_eq_zero.mp (congrArg (fun p : F1QuadricPt => p.2.2.1) h)
          have ht1 : 1 - t = 0 := Complex.ofReal_eq_zero.mp (congrArg (fun p : F1QuadricPt => p.2.2.2) h)
          linarith, by ring⟩
        have hη2S : ∀ t ∈ Set.Icc (0 : ℝ) 1, η₂ t ∈ f1SkyConeSet := fun t _ => ⟨fun h => by
          have ht0 : t = 0 := Complex.ofReal_eq_zero.mp (congrArg Prod.fst h)
          have ht1 : 1 - t = 0 := Complex.ofReal_eq_zero.mp (congrArg (fun p : F1QuadricPt => p.2.2.1) h)
          linarith, by ring⟩
        have hc := s3ConcatPath_props hη1c hη2c (by simp [η₁, η₂]) hη1S hη2S
        exact ⟨s3ConcatPath η₁ η₂, hc.1, hc.2.1.trans (by simp [η₁, f1SkyConeChartInv]),
          hc.2.2.1.trans (by simp [η₂, f1CalibratedConePt]), hc.2.2.2⟩
    obtain ⟨γ₃, hc3, h30, h31, hS3⟩ := hstep3
    have hall := s3ConcatPath_props h12.1 hc3 (h12.2.2.1.trans (by simp [γ₂, hα1, h30])) h12.2.2.2 hS3
    refine ⟨s3ConcatPath (s3ConcatPath γ₁ γ₂) γ₃, hall.1, ?_, hall.2.2.1.trans h31, hall.2.2.2⟩
    rw [hall.2.1, h12.2.1]; simp [γ₁, w, hinv]
  refine ⟨fun p q => by unfold f1SkyConeBoundary; simp; ring,
    fun n => ⟨(-n, 0), by simp [f1SkyConeBoundary]⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨γ₁, hc1, h10, h11, hS1⟩ := htoBase x hx
    obtain ⟨γ₂, hc2, h20, h21, hS2⟩ := htoBase y hy
    let γ₂r : ℝ → F1QuadricPt := fun t => γ₂ (1 - t)
    have hc2r : Continuous γ₂r := hc2.comp (continuous_const.sub continuous_id)
    have hc := s3ConcatPath_props hc1 hc2r (by simp [γ₂r, h11, h21]) hS1
      (fun t ht => hS2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact ⟨s3ConcatPath γ₁ γ₂r, hc.1, hc.2.1.trans h10, hc.2.2.1.trans (by simp [γ₂r, h20]), hc.2.2.2⟩
  · let H : ℝ × ℝ → F1QuadricPt := fun p =>
      (((1 - p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ)), 0, (p.1 : ℂ), 0)
    refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
    · have hc1 : Continuous (fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
      have hc2 : Continuous (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      have hc3 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      exact (hc1.mul hc2).prodMk (continuous_const.prodMk (hc3.prodMk continuous_const))
    · intro s _ t _
      refine ⟨fun h => ?_, by ring⟩
      have h1 : ((1 - s : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = 0 :=
        congrArg Prod.fst h
      have h3 : (s : ℂ) = 0 := congrArg (fun p : F1QuadricPt => p.2.2.1) h
      have hs0 : s = 0 := Complex.ofReal_eq_zero.mp h3
      subst hs0
      simp only [sub_zero, Complex.ofReal_one, one_mul] at h1
      exact Complex.exp_ne_zero _ h1
    · intro t; simp [H]
    · intro t; simp [H]
    · intro s; simp only [H, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
      rw [Complex.exp_two_pi_mul_I, mul_one]

/-! ### Part 7: Unique Rank-1 Local System on `𝒬̂`, Framing Rigidity, `ℂ^\times` Contrast, and Main Theorem (Clauses 6 & 7) -/

private theorem s3LocallyConstant_of_path {X Y : Type} [PseudoMetricSpace X] {S : Set X}
    {f : X → Y} (hf : f1LocallyConstantOn S f) {γ : ℝ → X}
    (hγ : Continuous γ) (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S) :
    f (γ 1) = f (γ 0) := by
  let A : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, f (γ u) = f (γ 0)}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_refl 0, zero_le_one⟩, fun u hu => by
    have : u = 0 := le_antisymm hu.2 hu.1; subst this; rfl⟩
  have hAne : A.Nonempty := ⟨0, h0A⟩
  have hAbdd : BddAbove A := ⟨1, fun _ ht => ht.1.2⟩
  let t0 : ℝ := sSup A
  have ht0_lo : 0 ≤ t0 := le_csSup hAbdd h0A
  have ht0_hi : t0 ≤ 1 := csSup_le hAne fun _ ht => ht.1.2
  obtain ⟨r, hr, hball⟩ := hf (γ t0) (hS t0 ⟨ht0_lo, ht0_hi⟩)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hγ.continuousAt r hr
  have ht0A : t0 ∈ A := by
    refine ⟨⟨ht0_lo, ht0_hi⟩, ?_⟩
    obtain ⟨t1, ht1A, ht1gt⟩ := exists_lt_of_lt_csSup hAne (by linarith : t0 - δ < t0)
    have ht1le : t1 ≤ t0 := le_csSup hAbdd ht1A
    have hdist1 : dist t1 t0 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hft0 : f (γ t0) = f (γ 0) :=
      (hball (γ t1) (hS t1 ht1A.1) (hcont hdist1)).symm.trans
        (ht1A.2 t1 ⟨ht1A.1.1, le_refl t1⟩)
    intro u hu
    by_cases hut1 : u ≤ t1
    · exact ht1A.2 u ⟨hu.1, hut1⟩
    · have hdistu : dist u t0 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]
      exact (hball (γ u) (hS u ⟨hu.1, le_trans hu.2 ht0_hi⟩) (hcont hdistu)).trans hft0
  have ht0eq1 : t0 = 1 := by
    by_contra hne
    have ht0lt : t0 < 1 := lt_of_le_of_ne ht0_hi hne
    let t2 : ℝ := min 1 (t0 + δ / 2)
    have ht2gt : t0 < t2 := lt_min ht0lt (by linarith)
    have ht2A : t2 ∈ A := by
      refine ⟨⟨by linarith, min_le_left _ _⟩, fun u hu => ?_⟩
      by_cases hut0 : u ≤ t0
      · exact ht0A.2 u ⟨hu.1, hut0⟩
      · have hdistu : dist u t0 < δ := by
          rw [Real.dist_eq, abs_lt]
          have : u ≤ t0 + δ / 2 := le_trans hu.2 (min_le_right _ _)
          constructor <;> linarith
        exact (hball (γ u) (hS u ⟨hu.1, le_trans hu.2 (min_le_left _ _)⟩) (hcont hdistu)).trans
          (ht0A.2 t0 ⟨ht0_lo, le_refl t0⟩)
    exact not_lt_of_ge (le_csSup hAbdd ht2A) ht2gt
  exact ht0eq1 ▸ ht0A.2 t0 ⟨ht0_lo, le_refl t0⟩

private theorem s3SlitPlane_pathConn (s : Bool) {z w : ℂ}
    (hz : z ∈ f1SlitPlane s) (hw : w ∈ f1SlitPlane s) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = z ∧ γ 1 = w ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SlitPlane s := by
  let γ₁ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * s3SlitCenter s
  let γ₂ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * s3SlitCenter s + (t : ℂ) * w
  have hc1 : Continuous γ₁ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hc2 : Continuous γ₂ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hS2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∈ f1SlitPlane s := fun t ht => by
    have heq : γ₂ t = ((1 - (1 - t) : ℝ) : ℂ) * w + ((1 - t : ℝ) : ℂ) * s3SlitCenter s := by
      simp [γ₂]; ring
    rw [heq]; exact s3SlitPlane_star s hw ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc := s3ConcatPath_props hc1 hc2 (by simp [γ₁, γ₂]) (fun t ht => s3SlitPlane_star s hz ht) hS2
  exact ⟨s3ConcatPath γ₁ γ₂, hc.1, hc.2.1.trans (by simp [γ₁]), hc.2.2.1.trans (by simp [γ₂]), hc.2.2.2⟩

private theorem s3SlitDom_pathConn (I : F1ConeCoverIdx) {x y : F1QuadricPt}
    (hx : x ∈ f1SkyConeSlitDom I) (hy : y ∈ f1SkyConeSlitDom I) :
    ∃ γ : ℝ → F1QuadricPt, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SkyConeSlitDom I := by
  rcases I with ⟨σ, s⟩
  have hxdom : x ∈ f1SkyConeChartDom σ := ⟨hx.1, s3SlitPlane_ne_zero hx.2⟩
  have hydom : y ∈ f1SkyConeChartDom σ := ⟨hy.1, s3SlitPlane_ne_zero hy.2⟩
  let wx := f1SkyConeChartCoord σ x
  let wy := f1SkyConeChartCoord σ y
  have hwx_lam : wx.2.2 = f1SkyConeSlot σ x := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
  have hwy_lam : wy.2.2 = f1SkyConeSlot σ y := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
  obtain ⟨α, hαc, hα0, hα1, hαS⟩ := s3SlitPlane_pathConn s (hwx_lam ▸ hx.2) (hwy_lam ▸ hy.2)
  let γ : ℝ → F1QuadricPt := fun t =>
    f1SkyConeChartInv σ
      (((1 - t : ℝ) : ℂ) * wx.1 + (t : ℂ) * wy.1,
       ((1 - t : ℝ) : ℂ) * wx.2.1 + (t : ℂ) * wy.2.1, α t)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · exact (s3ChartInv_continuous σ).comp
      ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const)).prodMk
        ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
            (Complex.continuous_ofReal.mul continuous_const)).prodMk hαc))
  · simp only [γ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, hα0]
    exact (s3SkyCone_atlas.2.1 σ x hxdom).2
  · simp only [γ, sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add, hα1]
    exact (s3SkyCone_atlas.2.1 σ y hydom).2
  · intro t ht
    have hne := s3SlitPlane_ne_zero (hαS t ht)
    refine ⟨(s3SkyCone_atlas.2.2.1 σ
      (((1 - t : ℝ) : ℂ) * wx.1 + (t : ℂ) * wy.1,
       ((1 - t : ℝ) : ℂ) * wx.2.1 + (t : ℂ) * wy.2.1, α t) hne).1.1, ?_⟩
    have hslot : f1SkyConeSlot σ (γ t) = α t := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
    rw [hslot]; exact hαS t ht

private theorem s3SlitDom_inter_pathConn {I J : F1ConeCoverIdx} (hne : I.1 ≠ J.1)
    {x y : F1QuadricPt}
    (hx : x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J)
    (hy : y ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J) :
    ∃ γ : ℝ → F1QuadricPt, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J := by
  rcases I with ⟨σ, s⟩; rcases J with ⟨τ, t'⟩
  dsimp only at hne
  have hxσ : x ∈ f1SkyConeChartDom σ := ⟨hx.1.1, s3SlitPlane_ne_zero hx.1.2⟩
  have hyσ : y ∈ f1SkyConeChartDom σ := ⟨hy.1.1, s3SlitPlane_ne_zero hy.1.2⟩
  let wx := f1SkyConeChartCoord σ x
  let wy := f1SkyConeChartCoord σ y
  have hslot_inv : ∀ w : ℂ × ℂ × ℂ,
      f1SkyConeSlot σ (f1SkyConeChartInv σ w) = w.2.2 ∧
      f1SkyConeSlot τ (f1SkyConeChartInv σ w) =
        (if σ.1 = τ.1 then 1 else w.1) * (if σ.2 = τ.2 then 1 else w.2.1) * w.2.2 := by
    intro w; rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
      simp [f1SkyConeSlot, f1SkyConeChartInv]
  have hlamx : wx.2.2 ∈ f1SlitPlane s := by
    have h := (hslot_inv wx).1; rw [(s3SkyCone_atlas.2.1 σ x hxσ).2] at h; exact h ▸ hx.1.2
  have hlamy : wy.2.2 ∈ f1SlitPlane s := by
    have h := (hslot_inv wy).1; rw [(s3SkyCone_atlas.2.1 σ y hyσ).2] at h; exact h ▸ hy.1.2
  have hmux : f1SkyConeSlot τ x ∈ f1SlitPlane t' := hx.2.2
  have hmuy : f1SkyConeSlot τ y ∈ f1SlitPlane t' := hy.2.2
  obtain ⟨α, hαc, hα0, hα1, hαS⟩ := s3SlitPlane_pathConn s hlamx hlamy
  obtain ⟨β, hβc, hβ0, hβ1, hβS⟩ := s3SlitPlane_pathConn t' hmux hmuy
  by_cases h1 : σ.1 = τ.1
  · have h2 : σ.2 ≠ τ.2 := fun h2' => hne (Prod.ext h1 h2')
    have hwx2 : wx.2.1 = f1SkyConeSlot τ x / wx.2.2 := by
      have h := (hslot_inv wx).2
      rw [(s3SkyCone_atlas.2.1 σ x hxσ).2, ite_eq_left h1, ite_eq_right h2, one_mul] at h
      exact (eq_div_iff (s3SlitPlane_ne_zero hlamx)).mpr h.symm
    have hwy2 : wy.2.1 = f1SkyConeSlot τ y / wy.2.2 := by
      have h := (hslot_inv wy).2
      rw [(s3SkyCone_atlas.2.1 σ y hyσ).2, ite_eq_left h1, ite_eq_right h2, one_mul] at h
      exact (eq_div_iff (s3SlitPlane_ne_zero hlamy)).mpr h.symm
    -- Clamp u ∈ ℝ to [0, 1] via clamp u := max 0 (min 1 u) so β(clamp u) / α(clamp u) is continuous on ALL of ℝ!
    let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ u : ℝ, cl u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcl0 : cl 0 = 0 := by norm_num [cl]
    have hcl1 : cl 1 = 1 := by norm_num [cl]
    let γ' : ℝ → F1QuadricPt := fun u =>
      f1SkyConeChartInv σ
        (((1 - u : ℝ) : ℂ) * wx.1 + (u : ℂ) * wy.1, β (cl u) / α (cl u), α (cl u))
    refine ⟨γ', ?_, ?_, ?_, ?_⟩
    · exact (s3ChartInv_continuous σ).comp
        ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
            (Complex.continuous_ofReal.mul continuous_const)).prodMk
          (((hβc.comp hcl_c).div (hαc.comp hcl_c) fun u => s3SlitPlane_ne_zero (hαS _ (hcl_mem u))).prodMk
            (hαc.comp hcl_c)))
    · simp only [γ', sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
        hcl0, hα0, hβ0, ← hwx2]
      exact (s3SkyCone_atlas.2.1 σ x hxσ).2
    · simp only [γ', sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add,
        hcl1, hα1, hβ1, ← hwy2]
      exact (s3SkyCone_atlas.2.1 σ y hyσ).2
    · intro u _
      have hαne := s3SlitPlane_ne_zero (hαS _ (hcl_mem u))
      have hcone := (s3SkyCone_atlas.2.2.1 σ
        (((1 - u : ℝ) : ℂ) * wx.1 + (u : ℂ) * wy.1, β (cl u) / α (cl u), α (cl u)) hαne).1.1
      refine ⟨⟨hcone, ?_⟩, ⟨hcone, ?_⟩⟩
      · rw [(hslot_inv _).1]; exact hαS _ (hcl_mem u)
      · rw [(hslot_inv _).2, ite_eq_left h1, ite_eq_right h2, one_mul, div_mul_cancel₀ _ hαne]
        exact hβS _ (hcl_mem u)
  · by_cases h2 : σ.2 = τ.2
    · have hwx1 : wx.1 = f1SkyConeSlot τ x / wx.2.2 := by
        have h := (hslot_inv wx).2
        rw [(s3SkyCone_atlas.2.1 σ x hxσ).2, ite_eq_right h1, ite_eq_left h2, mul_one] at h
        exact (eq_div_iff (s3SlitPlane_ne_zero hlamx)).mpr h.symm
      have hwy1 : wy.1 = f1SkyConeSlot τ y / wy.2.2 := by
        have h := (hslot_inv wy).2
        rw [(s3SkyCone_atlas.2.1 σ y hyσ).2, ite_eq_right h1, ite_eq_left h2, mul_one] at h
        exact (eq_div_iff (s3SlitPlane_ne_zero hlamy)).mpr h.symm
      let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
      have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
      have hcl_mem : ∀ u : ℝ, cl u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hcl0 : cl 0 = 0 := by norm_num [cl]
      have hcl1 : cl 1 = 1 := by norm_num [cl]
      let γ' : ℝ → F1QuadricPt := fun u =>
        f1SkyConeChartInv σ
          (β (cl u) / α (cl u), ((1 - u : ℝ) : ℂ) * wx.2.1 + (u : ℂ) * wy.2.1, α (cl u))
      refine ⟨γ', ?_, ?_, ?_, ?_⟩
      · exact (s3ChartInv_continuous σ).comp
          (((hβc.comp hcl_c).div (hαc.comp hcl_c) fun u => s3SlitPlane_ne_zero (hαS _ (hcl_mem u))).prodMk
            ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
                (Complex.continuous_ofReal.mul continuous_const)).prodMk (hαc.comp hcl_c)))
      · simp only [γ', sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
          hcl0, hα0, hβ0, ← hwx1]
        exact (s3SkyCone_atlas.2.1 σ x hxσ).2
      · simp only [γ', sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add,
          hcl1, hα1, hβ1, ← hwy1]
        exact (s3SkyCone_atlas.2.1 σ y hyσ).2
      · intro u _
        have hαne := s3SlitPlane_ne_zero (hαS _ (hcl_mem u))
        have hcone := (s3SkyCone_atlas.2.2.1 σ
          (β (cl u) / α (cl u), ((1 - u : ℝ) : ℂ) * wx.2.1 + (u : ℂ) * wy.2.1, α (cl u)) hαne).1.1
        refine ⟨⟨hcone, ?_⟩, ⟨hcone, ?_⟩⟩
        · rw [(hslot_inv _).1]; exact hαS _ (hcl_mem u)
        · rw [(hslot_inv _).2, ite_eq_right h1, ite_eq_left h2, mul_one, div_mul_cancel₀ _ hαne]
          exact hβS _ (hcl_mem u)
    · have hwx_prod : wx.1 * wx.2.1 * wx.2.2 = f1SkyConeSlot τ x := by
        have h := (hslot_inv wx).2
        rw [(s3SkyCone_atlas.2.1 σ x hxσ).2, ite_eq_right h1, ite_eq_right h2] at h
        exact h.symm
      have hwy_prod : wy.1 * wy.2.1 * wy.2.2 = f1SkyConeSlot τ y := by
        have h := (hslot_inv wy).2
        rw [(s3SkyCone_atlas.2.1 σ y hyσ).2, ite_eq_right h1, ite_eq_right h2] at h
        exact h.symm
      have hwx1_ne : wx.1 ≠ 0 := fun h0 =>
        s3SlitPlane_ne_zero hmux (by rw [← hwx_prod, h0, zero_mul, zero_mul])
      have hwy1_ne : wy.1 ≠ 0 := fun h0 =>
        s3SlitPlane_ne_zero hmuy (by rw [← hwy_prod, h0, zero_mul, zero_mul])
      have hwx2 : wx.2.1 = f1SkyConeSlot τ x / (wx.1 * wx.2.2) := by
        rw [eq_div_iff (mul_ne_zero hwx1_ne (s3SlitPlane_ne_zero hlamx))]
        linear_combination hwx_prod
      have hwy2 : wy.2.1 = f1SkyConeSlot τ y / (wy.1 * wy.2.2) := by
        rw [eq_div_iff (mul_ne_zero hwy1_ne (s3SlitPlane_ne_zero hlamy))]
        linear_combination hwy_prod
      obtain ⟨ζ, hζc, hζ0, hζ1, hζne⟩ := s3PathCStar hwx1_ne hwy1_ne
      let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
      have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
      have hcl_mem : ∀ u : ℝ, cl u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hcl0 : cl 0 = 0 := by norm_num [cl]
      have hcl1 : cl 1 = 1 := by norm_num [cl]
      let γ' : ℝ → F1QuadricPt := fun u =>
        f1SkyConeChartInv σ (ζ (cl u), β (cl u) / (ζ (cl u) * α (cl u)), α (cl u))
      refine ⟨γ', ?_, ?_, ?_, ?_⟩
      · exact (s3ChartInv_continuous σ).comp
          ((hζc.comp hcl_c).prodMk
            (((hβc.comp hcl_c).div ((hζc.comp hcl_c).mul (hαc.comp hcl_c)) fun u =>
                mul_ne_zero (hζne _ (hcl_mem u)) (s3SlitPlane_ne_zero (hαS _ (hcl_mem u)))).prodMk
              (hαc.comp hcl_c)))
      · simp only [γ', hcl0, hζ0, hα0, hβ0, ← hwx2]
        exact (s3SkyCone_atlas.2.1 σ x hxσ).2
      · simp only [γ', hcl1, hζ1, hα1, hβ1, ← hwy2]
        exact (s3SkyCone_atlas.2.1 σ y hyσ).2
      · intro u _
        have hαne := s3SlitPlane_ne_zero (hαS _ (hcl_mem u))
        have hζne' := hζne _ (hcl_mem u)
        have hcone := (s3SkyCone_atlas.2.2.1 σ
          (ζ (cl u), β (cl u) / (ζ (cl u) * α (cl u)), α (cl u)) hαne).1.1
        refine ⟨⟨hcone, ?_⟩, ⟨hcone, ?_⟩⟩
        · rw [(hslot_inv _).1]; exact hαS _ (hcl_mem u)
        · rw [(hslot_inv _).2, ite_eq_right h1, ite_eq_right h2]
          have hmul : ζ (cl u) * (β (cl u) / (ζ (cl u) * α (cl u))) * α (cl u) = β (cl u) := by
            field_simp [hζne', hαne]
          rw [hmul]; exact hβS _ (hcl_mem u)

private theorem s3SkyCone_localSystems :
    (∀ x ∈ f1SkyConeSet, ∃ I : F1ConeCoverIdx, x ∈ f1SkyConeSlitDom I) ∧
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) ∧
    f1IsConeLocalSystem f1TrivialConeLocalSystem ∧
    (∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystem g →
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h) ∧
    (∀ g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystem g₁ → f1IsConeLocalSystem g₂ →
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso g₁ g₂ h) ∧
    (∀ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
      ∃! c : ℂ, c ≠ 0 ∧ ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h I x = c) ∧
    (∀ c : ℂ, c ≠ 0 →
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem (fun _ _ => c)) ∧
    (∀ (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ)
      (h : F1ConeCoverIdx → F1QuadricPt → ℂ),
      q₀ ∈ f1SkyConeSlitDom I₀ →
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
      f1PreservesConeFrame I₀ q₀ v₀ h →
      ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h I x = 1) := by
  let pStar : F1QuadricPt := (Complex.I, Complex.I, Complex.I, Complex.I)
  have hpStar_cone : pStar ∈ f1SkyConeSet :=
    ⟨fun h => Complex.I_ne_zero (congrArg Prod.fst h), rfl⟩
  have hpStar_mem : ∀ I : F1ConeCoverIdx, pStar ∈ f1SkyConeSlitDom I := by
    rintro ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> simp [pStar, f1SkyConeSlitDom, hpStar_cone, f1SkyConeSlot, f1SlitPlane]
  let I0 : F1ConeCoverIdx := ((false, false), false)
  have htriv_all : ∀ g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystem g →
      ∃ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso g f1TrivialConeLocalSystem h := by
    intro g hg
    -- Prove g I J is constant equal to g I J pStar on U_I ∩ U_J for ALL I, J!
    have hconst_ne : ∀ I J : F1ConeCoverIdx, I.1 ≠ J.1 →
        ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J, g I J x = g I J pStar := by
      intro I J hne x hx
      obtain ⟨γ, hγc, hγ0, hγ1, hγS⟩ := s3SlitDom_inter_pathConn hne hx ⟨hpStar_mem I, hpStar_mem J⟩
      have heq := s3LocallyConstant_of_path (hg.1 I J) hγc hγS
      rw [hγ0, hγ1] at heq; exact heq.symm
    have hconst_all : ∀ I J : F1ConeCoverIdx,
        ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J, g I J x = g I J pStar := by
      intro I J x hx
      by_cases h1 : I.1 ≠ J.1
      · exact hconst_ne I J h1 x hx
      · push Not at h1
        -- Same chart σ: deform (z₁, z₂) → (1, 1) keeping λ fixed so x' enters another chart K!
        rcases I with ⟨σ, s⟩; rcases J with ⟨σ', s'⟩
        dsimp only at h1; subst h1
        have hxdom : x ∈ f1SkyConeChartDom σ := ⟨hx.1.1, s3SlitPlane_ne_zero hx.1.2⟩
        let w := f1SkyConeChartCoord σ x
        have hw_slot : w.2.2 = f1SkyConeSlot σ x := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
        let γ : ℝ → F1QuadricPt := fun u =>
          f1SkyConeChartInv σ
            (((1 - u : ℝ) : ℂ) * w.1 + (u : ℂ), ((1 - u : ℝ) : ℂ) * w.2.1 + (u : ℂ), w.2.2)
        have hγc : Continuous γ := (s3ChartInv_continuous σ).comp
          ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
              Complex.continuous_ofReal).prodMk
            ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
                Complex.continuous_ofReal).prodMk continuous_const))
        have hγS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            γ u ∈ f1SkyConeSlitDom (σ, s) ∩ f1SkyConeSlitDom (σ, s') := fun u _ => by
          have hcone := (s3SkyCone_atlas.2.2.1 σ
            (((1 - u : ℝ) : ℂ) * w.1 + (u : ℂ), ((1 - u : ℝ) : ℂ) * w.2.1 + (u : ℂ), w.2.2)
            (s3SlitPlane_ne_zero (hw_slot ▸ hx.1.2))).1.1
          have hsl : f1SkyConeSlot σ (γ u) = f1SkyConeSlot σ x := by
            rw [← hw_slot]; rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
          exact ⟨⟨hcone, hsl ▸ hx.1.2⟩, ⟨hcone, hsl ▸ hx.2.2⟩⟩
        have hstep1 : g (σ, s) (σ, s') (γ 1) = g (σ, s) (σ, s') x := by
          have h0 : γ 0 = x := by
            simp only [γ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero]
            exact (s3SkyCone_atlas.2.1 σ x hxdom).2
          rw [← h0]; exact s3LocallyConstant_of_path (hg.1 (σ, s) (σ, s')) hγc hγS
        let x' : F1QuadricPt := γ 1
        let K : F1ConeCoverIdx := ((!σ.1, σ.2), s)
        have hσK : σ ≠ K.1 := fun h => by
          have h1' := congrArg Prod.fst h; cases hσ1 : σ.1 <;> simp [K, hσ1] at h1'
        have hx'K : x' ∈ f1SkyConeSlitDom K := by
          have hx'cone := (hγS 1 ⟨zero_le_one, le_refl 1⟩).1.1
          refine ⟨hx'cone, ?_⟩
          have hslotK : f1SkyConeSlot K.1 x' = f1SkyConeSlot σ x := by
            rw [← hw_slot]; rcases σ with ⟨_ | _, _ | _⟩ <;> simp [K, x', γ, f1SkyConeSlot, f1SkyConeChartInv]
          rw [hslotK]; exact hx.1.2
        have hx'mem : x' ∈ f1SkyConeSlitDom (σ, s) ∩ f1SkyConeSlitDom (σ, s') :=
          hγS 1 ⟨zero_le_one, le_refl 1⟩
        have hcoc1 := hg.2.2.2 (σ, s) (σ, s') K x' ⟨hx'mem, hx'K⟩
        have hcoc2 := hg.2.2.2 (σ, s) (σ, s') K pStar ⟨⟨hpStar_mem _, hpStar_mem _⟩, hpStar_mem _⟩
        rw [hconst_ne (σ, s) K hσK x' ⟨hx'mem.1, hx'K⟩,
            hconst_ne (σ, s') K hσK x' ⟨hx'mem.2, hx'K⟩] at hcoc1
        have hneK : g (σ, s') K pStar ≠ 0 := hg.2.1 (σ, s') K pStar ⟨hpStar_mem _, hpStar_mem _⟩
        have hx'eq : g (σ, s) (σ, s') x' = g (σ, s) (σ, s') pStar :=
          mul_right_cancel₀ hneK (hcoc1.trans hcoc2.symm)
        exact hstep1.symm.trans hx'eq
    refine ⟨fun I _ => g I I0 pStar, fun I _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩,
      fun I _ _ => hg.2.1 I I0 pStar ⟨hpStar_mem I, hpStar_mem I0⟩, fun I J x hx => ?_⟩
    unfold f1TrivialConeLocalSystem
    rw [mul_one, hconst_all I J x hx]
    exact (hg.2.2.2 I J I0 pStar ⟨⟨hpStar_mem I, hpStar_mem J⟩, hpStar_mem I0⟩).symm
  have haut : ∀ h : F1ConeCoverIdx → F1QuadricPt → ℂ,
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h →
      ∃! c : ℂ, c ≠ 0 ∧ ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h I x = c := by
    intro h hh
    refine ⟨h I0 pStar, ⟨hh.2.1 I0 pStar (hpStar_mem I0), fun I x hx => ?_⟩, ?_⟩
    · obtain ⟨γ, hγc, hγ0, hγ1, hγS⟩ := s3SlitDom_pathConn I hx (hpStar_mem I)
      have h1 := s3LocallyConstant_of_path (hh.1 I) hγc hγS
      rw [hγ0, hγ1] at h1
      have h2 := hh.2.2 I I0 pStar ⟨hpStar_mem I, hpStar_mem I0⟩
      simp only [f1TrivialConeLocalSystem, mul_one, one_mul] at h2
      exact h1.symm.trans h2
    · rintro c ⟨_, hc⟩
      exact (hc I0 pStar (hpStar_mem I0)).symm
  refine ⟨?_, ?_, ?_, htriv_all, ?_, haut, ?_, ?_⟩
  · intro x hx
    obtain ⟨σ, hσ⟩ := s3SkyCone_atlas.1 x hx
    have hne : f1SkyConeSlot σ x ≠ 0 := hσ.2
    by_cases h0 : f1SkyConeSlot σ x ∈ f1SlitPlane false
    · exact ⟨(σ, false), hx, h0⟩
    · refine ⟨(σ, true), hx, ?_⟩
      simp only [f1SlitPlane, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, not_not] at h0 ⊢
      rintro ⟨him, hge⟩
      exact hne (Complex.ext (le_antisymm h0.2 hge) him)
  · refine ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by simp [f1CalibratedConePt]⟩, ?_⟩
    simp [f1CalibratedConePt, f1SkyConeSlot, f1SlitPlane]
  · refine ⟨fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩,
      fun _ _ _ _ => one_ne_zero, fun _ _ _ => rfl, fun _ _ _ _ _ => mul_one 1⟩
  · intro g1 g2 hg1 hg2
    obtain ⟨h1, hh1⟩ := htriv_all g1 hg1
    obtain ⟨h2, hh2⟩ := htriv_all g2 hg2
    refine ⟨fun I x => h1 I x * (h2 I x)⁻¹, fun I x hx => ?_,
      fun I x hx => mul_ne_zero (hh1.2.1 I x hx) (inv_ne_zero (hh2.2.1 I x hx)),
      fun I J x hx => ?_⟩
    · obtain ⟨r1, hr1, hb1⟩ := hh1.1 I x hx
      obtain ⟨r2, hr2, hb2⟩ := hh2.1 I x hx
      exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hdist => by
        dsimp only
        rw [hb1 y hy (lt_of_lt_of_le hdist (min_le_left _ _)),
            hb2 y hy (lt_of_lt_of_le hdist (min_le_right _ _))]⟩
    · have e1 := hh1.2.2 I J x hx
      have e2 := hh2.2.2 I J x hx
      simp only [f1TrivialConeLocalSystem, mul_one] at e1 e2
      have h2I := hh2.2.1 I x hx.1
      have h2J := hh2.2.1 J x hx.2
      calc
        h1 I x * (h2 I x)⁻¹ * g2 I J x
            = g1 I J x * h1 J x * ((h2 I x)⁻¹ * g2 I J x) := by rw [e1]; ring
        _ = g1 I J x * (h1 J x * (h2 J x)⁻¹) := by
              have hinv : (h2 I x)⁻¹ * g2 I J x = (h2 J x)⁻¹ := by
                rw [inv_mul_eq_iff_eq_mul₀ h2I, e2, mul_assoc, mul_inv_cancel₀ h2J, mul_one]
              rw [hinv]; ring
  · intro c hc
    exact ⟨fun _ _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ _ => hc,
      fun _ _ _ _ => by simp [f1TrivialConeLocalSystem]⟩
  · intro I₀ q₀ v₀ h hq₀ hh hframe I x hx
    obtain ⟨c, ⟨_, hc⟩, _⟩ := haut h hh
    have hqeq : h I₀ q₀ = c := hc I₀ q₀ hq₀
    have hc1 : c = 1 := by
      have hm : c * v₀ = 1 * v₀ := by rw [← hqeq, one_mul]; exact hframe.2
      exact mul_right_cancel₀ hframe.1 hm
    exact (hc I x hx).trans hc1

private theorem s3PuncturedFiber_contrast :
    (∀ m : ℂ, m ≠ 0 → (f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle m) ↔ m = 1)) ∧
    ¬ f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle (-1)) := by
  have hiff : ∀ m : ℂ, m ≠ 0 → (f1IsPuncturedFiberTrivial (f1PuncturedFiberCocycle m) ↔ m = 1) := by
    intro m _
    constructor
    · rintro ⟨h, hlc, hne, hcoc⟩
      have hI0 : Complex.I ∈ f1SlitPlane false := by simp [f1SlitPlane]
      have hI1 : Complex.I ∈ f1SlitPlane true := by simp [f1SlitPlane]
      have hmI0 : -Complex.I ∈ f1SlitPlane false := by simp [f1SlitPlane]
      have hmI1 : -Complex.I ∈ f1SlitPlane true := by simp [f1SlitPlane]
      have heq0 : h false (-Complex.I) = h false Complex.I := by
        obtain ⟨γ, hγc, hγ0, hγ1, hγS⟩ := s3SlitPlane_pathConn false hI0 hmI0
        have := s3LocallyConstant_of_path (hlc false) hγc hγS
        rwa [hγ0, hγ1] at this
      have heq1 : h true (-Complex.I) = h true Complex.I := by
        obtain ⟨γ, hγc, hγ0, hγ1, hγS⟩ := s3SlitPlane_pathConn true hI1 hmI1
        have := s3LocallyConstant_of_path (hlc true) hγc hγS
        rwa [hγ0, hγ1] at this
      have htop := hcoc false true Complex.I ⟨hI0, hI1⟩
      have hbot := hcoc false true (-Complex.I) ⟨hmI0, hmI1⟩
      have hnot : ¬ ((1 : ℝ) < 0) := not_lt.mpr zero_le_one
      simp only [f1PuncturedFiberCocycle, Bool.false_eq_true, ↓reduceIte, Complex.I_im, zero_lt_one,
        Complex.neg_im, Left.neg_pos_iff, hnot, one_mul] at htop hbot
      rw [heq0, heq1] at hbot
      have hm1 : m * h true Complex.I = 1 * h true Complex.I := by rw [← htop, one_mul, hbot]
      exact mul_right_cancel₀ (hne true Complex.I hI1) hm1
    · intro hm1; subst hm1
      refine ⟨fun _ _ => 1, fun _ _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩,
        fun _ _ _ => one_ne_zero, fun s t z _ => ?_⟩
      cases s <;> cases t <;> simp [f1PuncturedFiberCocycle]
  exact ⟨hiff, fun h => by
    have h1 := (hiff (-1) (by norm_num)).mp h
    norm_num at h1⟩

/-! ### Main Theorem -/

/-- Complete proof of Appendix F.4 fixed-object structured quantization uniqueness and
Proposition F.3 supported simple point objects on complete skies from `T_f_1`. -/
theorem S_f_3_fixed_quantization_and_sky_points_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_f_3_fixed_quantization_and_sky_points_v1 :=
  ⟨s3NormUnitInv_props hF1,
   s3Euler_uniqueness hF1,
   s3StructuredLocalAuto_unique hF1,
   s3StructuredAtlas_transport hF1,
   s3StructuredAuto_witness hF1,
   s3SkyCone_atlas,
   s3SkyCone_homotopy,
   s3SkyCone_localSystems,
   s3PuncturedFiber_contrast⟩

end ProjectiveTwistorEinsteinGerms.Cards
