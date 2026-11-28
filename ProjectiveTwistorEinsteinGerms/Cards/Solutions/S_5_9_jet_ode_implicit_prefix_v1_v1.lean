module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-D Shared Engine (`T_5_9_jet_ode_implicit_prefix_v1`)

Proves all 7 clauses of the finite-jet propagation engine over `k5LocIdeal S U (D + 1)`:
1. Algebraic closure (`+`, `-`, `*`, scalar inverse, matrix inverse) via Leibniz rule and
   sheaf locality of `k5LocIdeal`.
2. Spatial derivative `k5PD` commutation via `T_6_jet_coeff_spatial_deriv` and `T_5_ideal_calculus`.
3. Fixed-map pullback (induction on `m`) and moving-argument composition (induction on `N` using
   the 1-step `∂_ε` chain rule).
4. Analytic implicit function via the `HasStrictFDerivAt` perturbation identity and induction on `L ≤ N`.
5. Small-time analytic ODE around `t = 0` via lexicographic `(l, j)` induction using Schwarz symmetry.
6. Real-segment zero-linearization Banach path ODE via `ContinuousLinearMap` commutation with
   `VolterraPrimitive.primitiveCLM` and `ContinuousMap.evalCLM`.
7. Radial Euler frame ODE at `0` via the exact `k5PD` Euler commutator identity.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude AnalyticRadialLift Metric Set Filter
open scoped Topology BigOperators Matrix

/-! ## Section 0: Core `ampTaylorCoeff` & `k5LocIdeal` helpers -/

private abbrev JetIdealEq {p : ℕ} (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (N D : ℕ)
    (f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ) : Prop :=
  ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l) ∈ k5LocIdeal S U (D + 1)

private theorem p59_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v + g v) u :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v - g v) u :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v * g v) u :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_anOn_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Set E} {f g : E → F}
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g W) :
    AnalyticOnNhd ℂ (fun v => f v - g v) W :=
  fun u hu => p59_an_sub (hf u hu) (hg u hu)

private theorem p59_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} {u : E} (s : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (p59_an_add h1 h2).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem p59_an_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {u : E} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∏ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (p59_an_mul h1 h2).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.prod_insert ha]

private theorem p59_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {u : E} {f : E → Fin m → ℂ} (hf : ∀ i : Fin m, AnalyticAt ℂ (fun v => f v i) u) :
    AnalyticAt ℂ f u := by
  refine (p59_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : Fin m => ℂ) i (1 : ℂ))
    fun i _ => p59_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem p59_an_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hg : AnalyticAt ℂ g (f u)) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_an_pow_id (n : ℕ) (z : ℂ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) z :=
  (analyticAt_id.pow n).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_an_proj {m : ℕ} (i : Fin m) (x : Fin m → ℂ) :
    AnalyticAt ℂ (fun y : Fin m → ℂ => y i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem p59_an_snd_proj {m : ℕ} (i : Fin m) (u : ℂ × (Fin m → ℂ)) :
    AnalyticAt ℂ (fun q : ℂ × (Fin m → ℂ) => q.2 i) u :=
  p59_an_comp (p59_an_proj i u.2) analyticAt_snd

private theorem p59_jetCoeff_trunc_self (hTrunc : T_6_jet_coeff_trunc_formula)
    (f : ℂ → ℂ) (l : ℕ) : jetCoeff l (jetTrunc l f) l = ampTaylorCoeff f l := by
  rw [hTrunc l f l]; simp

private theorem p59_ideal_analytic (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    AnalyticOnNhd ℂ f U :=
  ((hId p S U hU).1 f).1 (hCalc.2.2.2.2.1 p S U hU f (Nat.zero_le m) hf)

private theorem p59_ideal_vanish (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ ls : List (Fin p), ls.length < m →
      (∀ i ∈ ls, i ∈ S) → ls.foldr k5PD f x = 0 :=
  (hCalc.1 p S U hU m f (p59_ideal_analytic hCalc hId hU hf)).1 hf

private theorem p59_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem p59_ideal_finset_sum (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) (m : ℕ)
    {ι : Type*} (s : Finset ι) (F : ι → (Fin p → ℂ) → ℂ)
    (hF : ∀ t ∈ s, F t ∈ k5LocIdeal S U m) :
    (fun x => ∑ t ∈ s, F t x) ∈ k5LocIdeal S U m := by
  classical
  obtain ⟨_, _, addSub, _, _, _, _, _, _, congr, _, _⟩ := hId p S U hU
  induction s using Finset.induction with
  | empty => simpa using p59_ideal_zero hU m
  | @insert t s' ht ih =>
    exact congr m _ _
      (addSub m _ _ (hF t (Finset.mem_insert_self t s'))
        (ih fun u hu => hF u (Finset.mem_insert_of_mem hu))).1
      fun _ _ => by simp [Finset.sum_insert ht]

private theorem p59_ampTaylorCoeff_zero (f : ℂ → ℂ) : ampTaylorCoeff f 0 = f 0 := by
  simp [ampTaylorCoeff]

private theorem p59_ampTaylorCoeff_succ (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff f (k + 1) = ((k + 1 : ℂ))⁻¹ * ampTaylorCoeff (deriv f) k := by
  simp only [ampTaylorCoeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv, smul_eq_mul]
  ring

private theorem p59_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  simp only [ampTaylorCoeff]
  rw [hfg.iteratedDeriv_eq]

private theorem p59_ampTaylorCoeff_sub_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  have hfg : AnalyticAt ℂ (fun ε => f ε - g ε) 0 := p59_an_sub hf hg
  have hadd : (fun ε => (f ε - g ε) + g ε) = f := funext fun ε => sub_add_cancel (f ε) (g ε)
  have h1 := (hRing l (fun ε => f ε - g ε) g hfg hg).1
  rw [hadd] at h1
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [(hBasic l).1, p59_jetCoeff_trunc_self hTrunc, p59_jetCoeff_trunc_self hTrunc,
    p59_jetCoeff_trunc_self hTrunc] at h2
  linear_combination h2.symm

private theorem p59_ampTaylorCoeff_add_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) l = ampTaylorCoeff f l + ampTaylorCoeff g l := by
  have h1 := (hRing l f g hf hg).1
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [(hBasic l).1, p59_jetCoeff_trunc_self hTrunc, p59_jetCoeff_trunc_self hTrunc,
    p59_jetCoeff_trunc_self hTrunc] at h2
  exact h2

private theorem p59_ampTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (l : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) l = c * ampTaylorCoeff f l := by
  simp only [ampTaylorCoeff, smul_eq_mul]
  have h : iteratedDeriv l (fun ε => c * f ε) 0 = c * iteratedDeriv l f 0 := by
    have hsm : (fun ε => c * f ε) = c • f := funext fun _ => rfl
    rw [hsm]
    exact iteratedDeriv_const_smul_field (n := l) c (f := f) (x := (0 : ℂ))
  rw [h]; ring

private theorem p59_ampTaylorCoeff_mul_cauchy
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε * g ε) l =
      ∑ i ∈ Finset.range (l + 1), ampTaylorCoeff f i * ampTaylorCoeff g (l - i) := by
  have hcf : ContDiffAt ℂ l f 0 := (hf.contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le le_top
  have hcg : ContDiffAt ℂ l g 0 := (hg.contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le le_top
  have hmul : iteratedDeriv l (fun ε => f ε * g ε) 0 =
      ∑ i ∈ Finset.range (l + 1),
        (l.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (l - i) g 0 := by
    have hfg : (fun ε => f ε * g ε) = f * g := funext fun _ => rfl
    rw [hfg]
    exact iteratedDeriv_mul hcf hcg
  simp only [ampTaylorCoeff, smul_eq_mul, hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (l.choose i : ℂ) * (i.factorial : ℂ) * ((l - i).factorial : ℂ) = (l.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
  have hne1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hne2 : ((l - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - i))
  have hne3 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hne1, hne2, hne3]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (l - i) g 0) * hch

private theorem p59_ampTaylorCoeff_sum
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => ∑ i ∈ s, f i ε) l = ∑ i ∈ s, ampTaylorCoeff (f i) l := by
  classical
  induction s using Finset.induction with
  | empty => simp [ampTaylorCoeff]
  | @insert a t ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, AnalyticAt ℂ (f i) 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_an : AnalyticAt ℂ (fun ε => ∑ i ∈ t, f i ε) 0 :=
      p59_an_finset_sum t f hft
    have hrew : (fun ε => ∑ i ∈ insert a t, f i ε) = fun ε => f a ε + ∑ i ∈ t, f i ε :=
      funext fun ε => Finset.sum_insert ha
    rw [hrew, p59_ampTaylorCoeff_add_lin hTrunc hRing hBasic hfa hsum_an l,
      ih hft, Finset.sum_insert ha]

private theorem p59_iteratedDeriv_pow (k : ℕ) :
    ∀ (M : ℕ) (ε : ℂ),
      iteratedDeriv k (fun z : ℂ => z ^ M) ε = (Nat.descFactorial M k : ℂ) * ε ^ (M - k) := by
  induction k with
  | zero => intro M ε; simp
  | succ k ih =>
    intro M ε
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun z : ℂ => z ^ M) =
        fun z : ℂ => (Nat.descFactorial M k : ℂ) * z ^ (M - k) :=
      funext fun z => ih M z
    rw [hfun]
    have hd : HasDerivAt (fun z : ℂ => (Nat.descFactorial M k : ℂ) * z ^ (M - k))
        ((Nat.descFactorial M k : ℂ) * (((M - k : ℕ) : ℂ) * ε ^ (M - k - 1))) ε :=
      (hasDerivAt_pow (M - k) ε).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul]
    have hsub : M - k - 1 = M - (k + 1) := by omega
    rw [hsub]; ring

private theorem p59_ampTaylorCoeff_pow_mul (M : ℕ) (c : ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε : ℂ => ε ^ M * c) k = if k = M then c else 0 := by
  have hrew : (fun ε : ℂ => ε ^ M * c) = fun ε => c * ε ^ M := funext fun ε => mul_comm _ _
  rw [hrew, p59_ampTaylorCoeff_const_mul]
  simp only [ampTaylorCoeff, p59_iteratedDeriv_pow, smul_eq_mul]
  by_cases hkm : k = M
  · subst hkm
    simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hne]
  · simp only [hkm, ↓reduceIte]
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hne : M - k ≠ 0 := by omega
      rw [zero_pow hne, mul_zero, mul_zero, mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul, mul_zero, mul_zero]

private theorem p59_slice_eps_analytic {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ} (hr : 0 < r)
    {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U))
    {x : Fin p → ℂ} (hx : x ∈ U) : AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x))
    (hf (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)

private theorem p59_ampTaylorCoeff_analytic_on
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hOsg : T_holo_osgood)
    {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x => ampTaylorCoeff (fun ε => f (ε, x)) l) U := by
  have hHol := (hSpD (Fin p → ℂ) U r f l hU hr hf).1 l
  have heq : (fun x => ampTaylorCoeff (fun ε => f (ε, x)) l) =
      fun x => jetCoeff l (jetTrunc l (fun ε => f (ε, x))) l :=
    funext fun x => (p59_jetCoeff_trunc_self hTrunc (fun ε => f (ε, x)) l).symm
  rw [heq]
  exact hOsg (Fin p → ℂ) U _ hU hHol

private theorem p59_ampTaylorCoeff_k5PD_comm
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U))
    (l : ℕ) (j : Fin p) {x : Fin p → ℂ} (hx : x ∈ U) :
    k5PD j (fun y => ampTaylorCoeff (fun ε => f (ε, y)) l) x =
      ampTaylorCoeff (fun ε => k5PD j (fun y => f (ε, y)) x) l := by
  have hCom := (hSpD (Fin p → ℂ) U r f l hU hr hf).2 1 x hx
    (fun _ : Fin 1 => Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ)) l
  simp only [iteratedFDeriv_one_apply] at hCom
  have hfun : (fun y => jetCoeff l (jetTrunc l (fun ε => f (ε, y))) l) =
      fun y => ampTaylorCoeff (fun ε => f (ε, y)) l :=
    funext fun y => p59_jetCoeff_trunc_self hTrunc (fun ε => f (ε, y)) l
  rw [hfun, p59_jetCoeff_trunc_self hTrunc] at hCom
  exact hCom

private theorem p59_deriv_eps_analytic_on {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
    (hU : IsOpen U) {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) :
    AnalyticOnNhd ℂ (fun u : ℂ × (Fin p → ℂ) => deriv (fun ε => f (ε, u.2)) u.1) (ball 0 r ×ˢ U) := by
  intro u hu
  have hFd := (hf u hu).fderiv
  have hcomp := ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : Fin p → ℂ))).analyticAt _).comp hFd
  refine hcomp.congr ?_
  filter_upwards [(isOpen_ball.prod hU).mem_nhds hu] with w hw
  have hslice : HasDerivAt (fun ε : ℂ => (ε, w.2)) ((1 : ℂ), (0 : Fin p → ℂ)) w.1 :=
    (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
  have hd : HasDerivAt (fun ε : ℂ => f (ε, w.2)) (fderiv ℂ f w ((1 : ℂ), (0 : Fin p → ℂ))) w.1 :=
    (hf w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt w.1 hslice
  exact hd.deriv.symm

private theorem p59_k5PD_analytic_on {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
    (hU : IsOpen U) {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (j : Fin p) :
    AnalyticOnNhd ℂ (fun u : ℂ × (Fin p → ℂ) => k5PD j (fun y => f (u.1, y)) u.2) (ball 0 r ×ˢ U) := by
  intro u hu
  have hFd := (hf u hu).fderiv
  have hcomp := ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : ℂ), Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))).analyticAt _).comp hFd
  refine hcomp.congr ?_
  filter_upwards [(isOpen_ball.prod hU).mem_nhds hu] with w hw
  have hslice : HasFDerivAt (fun y : Fin p → ℂ => (w.1, y))
      ((0 : (Fin p → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (Fin p → ℂ))) w.2 :=
    (hasFDerivAt_const (𝕜 := ℂ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) w.2)
  have h1 := ((hf w hw).differentiableAt.hasFDerivAt.comp w.2 hslice).fderiv
  have hv := congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) h1
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, k5PD] using hv.symm

private theorem p59_k5PD_comm_analytic {p : ℕ} {U : Set (Fin p → ℂ)} (_hU : IsOpen U)
    {f : (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (i j : Fin p) {x : Fin p → ℂ} (hx : x ∈ U) :
    k5PD i (k5PD j f) x = k5PD j (k5PD i f) x := by
  have hsym := (hf x hx).contDiffAt (n := (⊤ : WithTop ℕ∞)) |>.isSymmSndFDerivAt (by simp)
  have hpair : ∀ (a b : Fin p), k5PD a (k5PD b f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ))
        (Pi.single (M := fun _ : Fin p => ℂ) b (1 : ℂ)) := by
    intro a b
    have hDiff : DifferentiableAt ℂ (fderiv ℂ f) x := (hf x hx).fderiv.differentiableAt
    have hcomp := (ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (M := fun _ : Fin p => ℂ) b (1 : ℂ))).hasFDerivAt.comp x hDiff.hasFDerivAt
    exact congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ =>
      L (Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ))) hcomp.fderiv
  rw [hpair i j, hpair j i]
  exact hsym.eq _ _

private theorem p59_foldr_k5PD_analytic {p : ℕ} {U : Set (Fin p → ℂ)} (_hU : IsOpen U)
    (L : List (Fin p)) : ∀ {f : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ (L.foldr k5PD f) U := by
  induction L with
  | nil => intro f hf; exact hf
  | cons i rest ih =>
    intro f hf x hx
    exact ((ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ))).analyticAt _).comp (ih hf x hx).fderiv

private theorem p59_foldr_k5PD_swap {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (L : List (Fin p)) (a : Fin p) : ∀ {f : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ f U →
      ∀ x ∈ U, (L.foldr k5PD (k5PD a f)) x = k5PD a (L.foldr k5PD f) x := by
  induction L with
  | nil => intro _ _ _ _; rfl
  | cons i rest ih =>
    intro f hf x hx
    have hrest_eq : Set.EqOn (rest.foldr k5PD (k5PD a f)) (k5PD a (rest.foldr k5PD f)) U :=
      fun y hy => ih hf y hy
    have h1 : k5PD i (rest.foldr k5PD (k5PD a f)) x = k5PD i (k5PD a (rest.foldr k5PD f)) x :=
      congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ)))
        (hrest_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
    exact h1.trans (p59_k5PD_comm_analytic hU (p59_foldr_k5PD_analytic hU rest hf) i a hx)

private theorem p59_foldr_k5PD_extract {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (a : Fin p) (L : List (Fin p)) (ha : a ∈ L) :
    ∃ L' : List (Fin p), L'.length + 1 = L.length ∧ (∀ i ∈ L', i ∈ L) ∧
      ∀ {f : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ f U →
        ∀ x ∈ U, L.foldr k5PD f x = L'.foldr k5PD (k5PD a f) x := by
  induction L with
  | nil => simp at ha
  | cons i rest ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · refine ⟨rest, by simp, fun j hj => List.mem_cons_of_mem _ hj, fun {f} hf x hx => ?_⟩
      exact (p59_foldr_k5PD_swap hU rest a hf x hx).symm
    · obtain ⟨L', hlen, hsub, heq⟩ := ih hmem
      refine ⟨i :: L', by simp [hlen], fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub j hj'),
        fun {f} hf x hx => ?_⟩
      have hrest : Set.EqOn (rest.foldr k5PD f) (L'.foldr k5PD (k5PD a f)) U :=
        fun y hy => heq hf y hy
      exact congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ)))
        (hrest.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq

private theorem p59_jetIdeal_mono (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    {N₁ N₂ D₁ D₂ : ℕ} (hN : N₁ ≤ N₂) (hD : D₁ ≤ D₂)
    {f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ} (h : JetIdealEq S U N₂ D₂ f₁ f₂) :
    JetIdealEq S U N₁ D₁ f₁ f₂ :=
  fun l hl => hCalc.2.2.2.2.1 p S U hU _ (Nat.succ_le_succ hD) (h l (hl.trans hN))

/-! ## Section 1: Clause 1 (Algebraic closure: ring, scalar inverse, matrix inverse) -/

private theorem p59_clause1_ring
    (hId : T_5_ideal_calculus) (hSpD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hr : 0 < r)
    {f₁ f₂ g₁ g₂ : ℂ × (Fin p → ℂ) → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U)) (hf₂ : AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U))
    (hg₁ : AnalyticOnNhd ℂ g₁ (ball 0 r ×ˢ U)) (hg₂ : AnalyticOnNhd ℂ g₂ (ball 0 r ×ˢ U))
    (hf : JetIdealEq S U N D f₁ f₂) (hg : JetIdealEq S U N D g₁ g₂) :
    JetIdealEq S U N D (fun u => f₁ u + g₁ u) (fun u => f₂ u + g₂ u) ∧
    JetIdealEq S U N D (fun u => f₁ u - g₁ u) (fun u => f₂ u - g₂ u) ∧
    JetIdealEq S U N D (fun u => f₁ u * g₁ u) (fun u => f₂ u * g₂ u) := by
  obtain ⟨c0, _, addSub, mul, _, _, _, _, _, congr, _, _⟩ := hId p S U hU
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    refine congr (D + 1) _ _ (addSub (D + 1) _ _ (hf l hl) (hg l hl)).1 fun x hx => ?_
    have h1 := p59_ampTaylorCoeff_add_lin hTrunc hRing hBasic
      (p59_an_sub (p59_slice_eps_analytic hr hf₁ hx) (p59_slice_eps_analytic hr hf₂ hx))
      (p59_an_sub (p59_slice_eps_analytic hr hg₁ hx) (p59_slice_eps_analytic hr hg₂ hx)) l
    have hrew : (fun ε => (f₁ (ε, x) + g₁ (ε, x)) - (f₂ (ε, x) + g₂ (ε, x))) =
        fun ε => (f₁ (ε, x) - f₂ (ε, x)) + (g₁ (ε, x) - g₂ (ε, x)) := funext fun ε => by ring
    change ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l +
        ampTaylorCoeff (fun ε => g₁ (ε, x) - g₂ (ε, x)) l = _
    rw [hrew, h1]
  · intro l hl
    refine congr (D + 1) _ _ (addSub (D + 1) _ _ (hf l hl) (hg l hl)).2 fun x hx => ?_
    have h1 := p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
      (p59_an_sub (p59_slice_eps_analytic hr hf₁ hx) (p59_slice_eps_analytic hr hf₂ hx))
      (p59_an_sub (p59_slice_eps_analytic hr hg₁ hx) (p59_slice_eps_analytic hr hg₂ hx)) l
    have hrew : (fun ε => (f₁ (ε, x) - g₁ (ε, x)) - (f₂ (ε, x) - g₂ (ε, x))) =
        fun ε => (f₁ (ε, x) - f₂ (ε, x)) - (g₁ (ε, x) - g₂ (ε, x)) := funext fun ε => by ring
    change ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l -
        ampTaylorCoeff (fun ε => g₁ (ε, x) - g₂ (ε, x)) l = _
    rw [hrew, h1]
  · intro l hl
    have hsum : (fun x => ∑ i ∈ Finset.range (l + 1),
        (ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) i *
          ampTaylorCoeff (fun ε => g₁ (ε, x)) (l - i) +
        ampTaylorCoeff (fun ε => f₂ (ε, x)) i *
          ampTaylorCoeff (fun ε => g₁ (ε, x) - g₂ (ε, x)) (l - i))) ∈
        k5LocIdeal S U (D + 1) := by
      refine p59_ideal_finset_sum hId hU (D + 1) (Finset.range (l + 1)) _ fun i hi => ?_
      have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) i *
          ampTaylorCoeff (fun ε => g₁ (ε, x)) (l - i)) ∈ k5LocIdeal S U (D + 1) :=
        congr (D + 1) _ _
          (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ (hf i (hil.trans hl))
            ((c0 _).2 (p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU hr hg₁ (l - i))))
          fun _ _ => rfl
      have h2 : (fun x => ampTaylorCoeff (fun ε => f₂ (ε, x)) i *
          ampTaylorCoeff (fun ε => g₁ (ε, x) - g₂ (ε, x)) (l - i)) ∈ k5LocIdeal S U (D + 1) :=
        congr (D + 1) _ _
          (zero_add (D + 1) ▸ mul 0 (D + 1) _ _
            ((c0 _).2 (p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU hr hf₂ i))
            (hg (l - i) (by omega)))
          fun _ _ => rfl
      exact (addSub (D + 1) _ _ h1 h2).1
    refine congr (D + 1) _ _ hsum fun x hx => ?_
    have hf1x := p59_slice_eps_analytic hr hf₁ hx
    have hf2x := p59_slice_eps_analytic hr hf₂ hx
    have hg1x := p59_slice_eps_analytic hr hg₁ hx
    have hg2x := p59_slice_eps_analytic hr hg₂ hx
    have hrew : (fun ε => f₁ (ε, x) * g₁ (ε, x) - f₂ (ε, x) * g₂ (ε, x)) =
        fun ε => (f₁ (ε, x) - f₂ (ε, x)) * g₁ (ε, x) + f₂ (ε, x) * (g₁ (ε, x) - g₂ (ε, x)) :=
      funext fun ε => by ring
    rw [hrew, p59_ampTaylorCoeff_add_lin hTrunc hRing hBasic
      (p59_an_mul (p59_an_sub hf1x hf2x) hg1x) (p59_an_mul hf2x (p59_an_sub hg1x hg2x)) l,
      p59_ampTaylorCoeff_mul_cauchy (p59_an_sub hf1x hf2x) hg1x l,
      p59_ampTaylorCoeff_mul_cauchy hf2x (p59_an_sub hg1x hg2x) l,
      ← Finset.sum_add_distrib]

private theorem p59_matrix_det_analytic_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ a b, AnalyticOnNhd ℂ (fun u => A u a b) W) :
    AnalyticOnNhd ℂ (fun u => (A u).det) W := by
  intro u hu
  have hsum : AnalyticAt ℂ (fun v => ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, A v (σ i) i) u :=
    p59_an_finset_sum Finset.univ _ fun σ _ =>
      p59_an_mul analyticAt_const (p59_an_finset_prod Finset.univ _ fun i _ => hA (σ i) i u hu)
  refine hsum.congr (Filter.Eventually.of_forall fun v => ?_)
  simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]

private theorem p59_matrix_inv_analytic_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ a b, AnalyticOnNhd ℂ (fun u => A u a b) W)
    (hdet : ∀ u ∈ W, (A u).det ≠ 0) :
    ∀ a b, AnalyticOnNhd ℂ (fun u => (A u)⁻¹ a b) W := by
  intro a b u hu
  have hadj : AnalyticAt ℂ (fun v => (A v).adjugate a b) u := by
    rw [show (fun v => (A v).adjugate a b) = fun v => ((A v).updateRow b (Pi.single a 1)).det from
      funext fun v => Matrix.adjugate_apply (A v) a b]
    have hupd : ∀ i j, AnalyticOnNhd ℂ (fun v => ((A v).updateRow b (Pi.single a 1)) i j) W := by
      intro i j
      by_cases hib : i = b
      · subst hib; simpa [Matrix.updateRow_self] using analyticOnNhd_const
      · simpa [Matrix.updateRow_ne hib] using hA i j
    exact p59_matrix_det_analytic_on hupd u hu
  have hd_inv : AnalyticAt ℂ (fun v => ((A v).det)⁻¹) u :=
    (p59_matrix_det_analytic_on hA u hu).inv (hdet u hu)
  refine (hd_inv.mul hadj).congr (Filter.Eventually.of_forall fun v => ?_)
  simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

private theorem p59_clause1_matrix_inv
    (hId : T_5_ideal_calculus) (hSpD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    {p n : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hr : 0 < r)
    {A₁ A₂ : ℂ × (Fin p → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA₁ : ∀ a b, AnalyticOnNhd ℂ (fun u => A₁ u a b) (ball 0 r ×ˢ U))
    (hA₂ : ∀ a b, AnalyticOnNhd ℂ (fun u => A₂ u a b) (ball 0 r ×ˢ U))
    (h0 : ∀ x ∈ U, (A₁ (0, x)).det ≠ 0 ∧ A₁ (0, x) = A₂ (0, x))
    (hEq : ∀ a b, JetIdealEq S U N D (fun u => A₁ u a b) (fun u => A₂ u a b)) :
    ∀ a b, JetIdealEq S U N D (fun u => (A₁ u)⁻¹ a b) (fun u => (A₂ u)⁻¹ a b) := by
  intro a b l hl
  refine (hId p S U hU).2.2.2.2.2.2.2.2.2.2.2 (D + 1) _ fun x₀ hx₀ => ?_
  have hd1 := (p59_matrix_det_analytic_on hA₁ (0, x₀) ⟨mem_ball_self hr, hx₀⟩).continuousAt
  have hd2 := (p59_matrix_det_analytic_on hA₂ (0, x₀) ⟨mem_ball_self hr, hx₀⟩).continuousAt
  have hne1 : (A₁ (0, x₀)).det ≠ 0 := (h0 x₀ hx₀).1
  have hne2 : (A₂ (0, x₀)).det ≠ 0 := by rw [← (h0 x₀ hx₀).2]; exact hne1
  have hmem0 : ((0 : ℂ), x₀) ∈ ball (0 : ℂ) r ×ˢ U := ⟨mem_ball_self hr, hx₀⟩
  have hev : ∀ᶠ u : ℂ × (Fin p → ℂ) in 𝓝 (0, x₀),
      u ∈ ball 0 r ×ˢ U ∧ (A₁ u).det ≠ 0 ∧ (A₂ u).det ≠ 0 :=
    (Filter.eventually_of_mem ((isOpen_ball.prod hU).mem_nhds hmem0) fun _ h => h).and
      ((hd1.eventually_ne hne1).and (hd2.eventually_ne hne2))
  obtain ⟨ρ₀, hρ₀, hball0⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let ρ : ℝ := min ρ₀ r
  have hρ : 0 < ρ := lt_min hρ₀ hr
  have hρ_le : ρ ≤ r := min_le_right _ _
  let W : Set (Fin p → ℂ) := ball x₀ ρ
  have hW_open : IsOpen W := isOpen_ball
  have hprod_sub : ball (0 : ℂ) ρ ×ˢ W ⊆ ball ((0 : ℂ), x₀) ρ₀ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hu.1).trans_le (min_le_left _ _))
      ((Metric.mem_ball.mp hu.2).trans_le (min_le_left _ _))
  have hW_sub : W ⊆ U := fun x hx => (hball0 (0, x) (hprod_sub ⟨mem_ball_self hρ, hx⟩)).1.2
  have hdet1 : ∀ u ∈ ball (0 : ℂ) ρ ×ˢ W, (A₁ u).det ≠ 0 := fun u hu =>
    (hball0 u (hprod_sub hu)).2.1
  have hdet2 : ∀ u ∈ ball (0 : ℂ) ρ ×ˢ W, (A₂ u).det ≠ 0 := fun u hu =>
    (hball0 u (hprod_sub hu)).2.2
  have hA₁W : ∀ i j, AnalyticOnNhd ℂ (fun u => A₁ u i j) (ball 0 ρ ×ˢ W) :=
    fun i j => (hA₁ i j).mono (Set.prod_mono (ball_subset_ball hρ_le) hW_sub)
  have hA₂W : ∀ i j, AnalyticOnNhd ℂ (fun u => A₂ u i j) (ball 0 ρ ×ˢ W) :=
    fun i j => (hA₂ i j).mono (Set.prod_mono (ball_subset_ball hρ_le) hW_sub)
  have hB₁ := p59_matrix_inv_analytic_on hA₁W hdet1
  have hB₂ := p59_matrix_inv_analytic_on hA₂W hdet2
  refine ⟨W, hW_open, mem_ball_self hρ, hW_sub, ?_⟩
  have hRec : ∀ k ≤ N, ∀ i j : Fin n,
      (fun x => ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ i j - (A₂ (ε, x))⁻¹ i j) k) ∈
        k5LocIdeal S W (D + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkN
      obtain ⟨c0W, _, addSubW, mulW, _, _, _, _, _, congrW, _, _⟩ := hId p S W hW_open
      have hEqW : ∀ i j m, m ≤ N →
          (fun x => ampTaylorCoeff (fun ε => A₁ (ε, x) i j - A₂ (ε, x) i j) m) ∈
            k5LocIdeal S W (D + 1) :=
        fun i j m hm => (hId p S U hU).2.2.2.2.2.2.2.2.2.2.1 (D + 1) _ W hW_open hW_sub (hEq i j m hm)
      by_cases hk0 : k = 0
      · subst hk0
        intro i j
        refine congrW (D + 1) _ _ (p59_ideal_zero hW_open (D + 1)) fun x hx => ?_
        simp [p59_ampTaylorCoeff_zero, (h0 x (hW_sub hx)).2]
      · have hLHS_mem : ∀ i j : Fin n,
            (fun x => ∑ m : Fin n, A₂ (0, x) i m *
              ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k) ∈
              k5LocIdeal S W (D + 1) := by
          intro i j
          have hRHS : (fun x => ∑ m : Fin n, ∑ s ∈ Finset.range (k + 1),
              ampTaylorCoeff (fun ε => A₂ (ε, x) i m - A₁ (ε, x) i m) s *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j) (k - s)) ∈
              k5LocIdeal S W (D + 1) := by
            refine p59_ideal_finset_sum hId hW_open (D + 1) Finset.univ _ fun m _ =>
              p59_ideal_finset_sum hId hW_open (D + 1) (Finset.range (k + 1)) _ fun s hs => ?_
            have hsl : s ≤ N := by have := Finset.mem_range.mp hs; omega
            have hneg : (fun x => ampTaylorCoeff (fun ε => A₂ (ε, x) i m - A₁ (ε, x) i m) s) ∈
                k5LocIdeal S W (D + 1) := by
              refine congrW (D + 1) _ _
                (zero_add (D + 1) ▸ mulW 0 (D + 1) _ _
                  ((c0W _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) (hEqW i m s hsl)) fun x _ => ?_
              have hrew : (fun ε => A₂ (ε, x) i m - A₁ (ε, x) i m) =
                  fun ε => (-1 : ℂ) * (A₁ (ε, x) i m - A₂ (ε, x) i m) := funext fun ε => by ring
              change (-1 : ℂ) * ampTaylorCoeff (fun ε => A₁ (ε, x) i m - A₂ (ε, x) i m) s = _
              rw [hrew, p59_ampTaylorCoeff_const_mul]
            exact congrW (D + 1) _ _
              (add_zero (D + 1) ▸ mulW (D + 1) 0 _ _ hneg
                ((c0W _).2 (p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hW_open hρ (hB₁ m j) (k - s))))
              fun _ _ => rfl
          have hLow : (fun x => ∑ m : Fin n, ∑ s ∈ Finset.range k,
              ampTaylorCoeff (fun ε => A₂ (ε, x) i m) (s + 1) *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) (k - (s + 1))) ∈
              k5LocIdeal S W (D + 1) := by
            refine p59_ideal_finset_sum hId hW_open (D + 1) Finset.univ _ fun m _ =>
              p59_ideal_finset_sum hId hW_open (D + 1) (Finset.range k) _ fun s hs => ?_
            have hlt : k - (s + 1) < k := by have := Finset.mem_range.mp hs; omega
            exact congrW (D + 1) _ _
              (zero_add (D + 1) ▸ mulW 0 (D + 1) _ _
                ((c0W _).2 (p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hW_open hρ (hA₂W i m) (s + 1)))
                (ih (k - (s + 1)) hlt (by omega) m j))
              fun _ _ => rfl
          refine congrW (D + 1) _ _ (addSubW (D + 1) _ _ hRHS hLow).2 fun x hx => ?_
          have hid : ∀ ε ∈ ball (0 : ℂ) ρ,
              ∑ m : Fin n, A₂ (ε, x) i m * ((A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) =
                ∑ m : Fin n, (A₂ (ε, x) i m - A₁ (ε, x) i m) * (A₁ (ε, x))⁻¹ m j := by
            intro ε hε
            have hm1 : (A₁ (ε, x) * (A₁ (ε, x))⁻¹) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet1 (ε, x) ⟨hε, hx⟩))]
            have hm2 : (A₂ (ε, x) * (A₂ (ε, x))⁻¹) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet2 (ε, x) ⟨hε, hx⟩))]
            simp only [Matrix.mul_apply] at hm1 hm2
            calc ∑ m : Fin n, A₂ (ε, x) i m * ((A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j)
                = (∑ m : Fin n, A₂ (ε, x) i m * (A₁ (ε, x))⁻¹ m j) -
                    (∑ m : Fin n, A₂ (ε, x) i m * (A₂ (ε, x))⁻¹ m j) := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ = (∑ m : Fin n, A₂ (ε, x) i m * (A₁ (ε, x))⁻¹ m j) -
                    (∑ m : Fin n, A₁ (ε, x) i m * (A₁ (ε, x))⁻¹ m j) := by rw [hm2, hm1]
              _ = ∑ m : Fin n, (A₂ (ε, x) i m - A₁ (ε, x) i m) * (A₁ (ε, x))⁻¹ m j := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
          have heq_coeff := p59_ampTaylorCoeff_congr_eq
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) hid) k
          rw [p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun m _ =>
                p59_an_mul (p59_slice_eps_analytic hρ (hA₂W i m) hx)
                  (p59_an_sub (p59_slice_eps_analytic hρ (hB₁ m j) hx) (p59_slice_eps_analytic hρ (hB₂ m j) hx))) k,
              p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun m _ =>
                p59_an_mul (p59_an_sub (p59_slice_eps_analytic hρ (hA₂W i m) hx) (p59_slice_eps_analytic hρ (hA₁W i m) hx))
                  (p59_slice_eps_analytic hρ (hB₁ m j) hx)) k] at heq_coeff
          have hL_exp : ∑ m : Fin n, ampTaylorCoeff
              (fun ε => A₂ (ε, x) i m * ((A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j)) k =
              (∑ m : Fin n, A₂ (0, x) i m *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k) +
              (∑ m : Fin n, ∑ s ∈ Finset.range k,
                ampTaylorCoeff (fun ε => A₂ (ε, x) i m) (s + 1) *
                  ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) (k - (s + 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [p59_ampTaylorCoeff_mul_cauchy (p59_slice_eps_analytic hρ (hA₂W i m) hx)
              (p59_an_sub (p59_slice_eps_analytic hρ (hB₁ m j) hx) (p59_slice_eps_analytic hρ (hB₂ m j) hx)) k,
              Finset.sum_range_succ', p59_ampTaylorCoeff_zero, Nat.sub_zero, add_comm]
          have hR_exp : ∑ m : Fin n, ampTaylorCoeff
              (fun ε => (A₂ (ε, x) i m - A₁ (ε, x) i m) * (A₁ (ε, x))⁻¹ m j) k =
              ∑ m : Fin n, ∑ s ∈ Finset.range (k + 1),
                ampTaylorCoeff (fun ε => A₂ (ε, x) i m - A₁ (ε, x) i m) s *
                  ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j) (k - s) :=
            Finset.sum_congr rfl fun m _ =>
              p59_ampTaylorCoeff_mul_cauchy
                (p59_an_sub (p59_slice_eps_analytic hρ (hA₂W i m) hx) (p59_slice_eps_analytic hρ (hA₁W i m) hx))
                (p59_slice_eps_analytic hρ (hB₁ m j) hx) k
          rw [hL_exp, hR_exp] at heq_coeff
          dsimp only [Pi.sub_apply]
          linear_combination -heq_coeff
        intro i j
        have hcomb : (fun x => ∑ q : Fin n, (A₂ (0, x))⁻¹ i q *
            (∑ m : Fin n, A₂ (0, x) q m *
              ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k)) ∈
            k5LocIdeal S W (D + 1) := by
          refine p59_ideal_finset_sum hId hW_open (D + 1) Finset.univ _ fun q _ => ?_
          have hB20 : AnalyticOnNhd ℂ (fun x => (A₂ (0, x))⁻¹ i q) W := fun x hx =>
            AnalyticAt.comp (g := fun u => (A₂ u)⁻¹ i q) (f := fun x : Fin p → ℂ => ((0 : ℂ), x))
              (hB₂ i q (0, x) ⟨mem_ball_self hρ, hx⟩) (analyticAt_const.prod analyticAt_id)
          exact congrW (D + 1) _ _
            (zero_add (D + 1) ▸ mulW 0 (D + 1) _ _ ((c0W _).2 hB20) (hLHS_mem q j))
            fun _ _ => rfl
        refine congrW (D + 1) _ _ hcomb fun x hx => ?_
        have hmul : (A₂ (0, x))⁻¹ * A₂ (0, x) = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet2 (0, x) ⟨mem_ball_self hρ, hx⟩))
        calc ∑ q : Fin n, (A₂ (0, x))⁻¹ i q *
              (∑ m : Fin n, A₂ (0, x) q m *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k)
            = ∑ m : Fin n, (∑ q : Fin n, (A₂ (0, x))⁻¹ i q * A₂ (0, x) q m) *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = ∑ m : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) i m) *
                ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ m j - (A₂ (ε, x))⁻¹ m j) k := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [show (∑ q : Fin n, (A₂ (0, x))⁻¹ i q * A₂ (0, x) q m) =
                ((A₂ (0, x))⁻¹ * A₂ (0, x)) i m from rfl, hmul]
          _ = ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ i j - (A₂ (ε, x))⁻¹ i j) k := by
              simp [Matrix.one_apply]
  exact hRec l hl a b

private theorem p59_clause1_scalar_inv
    (hId : T_5_ideal_calculus) (hSpD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hr : 0 < r)
    {f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U)) (hf₂ : AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U))
    (h0 : ∀ x ∈ U, f₁ (0, x) ≠ 0 ∧ f₁ (0, x) = f₂ (0, x))
    (hEq : JetIdealEq S U N D f₁ f₂) :
    JetIdealEq S U N D (fun u => (f₁ u)⁻¹) (fun u => (f₂ u)⁻¹) := by
  let A₁ : ℂ × (Fin p → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun u => Matrix.of fun _ _ => f₁ u
  let A₂ : ℂ × (Fin p → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun u => Matrix.of fun _ _ => f₂ u
  have hM := p59_clause1_matrix_inv hId hSpD hTrunc hRing hBasic hOsg hU hr (A₁ := A₁) (A₂ := A₂)
    (fun _ _ => hf₁) (fun _ _ => hf₂)
    (fun x hx => ⟨by dsimp only [A₁]; rw [Matrix.det_fin_one]; exact (h0 x hx).1,
      by ext a b; exact (h0 x hx).2⟩)
    (fun _ _ => hEq) 0 0
  intro l hl
  refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ (hM l hl) fun x _ => ?_
  have hinv : ∀ (c : ℂ), (Matrix.of fun (_ _ : Fin 1) => c)⁻¹ 0 0 = c⁻¹ := fun c => by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, Matrix.adjugate_fin_one,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']
    rfl
  change ampTaylorCoeff (fun ε => (A₁ (ε, x))⁻¹ 0 0 - (A₂ (ε, x))⁻¹ 0 0) l = _
  have hrew : (fun ε => (A₁ (ε, x))⁻¹ 0 0 - (A₂ (ε, x))⁻¹ 0 0) =
      fun ε => (f₁ (ε, x))⁻¹ - (f₂ (ε, x))⁻¹ := funext fun ε => by
    dsimp only [A₁, A₂]
    rw [hinv (f₁ (ε, x)), hinv (f₂ (ε, x))]
  rw [hrew]

/-! ## Section 2: Clause 2 (Spatial partial derivative `k5PD`) -/

private theorem p59_clause2_k5PD
    (hId : T_5_ideal_calculus) (hSpD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hr : 0 < r)
    {f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U)) (hf₂ : AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U))
    (hEq : JetIdealEq S U N D f₁ f₂) :
    (∀ j : Fin p, j ∉ S →
      JetIdealEq S U N D
        (fun u => k5PD j (fun y => f₁ (u.1, y)) u.2)
        (fun u => k5PD j (fun y => f₂ (u.1, y)) u.2)) ∧
    (1 ≤ D → ∀ j : Fin p,
      JetIdealEq S U N (D - 1)
        (fun u => k5PD j (fun y => f₁ (u.1, y)) u.2)
        (fun u => k5PD j (fun y => f₂ (u.1, y)) u.2)) := by
  obtain ⟨_, _, _, _, _, _, _, hPD_drop, hPD_tang, congr, _, _⟩ := hId p S U hU
  have hdiff_pd : ∀ (j : Fin p) (l : ℕ) (x : Fin p → ℂ), x ∈ U →
      k5PD j (fun y => ampTaylorCoeff (fun ε => f₁ (ε, y) - f₂ (ε, y)) l) x =
        ampTaylorCoeff (fun ε => k5PD j (fun y => f₁ (ε, y)) x - k5PD j (fun y => f₂ (ε, y)) x) l := by
    intro j l x hx
    rw [p59_ampTaylorCoeff_k5PD_comm hSpD hTrunc hU hr (p59_anOn_sub hf₁ hf₂) l j hx]
    refine p59_ampTaylorCoeff_congr_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun ε hε => ?_) l
    have h1 : DifferentiableAt ℂ (fun y => f₁ (ε, y)) x :=
      (AnalyticAt.comp (g := f₁) (f := fun y : Fin p → ℂ => (ε, y))
        (hf₁ (ε, x) ⟨hε, hx⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun y => f₂ (ε, y)) x :=
      (AnalyticAt.comp (g := f₂) (f := fun y : Fin p → ℂ => (ε, y))
        (hf₂ (ε, x) ⟨hε, hx⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
    simp only [k5PD]
    rw [fderiv_fun_sub h1 h2, sub_apply]
  refine ⟨fun j hj l hl => congr (D + 1) _ _ (hPD_tang (D + 1) _ j hj (hEq l hl)) fun x hx => hdiff_pd j l x hx,
    fun hD j l hl => ?_⟩
  have hD' : D - 1 + 1 = D := Nat.sub_add_cancel hD
  rw [hD']
  exact congr D _ _ (hPD_drop D _ j (hEq l hl)) fun x hx => hdiff_pd j l x hx

/-! ## Section 3: Clause 3 (Fixed-map pullback & moving-argument composition) -/

private theorem p59_clause3_fixed_pullback_gen
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    {p q : ℕ} {S : Finset (Fin p)} {T : Finset (Fin q)} (m : ℕ) :
    ∀ {U : Set (Fin p → ℂ)} {V : Set (Fin q → ℂ)} {φ₀ : (Fin p → ℂ) → (Fin q → ℂ)}
      (f : (Fin q → ℂ) → ℂ),
      IsOpen U → IsOpen V →
      (∀ j, AnalyticOnNhd ℂ (fun x => φ₀ x j) U) →
      MapsTo φ₀ U V →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, φ₀ x j = 0) →
      f ∈ k5LocIdeal T V m →
      (fun x => f (φ₀ x)) ∈ k5LocIdeal S U m := by
  induction m with
  | zero =>
    intro U V φ₀ f hU hV hφ hMaps _ hf
    have hφ_an : AnalyticOnNhd ℂ φ₀ U := fun x hx => p59_an_pi fun j => hφ j x hx
    have hf_an : AnalyticOnNhd ℂ f V := ((hId q T V hV).1 f).1 hf
    exact ((hId p S U hU).1 _).2 fun x hx => (hf_an (φ₀ x) (hMaps hx)).comp (hφ_an x hx)
  | succ m ih =>
    intro U V φ₀ f hU hV hφ hMaps hZero hf
    have hφ_an : AnalyticOnNhd ℂ φ₀ U := fun x hx => p59_an_pi fun j => hφ j x hx
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.2.2 (m + 1) _ fun x₀ hx₀ => ?_
    obtain ⟨W, hW_open, hφx₀, _, g, hg_gen, hdecomp⟩ := hf (φ₀ x₀) (hMaps hx₀)
    let W' : Set (Fin p → ℂ) := U ∩ φ₀ ⁻¹' W
    have hW'_open : IsOpen W' := hφ_an.continuousOn.isOpen_inter_preimage hU hW_open
    refine ⟨W', hW'_open, ⟨hx₀, hφx₀⟩, inter_subset_left, ?_⟩
    obtain ⟨_, _, _, mulW', _, _, _, _, _, congrW', _, _⟩ := hId p S W' hW'_open
    have hsum : (fun x => ∑ j ∈ T, φ₀ x j * g j (φ₀ x)) ∈ k5LocIdeal S W' (m + 1) := by
      refine p59_ideal_finset_sum hId hW'_open (m + 1) T _ fun j hj => ?_
      have hcoord : (fun x => φ₀ x j) ∈ k5LocIdeal S W' 1 := by
        refine (hCalc.1 p S W' hW'_open 1 (fun x => φ₀ x j) ((hφ j).mono inter_subset_left)).2
          fun x hx hxS L hL _ => ?_
        cases L with
        | nil => exact hZero x hx.1 hxS j hj
        | cons _ _ => simp at hL
      have hgj : (fun x => g j (φ₀ x)) ∈ k5LocIdeal S W' m :=
        ih (g j) hW'_open hW_open (fun k => (hφ k).mono inter_subset_left) (fun _ hx => hx.2)
          (fun x hx => hZero x hx.1) (fun y hy => ⟨W, hW_open, hy, Subset.rfl, hg_gen j hj⟩)
      exact congrW' (m + 1) _ _ (add_comm m 1 ▸ mulW' 1 m _ _ hcoord hgj) fun _ _ => rfl
    exact congrW' (m + 1) _ _ hsum fun x hx => (hdecomp hx.2).symm

private theorem p59_clause3_moving_comp
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    {p q : ℕ} {S : Finset (Fin p)} {T : Finset (Fin q)}
    {U : Set (Fin p → ℂ)} {V : Set (Fin q → ℂ)} {r : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (N : ℕ) :
    ∀ {D : ℕ} {φ₁ φ₂ : ℂ × (Fin p → ℂ) → (Fin q → ℂ)} {F₁ F₂ : ℂ × (Fin q → ℂ) → ℂ},
      N ≤ D →
      (∀ j, AnalyticOnNhd ℂ (fun u => φ₁ u j) (ball 0 r ×ˢ U)) →
      (∀ j, AnalyticOnNhd ℂ (fun u => φ₂ u j) (ball 0 r ×ˢ U)) →
      (∀ u ∈ ball 0 r ×ˢ U, φ₁ u ∈ V ∧ φ₂ u ∈ V) →
      (∀ x ∈ U, φ₁ (0, x) = φ₂ (0, x)) →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, φ₁ (0, x) j = 0) →
      (∀ j, JetIdealEq S U N D (fun u => φ₁ u j) (fun u => φ₂ u j)) →
      AnalyticOnNhd ℂ F₁ (ball 0 r ×ˢ V) → AnalyticOnNhd ℂ F₂ (ball 0 r ×ˢ V) →
      JetIdealEq T V N D F₁ F₂ →
      JetIdealEq S U N (D - N) (fun u => F₁ (u.1, φ₁ u)) (fun u => F₂ (u.1, φ₂ u)) := by
  induction N with
  | zero =>
    intro D φ₁ φ₂ F₁ F₂ _ hφ₁ _ hMaps h0 hZero _ _ _ hFEq l hl
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    have hpull := p59_clause3_fixed_pullback_gen hCalc hId (D + 1)
      (fun y => ampTaylorCoeff (fun ε => F₁ (ε, y) - F₂ (ε, y)) 0) hU hV
      (fun j x hx => AnalyticAt.comp (g := fun u => φ₁ u j) (f := fun x : Fin p → ℂ => ((0 : ℂ), x))
        (hφ₁ j (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_const.prod analyticAt_id))
      (fun x hx => (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).1) hZero (hFEq 0 le_rfl)
    exact (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ hpull fun x hx => by
      simp [p59_ampTaylorCoeff_zero, h0 x hx]
  | succ N ih =>
    intro D φ₁ φ₂ F₁ F₂ hND hφ₁ hφ₂ hMaps h0 hZero hφEq hF₁ hF₂ hFEq l hl
    have hφ₁_an : AnalyticOnNhd ℂ φ₁ (ball 0 r ×ˢ U) := fun u hu => p59_an_pi fun j => hφ₁ j u hu
    have hφ₂_an : AnalyticOnNhd ℂ φ₂ (ball 0 r ×ˢ U) := fun u hu => p59_an_pi fun j => hφ₂ j u hu
    cases l with
    | zero =>
      have hpull := p59_clause3_fixed_pullback_gen hCalc hId (D + 1)
        (fun y => ampTaylorCoeff (fun ε => F₁ (ε, y) - F₂ (ε, y)) 0) hU hV
        (fun j x hx => AnalyticAt.comp (g := fun u => φ₁ u j) (f := fun x : Fin p → ℂ => ((0 : ℂ), x))
          (hφ₁ j (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_const.prod analyticAt_id))
        (fun x hx => (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).1) hZero (hFEq 0 (Nat.zero_le _))
      have hmono := hCalc.2.2.2.2.1 p S U hU _ (by omega : D - (N + 1) + 1 ≤ D + 1) hpull
      exact (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D - (N + 1) + 1) _ _ hmono fun x hx => by
        simp [p59_ampTaylorCoeff_zero, h0 x hx]
    | succ k =>
      have hkN : k ≤ N := Nat.le_of_succ_le_succ hl
      -- Derivative in `ε`:
      let dF₁ : ℂ × (Fin q → ℂ) → ℂ := fun u => deriv (fun ε => F₁ (ε, u.2)) u.1
      let dF₂ : ℂ × (Fin q → ℂ) → ℂ := fun u => deriv (fun ε => F₂ (ε, u.2)) u.1
      have hdF₁_an : AnalyticOnNhd ℂ dF₁ (ball 0 r ×ˢ V) := p59_deriv_eps_analytic_on hV hF₁
      have hdF₂_an : AnalyticOnNhd ℂ dF₂ (ball 0 r ×ˢ V) := p59_deriv_eps_analytic_on hV hF₂
      have hdF_eq : JetIdealEq T V N D dF₁ dF₂ := by
        intro m hm
        obtain ⟨c0V, _, _, mulV, _, _, _, _, _, congrV, _, _⟩ := hId q T V hV
        have hsc := zero_add (D + 1) ▸ mulV 0 (D + 1) _ _
          ((c0V _).2 (analyticOnNhd_const (v := ((m + 1 : ℂ))))) (hFEq (m + 1) (Nat.succ_le_succ hm))
        refine congrV (D + 1) _ _ hsc fun y hy => ?_
        have hrew : deriv (fun ε => F₁ (ε, y) - F₂ (ε, y)) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => dF₁ (ε, y) - dF₂ (ε, y) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
          have h1 : DifferentiableAt ℂ (fun z => F₁ (z, y)) ε :=
            (AnalyticAt.comp (g := F₁) (f := fun z : ℂ => (z, y))
              (hF₁ (ε, y) ⟨hε, hy⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
          have h2 : DifferentiableAt ℂ (fun z => F₂ (z, y)) ε :=
            (AnalyticAt.comp (g := F₂) (f := fun z : ℂ => (z, y))
              (hF₂ (ε, y) ⟨hε, hy⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
          exact deriv_sub h1 h2
        change ((m + 1 : ℂ)) * ampTaylorCoeff (fun ε => F₁ (ε, y) - F₂ (ε, y)) (m + 1) = _
        rw [p59_ampTaylorCoeff_succ, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
        exact p59_ampTaylorCoeff_congr_eq hrew m
      have hterm1 : JetIdealEq S U N (D - (N + 1))
          (fun u => dF₁ (u.1, φ₁ u)) (fun u => dF₂ (u.1, φ₂ u)) :=
        p59_jetIdeal_mono hCalc hU le_rfl (by omega)
          (ih (D := D) (φ₁ := φ₁) (φ₂ := φ₂) (F₁ := dF₁) (F₂ := dF₂) (by omega)
            hφ₁ hφ₂ hMaps h0 hZero
            (fun j => p59_jetIdeal_mono hCalc hU (Nat.le_succ N) le_rfl (hφEq j))
            hdF₁_an hdF₂_an hdF_eq)
      have hterm2 : ∀ j : Fin q,
          JetIdealEq S U N (D - (N + 1))
            (fun u => k5PD j (fun y => F₁ (u.1, y)) (φ₁ u) * deriv (fun ε => φ₁ (ε, u.2) j) u.1)
            (fun u => k5PD j (fun y => F₂ (u.1, y)) (φ₂ u) * deriv (fun ε => φ₂ (ε, u.2) j) u.1) := by
        intro j
        have hpd_eq : JetIdealEq T V N (D - 1)
            (fun u => k5PD j (fun y => F₁ (u.1, y)) u.2)
            (fun u => k5PD j (fun y => F₂ (u.1, y)) u.2) :=
          p59_jetIdeal_mono hCalc hV (Nat.le_succ N) le_rfl
            ((p59_clause2_k5PD hId hSpD hTrunc hV hr hF₁ hF₂ hFEq).2 (by omega) j)
        have hpd_comp : JetIdealEq S U N (D - (N + 1))
            (fun u => k5PD j (fun y => F₁ (u.1, y)) (φ₁ u))
            (fun u => k5PD j (fun y => F₂ (u.1, y)) (φ₂ u)) := by
          have hsub_eq : D - 1 - N = D - (N + 1) := by omega
          have hih := ih (D := D - 1) (φ₁ := φ₁) (φ₂ := φ₂)
            (F₁ := fun u => k5PD j (fun y => F₁ (u.1, y)) u.2)
            (F₂ := fun u => k5PD j (fun y => F₂ (u.1, y)) u.2)
            (by omega) hφ₁ hφ₂ hMaps h0 hZero
            (fun i => p59_jetIdeal_mono hCalc hU (Nat.le_succ N) (Nat.sub_le D 1) (hφEq i))
            (p59_k5PD_analytic_on hV hF₁ j) (p59_k5PD_analytic_on hV hF₂ j) hpd_eq
          exact hsub_eq ▸ hih
        have hdφ_eq : JetIdealEq S U N (D - (N + 1))
            (fun u => deriv (fun ε => φ₁ (ε, u.2) j) u.1)
            (fun u => deriv (fun ε => φ₂ (ε, u.2) j) u.1) := by
          intro m hm
          obtain ⟨c0U, _, _, mulU, _, _, _, _, _, congrU, _, _⟩ := hId p S U hU
          have hsc := zero_add (D + 1) ▸ mulU 0 (D + 1) _ _
            ((c0U _).2 (analyticOnNhd_const (v := ((m + 1 : ℂ))))) (hφEq j (m + 1) (Nat.succ_le_succ hm))
          have hmem : (fun x => ampTaylorCoeff
              (fun ε => deriv (fun z => φ₁ (z, x) j) ε - deriv (fun z => φ₂ (z, x) j) ε) m) ∈
              k5LocIdeal S U (D + 1) := by
            refine congrU (D + 1) _ _ hsc fun x hx => ?_
            have hrew : deriv (fun z => φ₁ (z, x) j - φ₂ (z, x) j) =ᶠ[𝓝 (0 : ℂ)]
                fun ε => deriv (fun z => φ₁ (z, x) j) ε - deriv (fun z => φ₂ (z, x) j) ε := by
              filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
              have h1 : DifferentiableAt ℂ (fun z => φ₁ (z, x) j) ε :=
                (AnalyticAt.comp (g := fun u => φ₁ u j) (f := fun z : ℂ => (z, x))
                  (hφ₁ j (ε, x) ⟨hε, hx⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
              have h2 : DifferentiableAt ℂ (fun z => φ₂ (z, x) j) ε :=
                (AnalyticAt.comp (g := fun u => φ₂ u j) (f := fun z : ℂ => (z, x))
                  (hφ₂ j (ε, x) ⟨hε, hx⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
              exact deriv_sub h1 h2
            change ((m + 1 : ℂ)) * ampTaylorCoeff (fun ε => φ₁ (ε, x) j - φ₂ (ε, x) j) (m + 1) = _
            rw [p59_ampTaylorCoeff_succ, ← mul_assoc,
              mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
            exact p59_ampTaylorCoeff_congr_eq hrew m
          exact hCalc.2.2.2.2.1 p S U hU _ (by omega : D - (N + 1) + 1 ≤ D + 1) hmem
        have hcomp1 : AnalyticOnNhd ℂ (fun u => k5PD j (fun y => F₁ (u.1, y)) (φ₁ u)) (ball 0 r ×ˢ U) :=
          fun u hu => p59_an_comp (g := fun v => k5PD j (fun y => F₁ (v.1, y)) v.2)
            (f := fun v : ℂ × (Fin p → ℂ) => (v.1, φ₁ v))
            (p59_k5PD_analytic_on hV hF₁ j (u.1, φ₁ u) ⟨hu.1, (hMaps u hu).1⟩)
            (analyticAt_fst.prod (hφ₁_an u hu))
        have hcomp2 : AnalyticOnNhd ℂ (fun u => k5PD j (fun y => F₂ (u.1, y)) (φ₂ u)) (ball 0 r ×ˢ U) :=
          fun u hu => p59_an_comp (g := fun v => k5PD j (fun y => F₂ (v.1, y)) v.2)
            (f := fun v : ℂ × (Fin p → ℂ) => (v.1, φ₂ v))
            (p59_k5PD_analytic_on hV hF₂ j (u.1, φ₂ u) ⟨hu.1, (hMaps u hu).2⟩)
            (analyticAt_fst.prod (hφ₂_an u hu))
        exact (p59_clause1_ring hId hSpD hTrunc hRing hBasic hOsg hU hr
          hcomp1 hcomp2 (p59_deriv_eps_analytic_on hU (hφ₁ j)) (p59_deriv_eps_analytic_on hU (hφ₂ j))
          hpd_comp hdφ_eq).2.2
      obtain ⟨c0U, _, addSubU, mulU, _, _, _, _, _, congrU, _, _⟩ := hId p S U hU
      have hsum_mem : (fun x => ampTaylorCoeff (fun ε => dF₁ (ε, φ₁ (ε, x)) - dF₂ (ε, φ₂ (ε, x))) k +
          ∑ j : Fin q, ampTaylorCoeff
            (fun ε => k5PD j (fun y => F₁ (ε, y)) (φ₁ (ε, x)) * deriv (fun z => φ₁ (z, x) j) ε -
              k5PD j (fun y => F₂ (ε, y)) (φ₂ (ε, x)) * deriv (fun z => φ₂ (z, x) j) ε) k) ∈
          k5LocIdeal S U (D - (N + 1) + 1) :=
        (addSubU _ _ _ (hterm1 k hkN)
          (p59_ideal_finset_sum hId hU _ Finset.univ _ fun j _ => hterm2 j k hkN)).1
      have hsc_mem := zero_add (D - (N + 1) + 1) ▸ mulU 0 (D - (N + 1) + 1) _ _
        ((c0U _).2 (analyticOnNhd_const (v := ((k + 1 : ℂ))⁻¹))) hsum_mem
      refine congrU (D - (N + 1) + 1) _ _ hsc_mem fun x hx => ?_
      -- Chain rule for `deriv (fun ε => F_m (ε, φ_m (ε, x)))`
      have hchain : ∀ (F : ℂ × (Fin q → ℂ) → ℂ) (φ : ℂ × (Fin p → ℂ) → (Fin q → ℂ)),
          AnalyticOnNhd ℂ F (ball 0 r ×ˢ V) → AnalyticOnNhd ℂ φ (ball 0 r ×ˢ U) →
          (∀ u ∈ ball 0 r ×ˢ U, φ u ∈ V) →
          ∀ ε ∈ ball (0 : ℂ) r,
            HasDerivAt (fun z => F (z, φ (z, x)))
              (deriv (fun z => F (z, φ (ε, x))) ε +
                ∑ j : Fin q, k5PD j (fun y => F (ε, y)) (φ (ε, x)) * deriv (fun z => φ (z, x) j) ε) ε := by
        intro F φ hF hφ hM ε hε
        have hφ_at : DifferentiableAt ℂ (fun z => φ (z, x)) ε :=
          (AnalyticAt.comp (g := φ) (f := fun z : ℂ => (z, x))
            (hφ (ε, x) ⟨hε, hx⟩) (analyticAt_id.prod analyticAt_const)).differentiableAt
        have hpair : HasDerivAt (fun z : ℂ => (z, φ (z, x))) ((1 : ℂ), deriv (fun z => φ (z, x)) ε) ε :=
          (hasDerivAt_id ε).prodMk hφ_at.hasDerivAt
        have hd := (hF (ε, φ (ε, x)) ⟨hε, hM (ε, x) ⟨hε, hx⟩⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt ε hpair
        have hdecomp : ((1 : ℂ), deriv (fun z => φ (z, x)) ε) =
            ((1 : ℂ), (0 : Fin q → ℂ)) +
              ∑ j : Fin q, (deriv (fun z => φ (z, x) j) ε) •
                ((0 : ℂ), Pi.single (M := fun _ : Fin q => ℂ) j (1 : ℂ)) := by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
          · funext k
            simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add, Prod.snd_sum, Finset.sum_apply,
              Prod.smul_snd, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            have hproj := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q => ℂ) k).hasFDerivAt.comp_hasDerivAt ε
              hφ_at.hasDerivAt).deriv
            exact hproj.symm
        have hval : fderiv ℂ F (ε, φ (ε, x)) ((1 : ℂ), deriv (fun z => φ (z, x)) ε) =
            deriv (fun z => F (z, φ (ε, x))) ε +
              ∑ j : Fin q, k5PD j (fun y => F (ε, y)) (φ (ε, x)) * deriv (fun z => φ (z, x) j) ε := by
          rw [hdecomp, map_add, map_sum]
          congr 1
          · have hslice1 : HasDerivAt (fun z : ℂ => (z, φ (ε, x))) ((1 : ℂ), (0 : Fin q → ℂ)) ε :=
              (hasDerivAt_id ε).prodMk (hasDerivAt_const ε (φ (ε, x)))
            have h1 := (hF (ε, φ (ε, x)) ⟨hε, hM (ε, x) ⟨hε, hx⟩⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt ε hslice1
            exact h1.deriv.symm
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, smul_eq_mul, mul_comm]
            congr 1
            have hslice : HasFDerivAt (fun y : Fin q → ℂ => (ε, y))
                ((0 : (Fin q → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (Fin q → ℂ))) (φ (ε, x)) :=
              (hasFDerivAt_const (𝕜 := ℂ) ε (φ (ε, x))).prodMk (hasFDerivAt_id (𝕜 := ℂ) (φ (ε, x)))
            have h1 := ((hF (ε, φ (ε, x)) ⟨hε, hM (ε, x) ⟨hε, hx⟩⟩).differentiableAt.hasFDerivAt.comp
              (φ (ε, x)) hslice).fderiv
            have hv := congrArg (fun L : (Fin q → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin q => ℂ) j (1 : ℂ))) h1
            simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              zero_apply, ContinuousLinearMap.id_apply, k5PD] using hv.symm
        exact hval ▸ hd
      have hev_deriv : deriv (fun z => F₁ (z, φ₁ (z, x)) - F₂ (z, φ₂ (z, x))) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => (dF₁ (ε, φ₁ (ε, x)) - dF₂ (ε, φ₂ (ε, x))) +
            ∑ j : Fin q, (k5PD j (fun y => F₁ (ε, y)) (φ₁ (ε, x)) * deriv (fun z => φ₁ (z, x) j) ε -
              k5PD j (fun y => F₂ (ε, y)) (φ₂ (ε, x)) * deriv (fun z => φ₂ (z, x) j) ε) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
        have hd1 := hchain F₁ φ₁ hF₁ hφ₁_an (fun u hu => (hMaps u hu).1) ε hε
        have hd2 := hchain F₂ φ₂ hF₂ hφ₂_an (fun u hu => (hMaps u hu).2) ε hε
        have h12 : HasDerivAt (fun z => F₁ (z, φ₁ (z, x)) - F₂ (z, φ₂ (z, x))) _ ε := hd1.sub hd2
        rw [h12.deriv]
        dsimp only [dF₁, dF₂]
        rw [Finset.sum_sub_distrib]
        ring
      have han_d : AnalyticAt ℂ (fun ε => dF₁ (ε, φ₁ (ε, x)) - dF₂ (ε, φ₂ (ε, x))) 0 := by
        have h1 := p59_an_comp (g := dF₁) (f := fun ε : ℂ => (ε, φ₁ (ε, x)))
          (hdF₁_an (0, φ₁ (0, x)) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).1⟩)
          (analyticAt_id.prod (p59_an_comp (g := φ₁) (f := fun ε : ℂ => (ε, x))
            (hφ₁_an (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)))
        have h2 := p59_an_comp (g := dF₂) (f := fun ε : ℂ => (ε, φ₂ (ε, x)))
          (hdF₂_an (0, φ₂ (0, x)) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).2⟩)
          (analyticAt_id.prod (p59_an_comp (g := φ₂) (f := fun ε : ℂ => (ε, x))
            (hφ₂_an (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)))
        exact p59_an_sub h1 h2
      have han_j : ∀ j : Fin q, AnalyticAt ℂ
          (fun ε => k5PD j (fun y => F₁ (ε, y)) (φ₁ (ε, x)) * deriv (fun z => φ₁ (z, x) j) ε -
            k5PD j (fun y => F₂ (ε, y)) (φ₂ (ε, x)) * deriv (fun z => φ₂ (z, x) j) ε) 0 := by
        intro j
        have h1 := p59_an_mul (p59_an_comp (g := fun v => k5PD j (fun y => F₁ (v.1, y)) v.2)
          (f := fun ε : ℂ => (ε, φ₁ (ε, x)))
          (p59_k5PD_analytic_on hV hF₁ j (0, φ₁ (0, x)) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).1⟩)
          (analyticAt_id.prod (p59_an_comp (g := φ₁) (f := fun ε : ℂ => (ε, x))
            (hφ₁_an (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const))))
          (p59_slice_eps_analytic hr (p59_deriv_eps_analytic_on hU (hφ₁ j)) hx)
        have h2 := p59_an_mul (p59_an_comp (g := fun v => k5PD j (fun y => F₂ (v.1, y)) v.2)
          (f := fun ε : ℂ => (ε, φ₂ (ε, x)))
          (p59_k5PD_analytic_on hV hF₂ j (0, φ₂ (0, x)) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).2⟩)
          (analyticAt_id.prod (p59_an_comp (g := φ₂) (f := fun ε : ℂ => (ε, x))
            (hφ₂_an (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const))))
          (p59_slice_eps_analytic hr (p59_deriv_eps_analytic_on hU (hφ₂ j)) hx)
        exact p59_an_sub h1 h2
      have han_sum : AnalyticAt ℂ (fun ε => ∑ j : Fin q,
          (k5PD j (fun y => F₁ (ε, y)) (φ₁ (ε, x)) * deriv (fun z => φ₁ (z, x) j) ε -
            k5PD j (fun y => F₂ (ε, y)) (φ₂ (ε, x)) * deriv (fun z => φ₂ (z, x) j) ε)) 0 :=
        p59_an_finset_sum Finset.univ _ fun j _ => han_j j
      change ((k + 1 : ℂ))⁻¹ * _ = ampTaylorCoeff (fun ε => F₁ (ε, φ₁ (ε, x)) - F₂ (ε, φ₂ (ε, x))) (k + 1)
      rw [p59_ampTaylorCoeff_succ, p59_ampTaylorCoeff_congr_eq hev_deriv k,
        p59_ampTaylorCoeff_add_lin hTrunc hRing hBasic han_d han_sum k,
        p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun j _ => han_j j) k]

/-! ## Section 4: `HasStrictFDerivAt` perturbation & Clause 4 (Implicit function) -/

private theorem p59_ampTaylorCoeff_zero_of_isLittleO
    (hCirc : T_6_jet_amp_coeff_circle)
    {h : ℂ → ℂ} {M : ℕ} (hh : AnalyticAt ℂ h 0)
    (ho : h =o[𝓝 (0 : ℂ)] fun ε : ℂ => ε ^ M) :
    ∀ k ≤ M, ampTaylorCoeff h k = 0 := by
  obtain ⟨r, hr, hAn⟩ := Metric.eventually_nhds_iff_ball.mp hh.eventually_analyticAt
  intro k hk
  by_contra hne
  have hpos : 0 < ‖ampTaylorCoeff h k‖ := norm_pos_iff.mpr hne
  let δ : ℝ := ‖ampTaylorCoeff h k‖ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbd := ho.bound hδ
  obtain ⟨ρ₁, hρ₁, hρ₁_bd⟩ := Metric.eventually_nhds_iff_ball.mp hbd
  let ρ : ℝ := min (r / 2) (min (ρ₁ / 2) 1)
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  have hρ_lt_r : ρ < r := (min_le_left _ _).trans_lt (by linarith)
  have hρ_lt_ρ₁ : ρ < ρ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρ_le_one : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : DifferentiableOn ℂ h (closedBall 0 ρ) := fun z hz =>
    (hAn z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hρ_lt_r))).differentiableAt.differentiableWithinAt
  have hci := hCirc h ρ hρ hdiff k
  have hle : ‖ampTaylorCoeff h k‖ ≤ δ := by
    rw [hci]
    have hnorm : ∀ z ∈ sphere (0 : ℂ) ρ,
        ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (z ^ (k + 1))⁻¹) * h z‖ ≤
          (2 * Real.pi * ρ)⁻¹ * δ := by
      intro z hz
      have hzn : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_ball : z ∈ ball (0 : ℂ) ρ₁ := by
        rw [Metric.mem_ball, dist_zero_right, hzn]; exact hρ_lt_ρ₁
      have hhz : ‖h z‖ ≤ δ * ρ ^ M := by
        have := hρ₁_bd z hz_ball
        rw [norm_pow, hzn] at this; exact this
      have hpow_le : ρ ^ M ≤ ρ ^ k := pow_le_pow_of_le_one hρ.le hρ_le_one hk
      have hpi : 0 < Real.pi := Real.pi_pos
      have hnorm_c : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hpi.le, Complex.norm_I, mul_one]
      rw [norm_mul, norm_mul, hnorm_c, norm_inv, norm_pow, hzn]
      calc (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * ‖h z‖
          ≤ (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * (δ * ρ ^ M) :=
            mul_le_mul_of_nonneg_left hhz (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * (δ * ρ ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hδ.le) (by positivity)
        _ = (2 * Real.pi * ρ)⁻¹ * δ := by
            rw [pow_succ]
            have h1 : (ρ ^ k) ≠ 0 := pow_ne_zero k hρ.ne'
            have h2 : (2 * Real.pi) ≠ 0 := by positivity
            field_simp [h1, h2, hρ.ne']
    have hint := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hnorm
    calc ‖circleIntegral _ 0 ρ‖
        ≤ 2 * Real.pi * ρ * ((2 * Real.pi * ρ)⁻¹ * δ) := hint
      _ = δ := by
          have h2 : 2 * Real.pi * ρ ≠ 0 := by positivity
          field_simp [h2]
  dsimp [δ] at hle
  linarith

private theorem p59_ampTaylorCoeff_perturb
    (hCirc : T_6_jet_amp_coeff_circle)
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {m M : ℕ} (hM : 1 ≤ M)
    {Φ : ℂ × (Fin m → ℂ) → ℂ} {u : ℂ → (Fin m → ℂ)} {v : Fin m → ℂ}
    (hu : AnalyticAt ℂ u 0) (hΦ : AnalyticAt ℂ Φ (0, u 0)) :
    ampTaylorCoeff (fun ε => Φ (ε, u ε + ε ^ M • v) - Φ (ε, u ε)) M =
      ∑ j : Fin m, k5PD j (fun y => Φ (0, y)) (u 0) * v j := by
  let L : ℂ := fderiv ℂ Φ (0, u 0) ((0 : ℂ), v)
  have hL_eq : L = ∑ j : Fin m, k5PD j (fun y => Φ (0, y)) (u 0) * v j := by
    have hv_decomp : ((0 : ℂ), v) =
        ∑ j : Fin m, v j • ((0 : ℂ), Pi.single (M := fun _ : Fin m => ℂ) j (1 : ℂ)) := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
      · funext k
        simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [L]
    rw [hv_decomp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    have hslice : HasFDerivAt (fun y : Fin m → ℂ => ((0 : ℂ), y))
        ((0 : (Fin m → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (Fin m → ℂ))) (u 0) :=
      (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (u 0)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (u 0))
    have h1 := (hΦ.differentiableAt.hasFDerivAt.comp (u 0) hslice).fderiv
    have hv := congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin m => ℂ) j (1 : ℂ))) h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, k5PD] using hv.symm
  have hpow0 : Tendsto (fun ε : ℂ => ε ^ M) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hM)] using
      ((continuous_pow M).continuousAt (x := (0 : ℂ))).tendsto
  have hu0 : Tendsto u (𝓝 0) (𝓝 (u 0)) := hu.continuousAt.tendsto
  have hγ : Tendsto (fun ε : ℂ => ((ε, u ε + ε ^ M • v), (ε, u ε)))
      (𝓝 0) (𝓝 (((0 : ℂ), u 0), ((0 : ℂ), u 0))) := by
    have h1 : Tendsto (fun ε : ℂ => u ε + ε ^ M • v) (𝓝 0) (𝓝 (u 0)) := by
      simpa using hu0.add (hpow0.smul_const v)
    exact (tendsto_id.prodMk_nhds h1).prodMk_nhds (tendsto_id.prodMk_nhds hu0)
  have hst := hΦ.hasStrictFDerivAt.isLittleO.comp_tendsto hγ
  have hdiff_eq : (fun ε : ℂ => ((ε, u ε + ε ^ M • v) - (ε, u ε))) =
      fun ε : ℂ => ε ^ M • ((0 : ℂ), v) := funext fun ε => by
    ext <;> simp
  have ho_vec : (fun ε : ℂ => (Φ (ε, u ε + ε ^ M • v) - Φ (ε, u ε)) - ε ^ M * L) =o[𝓝 (0 : ℂ)]
      fun ε : ℂ => ε ^ M • ((0 : ℂ), v) := by
    refine hst.congr (fun ε => ?_) (fun ε => congrFun hdiff_eq ε)
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
    have hsm : ((0 : ℂ), ε ^ M • v) = ε ^ M • ((0 : ℂ), v) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have ho : (fun ε : ℂ => (Φ (ε, u ε + ε ^ M • v) - Φ (ε, u ε)) - ε ^ M * L) =o[𝓝 (0 : ℂ)]
      fun ε : ℂ => ε ^ M := by
    refine ho_vec.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨‖((0 : ℂ), v)‖,
      Filter.Eventually.of_forall fun ε => ?_⟩)
    rw [norm_smul, mul_comm]
  have hψ_an : AnalyticAt ℂ (fun ε => Φ (ε, u ε + ε ^ M • v) - Φ (ε, u ε)) 0 := by
    have hp1 : AnalyticAt ℂ (fun ε : ℂ => (ε, u ε + ε ^ M • v)) 0 :=
      analyticAt_id.prod (p59_an_add hu (p59_an_smul (p59_an_pow_id M 0) analyticAt_const))
    have hp2 : AnalyticAt ℂ (fun ε : ℂ => (ε, u ε)) 0 := analyticAt_id.prod hu
    have hv1 : ((0 : ℂ), u 0 + (0 : ℂ) ^ M • v) = (0, u 0) := by
      simp [zero_pow (Nat.one_le_iff_ne_zero.mp hM)]
    have hΦ1 : AnalyticAt ℂ Φ ((0 : ℂ), u 0 + (0 : ℂ) ^ M • v) := hv1 ▸ hΦ
    exact p59_an_sub (p59_an_comp (g := Φ) hΦ1 hp1) (p59_an_comp (g := Φ) hΦ hp2)
  have hL_an : AnalyticAt ℂ (fun ε : ℂ => ε ^ M * L) 0 :=
    p59_an_mul (p59_an_pow_id M 0) analyticAt_const
  have hz := p59_ampTaylorCoeff_zero_of_isLittleO hCirc (p59_an_sub hψ_an hL_an) ho M le_rfl
  rw [p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hψ_an hL_an M,
    p59_ampTaylorCoeff_pow_mul M L M] at hz
  simp only [↓reduceIte] at hz
  exact (sub_eq_zero.mp hz).trans hL_eq

private theorem p59_append_analytic_on {p m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {f : E → (Fin p → ℂ)} {g : E → (Fin m → ℂ)}
    (hf : ∀ i, AnalyticOnNhd ℂ (fun u => f u i) W)
    (hg : ∀ a, AnalyticOnNhd ℂ (fun u => g u a) W) :
    ∀ k : Fin (p + m), AnalyticOnNhd ℂ (fun u => Fin.append (f u) (g u) k) W := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun a => ?_) k
  · simpa [Fin.append_left] using hf i
  · simpa [Fin.append_right] using hg a

/-- Shared 3-term split at order `L + 1` for compositions `F_k (ε, Fin.append x (y_k (ε, x)))`. -/
private theorem p59_split_comp_linearization
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle) (hOsg : T_holo_osgood)
    {p m : ℕ} {S : Finset (Fin p)} {T : Finset (Fin (p + m))}
    {U : Set (Fin p → ℂ)} {V : Set (Fin (p + m) → ℂ)} {r : ℝ} {L D D_L : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hDL_le : D_L ≤ D) (hL_le : L + 1 ≤ D_L)
    {F₁ F₂ : ℂ × (Fin (p + m) → ℂ) → ℂ}
    {y₁ y₂ : ℂ × (Fin p → ℂ) → (Fin m → ℂ)}
    (hF₁ : AnalyticOnNhd ℂ F₁ (ball 0 r ×ˢ V)) (hF₂ : AnalyticOnNhd ℂ F₂ (ball 0 r ×ˢ V))
    (hFEq : JetIdealEq T V (L + 1) D F₁ F₂)
    (hy₁ : ∀ a, AnalyticOnNhd ℂ (fun u => y₁ u a) (ball 0 r ×ˢ U))
    (hy₂ : ∀ a, AnalyticOnNhd ℂ (fun u => y₂ u a) (ball 0 r ×ˢ U))
    (hMaps : ∀ u ∈ ball 0 r ×ˢ U, Fin.append u.2 (y₁ u) ∈ V ∧ Fin.append u.2 (y₂ u) ∈ V)
    (hy0 : ∀ x ∈ U, y₁ (0, x) = y₂ (0, x))
    (hZero : ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, Fin.append x (y₁ (0, x)) j = 0)
    (hIH : ∀ a, JetIdealEq S U L D_L (fun u => y₁ u a) (fun u => y₂ u a)) :
    (fun x => ampTaylorCoeff (fun ε =>
        F₁ (ε, Fin.append x (y₁ (ε, x))) - F₂ (ε, Fin.append x (y₂ (ε, x)))) (L + 1) -
      ∑ b : Fin m,
        k5PD (Fin.natAdd p b) (fun w => F₁ (0, w)) (Fin.append x (y₁ (0, x))) *
          ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1)) ∈
      k5LocIdeal S U (D_L - (L + 1) + 1) := by
  let δy : (Fin p → ℂ) → (Fin m → ℂ) :=
    fun x b => ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1)
  have hδy_an : ∀ b, AnalyticOnNhd ℂ (fun x => δy x b) U := fun b =>
    p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU hr (p59_anOn_sub (hy₁ b) (hy₂ b)) (L + 1)
  let y1t : ℂ × (Fin p → ℂ) → (Fin m → ℂ) :=
    fun u b => y₁ u b - u.1 ^ (L + 1) * δy u.2 b
  have hy1t_an : ∀ b, AnalyticOnNhd ℂ (fun u => y1t u b) (ball 0 r ×ˢ U) := fun b u hu =>
    p59_an_sub (hy₁ b u hu)
      (p59_an_mul (p59_an_comp (p59_an_pow_id (L + 1) u.1) analyticAt_fst)
        (p59_an_comp (g := fun x => δy x b) (f := Prod.snd) (hδy_an b u.2 hu.2) analyticAt_snd))
  refine (hId p S U hU).2.2.2.2.2.2.2.2.2.2.2 (D_L - (L + 1) + 1) _ fun x₀ hx₀ => ?_
  have hy1t_cont : ContinuousAt (fun u : ℂ × (Fin p → ℂ) => Fin.append u.2 (y1t u)) (0, x₀) :=
    (p59_an_pi fun k => p59_append_analytic_on (f := Prod.snd)
      (fun i u _ => p59_an_snd_proj i u)
      hy1t_an k (0, x₀) ⟨mem_ball_self hr, hx₀⟩).continuousAt
  have hy1t0 : ∀ x ∈ U, y1t (0, x) = y₁ (0, x) := fun x _ => by
    funext b; simp [y1t, zero_pow (Nat.succ_ne_zero L)]
  have hmemV0 : Fin.append x₀ (y1t (0, x₀)) ∈ V := by
    rw [hy1t0 x₀ hx₀]; exact (hMaps (0, x₀) ⟨mem_ball_self hr, hx₀⟩).1
  have hmem0 : ((0 : ℂ), x₀) ∈ ball (0 : ℂ) r ×ˢ U := ⟨mem_ball_self hr, hx₀⟩
  have hev : ∀ᶠ u : ℂ × (Fin p → ℂ) in 𝓝 (0, x₀),
      u ∈ ball 0 r ×ˢ U ∧ Fin.append u.2 (y1t u) ∈ V :=
    (Filter.eventually_of_mem ((isOpen_ball.prod hU).mem_nhds hmem0) fun _ h => h).and
      (hy1t_cont.eventually (hV.mem_nhds hmemV0))
  obtain ⟨ρ₀, hρ₀, hball0⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let ρ : ℝ := min ρ₀ r
  have hρ : 0 < ρ := lt_min hρ₀ hr
  have hρ_le : ρ ≤ r := min_le_right _ _
  let W : Set (Fin p → ℂ) := ball x₀ ρ
  have hW_open : IsOpen W := isOpen_ball
  have hprod_sub : ball (0 : ℂ) ρ ×ˢ W ⊆ ball ((0 : ℂ), x₀) ρ₀ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hu.1).trans_le (min_le_left _ _))
      ((Metric.mem_ball.mp hu.2).trans_le (min_le_left _ _))
  have hW_sub : W ⊆ U := fun x hx => (hball0 (0, x) (hprod_sub ⟨mem_ball_self hρ, hx⟩)).1.2
  refine ⟨W, hW_open, mem_ball_self hρ, hW_sub, ?_⟩
  have hdom_sub : ball (0 : ℂ) ρ ×ˢ W ⊆ ball 0 r ×ˢ U := Set.prod_mono (ball_subset_ball hρ_le) hW_sub
  have hF₁ρ : AnalyticOnNhd ℂ F₁ (ball 0 ρ ×ˢ V) := hF₁.mono (Set.prod_mono (ball_subset_ball hρ_le) Subset.rfl)
  have hF₂ρ : AnalyticOnNhd ℂ F₂ (ball 0 ρ ×ˢ V) := hF₂.mono (Set.prod_mono (ball_subset_ball hρ_le) Subset.rfl)
  have hy1t_eq_y2 : ∀ b, JetIdealEq S W (L + 1) D_L (fun u => y1t u b) (fun u => y₂ u b) := by
    intro b k hk
    obtain ⟨_, _, _, _, _, _, _, _, _, congrW, restrictU, _⟩ := hId p S W hW_open
    by_cases hkl : k ≤ L
    · have hres := (hId p S U hU).2.2.2.2.2.2.2.2.2.2.1 (D_L + 1) _ W hW_open hW_sub (hIH b k hkl)
      refine congrW (D_L + 1) _ _ hres fun x hx => ?_
      have hrew : (fun ε => y1t (ε, x) b - y₂ (ε, x) b) =
          fun ε => (y₁ (ε, x) b - y₂ (ε, x) b) - ε ^ (L + 1) * δy x b := funext fun ε => by
        dsimp only [y1t]; ring
      have hkne : k ≠ L + 1 := by omega
      rw [hrew, p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (p59_an_sub (p59_slice_eps_analytic hr (hy₁ b) (hW_sub hx)) (p59_slice_eps_analytic hr (hy₂ b) (hW_sub hx)))
        (p59_an_mul (p59_an_pow_id (L + 1) 0) analyticAt_const) k,
        p59_ampTaylorCoeff_pow_mul (L + 1) (δy x b) k]
      simp only [hkne, ↓reduceIte, sub_zero]
    · have hkeq : k = L + 1 := by omega
      subst hkeq
      refine congrW (D_L + 1) _ _ (p59_ideal_zero hW_open (D_L + 1)) fun x hx => ?_
      have hrew : (fun ε => y1t (ε, x) b - y₂ (ε, x) b) =
          fun ε => (y₁ (ε, x) b - y₂ (ε, x) b) - ε ^ (L + 1) * δy x b := funext fun ε => by
        dsimp only [y1t]; ring
      rw [hrew, p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (p59_an_sub (p59_slice_eps_analytic hr (hy₁ b) (hW_sub hx)) (p59_slice_eps_analytic hr (hy₂ b) (hW_sub hx)))
        (p59_an_mul (p59_an_pow_id (L + 1) 0) analyticAt_const) (L + 1),
        p59_ampTaylorCoeff_pow_mul (L + 1) (δy x b) (L + 1)]
      simp only [↓reduceIte]
      change 0 = δy x b - δy x b; ring
  have hcomp_2 : (fun x => ampTaylorCoeff
      (fun ε => F₁ (ε, Fin.append x (y1t (ε, x))) - F₁ (ε, Fin.append x (y₂ (ε, x)))) (L + 1)) ∈
      k5LocIdeal S W (D_L - (L + 1) + 1) := by
    have hF1_self : JetIdealEq T V (L + 1) D_L F₁ F₁ := fun k _ => by
      refine (hId (p + m) T V hV).2.2.2.2.2.2.2.2.2.1 (D_L + 1) _ _ (p59_ideal_zero hV (D_L + 1)) fun _ _ => ?_
      simp [ampTaylorCoeff]
    have hφ_eq : ∀ k : Fin (p + m), JetIdealEq S W (L + 1) D_L
        (fun u => Fin.append u.2 (y1t u) k) (fun u => Fin.append u.2 (y₂ u) k) := by
      intro k
      refine Fin.addCases (fun i => ?_) (fun b => ?_) k
      · intro j _
        refine (hId p S W hW_open).2.2.2.2.2.2.2.2.2.1 (D_L + 1) _ _ (p59_ideal_zero hW_open (D_L + 1)) fun _ _ => ?_
        simp [Fin.append_left, ampTaylorCoeff]
      · simpa only [Fin.append_right] using hy1t_eq_y2 b
    exact p59_clause3_moving_comp hCalc hId hSpD hTrunc hRing hBasic hOsg hW_open hV hρ (L + 1)
      hL_le
      (p59_append_analytic_on (f := Prod.snd) (fun i u _ => p59_an_snd_proj i u)
        (fun b => (hy1t_an b).mono hdom_sub))
      (p59_append_analytic_on (f := Prod.snd) (fun i u _ => p59_an_snd_proj i u)
        (fun b => (hy₂ b).mono hdom_sub))
      (fun u hu => ⟨(hball0 u (hprod_sub hu)).2, (hMaps u (hdom_sub hu)).2⟩)
      (fun x hx => by rw [hy1t0 x (hW_sub hx), hy0 x (hW_sub hx)])
      (fun x hx hxS => by rw [hy1t0 x (hW_sub hx)]; exact hZero x (hW_sub hx) hxS)
      hφ_eq hF₁ρ hF₁ρ hF1_self (L + 1) le_rfl
  have hcomp_3 : (fun x => ampTaylorCoeff
      (fun ε => F₁ (ε, Fin.append x (y₂ (ε, x))) - F₂ (ε, Fin.append x (y₂ (ε, x)))) (L + 1)) ∈
      k5LocIdeal S W (D_L - (L + 1) + 1) := by
    have hφ_self : ∀ k : Fin (p + m), JetIdealEq S W (L + 1) D_L
        (fun u => Fin.append u.2 (y₂ u) k) (fun u => Fin.append u.2 (y₂ u) k) := fun k j _ => by
      refine (hId p S W hW_open).2.2.2.2.2.2.2.2.2.1 (D_L + 1) _ _ (p59_ideal_zero hW_open (D_L + 1)) fun _ _ => ?_
      simp [ampTaylorCoeff]
    exact p59_clause3_moving_comp hCalc hId hSpD hTrunc hRing hBasic hOsg hW_open hV hρ (L + 1)
      hL_le
      (p59_append_analytic_on (f := Prod.snd) (fun i u _ => p59_an_snd_proj i u)
        (fun b => (hy₂ b).mono hdom_sub))
      (p59_append_analytic_on (f := Prod.snd) (fun i u _ => p59_an_snd_proj i u)
        (fun b => (hy₂ b).mono hdom_sub))
      (fun u hu => ⟨(hMaps u (hdom_sub hu)).2, (hMaps u (hdom_sub hu)).2⟩)
      (fun _ _ => rfl)
      (fun x hx hxS => by rw [← hy0 x (hW_sub hx)]; exact hZero x (hW_sub hx) hxS)
      hφ_self hF₁ρ hF₂ρ (p59_jetIdeal_mono hCalc hV le_rfl hDL_le hFEq) (L + 1) le_rfl
  obtain ⟨_, _, addSubW, _, _, _, _, _, _, congrW, _, _⟩ := hId p S W hW_open
  refine congrW (D_L - (L + 1) + 1) _ _ (addSubW _ _ _ hcomp_2 hcomp_3).1 fun x hx => ?_
  -- Apply `p59_ampTaylorCoeff_perturb` to `F₁ (ε, Fin.append x (y1t (ε, x) + ε^(L+1) • δy x)) - F₁ (ε, Fin.append x (y1t (ε, x)))`
  let Φx : ℂ × (Fin m → ℂ) → ℂ := fun q => F₁ (q.1, Fin.append x q.2)
  have hΦx : AnalyticAt ℂ Φx (0, y1t (0, x)) := by
    have happ : AnalyticAt ℂ (fun q : ℂ × (Fin m → ℂ) => (q.1, Fin.append x q.2)) (0, y1t (0, x)) :=
      analyticAt_fst.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun b => ?_) k
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_right]; exact p59_an_snd_proj b (0, y1t (0, x)))
    exact p59_an_comp (g := F₁) (hF₁ (0, Fin.append x (y1t (0, x)))
      ⟨mem_ball_self hr, by rw [hy1t0 x (hW_sub hx)]; exact (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).1⟩) happ
  have hu_an : AnalyticAt ℂ (fun ε => y1t (ε, x)) 0 :=
    p59_an_pi fun b => p59_slice_eps_analytic hρ ((hy1t_an b).mono hdom_sub) hx
  have hpert := p59_ampTaylorCoeff_perturb hCirc hTrunc hRing hBasic (M := L + 1) (Nat.succ_pos L) (v := δy x) hu_an hΦx
  have hy1t_plus : (fun ε => Φx (ε, y1t (ε, x) + ε ^ (L + 1) • δy x) - Φx (ε, y1t (ε, x))) =
      fun ε => Φx (ε, y₁ (ε, x)) - Φx (ε, y1t (ε, x)) := by
    funext ε
    have hpt : y1t (ε, x) + ε ^ (L + 1) • δy x = y₁ (ε, x) := by funext b; simp [y1t]
    rw [hpt]
  rw [hy1t_plus] at hpert
  have hpd_match : ∀ b : Fin m,
      k5PD b (fun y => Φx (0, y)) (y1t (0, x)) =
        k5PD (Fin.natAdd p b) (fun w => F₁ (0, w)) (Fin.append x (y₁ (0, x))) := by
    intro b
    rw [hy1t0 x (hW_sub hx)]
    let Lapp : (Fin m → ℂ) →L[ℂ] (Fin (p + m) → ℂ) :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun v => Fin.append (0 : Fin p → ℂ) v
           map_add' := fun v w => by funext k; refine Fin.addCases (fun i => by simp) (fun c => by simp) k
           map_smul' := fun c v => by funext k; refine Fin.addCases (fun i => by simp) (fun d => by simp) k } :
          (Fin m → ℂ) →ₗ[ℂ] (Fin (p + m) → ℂ))
    have hslice : HasFDerivAt (fun y : Fin m → ℂ => Fin.append x y) Lapp (y₁ (0, x)) := by
      have h := (hasFDerivAt_const (Fin.append x (0 : Fin m → ℂ)) (y₁ (0, x))).add (Lapp.hasFDerivAt (x := y₁ (0, x)))
      rw [zero_add] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      funext k; refine Fin.addCases (fun i => by simp [Lapp]) (fun c => by simp [Lapp]) k
    have hF10 : DifferentiableAt ℂ (fun w => F₁ (0, w)) (Fin.append x (y₁ (0, x))) :=
      (AnalyticAt.comp (g := F₁) (f := fun w : Fin (p + m) → ℂ => ((0 : ℂ), w))
        (hF₁ (0, Fin.append x (y₁ (0, x))) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).1⟩)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have h1 := (hF10.hasFDerivAt.comp (y₁ (0, x)) hslice).fderiv
    have hv := congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin m => ℂ) b (1 : ℂ))) h1
    have hsing : Fin.append (0 : Fin p → ℂ) (Pi.single (M := fun _ : Fin m => ℂ) b (1 : ℂ)) =
        Pi.single (M := fun _ : Fin (p + m) => ℂ) (Fin.natAdd p b) (1 : ℂ) := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun c => ?_) k
      · have hne : Fin.castAdd m i ≠ Fin.natAdd p b := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [Fin.append_left, hne]
      · simp [Fin.append_right, Pi.single_apply]
    simpa only [Function.comp_def, Φx, k5PD, ContinuousLinearMap.comp_apply, Lapp,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hsing] using hv
  simp_rw [hpd_match] at hpert
  have han1 : AnalyticAt ℂ (fun ε => F₁ (ε, Fin.append x (y₁ (ε, x)))) 0 :=
    p59_an_comp (g := F₁) (f := fun ε : ℂ => (ε, Fin.append x (y₁ (ε, x))))
      (hF₁ (0, Fin.append x (y₁ (0, x))) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).1⟩)
      (analyticAt_id.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun b => ?_) k
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_right]; exact p59_slice_eps_analytic hr (hy₁ b) (hW_sub hx)))
  have han2 : AnalyticAt ℂ (fun ε => F₁ (ε, Fin.append x (y1t (ε, x)))) 0 :=
    p59_an_comp (g := F₁) (f := fun ε : ℂ => (ε, Fin.append x (y1t (ε, x))))
      (hF₁ (0, Fin.append x (y1t (0, x))) ⟨mem_ball_self hr, by rw [hy1t0 x (hW_sub hx)]; exact (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).1⟩)
      (analyticAt_id.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun b => ?_) k
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_right]; exact p59_slice_eps_analytic hρ ((hy1t_an b).mono hdom_sub) hx))
  have han3 : AnalyticAt ℂ (fun ε => F₁ (ε, Fin.append x (y₂ (ε, x)))) 0 :=
    p59_an_comp (g := F₁) (f := fun ε : ℂ => (ε, Fin.append x (y₂ (ε, x))))
      (hF₁ (0, Fin.append x (y₂ (0, x))) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).2⟩)
      (analyticAt_id.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun b => ?_) k
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_right]; exact p59_slice_eps_analytic hr (hy₂ b) (hW_sub hx)))
  have han4 : AnalyticAt ℂ (fun ε => F₂ (ε, Fin.append x (y₂ (ε, x)))) 0 :=
    p59_an_comp (g := F₂) (f := fun ε : ℂ => (ε, Fin.append x (y₂ (ε, x))))
      (hF₂ (0, Fin.append x (y₂ (0, x))) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hW_sub hx⟩).2⟩)
      (analyticAt_id.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun b => ?_) k
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_right]; exact p59_slice_eps_analytic hr (hy₂ b) (hW_sub hx)))
  have h12 := p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic han1 han2 (L + 1)
  have h23 := p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic han2 han3 (L + 1)
  have h34 := p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic han3 han4 (L + 1)
  have h14 := p59_ampTaylorCoeff_sub_lin hTrunc hRing hBasic han1 han4 (L + 1)
  change ampTaylorCoeff (fun ε => F₁ (ε, Fin.append x (y1t (ε, x))) - F₁ (ε, Fin.append x (y₂ (ε, x)))) (L + 1) +
      ampTaylorCoeff (fun ε => F₁ (ε, Fin.append x (y₂ (ε, x))) - F₂ (ε, Fin.append x (y₂ (ε, x)))) (L + 1) =
    ampTaylorCoeff (fun ε => F₁ (ε, Fin.append x (y₁ (ε, x))) - F₂ (ε, Fin.append x (y₂ (ε, x)))) (L + 1) -
      ∑ b : Fin m, k5PD (Fin.natAdd p b) (fun w => F₁ (0, w)) (Fin.append x (y₁ (0, x))) * δy x b
  rw [← hpert, h12, h23, h34, h14]
  ring

private theorem p59_clause4_implicit
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle) (hOsg : T_holo_osgood)
    {p m : ℕ} {S : Finset (Fin p)} {T : Finset (Fin (p + m))}
    {U : Set (Fin p → ℂ)} {V : Set (Fin (p + m) → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hND : N * (N + 1) ≤ D)
    {F₁ F₂ : ℂ × (Fin (p + m) → ℂ) → (Fin m → ℂ)}
    {y₁ y₂ : ℂ × (Fin p → ℂ) → (Fin m → ℂ)}
    (hF₁ : ∀ a, AnalyticOnNhd ℂ (fun u => F₁ u a) (ball 0 r ×ˢ V))
    (hF₂ : ∀ a, AnalyticOnNhd ℂ (fun u => F₂ u a) (ball 0 r ×ˢ V))
    (hFEq : ∀ a, JetIdealEq T V N D (fun u => F₁ u a) (fun u => F₂ u a))
    (hy₁ : ∀ a, AnalyticOnNhd ℂ (fun u => y₁ u a) (ball 0 r ×ˢ U))
    (hy₂ : ∀ a, AnalyticOnNhd ℂ (fun u => y₂ u a) (ball 0 r ×ˢ U))
    (hMaps : ∀ u ∈ ball 0 r ×ˢ U, Fin.append u.2 (y₁ u) ∈ V ∧ Fin.append u.2 (y₂ u) ∈ V)
    (hy0 : ∀ x ∈ U, y₁ (0, x) = y₂ (0, x))
    (hZero : ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, Fin.append x (y₁ (0, x)) j = 0)
    (hEq : ∀ u ∈ ball 0 r ×ˢ U, F₁ (u.1, Fin.append u.2 (y₁ u)) = F₂ (u.1, Fin.append u.2 (y₂ u)))
    (hDet : ∀ x ∈ U, (Matrix.of fun (a b : Fin m) =>
      k5PD (Fin.natAdd p b) (fun w => F₁ (0, w) a) (Fin.append x (y₁ (0, x)))).det ≠ 0) :
    ∀ a : Fin m, JetIdealEq S U N (D - N * (N + 1)) (fun u => y₁ u a) (fun u => y₂ u a) := by
  let J : (Fin p → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun x =>
    Matrix.of fun a b => k5PD (Fin.natAdd p b) (fun w => F₁ (0, w) a) (Fin.append x (y₁ (0, x)))
  have hJ_an : ∀ a b, AnalyticOnNhd ℂ (fun x => J x a b) U := by
    intro a b x hx
    have hpd := p59_k5PD_analytic_on hV (hF₁ a) (Fin.natAdd p b)
    have harg : AnalyticAt ℂ (fun y : Fin p → ℂ => ((0 : ℂ), Fin.append y (y₁ (0, y)))) x :=
      analyticAt_const.prod (p59_an_pi fun k => by
        refine Fin.addCases (fun i => ?_) (fun c => ?_) k
        · simp only [Fin.append_left]; exact p59_an_proj i x
        · simp only [Fin.append_right]
          exact p59_an_comp (g := fun u => y₁ u c) (f := fun y : Fin p → ℂ => ((0 : ℂ), y))
            (hy₁ c (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_const.prod analyticAt_id))
    exact p59_an_comp (g := fun u => k5PD (Fin.natAdd p b) (fun w => F₁ (u.1, w) a) u.2)
      (hpd (0, Fin.append x (y₁ (0, x))) ⟨mem_ball_self hr, (hMaps (0, x) ⟨mem_ball_self hr, hx⟩).1⟩) harg
  have hJinv_an := p59_matrix_inv_analytic_on hJ_an hDet
  have hRec : ∀ L ≤ N, ∀ a : Fin m,
      JetIdealEq S U L (D - L * (L + 1)) (fun u => y₁ u a) (fun u => y₂ u a) := by
    intro L
    induction L with
    | zero =>
      intro _ a l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ (p59_ideal_zero hU (D + 1)) fun x hx => ?_
      simp [p59_ampTaylorCoeff_zero, hy0 x hx]
    | succ L ih =>
      intro hLN
      have hIH := ih (Nat.le_of_succ_le hLN)
      let D_L : ℕ := D - L * (L + 1)
      let D_next : ℕ := D - (L + 1) * (L + 2)
      have hquad : (L + 1) * (L + 2) ≤ D := by
        have h1 : (L + 1) * (L + 2) ≤ N * (N + 1) := Nat.mul_le_mul hLN (Nat.succ_le_succ hLN)
        exact h1.trans hND
      have hL_le : L + 1 ≤ D_L := by
        dsimp only [D_L]
        have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := by nlinarith
        omega
      have hnext_le : D_next ≤ D_L - (L + 1) := by
        dsimp only [D_next, D_L]
        have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := by nlinarith
        omega
      have hJmul : ∀ a : Fin m,
          (fun x => ∑ b : Fin m, J x a b * ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1)) ∈
            k5LocIdeal S U (D_next + 1) := by
        intro a
        have hsp := p59_split_comp_linearization hCalc hId hSpD hTrunc hRing hBasic hCirc hOsg
          hU hV hr (Nat.sub_le D _) hL_le (hF₁ a) (hF₂ a)
          (p59_jetIdeal_mono hCalc hV hLN le_rfl (hFEq a)) hy₁ hy₂ hMaps hy0 hZero hIH
        have hmono := hCalc.2.2.2.2.1 p S U hU _ (Nat.succ_le_succ hnext_le) hsp
        obtain ⟨c0U, _, _, mulU, _, _, _, _, _, congrU, _, _⟩ := hId p S U hU
        have hneg := zero_add (D_next + 1) ▸ mulU 0 (D_next + 1) _ _
          ((c0U _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) hmono
        refine congrU (D_next + 1) _ _ hneg fun x hx => ?_
        have hz0 : ampTaylorCoeff (fun ε => F₁ (ε, Fin.append x (y₁ (ε, x))) a -
            F₂ (ε, Fin.append x (y₂ (ε, x))) a) (L + 1) = 0 := by
          have hev0 : (fun ε => F₁ (ε, Fin.append x (y₁ (ε, x))) a - F₂ (ε, Fin.append x (y₂ (ε, x))) a) =ᶠ[𝓝 (0 : ℂ)]
              fun _ => (0 : ℂ) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
            rw [congrFun (hEq (ε, x) ⟨hε, hx⟩) a, sub_self]
          rw [p59_ampTaylorCoeff_congr_eq hev0 (L + 1)]
          simp [ampTaylorCoeff]
        change (-1 : ℂ) * (ampTaylorCoeff _ (L + 1) - ∑ b : Fin m, J x a b * _) = _
        rw [hz0]; ring
      intro a l hl
      by_cases hlL : l ≤ L
      · exact hCalc.2.2.2.2.1 p S U hU _ (by omega : D_next + 1 ≤ D_L + 1) (hIH a l hlL)
      · have hle : l = L + 1 := by omega
        subst hle
        obtain ⟨c0U, _, _, mulU, _, _, _, _, _, congrU, _, _⟩ := hId p S U hU
        have hcomb : (fun x => ∑ q : Fin m, (J x)⁻¹ a q *
            (∑ b : Fin m, J x q b * ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1))) ∈
            k5LocIdeal S U (D_next + 1) := by
          refine p59_ideal_finset_sum hId hU (D_next + 1) Finset.univ _ fun q _ => ?_
          exact congrU (D_next + 1) _ _
            (zero_add (D_next + 1) ▸ mulU 0 (D_next + 1) _ _ ((c0U _).2 (hJinv_an a q)) (hJmul q))
            fun _ _ => rfl
        refine congrU (D_next + 1) _ _ hcomb fun x hx => ?_
        have hmul : (J x)⁻¹ * J x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hDet x hx))
        calc ∑ q : Fin m, (J x)⁻¹ a q *
              (∑ b : Fin m, J x q b * ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1))
            = ∑ b : Fin m, (∑ q : Fin m, (J x)⁻¹ a q * J x q b) *
                ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
          _ = ∑ b : Fin m, ((1 : Matrix (Fin m) (Fin m) ℂ) a b) *
                ampTaylorCoeff (fun ε => y₁ (ε, x) b - y₂ (ε, x) b) (L + 1) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [show (∑ q : Fin m, (J x)⁻¹ a q * J x q b) = ((J x)⁻¹ * J x) a b from rfl, hmul]
          _ = ampTaylorCoeff (fun ε => y₁ (ε, x) a - y₂ (ε, x) a) (L + 1) := by
              simp [Matrix.one_apply]
  exact hRec N le_rfl

/-! ## Section 5: Clause 5 (Small-time analytic ODE around `t = 0`) -/

private theorem p59_clause5_small_time_ode
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle) (hOsg : T_holo_osgood)
    {p m : ℕ} {S : Finset (Fin p)} {T : Finset (Fin (p + 1 + m))}
    {U : Set (Fin p → ℂ)} {ρ : ℝ} {V : Set (Fin (p + 1 + m) → ℂ)} {r : ℝ} {N D : ℕ}
    {W₁ W₂ : ℂ × (Fin (p + 1 + m) → ℂ) → (Fin m → ℂ)}
    {u₁ u₂ : ℂ × (Fin (p + 1) → ℂ) → (Fin m → ℂ)}
    (hU : IsOpen U) (hρ : 0 < ρ) (hV : IsOpen V) (hr : 0 < r) (hND : N * (N + 1) ≤ D)
    (hW₁ : ∀ a, AnalyticOnNhd ℂ (fun q => W₁ q a) (ball 0 r ×ˢ V))
    (hW₂ : ∀ a, AnalyticOnNhd ℂ (fun q => W₂ q a) (ball 0 r ×ˢ V))
    (hWEq : ∀ a, JetIdealEq T V N D (fun q => W₁ q a) (fun q => W₂ q a))
    (hu₁ : ∀ a, AnalyticOnNhd ℂ (fun q => u₁ q a)
      (ball 0 r ×ˢ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}))
    (hu₂ : ∀ a, AnalyticOnNhd ℂ (fun q => u₂ q a)
      (ball 0 r ×ˢ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}))
    (hMaps : ∀ q ∈ ball 0 r ×ˢ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ},
      Fin.append q.2 (u₁ q) ∈ V ∧ Fin.append q.2 (u₂ q) ∈ V)
    (hu0 : ∀ w ∈ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}, u₁ (0, w) = u₂ (0, w))
    (hZero : ∀ w ∈ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ},
      (∀ i ∈ insert (Fin.last p) (S.map ⟨Fin.castSucc, Fin.castSucc_injective p⟩), w i = 0) →
      ∀ j ∈ T, Fin.append w (u₁ (0, w)) j = 0)
    (hInit : ∀ a, JetIdealEq S U N D
      (fun q => u₁ (q.1, Fin.snoc q.2 0) a) (fun q => u₂ (q.1, Fin.snoc q.2 0) a))
    (hODE : ∀ q ∈ ball 0 r ×ˢ {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}, ∀ a,
      k5PD (Fin.last p) (fun w => u₁ (q.1, w) a) q.2 = W₁ (q.1, Fin.append q.2 (u₁ q)) a ∧
      k5PD (Fin.last p) (fun w => u₂ (q.1, w) a) q.2 = W₂ (q.1, Fin.append q.2 (u₂ q)) a) :
    ∀ a : Fin m, JetIdealEq
      (insert (Fin.last p) (S.map ⟨Fin.castSucc, Fin.castSucc_injective p⟩))
      {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}
      N (D - N * (N + 1)) (fun q => u₁ q a) (fun q => u₂ q a) := by
  let S_xt : Finset (Fin (p + 1)) :=
    insert (Fin.last p) (S.map ⟨Fin.castSucc, Fin.castSucc_injective p⟩)
  let U_xt : Set (Fin (p + 1) → ℂ) := {w : Fin (p + 1) → ℂ | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}
  have hU_xt : IsOpen U_xt := by
    change IsOpen (((fun w : Fin (p + 1) → ℂ => Fin.init w) ⁻¹' U) ∩
      ((fun w : Fin (p + 1) → ℂ => w (Fin.last p)) ⁻¹' ball (0 : ℂ) ρ))
    exact (hU.preimage (continuous_pi fun i => continuous_apply i.castSucc)).inter
      ((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage (continuous_apply (Fin.last p)))
  have hsnoc_mem : ∀ x ∈ U, Fin.snoc x (0 : ℂ) ∈ U_xt := fun x hx =>
    ⟨by simpa [Fin.init_snoc] using hx, by simp [mem_ball_self hρ]⟩
  have hfoldr_snoc : ∀ (ls : List (Fin p)) (f : (Fin (p + 1) → ℂ) → ℂ),
      AnalyticOnNhd ℂ f U_xt → ∀ x ∈ U,
        (ls.map Fin.castSucc).foldr k5PD f (Fin.snoc x (0 : ℂ)) =
          ls.foldr k5PD (fun y => f (Fin.snoc y (0 : ℂ))) x := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _; rfl
    | cons i rest ih =>
      intro f hf x hx
      have hrest_eq : Set.EqOn (fun y => (rest.map Fin.castSucc).foldr k5PD f (Fin.snoc y 0))
          (rest.foldr k5PD (fun y => f (Fin.snoc y 0))) U := fun y hy => ih f hf y hy
      let Lsnoc : (Fin p → ℂ) →L[ℂ] (Fin (p + 1) → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => Fin.snoc v (0 : ℂ)
            map_add' := fun v w => by
              funext k
              refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
            map_smul' := fun c v => by
              funext k
              refine Fin.lastCases ?_ (fun j => ?_) k <;> simp }
      have hsnoc_diff : HasFDerivAt (fun y : Fin p → ℂ => Fin.snoc y (0 : ℂ)) Lsnoc x :=
        Lsnoc.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have h1 := ((p59_foldr_k5PD_analytic hU_xt (rest.map Fin.castSucc) hf (Fin.snoc x 0)
        (hsnoc_mem x hx)).differentiableAt.hasFDerivAt.comp x hsnoc_diff).fderiv
      have hv := congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ))) h1
      have hsing : Fin.snoc (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ)) (0 : ℂ) =
          Pi.single (M := fun _ : Fin (p + 1) => ℂ) i.castSucc (1 : ℂ) := by
        funext k
        refine Fin.lastCases (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]) (fun j => ?_) k
        simp [Pi.single_apply, Fin.castSucc_inj]
      have hcongr := congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ)))
        (hrest_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
      change fderiv ℂ ((rest.map Fin.castSucc).foldr k5PD f) (Fin.snoc x 0) (Pi.single i.castSucc 1) =
        fderiv ℂ (rest.foldr k5PD (fun y => f (Fin.snoc y 0))) x (Pi.single i 1)
      rw [← hcongr]
      simpa only [Function.comp_def, k5PD, ContinuousLinearMap.comp_apply, Lsnoc,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hsing] using hv.symm
  have hRec : ∀ L ≤ N, ∀ a : Fin m,
      JetIdealEq S_xt U_xt L (D - L * (L + 1)) (fun q => u₁ q a) (fun q => u₂ q a) := by
    intro L
    induction L with
    | zero =>
      intro _ a l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      refine (hId (p + 1) S_xt U_xt hU_xt).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _
        (p59_ideal_zero hU_xt (D + 1)) fun w hw => ?_
      simp [p59_ampTaylorCoeff_zero, hu0 w hw]
    | succ L ih =>
      intro hLN
      have hIH := ih (Nat.le_of_succ_le hLN)
      let D_L : ℕ := D - L * (L + 1)
      let D_next : ℕ := D - (L + 1) * (L + 2)
      have hquad : (L + 1) * (L + 2) ≤ D := (Nat.mul_le_mul hLN (Nat.succ_le_succ hLN)).trans hND
      have hL_le : L + 1 ≤ D_L := by
        dsimp only [D_L]; have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := (by nlinarith)
        omega
      have hnext_le : D_next ≤ D_L - (L + 1) := by
        dsimp only [D_next, D_L]; have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := (by nlinarith)
        omega
      let δu : Fin m → (Fin (p + 1) → ℂ) → ℂ := fun a w =>
        ampTaylorCoeff (fun ε => u₁ (ε, w) a - u₂ (ε, w) a) (L + 1)
      have hδu_an : ∀ a, AnalyticOnNhd ℂ (δu a) U_xt := fun a =>
        p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU_xt hr (p59_anOn_sub (hu₁ a) (hu₂ a)) (L + 1)
      -- PDE residual on `U_xt`: `k5PD (Fin.last p) (δu a) - ∑ b, J a b * δu b ∈ I_{S_xt}^{D_next + 1}`
      have hResid : ∀ a : Fin m,
          (fun w => k5PD (Fin.last p) (δu a) w -
            ∑ b : Fin m, k5PD (Fin.natAdd (p + 1) b) (fun z => W₁ (0, z) a) (Fin.append w (u₁ (0, w))) *
              δu b w) ∈ k5LocIdeal S_xt U_xt (D_next + 1) := by
        intro a
        have hsp := p59_split_comp_linearization hCalc hId hSpD hTrunc hRing hBasic hCirc hOsg
          hU_xt hV hr (Nat.sub_le D _) hL_le (hW₁ a) (hW₂ a)
          (p59_jetIdeal_mono hCalc hV hLN le_rfl (hWEq a)) hu₁ hu₂ hMaps hu0 hZero hIH
        have hmono := hCalc.2.2.2.2.1 (p + 1) S_xt U_xt hU_xt _ (Nat.succ_le_succ hnext_le) hsp
        refine (hId (p + 1) S_xt U_xt hU_xt).2.2.2.2.2.2.2.2.2.1 (D_next + 1) _ _ hmono fun w hw => ?_
        congr 1
        rw [p59_ampTaylorCoeff_k5PD_comm hSpD hTrunc hU_xt hr (p59_anOn_sub (hu₁ a) (hu₂ a)) (L + 1) (Fin.last p) hw]
        refine p59_ampTaylorCoeff_congr_eq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun ε hε => ?_) (L + 1)
        have h1 : DifferentiableAt ℂ (fun y => u₁ (ε, y) a) w :=
          (AnalyticAt.comp (g := fun q => u₁ q a) (f := fun y : Fin (p + 1) → ℂ => (ε, y))
            (hu₁ a (ε, w) ⟨hε, hw⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
        have h2 : DifferentiableAt ℂ (fun y => u₂ (ε, y) a) w :=
          (AnalyticAt.comp (g := fun q => u₂ q a) (f := fun y : Fin (p + 1) → ℂ => (ε, y))
            (hu₂ a (ε, w) ⟨hε, hw⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
        have hsub : k5PD (Fin.last p) (fun y => u₁ (ε, y) a - u₂ (ε, y) a) w =
            k5PD (Fin.last p) (fun y => u₁ (ε, y) a) w - k5PD (Fin.last p) (fun y => u₂ (ε, y) a) w := by
          simp only [k5PD]; rw [fderiv_fun_sub h1 h2, sub_apply]
        rw [hsub, (hODE (ε, w) ⟨hε, hw⟩ a).1, (hODE (ε, w) ⟨hε, hw⟩ a).2]
      have hJ_an : ∀ a b : Fin m, AnalyticOnNhd ℂ
          (fun w => k5PD (Fin.natAdd (p + 1) b) (fun z => W₁ (0, z) a) (Fin.append w (u₁ (0, w)))) U_xt := by
        intro a b w hw
        have hpd := p59_k5PD_analytic_on hV (hW₁ a) (Fin.natAdd (p + 1) b)
        have harg : AnalyticAt ℂ (fun y : Fin (p + 1) → ℂ => ((0 : ℂ), Fin.append y (u₁ (0, y)))) w :=
          analyticAt_const.prod (p59_an_pi fun k => by
            refine Fin.addCases (fun i => ?_) (fun c => ?_) k
            · simp only [Fin.append_left]; exact p59_an_proj i w
            · simp only [Fin.append_right]
              exact p59_an_comp (g := fun q => u₁ q c) (f := fun y : Fin (p + 1) → ℂ => ((0 : ℂ), y))
                (hu₁ c (0, w) ⟨mem_ball_self hr, hw⟩) (analyticAt_const.prod analyticAt_id))
        exact p59_an_comp (g := fun q => k5PD (Fin.natAdd (p + 1) b) (fun z => W₁ (q.1, z) a) q.2)
          (hpd (0, Fin.append w (u₁ (0, w))) ⟨mem_ball_self hr, (hMaps (0, w) ⟨mem_ball_self hr, hw⟩).1⟩) harg
      -- Inner induction on `j ≤ D_next`: `∀ a, δu a ∈ k5LocIdeal S_xt U_xt (j + 1)`
      have hInner : ∀ j ≤ D_next, ∀ a : Fin m, δu a ∈ k5LocIdeal S_xt U_xt (j + 1) := by
        intro j
        induction j with
        | zero =>
          intro _ a
          refine (hCalc.1 (p + 1) S_xt U_xt hU_xt 1 (δu a) (hδu_an a)).2 fun w hw hwS L_ls hlen _ => ?_
          cases L_ls with
          | nil =>
            have hlast : w (Fin.last p) = 0 := hwS (Fin.last p) (Finset.mem_insert_self _ _)
            have hsn : w = Fin.snoc (Fin.init w) (0 : ℂ) := by
              funext k; refine Fin.lastCases (by simp [hlast]) (fun i => by simp [Fin.init]) k
            have hxS : ∀ i ∈ S, Fin.init w i = 0 := fun i hi =>
              hwS i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
            have hvan := p59_ideal_vanish hCalc hId hU (hInit a (L + 1) hLN)
              (Fin.init w) hw.1 hxS [] (by omega) (by simp)
            simpa only [List.foldr_nil, δu, ← hsn] using hvan
          | cons _ _ => simp at hlen
        | succ j ihj =>
          intro hj_le a
          have hIHj := ihj (Nat.le_of_succ_le hj_le)
          obtain ⟨c0, _, addSub, mul, _, _, _, _, _, congr, _, _⟩ := hId (p + 1) S_xt U_xt hU_xt
          have hsum_mem : (fun w => ∑ b : Fin m,
              k5PD (Fin.natAdd (p + 1) b) (fun z => W₁ (0, z) a) (Fin.append w (u₁ (0, w))) * δu b w) ∈
              k5LocIdeal S_xt U_xt (j + 1) :=
            p59_ideal_finset_sum hId hU_xt (j + 1) Finset.univ _ fun b _ =>
              congr (j + 1) _ _ (zero_add (j + 1) ▸ mul 0 (j + 1) _ _ ((c0 _).2 (hJ_an a b)) (hIHj b))
                fun _ _ => rfl
          have hres_j := hCalc.2.2.2.2.1 (p + 1) S_xt U_xt hU_xt _ (by omega : j + 1 ≤ D_next + 1) (hResid a)
          have hdt_mem : k5PD (Fin.last p) (δu a) ∈ k5LocIdeal S_xt U_xt (j + 1) :=
            congr (j + 1) _ _ (addSub (j + 1) _ _ hres_j hsum_mem).1 fun _ _ => by simp
          refine (hCalc.1 (p + 1) S_xt U_xt hU_xt (j + 2) (δu a) (hδu_an a)).2 fun w hw hwS L_ls hlen hmem => ?_
          by_cases hlast_in : Fin.last p ∈ L_ls
          · obtain ⟨L', hL'len, hL'sub, hL'eq⟩ := p59_foldr_k5PD_extract hU_xt (Fin.last p) L_ls hlast_in
            rw [hL'eq (hδu_an a) w hw]
            exact p59_ideal_vanish hCalc hId hU_xt hdt_mem w hw hwS L' (by omega)
              (fun i hi => hmem i (hL'sub i hi))
          · -- All indices in `L_ls` are in `S.map castSucc`!
            have hex : ∃ ls : List (Fin p), L_ls = ls.map Fin.castSucc ∧ ∀ i ∈ ls, i ∈ S := by
              clear hlen
              induction L_ls with
              | nil => exact ⟨[], rfl, by simp⟩
              | cons k rest ihr =>
                have hk_ne : k ≠ Fin.last p := fun h => hlast_in (h ▸ List.mem_cons_self)
                have hk_mem := hmem k List.mem_cons_self
                rcases Finset.mem_insert.mp hk_mem with hlast | hmap
                · exact absurd hlast hk_ne
                · obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hmap
                  obtain ⟨ls, hls, hlsS⟩ := ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
                    (fun h => hlast_in (List.mem_cons_of_mem _ h))
                  exact ⟨i :: ls, by simp [hls], fun q hq => by
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact hiS
                    · exact hlsS q hq'⟩
            obtain ⟨ls, rfl, hlsS⟩ := hex
            have hlast0 : w (Fin.last p) = 0 := hwS (Fin.last p) (Finset.mem_insert_self _ _)
            have hsn : w = Fin.snoc (Fin.init w) (0 : ℂ) := by
              funext k; refine Fin.lastCases (by simp [hlast0]) (fun i => by simp [Fin.init]) k
            rw [hsn, hfoldr_snoc ls (δu a) (hδu_an a) (Fin.init w) hw.1]
            have hxS : ∀ i ∈ S, Fin.init w i = 0 := fun i hi =>
              hwS i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
            have hinit_j := hCalc.2.2.2.2.1 p S U hU _ (by omega : j + 2 ≤ D + 1) (hInit a (L + 1) hLN)
            rw [List.length_map] at hlen
            exact p59_ideal_vanish hCalc hId hU hinit_j (Fin.init w) hw.1 hxS ls hlen hlsS
      intro a l hl
      by_cases hlL : l ≤ L
      · exact hCalc.2.2.2.2.1 (p + 1) S_xt U_xt hU_xt _ (by omega : D_next + 1 ≤ D_L + 1) (hIH a l hlL)
      · have hle : l = L + 1 := by omega
        subst hle
        exact hInner D_next le_rfl a
  exact hRec N le_rfl

/-! ## Section 6: Clause 6 (Real-segment zero-linearization Banach path ODE) -/

private theorem p59_analyticAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (n : ℕ) : ∀ {f : ℂ → E} {z : ℂ}, AnalyticAt ℂ f z → AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => intro f z hf; simpa using hf
  | succ n ih =>
    intro f z hf
    have h1 := ((ContinuousLinearMap.apply ℂ E (1 : ℂ)).analyticAt _).comp (ih hf).fderiv
    refine h1.congr ?_
    filter_upwards [(ih hf).eventually_analyticAt] with w hw
    have hd := hw.differentiableAt.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_id w)
    change fderiv ℂ (iteratedDeriv n f) w 1 = iteratedDeriv (n + 1) f w
    rw [iteratedDeriv_succ]
    exact hd.deriv.symm

private theorem p59_clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (n : ℕ) :
    ∀ (f : ℂ → E) (z : ℂ), AnalyticAt ℂ f z →
      iteratedDeriv n (fun w => L (f w)) z = L (iteratedDeriv n f z) := by
  induction n with
  | zero => intro f z _; simp
  | succ n ih =>
    intro f z hf
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : (fun w => iteratedDeriv n (fun u => L (f u)) w) =ᶠ[𝓝 z]
        fun w => L (iteratedDeriv n f w) := by
      filter_upwards [hf.eventually_analyticAt] with w hw
      exact ih f w hw
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n f) z := (p59_analyticAt_iteratedDeriv n hf).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt z hdiff.hasDerivAt).deriv

private theorem p59_clm_foldr_fderiv {p : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (L : E →L[ℂ] F) (ls : List (Fin p)) :
    ∀ (f : (Fin p → ℂ) → E), AnalyticOnNhd ℂ f U →
      ∀ x ∈ U,
        ls.foldr (fun j g y => fderiv ℂ g y (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ)))
          (fun y => L (f y)) x =
        L (ls.foldr (fun j g y => fderiv ℂ g y (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) f x) := by
  induction ls with
  | nil => intro _ _ _ _; rfl
  | cons i rest ih =>
    intro f hf x hx
    have hrest_an : AnalyticOnNhd ℂ
        (rest.foldr (fun j g y => fderiv ℂ g y (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) f) U := by
      clear ih
      induction rest with
      | nil => exact hf
      | cons j r' ihr =>
        intro y hy
        change AnalyticAt ℂ (fun z => fderiv ℂ _ z (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) y
        exact (((ContinuousLinearMap.apply ℂ E
            (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))).analyticAt _).comp
          (ihr y hy).fderiv).congr (Eventually.of_forall fun _ => rfl)
    have heq : Set.EqOn
        (rest.foldr (fun j g y => fderiv ℂ g y (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) (fun y => L (f y)))
        (fun y => L (rest.foldr (fun j g z => fderiv ℂ g z (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) f y)) U :=
      fun y hy => ih f hf y hy
    have h1 := (heq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℂ)
    have h2 : fderiv ℂ
        (fun y => L (rest.foldr (fun j g z => fderiv ℂ g z (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) f y)) x =
        L.comp (fderiv ℂ (rest.foldr (fun j g y => fderiv ℂ g y (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ))) f) x) :=
      ((L.hasFDerivAt.comp x (hrest_an x hx).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).fderiv
    change fderiv ℂ _ x (Pi.single i 1) = L (fderiv ℂ _ x (Pi.single i 1))
    rw [h1, h2, ContinuousLinearMap.comp_apply]

private theorem p59_banach_iteratedDeriv_eps_analytic {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set (Fin p → ℂ)} {r : ℝ} (hU : IsOpen U) (_hr : 0 < r) (k : ℕ) :
    ∀ (F : ℂ × (Fin p → ℂ) → E), AnalyticOnNhd ℂ F (ball 0 r ×ˢ U) →
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin p → ℂ) => iteratedDeriv k (fun ε => F (ε, u.2)) u.1)
        (ball 0 r ×ˢ U) := by
  induction k with
  | zero => intro F hF; simpa using hF
  | succ k ih =>
    intro F hF u hu
    have hFd := (ih F hF u hu).fderiv
    have hcomp := ((ContinuousLinearMap.apply ℂ E ((1 : ℂ), (0 : Fin p → ℂ))).analyticAt _).comp hFd
    refine hcomp.congr ?_
    filter_upwards [(isOpen_ball.prod hU).mem_nhds hu] with w hw
    have hslice : HasDerivAt (fun ε : ℂ => (ε, w.2)) ((1 : ℂ), (0 : Fin p → ℂ)) w.1 :=
      (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
    have hd := (ih F hF w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt w.1 hslice
    change fderiv ℂ (fun v : ℂ × (Fin p → ℂ) => iteratedDeriv k (fun ε => F (ε, v.2)) v.1) w ((1 : ℂ), (0 : Fin p → ℂ)) =
      iteratedDeriv (k + 1) (fun ε => F (ε, w.2)) w.1
    rw [iteratedDeriv_succ]
    exact hd.deriv.symm

private theorem p59_clause6_moser_path_ode
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle) (hOsg : T_holo_osgood)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ} {t₀ : Segment}
    {V₁ V₂ : ℂ × ℂ × (Fin p → ℂ) → (Fin p → ℂ)}
    {Φ₁ Φ₂ : ℂ × (Fin p → ℂ) → C(Segment, Fin p → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hND : N * (N + 1) ≤ D) (hUV : U ⊆ V)
    (hV_spec : ∀ s : Segment, ∀ a,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin p → ℂ) => V₁ (q.1, ((s : ℝ) : ℂ), q.2) a) (ball 0 r ×ˢ V) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin p → ℂ) => V₂ (q.1, ((s : ℝ) : ℂ), q.2) a) (ball 0 r ×ˢ V) ∧
      (∀ y ∈ V, V₁ (0, ((s : ℝ) : ℂ), y) a = 0) ∧
      JetIdealEq S V N D
        (fun q => V₁ (q.1, ((s : ℝ) : ℂ), q.2) a)
        (fun q => V₂ (q.1, ((s : ℝ) : ℂ), q.2) a))
    (hΦ₁ : AnalyticOnNhd ℂ Φ₁ (ball 0 r ×ˢ U)) (hΦ₂ : AnalyticOnNhd ℂ Φ₂ (ball 0 r ×ˢ U))
    (hMaps : ∀ q ∈ ball 0 r ×ˢ U, ∀ s : Segment, Φ₁ q s ∈ V ∧ Φ₂ q s ∈ V)
    (hΦ0 : ∀ x ∈ U, Φ₁ (0, x) = ContinuousMap.const Segment x ∧ Φ₂ (0, x) = ContinuousMap.const Segment x)
    (hG : ∃ G₁ G₂ : ℂ × (Fin p → ℂ) → C(Segment, Fin p → ℂ),
      AnalyticOnNhd ℂ G₁ (ball 0 r ×ˢ U) ∧ AnalyticOnNhd ℂ G₂ (ball 0 r ×ˢ U) ∧
      (∀ q ∈ ball 0 r ×ˢ U, ∀ s : Segment,
        G₁ q s = V₁ (q.1, ((s : ℝ) : ℂ), Φ₁ q s) ∧
        G₂ q s = V₂ (q.1, ((s : ℝ) : ℂ), Φ₂ q s)) ∧
      (∀ q ∈ ball 0 r ×ˢ U,
        Φ₁ q = ContinuousMap.const Segment q.2 +
          (VolterraPrimitive.primitiveCLM (G₁ q) -
            ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₁ q) t₀)) ∧
        Φ₂ q = ContinuousMap.const Segment q.2 +
          (VolterraPrimitive.primitiveCLM (G₂ q) -
            ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₂ q) t₀)))) :
    ∀ s : Segment, ∀ a : Fin p,
      JetIdealEq S U N (D - N * (N + 1)) (fun q => Φ₁ q s a) (fun q => Φ₂ q s a) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hGval, hGint⟩ := hG
  let constCLM : (Fin p → ℂ) →L[ℂ] C(Segment, Fin p → ℂ) :=
    ({ toFun := ContinuousMap.const Segment
       map_add' := fun _ _ => by ext _; rfl
       map_smul' := fun _ _ => by ext _; rfl } : (Fin p → ℂ) →ₗ[ℂ] C(Segment, Fin p → ℂ)).mkContinuous 1
      fun z => by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun _ => le_rfl
  let L_prim : C(Segment, Fin p → ℂ) →L[ℂ] C(Segment, Fin p → ℂ) :=
    VolterraPrimitive.primitiveCLM (F := Fin p → ℂ) -
      constCLM.comp ((ContinuousMap.evalCLM ℂ t₀).comp (VolterraPrimitive.primitiveCLM (F := Fin p → ℂ)))
  let evalSA (s : Segment) (a : Fin p) : C(Segment, Fin p → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) a).comp (ContinuousMap.evalCLM ℂ s)
  have hΦ_an_sa : ∀ (Φ : ℂ × (Fin p → ℂ) → C(Segment, Fin p → ℂ)),
      AnalyticOnNhd ℂ Φ (ball 0 r ×ˢ U) →
      ∀ s a, AnalyticOnNhd ℂ (fun q => Φ q s a) (ball 0 r ×ˢ U) :=
    fun Φ hΦ s a q hq => (((evalSA s a).analyticAt _).comp (hΦ q hq)).congr (Eventually.of_forall fun _ => rfl)
  have hRec : ∀ L ≤ N, ∀ s : Segment, ∀ a : Fin p,
      JetIdealEq S U L (D - L * (L + 1)) (fun q => Φ₁ q s a) (fun q => Φ₂ q s a) := by
    intro L
    induction L with
    | zero =>
      intro _ s a l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ (p59_ideal_zero hU (D + 1)) fun x hx => ?_
      simp [p59_ampTaylorCoeff_zero, (hΦ0 x hx).1, (hΦ0 x hx).2]
    | succ L ih =>
      intro hLN
      have hIH := ih (Nat.le_of_succ_le hLN)
      let D_L : ℕ := D - L * (L + 1)
      let D_next : ℕ := D - (L + 1) * (L + 2)
      have hquad : (L + 1) * (L + 2) ≤ D := (Nat.mul_le_mul hLN (Nat.succ_le_succ hLN)).trans hND
      have hL_le : L + 1 ≤ D_L := by
        dsimp only [D_L]; have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := (by nlinarith)
        omega
      have hnext_le : D_next ≤ D_L - (L + 1) := by
        dsimp only [D_next, D_L]; have : L * (L + 1) + (L + 1) ≤ (L + 1) * (L + 2) := (by nlinarith)
        omega
      let δΦ : (Fin p → ℂ) → C(Segment, Fin p → ℂ) := fun x =>
        (((L + 1).factorial : ℂ)⁻¹) • iteratedDeriv (L + 1) (fun ε => Φ₁ (ε, x) - Φ₂ (ε, x)) 0
      let δG : (Fin p → ℂ) → C(Segment, Fin p → ℂ) := fun x =>
        (((L + 1).factorial : ℂ)⁻¹) • iteratedDeriv (L + 1) (fun ε => G₁ (ε, x) - G₂ (ε, x)) 0
      have hδG_an : AnalyticOnNhd ℂ δG U := fun x hx =>
        p59_an_smul analyticAt_const (p59_an_comp
          (g := fun u : ℂ × (Fin p → ℂ) => iteratedDeriv (L + 1) (fun ε => G₁ (ε, u.2) - G₂ (ε, u.2)) u.1)
          (f := fun x : Fin p → ℂ => ((0 : ℂ), x))
          (p59_banach_iteratedDeriv_eps_analytic hU hr (L + 1) (fun q => G₁ q - G₂ q) (p59_anOn_sub hG₁ hG₂)
            (0, x) ⟨mem_ball_self hr, hx⟩)
          (analyticAt_const.prod analyticAt_id))
      have hδΦ_eq_L : ∀ x ∈ U, δΦ x = L_prim (δG x) := by
        intro x hx
        have hev : (fun ε => Φ₁ (ε, x) - Φ₂ (ε, x)) =ᶠ[𝓝 (0 : ℂ)] fun ε => L_prim (G₁ (ε, x) - G₂ (ε, x)) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
          have h1 := (hGint (ε, x) ⟨hε, hx⟩).1
          have h2 := (hGint (ε, x) ⟨hε, hx⟩).2
          rw [h1, h2]
          change (constCLM x + L_prim (G₁ (ε, x))) - (constCLM x + L_prim (G₂ (ε, x))) =
            L_prim (G₁ (ε, x) - G₂ (ε, x))
          rw [add_sub_add_left_eq_sub, map_sub]
        have hG_at : AnalyticAt ℂ (fun ε => G₁ (ε, x) - G₂ (ε, x)) 0 :=
          p59_an_comp (g := fun q => G₁ q - G₂ q) (f := fun ε : ℂ => (ε, x))
            (p59_anOn_sub hG₁ hG₂ (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)
        dsimp only [δΦ, δG]
        rw [hev.iteratedDeriv_eq, p59_clm_iteratedDeriv_comp L_prim (L + 1) _ 0 hG_at, map_smul]
      have hδG_sa : ∀ s a, ∀ x ∈ U, δG x s a =
          ampTaylorCoeff (fun ε => V₁ (ε, ((s : ℝ) : ℂ), Φ₁ (ε, x) s) a -
            V₂ (ε, ((s : ℝ) : ℂ), Φ₂ (ε, x) s) a) (L + 1) := by
        intro s a x hx
        have hG_at : AnalyticAt ℂ (fun ε => G₁ (ε, x) - G₂ (ε, x)) 0 :=
          p59_an_comp (g := fun q => G₁ q - G₂ q) (f := fun ε : ℂ => (ε, x))
            (p59_anOn_sub hG₁ hG₂ (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)
        have hev : (fun ε => evalSA s a (G₁ (ε, x) - G₂ (ε, x))) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => V₁ (ε, ((s : ℝ) : ℂ), Φ₁ (ε, x) s) a - V₂ (ε, ((s : ℝ) : ℂ), Φ₂ (ε, x) s) a := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
          have h1 := (hGval (ε, x) ⟨hε, hx⟩ s).1
          have h2 := (hGval (ε, x) ⟨hε, hx⟩ s).2
          change G₁ (ε, x) s a - G₂ (ε, x) s a = _
          rw [h1, h2]
        change evalSA s a ((((L + 1).factorial : ℂ)⁻¹) • iteratedDeriv (L + 1) (fun ε => G₁ (ε, x) - G₂ (ε, x)) 0) = _
        rw [map_smul, smul_eq_mul, ← p59_clm_iteratedDeriv_comp (evalSA s a) (L + 1) _ 0 hG_at]
        exact p59_ampTaylorCoeff_congr_eq hev (L + 1)
      have hδΦ_sa : ∀ s a, ∀ x ∈ U, δΦ x s a =
          ampTaylorCoeff (fun ε => Φ₁ (ε, x) s a - Φ₂ (ε, x) s a) (L + 1) := by
        intro s a x hx
        have hΦ_at : AnalyticAt ℂ (fun ε => Φ₁ (ε, x) - Φ₂ (ε, x)) 0 :=
          p59_an_comp (g := fun q => Φ₁ q - Φ₂ q) (f := fun ε : ℂ => (ε, x))
            (p59_anOn_sub hΦ₁ hΦ₂ (0, x) ⟨mem_ball_self hr, hx⟩) (analyticAt_id.prod analyticAt_const)
        change evalSA s a ((((L + 1).factorial : ℂ)⁻¹) • iteratedDeriv (L + 1) (fun ε => Φ₁ (ε, x) - Φ₂ (ε, x)) 0) = _
        rw [map_smul, smul_eq_mul, ← p59_clm_iteratedDeriv_comp (evalSA s a) (L + 1) _ 0 hΦ_at]
        rfl
      -- Step 1: For every `s : Segment` and `a : Fin p`, `(fun x => δG x s a) ∈ k5LocIdeal S U (D_next + 1)`
      -- using `p59_split_comp_linearization` (with `F_k (ε, Fin.append x y) := V_k (ε, s, y) a`)!
      have hδG_ideal : ∀ s : Segment, ∀ a : Fin p,
          (fun x => δG x s a) ∈ k5LocIdeal S U (D_next + 1) := by
        intro s a
        let T_ext : Finset (Fin (p + p)) := S.map ⟨Fin.natAdd p, Fin.natAdd_injective p p⟩
        let V_ext : Set (Fin (p + p) → ℂ) := {w | (fun b : Fin p => w (Fin.natAdd p b)) ∈ V}
        have hV_ext : IsOpen V_ext := hV.preimage (continuous_pi fun b => continuous_apply (Fin.natAdd p b))
        let F₁s : ℂ × (Fin (p + p) → ℂ) → ℂ := fun q => V₁ (q.1, ((s : ℝ) : ℂ), fun b => q.2 (Fin.natAdd p b)) a
        let F₂s : ℂ × (Fin (p + p) → ℂ) → ℂ := fun q => V₂ (q.1, ((s : ℝ) : ℂ), fun b => q.2 (Fin.natAdd p b)) a
        have hproj_an : AnalyticOnNhd ℂ (fun q : ℂ × (Fin (p + p) → ℂ) => (q.1, fun b : Fin p => q.2 (Fin.natAdd p b)))
            (ball 0 r ×ˢ V_ext) := fun q _ =>
          analyticAt_fst.prod (p59_an_pi fun b =>
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (p + p) => ℂ) (Fin.natAdd p b)).analyticAt _).comp analyticAt_snd).congr
              (Eventually.of_forall fun _ => rfl))
        have hF₁s : AnalyticOnNhd ℂ F₁s (ball 0 r ×ˢ V_ext) := fun q hq =>
          (AnalyticAt.comp (g := fun u : ℂ × (Fin p → ℂ) => V₁ (u.1, ((s : ℝ) : ℂ), u.2) a)
            (f := fun q : ℂ × (Fin (p + p) → ℂ) => (q.1, fun b : Fin p => q.2 (Fin.natAdd p b)))
            ((hV_spec s a).1 (q.1, fun b => q.2 (Fin.natAdd p b)) (show ((q.1, fun b => q.2 (Fin.natAdd p b)) : ℂ × (Fin p → ℂ)) ∈ ball 0 r ×ˢ V from ⟨hq.1, hq.2⟩))
            (hproj_an q hq)).congr (Eventually.of_forall fun _ => rfl)
        have hF₂s : AnalyticOnNhd ℂ F₂s (ball 0 r ×ˢ V_ext) := fun q hq =>
          (AnalyticAt.comp (g := fun u : ℂ × (Fin p → ℂ) => V₂ (u.1, ((s : ℝ) : ℂ), u.2) a)
            (f := fun q : ℂ × (Fin (p + p) → ℂ) => (q.1, fun b : Fin p => q.2 (Fin.natAdd p b)))
            ((hV_spec s a).2.1 (q.1, fun b => q.2 (Fin.natAdd p b)) (show ((q.1, fun b => q.2 (Fin.natAdd p b)) : ℂ × (Fin p → ℂ)) ∈ ball 0 r ×ˢ V from ⟨hq.1, hq.2⟩))
            (hproj_an q hq)).congr (Eventually.of_forall fun _ => rfl)
        have hFs_eq : JetIdealEq T_ext V_ext (L + 1) D F₁s F₂s := by
          intro k hk
          exact p59_clause3_fixed_pullback_gen hCalc hId (D + 1) _ hV_ext hV
            (fun b _ _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (p + p) => ℂ) (Fin.natAdd p b)).analyticAt _).congr
              (Eventually.of_forall fun _ => rfl))
            (fun _ hw => hw)
            (fun w _ hwT b hb => hwT (Fin.natAdd p b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
            ((hV_spec s a).2.2.2 k (hk.trans hLN))
        have hsp := p59_split_comp_linearization hCalc hId hSpD hTrunc hRing hBasic hCirc hOsg
          hU hV_ext hr (Nat.sub_le D _) hL_le hF₁s hF₂s hFs_eq
          (fun b => hΦ_an_sa Φ₁ hΦ₁ s b) (fun b => hΦ_an_sa Φ₂ hΦ₂ s b)
          (fun q hq => ⟨by change (fun b => Fin.append q.2 (fun c => Φ₁ q s c) (Fin.natAdd p b)) ∈ V; simp only [Fin.append_right]; exact (hMaps q hq s).1,
            by change (fun b => Fin.append q.2 (fun c => Φ₂ q s c) (Fin.natAdd p b)) ∈ V; simp only [Fin.append_right]; exact (hMaps q hq s).2⟩)
          (fun x hx => by funext b; simp [(hΦ0 x hx).1, (hΦ0 x hx).2])
          (fun x hx hxS j hj => by
            obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp hj
            change Fin.append x (fun c => Φ₁ (0, x) s c) (Fin.natAdd p b) = 0
            simp only [Fin.append_right, (hΦ0 x hx).1, ContinuousMap.const_apply]
            exact hxS b hbS)
          (fun b => hIH s b)
        have hmono := hCalc.2.2.2.2.1 p S U hU _ (Nat.succ_le_succ hnext_le) hsp
        refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D_next + 1) _ _ hmono fun x hx => ?_
        -- Because `V₁ (0, s, y) a = 0` on `V`, `k5PD (Fin.natAdd p b) (fun w => F₁s (0, w)) = 0`!
        have hzero_pd : ∀ b : Fin p, k5PD (Fin.natAdd p b) (fun w => F₁s (0, w)) (Fin.append x (Φ₁ (0, x) s)) = 0 := by
          intro b
          have hev0 : (fun w => F₁s (0, w)) =ᶠ[𝓝 (Fin.append x (Φ₁ (0, x) s))] fun _ => (0 : ℂ) := by
            filter_upwards [hV_ext.mem_nhds (show Fin.append x (Φ₁ (0, x) s) ∈ V_ext by
              change (fun b => Fin.append x (Φ₁ (0, x) s) (Fin.natAdd p b)) ∈ V
              simp only [Fin.append_right, (hΦ0 x hx).1, ContinuousMap.const_apply]
              exact hUV hx)] with w hw
            exact (hV_spec s a).2.2.1 _ hw
          simp only [k5PD]
          rw [hev0.fderiv_eq, (hasFDerivAt_const (0 : ℂ) _).fderiv, zero_apply]
        simp_rw [hzero_pd, zero_mul, Finset.sum_const_zero, sub_zero]
        rw [hδG_sa s a x hx]
        simp only [F₁s, F₂s, Fin.append_right]
      -- Step 2: Commute `L_prim` and `evalSA` with `foldr k5PD` to conclude `δΦ · s a ∈ k5LocIdeal S U (D_next + 1)`
      intro s a l hl
      by_cases hlL : l ≤ L
      · exact hCalc.2.2.2.2.1 p S U hU _ (by omega : D_next + 1 ≤ D_L + 1) (hIH s a l hlL)
      · have hle : l = L + 1 := by omega
        subst hle
        refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 (D_next + 1) (fun x => δΦ x s a) _ ?_
          (fun x hx => hδΦ_sa s a x hx)
        have hδΦ_sa_an : AnalyticOnNhd ℂ (fun x => δΦ x s a) U := fun x hx =>
          (((evalSA s a).analyticAt _).comp
            (((L_prim.analyticAt _).comp (hδG_an x hx)).congr
              (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hδΦ_eq_L y hy).symm))).congr
            (Eventually.of_forall fun _ => rfl)
        refine (hCalc.1 p S U hU (D_next + 1) _ hδΦ_sa_an).2 fun x hx hxS ls hlen hmem => ?_
        have hδΦ_an : AnalyticOnNhd ℂ δΦ U := fun y hy =>
          ((L_prim.analyticAt _).comp (hδG_an y hy)).congr
            (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (hδΦ_eq_L z hz).symm)
        have hstep1 : ls.foldr k5PD (fun y => δΦ y s a) x =
            evalSA s a (ls.foldr (fun j g y => fderiv ℂ g y (Pi.single j 1)) δΦ x) :=
          p59_clm_foldr_fderiv hU (evalSA s a) ls δΦ hδΦ_an x hx
        have hstep2 : ls.foldr (fun j g y => fderiv ℂ g y (Pi.single j 1)) δΦ x =
            L_prim (ls.foldr (fun j g y => fderiv ℂ g y (Pi.single j 1)) δG x) := by
          have heq_on : Set.EqOn δΦ (fun y => L_prim (δG y)) U := hδΦ_eq_L
          have hcongr_ls : ∀ (ls' : List (Fin p)) (f₁ f₂ : (Fin p → ℂ) → C(Segment, Fin p → ℂ)),
              Set.EqOn f₁ f₂ U → ∀ y ∈ U,
                ls'.foldr (fun j g z => fderiv ℂ g z (Pi.single j 1)) f₁ y =
                ls'.foldr (fun j g z => fderiv ℂ g z (Pi.single j 1)) f₂ y := by
            intro ls'
            induction ls' with
            | nil => intro _ _ h y hy; exact h hy
            | cons j r' ihr =>
              intro f₁ f₂ h y hy
              have hEqR : Set.EqOn
                  (r'.foldr (fun j g z => fderiv ℂ g z (Pi.single j 1)) f₁)
                  (r'.foldr (fun j g z => fderiv ℂ g z (Pi.single j 1)) f₂) U :=
                fun z hz => ihr f₁ f₂ h z hz
              exact congrArg (fun T : (Fin p → ℂ) →L[ℂ] C(Segment, Fin p → ℂ) => T (Pi.single j 1))
                (hEqR.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq
          rw [hcongr_ls ls δΦ (fun y => L_prim (δG y)) heq_on x hx]
          exact p59_clm_foldr_fderiv hU L_prim ls δG hδG_an x hx
        have hstep3 : ls.foldr (fun j g y => fderiv ℂ g y (Pi.single j 1)) δG x = 0 := by
          apply ContinuousMap.ext
          intro s'
          funext a'
          change evalSA s' a' (ls.foldr (fun j g y => fderiv ℂ g y (Pi.single j 1)) δG x) = 0
          rw [← p59_clm_foldr_fderiv hU (evalSA s' a') ls δG hδG_an x hx]
          exact p59_ideal_vanish hCalc hId hU (hδG_ideal s' a') x hx hxS ls hlen hmem
        rw [hstep1, hstep2, hstep3, map_zero, map_zero]
  exact hRec N le_rfl

/-! ## Section 7: Clause 7 (Radial Euler frame ODE at `0`) -/

private theorem p59_euler_foldr_k5PD {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (ls : List (Fin p)) :
    ∀ (f : (Fin p → ℂ) → ℂ), AnalyticOnNhd ℂ f U → ∀ x ∈ U,
      ls.foldr k5PD (fun y => ∑ i : Fin p, y i * k5PD i f y) x =
        (ls.length : ℂ) * ls.foldr k5PD f x + ∑ i : Fin p, x i * k5PD i (ls.foldr k5PD f) x := by
  induction ls with
  | nil => intro f _ x _; simp
  | cons j rest ih =>
    intro f hf x hx
    have hrest_an : AnalyticOnNhd ℂ (rest.foldr k5PD f) U := p59_foldr_k5PD_analytic hU rest hf
    have hrest_eq : Set.EqOn
        (rest.foldr k5PD (fun y => ∑ i : Fin p, y i * k5PD i f y))
        (fun y => (rest.length : ℂ) * rest.foldr k5PD f y +
          ∑ i : Fin p, y i * k5PD i (rest.foldr k5PD f) y) U := fun y hy => ih f hf y hy
    change k5PD j (rest.foldr k5PD (fun y => ∑ i : Fin p, y i * k5PD i f y)) x = _
    have hcongr := congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ)))
      (hrest_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
    rw [show k5PD j (rest.foldr k5PD (fun y => ∑ i : Fin p, y i * k5PD i f y)) x =
        k5PD j (fun y => (rest.length : ℂ) * rest.foldr k5PD f y +
          ∑ i : Fin p, y i * k5PD i (rest.foldr k5PD f) y) x from hcongr]
    have hdiff1 : HasFDerivAt (fun y => (rest.length : ℂ) * rest.foldr k5PD f y)
        ((rest.length : ℂ) • fderiv ℂ (rest.foldr k5PD f) x) x :=
      ((hrest_an x hx).differentiableAt.hasFDerivAt.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hdiff_term : ∀ i : Fin p, HasFDerivAt (fun y => y i * k5PD i (rest.foldr k5PD f) y)
        (x i • fderiv ℂ (k5PD i (rest.foldr k5PD f)) x +
          k5PD i (rest.foldr k5PD f) x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i) x := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).hasFDerivAt.mul
        (p59_foldr_k5PD_analytic hU [i] hrest_an x hx).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hdiff2 : HasFDerivAt (fun y => ∑ i : Fin p, y i * k5PD i (rest.foldr k5PD f) y)
        (∑ i : Fin p, (x i • fderiv ℂ (k5PD i (rest.foldr k5PD f)) x +
          k5PD i (rest.foldr k5PD f) x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i)) x :=
      HasFDerivAt.fun_sum fun i _ => hdiff_term i
    have hdiff : HasFDerivAt
        (fun y => (rest.length : ℂ) * rest.foldr k5PD f y + ∑ i : Fin p, y i * k5PD i (rest.foldr k5PD f) y)
        ((rest.length : ℂ) • fderiv ℂ (rest.foldr k5PD f) x +
          ∑ i : Fin p, (x i • fderiv ℂ (k5PD i (rest.foldr k5PD f)) x +
            k5PD i (rest.foldr k5PD f) x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i)) x :=
      (hdiff1.add hdiff2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    change fderiv ℂ (fun y => (rest.length : ℂ) * rest.foldr k5PD f y +
      ∑ i : Fin p, y i * k5PD i (rest.foldr k5PD f) y) x (Pi.single j 1) = _
    rw [hdiff.fderiv, add_apply, smul_apply, smul_eq_mul, sum_apply]
    have hsum_term : ∑ i : Fin p,
        (x i • fderiv ℂ (k5PD i (rest.foldr k5PD f)) x +
          k5PD i (rest.foldr k5PD f) x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i)
          (Pi.single j 1) =
        k5PD j (rest.foldr k5PD f) x + ∑ i : Fin p, x i * k5PD i (k5PD j (rest.foldr k5PD f)) x := by
      have hterm : ∀ i : Fin p,
          (x i • fderiv ℂ (k5PD i (rest.foldr k5PD f)) x +
            k5PD i (rest.foldr k5PD f) x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i)
            (Pi.single j 1) =
            (if i = j then k5PD i (rest.foldr k5PD f) x else 0) +
              x i * k5PD i (k5PD j (rest.foldr k5PD f)) x := by
        intro i
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        have hproj : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i) (Pi.single j (1 : ℂ)) =
            if i = j then 1 else 0 := by simp [Pi.single_apply]
        rw [hproj]
        have hcomm : fderiv ℂ (k5PD i (rest.foldr k5PD f)) x (Pi.single j 1) =
            k5PD i (k5PD j (rest.foldr k5PD f)) x := p59_k5PD_comm_analytic hU hrest_an j i hx
        rw [hcomm]
        by_cases hij : i = j <;> simp [hij, add_comm]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_term]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.foldr_cons, k5PD]
    ring

private theorem p59_clause7_radial_euler
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hSpD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    {ρ r : ℝ} {N D : ℕ}
    {Γ₁ Γ₂ : ℂ × (Fin 4 → ℂ) → Fin 4 → Fin 4 → Fin 4 → ℂ}
    {E₁ E₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    (_hρ : 0 < ρ) (hr : 0 < r)
    (hΓ₁ : ∀ a b m, AnalyticOnNhd ℂ (fun q => Γ₁ q a b m) (ball 0 r ×ˢ ball 0 ρ))
    (hΓ₂ : ∀ a b m, AnalyticOnNhd ℂ (fun q => Γ₂ q a b m) (ball 0 r ×ˢ ball 0 ρ))
    (hΓEq : ∀ a b m, JetIdealEq Finset.univ (ball 0 ρ) N D (fun q => Γ₁ q a b m) (fun q => Γ₂ q a b m))
    (hE₁ : ∀ m k, AnalyticOnNhd ℂ (fun q => E₁ q m k) (ball 0 r ×ˢ ball 0 ρ))
    (hE₂ : ∀ m k, AnalyticOnNhd ℂ (fun q => E₂ q m k) (ball 0 r ×ˢ ball 0 ρ))
    (hE0 : ∀ ε ∈ ball 0 r, E₁ (ε, 0) = 1 ∧ E₂ (ε, 0) = 1)
    (hODE : ∀ ε ∈ ball 0 r, ∀ x ∈ ball (0 : Fin 4 → ℂ) ρ, ∀ m k : Fin 4,
      fderiv ℂ (fun y => E₁ (ε, y) m k) x x +
        ∑ a : Fin 4, ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k = 0 ∧
      fderiv ℂ (fun y => E₂ (ε, y) m k) x x +
        ∑ a : Fin 4, ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k = 0) :
    ∀ m k : Fin 4, JetIdealEq Finset.univ (ball 0 ρ) N (D + 1)
      (fun q => E₁ q m k) (fun q => E₂ q m k) := by
  let U : Set (Fin 4 → ℂ) := ball (0 : Fin 4 → ℂ) ρ
  have hU : IsOpen U := isOpen_ball
  have hRec : ∀ d ≤ D + 1, ∀ m k : Fin 4,
      JetIdealEq Finset.univ U N d (fun q => E₁ q m k) (fun q => E₂ q m k) := by
    intro d
    induction d with
    | zero =>
      intro _ m k l _
      refine (hCalc.1 4 Finset.univ U hU 1 _
        (p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU hr (p59_anOn_sub (hE₁ m k) (hE₂ m k)) l)).2
        fun x _ hxU ls hlen _ => ?_
      cases ls with
      | nil =>
        have hx0 : x = 0 := funext fun i => hxU i (Finset.mem_univ i)
        subst hx0
        have hev0 : (fun ε => E₁ (ε, 0) m k - E₂ (ε, 0) m k) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
          rw [(hE0 ε hε).1, (hE0 ε hε).2, sub_self]
        rw [List.foldr_nil, p59_ampTaylorCoeff_congr_eq hev0 l]
        simp [ampTaylorCoeff]
      | cons _ _ => simp at hlen
    | succ d ih =>
      intro hd_le m k l hl
      have hIH := ih (Nat.le_of_succ_le hd_le)
      let δE : (Fin 4 → ℂ) → ℂ := fun x => ampTaylorCoeff (fun ε => E₁ (ε, x) m k - E₂ (ε, x) m k) l
      have hδE_an : AnalyticOnNhd ℂ δE U :=
        p59_ampTaylorCoeff_analytic_on hSpD hTrunc hOsg hU hr (p59_anOn_sub (hE₁ m k) (hE₂ m k)) l
      -- First show `∑ i, x i * k5PD i δE x ∈ k5LocIdeal Finset.univ U (d + 2)`
      have heuler_mem : (fun x => ∑ i : Fin 4, x i * k5PD i δE x) ∈ k5LocIdeal Finset.univ U (d + 2) := by
        obtain ⟨c0, _, _, mul, gen, _, _, _, _, congr, _, _⟩ := hId 4 Finset.univ U hU
        have hterm_mem : ∀ a b : Fin 4,
            (fun x => x a * ampTaylorCoeff (fun ε =>
              Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k) l) ∈
              k5LocIdeal Finset.univ U (d + 2) := by
          intro a b
          have hprod := (p59_clause1_ring hId hSpD hTrunc hRing hBasic hOsg hU hr
            (hΓ₁ a b m) (hΓ₂ a b m) (hE₁ b k) (hE₂ b k)
            (p59_jetIdeal_mono hCalc hU le_rfl (by omega : d ≤ D) (hΓEq a b m))
            (hIH b k)).2.2 l hl
          exact congr (d + 2) _ _
            (add_comm (d + 1) 1 ▸ mul 1 (d + 1) _ _ (gen a (Finset.mem_univ a)) hprod)
            fun _ _ => rfl
        have hsum_mem : (fun x => ∑ a : Fin 4, ∑ b : Fin 4,
            x a * ampTaylorCoeff (fun ε =>
              Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k) l) ∈
            k5LocIdeal Finset.univ U (d + 2) :=
          p59_ideal_finset_sum hId hU (d + 2) Finset.univ _ fun a _ =>
            p59_ideal_finset_sum hId hU (d + 2) Finset.univ _ fun b _ => hterm_mem a b
        have hneg := zero_add (d + 2) ▸ mul 0 (d + 2) _ _
          ((c0 _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) hsum_mem
        refine congr (d + 2) _ _ hneg fun x hx => ?_
        have hcomm : ∀ i : Fin 4, k5PD i δE x =
            ampTaylorCoeff (fun ε => k5PD i (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x) l :=
          fun i => p59_ampTaylorCoeff_k5PD_comm hSpD hTrunc hU hr (p59_anOn_sub (hE₁ m k) (hE₂ m k)) l i hx
        have hev_ode : (fun ε => ∑ i : Fin 4, x i * k5PD i (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => (-1 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4,
              x a * (Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
          have h1 : DifferentiableAt ℂ (fun y => E₁ (ε, y) m k) x :=
            (AnalyticAt.comp (g := fun q => E₁ q m k) (f := fun y : Fin 4 → ℂ => (ε, y))
              (hE₁ m k (ε, x) ⟨hε, hx⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
          have h2 : DifferentiableAt ℂ (fun y => E₂ (ε, y) m k) x :=
            (AnalyticAt.comp (g := fun q => E₂ q m k) (f := fun y : Fin 4 → ℂ => (ε, y))
              (hE₂ m k (ε, x) ⟨hε, hx⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt
          have hlin : ∑ i : Fin 4, x i * k5PD i (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x =
              fderiv ℂ (fun y => E₁ (ε, y) m k) x x - fderiv ℂ (fun y => E₂ (ε, y) m k) x x := by
            have hx_dec : x = ∑ i : Fin 4, x i • Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ) := by
              funext a; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
            have hfd := fderiv_fun_sub h1 h2
            calc ∑ i : Fin 4, x i * k5PD i (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x
                = fderiv ℂ (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x
                    (∑ i : Fin 4, x i • Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ)) := by
                  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
              _ = fderiv ℂ (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x x := by rw [← hx_dec]
              _ = fderiv ℂ (fun y => E₁ (ε, y) m k) x x - fderiv ℂ (fun y => E₂ (ε, y) m k) x x := by
                  rw [hfd, sub_apply]
          rw [hlin]
          have ho1 := (hODE ε hε x hx m k).1
          have ho2 := (hODE ε hε x hx m k).2
          have hsub_sum : (∑ a : Fin 4, ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k) -
              (∑ a : Fin 4, ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k) =
              ∑ a : Fin 4, ∑ b : Fin 4, x a * (Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          linear_combination ho1 - ho2 - hsub_sum
        have hLHS_an : ∀ i : Fin 4, AnalyticAt ℂ (fun ε => x i * k5PD i (fun y => E₁ (ε, y) m k - E₂ (ε, y) m k) x) 0 :=
          fun i => p59_an_mul analyticAt_const
            (p59_slice_eps_analytic hr (p59_k5PD_analytic_on hU (p59_anOn_sub (hE₁ m k) (hE₂ m k)) i) hx)
        have hRHS_an : ∀ a b : Fin 4, AnalyticAt ℂ
            (fun ε => x a * (Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k)) 0 :=
          fun a b => p59_an_mul analyticAt_const
            (p59_an_sub
              (p59_an_mul (p59_slice_eps_analytic hr (hΓ₁ a b m) hx) (p59_slice_eps_analytic hr (hE₁ b k) hx))
              (p59_an_mul (p59_slice_eps_analytic hr (hΓ₂ a b m) hx) (p59_slice_eps_analytic hr (hE₂ b k) hx)))
        have hRHS_sum_an : ∀ a : Fin 4, AnalyticAt ℂ
            (fun ε => ∑ b : Fin 4, x a * (Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k)) 0 :=
          fun a => p59_an_finset_sum Finset.univ _ fun b _ => hRHS_an a b
        have hcoeff := p59_ampTaylorCoeff_congr_eq hev_ode l
        rw [p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun i _ => hLHS_an i) l,
          p59_ampTaylorCoeff_const_mul,
          p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun a _ => hRHS_sum_an a) l] at hcoeff
        simp_rw [p59_ampTaylorCoeff_const_mul] at hcoeff
        have hcoeff_r : ∑ a : Fin 4, ampTaylorCoeff (fun ε => ∑ b : Fin 4,
            x a * (Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k)) l =
            ∑ a : Fin 4, ∑ b : Fin 4, x a * ampTaylorCoeff
              (fun ε => Γ₁ (ε, x) a b m * E₁ (ε, x) b k - Γ₂ (ε, x) a b m * E₂ (ε, x) b k) l := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [p59_ampTaylorCoeff_sum hTrunc hRing hBasic Finset.univ _ (fun b _ => hRHS_an a b) l]
          refine Finset.sum_congr rfl fun b _ => p59_ampTaylorCoeff_const_mul _ _ _
        rw [hcoeff_r] at hcoeff
        change (-1 : ℂ) * _ = ∑ i : Fin 4, x i * k5PD i δE x
        simp_rw [hcomm]
        exact hcoeff.symm
      -- Now deduce `δE ∈ k5LocIdeal Finset.univ U (d + 2)` from Euler commutator!
      refine (hCalc.1 4 Finset.univ U hU (d + 2) δE hδE_an).2 fun x hx hxU ls hlen _ => ?_
      by_cases hls0 : ls.length = 0
      · exact p59_ideal_vanish hCalc hId hU (hIH m k l hl) x hx hxU ls (by omega)
          (fun _ _ => Finset.mem_univ _)
      · have hx0 : x = 0 := funext fun i => hxU i (Finset.mem_univ i)
        subst hx0
        have heul := p59_euler_foldr_k5PD hU ls δE hδE_an 0 hx
        have hvan : ls.foldr k5PD (fun y => ∑ i : Fin 4, y i * k5PD i δE y) 0 = 0 :=
          p59_ideal_vanish hCalc hId hU heuler_mem 0 hx hxU ls hlen
            (fun _ _ => Finset.mem_univ _)
        rw [hvan] at heul
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at heul
        exact (mul_eq_zero.mp heul.symm).resolve_left (Nat.cast_ne_zero.mpr hls0)
  exact hRec (D + 1) le_rfl

/-! ## Final theorem assembly -/

theorem S_5_9_jet_ode_implicit_prefix_v1_v1
    (h_1 : T_5_9_normal_ideal_jet_calculus_v1)
    (h_2 : T_5_ideal_calculus)
    (h_3 : T_6_jet_coeff_spatial_deriv)
    (h_4 : T_6_jet_coeff_trunc_formula)
    (h_5 : T_6_jet_trunc_ring_hom)
    (h_6 : T_5_jet_coeff_basic)
    (h_7 : T_6_jet_amp_coeff_circle)
    (h_8 : T_holo_osgood) :
    T_5_9_jet_ode_implicit_prefix_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p S U r N D hU hr
    exact ⟨fun f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hf hg =>
        p59_clause1_ring h_2 h_3 h_4 h_5 h_6 h_8 hU hr hf₁ hf₂ hg₁ hg₂ hf hg,
      fun f₁ f₂ hf₁ hf₂ h0 hEq =>
        p59_clause1_scalar_inv h_2 h_3 h_4 h_5 h_6 h_8 hU hr hf₁ hf₂ h0 hEq,
      fun n A₁ A₂ hA₁ hA₂ h0 hEq =>
        p59_clause1_matrix_inv h_2 h_3 h_4 h_5 h_6 h_8 hU hr hA₁ hA₂ h0 hEq⟩
  · intro p S U r N D f₁ f₂ hU hr hf₁ hf₂ hEq
    exact p59_clause2_k5PD h_2 h_3 h_4 hU hr hf₁ hf₂ hEq
  · exact ⟨fun p q S T U V φ₀ m f hU hV hφ hMaps hZero hf =>
        p59_clause3_fixed_pullback_gen h_1 h_2 m f hU hV hφ hMaps hZero hf,
      fun p q S T U V r N D φ₁ φ₂ F₁ F₂ hU hV hr hND hφ₁ hφ₂ hMaps h0 hZero hφEq hF₁ hF₂ hFEq =>
        p59_clause3_moving_comp h_1 h_2 h_3 h_4 h_5 h_6 h_8 hU hV hr N hND hφ₁ hφ₂ hMaps h0 hZero hφEq hF₁ hF₂ hFEq⟩
  · intro p m S T U V r N D F₁ F₂ y₁ y₂ hU hV hr hND hF₁ hF₂ hFEq hy₁ hy₂ hMaps hy0 hZero hEq hDet
    exact p59_clause4_implicit h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 hU hV hr hND hF₁ hF₂ hFEq hy₁ hy₂ hMaps hy0 hZero hEq hDet
  · intro p m S T U ρ V r N D W₁ W₂ u₁ u₂
    dsimp only
    intro hU hρ hV hr hND hW₁ hW₂ hWEq hu₁ hu₂ hMaps hu0 hZero hInit hODE
    exact p59_clause5_small_time_ode h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 hU hρ hV hr hND hW₁ hW₂ hWEq hu₁ hu₂ hMaps hu0 hZero hInit hODE
  · intro p S U V r N D t₀ V₁ V₂ Φ₁ Φ₂ hU hV hr hND hUV hV_spec hΦ₁ hΦ₂ hMaps hΦ0 hG
    exact p59_clause6_moser_path_ode h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 hU hV hr hND hUV hV_spec hΦ₁ hΦ₂ hMaps hΦ0 hG
  · intro ρ r N D Γ₁ Γ₂ E₁ E₂ hρ hr hΓ₁ hΓ₂ hΓEq hE₁ hE₂ hE0 hODE
    exact p59_clause7_radial_euler h_1 h_2 h_3 h_4 h_5 h_6 h_8 hρ hr hΓ₁ hΓ₂ hΓEq hE₁ hE₂ hE0 hODE

end ProjectiveTwistorEinsteinGerms.Cards

end
