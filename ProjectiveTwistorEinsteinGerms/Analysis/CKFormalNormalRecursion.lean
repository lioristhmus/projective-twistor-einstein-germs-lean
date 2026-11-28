module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Formal normal recursion with all spatial coefficients retained

The input is an actual multivariate formal series in parameters, spatial
variables, normal time, unknowns, and first spatial derivatives.  Parameters
and spatial variables are curried into the coefficient ring by an explicit
coefficient formula.  Substitution is `MvPowerSeries.subst`, and the spatial
derivative is the actual coefficientwise `MvPowerSeries.pderiv`.

The construction is formal.  It asserts neither convergence nor an actual
analytic PDE solution.  No causality or existence witness is an input.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKFormalNormalRecursion

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Slots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))
private abbrev Coeff (p d : Nat) := MvPowerSeries (Base p d) ℂ
private abbrev Unknown (p d m : Nat) := Fin m → PowerSeries (Coeff p d)
private abbrev Input (p d m : Nat) :=
  Fin m → MvPowerSeries (Base p d ⊕ Slots d m) ℂ

/-- Ordinary formal spatial differentiation, applied to every time coefficient.
Parameter coordinates are the `Sum.inl` coordinates and are not differentiated. -/
def spatialDerivative {p d : Nat} (j : Fin d)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
  PowerSeries.mk fun n =>
    MvPowerSeries.pderiv (R := ℂ) (Sum.inr j) (PowerSeries.coeff n u)

/-- `none` is normal time, `some (inl i)` is `u_i`, and
`some (inr (i,j))` is the first spatial derivative of `u_i`. -/
def jetInput {p d m : Nat}
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    Option (Fin m ⊕ (Fin m × Fin d)) →
      PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)
  | none => PowerSeries.X
  | some (Sum.inl i) => u i
  | some (Sum.inr (i, j)) => spatialDerivative j (u i)

private def currySeries {p d m : Nat}
    (f : MvPowerSeries (Base p d ⊕ Slots d m) ℂ) :
    MvPowerSeries (Slots d m) (Coeff p d) :=
  fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) f

/-- The actual formal RHS.  Currying retains every parameter/spatial
multiindex, and substitution is the ordinary mathlib formal substitution. -/
def formalRhs {p d m : Nat}
    (F : Fin m → MvPowerSeries
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ)
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (i : Fin m) : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
  MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ) (jetInput u)
    (fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) (F i))

private def Agree {A : Type*} [Semiring A] (k : Nat)
    (f g : PowerSeries A) : Prop :=
  ∀ n, n < k → PowerSeries.coeff n f = PowerSeries.coeff n g

private theorem agree_refl {A : Type*} [Semiring A] (k : Nat) (f : PowerSeries A) :
    Agree k f f := fun _ _ => rfl

private theorem agree_trans {A : Type*} [Semiring A] {k : Nat}
    {f g h : PowerSeries A} (hfg : Agree k f g) (hgh : Agree k g h) : Agree k f h :=
  fun n hn => (hfg n hn).trans (hgh n hn)

private theorem agree_mono {A : Type*} [Semiring A] {k l : Nat}
    {f g : PowerSeries A} (hkl : k ≤ l) (h : Agree l f g) : Agree k f g :=
  fun n hn => h n (hn.trans_le hkl)

private theorem agree_truncTotal {A : Type*} [CommSemiring A] {k : Nat}
    {f g : PowerSeries A} (h : Agree k f g) :
    MvPowerSeries.truncTotal k f = MvPowerSeries.truncTotal k g := by
  classical
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree < k
  · rw [MvPowerSeries.coeff_truncTotal f ha, MvPowerSeries.coeff_truncTotal g ha]
    have hd : a.degree = a () := by
      rw [Finsupp.degree_eq_sum]
      simp
    have hh := h (a ()) (by simpa only [hd] using ha)
    rw [PowerSeries.coeff_def (s := a) (n := a ()) rfl] at hh
    exact hh
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero f (Nat.le_of_not_gt ha),
      MvPowerSeries.coeff_truncTotal_eq_zero g (Nat.le_of_not_gt ha)]

private theorem agree_of_truncTotal_eq {A : Type*} [CommSemiring A] {k : Nat}
    {f g : PowerSeries A}
    (h : MvPowerSeries.truncTotal k f = MvPowerSeries.truncTotal k g) : Agree k f g := by
  intro n hn
  have hd : (Finsupp.single () n).degree < k := by
    simpa only [Finsupp.degree_single] using hn
  have hh := congrArg
    (fun Q : MvPolynomial Unit A => Q.coeff (Finsupp.single () n)) h
  rw [MvPowerSeries.coeff_truncTotal f hd, MvPowerSeries.coeff_truncTotal g hd] at hh
  exact hh

private theorem subst_agree {A : Type*} [CommRing A] {σ : Type*} {k : Nat}
    (f : MvPowerSeries σ A) {a b : σ → PowerSeries A}
    (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst b)
    (h : ∀ s, Agree k (a s) (b s)) :
    Agree k (MvPowerSeries.subst a f) (MvPowerSeries.subst b f) := by
  have ht : (fun s => ((a s).truncTotal k).toMvPowerSeries) =
      (fun s => ((b s).truncTotal k).toMvPowerSeries) := by
    funext s
    exact congrArg (fun Q : MvPolynomial Unit A => Q.toMvPowerSeries)
      (agree_truncTotal (h s))
  apply agree_of_truncTotal_eq
  calc
    _ = (MvPowerSeries.subst
        (fun s => ((a s).truncTotal k).toMvPowerSeries) f).truncTotal k :=
      MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
        (f := f) (k := k) (x := fun _ => k) ha (fun _ => le_rfl)
    _ = (MvPowerSeries.subst
        (fun s => ((b s).truncTotal k).toMvPowerSeries) f).truncTotal k := by rw [ht]
    _ = _ :=
      (MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
        (f := f) (k := k) (x := fun _ => k) hb (fun _ => le_rfl)).symm

private def invNat (A : Type*) [CommRing A] [Algebra ℂ A] (n : Nat) : A :=
  algebraMap ℂ A (((n + 1 : Nat) : ℂ)⁻¹)

private theorem invNat_mul_nat (A : Type*) [CommRing A] [Algebra ℂ A] (n : Nat) :
    invNat A n * ((n + 1 : Nat) : A) = 1 := by
  have hn : ((n + 1 : Nat) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h := congrArg (algebraMap ℂ A) (inv_mul_cancel₀ hn)
  simpa only [invNat, map_mul, map_one, map_natCast] using h

private def primitive {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | n + 1 => invNat A n * PowerSeries.coeff n f

private theorem coeff_primitive_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) : PowerSeries.coeff 0 (primitive f) = 0 := by
  simp only [primitive, PowerSeries.coeff_mk]

private theorem coeff_primitive_succ {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) (n : Nat) :
    PowerSeries.coeff (n + 1) (primitive f) = invNat A n * PowerSeries.coeff n f := by
  simp only [primitive, PowerSeries.coeff_mk]

private theorem constantCoeff_primitive {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) : PowerSeries.constantCoeff (primitive f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_primitive_zero f

private theorem derivative_primitive {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) : PowerSeries.derivative (primitive f) = f := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, coeff_primitive_succ]
  calc
    _ = PowerSeries.coeff n f * (invNat A n * ((n + 1 : Nat) : A)) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [invNat_mul_nat, mul_one]

private theorem primitive_derivative {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 0) :
    primitive (PowerSeries.derivative f) = f := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [coeff_primitive_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  | succ n =>
    rw [coeff_primitive_succ, PowerSeries.coeff_derivative]
    calc
      _ = PowerSeries.coeff (n + 1) f * (invNat A n * ((n + 1 : Nat) : A)) := by
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [invNat_mul_nat, mul_one]

private theorem primitive_agree {A : Type*} [CommRing A] [Algebra ℂ A]
    {k : Nat} {f g : PowerSeries A} (h : Agree k f g) :
    Agree (k + 1) (primitive f) (primitive g) := by
  intro n hn
  cases n with
  | zero => rw [coeff_primitive_zero, coeff_primitive_zero]
  | succ n =>
    rw [coeff_primitive_succ, coeff_primitive_succ, h n (Nat.lt_of_succ_lt_succ hn)]

private def InitialZero {p d m : Nat} (u : Unknown p d m) : Prop :=
  ∀ i, PowerSeries.constantCoeff (u i) = 0

private abbrev State (p d m : Nat) := {u : Unknown p d m // InitialZero u}

private def VecAgree {p d m : Nat} (k : Nat) (u v : Unknown p d m) : Prop :=
  ∀ i, Agree k (u i) (v i)

private theorem spatialDerivative_constantCoeff {p d : Nat} (j : Fin d)
    {u : PowerSeries (Coeff p d)} (h : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (spatialDerivative j u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [spatialDerivative, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]

private theorem jetInput_hasSubst {p d m : Nat} {u : Unknown p d m}
    (hu : InitialZero u) : MvPowerSeries.HasSubst (jetInput u) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (jetInput u s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact hu i
    | inr ij => exact spatialDerivative_constantCoeff ij.2 (hu ij.1)

private theorem spatialDerivative_agree {p d : Nat} {k : Nat} (j : Fin d)
    {u v : PowerSeries (Coeff p d)} (h : Agree k u v) :
    Agree k (spatialDerivative j u) (spatialDerivative j v) := by
  intro n hn
  simp only [spatialDerivative, PowerSeries.coeff_mk]
  rw [h n hn]

private theorem jetInput_agree {p d m : Nat} {k : Nat} {u v : Unknown p d m}
    (h : VecAgree k u v) : ∀ s, Agree k (jetInput u s) (jetInput v s) := by
  intro s
  cases s with
  | none => exact agree_refl _ _
  | some s =>
    cases s with
    | inl i => exact h i
    | inr ij => exact spatialDerivative_agree ij.2 (h ij.1)

private theorem rhs_agree {p d m : Nat} (F : Input p d m) {k : Nat}
    (u v : State p d m) (h : VecAgree k u.1 v.1) :
    VecAgree k (formalRhs F u.1) (formalRhs F v.1) := by
  intro i
  exact subst_agree (currySeries (F i))
    (jetInput_hasSubst u.2) (jetInput_hasSubst v.2) (jetInput_agree h)

private def step {p d m : Nat} (F : Input p d m) (u : State p d m) : State p d m :=
  ⟨fun i => primitive (formalRhs F u.1 i),
    fun i => constantCoeff_primitive (formalRhs F u.1 i)⟩

private theorem step_agree {p d m : Nat} (F : Input p d m) {k : Nat}
    (u v : State p d m) (h : VecAgree k u.1 v.1) :
    VecAgree (k + 1) (step F u).1 (step F v).1 := by
  intro i
  exact primitive_agree (rhs_agree F u v h i)

private def approximant {p d m : Nat} (F : Input p d m) : Nat → State p d m
  | 0 => ⟨0, fun _ => (PowerSeries.constantCoeff (R := Coeff p d)).map_zero⟩
  | n + 1 => step F (approximant F n)

private theorem approximant_consecutive {p d m : Nat} (F : Input p d m) (n : Nat) :
    VecAgree n (approximant F n).1 (approximant F (n + 1)).1 := by
  induction n with
  | zero =>
    intro i k hk
    exact (Nat.not_lt_zero k hk).elim
  | succ n ih => exact step_agree F _ _ ih

private theorem approximant_stable {p d m : Nat} (F : Input p d m)
    (r s : Nat) (hrs : r ≤ s) :
    VecAgree r (approximant F r).1 (approximant F s).1 := by
  induction s, hrs using Nat.le_induction with
  | base => intro i; exact agree_refl _ _
  | succ s hrs ih =>
    intro i
    exact agree_trans (ih i) (agree_mono hrs (approximant_consecutive F s i))

private def formalSolution {p d m : Nat} (F : Input p d m) : Unknown p d m :=
  fun i => PowerSeries.mk fun n => PowerSeries.coeff n ((approximant F (n + 1)).1 i)

private theorem formalSolution_initial {p d m : Nat} (F : Input p d m) :
    InitialZero (formalSolution F) := by
  intro i
  change PowerSeries.constantCoeff (PowerSeries.mk
    (fun n => PowerSeries.coeff n ((approximant F (n + 1)).1 i))) = 0
  rw [PowerSeries.constantCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (approximant F 1).2 i

private def solutionState {p d m : Nat} (F : Input p d m) : State p d m :=
  ⟨formalSolution F, formalSolution_initial F⟩

private theorem solution_agrees_approximant {p d m : Nat} (F : Input p d m) (k : Nat) :
    VecAgree k (solutionState F).1 (approximant F k).1 := by
  intro i n hn
  simp only [solutionState, formalSolution, PowerSeries.coeff_mk]
  exact approximant_stable F (n + 1) k (Nat.succ_le_of_lt hn) i n (Nat.lt_succ_self n)

private theorem solution_fixed {p d m : Nat} (F : Input p d m) :
    solutionState F = step F (solutionState F) := by
  apply Subtype.ext
  funext i
  apply PowerSeries.ext
  intro n
  have hleft := solution_agrees_approximant F (n + 1) i n (Nat.lt_succ_self n)
  have hright := step_agree F (solutionState F) (approximant F n)
    (solution_agrees_approximant F n) i n (Nat.lt_succ_self n)
  exact hleft.trans hright.symm

private theorem fixed_unique {p d m : Nat} (F : Input p d m)
    (u v : State p d m) (hu : u = step F u) (hv : v = step F v) : u = v := by
  have h : ∀ k, VecAgree k u.1 v.1 := by
    intro k
    induction k with
    | zero =>
      intro i n hn
      exact (Nat.not_lt_zero n hn).elim
    | succ k ih =>
      have hs := step_agree F u v ih
      rw [← hu, ← hv] at hs
      exact hs
  apply Subtype.ext
  funext i
  apply PowerSeries.ext
  intro n
  exact h (n + 1) i n (Nat.lt_succ_self n)

private theorem equation_fixed {p d m : Nat} (F : Input p d m)
    (u : State p d m) (hu : ∀ i, PowerSeries.derivative (u.1 i) = formalRhs F u.1 i) :
    u = step F u := by
  apply Subtype.ext
  funext i
  change u.1 i = primitive (formalRhs F u.1 i)
  rw [← hu i]
  exact (primitive_derivative (u.1 i) (u.2 i)).symm

/-- Every formal zero-initial first-order normal system has one formal solution.
The full parameter/spatial multiindex is retained in every time coefficient.
The displayed recurrence is derived from the same actual formal substitution.
No convergence or analytic solution is asserted. -/
theorem existsUnique_formal_normal_solution (p d m : Nat)
    (F : Fin m → MvPowerSeries
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ) :
    ∃! u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeries.derivative (u i) = formalRhs F u i) ∧
      (∀ i n, PowerSeries.coeff (n + 1) (u i) =
        algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ)
          (((n + 1 : Nat) : ℂ)⁻¹) * PowerSeries.coeff n (formalRhs F u i)) := by
  let u := solutionState F
  have hfixed : u = step F u := solution_fixed F
  have heq (i : Fin m) : u.1 i = primitive (formalRhs F u.1 i) :=
    congrArg (fun v : State p d m => v.1 i) hfixed
  have hderiv (i : Fin m) : PowerSeries.derivative (u.1 i) = formalRhs F u.1 i := by
    calc
      _ = PowerSeries.derivative (primitive (formalRhs F u.1 i)) :=
        congrArg (fun a : PowerSeries (Coeff p d) => PowerSeries.derivative a) (heq i)
      _ = _ := derivative_primitive _
  refine ⟨u.1, ⟨u.2, hderiv, ?_⟩, ?_⟩
  · intro i n
    calc
      _ = PowerSeries.coeff (n + 1) (primitive (formalRhs F u.1 i)) :=
        congrArg (PowerSeries.coeff (n + 1)) (heq i)
      _ = _ := coeff_primitive_succ _ n
  · intro v hv
    let vs : State p d m := ⟨v, hv.1⟩
    have hvfixed : vs = step F vs := equation_fixed F vs hv.2.1
    exact congrArg (fun w : State p d m => w.1) (fixed_unique F vs u hvfixed hfixed)

end ProjectiveTwistorEinsteinGerms.CKFormalNormalRecursion

set_option autoImplicit false

/-!
# Nonnegative coefficients of the actual formal normal solution

Nonnegativity is the literal complex predicate `im = 0` and `0 ≤ re`.
Every formal operation below is the actual coefficient, partial derivative,
truncation, multiplication, or substitution from mathlib.  The substitution
proof uses its finite coefficient support, not an abstract positivity witness.

All spatial and parameter coefficients are retained simultaneously.  The
result is formal and does not assert convergence or domination by a scalar
analytic majorant.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKFormalPositiveCoefficients

open scoped BigOperators

open CKFormalNormalRecursion

/-- A complex coefficient is real and nonnegative. -/
def NonnegativeCoefficient (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

private def complexCone : Subsemiring ℂ where
  carrier := {z | NonnegativeCoefficient z}
  zero_mem' := ⟨rfl, le_rfl⟩
  one_mem' := ⟨rfl, zero_le_one⟩
  add_mem' := by
    intro a b ha hb
    constructor
    · simp only [Complex.add_im, ha.1, hb.1, add_zero]
    · simpa only [Complex.add_re] using add_nonneg ha.2 hb.2
  mul_mem' := by
    intro a b ha hb
    constructor
    · simp only [Complex.mul_im, ha.1, hb.1, mul_zero, zero_mul, add_zero]
    · simpa only [Complex.mul_re, ha.1, hb.1, zero_mul, sub_zero] using
        mul_nonneg ha.2 hb.2

private def coefficientCone {A : Type*} [CommSemiring A]
    (C : Subsemiring A) (σ : Type*) : Subsemiring (MvPowerSeries σ A) where
  carrier := {f | ∀ a, MvPowerSeries.coeff a f ∈ C}
  zero_mem' := by
    intro a
    rw [MvPowerSeries.coeff_zero]
    exact C.zero_mem
  one_mem' := by
    classical
    intro a
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact C.one_mem
    · exact C.zero_mem
  add_mem' := by
    intro f g hf hg a
    rw [map_add]
    exact C.add_mem (hf a) (hg a)
  mul_mem' := by
    classical
    intro f g hf hg a
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem (fun q _ => C.mul_mem (hf q.1) (hg q.2))

private theorem power_mem_iff {A : Type*} [CommSemiring A] (C : Subsemiring A)
    (f : PowerSeries A) :
    f ∈ coefficientCone C Unit ↔ ∀ n, PowerSeries.coeff n f ∈ C := by
  constructor
  · intro hf n
    exact hf (Finsupp.single () n)
  · intro hf a
    have h := hf (a ())
    rw [PowerSeries.coeff_def (s := a) (n := a ()) rfl] at h
    exact h

private theorem C_mem {A : Type*} [CommSemiring A] (C : Subsemiring A)
    (σ : Type*) {a : A} (ha : a ∈ C) :
    MvPowerSeries.C a ∈ coefficientCone C σ := by
  classical
  intro b
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact ha
  · exact C.zero_mem

private theorem X_mem {A : Type*} [CommSemiring A] (C : Subsemiring A)
    {σ : Type*} (s : σ) : MvPowerSeries.X s ∈ coefficientCone C σ := by
  classical
  intro b
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact C.one_mem
  · exact C.zero_mem

private theorem pderiv_mem {A : Type*} [CommSemiring A] (C : Subsemiring A)
    {σ : Type*} (s : σ) {f : MvPowerSeries σ A}
    (hf : f ∈ coefficientCone C σ) :
    MvPowerSeries.pderiv s f ∈ coefficientCone C σ := by
  intro a
  rw [MvPowerSeries.coeff_pderiv]
  apply C.mul_mem (hf _)
  simpa only [Nat.cast_add, Nat.cast_one] using natCast_mem C (a s + 1)

private theorem subst_mem {A : Type*} [CommRing A] (C : Subsemiring A)
    {σ τ : Type*} {a : σ → MvPowerSeries τ A}
    (ha : MvPowerSeries.HasSubst a) (f : MvPowerSeries σ A)
    (hf : f ∈ coefficientCone C σ)
    (haC : ∀ s, a s ∈ coefficientCone C τ) :
    MvPowerSeries.subst (R := A) a f ∈ coefficientCone C τ := by
  classical
  intro e
  rw [MvPowerSeries.coeff_subst ha f e]
  have hfinite := MvPowerSeries.coeff_subst_finite ha f e
  rw [finsum_eq_sum _ hfinite]
  apply sum_mem
  intro d _
  have hprod : d.prod (fun s k => (a s) ^ k) ∈ coefficientCone C τ := by
    change (∏ s ∈ d.support, (a s) ^ d s) ∈ coefficientCone C τ
    exact prod_mem (fun s _ => (coefficientCone C τ).pow_mem (haC s) _)
  simpa only [smul_eq_mul] using C.mul_mem (hf d) (hprod e)

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Slots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))
private abbrev Coeff (p d : Nat) := MvPowerSeries (Base p d) ℂ
private abbrev Unknown (p d m : Nat) := Fin m → PowerSeries (Coeff p d)
private abbrev Input (p d m : Nat) :=
  Fin m → MvPowerSeries (Base p d ⊕ Slots d m) ℂ
private abbrev baseCone (p d : Nat) := coefficientCone complexCone (Base p d)
private abbrev timeCone (p d : Nat) := coefficientCone (baseCone p d) Unit

private def Curried {p d m : Nat} (F : Input p d m) (i : Fin m) :
    MvPowerSeries (Slots d m) (Coeff p d) :=
  fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) (F i)

private theorem curried_mem {p d m : Nat} (F : Input p d m)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i))) (i : Fin m) :
    Curried F i ∈ coefficientCone (baseCone p d) (Slots d m) := by
  intro a b
  exact hF i (Finsupp.sumElim b a)

private def InitialZero {p d m : Nat} (u : Unknown p d m) : Prop :=
  ∀ i, PowerSeries.constantCoeff (u i) = 0

private def Positive {p d m : Nat} (u : Unknown p d m) : Prop :=
  ∀ i, u i ∈ timeCone p d

private theorem spatialDerivative_mem {p d : Nat} (j : Fin d)
    {u : PowerSeries (Coeff p d)} (hu : u ∈ timeCone p d) :
    spatialDerivative j u ∈ timeCone p d := by
  apply (power_mem_iff (baseCone p d) _).mpr
  intro n
  simp only [spatialDerivative, PowerSeries.coeff_mk]
  exact pderiv_mem complexCone (Sum.inr j)
    ((power_mem_iff (baseCone p d) u).mp hu n)

private theorem spatialDerivative_initial {p d : Nat} (j : Fin d)
    {u : PowerSeries (Coeff p d)} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (spatialDerivative j u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [spatialDerivative, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero]

private theorem jetInput_hasSubst {p d m : Nat} {u : Unknown p d m}
    (hu : InitialZero u) : MvPowerSeries.HasSubst (jetInput u) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (jetInput u s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact hu i
    | inr ij => exact spatialDerivative_initial ij.2 (hu ij.1)

private theorem jetInput_mem {p d m : Nat} {u : Unknown p d m} (hu : Positive u) :
    ∀ s, jetInput u s ∈ timeCone p d := by
  intro s
  cases s with
  | none => exact X_mem (baseCone p d) ()
  | some s =>
    cases s with
    | inl i => exact hu i
    | inr ij => exact spatialDerivative_mem ij.2 (hu ij.1)

private theorem rhs_mem {p d m : Nat} (F : Input p d m)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i)))
    {u : Unknown p d m} (h0 : InitialZero u) (hu : Positive u) (i : Fin m) :
    formalRhs F u i ∈ timeCone p d := by
  change MvPowerSeries.subst (R := Coeff p d) (jetInput u) (Curried F i) ∈ timeCone p d
  exact subst_mem (baseCone p d) (jetInput_hasSubst h0) (Curried F i)
    (curried_mem F hF i) (jetInput_mem hu)

private theorem inverse_nat_mem (n : Nat) :
    (((n + 1 : Nat) : ℂ)⁻¹) ∈ complexCone := by
  constructor
  · simp only [Complex.inv_im, Complex.natCast_im, neg_zero, zero_div]
  · rw [Complex.inv_re]
    exact div_nonneg (by simpa only [Complex.natCast_re] using Nat.cast_nonneg (n + 1))
      (Complex.normSq_nonneg _)

private theorem inverse_nat_base_mem (p d n : Nat) :
    algebraMap ℂ (Coeff p d) (((n + 1 : Nat) : ℂ)⁻¹) ∈ baseCone p d := by
  change MvPowerSeries.C (((n + 1 : Nat) : ℂ)⁻¹) ∈ baseCone p d
  exact C_mem complexCone (Base p d) (inverse_nat_mem n)

private def primitive {p d : Nat} (f : PowerSeries (Coeff p d)) :
    PowerSeries (Coeff p d) :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | n + 1 => algebraMap ℂ (Coeff p d) (((n + 1 : Nat) : ℂ)⁻¹) *
        PowerSeries.coeff n f

private theorem primitive_initial {p d : Nat} (f : PowerSeries (Coeff p d)) :
    PowerSeries.constantCoeff (primitive f) = 0 := by
  simp only [primitive, PowerSeries.constantCoeff_mk]

private theorem primitive_mem {p d : Nat} {f : PowerSeries (Coeff p d)}
    (hf : f ∈ timeCone p d) : primitive f ∈ timeCone p d := by
  apply (power_mem_iff (baseCone p d) _).mpr
  intro n
  cases n with
  | zero =>
    simp only [primitive, PowerSeries.coeff_mk]
    exact (baseCone p d).zero_mem
  | succ n =>
    simp only [primitive, PowerSeries.coeff_mk]
    exact (baseCone p d).mul_mem (inverse_nat_base_mem p d n)
      ((power_mem_iff (baseCone p d) f).mp hf n)

private def picard {p d m : Nat} (F : Input p d m) : Nat → Unknown p d m
  | 0 => 0
  | n + 1 => fun i => primitive (formalRhs F (picard F n) i)

private theorem picard_properties {p d m : Nat} (F : Input p d m)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i))) (n : Nat) :
    InitialZero (picard F n) ∧ Positive (picard F n) := by
  induction n with
  | zero =>
    constructor
    · intro i
      exact (PowerSeries.constantCoeff (R := Coeff p d)).map_zero
    · intro i
      exact (timeCone p d).zero_mem
  | succ n ih =>
    constructor
    · intro i
      exact primitive_initial _
    · intro i
      exact primitive_mem (rhs_mem F hF ih.1 ih.2 i)

private theorem truncated_mem {A : Type*} [CommSemiring A] (C : Subsemiring A)
    (k : Nat) (f : PowerSeries A)
    (hf : ∀ n, n < k → PowerSeries.coeff n f ∈ C) :
    ((f.truncTotal k).toMvPowerSeries) ∈ coefficientCone C Unit := by
  classical
  intro a
  rw [MvPolynomial.coeff_coe]
  by_cases ha : a.degree < k
  · rw [MvPowerSeries.coeff_truncTotal f ha]
    have hd : a.degree = a () := by
      rw [Finsupp.degree_eq_sum]
      simp
    have h := hf (a ()) (by simpa only [hd] using ha)
    rw [PowerSeries.coeff_def (s := a) (n := a ()) rfl] at h
    exact h
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero f (Nat.le_of_not_gt ha)]
    exact C.zero_mem

private theorem coeff_subst_truncated {A : Type*} [CommRing A] {σ : Type*}
    (f : MvPowerSeries σ A) {a : σ → PowerSeries A}
    (ha : MvPowerSeries.HasSubst a) (n : Nat) :
    PowerSeries.coeff n (MvPowerSeries.subst (R := A) a f) =
      PowerSeries.coeff n (MvPowerSeries.subst (R := A)
        (fun s => ((a s).truncTotal (n + 1)).toMvPowerSeries) f) := by
  have h := MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
    (f := f) (k := n + 1) (x := fun _ => n + 1) ha (fun _ => le_rfl)
  have hd : (Finsupp.single () n).degree < n + 1 := by
    simpa only [Finsupp.degree_single] using Nat.lt_succ_self n
  have hc := congrArg
    (fun Q : MvPolynomial Unit A => Q.coeff (Finsupp.single () n)) h
  rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd] at hc
  exact hc

private theorem input_mem_below {p d m : Nat} {u : Unknown p d m} (k : Nat)
    (hu : ∀ i n, n < k → PowerSeries.coeff n (u i) ∈ baseCone p d) :
    ∀ s n, n < k → PowerSeries.coeff n (jetInput u s) ∈ baseCone p d := by
  intro s n hn
  cases s with
  | none =>
    have hx : (PowerSeries.X : PowerSeries (Coeff p d)) ∈ timeCone p d :=
      X_mem (baseCone p d) ()
    exact (power_mem_iff (baseCone p d) _).mp hx n
  | some s =>
    cases s with
    | inl i => exact hu i n hn
    | inr ij =>
      simp only [jetInput, spatialDerivative, PowerSeries.coeff_mk]
      exact pderiv_mem complexCone (Sum.inr ij.2) (hu ij.1 n hn)

private theorem rhs_coefficient_mem {p d m : Nat} (F : Input p d m)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i)))
    {u : Unknown p d m} (h0 : InitialZero u) (n : Nat)
    (hu : ∀ i r, r < n + 1 → PowerSeries.coeff r (u i) ∈ baseCone p d)
    (i : Fin m) : PowerSeries.coeff n (formalRhs F u i) ∈ baseCone p d := by
  let a := jetInput u
  let b := fun s : Slots d m => ((a s).truncTotal (n + 1)).toMvPowerSeries
  have ha : MvPowerSeries.HasSubst a := jetInput_hasSubst h0
  have hb : MvPowerSeries.HasSubst b :=
    ha.truncTotal (x := fun _ : Slots d m => n + 1)
  have hbp : ∀ s, b s ∈ timeCone p d := by
    intro s
    exact truncated_mem (baseCone p d) (n + 1) (a s) (input_mem_below (n + 1) hu s)
  have hs : MvPowerSeries.subst (R := Coeff p d) b (Curried F i) ∈ timeCone p d :=
    subst_mem (baseCone p d) hb (Curried F i) (curried_mem F hF i) hbp
  have hn := (power_mem_iff (baseCone p d) _).mp hs n
  have he := coeff_subst_truncated (Curried F i) ha n
  change PowerSeries.coeff n (MvPowerSeries.subst (R := Coeff p d) a (Curried F i)) ∈
    baseCone p d
  rw [he]
  exact hn

private theorem solution_mem {p d m : Nat} (F : Input p d m)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i)))
    {u : Unknown p d m} (h0 : InitialZero u)
    (hrec : ∀ i n, PowerSeries.coeff (n + 1) (u i) =
      algebraMap ℂ (Coeff p d) (((n + 1 : Nat) : ℂ)⁻¹) *
        PowerSeries.coeff n (formalRhs F u i)) :
    ∀ n i, PowerSeries.coeff n (u i) ∈ baseCone p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 i]
      exact (baseCone p d).zero_mem
    | succ n =>
      intro i
      rw [hrec i n]
      exact (baseCone p d).mul_mem (inverse_nat_base_mem p d n)
        (rhs_coefficient_mem F hF h0 n (fun j r hr => ih r hr j) i)

/-- Every zero-initial solution of the actual normal coefficient recurrence
has nonnegative coefficients when every literal RHS coefficient is nonnegative. -/
theorem normal_recurrence_coefficients_nonnegative {p d m : Nat}
    (F : Fin m → MvPowerSeries
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i)))
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hrec : ∀ i n, PowerSeries.coeff (n + 1) (u i) =
      algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
        PowerSeries.coeff n (formalRhs F u i)) :
    ∀ i n b, NonnegativeCoefficient (MvPowerSeries.coeff b (PowerSeries.coeff n (u i))) := by
  intro i n b
  exact solution_mem F hF h0 hrec n i b

/-- The unique formal normal solution supplied by the actual existence theorem
has nonnegative coefficients.  No convergence or scalar-majorant bridge is asserted. -/
theorem existsUnique_nonnegative_formal_normal_solution (p d m : Nat)
    (F : Fin m → MvPowerSeries
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ)
    (hF : ∀ i a, NonnegativeCoefficient (MvPowerSeries.coeff a (F i))) :
    ∃! u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeries.derivative (u i) = formalRhs F u i) ∧
      (∀ i n, PowerSeries.coeff (n + 1) (u i) =
        algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ)
          (((n + 1 : Nat) : ℂ)⁻¹) * PowerSeries.coeff n (formalRhs F u i)) ∧
      (∀ i n b, NonnegativeCoefficient
        (MvPowerSeries.coeff b (PowerSeries.coeff n (u i)))) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_formal_normal_solution p d m F
  refine ⟨u, ⟨hu.1, hu.2.1, hu.2.2, ?_⟩, ?_⟩
  · exact normal_recurrence_coefficients_nonnegative F hF u hu.1 hu.2.2
  · intro v hv
    exact huniq v ⟨hv.1, hv.2.1, hv.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.CKFormalPositiveCoefficients
