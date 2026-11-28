module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic

/-!
# Polynomial identity on the actual paired maximal real form

The two complex lists remain independent polynomial variables. Vanishing at
(z, conjugate z) with a real numerical scalar is a hypothesis, from which the
zero polynomial is proved by an explicit invertible coordinate change.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MaximalRealForm

open scoped ComplexConjugate

theorem eq_zero_of_real_points {σ : Type*} (p : MvPolynomial σ ℂ)
    (h : ∀ x : σ → ℝ, MvPolynomial.aeval (fun i => (x i : ℂ)) p = 0) : p = 0 := by
  classical
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have hi : (Set.range (fun x : ℝ => (x : ℂ))).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  apply MvPolynomial.funext_set (fun _ : σ => Set.range (fun x : ℝ => (x : ℂ))) (fun _ => hi)
  intro x hx
  have hy : ∀ i : σ, ∃ y : ℝ, (y : ℂ) = x i := fun i => hx i (Set.mem_univ i)
  choose y hy using hy
  have he : (fun i : σ => (y i : ℂ)) = x := funext hy
  simpa only [he, MvPolynomial.aeval_eq_eval, map_zero] using h y

abbrev Variables (ι : Type*) := Unit ⊕ (Bool × ι)
abbrev Polynomial (ι : Type*) := MvPolynomial (Variables ι) ℂ

def realFormPoint {ι : Type*} (t : ℝ) (z : ι → ℂ) : Variables ι → ℂ
  | .inl _ => t
  | .inr (false, i) => z i
  | .inr (true, i) => conj (z i)

def cartesianPoint {ι : Type*} (x : Variables ι → ℂ) : Variables ι → ℂ
  | .inl _ => x (.inl ())
  | .inr (false, i) => x (.inr (false, i)) + Complex.I * x (.inr (true, i))
  | .inr (true, i) => x (.inr (false, i)) - Complex.I * x (.inr (true, i))

def inversePoint {ι : Type*} (u : Variables ι → ℂ) : Variables ι → ℂ
  | .inl _ => u (.inl ())
  | .inr (false, i) => (u (.inr (false, i)) + u (.inr (true, i))) / 2
  | .inr (true, i) => (-Complex.I / 2) * (u (.inr (false, i)) - u (.inr (true, i)))

theorem cartesianPoint_inversePoint {ι : Type*} (u : Variables ι → ℂ) :
    cartesianPoint (inversePoint u) = u := by
  funext v
  rcases v with t | ⟨b, i⟩
  · cases t
    rfl
  · cases b <;> simp only [cartesianPoint, inversePoint] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem cartesianPoint_real {ι : Type*} (x : Variables ι → ℝ) :
    cartesianPoint (fun v => (x v : ℂ)) =
      realFormPoint (x (.inl ())) (fun i =>
        (x (.inr (false, i)) : ℂ) + Complex.I * (x (.inr (true, i)) : ℂ)) := by
  funext v
  rcases v with t | ⟨b, i⟩
  · cases t
    rfl
  · cases b <;> simp [cartesianPoint, realFormPoint, sub_eq_add_neg]

def cartesianVariable {ι : Type*} : Variables ι → Polynomial ι
  | .inl _ => MvPolynomial.X (.inl ())
  | .inr (false, i) => MvPolynomial.X (.inr (false, i)) +
      MvPolynomial.C Complex.I * MvPolynomial.X (.inr (true, i))
  | .inr (true, i) => MvPolynomial.X (.inr (false, i)) -
      MvPolynomial.C Complex.I * MvPolynomial.X (.inr (true, i))

def cartesianPullback {ι : Type*} : Polynomial ι →ₐ[ℂ] Polynomial ι :=
  MvPolynomial.aeval cartesianVariable

theorem evaluate_cartesianVariable {ι : Type*} (x : Variables ι → ℂ) (v : Variables ι) :
    MvPolynomial.aeval x (cartesianVariable v) = cartesianPoint x v := by
  rcases v with t | ⟨b, i⟩
  · cases t
    simp [cartesianVariable, cartesianPoint]
  · cases b <;> simp [cartesianVariable, cartesianPoint]

theorem evaluate_cartesianPullback {ι : Type*} (x : Variables ι → ℂ) (p : Polynomial ι) :
    MvPolynomial.aeval x (cartesianPullback p) = MvPolynomial.aeval (cartesianPoint x) p := by
  have he : (fun v => MvPolynomial.aeval x (cartesianVariable v)) = cartesianPoint x :=
    funext (evaluate_cartesianVariable x)
  change MvPolynomial.aeval x (MvPolynomial.aeval cartesianVariable p) = _
  simpa only [he] using
    MvPolynomial.comp_aeval_apply cartesianVariable (MvPolynomial.aeval x) p

theorem cartesianPullback_injective (ι : Type*) :
    Function.Injective (cartesianPullback (ι := ι)) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro p q hpq
  apply MvPolynomial.funext
  intro u
  have he := congrArg (fun P : Polynomial ι => MvPolynomial.aeval (inversePoint u) P) hpq
  rw [evaluate_cartesianPullback, evaluate_cartesianPullback, cartesianPoint_inversePoint] at he
  simpa only [MvPolynomial.aeval_eq_eval] using he

theorem eq_zero_of_realForm {ι : Type*} (p : Polynomial ι)
    (h : ∀ (t : ℝ) (z : ι → ℂ), MvPolynomial.aeval (realFormPoint t z) p = 0) : p = 0 := by
  have he : cartesianPullback p = 0 := by
    apply eq_zero_of_real_points
    intro x
    rw [evaluate_cartesianPullback, cartesianPoint_real]
    exact h _ _
  apply cartesianPullback_injective ι
  simpa only [map_zero] using he

end ProjectiveTwistorEinsteinGerms.MaximalRealForm
