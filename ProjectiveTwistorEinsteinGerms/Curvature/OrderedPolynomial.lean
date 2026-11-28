module

public import ProjectiveTwistorEinsteinGerms.Curvature.HighestLinear
public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Ordered raw curvature-jet polynomials

Derivative words are lists and are never sorted. A horizontal derivative
prepends its direction to a raw variable and extends by the actual Leibniz
derivation. Order bounds describe the variables, not polynomial degree.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature

structure Variable where
  derivatives : List Index
  slots : Fin 4 → Index

abbrev Poly := MvPolynomial Variable ℂ
abbrev RawFamily := List Index → Tensor

def symbol (v : List Index) (q : Fin 4 → Index) : Poly := MvPolynomial.X ⟨v, q⟩

def derivative (a : Index) : Derivation ℂ Poly Poly :=
  MvPolynomial.mkDerivation ℂ (fun x => symbol (a :: x.derivatives) x.slots)

theorem derivative_symbol (a : Index) (v : List Index) (q : Fin 4 → Index) :
    derivative a (symbol v q) = symbol (a :: v) q := by
  simp only [derivative, symbol, MvPolynomial.mkDerivation_X]

def orderedDerivative : List Index → Poly → Poly
  | [], p => p
  | a :: rest, p => derivative a (orderedDerivative rest p)

theorem orderedDerivative_symbol (pre v : List Index) (q : Fin 4 → Index) :
    orderedDerivative pre (symbol v q) = symbol (pre ++ v) q := by
  induction pre with
  | nil => rfl
  | cons a rest ih => simp only [orderedDerivative, ih, derivative_symbol, List.cons_append]

def bounded (n : ℕ) : Subalgebra ℂ Poly :=
  Algebra.adjoin ℂ (MvPolynomial.X '' {x : Variable | x.derivatives.length ≤ n})

theorem symbol_mem_bounded {n : ℕ} (v : List Index) (q : Fin 4 → Index)
    (hv : v.length ≤ n) : symbol v q ∈ bounded n :=
  Algebra.subset_adjoin ⟨⟨v, q⟩, hv, rfl⟩

theorem bounded_monotone {n m : ℕ} (h : n ≤ m) : bounded n ≤ bounded m := by
  apply Algebra.adjoin_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.trans h, rfl⟩

theorem derivative_mem_bounded (a : Index) {n : ℕ} {p : Poly} (hp : p ∈ bounded n) :
    derivative a p ∈ bounded (n + 1) := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨x, hx, rfl⟩
    change derivative a (symbol x.derivatives x.slots) ∈ bounded (n + 1)
    rw [derivative_symbol]
    exact symbol_mem_bounded _ _ (Nat.succ_le_succ hx)
  | algebraMap c =>
    rw [(derivative a).map_algebraMap]
    exact (bounded (n + 1)).zero_mem
  | add p q hp hq ihp ihq =>
    rw [map_add]
    exact (bounded (n + 1)).add_mem ihp ihq
  | mul p q hp hq ihp ihq =>
    simp only [Derivation.leibniz, smul_eq_mul]
    exact (bounded (n + 1)).add_mem
      ((bounded (n + 1)).mul_mem (bounded_monotone (Nat.le_succ n) hp) ihq)
      ((bounded (n + 1)).mul_mem (bounded_monotone (Nat.le_succ n) hq) ihp)

theorem orderedDerivative_mem_bounded (pre : List Index) {n : ℕ} {p : Poly}
    (hp : p ∈ bounded n) : orderedDerivative pre p ∈ bounded (n + pre.length) := by
  induction pre with
  | nil => simpa only [orderedDerivative, List.length_nil, Nat.add_zero] using hp
  | cons a rest ih =>
    simpa only [orderedDerivative, List.length_cons, Nat.add_assoc] using
      derivative_mem_bounded a ih

def evaluate (F : RawFamily) : Poly →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun x => F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3))

theorem evaluate_symbol (F : RawFamily) (v : List Index) (q : Fin 4 → Index) :
    evaluate F (symbol v q) = F v (q 0) (q 1) (q 2) (q 3) := by
  simp only [evaluate, symbol, MvPolynomial.aeval_X]

def SameThrough (n : ℕ) (F G : RawFamily) : Prop :=
  ∀ v, v.length ≤ n → F v = G v

theorem evaluate_eq_of_bounded {n : ℕ} {p : Poly} (hp : p ∈ bounded n)
    {F G : RawFamily} (hs : SameThrough n F G) : evaluate F p = evaluate G p := by
  have he : Set.EqOn (evaluate F) (evaluate G) (bounded n) := by
    apply AlgHom.eqOn_adjoin_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    change evaluate F (symbol x.derivatives x.slots) =
      evaluate G (symbol x.derivatives x.slots)
    rw [evaluate_symbol, evaluate_symbol, hs x.derivatives hx]
  exact he hp

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
