module

public import ProjectiveTwistorEinsteinGerms.Formal.MetricInverse
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fin.VecNotation

/-!
# Symmetric covariant spinors in the fixed source basis

The inputs are permutation-invariant multilinear forms on the two-dimensional
spin space. Their five order-zero record entries are tensor components indexed
by the number of slots equal to one, not coefficients of a generating polynomial.
The two chiral copies will be supplied independently.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent

variable (R : Type*) [CommRing R]

abbrev Space := SpinIndex → R

/-- The symmetry condition defining the source's covariant symmetric tensor space. -/
def symmetricForms (n : ℕ) :
    Submodule R (MultilinearMap R (fun _ : Fin n => Space R) R) where
  carrier := {f | ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → Space R), f (v ∘ σ) = f v}
  zero_mem' := by intro σ v; rfl
  add_mem' := by
    intro f g hf hg σ v
    change f (v ∘ σ) + g (v ∘ σ) = f v + g v
    rw [hf σ v, hg σ v]
  smul_mem' := by
    intro c f hf σ v
    change c • f (v ∘ σ) = c • f v
    rw [hf σ v]

abbrev SymmetricFour := symmetricForms R 4

def basisVector (a : SpinIndex) : Space R := Pi.single a 1

variable {R}

def component (ψ : SymmetricFour R) (a b c d : SpinIndex) : R :=
  ψ.val ![basisVector R a, basisVector R b, basisVector R c, basisVector R d]

theorem component_swap01 (ψ : SymmetricFour R) (a b c d : SpinIndex) :
    component ψ b a c d = component ψ a b c d := by
  have h := ψ.property (Equiv.swap (0 : Fin 4) 1)
    ![basisVector R a, basisVector R b, basisVector R c, basisVector R d]
  have hv :
      (![basisVector R a, basisVector R b, basisVector R c, basisVector R d] ∘
        Equiv.swap (0 : Fin 4) 1) =
        ![basisVector R b, basisVector R a, basisVector R c, basisVector R d] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [hv, component] using h

theorem component_swap12 (ψ : SymmetricFour R) (a b c d : SpinIndex) :
    component ψ a c b d = component ψ a b c d := by
  have h := ψ.property (Equiv.swap (1 : Fin 4) 2)
    ![basisVector R a, basisVector R b, basisVector R c, basisVector R d]
  have hv :
      (![basisVector R a, basisVector R b, basisVector R c, basisVector R d] ∘
        Equiv.swap (1 : Fin 4) 2) =
        ![basisVector R a, basisVector R c, basisVector R b, basisVector R d] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [hv, component] using h

theorem component_swap23 (ψ : SymmetricFour R) (a b c d : SpinIndex) :
    component ψ a b d c = component ψ a b c d := by
  have h := ψ.property (Equiv.swap (2 : Fin 4) 3)
    ![basisVector R a, basisVector R b, basisVector R c, basisVector R d]
  have hv :
      (![basisVector R a, basisVector R b, basisVector R c, basisVector R d] ∘
        Equiv.swap (2 : Fin 4) 3) =
        ![basisVector R a, basisVector R b, basisVector R d, basisVector R c] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [hv, component] using h

def record (ψ : SymmetricFour R) : Fin 5 → R :=
  ![component ψ 0 0 0 0, component ψ 0 0 0 1, component ψ 0 0 1 1,
    component ψ 0 1 1 1, component ψ 1 1 1 1]

def countIndex (a b c d : SpinIndex) : Fin 5 :=
  ⟨a.val + b.val + c.val + d.val, by omega⟩

/-- Source indices count slots equal to one; no binomial coefficient is inserted. -/
theorem component_eq_record (ψ : SymmetricFour R) (a b c d : SpinIndex) :
    component ψ a b c d = record ψ (countIndex a b c d) := by
  have h01 (c d : SpinIndex) : component ψ 1 0 c d = component ψ 0 1 c d :=
    component_swap01 ψ 0 1 c d
  have h12 (a d : SpinIndex) : component ψ a 1 0 d = component ψ a 0 1 d :=
    component_swap12 ψ a 0 1 d
  have h23 (a b : SpinIndex) : component ψ a b 1 0 = component ψ a b 0 1 :=
    component_swap23 ψ a b 0 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [countIndex, record, h01, h12, h23]

/-- These components determine the actual multilinear form. -/
theorem component_ext {ψ φ : SymmetricFour R}
    (h : ∀ a b c d, component ψ a b c d = component φ a b c d) : ψ = φ := by
  apply Subtype.ext
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R SpinIndex)
  intro v
  have hv : (fun i => Pi.basisFun R SpinIndex (v i)) =
      ![basisVector R (v 0), basisVector R (v 1),
        basisVector R (v 2), basisVector R (v 3)] := by
    funext i
    fin_cases i <;> simp [basisVector]
  simpa only [hv, component] using h (v 0) (v 1) (v 2) (v 3)

theorem record_injective : Function.Injective (record (R := R)) := by
  intro ψ φ h
  apply component_ext
  intro a b c d
  rw [component_eq_record, component_eq_record, h]

end ProjectiveTwistorEinsteinGerms.Spinor
