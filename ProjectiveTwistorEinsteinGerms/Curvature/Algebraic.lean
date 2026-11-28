module

public import ProjectiveTwistorEinsteinGerms.Spinor.FreeInputs
public import Mathlib.Tactic.LinearCombination

/-!
# Actual algebraic curvature conditions and the two fixed component readouts

These are the defining algebraic identities on the source's covariant curvature
tensor, with its last-slot output convention. No existence or inverse statement
is supplied as a structure field.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderZeroCurvature

open FixedTangent Spinor
open scoped BigOperators

structure IsAlgebraic (T : Tensor) : Prop where
  first_swap : ∀ a b c d, T b a c d = - T a b c d
  last_swap : ∀ a b c d, T a b d c = - T a b c d
  pair_swap : ∀ a b c d, T c d a b = T a b c d
  bianchi : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0

namespace IsAlgebraic

theorem first_diagonal {T : Tensor} (h : IsAlgebraic T) (a c d : Index) :
    T a a c d = 0 := by
  linear_combination (1 / 2 : ℂ) * h.first_swap a a c d

theorem last_diagonal {T : Tensor} (h : IsAlgebraic T) (a b c : Index) :
    T a b c c = 0 := by
  linear_combination (1 / 2 : ℂ) * h.last_swap a b c c

theorem weyl (ψplus ψminus : SymmetricFour ℂ) : IsAlgebraic (weyl ψplus ψminus) where
  first_swap := weyl_antisymmetric_first ψplus ψminus
  last_swap := weyl_antisymmetric_last ψplus ψminus
  pair_swap := weyl_pair_symmetric ψplus ψminus
  bianchi := weyl_bianchi ψplus ψminus

theorem scalarPart (Λ : ℂ) : IsAlgebraic (scalarPart Λ) where
  first_swap := scalarPart_antisymmetric_first Λ
  last_swap := scalarPart_antisymmetric_last Λ
  pair_swap := scalarPart_pair_symmetric Λ
  bianchi := scalarPart_bianchi Λ

theorem einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ) :
    IsAlgebraic (einstein ψplus ψminus Λ) where
  first_swap := einstein_antisymmetric_first ψplus ψminus Λ
  last_swap := einstein_antisymmetric_last ψplus ψminus Λ
  pair_swap := einstein_pair_symmetric ψplus ψminus Λ
  bianchi := einstein_bianchi ψplus ψminus Λ

theorem sub {T U : Tensor} (hT : IsAlgebraic T) (hU : IsAlgebraic U) :
    IsAlgebraic (T - U) where
  first_swap a b c d := by
    change T b a c d - U b a c d = - (T a b c d - U a b c d)
    rw [hT.first_swap, hU.first_swap]
    ring
  last_swap a b c d := by
    change T a b d c - U a b d c = - (T a b c d - U a b c d)
    rw [hT.last_swap, hU.last_swap]
    ring
  pair_swap a b c d := by
    change T c d a b - U c d a b = T a b c d - U a b c d
    rw [hT.pair_swap, hU.pair_swap]
  bianchi a b c d := by
    change (T a b c d - U a b c d) + (T b c a d - U b c a d) +
      (T c a b d - U c a b d) = 0
    calc
      _ = (T a b c d + T b c a d + T c a b d) -
        (U a b c d + U b c a d + U c a b d) := by ring
      _ = 0 := by rw [hT.bianchi, hU.bianchi, sub_self]

end IsAlgebraic

theorem ricci_sub (T U : Tensor) (b c : Index) :
    ricci (T - U) b c = ricci T b c - ricci U b c := by
  simp only [ricci, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem readPlus_sub (T U : Tensor) (a b c d : SpinIndex) :
    readPlus (T - U) a b c d = readPlus T a b c d - readPlus U a b c d := by
  simp only [readPlus, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem readMinus_sub (T U : Tensor) (a b c d : SpinIndex) :
    readMinus (T - U) a b c d = readMinus T a b c d - readMinus U a b c d := by
  simp only [readMinus, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

def plusRecord (T : Tensor) : Fin 5 → ℂ :=
  ![readPlus T 0 0 0 0, readPlus T 0 0 0 1, readPlus T 0 0 1 1,
    readPlus T 0 1 1 1, readPlus T 1 1 1 1]

def minusRecord (T : Tensor) : Fin 5 → ℂ :=
  ![readMinus T 0 0 0 0, readMinus T 0 0 0 1, readMinus T 0 0 1 1,
    readMinus T 0 1 1 1, readMinus T 1 1 1 1]

theorem plusRecord_sub (T U : Tensor) : plusRecord (T - U) = plusRecord T - plusRecord U := by
  funext k
  fin_cases k <;> simp [plusRecord, readPlus_sub]

theorem minusRecord_sub (T U : Tensor) : minusRecord (T - U) = minusRecord T - minusRecord U := by
  funext k
  fin_cases k <;> simp [minusRecord, readMinus_sub]

theorem plusRecord_weyl (ψplus ψminus : SymmetricFour ℂ) :
    plusRecord (weyl ψplus ψminus) = record ψplus := by
  funext k
  fin_cases k <;> simp [plusRecord, record, readPlus_weyl]

theorem minusRecord_weyl (ψplus ψminus : SymmetricFour ℂ) :
    minusRecord (weyl ψplus ψminus) = record ψminus := by
  funext k
  fin_cases k <;> simp [minusRecord, record, readMinus_weyl]

end ProjectiveTwistorEinsteinGerms.OrderZeroCurvature
