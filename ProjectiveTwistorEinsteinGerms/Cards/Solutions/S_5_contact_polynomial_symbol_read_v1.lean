module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_symbol_read
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_contact_polynomial_symbol_read_v1.spinFrameChange (s t : Bool) (z : ℂ) (h : s ≠ t → z ≠ 0) (i : Fin 2) :
    wSpin s z i = p1FactorMult 1 s t z * wSpin t (p1FactorCoord s t z) i := by
  cases s <;> cases t <;> by_cases hi : i = 0 <;>
    simp_all [wSpin, p1FactorMult, p1FactorCoord]

theorem S_5_contact_polynomial_symbol_read_v1.main (n : ℕ) (i j : P1P1Chart) (z : ℂ × ℂ)
    (hx : i.1 ≠ j.1 → z.1 ≠ 0) (hy : i.2 ≠ j.2 → z.2 ≠ 0) (f : D5Poly) :
    contactPolynomialSymbol n i z (p1p1Mult 1 1 i j z • f) =
      p1p1Mult 2 2 i j z • contactPolynomialSymbol n j (p1p1Coord i j z) f := by
  have hk : wNullFrame i z = p1p1Mult 1 1 i j z • wNullFrame j (p1p1Coord i j z) := by
    funext l
    change wSpin i.1 z.1 l.1 * wSpin i.2 z.2 l.2 = _
    rw [spinFrameChange i.1 j.1 z.1 hx l.1, spinFrameChange i.2 j.2 z.2 hy l.2]
    dsimp [p1p1Mult,p1p1Coord,wNullFrame]
    ring
  have scale (t : ℂ) (k : Index → ℂ) : wRayD (t • k) = t • wRayD k := by
    simp [wRayD,Finset.smul_sum,smul_smul]
  have hm : p1p1Mult 1 1 i j z * p1p1Mult 1 1 i j z = p1p1Mult 2 2 i j z := by
    unfold p1p1Mult p1FactorMult
    split <;> split <;> simp <;> ring
  simp only [contactPolynomialSymbol,hk,scale,Derivation.smul_apply,Derivation.map_smul,smul_smul,hm]
  rw [mul_comm]

theorem S_5_contact_polynomial_symbol_read_v1 : T_5_contact_polynomial_symbol_read :=
  @S_5_contact_polynomial_symbol_read_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
