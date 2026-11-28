module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_contour_cochain_spec
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_contact_repair_polynomial_first_spec_v1.main
    (contactRepairContourCochain_spec : T_5_contact_repair_contour_cochain_spec)    (m : ℕ) (r R : ℝ) (hr : 1 < r) (hR : r < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (hol : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (closed : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (degree : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom m) :
    let a := contactRepairPolynomialFirst m r D
    (∀ e, IsP1P1Cochain1 r (fun i j z => (a i j z).coeff e)) ∧
    (∀ i j z, a i j z ∈ d5Hom m) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      D i j k z = p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z := by
  unfold T_5_contact_repair_contour_cochain_spec at contactRepairContourCochain_spec
  classical
  intro a
  let B := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have memB (e : Index →₀ ℕ) : e ∈ B ↔ e.degree = m := Set.Finite.mem_toFinset _
  let u (e : Index →₀ ℕ) := contactRepairContourCochain r (fun i j k z => (D i j k z).coeff e)
  have eqc (e : Index →₀ ℕ) (i j z) : (a i j z).coeff e = if e ∈ B then u e i j z else 0 := by
    simp [a,contactRepairPolynomialFirst,B,u,coeff_monomial]
  have solve e := contactRepairContourCochain_spec r R hr hR
    (fun i j k z => (D i j k z).coeff e) (hol e) (closed e)
  refine ⟨?_,?_,?_⟩
  · intro e i j
    by_cases h : e ∈ B
    · simp only [eqc,ite_eq_left h]
      exact (solve e).1 i j
    · simp only [eqc,ite_eq_right h]
      exact differentiableOn_const _
  · intro i j z
    exact (d5Hom m).sum_mem (fun e he => isHomogeneous_monomial _ ((memB e).mp he))
  · intro i j k z hz
    have lower := inv_anti₀ (zero_lt_one.trans hr) hR.le
    have wide : z ∈ p1p1Overlap3 R i j k :=
      ⟨⟨hz.1.1.trans hR,fun h => lower.trans_lt (hz.1.2 h)⟩,
        hz.2.1.trans hR,fun h => lower.trans_lt (hz.2.2 h)⟩
    apply MvPolynomial.ext
    intro e
    by_cases h : e ∈ B
    · simpa [p1p1CechDelta1,p1p1Read,eqc,h,u,coeff_smul] using (solve e).2 i j k z hz
    · have van := (show (D i j k z).IsHomogeneous m from degree i j k z wide).coeff_eq_zero
          (fun he => h ((memB e).mpr he))
      simp [eqc,h,van]

theorem S_5_contact_repair_polynomial_first_spec_v1 (h1 : T_5_contact_repair_contour_cochain_spec) : T_5_contact_repair_polynomial_first_spec :=
  @S_5_contact_repair_polynomial_first_spec_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
