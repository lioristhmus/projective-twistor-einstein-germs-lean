module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_kernel_repair_from_defect
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_first_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_polynomial_second_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_repair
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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_contact_kernel_repair_from_defect_v1.main
    (contactRepairPolynomialFirst_spec : T_5_contact_repair_polynomial_first_spec)
    (contactRepairPolynomialSecond_spec : T_5_contact_repair_polynomial_second_spec)
    (contactPolynomialRepair : T_5_contact_polynomial_repair)    (n : ℕ) (r s R : ℝ) (hr : 1 < r) (hrs : r < s) (hsR : s < R)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (coeffHol : ∀ e, IsP1P1Cochain2 R (fun i j k z => (D i j k z).coeff e))
    (closed : ∀ e, IsP1P1Cocycle2 1 1 R (fun i j k z => (D i j k z).coeff e))
    (degree : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → D i j k z ∈ d5Hom (n+1))
    (rayKernel : ∀ i j k z, z ∈ p1p1Overlap3 R i j k → wRayD (wNullFrame i z) (D i j k z) = 0) :
    let a := contactRepairPolynomialFirst (n+1) s D
    let b := contactRepairPolynomialSecond n s r a
    let u := contactPolynomialLift n b
    let S := fun i j z => a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z)
    (∀ i j z, z ∈ p1p1Overlap r i j →
      S i j z ∈ d5Hom (n+1) ∧ contactPolynomialSymbol n i z (S i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 r i j k →
      p1p1Mult 1 1 i j z • S j k (p1p1Coord i j z) - S i k z + S i j z = D i j k z := by
  unfold T_5_contact_repair_polynomial_first_spec at contactRepairPolynomialFirst_spec
  unfold T_5_contact_repair_polynomial_second_spec at contactRepairPolynomialSecond_spec
  unfold T_5_contact_polynomial_repair at contactPolynomialRepair
  intro a b u S
  have wider {v w : ℝ} (vp : 0 < v) (vw : v < w) {i j k z}
      (hz : z ∈ p1p1Overlap3 v i j k) : z ∈ p1p1Overlap3 w i j k :=
    ⟨⟨hz.1.1.trans vw,fun h => (inv_anti₀ vp vw.le).trans_lt (hz.1.2 h)⟩,
      hz.2.1.trans vw,fun h => (inv_anti₀ vp vw.le).trans_lt (hz.2.2 h)⟩
  obtain ⟨ha,da,first⟩ := contactRepairPolynomialFirst_spec (n+1) s R
    (hr.trans hrs) hsR D coeffHol closed degree
  obtain ⟨hb,second⟩ := contactRepairPolynomialSecond_spec n s r hr hrs a
    ha (fun i j z _ => da i j z) (fun i j k z hz => by
      rw [← first i j k z hz]
      exact rayKernel i j k z (wider (zero_lt_one.trans (hr.trans hrs)) hsR hz))
  exact contactPolynomialRepair n r hr a b D (fun i j z _ => da i j z) hb.2
    (fun i j k z hz => (first i j k z (wider (zero_lt_one.trans hr) hrs hz)).symm) second

theorem S_5_contact_kernel_repair_from_defect_v1 (h1 : T_5_contact_repair_polynomial_first_spec) (h2 : T_5_contact_repair_polynomial_second_spec) (h3 : T_5_contact_polynomial_repair) : T_5_contact_kernel_repair_from_defect :=
  @S_5_contact_kernel_repair_from_defect_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
