module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_repair
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta_delta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_lift_spec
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

theorem S_5_contact_polynomial_repair_v1.main
    (ov : T_5_weighted_overlap)
    (dd : T_p1p1_cech_delta_delta)
    (contactPolynomialLift_spec : T_5_contact_polynomial_lift_spec)
    (contactPolynomialSymbol_read : T_5_contact_polynomial_symbol_read)    (n : ℕ) (R : ℝ) (hR : 1 < R)
    (a : P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) (b : P1P1Chart → ℂ × ℂ → D5Poly)
    (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly)
    (ha : ∀ i j z, z ∈ p1p1Overlap R i j → a i j z ∈ d5Hom (n+1))
    (hb : ∀ i z, z ∈ p1p1ChartDomain R → b i z ∈ d5Hom n)
    (first : ∀ i j k z, z ∈ p1p1Overlap3 R i j k →
      p1p1Mult 1 1 i j z • a j k (p1p1Coord i j z) - a i k z + a i j z = c i j k z)
    (second : ∀ i j z, z ∈ p1p1Overlap R i j →
      contactPolynomialSymbol n i z (a i j z) = p1p1Mult 2 2 i j z • b j (p1p1Coord i j z) - b i z) :
    let u := contactPolynomialLift n b
    let S := fun i j z => a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z)
    (∀ i j z, z ∈ p1p1Overlap R i j →
      S i j z ∈ d5Hom (n+1) ∧ contactPolynomialSymbol n i z (S i j z) = 0) ∧
    ∀ i j k z, z ∈ p1p1Overlap3 R i j k →
      p1p1Mult 1 1 i j z • S j k (p1p1Coord i j z) - S i k z + S i j z = c i j k z := by
  unfold T_5_contact_polynomial_lift_spec at contactPolynomialLift_spec
  unfold T_5_contact_polynomial_symbol_read at contactPolynomialSymbol_read
  intro u S
  constructor
  · intro i j z h
    obtain ⟨zi,zj,hx,hy,_⟩ := ov R i j z hR h
    obtain ⟨di,ri⟩ := contactPolynomialLift_spec n b i z (hb i z zi)
    obtain ⟨dj,rj⟩ := contactPolynomialLift_spec n b j _ (hb j _ zj)
    refine ⟨(d5Hom _).sub_mem (ha i j z h) ((d5Hom _).sub_mem ((d5Hom _).smul_mem _ dj) di),?_⟩
    have sub (v w : D5Poly) : contactPolynomialSymbol n i z (v-w) =
        contactPolynomialSymbol n i z v - contactPolynomialSymbol n i z w := by
      simp only [contactPolynomialSymbol,map_sub,smul_sub]
    change contactPolynomialSymbol n i z (a i j z - (_ • contactPolynomialLift n b j _ - contactPolynomialLift n b i z)) = 0
    rw [sub,sub,contactPolynomialSymbol_read n i j z hx hy,rj,ri,second i j z h,sub_self]
  · intro i j k z hz
    rw [← first i j k z hz]
    apply MvPolynomial.ext
    intro e
    have eq := dd 1 1 R (fun l w => (u l w).coeff e) i j k z hz
    simp only [p1p1CechDelta1,p1p1CechDelta0,p1p1Read] at eq
    have subCoeff (p q : D5Poly) : (p-q).coeff e = p.coeff e - q.coeff e := Finsupp.sub_apply _ _ _
    have addCoeff (p q : D5Poly) : (p+q).coeff e = p.coeff e + q.coeff e := rfl
    simp only [S,addCoeff,subCoeff,coeff_smul,smul_eq_mul]
    linear_combination -eq

theorem S_5_contact_polynomial_repair_v1 (h1 : T_5_weighted_overlap) (h2 : T_p1p1_cech_delta_delta) (h3 : T_5_contact_polynomial_lift_spec) (h4 : T_5_contact_polynomial_symbol_read) : T_5_contact_polynomial_repair :=
  @S_5_contact_polynomial_repair_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
