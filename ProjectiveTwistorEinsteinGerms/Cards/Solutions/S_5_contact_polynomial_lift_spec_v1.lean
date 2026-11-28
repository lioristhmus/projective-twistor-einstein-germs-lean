module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_polynomial_lift_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_ray_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_primitive_spec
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

theorem S_5_contact_polynomial_lift_spec_v1.main
    (lower : T_5_poly_pderiv_hom)
    (frame : T_5_weighted_ray_transition)
    (c1FixedPrimitiveSpec : T_c_1_fixed_primitive_spec)     (n : ℕ) (b : P1P1Chart → ℂ × ℂ → D5Poly)
    (i : P1P1Chart) (z : ℂ × ℂ) (hb : b i z ∈ d5Hom n) :
    contactPolynomialLift n b i z ∈ d5Hom (n+1) ∧
      contactPolynomialSymbol n i z (contactPolynomialLift n b i z) = b i z := by
  unfold T_c_1_fixed_primitive_spec at c1FixedPrimitiveSpec
  let k := wNullFrame i z
  let j := wPivot i
  have pivot : k j = 1 := frame.1 i z
  have x : wRayD k (X j) = 1 := by
    change ((∑ l, k l • pderiv l : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) (X j) = _
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply,Finset.sum_eq_single j]
    · simp [pivot]
    · intro l _ h
      simp [pderiv_X_of_ne (Ne.symm h)]
    · simp
  obtain ⟨hdeg,der,_⟩ := c1FixedPrimitiveSpec lower n j k pivot (X j) (b i z)
    (isHomogeneous_X ℂ j) x hb
  refine ⟨hdeg,?_⟩
  change ((n : ℂ)+1)⁻¹ • wRayD k (c1FixedPrimitive n j k (X j) (b i z)) = _
  rw [der,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),one_smul]

theorem S_5_contact_polynomial_lift_spec_v1 (h1 : T_5_poly_pderiv_hom) (h2 : T_5_weighted_ray_transition) (h3 : T_c_1_fixed_primitive_spec) : T_5_contact_polynomial_lift_spec :=
  @S_5_contact_polynomial_lift_spec_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
