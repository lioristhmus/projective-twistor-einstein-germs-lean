module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_contact_chart_primitive_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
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
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set MeasureTheory
open scoped Interval

theorem S_c_1_contact_chart_primitive_integral_v1.main
    (lower : T_5_poly_pderiv_hom)
    (ray : T_5_trial_ray_derivative)
    (c1FixedPrimitiveSpec : T_c_1_fixed_primitive_spec)     (n : ℕ) (a : Index) (k x : (Index → ℂ)) (ka : k a = 1)
    (q : D5Poly) (hq : q ∈ d5Hom n) :
    eval x (c1FixedPrimitive n a k (X a) q) = ((n:ℂ)+1) * x a *
      ∫ t : ℝ in 0..1, eval (wHitPoint x k (((t:ℂ)-1)*x a)) q := by
  unfold T_c_1_fixed_primitive_spec at c1FixedPrimitiveSpec
  let P := c1FixedPrimitive n a k (X a) q
  let u := fun s : ℂ => (s-1)*x a
  let Y := fun s : ℂ => wHitPoint x k (u s)
  let c := ((n:ℂ)+1)*x a
  have dl : wRayD k (X a) = 1 := by
    change ((∑ l, k l • pderiv l : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) (X a) = _
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply,Finset.sum_eq_single a]
    · simp [ka]
    · intro j _ hj; simp [pderiv_X_of_ne (Ne.symm hj)]
    · simp
  obtain ⟨_,der,slice⟩ := c1FixedPrimitiveSpec lower n a k ka (X a) q (isHomogeneous_X ℂ a) dl hq
  have du (s : ℂ) : HasDerivAt u (x a) s := by
    simpa only [u,id_eq,one_mul] using ((hasDerivAt_id s).sub_const 1).mul_const (x a)
  have along (s : ℂ) : HasDerivAt (fun z => eval (Y z) P) (c * eval (Y s) q) s := by
    have chain := (ray P k x (u s)).comp s (du s)
    change HasDerivAt (fun z => eval (Y z) P) (eval (Y s) (wRayD k P) * x a) s at chain
    change wRayD k P = _ at der
    rw [der,MvPolynomial.smul_eval] at chain
    convert chain using 1
    dsimp only [c]
    ring
  have cont : Continuous (fun t : ℝ => c * eval (Y (t:ℂ)) q) := by
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((ray q k x (u t)).comp (t:ℂ) (du t)).comp_ofReal.continuousAt
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => (along (t:ℂ)).comp_ofReal) (cont.intervalIntegrable 0 1)
  have y1 : Y 1 = x := by funext j; simp [Y,u,wHitPoint]
  have y0 : eval (Y 0) (X a) = 0 := by simp [Y,u,wHitPoint,ka]
  rw [Complex.ofReal_one,Complex.ofReal_zero,y1,slice _ y0,sub_zero,intervalIntegral.integral_const_mul] at ft
  exact ft.symm

theorem S_c_1_contact_chart_primitive_integral_v1 (h1 : T_5_poly_pderiv_hom) (h2 : T_5_trial_ray_derivative) (h3 : T_c_1_fixed_primitive_spec) : T_c_1_contact_chart_primitive_integral :=
  @S_c_1_contact_chart_primitive_integral_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
