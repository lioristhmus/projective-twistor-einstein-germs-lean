module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_primitive_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_c_1_fixed_primitive_spec_v1.c1DirectionApply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem S_c_1_fixed_primitive_spec_v1.c1DirectionX (k : Index → ℂ) (i : Index) : wRayD k (X i) = C (k i) := by
  rw [S_c_1_fixed_primitive_spec_v1.c1DirectionApply, Finset.sum_eq_single i]
  · simp [C_eq_smul_one]
  · intro j _ hji
    rw [pderiv_X_of_ne (Ne.symm hji), smul_zero]
  · simp

theorem S_c_1_fixed_primitive_spec_v1.c1ReturnConstantOnRay (k : Index → ℂ) (L : D5Poly) (hL : wRayD k L = 1)
    (p : D5Poly) : wRayD k (c1ReturnToSlice k L p) = 0 := by
  have coord (i : Index) : wRayD k (c1ReturnToSlice k L (X i)) = 0 := by
    rw [c1ReturnToSlice, aeval_X, map_sub, Derivation.map_smul, S_c_1_fixed_primitive_spec_v1.c1DirectionX, hL, C_eq_smul_one, sub_self]
  induction p using MvPolynomial.induction_on with
  | C c => rw [c1ReturnToSlice, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp only [map_mul, Derivation.leibniz, coord, hp, smul_zero, add_zero]

theorem S_c_1_fixed_primitive_spec_v1.c1ReturnEvalOnSlice (k : Index → ℂ) (L : D5Poly) (x : Index → ℂ)
    (hx : eval x L = 0) (p : D5Poly) : eval x (c1ReturnToSlice k L p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [c1ReturnToSlice, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, c1ReturnToSlice, aeval_X, map_sub, eval_X]
    simp [MvPolynomial.smul_eval, hx]

theorem S_c_1_fixed_primitive_spec_v1.main (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (n : ℕ) (a : Index) (k : Index → ℂ) (ka : k a = 1)
    (L q : D5Poly) (hL : L ∈ d5Hom 1) (hLk : wRayD k L = 1) (hq : q ∈ d5Hom n) :
    c1FixedPrimitive n a k L q ∈ d5Hom (n + 1) ∧
    wRayD k (c1FixedPrimitive n a k L q) = ((n : ℂ) + 1) • q ∧
    ∀ x : Index → ℂ, eval x L = 0 → eval x (c1FixedPrimitive n a k L q) = 0 := by
  obtain ⟨hdeg, hright⟩ := (twice n a k ka).1 q hq
  let b := wRayD k (wRayI2 a k q)
  have hb : b ∈ d5Hom (n + 1) := by
    dsimp [b]
    rw [S_c_1_fixed_primitive_spec_v1.c1DirectionApply]
    apply Submodule.sum_mem
    intro i _
    exact (d5Hom (n + 1)).smul_mem _ (by simpa [d5PD] using (lower (n+2) i _ hdeg).1)
  have coords (i : Index) : (X i - k i • L) ∈ d5Hom 1 :=
    (d5Hom 1).sub_mem (isHomogeneous_X ℂ i) ((d5Hom 1).smul_mem _ hL)
  have hproj : c1ReturnToSlice k L b ∈ d5Hom (n+1) := by
    have H : b.IsHomogeneous (n+1) := hb
    change ((aeval (fun i => X i - k i • L)) b).IsHomogeneous (n+1)
    simpa using H.aeval (g := fun i => X i - k i • L) coords
  refine ⟨(d5Hom _).smul_mem _ ((d5Hom _).sub_mem hb hproj), ?_, ?_⟩
  · simp only [c1FixedPrimitive, Derivation.map_smul, map_sub, hright, S_c_1_fixed_primitive_spec_v1.c1ReturnConstantOnRay k L hLk,
      sub_zero]
  · intro x hx
    simp [c1FixedPrimitive, MvPolynomial.smul_eval, S_c_1_fixed_primitive_spec_v1.c1ReturnEvalOnSlice k L x hx]

theorem S_c_1_fixed_primitive_spec_v1 (h1 : T_5_double_primitive) : T_c_1_fixed_primitive_spec :=
  @S_c_1_fixed_primitive_spec_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
