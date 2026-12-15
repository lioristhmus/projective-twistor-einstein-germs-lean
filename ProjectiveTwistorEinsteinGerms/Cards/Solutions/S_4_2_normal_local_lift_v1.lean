module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_normal_local_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Adjugate
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology Matrix

theorem S_4_2_normal_local_lift_v1 (inverse : T_matrix_inv_differentiableAt) :
    T_4_2_normal_local_lift := by
  classical
  intro E V _ _ _ _ n L x sur near
  choose w hw using fun j : Fin n => sur (Pi.single j 1)
  let M (y : E) : Matrix (Fin n) (Fin n) ℂ := fun i j => L y (w j) i
  have Mx : M x = 1 := by
    ext i j
    change L x (w j) i = _
    rw [hw]
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have dM (y) (hd : ∀ v i, DifferentiableAt ℂ (fun z => L z v i) y) :
      ∀ i j, DifferentiableAt ℂ (fun z => M z i j) y := fun i j => hd (w j) i
  have hd : DifferentiableAt ℂ (fun y => (M y).det) x := by
    simp only [Matrix.det_apply']
    refine DifferentiableAt.fun_sum (fun σ _ => ?_)
    exact (HasFDerivAt.finsetProd (u := Finset.univ)
      (fun i _ => (dM x near.self_of_nhds (σ i) i).hasFDerivAt)).differentiableAt.const_mul _
  have nz : (M x).det ≠ 0 := by rw [Mx, Matrix.det_one]; exact one_ne_zero
  let lift (y : E) (u : Fin n → ℂ) := ∑ j, ((M y)⁻¹.mulVec u j) • w j
  refine ⟨lift,?_⟩
  filter_upwards [near, hd.continuousAt.eventually_ne nz] with y d hy
  constructor
  · intro u
    ext i
    change L y (∑ j, ((M y)⁻¹.mulVec u j) • w j) i = u i
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have H : (M y).mulVec ((M y)⁻¹.mulVec u) = u := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),Matrix.one_mulVec]
    simpa only [Matrix.mulVec,dotProduct,M,mul_comm] using congrFun H i
  · intro f df
    apply DifferentiableAt.fun_sum
    intro j _
    apply DifferentiableAt.smul _ (differentiableAt_const _)
    change DifferentiableAt ℂ (fun a => ∑ k, (M a)⁻¹ j k * f a k) y
    apply DifferentiableAt.fun_sum
    intro k _
    exact (inverse _ _ M y (dM y d) hy j k).mul ((differentiableAt_pi.mp df) k)
end ProjectiveTwistorEinsteinGerms.Cards
