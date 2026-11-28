module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The determinant of a matrix with entries differentiable at `x` is differentiable at `x`
(Leibniz formula). -/
theorem S_matrix_inv_differentiableAt_v1.det (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (n : Type) [Fintype n] [DecidableEq n] (N : E → Matrix n n ℂ) (x : E)
    (hN : ∀ i j, DifferentiableAt ℂ (fun y => N y i j) x) :
    DifferentiableAt ℂ (fun y => (N y).det) x := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum (fun σ _ => ?_)
  exact (HasFDerivAt.finsetProd (u := Finset.univ)
    (fun i _ => (hN (σ i) i).hasFDerivAt)).differentiableAt.const_mul _

/-- `(M y)⁻¹ i j = det(M y)⁻¹ · det(M y with row j replaced by e_i)` (adjugate formula). -/
theorem S_matrix_inv_differentiableAt_v1 : T_matrix_inv_differentiableAt := by
  intro E _ _ n _ _ M x hM hdet i j
  have hd : DifferentiableAt ℂ (fun y => (M y).det) x :=
    S_matrix_inv_differentiableAt_v1.det E n M x hM
  have hu : ∀ k l, DifferentiableAt ℂ (fun y => ((M y).updateRow j (Pi.single i 1)) k l) x := by
    intro k l
    by_cases h : k = j
    · subst h
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne h]
      exact hM k l
  have ha : DifferentiableAt ℂ (fun y => ((M y).updateRow j (Pi.single i 1)).det) x :=
    S_matrix_inv_differentiableAt_v1.det E n _ x hu
  have e : (fun y => (M y)⁻¹ i j) =
      fun y => ((M y).det)⁻¹ * ((M y).updateRow j (Pi.single i 1)).det := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
  rw [e]
  exact (hd.fun_inv hdet).fun_mul ha

end ProjectiveTwistorEinsteinGerms.Cards
