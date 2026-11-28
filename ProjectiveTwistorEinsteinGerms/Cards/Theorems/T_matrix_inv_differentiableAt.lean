module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The inverse of a nondegenerate square matrix (any finite index type) depends differentiably on its entries: if the
entries of a square-matrix-valued map `M` on a complex normed space are complex differentiable
at `x` and `det (M x) ≠ 0`, then every entry of `y ↦ (M y)⁻¹` is complex differentiable at
`x`. -/
def T_matrix_inv_differentiableAt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : Type) [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (x : E),
    (∀ i j, DifferentiableAt ℂ (fun y => M y i j) x) → (M x).det ≠ 0 →
      ∀ i j, DifferentiableAt ℂ (fun y => (M y)⁻¹ i j) x

end ProjectiveTwistorEinsteinGerms.Cards
