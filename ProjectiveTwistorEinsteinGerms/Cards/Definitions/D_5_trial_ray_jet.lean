module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

/-- The point reached after source time u on a flat residue ray. -/
def wHitPoint (x k : Index → ℂ) (u : ℂ) : Index → ℂ := fun i => x i + u * k i

/-- Cauchy value and normalized slope of the same polynomial at the same point. -/
def wPolyJet (p : D5Poly) (k x : Index → ℂ) : Fin 2 → ℂ :=
  ![eval x p,eval x (wRayD k p)]

/-- The residual polynomial primitive dictated by the weight m=n+2 resolution. -/
def wTrialPrimitive (A : D5Tensor) (s : P1P1Chart) (z : ℂ × ℂ) : D5Poly :=
  wRayI2 (wPivot s) (wNullFrame s z) (wTensorValue A (wNullFrame s z))

/-- Cauchy state of the comparison scalar 1−εp. The unit uses its exact
inverse 1+εp for a square-zero parameter. -/
def wTrialState {B : Type} [CommRing B] [Algebra ℂ B] (ε : B) (hε : ε*ε=0)
    (p : D5Poly) (k x : Index → ℂ) : P57State B := by
  let a := algebraMap ℂ B (eval x p) * ε
  have sq : a*a=0 := by
    dsimp [a]
    rw [mul_mul_mul_comm,hε,mul_zero]
  exact ⟨⟨1-a,1+a,by linear_combination -sq,by linear_combination -sq⟩,
    -(algebraMap ℂ B (eval x (wRayD k p)) * ε)⟩

end ProjectiveTwistorEinsteinGerms.Cards
