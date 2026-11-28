module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The direction-dependent double primitives of a global polynomial
tensor are jointly holomorphic in the two coordinates of every chart,
coefficient by coefficient in the four flat variables. -/
def T_5_weighted_primitive_holomorphic : Prop :=
  ∀ (A : D5Tensor) (s : P1P1Chart) (e : FixedTangent.Index →₀ ℕ),
    Differentiable ℂ (fun z : ℂ × ℂ =>
      (wRayI2 (wPivot s) (wNullFrame s z) (wTensorValue A (wNullFrame s z))).coeff e)

end ProjectiveTwistorEinsteinGerms.Cards
