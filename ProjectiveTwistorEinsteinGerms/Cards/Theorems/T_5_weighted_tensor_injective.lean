module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Null evaluation on the four bidiscs separates homogeneous symmetric
trace-free polynomial tensors. -/
def T_5_weighted_tensor_injective : Prop :=
  ∀ (R : ℝ) (n : ℕ) (A : D5Tensor), 1 < R → A ∈ d5SymTF n →
    (∀ s, ∀ z ∈ p1p1ChartDomain R, wTensorValue A (wNullFrame s z) = 0) → A = 0

end ProjectiveTwistorEinsteinGerms.Cards
