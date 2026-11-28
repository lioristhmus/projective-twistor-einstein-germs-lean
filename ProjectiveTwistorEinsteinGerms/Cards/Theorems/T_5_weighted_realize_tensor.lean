module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The inverse connecting construction sends A to the positive Čech
difference of the specified normalized local double primitives on the same cover. -/
def T_5_weighted_realize_tensor : Prop :=
  ∀ (R : ℝ) (n : ℕ) (A : D5Tensor), 1 < R → A ∈ d5SymTF n →
    let u : WChart0 := fun s z =>
      wRayI2 (wPivot s) (wNullFrame s z) (wTensorValue A (wNullFrame s z))
    WKernelZ1 R (n+2) (wDelta u) ∧ WConnects R (n+2) (wDelta u) A u

end ProjectiveTwistorEinsteinGerms.Cards
