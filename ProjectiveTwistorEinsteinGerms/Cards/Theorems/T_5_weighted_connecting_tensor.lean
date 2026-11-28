module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For any actual scalar lift of a kernel-valued cocycle, its chartwise
second derivatives agree as a single O(2,2)-valued global tensor. -/
def T_5_weighted_connecting_tensor : Prop :=
  ∀ (R : ℝ) (n : ℕ) (r : WChart1) (u : WChart0), 1 < R →
    WKernelZ1 R (n+2) r → WScalar0 R (n+2) u → WLifts R u r →
    ∃ A ∈ d5SymTF n, WConnects R (n+2) r A u

end ProjectiveTwistorEinsteinGerms.Cards
