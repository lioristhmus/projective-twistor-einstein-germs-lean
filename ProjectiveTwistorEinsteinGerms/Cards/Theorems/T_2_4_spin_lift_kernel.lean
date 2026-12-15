module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The coordinate action of a full spin pair (manuscript 76–135, 168, check 2.4-D).
For `s = (A, B) ∈ SL(2,ℂ) × SL(2,ℂ)`, `L_s = FullSpinGroup.vectorAction s` acts on the marked
coordinates `x^{AA'}` by `(L_s x)^{AA'} = A^A_C B^{A'}_{C'} x^{CC'}` (`A` on the unprimed index,
`B` on the primed index), with matrix `vectorMatrix s`. Then:
(1) `L_s` preserves `η = ε ⊗ ε`: `vectorMatrix sᵀ η vectorMatrix s = η`;
(2) `L_s = id` exactly when `s = (1, 1)` or `s = (-1, -1)` (`central`);
(3) the one-factor sign `(-1, 1)` acts by `-id`, so it is not in the kernel;
(4) `-1` acts on every spinor by `-1`. -/
def T_2_4_spin_lift_kernel : Prop :=
  (∀ s : FullSpinGroup.Spin,
    (FullSpinGroup.vectorMatrix s).transpose * metric * FullSpinGroup.vectorMatrix s = metric) ∧
  (∀ s : FullSpinGroup.Spin,
    FullSpinGroup.vectorAction s = 1 ↔ s = 1 ∨ s = FullSpinGroup.central) ∧
  (∀ v : Point, FullSpinGroup.vectorAction (FullSpinGroup.minusIdentity, 1) v = -v) ∧
  (∀ κ : FullSpinGroup.Spinor, FullSpinGroup.spinorAction FullSpinGroup.minusIdentity κ = -κ)

end ProjectiveTwistorEinsteinGerms.Cards
