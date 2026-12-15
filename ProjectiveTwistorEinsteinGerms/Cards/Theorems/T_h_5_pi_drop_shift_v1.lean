module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_drop_shift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Upper-order reindexing commutes with the actual right product and
with the fixed π reference, including each of the inserted zero drops. -/
def T_h_5_pi_drop_shift_v1 : Prop :=
  (∀ b P Q, f1DropProd P (h5DropShift b Q) = h5DropShift b (f1DropProd P Q)) ∧
  (∀ (n : ℤ) (b : ℕ) Q, h5PiRefDrop (n+(b : ℤ)) (h5DropShift b Q) = h5DropShift b (h5PiRefDrop n Q)) ∧
  (∀ U (n : ℤ) (b : ℕ) Q, h5PiCovariantRight U n Q → h5PiCovariantRight U (n+(b : ℤ)) (h5DropShift b Q)) ∧
  (∀ U n, h5PiCovariantRight U n 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
