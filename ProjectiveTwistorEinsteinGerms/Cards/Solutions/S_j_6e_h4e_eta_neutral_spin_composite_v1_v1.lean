module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_eta_neutral_spin_composite_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

theorem S_j_6e_h4e_eta_neutral_spin_composite_v1_v1
    (hSpin : T_8_3_spin_transport_and_lift_v1) :
    T_j_6e_h4e_eta_neutral_spin_composite_v1 := by
  intro Λ g hN ρ E φ ψ x y A B C hNorm hx hxy hA hComp
  obtain ⟨K, hDS, hEq⟩ := hComp
  have hDS0 : IsDoubleShift hN ρ E 0 x x 1 :=
    (hSpin.2.2.2.2.1 Λ hN ρ E x hNorm.1 hNorm.2.1 hx).2.2.2.1
  have hDS' : IsDoubleShift hN ρ E 0 x x K := by
    simpa [hA, hxy, map_one FullSpinGroup.vectorAction] using hDS
  have hK : K = 1 :=
    (hSpin.2.2.2.2.2.1 Λ hN ρ E hNorm.1 hNorm.2.1).1
      0 x _ x K 1 hDS' hDS0 |>.2
  rw [hEq, hK, hA, one_mul, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards

end
