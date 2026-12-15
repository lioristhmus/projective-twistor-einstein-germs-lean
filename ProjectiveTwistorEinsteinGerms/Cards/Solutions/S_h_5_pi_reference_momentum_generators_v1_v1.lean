module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum01_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum2_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_h_5_pi_reference_momentum_generators_v1_v1
    (first : T_h_5_pi_reference_momentum01_v1)
    (last : T_h_5_pi_reference_momentum2_v1) :
    T_h_5_pi_reference_momentum_generators_v1 := by
  intro U m P i
  refine Fin.lastCases (motive := fun i =>
    f1ZIsFormalAnalytic m U P →
      f1ZEqOn {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U}
        (h5PiRefOp (m+1) (f1ZProd m 1 P (f1ZCoordP i)))
        (f1ZProd m 1 (h5PiRefOp m P) (h5PiRefOp 1 (f1ZCoordP i))))
    (last U m P) (fun j h => first U m P j (fun r => (h.2.2.2 r).1)) i

end ProjectiveTwistorEinsteinGerms.Cards
end
