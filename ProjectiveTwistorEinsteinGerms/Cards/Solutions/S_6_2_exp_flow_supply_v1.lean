module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_exp_flow_supply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_exp_flow_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section ExpFlowSupply

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open scoped Topology

/-- **The raw exponential-flow interface holds.** -/
theorem S_6_2_exp_flow_supply_v1.fnc_expFlowSupply
    (fnc3_expFlow_core : T_6_2_exp_flow_core)
    (C_6_jet_trunc_residue : T_6_jet_trunc_residue) : FNCExpFlowSupply := by
  intro N g χ ψ hol hsym hmark aχ _ init _ radial
  have hval : ∀ a b : Index, g 0 0 a b = FixedTangent.metric a b := by
    intro a b
    have h : g 0 0 a b = residue N (metricOver (JetAlgebra N) a b) := by
      rw [← hmark a b]
      exact (C_6_jet_trunc_residue N (fun ε => g ε 0 a b)).symm
    rw [h]
    exact (residue N).commutes (FixedTangent.metric a b)
  have unit : (g 0 0).det ≠ 0 := by
    rw [show g 0 0 = FixedTangent.metric from Matrix.ext hval]
    intro h0
    have h1 := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact fnc3_expFlow_core g χ hol hsym unit aχ (init.mono fun _ h => ⟨h.1, h.2.2.1⟩) radial

end ExpFlowSupply

theorem S_6_2_exp_flow_supply_v1
    (fnc3_expFlow_core : T_6_2_exp_flow_core)
    (C_6_jet_trunc_residue : T_6_jet_trunc_residue) :
    T_6_2_exp_flow_supply :=
  S_6_2_exp_flow_supply_v1.fnc_expFlowSupply fnc3_expFlow_core C_6_jet_trunc_residue

end ProjectiveTwistorEinsteinGerms.Cards
