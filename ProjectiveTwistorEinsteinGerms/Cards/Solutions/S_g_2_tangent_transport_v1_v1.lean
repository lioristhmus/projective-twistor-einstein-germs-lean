module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2a_leading_and_conj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2d_jets_and_witness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1

/-!
# Proof of Appendix G.2 Tangent Transport (`S_g_2_tangent_transport_v1_v1`)

Stage-1 assembly proof of `T_g_2_tangent_transport_v1` (Lemma G.2, Paper v1.1, L4322–4371) from
its Stage-1 sub-theorems `T_g_2a`, `T_g_2c`, and `T_g_2d`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Constructive Stage-1 assembly proof of `T_g_2_tangent_transport_v1` (Lemma G.2). -/
theorem S_g_2_tangent_transport_v1_v1
    (hG2a : T_g_2a_leading_and_conj_v1)
    (hG2c : T_g_2c_evol_properties_v1)
    (hG2d : T_g_2d_jets_and_witness_v1) :
    T_g_2_tangent_transport_v1 :=
  ⟨hG2a.1, hG2a.2, hG2c, hG2d.1, hG2d.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
