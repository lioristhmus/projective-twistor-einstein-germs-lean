module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_weyl_gevrey_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_ops_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_5_negative_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1

/-!
# Proof of Theorem F.4 and Lemma F.5 (`S_f_4_analytic_transport_and_unit_v1_v1`)

Thin Stage-1 assembly of `T_f_4_analytic_transport_and_unit_v1` from the five Stage-1 helper cards
`T_f_4_weyl_gevrey_bounds_v1`, `T_f_4_transport_ops_v1`, `T_f_4_transport_inv_v1`,
`T_f_5_negative_unit_v1`, and `T_f_6_tube_transport_v1` (Clause 8 fixed-endpoint sheaf-map export).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Main proof of `T_f_4_analytic_transport_and_unit_v1` (Theorem F.4 and Lemma F.5). -/
theorem S_f_4_analytic_transport_and_unit_v1_v1
    (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hOps : T_f_4_transport_ops_v1)
    (hInv : T_f_4_transport_inv_v1)
    (hF5 : T_f_5_negative_unit_v1)
    (hTT : T_f_6_tube_transport_v1) :
    T_f_4_analytic_transport_and_unit_v1 :=
  ⟨hBds.1, hBds.2.1, hBds.2.2.1, hBds.2.2.2.1, hBds.2.2.2.2.1,
   fun E _ _ _ D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH =>
     let ho := hOps E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH
     let hi := hInv.1 E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH
     ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2,
      hi.1, hi.2.1, hi.2.2⟩,
   hInv.2, hF5, hTT.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
