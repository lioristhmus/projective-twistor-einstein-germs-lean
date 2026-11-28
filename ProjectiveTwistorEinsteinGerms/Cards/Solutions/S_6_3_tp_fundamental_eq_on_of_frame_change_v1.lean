module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_fundamental_eq_on_of_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_potential_constant_frame_change
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology

/-- A constant frame change between two graphs on a preconnected common domain gives the
same optical fundamental matrix there. -/
private theorem tp_fundamental_eqOn_of_frame_change
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change)
    {U V : Set ℂ} {Gw Gc : ℂ → Fin 2 → Fin 2 → ℂ} {Fw Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (A B C D : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : IsOpticalFundamentalOn U (opticalPotential Gw) Fw)
    (hC : IsOpticalFundamentalOn V (opticalPotential Gc) Fc)
    (hconn : IsPreconnected (U ∩ V))
    (hGw : DifferentiableOn ℂ Gw U) (hGc : DifferentiableOn ℂ Gc V)
    (hdw : ∀ u ∈ U ∩ V, IsUnit (matDeriv 1 Gw u).det)
    (hdc : ∀ u ∈ U ∩ V, IsUnit (matDeriv 1 Gc u).det)
    (hM : ∀ u ∈ U ∩ V, IsUnit (A + B * Matrix.of (Gw u)).det)
    (hrel : ∀ u ∈ U ∩ V,
      Matrix.of (Gc u) * (A + B * Matrix.of (Gw u)) = C + D * Matrix.of (Gw u)) :
    EqOn Fw Fc (U ∩ V) := by
  obtain ⟨hUo, hU0, hW1, hWd⟩ := hW
  obtain ⟨hVo, hV0, hC1, hCd⟩ := hC
  have hIo : IsOpen (U ∩ V) := hUo.inter hVo
  have hκ : ∀ u ∈ U ∩ V, opticalPotential Gc u = opticalPotential Gw u := by
    intro u hu
    have hn : U ∩ V ∈ 𝓝 u := hIo.mem_nhds hu
    exact (fc Gw Gc u A B C D (hGw.analyticAt (hUo.mem_nhds hu.1))
      (hGc.analyticAt (hVo.mem_nhds hu.2)) (hdw u hu) (hdc u hu) (hM u hu)
      (Filter.mem_of_superset hn fun v hv => hrel v hv)).2
  have h1 : IsOpticalFundamentalOn (U ∩ V) (opticalPotential Gw) Fw :=
    ⟨hIo, ⟨hU0, hV0⟩, hW1, fun t ht => hWd t ht.1⟩
  have h2 : IsOpticalFundamentalOn (U ∩ V) (opticalPotential Gw) Fc := by
    refine ⟨hIo, ⟨hU0, hV0⟩, hC1, fun t ht j => ⟨(hCd t ht.2 j).1, ?_⟩⟩
    rw [← hκ t ht]
    exact (hCd t ht.2 j).2
  exact uniq (U ∩ V) (opticalPotential Gw) Fw Fc hconn h1 h2

/-- The card `T_6_3_tp_fundamental_eq_on_of_frame_change`. -/
theorem S_6_3_tp_fundamental_eq_on_of_frame_change_v1
    (h1 : T_5_3_optical_fundamental_eq_on_same_potential)
    (h2 : T_5_3_optical_potential_constant_frame_change) :
    T_6_3_tp_fundamental_eq_on_of_frame_change := by
  unfold T_6_3_tp_fundamental_eq_on_of_frame_change
  intro U V Gw Gc Fw Fc A B C D hW hC hconn hGw hGc hdw hdc hM hrel
  exact @tp_fundamental_eqOn_of_frame_change h1 h2 U V Gw Gc Fw Fc A B C D hW hC hconn hGw hGc hdw hdc hM hrel

end ProjectiveTwistorEinsteinGerms.Cards
