module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_unitary_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_rehit_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_unitary_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

theorem S_9_7_selected_finite_vertex_unitary_pullback_v1_v1
    (hPhase : T_9_7_actual_finite_rehit_phase_v1)
    (hQuant : T_9_7_finite_vertex_unitary_pullback_v1)
    (hLegacy : T_5_9_to_launch_forgetful_v1) :
    T_9_7_selected_finite_vertex_unitary_pullback_v1 := by
  intro k P a E F N p L A S Y C D Z c hFR hNF hp hWit hRehit i
  have hData := hPhase P a E F N p L A S Y hFR hNF hp hWit hRehit
  have hExec := (hLegacy.1 P k a E hFR).1
  have hpBase : p ∈ a.base := hNF.1.2.2 hp
  have hC : IsFiniteContactStage C := ((hExec.2.2.2 p hpBase).1 N)
  have hOpen : IsOpen (C.chart i) := by
    rw [← (hC.2.2.1 i).1]
    exact (hC.2.1 i i).1
  exact hQuant N (C.chart i) (Z i) (c i) hOpen
    (fun z hz => by
      obtain ⟨hZ,hZ₀,hc,hc₀,_,_,_⟩ := hData i z hz
      exact ⟨hZ,hc,hZ₀,hc₀⟩)
    (fun q hq hw => by
      obtain ⟨hA,_,_,hForm⟩ := (hData i (f1PhaseToContact q) hw).2.2.2.2.2.2 q hq rfl
      exact ⟨hA,hForm⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
