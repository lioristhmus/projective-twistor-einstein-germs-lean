module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_operator_optical_replacement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_operator_contact_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set
open scoped Classical

/-- Replace the canonical finite optical base point and contact factor with the
independent quantities read by the order-zero action on the same trial logs. -/
theorem S_h_5_trial_operator_optical_replacement_v1_v1
    (hContact : T_h_5_trial_operator_contact_v1) :
    T_h_5_trial_operator_optical_replacement_v1 := by
  intro k P a E N p h i j hij z hz
  have htrial := h
  obtain ⟨_, _, _, _, _, h55, _, _, _⟩ := htrial
  have hCan := h55.2.2.2.2.2.1
  have hRaw := hCan.2.2.2.2.2.2.2.1
  have hStage := hCan.2.2.2.2.2.2.2.2.2.1
  have hsame := (hContact h).2 i j hij
  have hφ (ε : ℂ) := (hsame.2 ε).1 hz
  have hc (ε : ℂ) := (hsame.2 ε).2 hz
  refine ⟨?_, ?_⟩
  · intro b
    have hhit := (hStage.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 b
    simp only [hRaw, ft14LightBundleRaw] at hhit
    simp only [hφ]
    exact hhit
  · intro ε
    dsimp only
    rw [hc ε, hφ ε]
    exact ⟨rfl, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
