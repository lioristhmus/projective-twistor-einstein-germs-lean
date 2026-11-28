module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_read_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta_delta

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_cech_delta_delta_v1 (hrc : T_p1p1_cech_read_comp) :
    T_p1p1_cech_delta_delta := by
  intro a b R f σ τ υ p hp
  have hc : p1p1Read a b σ τ (p1p1Read a b τ υ (f υ)) p = p1p1Read a b σ υ (f υ) p :=
    hrc a b R σ τ υ (f υ) p hp
  have hlin : p1p1Read a b σ τ (p1p1CechDelta0 a b f τ υ) p =
      p1p1Read a b σ τ (p1p1Read a b τ υ (f υ)) p - p1p1Read a b σ τ (f τ) p := by
    simp only [p1p1Read, p1p1CechDelta0]
    ring
  show p1p1Read a b σ τ (p1p1CechDelta0 a b f τ υ) p - p1p1CechDelta0 a b f σ υ p +
      p1p1CechDelta0 a b f σ τ p = 0
  rw [hlin, hc]
  simp only [p1p1CechDelta0]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
