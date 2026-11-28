module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_nondeg
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hilbert_contact_core_v1 (hFH : T_4_2_hilbert_form_holo) (hND : T_4_2_hilbert_nondeg)
    (hS : T_4_2_hit_speed) (hTR : T_4_2_hilbert_transition) : T_4_2_hilbert_contact_core := by
  unfold T_4_2_hilbert_contact_core
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hFH' := hFH
  unfold T_4_2_hilbert_form_holo at hFH'
  obtain ⟨heval, hdiff⟩ := hFH' g F γ ρ₀ R K T r ι e hD hrR
  have hND' := hND
  unfold T_4_2_hilbert_nondeg at hND'
  have hnd := hND' g F γ ρ₀ R K T r ι e hD hrR
  have hS' := hS
  unfold T_4_2_hit_speed at hS'
  obtain ⟨hS1, hS2, hS3⟩ := hS' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hTR' := hTR
  unfold T_4_2_hilbert_transition at hTR'
  have htr := hTR' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  unfold IsHoloContact IsHoloLineBundle
  refine ⟨⟨⟨fun i j => (htr i j).1, ?_, ?_⟩, hdiff, fun i w hw => (hnd i w hw).1,
    fun i w hw => (hnd i w hw).2, fun i j w hw v => (htr i j).2 w hw v⟩, heval, ?_⟩
  · intro i w hw
    show (hitSpeed F γ Tm e φ i i w)⁻¹ = 1
    rw [hS2 i w hw, inv_one]
  · intro i j l w hw hw1
    show (hitSpeed F γ Tm e φ j l (φ i j w))⁻¹ * (hitSpeed F γ Tm e φ i j w)⁻¹ =
      (hitSpeed F γ Tm e φ i l w)⁻¹
    rw [hS3 i j l w hw hw1, mul_inv, mul_comm]
  · intro i j w hw
    obtain ⟨-, τ, hhit⟩ := hS1 i j w hw
    refine ⟨τ, ?_⟩
    show canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
      ((hitSpeed F γ Tm e φ i j w)⁻¹)⁻¹ τ
    rw [inv_inv]
    exact hhit

end ProjectiveTwistorEinsteinGerms.Cards
