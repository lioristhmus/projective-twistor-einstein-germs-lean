module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_buffered_hit_rescale
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_4_3_buffered_hit_rescale_v1 (hre : T_4_2_flow_reparam) : T_4_3_buffered_hit_rescale := by
  intro g F γ ρ R K Tm hg hflow hstay x k c w b τ a hx hk hak ha hhit
  have hane : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha)
  have htime : ‖τ/a‖ < Tm := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) ha).trans_lt hhit.1
  have h0 : ‖(0 : ℂ)‖ < Tm := by simpa only [norm_zero] using (norm_nonneg τ).trans_lt hhit.1
  obtain ⟨hx₀,hv₀,_⟩ := hflow.2 x k hx hk
  have hc : (0 : ℂ) + a * (τ/a) = τ := by rw [zero_add]; field_simp [hane]
  have h := hre g γ ρ R K Tm hg hflow hstay x k 0 a hx hk h0 (by rw [hx₀]; exact hx)
    (by rw [hv₀]; exact hak) (τ/a) htime (by rw [hc]; exact hhit.1)
  rw [hx₀,hv₀,hc] at h
  refine ⟨htime,h.1.trans hhit.2.1,?_⟩
  rw [h.2,hhit.2.2,smul_smul]

end ProjectiveTwistorEinsteinGerms.Cards
