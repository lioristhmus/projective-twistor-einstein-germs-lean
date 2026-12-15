module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_canonical_subunit_hit_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_4_3_canonical_subunit_hit_transport_v1 (hr : T_4_2_flow_reparam) :
    T_4_3_canonical_subunit_hit_transport := by
  intro g F γ ρ R K Tm hg hγ hstay x k c d w v b s τ σ hx hk hw hv hb hmargin ha ha'
  let t := b * (σ - τ)
  have ht : ‖t‖ < Tm := calc
    ‖t‖ = ‖b‖ * ‖σ - τ‖ := norm_mul _ _
    _ ≤ ‖b‖ * (Tm + ‖τ‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add ha'.1.le (le_refl ‖τ‖))) (norm_nonneg b)
    _ < Tm := hmargin
  have hclock : τ + b⁻¹ * t = σ := by
    rw [show t = b * (σ - τ) from rfl, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    ring
  have restart := hr g γ ρ R K Tm hg hγ hstay x k τ b⁻¹ hx hk ha.1
    (by rw [ha.2.1]; exact hw)
    (by rw [ha.2.2, smul_smul, inv_mul_cancel₀ hb, one_smul]; exact hv)
    t ht (by rw [hclock]; exact ha'.1)
  rw [hclock, ha.2.1, ha.2.2, smul_smul, inv_mul_cancel₀ hb, one_smul] at restart
  refine ⟨ht, restart.1.trans ha'.2.1, ?_⟩
  rw [restart.2, ha'.2.2, smul_smul]

end ProjectiveTwistorEinsteinGerms.Cards
