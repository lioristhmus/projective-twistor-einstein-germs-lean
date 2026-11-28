module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel_fwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_3_radial_vacuum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_kernel_fwd_v1 (hRV : T_c_3_radial_vacuum) : T_5_symbol_kernel_fwd := by
  intro m _ U
  obtain ⟨-, hRic, htr⟩ := hRV (m - 2) U
  have hTF : d5TF (d5RadialMetric (m - 2) U) = d5RadialMetric (m - 2) U := by
    show d5RadialMetric (m - 2) U -
      (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5RadialMetric (m - 2) U)) = _
    rw [htr, map_zero, smul_zero, sub_zero]
  have hS : d5Schouten (d5RadialMetric (m - 2) U) = 0 := by
    rw [show d5Schouten = (1 / 2 : ℂ) • (d5LinRicci - (1 / 6 : ℂ) •
      (d5EtaMul ∘ₗ d5Trace ∘ₗ d5LinRicci)) from rfl]
    simp [hRic]
  have hSTF : d5SchoutenTF (d5RadialMetric (m - 2) U) = 0 := by
    rw [show d5SchoutenTF = d5TF ∘ₗ d5Schouten from rfl, LinearMap.comp_apply, hS, map_zero]
  rw [hTF, hSTF]
  exact Submodule.mem_map.mpr ⟨0, Submodule.zero_mem _, map_zero _⟩

end ProjectiveTwistorEinsteinGerms.Cards
