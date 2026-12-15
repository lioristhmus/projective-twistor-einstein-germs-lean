module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moving_real_charts_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moved_lorentz_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_lorentz_inverse_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

theorem S_h_4_moving_real_charts_v6_v1
    (sq : T_h_4_moved_lorentz_origin_v6)
    (iv : T_h_4_paired_lorentz_inverse_v6) : T_h_4_moving_real_charts_v6 := by
  intro P pick Can β payload k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F sep
  have dep := payload.2.2.2.2.2.2.2.2.2.2.2.2 F
  refine ⟨(dep.2.1 (dep.1.mpr sep)).2, ?_⟩
  intro K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ ψ γ P_LT ε M sw Ω n A W U₀ h m
  have z := h.1 m
  intro C₁ C₂ Ω₀ r i
  have mu := sq F f₁ K (Ω m) ε (A m) (A (sw m)) z.2.1 z.2.2 i
  have inv := iv F f₁ K (Ω m) ε (A m) (A (sw m)) z.2.1 z.2.2 i
  intro D j O' g s k' k'' Za Zb Λ f σ ψ X Y back
  refine ⟨mu.1, mu.2.1, mu.2.2.1, mu.2.2.2.1, mu.2.2.2.2.1, mu.2.2.2.2.2.1,
    mu.2.2.2.2.2.2.1, inv.2.2, inv.2.1, ?_⟩
  intro a b p v χ χInv J ct cs L M ax w Φ Ψ K H lam gain read std ha hb
  exact mu.2.2.2.2.2.2.2 a b _ X Y back p v χ χInv J ct cs L M
    (Subset.refl _) (Subset.refl _) (Subset.refl _) ha hb inv.2.1

end ProjectiveTwistorEinsteinGerms.Cards

end
