module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue_speed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_2_sky_glue_v1 (hG : T_4_2_sky_glue_speed) : T_4_2_sky_glue := by
  unfold T_4_2_sky_glue
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x c c' z z' hx hz1 hz2 hz1' hz2' hs
  exact (hG g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x c c' z z' hx hz1 hz2 hz1' hz2' hs).1

end ProjectiveTwistorEinsteinGerms.Cards
