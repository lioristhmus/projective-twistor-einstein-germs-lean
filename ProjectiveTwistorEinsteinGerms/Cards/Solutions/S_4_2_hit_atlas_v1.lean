module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_hit_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hit_atlas_v1 (hHD : T_4_2_geodesic_hit_data) (hU : T_4_2_hit_unique)
    (hCore : T_4_2_hit_atlas_core) : T_4_2_hit_atlas := by
  unfold T_4_2_hit_atlas
  intro Λ g hg
  have hHD' := hHD
  unfold T_4_2_geodesic_hit_data at hHD'
  obtain ⟨F, γ, ρ₀, R, K, T, hR, hRT, hRρ, hK, h2, hrt, hγa, hFc, hvel, hτ, hhw⟩ :=
    hHD' Λ g hg
  obtain ⟨hFR, hflowR, hKd, hρ⟩ := hrt R T hR le_rfl le_rfl
  have hτ' := hτ
  obtain ⟨τf, hτf⟩ := hτ'
  have hD : IsHitFlowData g F γ ρ₀ R K T :=
    ⟨hR, hRT, hRρ, hK, h2, hFR, hflowR, hKd, hρ, hγa, hFc, hvel,
      fun p x k hx hk hp => ((hτf p).2 x k hx hk hp).1⟩
  refine ⟨F, γ, ρ₀, R, K, T, hR, hRT, hRρ, hK, h2, hrt, hγa, hFc, hvel, hτ, hhw, hD, ?_⟩
  intro r Tm hr hrR h3r hTm ι e
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  have hCore' := hCore
  unfold T_4_2_hit_atlas_core at hCore'
  refine ⟨?_, fun φ hφ => hCore' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ⟩
  intro i j w hw
  have hw' := hw
  obtain ⟨hwU, w', hw'U, s, τ, hhit⟩ := hw'
  have hex : ∃ v : Fin 5 → ℂ, v ∈ canonChart r (e j) ∧ ∃ s τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) v s τ :=
    ⟨w', hw'U, s, τ, hhit⟩
  have hspec : hitTransition F γ Tm r e i j w ∈ canonChart r (e j) ∧ ∃ s τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j)
        (hitTransition F γ Tm r e i j w) s τ :=
    Classical.epsilon_spec hex
  obtain ⟨hmem, s₀, τ₀, hhit₀⟩ := hspec
  refine ⟨hmem, s₀, τ₀, hhit₀, fun w'' s'' τ'' hw'' hhit'' => ?_⟩
  obtain ⟨h1, -, h3⟩ := hU' g F γ ρ₀ R K T r Tm hD hrR (le_trans hTm le_rfl) (e i) (e j) w w''
    (hitTransition F γ Tm r e i j w) s'' s₀ τ'' τ₀ hwU hw'' hmem hhit'' hhit₀
  exact ⟨h1, h3⟩

end ProjectiveTwistorEinsteinGerms.Cards
