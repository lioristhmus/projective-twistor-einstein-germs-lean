module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_closed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_hit_atlas_core_v1.hitBase_cont (c : Bool × Bool) : Continuous (hitBase c) := by
  apply continuous_pi
  intro p
  show Continuous (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2)
  split_ifs
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem S_4_2_hit_atlas_core_v1 (hI : T_4_2_hit_inverse) (hC : T_4_2_hit_cocycle)
    (hCl : T_4_2_hit_closed) (hO : T_4_2_hit_open_holo) : T_4_2_hit_atlas_core := by
  unfold T_4_2_hit_atlas_core
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hI' := hI
  unfold T_4_2_hit_inverse at hI'
  have hC' := hC
  unfold T_4_2_hit_cocycle at hC'
  have hCl' := hCl
  unfold T_4_2_hit_closed at hCl'
  have hO' := hO
  unfold T_4_2_hit_open_holo at hO'
  obtain ⟨h3, h5, h6⟩ := hI' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have h7 := hC' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have h8 := hCl' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have h24 := hO' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  refine ⟨?_, ?_, h3, fun i j => (h24 i j).2, h5, h6, h7, h8⟩
  · intro i
    unfold canonChart
    exact (isOpen_lt (continuous_norm.comp (S_4_2_hit_atlas_core_v1.hitBase_cont (e i)))
      continuous_const).inter ((isOpen_lt (continuous_norm.comp (continuous_apply 3))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
  · intro i j
    refine ⟨(h24 i j).1, fun w hw => ?_⟩
    obtain ⟨h, -⟩ := hw
    exact h

end ProjectiveTwistorEinsteinGerms.Cards
