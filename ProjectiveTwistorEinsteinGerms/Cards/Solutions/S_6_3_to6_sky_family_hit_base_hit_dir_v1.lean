module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_sky_family_hit_base_hit_dir
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

private theorem to6P1Same_p1Normal (a : Bool) {ζ : ℂ} (hζ : ‖ζ‖ < 5 / 4) :
    P1Same a ζ (p1Normal a ζ).1 (p1Normal a ζ).2 ∧ ‖(p1Normal a ζ).2‖ < 5 / 4 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl, rfl⟩, hζ⟩
  · have h1 : 1 < ‖ζ‖ := lt_of_not_ge h
    have hne : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    refine ⟨Or.inr ⟨?_, hne, rfl⟩, ?_⟩
    · show a ≠ !a
      cases a <;> simp
    · rw [norm_inv]
      have h2 : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith

private theorem to6_skyFamily_hitBase_hitDir (C_4_2_hit_atlas_core : T_4_2_hit_atlas_core) (C_4_2_sky_branch : T_4_2_sky_branch) (C_4_2_sky_glue : T_4_2_sky_glue) {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T r Tm : ℝ} {ι : Type} {e : ι ≃ Bool × Bool}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hD : IsHitFlowData g F γ ρ₀ R K T) (hr : 0 < r) (hrR : r ≤ R) (h3 : 3 * r ≤ Tm)
    (hT : Tm ≤ T) (hφ : IsHitTransition F γ Tm r e φ) (i : ι) {m : Fin 5 → ℂ}
    (hm : ‖hitBase (e i) m‖ < r / 5) (hm3 : ‖m 3‖ < 5 / 4) (hm4 : ‖m 4‖ < 5 / 4) :
    AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)) i ∧
      atlasCoord φ (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)) i =
        m := by
  have hD₀ := hD
  obtain ⟨-, -, -, -, -, -, hflow, hK, -⟩ := hD₀
  have hxR : ‖hitBase (e i) m‖ < R := by linarith
  have hkK : ‖(F (hitBase (e i) m)).mulVec (nullDir (e i) (hitDir m))‖ < K :=
    hK (e i) (hitBase (e i) m) (hitDir m) hxR (by show ‖m 3‖ < 2; linarith)
      (by show ‖m 4‖ < 2; linarith)
  obtain ⟨-, hflow2⟩ := hflow
  obtain ⟨h0, hd0, -⟩ := hflow2 _ _ hxR hkK
  have hself : skyHits F γ Tm r (hitBase (e i) m) (e i) (hitDir m) m 1 0 := by
    refine ⟨⟨by linarith, by linarith, by linarith⟩, one_ne_zero, ?_, h0, ?_⟩
    · rw [norm_zero]
      linarith
    · rw [hd0, one_smul, canonDir]
  have hbr := (C_4_2_sky_branch g F γ ρ₀ R K T r Tm hD hr hrR h3 hT).1
    (hitBase (e i) m) (e i) (hitDir m) hm hm3 hm4
  have hbm : m = (skyBranch F γ Tm r (hitBase (e i) m) (e i) (hitDir m)).1 :=
    (hbr.2 m 1 0 hself).1
  obtain ⟨hP1, hn1⟩ := to6P1Same_p1Normal (e i).1 hm3
  obtain ⟨hP2, hn2⟩ := to6P1Same_p1Normal (e i).2 hm4
  have hglue := C_4_2_sky_glue g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3 hT hφ
    (hitBase (e i) m) (e i) (skyChart (e i).1 (e i).2 (hitDir m)) (hitDir m)
    (skyCoord (e i).1 (e i).2 (hitDir m)) hm hm3 hm4 hn1 hn2 ⟨hP1, hP2⟩
  change AtlasSame (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
    (e.symm (e i), (skyBranch F γ Tm r (hitBase (e i) m) (e i) (hitDir m)).1)
    (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)) at hglue
  rw [Equiv.symm_apply_apply, ← hbm] at hglue
  obtain ⟨-, -, -, -, maps, inv, -⟩ :=
    C_4_2_hit_atlas_core g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3 hT hφ
  obtain ⟨h1, h2⟩ := hglue
  refine ⟨?_, ?_⟩
  · show (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)).2 ∈
      hitOverlap F γ Tm r (e (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2
        (hitDir m)).1) (e i)
    rw [← h2]
    exact maps i _ h1
  · show φ (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)).1 i
      (skyFamily F γ Tm r e (hitBase (e i) m) (e i).1 (e i).2 (hitDir m)).2 = m
    rw [← h2]
    exact inv i _ m h1

/-- The card `T_6_3_to6_sky_family_hit_base_hit_dir`. -/
theorem S_6_3_to6_sky_family_hit_base_hit_dir_v1
    (card_h1 : T_4_2_hit_atlas_core)
    (card_h2 : T_4_2_sky_branch)
    (card_h3 : T_4_2_sky_glue) :
    T_6_3_to6_sky_family_hit_base_hit_dir := by
  unfold T_6_3_to6_sky_family_hit_base_hit_dir
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3 hT hφ i m hm hm3 hm4
  exact @to6_skyFamily_hitBase_hitDir card_h1 card_h2 card_h3 g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3 hT hφ i m hm hm3 hm4

end ProjectiveTwistorEinsteinGerms.Cards
