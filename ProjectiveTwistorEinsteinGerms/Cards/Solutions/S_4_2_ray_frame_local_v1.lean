module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_point_inj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_ray_frame_local_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The second representative of an atlas point lies in every chart containing the first. -/
theorem S_4_2_ray_frame_local_v1.same_chart {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hmaps : ∀ i j, Set.MapsTo (φ i j) (O i j) (O j i))
    (hinv : ∀ i j, ∀ x ∈ O i j, φ j i (φ i j x) = x)
    (hcoc : ∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x)
    (p q : ι × (Fin 5 → ℂ)) (i : ι) (hpq : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i := by
  obtain ⟨h1, h2⟩ := hpq
  have h3 : φ p.1 q.1 p.2 ∈ O q.1 p.1 := hmaps p.1 q.1 h1
  have h4 : φ q.1 p.1 (φ p.1 q.1 p.2) ∈ O p.1 i := by
    rw [hinv p.1 q.1 p.2 h1]
    exact hp
  have h5 := (hcoc q.1 p.1 i _ h3 h4).1
  rw [h2] at h5
  exact h5

/-- Near `(x, z)` the sky point is `AtlasSame` to the chart-`c₀` branch (`T_4_2_sky_local`) and
stays in the chart `i` (holomorphy of the sky family and the chart change); the two
representatives are the same point of `ℙ¹ × ℙ¹` (`T_4_2_sky_point_inj`), so their frames agree
(`T_4_2_ray_frame_glue`). -/
theorem S_4_2_ray_frame_local_v1 (hLo : T_4_2_sky_local) (hB : T_4_2_sky_basic)
    (hAC : T_4_2_ray_atlas_chart) (hHA : T_4_2_hit_atlas_core) (hPI : T_4_2_sky_point_inj)
    (hGl : T_4_2_ray_frame_glue) : T_4_2_ray_frame_local := by
  unfold T_4_2_ray_frame_local
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x a b z i hx hi
  obtain ⟨hval, hev⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
  refine ⟨hval, ?_⟩
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨-, -, -, -, hmaps, hinv, hcoc, -⟩ := id hA
  obtain ⟨hhol, -⟩ := hB g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨j, hj⟩ := hhol a b (x, z) ⟨hx, Set.mem_univ _⟩
  have hiev := (hAC (MPt × (ℂ × ℂ)) ι 5 _ _ φ
    (fun y : MPt × (ℂ × ℂ) => skyFamily F γ Tm r e y.1 a b y.2) (x, z) i j hA hj hi).1.1
  filter_upwards [hev, hiev] with y h1 h2
  obtain ⟨hy, hn1, hn2, hsame⟩ := h1
  have hc0i := S_4_2_ray_frame_local_v1.same_chart _ φ hmaps hinv hcoc _ _ i hsame h2
  have hb1 : ‖(skyCoord a b y.2).1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_ray_frame_local_v1.normal_le a y.2.1) (by norm_num)
  have hb2 : ‖(skyCoord a b y.2).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_ray_frame_local_v1.normal_le b y.2.2) (by norm_num)
  have hP1 := hPI g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ y.1 (skyChart a b y.2)
    (skyChart a b z) (skyCoord a b y.2) _ hy hb1 hb2 hn1 hn2 hsame
  refine ⟨hy, hn1, hn2, hc0i, fun k => ?_⟩
  exact (hGl Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ y.1 (skyChart a b y.2)
    (skyChart a b z) (skyCoord a b y.2) _ i hy hb1 hb2 hn1 hn2 hP1 hc0i).2 k

end ProjectiveTwistorEinsteinGerms.Cards
