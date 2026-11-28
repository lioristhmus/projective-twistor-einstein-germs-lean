module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_rep_diff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_point_inj
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_ray_frame_section_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem S_4_2_ray_frame_section_v1.cdiff (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) ζ0 := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ from
      funext fun ζ => by simp [h1]]
    exact differentiableAt_id
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ⁻¹ from
      funext fun ζ => by cases a <;> simp [h1]]
    exact differentiableAt_inv hz0

theorem S_4_2_ray_frame_section_v1.coord_change {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hmaps : ∀ i j, Set.MapsTo (φ i j) (O i j) (O j i))
    (hinv : ∀ i j, ∀ x ∈ O i j, φ j i (φ i j x) = x)
    (hcoc : ∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x)
    (p : ι × (Fin 5 → ℂ)) (i j : ι) (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hmaps p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rw [hinv p.1 i p.2 hi]
    exact hj
  exact (hcoc i p.1 j _ h1 h2).1

/-- Differentiability: near the point the frame is the chart-`c₀` representative frame at the
coordinates `ψ(z')` (`T_4_2_ray_frame_local`), holomorphic by `T_4_2_ray_frame_rep_diff`. Chart
transitions: the cocycle of the bundle transitions. `ℙ¹` multipliers: the two normalized
representatives are the same point (`T_4_2_sky_point_inj`), so their frames agree
(`T_4_2_ray_frame_glue`). -/
theorem S_4_2_ray_frame_section_v1 (hGl : T_4_2_ray_frame_glue) (hLc : T_4_2_ray_frame_local)
    (hRD : T_4_2_ray_frame_rep_diff) (hTB : T_4_2_tractor_bundle_core)
    (hHA : T_4_2_hit_atlas_core) (hB : T_4_2_sky_basic) (hPI : T_4_2_sky_point_inj) :
    T_4_2_ray_frame_section := by
  unfold T_4_2_ray_frame_section
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx
  obtain ⟨-, -, -, -, hmaps, hinv, hcoc, -⟩ := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hBun, -⟩ := hTB Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  obtain ⟨-, hbx⟩ := hB g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨-, -, hcomp, -⟩ := hbx x hx
  have hbd : ∀ (a : Bool) (ζ : ℂ), ‖(p1Normal a ζ).2‖ < 5 / 4 := fun a ζ =>
    lt_of_le_of_lt (S_4_2_ray_frame_section_v1.normal_le a ζ) (by norm_num)
  have hjd : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j)) (skyFamily F γ Tm r e x a b z) i →
      ∀ k : Fin 6, DifferentiableAt ℂ
        (fun y : MPt × (ℂ × ℂ) => skyFrame F γ P Tm r e φ y.1 k a b y.2 i) (x, z) := by
    intro a b z i hi k
    obtain ⟨hval, hev⟩ := hLc Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x a b z i
      hx hi
    have hψd : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => ((y.1,
        ((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹),
          (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))) : Point × (ℂ × ℂ))) (x, z) :=
      differentiableAt_fst.prodMk
        ((DifferentiableAt.comp (g := fun ζ : ℂ => if (p1Normal a z.1).1 = a then ζ else ζ⁻¹)
          (f := fun y : MPt × (ℂ × ℂ) => y.2.1) (x, z) (S_4_2_ray_frame_section_v1.cdiff a z.1)
          differentiableAt_snd.fst).prodMk
        (DifferentiableAt.comp (g := fun ζ : ℂ => if (p1Normal b z.2).1 = b then ζ else ζ⁻¹)
          (f := fun y : MPt × (ℂ × ℂ) => y.2.2) (x, z) (S_4_2_ray_frame_section_v1.cdiff b z.2)
          differentiableAt_snd.snd))
    have hr0 := hRD Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x (skyChart a b z)
      (skyCoord a b z) i hx (hbd a z.1) (hbd b z.2) hi k
    have hr1 : DifferentiableAt ℂ
        (fun q : MPt × (ℂ × ℂ) => skyFrameRep F γ P Tm r e φ q.1 k (skyChart a b z) q.2 i)
        (x, ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
          (if (skyChart a b z).2 = b then z.2 else z.2⁻¹))) := by
      rw [hval]
      exact hr0
    exact (DifferentiableAt.comp (g := fun q : MPt × (ℂ × ℂ) =>
      skyFrameRep F γ P Tm r e φ q.1 k (skyChart a b z) q.2 i) (x, z) hr1
      hψd).congr_of_eventuallyEq (hev.mono fun y h => h.2.2.2.2 k)
  refine ⟨fun k => ⟨?_, ?_, ?_, ?_⟩, fun a b z i hi k => hjd a b z i hi k⟩
  · intro a b i z hz
    exact ((hjd a b z i hz k).comp z
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  · intro a b z i j hi hj
    have hmem := S_4_2_ray_frame_section_v1.coord_change _ φ hmaps hinv hcoc _ i j hi hj
    have hG := hBun.2.2 _ i j _ hi hmem
    simp only [skyFrame]
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun M => Matrix.mulVec M (tractorFrameVec F P x
      ((F x).mulVec (nullDir (skyChart a b z) (skyCoord a b z)))
      (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.2
      (hitBase (skyChart a b z) (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1) k))
      hG.symm
  · intro b z i hz h1 h2
    rw [zpow_zero, one_smul]
    have hs := hcomp false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hP1 := hPI g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x (skyChart false b z)
      (skyChart true b (z.1⁻¹, z.2)) (skyCoord false b z) (skyCoord true b (z.1⁻¹, z.2)) hx
      (hbd _ _) (hbd _ _) (hbd _ _) (hbd _ _) hs
    exact (hGl Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x (skyChart false b z)
      (skyChart true b (z.1⁻¹, z.2)) (skyCoord false b z) (skyCoord true b (z.1⁻¹, z.2)) i hx
      (hbd _ _) (hbd _ _) (hbd _ _) (hbd _ _) hP1 h2).2 k
  · intro a z i hz h1 h2
    rw [zpow_zero, one_smul]
    have hs := hcomp a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
    have hP1 := hPI g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x (skyChart a false z)
      (skyChart a true (z.1, z.2⁻¹)) (skyCoord a false z) (skyCoord a true (z.1, z.2⁻¹)) hx
      (hbd _ _) (hbd _ _) (hbd _ _) (hbd _ _) hs
    exact (hGl Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x (skyChart a false z)
      (skyChart a true (z.1, z.2⁻¹)) (skyCoord a false z) (skyCoord a true (z.1, z.2⁻¹)) i hx
      (hbd _ _) (hbd _ _) (hbd _ _) (hbd _ _) hP1 h2).2 k

end ProjectiveTwistorEinsteinGerms.Cards
