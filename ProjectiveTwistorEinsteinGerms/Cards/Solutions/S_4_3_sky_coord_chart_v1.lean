module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cocycle: a point in charts `j₀` whose `j₀`-coordinates lie in `O j₀ j` is in chart `j`,
with `j`-coordinates the transition of its `j₀`-coordinates. -/
theorem S_4_3_sky_coord_chart_v1.cocycle {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (j₀ j : ι)
    (hy : y ∈ O r j₀) (hu : φ r j₀ y ∈ O j₀ j) :
    y ∈ O r j ∧ φ j₀ j (φ r j₀ y) = φ r j y :=
  hatlas.2.2.2.2.2.2.1 r j₀ j y hy hu

/-- Change of chart for a point in two charts. -/
theorem S_4_3_sky_coord_chart_v1.chart_change {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (j' j : ι)
    (hy' : y ∈ O r j') (hy : y ∈ O r j) : φ r j' y ∈ O j' j := by
  have hu : φ r j' y ∈ O j' r := hatlas.2.2.2.2.1 r j' hy'
  have hback : φ j' r (φ r j' y) = y := hatlas.2.2.2.2.2.1 r j' y hy'
  have h := hatlas.2.2.2.2.2.2.1 j' r j (φ r j' y) hu (by rw [hback]; exact hy)
  exact h.1

/-- Take the good chart `j₀` of `T_4_3_sky_coord_smooth`; near `(x, z)` the `j₀`-coordinates
stay in the open overlap `O j₀ j`, so the point stays in chart `j` with coordinates
`φ j₀ j ∘ (j₀-coordinates)`, a `C²` map (`T_holo_contDiffOn` for the transition). -/
theorem S_4_3_sky_coord_chart_v1 (hsm : T_4_3_sky_coord_smooth) (hC : T_holo_contDiffOn) :
    T_4_3_sky_coord_chart := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  filter_upwards [hsm ι U O φ α c Q hinc] with x hx
  intro a b z j hj
  obtain ⟨j₀, hj₀ev, hj₀C⟩ := hx a b z
  have hu0 : atlasCoord φ (Q x a b z) j₀ ∈ O j₀ j :=
    S_4_3_sky_coord_chart_v1.chart_change U O φ hatlas (Q x a b z).1 (Q x a b z).2 j₀ j
      hj₀ev.self_of_nhds hj
  have hOo : IsOpen (O j₀ j) := (hatlas.2.1 j₀ j).1
  have hcont : ∀ᶠ p in nhds (x, z), atlasCoord φ (Q p.1 a b p.2) j₀ ∈ O j₀ j :=
    hj₀C.continuousAt.preimage_mem_nhds (hOo.mem_nhds hu0)
  have hboth : ∀ᶠ p in nhds (x, z), AtlasInChart O (Q p.1 a b p.2) j ∧
      φ j₀ j (atlasCoord φ (Q p.1 a b p.2) j₀) = atlasCoord φ (Q p.1 a b p.2) j := by
    filter_upwards [hj₀ev, hcont] with p h1 h2
    exact S_4_3_sky_coord_chart_v1.cocycle U O φ hatlas _ _ j₀ j h1 h2
  refine ⟨hboth.mono fun p hp => hp.1, ?_⟩
  have hφC : ContDiffAt ℂ 2 (φ j₀ j) (atlasCoord φ (Q x a b z) j₀) := by
    refine contDiffAt_pi.2 fun r => ?_
    have hd : DifferentiableOn ℂ (fun y => φ j₀ j y r) (O j₀ j) := fun y hy =>
      (differentiableAt_pi.1 (((hatlas.2.2.2.1 j₀ j).differentiableAt (hOo.mem_nhds hy))) r)
        |>.differentiableWithinAt
    have h2 : ContDiffOn ℂ ((2 : ℕ) : WithTop ℕ∞) (fun y => φ j₀ j y r) (O j₀ j) :=
      hC (Fin 5 → ℂ) (O j₀ j) _ hOo hd 2
    exact_mod_cast h2.contDiffAt (hOo.mem_nhds hu0)
  have hcomp := hφC.comp (x, z) hj₀C
  refine hcomp.congr_of_eventuallyEq ?_
  exact hboth.mono fun p hp => hp.2.symm

end ProjectiveTwistorEinsteinGerms.Cards
