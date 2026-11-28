module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Change of chart for a point in two charts: its chart-`j` coordinates are the transition of
its chart-`j'` coordinates, which lie in the overlap `O j' j`. -/
theorem S_4_3_sky_coord_smooth_v1.chart_change {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (j' j : ι)
    (hy' : y ∈ O r j') (hy : y ∈ O r j) :
    φ r j y = φ j' j (φ r j' y) ∧ φ r j' y ∈ O j' j := by
  have hu : φ r j' y ∈ O j' r := hatlas.2.2.2.2.1 r j' hy'
  have hback : φ j' r (φ r j' y) = y := hatlas.2.2.2.2.2.1 r j' y hy'
  have h := hatlas.2.2.2.2.2.2.1 j' r j (φ r j' y) hu (by rw [hback]; exact hy)
  rw [hback] at h
  exact ⟨h.2, h.1⟩

/-- Near `(x, z)` (with `x` in the interior of the holomorphy domain), the chart-`j`
coordinates are, near each point, a holomorphic transition of coordinates that are
differentiable there; so they are holomorphic on an open neighborhood, hence `C²`
(`T_holo_contDiffOn`). -/
theorem S_4_3_sky_coord_smooth_v1 (hC : T_holo_contDiffOn) : T_4_3_sky_coord_smooth := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  obtain ⟨W, hW, hWhol⟩ := hinc.2.2.1
  have hWe : ∀ᶠ y in nhds (0 : MPt), y ∈ W := hW
  filter_upwards [hWe, hWe.eventually_nhds] with x hxW hxWn
  intro a b z
  obtain ⟨j, hj1, -⟩ := hWhol a b (x, z) ⟨hxW, Set.mem_univ _⟩
  refine ⟨j, hj1, ?_⟩
  have hW1 : ∀ᶠ p in nhds (x, z), p.1 ∈ W :=
    (continuousAt_fst (p := (x, z)) :
      Filter.Tendsto Prod.fst (nhds (x, z)) (nhds x)).eventually hxWn
  have hdp : ∀ᶠ p in nhds (x, z),
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) p := by
    filter_upwards [hj1.eventually_nhds, hW1] with p hpj hpW
    obtain ⟨j', hj'1, hj'2⟩ := hWhol a b p ⟨hpW, Set.mem_univ _⟩
    have hcc := S_4_3_sky_coord_smooth_v1.chart_change U O φ hatlas (Q p.1 a b p.2).1
      (Q p.1 a b p.2).2 j' j hj'1.self_of_nhds hpj.self_of_nhds
    have hφd : DifferentiableAt ℂ (φ j' j) (atlasCoord φ (Q p.1 a b p.2) j') :=
      (hatlas.2.2.2.1 j' j).differentiableAt ((hatlas.2.1 j' j).1.mem_nhds hcc.2)
    have hcomp := hφd.comp p hj'2
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hj'1, hpj] with p' h1 h2
    exact (S_4_3_sky_coord_smooth_v1.chart_change U O φ hatlas (Q p'.1 a b p'.2).1
      (Q p'.1 a b p'.2).2 j' j h1 h2).1
  obtain ⟨N, hN, hNo, hxz⟩ := eventually_nhds_iff.1 hdp
  refine contDiffAt_pi.2 fun r => ?_
  have hd : DifferentiableOn ℂ
      (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j r) N := fun p hp =>
    (differentiableAt_pi.1 (hN p hp) r).differentiableWithinAt
  have h2 : ContDiffOn ℂ ((2 : ℕ) : WithTop ℕ∞)
      (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j r) N :=
    hC (MPt × (ℂ × ℂ)) N _ hNo hd 2
  exact_mod_cast h2.contDiffAt (hNo.mem_nhds hxz)

end ProjectiveTwistorEinsteinGerms.Cards
