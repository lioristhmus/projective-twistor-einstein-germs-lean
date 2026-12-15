module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_distinct_plaque_centers
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_separation
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

private theorem distinct_chart_hol {ι : Type} {U O φ} (ha : @IsHoloAtlas ι 5 U O φ)
    (i : ι) (f : (Fin 5 → ℂ) → (Fin 5 → ℂ)) (x : Fin 5 → ℂ)
    (hd : DifferentiableAt ℂ f x) (hm : f x ∈ U i) :
    IsAtlasHolAt O φ (fun y => (i,f y)) x i := by
  have hn : ∀ᶠ y in 𝓝 x, f y ∈ U i := hd.continuousAt.tendsto.eventually ((ha.1 i).mem_nhds hm)
  refine ⟨hn.mono (fun y hy => ?_),hd.congr_of_eventuallyEq (hn.mono fun y hy => ?_)⟩
  · change f y ∈ O i i
    rwa [(ha.2.2.1 i).1]
  · exact (ha.2.2.1 i).2 (f y) hy

theorem S_4_3_distinct_plaque_centers_v1 (hsep : T_4_3_atlas_separation) :
    T_4_3_distinct_plaque_centers := by
  intro ι κ U O φ U' O' φ' i j k l x y f h ha hb hx hy hfx hhy df dh hne hne'
  have h₁ := hsep (Fin 5 → ℂ) (Fin 5 → ℂ) ι 5 U O φ ha (fun u => (i,u)) (fun u => (j,u))
    x y i j (distinct_chart_hol ha i id x differentiableAt_id hx)
    (distinct_chart_hol ha j id y differentiableAt_id hy) hne
  have h₂ := hsep (Fin 5 → ℂ) (Fin 5 → ℂ) κ 5 U' O' φ' hb (fun u => (k,f u)) (fun u => (l,h u))
    x y k l (distinct_chart_hol hb k f x df hfx) (distinct_chart_hol hb l h y dh hhy) hne'
  exact h₁.and h₂

end ProjectiveTwistorEinsteinGerms.Cards
