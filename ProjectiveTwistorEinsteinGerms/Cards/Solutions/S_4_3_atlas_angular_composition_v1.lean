module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_angular_composition
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

variable {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}

private theorem sky_chart_same_symm (h : IsHoloAtlas 5 U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem sky_chart_same_trans (h : IsHoloAtlas 5 U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem sky_chart_rechart (ha : IsHoloAtlas 5 U O φ) {f : ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {x : ℂ × ℂ} {j k : ι} (h : IsAtlasHolAt O φ f x j)
    (hk : AtlasInChart O (f x) k) : IsAtlasHolAt O φ f x k := by
  let read := fun z => atlasCoord φ (f z) j
  have d : DifferentiableAt ℂ read x := h.2
  have hx : read x ∈ O j k :=
    ((sky_chart_same_trans ha (sky_chart_same_symm ha
      (show AtlasSame O φ (f x) (j,read x) from ⟨h.1.self_of_nhds,rfl⟩))
      (show AtlasSame O φ (f x) (k,atlasCoord φ (f x) k) from ⟨hk,rfl⟩))).1
  have hn : ∀ᶠ z in 𝓝 x, read z ∈ O j k :=
    d.continuousAt.tendsto.eventually ((ha.2.1 j k).1.mem_nhds hx)
  have hre : ∀ᶠ z in 𝓝 x, AtlasSame O φ (f z) (k,φ j k (read z)) := by
    filter_upwards [h.1,hn] with z hz hj
    have h₁ : AtlasSame O φ (f z) (j,read z) := ⟨hz,rfl⟩
    have h₂ : AtlasSame O φ (j,read z) (k,φ j k (read z)) := ⟨hj,rfl⟩
    exact sky_chart_same_trans ha h₁ h₂
  have dp : DifferentiableAt ℂ (φ j k) (read x) := (ha.2.2.2.1 j k).differentiableAt ((ha.2.1 j k).1.mem_nhds hx)
  exact ⟨hre.mono fun _ hz => hz.1,(dp.comp x d).congr_of_eventuallyEq
    (hre.mono fun _ hz => hz.2)⟩

private theorem transfer_angular (ha : IsHoloAtlas 5 U O φ)
    {q s : ℂ × ℂ → ι × (Fin 5 → ℂ)} {z : ℂ × ℂ} {j : ι}
    (h : IsAtlasHolAt O φ q z j) (he : ∀ᶠ w in 𝓝 z, AtlasSame O φ (s w) (q w)) :
    IsAtlasHolAt O φ s z j := by
  have h' : ∀ᶠ w in 𝓝 z, AtlasSame O φ (s w) (j,atlasCoord φ (q w) j) := by
    filter_upwards [h.1,he] with w hq hs
    have hr : AtlasSame O φ (q w) (j,atlasCoord φ (q w) j) := ⟨hq,rfl⟩
    exact sky_chart_same_trans ha hs hr
  have dh : DifferentiableAt ℂ (fun w => atlasCoord φ (q w) j) z := h.2
  exact ⟨h'.mono fun _ ht => ht.1,dh.congr_of_eventuallyEq (h'.mono fun _ ht => ht.2)⟩

theorem S_4_3_atlas_angular_composition_v1 : T_4_3_atlas_angular_composition := by
  constructor
  · intro ι U O φ ha q s z j h he
    exact transfer_angular ha h he
  · intro ι κ U V O φ U' O' φ' ha ha' hV f hf q s z hq hmap
    obtain ⟨j,hj⟩ := hq
    obtain ⟨⟨i,y⟩,hq',hy,he⟩ := hmap.self_of_nhds
    let qy := fun w => atlasCoord φ (q w) i
    have hi := sky_chart_rechart ha hj hq'.1
    have atPoint : qy z = y := hq'.2
    have dy : DifferentiableAt ℂ qy z := hi.2
    have ty : Tendsto qy (𝓝 z) (𝓝 y) := by rw [← atPoint]; exact dy.continuousAt.tendsto
    obtain ⟨k,hk⟩ := hf.2 (i,y) hy
    let g := fun w => f (i,qy w)
    have hg : IsAtlasHolAt O' φ' g z k := by
      refine ⟨ty.eventually hk.1,?_⟩
      have dh : DifferentiableAt ℂ (fun x => atlasCoord φ' (f (i,x)) k) (qy z) :=
        atPoint.symm ▸ hk.2
      exact dh.comp z dy
    have near : ∀ᶠ w in 𝓝 z, AtlasSame O' φ' (s w) (g w) := by
      filter_upwards [hmap,hi.1,ty.eventually ((hV i).mem_nhds hy)] with w hm hw hmem
      obtain ⟨a,haq,hVa,hfa⟩ := hm
      have hq'' : AtlasSame O φ (q w) (i,qy w) := ⟨hw,rfl⟩
      have hrep := sky_chart_same_trans ha (sky_chart_same_symm ha haq) hq''
      exact sky_chart_same_trans ha' (sky_chart_same_symm ha' hfa) (hf.1 _ _ hVa hmem hrep)
    exact ⟨k,transfer_angular ha' hg near⟩

end ProjectiveTwistorEinsteinGerms.Cards
