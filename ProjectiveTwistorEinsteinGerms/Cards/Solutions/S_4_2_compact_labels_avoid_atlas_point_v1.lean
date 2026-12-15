module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_compact_labels_avoid_atlas_point
public import Mathlib.Topology.Sequences

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

theorem S_4_2_compact_labels_avoid_atlas_point_v1.atlasDifferentCoordinatesEventually {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (atlas : IsHoloAtlas n U O φ)
    (i j : ι) {x y : Fin n → ℂ} (hx : x ∈ U i) (hy : y ∈ U j)
    (different : ¬ AtlasSame O φ (i,x) (j,y)) :
    ∀ᶠ v in 𝓝 (x,y), ¬ AtlasSame O φ (i,v.1) (j,v.2) := by
  let same : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
    {v | AtlasSame O φ (i,v.1) (j,v.2)}
  have outside : (x,y) ∉ closure same := by
    intro h
    obtain ⟨s,hs,tends⟩ := mem_closure_iff_seq_limit.mp h
    have tx : Tendsto (fun m => (s m).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp tends
    have ty : Tendsto (fun m => φ i j (s m).1) atTop (𝓝 y) := by
      have eq : (fun m => φ i j (s m).1) = (fun m => (s m).2) := funext fun m => (hs m).2
      rw [eq]
      exact continuous_snd.continuousAt.tendsto.comp tends
    exact different (atlas.2.2.2.2.2.2.2 i j x hx y hy
      ⟨fun m => (s m).1,fun m => (hs m).1,tx,ty⟩)
  have eventuallyOutside : ∀ᶠ v in 𝓝 (x,y), v ∈ (closure same)ᶜ :=
    isClosed_closure.isOpen_compl.mem_nhds outside
  exact eventuallyOutside.mono fun v hv h =>
    hv (subset_closure (show v ∈ same from h))

theorem S_4_2_compact_labels_avoid_atlas_point_v1.main (atlasSame_symm_of_holoAtlas : T_holo_atlas_same_symm)
    (atlasSame_trans_of_holoAtlas : T_holo_atlas_same_trans)
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (atlas : IsHoloAtlas n U O φ)
    {E L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    (Q : E × L → ι × (Fin n → ℂ)) (K : Set L) (compact : IsCompact K)
    (x : E) (i : ι) (z : Fin n → ℂ) (valid : z ∈ U i)
    (localChart : ∀ w ∈ K, ∃ j, IsAtlasHolAt O φ Q (x,w) j)
    (different : ∀ w ∈ K, ¬ AtlasSame O φ (Q (x,w)) (i,z)) :
    ∀ᶠ p in 𝓝 (x,z), ∀ w ∈ K, ¬ AtlasSame O φ (Q (p.1,w)) (i,p.2) := by
  unfold T_holo_atlas_same_symm at atlasSame_symm_of_holoAtlas
  unfold T_holo_atlas_same_trans at atlasSame_trans_of_holoAtlas
  let A := {u : (E × (Fin n → ℂ)) × L | ¬ AtlasSame O φ (Q (u.1.1,u.2)) (i,u.1.2)}
  have avoids (w : L) (hw : w ∈ K) : A ∈ 𝓝 ((x,z),w) := by
    obtain ⟨j,whereQ,diffQ⟩ := localChart w hw
    let coord := fun v => atlasCoord φ (Q v) j
    have center : AtlasSame O φ (Q (x,w)) (j,coord (x,w)) := ⟨whereQ.self_of_nhds,rfl⟩
    have inTarget : coord (x,w) ∈ U j :=
      (atlas.2.1 j (Q (x,w)).1).2 (atlas.2.2.2.2.1 _ _ center.1)
    have apart : ¬ AtlasSame O φ (j,coord (x,w)) (i,z) :=
      fun h => different w hw (atlasSame_trans_of_holoAtlas atlas center h)
    let reorder := fun u : (E × (Fin n → ℂ)) × L => (u.1.1,u.2)
    have contReorder : Continuous reorder := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have contCoord : ContinuousAt coord (x,w) := diffQ.continuousAt
    have contLocal : ContinuousAt (coord ∘ reorder) ((x,z),w) :=
      ContinuousAt.comp (f := reorder) (x := ((x,z),w)) contCoord contReorder.continuousAt
    have contPair : ContinuousAt (fun u => (coord (reorder u),u.1.2)) ((x,z),w) :=
      contLocal.prodMk ((continuous_snd.comp continuous_fst).continuousAt)
    have avoid := atlasDifferentCoordinatesEventually atlas j i inTarget valid apart
    filter_upwards [contReorder.continuousAt.tendsto.eventually whereQ,
      contPair.tendsto.eventually avoid] with u chart sep
    intro same
    have read : AtlasSame O φ (Q (reorder u)) (j,coord (reorder u)) := ⟨chart,rfl⟩
    exact sep (atlasSame_trans_of_holoAtlas atlas (atlasSame_symm_of_holoAtlas atlas read) same)
  have keeps : ({(x,z)} : Set (E × (Fin n → ℂ))) ×ˢ K ⊆ interior A := by
    rintro ⟨p,w⟩ ⟨hp,hw⟩
    obtain rfl : p = (x,z) := mem_singleton_iff.mp hp
    exact mem_interior_iff_mem_nhds.mpr (avoids w hw)
  obtain ⟨B,C,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton compact isOpen_interior keeps
  filter_upwards [op.mem_nhds (cover (Set.mem_singleton (x,z)))] with p hp
  intro w hw
  have member : (p,w) ∈ interior A := inside ⟨hp,covered hw⟩
  exact interior_subset (s := A) member

theorem S_4_2_compact_labels_avoid_atlas_point_v1 (h1 : T_holo_atlas_same_symm) (h2 : T_holo_atlas_same_trans) : T_4_2_compact_labels_avoid_atlas_point := by
  unfold T_4_2_compact_labels_avoid_atlas_point
  exact @S_4_2_compact_labels_avoid_atlas_point_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
