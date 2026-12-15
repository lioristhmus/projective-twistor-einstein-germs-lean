module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_restrict_comparison_to_patches
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

private theorem restrict_atlas_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 p.1 q.1 hm,he ▸ ha.2.2.2.2.2.1 p.1 q.1 p.2 hm⟩

private theorem restrict_atlas_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h₁
  obtain ⟨hn,hf⟩ := h₂
  obtain ⟨ho,hco⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hm (by rwa [he])
  exact ⟨ho,hco.symm.trans (by rwa [he])⟩

private theorem restrict_atlas_map_mono {ι κ : Type} {O φ O' φ'} {V W : ι → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (h : IsAtlasMapOn O φ O' φ' V f) (hWV : ∀ i, W i ⊆ V i) : IsAtlasMapOn O φ O' φ' W f :=
  ⟨fun p q hp hq => h.1 p q (hWV _ hp) (hWV _ hq), fun p hp => h.2 p (hWV _ hp)⟩

theorem S_4_3_restrict_comparison_to_patches_v1 (hChart : T_4_2_ray_atlas_chart) :
    T_4_3_restrict_comparison_to_patches := by
  intro ι κ A U O φ U' O' φ' V W f bk i D S S'
    ha _ha' hV hW hf hbk hinv hD hCover hOnto V₀ W₀
  let cov := fun p => ∃ a, AtlasPatchContains O φ i D a p
  have hCovTrans {p q} (h : AtlasSame O φ p q) (hc : cov q) : cov p := by
    obtain ⟨a,hm,hd⟩ := hc
    have he : AtlasSame O φ q (i a,atlasCoord φ q (i a)) := ⟨hm,rfl⟩
    have hp := restrict_atlas_trans ha h he
    have hCoord : atlasCoord φ p (i a) = atlasCoord φ q (i a) := hp.2
    exact ⟨a,hp.1,hCoord.symm ▸ hd⟩
  have hV₀open (t : ι) : IsOpen (V₀ t) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨hv,a,hm,hd⟩ := hy
    have ho := (ha.2.1 t (i a)).1.mem_nhds hm
    have hφ : DifferentiableAt ℂ (φ t (i a)) y := (ha.2.2.2.1 t (i a)).differentiableAt ho
    have hd' : ∀ᶠ u in 𝓝 y, φ t (i a) u ∈ D a :=
      hφ.continuousAt.eventually_mem ((hD a).mem_nhds hd)
    filter_upwards [(hV.1 t).1.mem_nhds hv,ho,hd'] with u h₁ h₂ h₃
    exact ⟨h₁,a,h₂,h₃⟩
  have hV₀ : IsAtlasNbhd U O φ V₀ S := by
    refine ⟨fun t => ⟨hV₀open t,fun _ hy => (hV.1 t).2 hy.1⟩,?_⟩
    intro p hp
    obtain ⟨q,hpq,hq⟩ := hV.2 p hp
    exact ⟨q,hpq,hq,hCovTrans (restrict_atlas_symm ha hpq) (hCover p hp)⟩
  have hW₀open (t : κ) : IsOpen (W₀ t) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨hw,p,hs,hp⟩ := hy
    obtain ⟨j,hj⟩ := hbk.2 (t,y) hw
    have hr := (hChart _ ι 5 U O φ (fun u => bk (t,u)) y p.1 j ha hj hs.1).1
    have hCoord : atlasCoord φ (bk (t,y)) p.1 = p.2 := hs.2
    have hc : atlasCoord φ (bk (t,y)) p.1 ∈ V₀ p.1 := hCoord.symm ▸ hp
    have he : ∀ᶠ u in 𝓝 y, atlasCoord φ (bk (t,u)) p.1 ∈ V₀ p.1 :=
      hr.2.continuousAt.eventually_mem ((hV₀open p.1).mem_nhds hc)
    filter_upwards [(hW.1 t).1.mem_nhds hw,hr.1,he] with u h₁ h₂ h₃
    exact ⟨h₁,(p.1,atlasCoord φ (bk (t,u)) p.1),⟨h₂,rfl⟩,h₃⟩
  have hGraph (p q) : AtlasMapsTo O φ O' φ' V₀ f p q ↔
      AtlasMapsTo O φ O' φ' V f p q ∧ cov p := by
    constructor
    · rintro ⟨r,hpr,⟨hr,hrCov⟩,hfq⟩
      exact ⟨⟨r,hpr,hr,hfq⟩,hCovTrans hpr hrCov⟩
    · rintro ⟨⟨r,hpr,hr,hfq⟩,hpCov⟩
      exact ⟨r,hpr,⟨hr,hCovTrans (restrict_atlas_symm ha hpr) hpCov⟩,hfq⟩
  have hInv₀ (p q) : AtlasMapsTo O φ O' φ' V₀ f p q ↔ AtlasMapsTo O' φ' O φ W₀ bk q p := by
    constructor
    · rintro ⟨r,hpr,hr,hfq⟩
      obtain ⟨s,hqs,hs,hsp⟩ := (hinv p q).mp ⟨r,hpr,hr.1,hfq⟩
      exact ⟨s,hqs,⟨hs,r,restrict_atlas_trans ha hsp hpr,hr⟩,hsp⟩
    · rintro ⟨s,hqs,⟨hs,r,hsr,hr⟩,hsp⟩
      exact (hGraph p q).mpr ⟨(hinv p q).mpr ⟨s,hqs,hs,hsp⟩,
        hCovTrans (restrict_atlas_trans ha (restrict_atlas_symm ha hsp) hsr) hr.2⟩
  have hW₀ : IsAtlasNbhd U' O' φ' W₀ S' := by
    refine ⟨fun t => ⟨hW₀open t,fun _ hy => (hW.1 t).2 hy.1⟩,?_⟩
    intro q hq
    obtain ⟨p,hp,hpq⟩ := hOnto q hq
    obtain ⟨s,hqs,hs,_⟩ := (hInv₀ p q).mp ((hGraph p q).mpr ⟨hpq,hCover p hp⟩)
    exact ⟨s,hqs,hs⟩
  exact ⟨hV₀,hW₀,restrict_atlas_map_mono hf (fun _ _ h => h.1),
    restrict_atlas_map_mono hbk (fun _ _ h => h.1),hInv₀,hGraph⟩

end ProjectiveTwistorEinsteinGerms.Cards
