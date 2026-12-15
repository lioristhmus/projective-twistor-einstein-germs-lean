module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_identification_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_nearby_enriched_ray_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_restrict_comparison_to_patches
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_glue_ray_bundle_comparison

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

-- This is the construction of S_4_3_ray_identification_v1 with the
-- onto component of the nearby sky comparison retained after restriction.
theorem S_4_3_ray_identification_onto_v1 (hCover : T_4_3_nearby_enriched_ray_cover)
    (hRestrict : T_4_3_restrict_comparison_to_patches) (hGlue : T_4_3_glue_ray_bundle_comparison) :
    T_4_3_ray_identification_onto := by
  intro Λ ι _ S hS g hg κ _ S' hS' hCanonical
  obtain ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩ := S
  obtain ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩ := S'
  obtain ⟨V,W,f,bk,hV,hW,hf,hbk,hinv,hContact,hSkies,A,_,P,D,C,hLocal,hPair,hAll⟩ :=
    hCover Λ ι U O φ α c Q G H I Y T hS g hg κ U' O' φ' α' c' Q' G' H' I' Y' T' hS' hCanonical
  let i := fun a => (P a).sourceChart
  let j := fun a => (P a).targetChart
  let w := fun a => (P a).forward
  let S₀ : Set (ι × (Fin 5 → ℂ)) := {p | ∃ a b z, p = Q 0 a b z}
  let S₀' : Set (κ × (Fin 5 → ℂ)) := {q | ∃ a b z, q = Q' 0 a b z}
  let V₀ := fun k => {y | y ∈ V k ∧ ∃ a, AtlasPatchContains O φ i D a (k,y)}
  let W₀ := fun l => {y | y ∈ W l ∧ AtlasIn O φ V₀ (bk (l,y))}
  have hAtlas : IsHoloAtlas 5 U O φ := hS.1.1.1
  have hAtlas' : IsHoloAtlas 5 U' O' φ' := hS'.1.1.1
  have hAtMark : ∀ p ∈ S₀, ∃ a, AtlasPatchContains O φ i D a p := by
    rintro p ⟨a,b,z,rfl⟩
    obtain ⟨k,y,hy,hs⟩ := hAll.self_of_nhds a b z
    have hCoord : atlasCoord φ (Q 0 a b z) (i k) = y := hs.2
    exact ⟨k,hs.1,hCoord.symm ▸ hy⟩
  have hOnto : ∀ q ∈ S₀', ∃ p ∈ S₀, AtlasMapsTo O φ O' φ' V f p q := by
    rintro q ⟨a,b,z,rfl⟩
    obtain ⟨_,_,_,hs⟩ := hSkies.self_of_nhds
    obtain ⟨u,v,s,_,hm,_⟩ := hs (a,b) z
    exact ⟨Q 0 u v s,⟨u,v,s,rfl⟩,hm⟩
  obtain ⟨hV₀,hW₀,hf₀,hbk₀,hinv₀,hGraph⟩ :=
    hRestrict ι κ A U O φ U' O' φ' V W f bk i D S₀ S₀' hAtlas hAtlas'
      hV hW hf hbk hinv (fun a => (hLocal a).1) hAtMark hOnto
  have hLocal₀ (a : A) (y : Fin 5 → ℂ) (hy : y ∈ D a) :
      DifferentiableAt ℂ (w a) y ∧ AtlasMapsTo O φ O' φ' V₀ f (i a,y) (j a,w a y) ∧
      (∀ l k, DifferentiableAt ℂ (fun u => C a u l k) y) ∧
      IsRayFiberMap (C a y) (H' (j a) (w a y)) (H (i a) y)
        (I' (j a) (w a y)) (Y' (j a) (w a y)) (T' (j a) (w a y))
        (I (i a) y) (Y (i a) y) (T (i a) y) := by
    obtain ⟨_,hwd,hMap,hCd,hC⟩ := (hLocal a).2.2 y hy
    have hyU : y ∈ U (i a) := (hLocal a).2.1 hy
    have hDiag := hAtlas.2.2.1 (i a)
    have hMem : y ∈ O (i a) (i a) := hDiag.1.symm ▸ hyU
    have hCoord : atlasCoord φ (i a,y) (i a) = y := hDiag.2 y hyU
    have hOwn : AtlasPatchContains O φ i D a (i a,y) :=
      ⟨hMem,hCoord.symm ▸ hy⟩
    exact ⟨hwd,(hGraph _ _).mpr ⟨hMap,⟨a,hOwn⟩⟩,hCd,hC⟩
  obtain ⟨B,hB,_⟩ := hGlue ι κ A U O φ G H I Y T U' O' φ' G' H' I' Y' T' V₀ f i j D w C
    hAtlas hAtlas' hS.1.2.1 hS'.1.2.1 hS.1.2.2.1 hS'.1.2.2.1
    hS.1.2.2.2.1 hS'.1.2.2.2.1 hS.1.2.2.2.2.1 hS'.1.2.2.2.2.1
    (fun k => (hV₀.1 k).1) hf₀ (fun a => (hLocal a).1) hLocal₀ hPair (fun _ _ hy => hy.2)
  have hNearSkies : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O φ O' φ' V₀ f (Q x a b z)
        (Q' x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2)) := by
    filter_upwards [hSkies,hAll] with x hSky hIn
    obtain ⟨r₁,r₂,hPairs,_⟩ := hSky
    refine ⟨r₁,r₂,?_⟩
    intro a b z
    obtain ⟨k,y,hy,hs⟩ := hIn a b z
    have hCoord : atlasCoord φ (Q x a b z) (i k) = y := hs.2
    exact (hGraph _ _).mpr ⟨(hPairs a b z).1,⟨k,hs.1,hCoord.symm ▸ hy⟩⟩
  have hNearOnto : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      ∃ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasMapsTo O φ O' φ' V₀ f (Q x a' b' z') (Q' x a b z) := by
    filter_upwards [hSkies,hAll] with x hSky hIn a b z
    obtain ⟨_,_,_,hOnto⟩ := hSky
    obtain ⟨a',b',z',_,hMap,_⟩ := hOnto (a,b) z
    obtain ⟨k,y,hy,hs⟩ := hIn a' b' z'
    have hCoord : atlasCoord φ (Q x a' b' z') (i k) = y := hs.2
    exact ⟨a',b',z',(hGraph _ _).mpr ⟨hMap,⟨k,hs.1,hCoord.symm ▸ hy⟩⟩⟩
  refine ⟨(id,V₀,W₀,f,bk,B),?_,EventuallyEq.rfl,hNearOnto⟩
  change IsRayComparison U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T' id V₀ W₀ f bk B
  exact ⟨analyticAt_id,rfl,hasFDerivAt_id (0 : MPt),hV₀,hW₀,hf₀,hbk₀,
    (fun p q => (hinv₀ p q).mp),(fun p q => (hinv₀ p q).mpr),
    (fun i y j hy hj => hContact i y j hy.1 hj),hNearSkies,hB.1,hB.2.1,hB.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
