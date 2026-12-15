module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_enriched_patch_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_cut_tractor_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_cut_tractor_identification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_finite_comparison_cores
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compatible_core_neighbourhoods
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_distinct_plaque_centers
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology

private theorem cover_atlas_swap {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 p.1 q.1 hm,he ▸ ha.2.2.2.2.2.1 p.1 q.1 p.2 hm⟩

private theorem cover_atlas_join {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h₁
  obtain ⟨hn,hf⟩ := h₂
  obtain ⟨ho,hco⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hm (by rwa [he])
  exact ⟨ho,hco.symm.trans (by rwa [he])⟩

private theorem cover_form_matrix (hLin : T_4_2_tractor_linear) (M : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ u v : Fin 6 → ℂ, bundleForm M u v = trForm u v) :
    M = trFormMatAt metric := by
  apply Matrix.ext
  intro l k
  have he : bundleForm M (Pi.single l 1) (Pi.single k 1) =
      bundleForm (trFormMatAt metric) (Pi.single l 1) (Pi.single k 1) :=
    (h _ _).trans (hLin.2.1 metric _ _).symm
  simpa only [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using he

theorem S_4_3_enriched_patch_cover_v1 (hTwo : T_4_3_two_cut_tractor_transition)
    (hCut : T_4_3_cut_tractor_identification) (hFinite : T_4_3_finite_comparison_cores)
    (hShrink : T_4_3_compatible_core_neighbourhoods) (hDistinct : T_4_3_distinct_plaque_centers)
    (hLin : T_4_2_tractor_linear) : T_4_3_enriched_patch_cover := by
  intro Λ ι U O φ α c Q G H I Y T hObj E A ιI ξ Hm hFrame hNormal g hg
    F γ transport ρ R speed Tm hR hρ hTm hF hFlow hG hk κ U' O' φ' α' c' Q' G' H' I' Y' T'
    lab hU hOver hTractor V f hRead hPatch
  obtain ⟨A₀,inst,P,K,D,hD,actual,cover⟩ :=
    hFinite ι κ g U O φ α Q U' O' φ' α' Q' F lab hPatch
  let i := fun a => (P a).sourceChart
  let j := fun a => (P a).targetChart
  let w := fun a => (P a).forward
  let C := fun a => rayIncidenceTractorMap Λ E A ιI ξ F (P a)
  let L := fun a y => w a y ∈ U' (j a) ∧ AtlasMapsTo O φ O' φ' V f (i a,y) (j a,w a y) ∧
    (∀ l k, DifferentiableAt ℂ (fun u => C a u l k) y) ∧
    (C a y).transpose * H (i a) y * C a y = H' (j a) (w a y) ∧
    (C a y).det ≠ 0 ∧ (C a y).mulVec (I' (j a) (w a y)) = I (i a) y ∧
    (∃ s : ℂ, s ≠ 0 ∧ (C a y).mulVec (T' (j a) (w a y)) = s • T (i a) y) ∧
    ∃ t : ℂ, (C a y).mulVec (Y' (j a) (w a y)) = Y (i a) y + t • T (i a) y
  let Pairs := fun a b y y' => AtlasSame O φ (i a,y) (i b,y') →
    AtlasSame O' φ' (j a,w a y) (j b,w b y') ∧
    C b y' * G' (j a) (j b) (w a y) = G (i a) (i b) y * C a y
  have ha := hObj.1.1.1
  have hLocal : ∀ a, ∀ x ∈ K a, ∀ᶠ y in 𝓝 x, L a y := by
    intro a x hx
    obtain ⟨z,hp,hx'⟩ := actual a x hx
    rw [← hx']
    have hid := hCut Λ ι U O φ α c Q G H I Y T hObj.1 E A ιI ξ Hm hFrame hNormal
      g hg F R hF κ U' O' φ' α' Q' lab hU (P a) z hp
    filter_upwards [hid,hRead (P a) z hp] with y h hy
    obtain ⟨_,hU',hd,hGram,hDet,hI,hT,hY⟩ := h
    have hH' : H' (j a) (w a y) = trFormMatAt metric :=
      cover_form_matrix hLin _ (hTractor.2.2.1 (j a) (w a y))
    obtain ⟨hI',hY',hT'⟩ := hTractor.2.2.2 (j a) (w a y)
    change I' (j a) (w a y) = trI Λ at hI'
    change Y' (j a) (w a y) = trX at hY'
    change T' (j a) (w a y) = trTheta (nullDir (lab (j a)) (hitDir (w a y))) at hT'
    exact ⟨hU',hy,hd,hGram.trans hH'.symm,hDet,hI' ▸ hI,hT' ▸ hT,hY' ▸ hY⟩
  have hPair : ∀ a b, ∀ x ∈ K a, ∀ y ∈ K b, ∀ᶠ u in 𝓝 (x,y), Pairs a b u.1 u.2 := by
    intro a b x hx y hy
    obtain ⟨z,hP,hx'⟩ := actual a x hx
    obtain ⟨z',hP',hy'⟩ := actual b y hy
    let q := Q 0 (P a).sourceSpin.1 (P a).sourceSpin.2 z
    let q' := Q 0 (P b).sourceSpin.1 (P b).sourceSpin.2 z'
    by_cases hSame : AtlasSame O φ q' q
    · rw [← hx',← hy']
      exact hTwo Λ ι U O φ α c Q G H I Y T hObj E A ιI ξ Hm hFrame hNormal g hg F γ transport
        ρ R speed Tm hR hρ hTm hF hFlow hG hk κ U' O' φ' α' c' Q' G' H' I' Y' T'
        lab hU hOver hTractor (P a) (P b) z z' hP hP' hSame
    · have hqa : AtlasSame O φ q (i a,x) := ⟨hP.2.2.2.2.1.self_of_nhds,hx'⟩
      have hqb : AtlasSame O φ q' (i b,y) := ⟨hP'.2.2.2.2.1.self_of_nhds,hy'⟩
      have hs : ¬ AtlasSame O φ (i a,x) (i b,y) := by
        intro hh
        exact hSame (cover_atlas_join ha hqb (cover_atlas_join ha (cover_atlas_swap ha hh)
          (cover_atlas_swap ha hqa)))
      have hxU := (hD a).2.2.2.1 ((hD a).2.2.1 hx)
      have hyU := (hD b).2.2.2.1 ((hD b).2.2.1 hy)
      have hh := hDistinct ι ι U O φ U O φ (i a) (i b) (i a) (i b) x y id id
        ha ha hxU hyU hxU hyU differentiableAt_id differentiableAt_id hs hs
      exact hh.mono fun _ h => fun hsame => (h.1 hsame).elim
  obtain ⟨W,hW,hcompat⟩ := @hShrink A₀ inst K D L Pairs
    (fun a => ⟨(hD a).1,(hD a).2.1,(hD a).2.2.1⟩) hLocal hPair
  refine ⟨A₀,inst,P,W,?_,(fun a b y y' hy hy' => hcompat a b y hy y' hy'),?_⟩
  · intro a
    refine ⟨(hW a).1,(hW a).2.2.1.trans (hD a).2.2.2.1,?_⟩
    intro y hy
    obtain ⟨hU',hMap,hdiff,hGram,hDet,hI,hT,hY⟩ := (hW a).2.2.2 y hy
    have hd : DifferentiableAt ℂ (w a) y :=
      (hD a).2.2.2.2.1.differentiableAt ((hD a).2.1.mem_nhds ((hW a).2.2.1 hy))
    exact ⟨hU',hd,hMap,hdiff,hGram,hDet,hI,hT,hY⟩
  · intro a b z
    obtain ⟨k,w₀,hs,hp,hK⟩ := cover (a,b) z
    let q := Q 0 (P k).sourceSpin.1 (P k).sourceSpin.2 w₀
    let y := atlasCoord φ q (i k)
    have h := hObj.1.1.2.2.2.self_of_nhds.1 a b z (P k).sourceSpin.1 (P k).sourceSpin.2 w₀ hs
    exact ⟨k,y,(hW k).2.1 hK,
      cover_atlas_join ha h ⟨hp.2.2.2.2.1.self_of_nhds,rfl⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
