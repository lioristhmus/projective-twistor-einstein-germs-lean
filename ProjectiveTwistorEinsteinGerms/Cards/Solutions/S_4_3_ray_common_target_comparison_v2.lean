module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_common_target_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_glue_ray_bundle_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_fiber_map_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

abbrev S_4_3_ray_common_target_comparison_v2.ChartCoord := Fin 5 → ℂ
abbrev S_4_3_ray_common_target_comparison_v2.AtlasPoint (ι : Type) := ι × S_4_3_ray_common_target_comparison_v2.ChartCoord

theorem S_4_3_ray_common_target_comparison_v2.join_same_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

theorem S_4_3_ray_common_target_comparison_v2.join_same_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r} (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

theorem S_4_3_ray_common_target_comparison_v2.join_same_refl {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨(ha.2.2.1 p.1).1.symm ▸ hp, (ha.2.2.1 p.1).2 p.2 hp⟩

theorem S_4_3_ray_common_target_comparison_v2.join_same_read {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (hs : AtlasSame O φ p q) {j : ι} (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hj' := S_4_3_ray_common_target_comparison_v2.join_same_trans ha (S_4_3_ray_common_target_comparison_v2.join_same_symm ha hs)
    (show AtlasSame O φ p (j, atlasCoord φ p j) from ⟨hj,rfl⟩)
  exact ⟨hj'.1,hj'.2.symm⟩

theorem S_4_3_ray_common_target_comparison_v2.join_map_chart (hChart : T_4_2_ray_atlas_chart) {ι κ : Type}
    {O φ U' O' φ' V} {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (ha' : IsHoloAtlas 5 U' O' φ') (hf : IsAtlasMapOn O φ O' φ' V f)
    {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} {j : κ} (hp : p.2 ∈ V p.1) (hj : AtlasInChart O' (f p) j) :
    IsAtlasHolAt O' φ' (fun u => f (p.1,u)) p.2 j := by
  obtain ⟨l,h⟩ := hf.2 p hp
  exact (hChart S_4_3_ray_common_target_comparison_v2.ChartCoord κ 5 U' O' φ' (fun u => f (p.1,u)) p.2 j l ha' h hj).1

theorem S_4_3_ray_common_target_comparison_v2.join_graph_at {ι κ : Type} {U O φ U' O' φ' V} {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (ha : IsHoloAtlas 5 U O φ) (hb : IsHoloAtlas 5 U' O' φ')
    (hV : ∀ i, V i ⊆ U i) (hf : IsAtlasMapOn O φ O' φ' V f)
    {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} {q : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ} (hp : p.2 ∈ V p.1) :
    AtlasMapsTo O φ O' φ' V f p q ↔ AtlasSame O' φ' (f p) q := by
  constructor
  · rintro ⟨p',hs,hp',hq⟩
    exact S_4_3_ray_common_target_comparison_v2.join_same_trans hb (hf.1 p p' hp hp' hs) hq
  · intro h
    exact ⟨p,S_4_3_ray_common_target_comparison_v2.join_same_refl ha (hV _ hp),hp,h⟩

theorem S_4_3_ray_common_target_comparison_v2.join_inverse_image {ι κ : Type} {U O φ U' O' φ' V W}
    {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ} {bk : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ → S_4_3_ray_common_target_comparison_v2.AtlasPoint ι}
    (ha : IsHoloAtlas 5 U O φ) (hb : IsHoloAtlas 5 U' O' φ')
    (hV : ∀ i, V i ⊆ U i)
    (hf : IsAtlasMapOn O φ O' φ' V f) (hbK : IsAtlasMapOn O' φ' O φ W bk)
    (hInv : ∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W bk q p)
    (q : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ) :
    AtlasIn O' φ' W q ↔ ∃ p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι, p.2 ∈ V p.1 ∧ AtlasSame O' φ' (f p) q := by
  constructor
  · rintro ⟨q₀,hq₀,hW₀⟩
    obtain ⟨i,hi⟩ := hbK.2 q₀ hW₀
    have hv : (bk q₀).2 ∈ U (bk q₀).1 := (ha.2.1 _ i).2 hi.1.self_of_nhds
    have hback : AtlasMapsTo O' φ' O φ W bk q (bk q₀) :=
      ⟨q₀,hq₀,hW₀,S_4_3_ray_common_target_comparison_v2.join_same_refl ha hv⟩
    obtain ⟨p,hp,hV₀,he⟩ := (hInv (bk q₀) q).2 hback
    exact ⟨p,hV₀,he⟩
  · rintro ⟨p,hp,hq⟩
    obtain ⟨q₀,hq₀,hW₀,_⟩ := (hInv p q).1 ((S_4_3_ray_common_target_comparison_v2.join_graph_at ha hb hV hf hp).2 hq)
    exact ⟨q₀,hq₀,hW₀⟩

theorem S_4_3_ray_common_target_comparison_v2.join_overlap_open (hChart : T_4_2_ray_atlas_chart)
    {ι κ : Type} {O φ U' O' φ' V W} {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (ha : IsHoloAtlas 5 U' O' φ') (hV : ∀ i, IsOpen (V i)) (hW : ∀ j, IsOpen (W j))
    (hf : IsAtlasMapOn O φ O' φ' V f) (i : ι) :
    IsOpen {y | y ∈ V i ∧ AtlasIn O' φ' W (f (i,y))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  rcases hy with ⟨hyV,q,hq,hqW⟩
  have h := S_4_3_ray_common_target_comparison_v2.join_map_chart hChart ha hf hyV hq.1
  have hqEq : atlasCoord φ' (f (i,y)) q.1 = q.2 := hq.2
  have hqN : ∀ᶠ u in 𝓝 y, atlasCoord φ' (f (i,u)) q.1 ∈ W q.1 :=
    h.2.continuousAt.tendsto.eventually (by rw [hqEq]; exact (hW _).mem_nhds hqW)
  have hvn : ∀ᶠ u in 𝓝 y, u ∈ V i := (hV i).mem_nhds hyV
  filter_upwards [hvn,h.1,hqN] with u hu hch hwithin
  exact ⟨hu,⟨(q.1,atlasCoord φ' (f (i,u)) q.1),⟨hch,rfl⟩,hwithin⟩⟩

/-- One direction of the comparison obtained by identifying both atlases
with overlapping images in a third atlas. Every chosen output point
is a representative in the second forward map's domain. -/
theorem S_4_3_ray_common_target_comparison_v2.join_forward (hChart : T_4_2_ray_atlas_chart)
    {ι κ ν : Type} {U₁ O₁ φ₁ U₂ O₂ φ₂ U₃ O₃ φ₃ V₁ V₂ W₂}
    {f₁ : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν} {f₂ : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν}
    {bk₂ : S_4_3_ray_common_target_comparison_v2.AtlasPoint ν → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (ha : IsHoloAtlas 5 U₁ O₁ φ₁) (hb : IsHoloAtlas 5 U₂ O₂ φ₂) (hc : IsHoloAtlas 5 U₃ O₃ φ₃)
    (hV₁ : ∀ i, IsOpen (V₁ i) ∧ V₁ i ⊆ U₁ i)
    (hV₂ : ∀ j, IsOpen (V₂ j) ∧ V₂ j ⊆ U₂ j)
    (hW₂ : ∀ l, IsOpen (W₂ l) ∧ W₂ l ⊆ U₃ l)
    (hf₁ : IsAtlasMapOn O₁ φ₁ O₃ φ₃ V₁ f₁) (hf₂ : IsAtlasMapOn O₂ φ₂ O₃ φ₃ V₂ f₂)
    (hb₂ : IsAtlasMapOn O₃ φ₃ O₂ φ₂ W₂ bk₂)
    (hInv₂ : ∀ q t, AtlasMapsTo O₂ φ₂ O₃ φ₃ V₂ f₂ q t ↔ AtlasMapsTo O₃ φ₃ O₂ φ₂ W₂ bk₂ t q) :
    let V := fun i => {y | y ∈ V₁ i ∧ AtlasIn O₃ φ₃ W₂ (f₁ (i,y))}
    ∃ f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ,
      (∀ i, IsOpen (V i) ∧ V i ⊆ U₁ i) ∧ IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f ∧
      (∀ p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι, p.2 ∈ V p.1 →
        (f p).2 ∈ V₂ (f p).1 ∧ AtlasSame O₃ φ₃ (f₂ (f p)) (f₁ p)) ∧
      ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q ↔
        ∃ t, AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁ f₁ p t ∧ AtlasMapsTo O₂ φ₂ O₃ φ₃ V₂ f₂ q t := by
  classical
  let V := fun i => {y | y ∈ V₁ i ∧ AtlasIn O₃ φ₃ W₂ (f₁ (i,y))}
  let validRepresentative (p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι) (q : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ) :=
    q.2 ∈ V₂ q.1 ∧ AtlasSame O₃ φ₃ (f₂ q) (f₁ p)
  let f (p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι) := if h : ∃ q, validRepresentative p q then Classical.choose h else bk₂ (f₁ p)
  have hex := S_4_3_ray_common_target_comparison_v2.join_inverse_image hb hc (fun j => (hV₂ j).2) hf₂ hb₂ hInv₂
  have hSelect (p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι) (hp : p.2 ∈ V p.1) :
      (f p).2 ∈ V₂ (f p).1 ∧ AtlasSame O₃ φ₃ (f₂ (f p)) (f₁ p) := by
    have hw : ∃ q, validRepresentative p q := (hex (f₁ p)).1 hp.2
    change validRepresentative p (f p)
    unfold f
    rw [dite_eq_left hw]
    exact Classical.choose_spec hw
  have hV (i : ι) : IsOpen (V i) ∧ V i ⊆ U₁ i :=
    ⟨S_4_3_ray_common_target_comparison_v2.join_overlap_open hChart hc (fun i => (hV₁ i).1) (fun l => (hW₂ l).1) hf₁ i,
      fun _ hy => (hV₁ i).2 hy.1⟩
  have hpGraph {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} {t : S_4_3_ray_common_target_comparison_v2.AtlasPoint ν} (hp : p.2 ∈ V₁ p.1) :
      AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁ f₁ p t ↔ AtlasSame O₃ φ₃ (f₁ p) t :=
    S_4_3_ray_common_target_comparison_v2.join_graph_at ha hc (fun i => (hV₁ i).2) hf₁ hp
  have hbGraph {t : S_4_3_ray_common_target_comparison_v2.AtlasPoint ν} {q : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ} (ht : t.2 ∈ W₂ t.1) :
      AtlasMapsTo O₃ φ₃ O₂ φ₂ W₂ bk₂ t q ↔ AtlasSame O₂ φ₂ (bk₂ t) q :=
    S_4_3_ray_common_target_comparison_v2.join_graph_at hc hb (fun i => (hW₂ i).2) hb₂ ht
  have hBack {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} {t : S_4_3_ray_common_target_comparison_v2.AtlasPoint ν} (hp : p.2 ∈ V p.1)
      (ht : t.2 ∈ W₂ t.1) (hs : AtlasSame O₃ φ₃ (f₁ p) t) :
      AtlasSame O₂ φ₂ (bk₂ t) (f p) := by
    have he := S_4_3_ray_common_target_comparison_v2.join_same_trans hc (hSelect p hp).2 hs
    exact (hbGraph ht).1 ((hInv₂ (f p) t).1
      ((S_4_3_ray_common_target_comparison_v2.join_graph_at hb hc (fun j => (hV₂ j).2) hf₂ (hSelect p hp).1).2 he))
  refine ⟨f,hV,⟨?_,?_⟩,hSelect,?_⟩
  · intro p p' hp hp' hSame
    obtain ⟨t,ht,hWt⟩ := hp.2
    have hImage := hf₁.1 p p' hp.1 hp'.1 hSame
    exact S_4_3_ray_common_target_comparison_v2.join_same_trans hb (S_4_3_ray_common_target_comparison_v2.join_same_symm hb (hBack hp hWt ht))
      (hBack hp' hWt (S_4_3_ray_common_target_comparison_v2.join_same_trans hc (S_4_3_ray_common_target_comparison_v2.join_same_symm hc hImage) ht))
  · intro p hp
    obtain ⟨t,ht,hWt⟩ := hp.2
    obtain ⟨j,hj⟩ := hb₂.2 t hWt
    let θ := fun y => atlasCoord φ₃ (f₁ (p.1,y)) t.1
    have hθ := S_4_3_ray_common_target_comparison_v2.join_map_chart hChart hc hf₁ hp.1 ht.1
    have hθ0 : θ p.2 = t.2 := ht.2
    have htend : Tendsto θ (𝓝 p.2) (𝓝 t.2) := by
      rw [← hθ0]
      exact hθ.2.continuousAt.tendsto
    have hWn : ∀ᶠ y in 𝓝 t.2, y ∈ W₂ t.1 := (hW₂ t.1).1.mem_nhds hWt
    have hNear : ∀ᶠ y in 𝓝 p.2,
        AtlasInChart O₂ (bk₂ (t.1,θ y)) j ∧ AtlasSame O₂ φ₂ (bk₂ (t.1,θ y)) (f (p.1,y)) := by
      have hVn : ∀ᶠ y in 𝓝 p.2, y ∈ V p.1 := (hV p.1).1.mem_nhds hp
      filter_upwards [hVn,hθ.1,htend.eventually hWn,htend.eventually hj.1] with y hy hch hw hj'
      exact ⟨hj',hBack hy hw ⟨hch,rfl⟩⟩
    have hNearEq :
        (fun y => atlasCoord φ₂ (f (p.1,y)) j) =ᶠ[𝓝 p.2]
          fun y => atlasCoord φ₂ (bk₂ (t.1,θ y)) j :=
      hNear.mono fun _ h => (S_4_3_ray_common_target_comparison_v2.join_same_read hb h.2 h.1).2.symm
    have hd : DifferentiableAt ℂ (fun u => atlasCoord φ₂ (bk₂ (t.1,u)) j) (θ p.2) := by
      rw [hθ0]
      exact hj.2
    exact ⟨j,hNear.mono (fun _ h => (S_4_3_ray_common_target_comparison_v2.join_same_read hb h.2 h.1).1),
      (hd.comp p.2 hθ.2).congr_of_eventuallyEq hNearEq⟩
  · intro p q
    constructor
    · rintro ⟨p₀,hp,hp₀,hq⟩
      let t := f₁ p₀
      obtain ⟨l,hl⟩ := hf₁.2 p₀ hp₀.1
      have hU : t.2 ∈ U₃ t.1 := (hc.2.1 _ l).2 hl.1.self_of_nhds
      exact ⟨t,⟨p₀,hp,hp₀.1,S_4_3_ray_common_target_comparison_v2.join_same_refl hc hU⟩,
        ⟨f p₀,S_4_3_ray_common_target_comparison_v2.join_same_symm hb hq,(hSelect p₀ hp₀).1,(hSelect p₀ hp₀).2⟩⟩
    · rintro ⟨t,⟨p₀,hp,hp₀,ht₁⟩,h₂⟩
      obtain ⟨t₀,ht₀,hWt₀,hbk⟩ := (hInv₂ q t).1 h₂
      have ht' := S_4_3_ray_common_target_comparison_v2.join_same_trans hc ht₁ ht₀
      have hp₀' : p₀.2 ∈ V p₀.1 := ⟨hp₀,⟨t₀,ht',hWt₀⟩⟩
      exact ⟨p₀,hp,hp₀',S_4_3_ray_common_target_comparison_v2.join_same_trans hb (S_4_3_ray_common_target_comparison_v2.join_same_symm hb (hBack hp₀' hWt₀ ht')) hbk⟩

theorem S_4_3_ray_common_target_comparison_v2.join_matrix_product_diff {A B : S_4_3_ray_common_target_comparison_v2.ChartCoord → Matrix (Fin 6) (Fin 6) ℂ}
    {y : S_4_3_ray_common_target_comparison_v2.ChartCoord} (hA : ∀ l k, DifferentiableAt ℂ (fun u => A u l k) y)
    (hB : ∀ l k, DifferentiableAt ℂ (fun u => B u l k) y) (l k : Fin 6) :
    DifferentiableAt ℂ (fun u => (A u * B u) l k) y := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun m _ => (hA l m).fun_mul (hB m k)

theorem S_4_3_ray_common_target_comparison_v2.join_isomorphism_enrichment
    (hChart : T_4_2_ray_atlas_chart) (hGlue : T_4_3_glue_ray_bundle_comparison)
    (hAlg : T_4_3_ray_fiber_map_algebra) (hInv : T_matrix_inv_differentiableAt)
    {Λ : ℂ} {ι κ ν : Type}
    {U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁}
    {U₂ O₂ φ₂ α₂ c₂ Q₂ G₂ H₂ I₂ Y₂ T₂}
    {U₃ O₃ φ₃ α₃ c₃ Q₃ G₃ H₃ I₃ Y₃ T₃}
    {V V₁ V₂ B₁ B₂}
    {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    {f₁ : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν} {f₂ : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν}
    (hData₁ : IsRayData (ι := ι) Λ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁)
    (hData₂ : IsRayData (ι := κ) Λ U₂ O₂ φ₂ α₂ c₂ Q₂ G₂ H₂ I₂ Y₂ T₂)
    (hData₃ : IsRayData (ι := ν) Λ U₃ O₃ φ₃ α₃ c₃ Q₃ G₃ H₃ I₃ Y₃ T₃)
    (hV : ∀ i, IsOpen (V i) ∧ V i ⊆ U₁ i)
    (hV₂ : ∀ j, IsOpen (V₂ j) ∧ V₂ j ⊆ U₂ j)
    (hSub : ∀ i, V i ⊆ V₁ i)
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hf₁ : IsAtlasMapOn O₁ φ₁ O₃ φ₃ V₁ f₁)
    (hf₂ : IsAtlasMapOn O₂ φ₂ O₃ φ₃ V₂ f₂)
    (hSelect : ∀ p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι, p.2 ∈ V p.1 →
      (f p).2 ∈ V₂ (f p).1 ∧ AtlasSame O₃ φ₃ (f₂ (f p)) (f₁ p))
    (hCont₁ : ∀ i y m, y ∈ V₁ i → AtlasInChart O₃ (f₁ (i,y)) m →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v,
        α₃ m (atlasCoord φ₃ (f₁ (i,y)) m)
          (fderiv ℂ (fun u => atlasCoord φ₃ (f₁ (i,u)) m) y v) = μ * α₁ i y v)
    (hCont₂ : ∀ j y m, y ∈ V₂ j → AtlasInChart O₃ (f₂ (j,y)) m →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v,
        α₃ m (atlasCoord φ₃ (f₂ (j,y)) m)
          (fderiv ℂ (fun u => atlasCoord φ₃ (f₂ (j,u)) m) y v) = μ * α₂ j y v)
    (hB₁ : IsRayBundleComparisonOn O₁ φ₁ O₃ φ₃ G₁ H₁ I₁ Y₁ T₁ G₃ H₃ I₃ Y₃ T₃ V₁ f₁ B₁)
    (hB₂ : IsRayBundleComparisonOn O₂ φ₂ O₃ φ₃ G₂ H₂ I₂ Y₂ T₂ G₃ H₃ I₃ Y₃ T₃ V₂ f₂ B₂) :
    (∀ i y j, y ∈ V i → AtlasInChart O₂ (f (i,y)) j → ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v,
      α₂ j (atlasCoord φ₂ (f (i,y)) j)
        (fderiv ℂ (fun u => atlasCoord φ₂ (f (i,u)) j) y v) = μ * α₁ i y v) ∧
    ∃ B, IsRayBundleComparisonOn O₁ φ₁ O₂ φ₂ G₁ H₁ I₁ Y₁ T₁ G₂ H₂ I₂ Y₂ T₂ V f B := by
  let ha := hData₁.1.1
  let hb := hData₂.1.1
  let hc := hData₃.1.1
  let Patch := ι × κ × ν
  let i : Patch → ι := Prod.fst
  let j : Patch → κ := fun a => a.2.1
  let l : Patch → ν := fun a => a.2.2
  let w (a : Patch) (y : S_4_3_ray_common_target_comparison_v2.ChartCoord) := atlasCoord φ₂ (f (i a,y)) (j a)
  let D (a : Patch) : Set S_4_3_ray_common_target_comparison_v2.ChartCoord :=
    {y | y ∈ V (i a) ∧ AtlasInChart O₂ (f (i a,y)) (j a) ∧
      w a y ∈ V₂ (j a) ∧ AtlasInChart O₃ (f₁ (i a,y)) (l a)}
  let C (a : Patch) (y : S_4_3_ray_common_target_comparison_v2.ChartCoord) := (B₁ (i a) (l a) y)⁻¹ * B₂ (j a) (l a) (w a y)
  have hPatchRead {a : Patch} {y : S_4_3_ray_common_target_comparison_v2.ChartCoord} (hy : y ∈ D a) :
      IsAtlasHolAt O₂ φ₂ (fun u => f (i a,u)) y (j a) :=
    S_4_3_ray_common_target_comparison_v2.join_map_chart hChart hb hf hy.1 hy.2.1
  have hPatchSame {a : Patch} {y : S_4_3_ray_common_target_comparison_v2.ChartCoord} (hy : y ∈ D a) :
      AtlasSame O₃ φ₃ (f₂ (j a,w a y)) (f₁ (i a,y)) := by
    have hsel := hSelect (i a,y) hy.1
    have hQ : AtlasSame O₂ φ₂ (f (i a,y)) (j a,w a y) := ⟨hy.2.1,rfl⟩
    exact S_4_3_ray_common_target_comparison_v2.join_same_trans hc (hf₂.1 _ _ hy.2.2.1 hsel.1 (S_4_3_ray_common_target_comparison_v2.join_same_symm hb hQ)) hsel.2
  have hPatchMid {a : Patch} {y : S_4_3_ray_common_target_comparison_v2.ChartCoord} (hy : y ∈ D a) :
      AtlasInChart O₃ (f₂ (j a,w a y)) (l a) ∧
      atlasCoord φ₃ (f₁ (i a,y)) (l a) = atlasCoord φ₃ (f₂ (j a,w a y)) (l a) :=
    S_4_3_ray_common_target_comparison_v2.join_same_read hc (S_4_3_ray_common_target_comparison_v2.join_same_symm hc (hPatchSame hy)) hy.2.2.2
  have hD (a : Patch) : IsOpen (D a) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have h : y ∈ D a := hy
    have hVN : ∀ᶠ u in 𝓝 y, u ∈ V (i a) := (hV _).1.mem_nhds h.1
    have hVN₂ : ∀ᶠ u in 𝓝 y, w a u ∈ V₂ (j a) :=
      (hPatchRead h).2.continuousAt.tendsto.eventually ((hV₂ _).1.mem_nhds h.2.2.1)
    have hMid := S_4_3_ray_common_target_comparison_v2.join_map_chart hChart hc hf₁ (hSub _ h.1) h.2.2.2
    filter_upwards [hVN,(hPatchRead h).1,hVN₂,hMid.1] with u hv hj hw hl
    exact ⟨hv,hj,hw,hl⟩
  have hPointPatch {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} (hp : p.2 ∈ V p.1) :
      ∃ a : Patch, i a = p.1 ∧ j a = (f p).1 ∧ p.2 ∈ D a := by
    obtain ⟨m,hm⟩ := hf₁.2 p (hSub _ hp)
    have hQ : AtlasSame O₂ φ₂ (f p) (f p) := S_4_3_ray_common_target_comparison_v2.join_same_refl hb ((hV₂ _).2 (hSelect p hp).1)
    refine ⟨(p.1,(f p).1,m),rfl,rfl,hp,hQ.1,?_,hm.1.self_of_nhds⟩
    change atlasCoord φ₂ (f p) (f p).1 ∈ V₂ (f p).1
    have hCoord : atlasCoord φ₂ (f p) (f p).1 = (f p).2 := hQ.2
    rw [hCoord]
    exact (hSelect p hp).1
  have hPatchContact {a : Patch} {y : S_4_3_ray_common_target_comparison_v2.ChartCoord} (hy : y ∈ D a) :
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v,
        α₂ (j a) (w a y) (fderiv ℂ (w a) y v) = μ * α₁ (i a) y v := by
    have hW := hPatchRead hy
    have hNear : ∀ᶠ u in 𝓝 y, u ∈ D a := (hD a).mem_nhds hy
    let P := fun u => atlasCoord φ₃ (f₁ (i a,u)) (l a)
    let Q := fun u => atlasCoord φ₃ (f₂ (j a,u)) (l a)
    have hEq : Q ∘ w a =ᶠ[𝓝 y] P :=
      hNear.mono fun _ hu => (hPatchMid hu).2.symm
    have hQ := (S_4_3_ray_common_target_comparison_v2.join_map_chart hChart hc hf₂ hy.2.2.1 (hPatchMid hy).1).2
    have hDChain (v : S_4_3_ray_common_target_comparison_v2.ChartCoord) :
        fderiv ℂ P y v = fderiv ℂ Q (w a y) (fderiv ℂ (w a) y v) := by
      rw [← ContinuousLinearMap.comp_apply, ← (hQ.hasFDerivAt.comp y hW.2.hasFDerivAt).fderiv,
        hEq.fderiv_eq]
    obtain ⟨μ₁,hμ₁,h₁⟩ := hCont₁ (i a) y (l a) (hSub _ hy.1) hy.2.2.2
    obtain ⟨μ₂,hμ₂,h₂⟩ := hCont₂ (j a) (w a y) (l a) hy.2.2.1 (hPatchMid hy).1
    refine ⟨μ₁/μ₂,div_ne_zero hμ₁ hμ₂,?_⟩
    intro v
    have hEqCur := h₁ v
    change α₃ (l a) (P y) (fderiv ℂ P y v) = _ at hEqCur
    rw [hDChain v] at hEqCur
    have hCoord : P y = Q (w a y) := (hPatchMid hy).2
    rw [hCoord] at hEqCur
    change α₃ (l a) (Q (w a y)) (fderiv ℂ Q (w a y) (fderiv ℂ (w a) y v)) = _ at hEqCur
    rw [h₂ (fderiv ℂ (w a) y v)] at hEqCur
    rw [div_mul_eq_mul_div,eq_div_iff hμ₂,mul_comm]
    exact hEqCur
  constructor
  · intro k y k' hy hk'
    obtain ⟨a,ha₀,_,hay⟩ := hPointPatch (p := (k,y)) hy
    change i a = k at ha₀
    obtain ⟨μ,hμ,hPatch⟩ := hPatchContact hay
    have hBase : AtlasInChart O₂ (f (i a,y)) k' := by rw [ha₀]; exact hk'
    have h' := hChart S_4_3_ray_common_target_comparison_v2.ChartCoord κ 5 U₂ O₂ φ₂ (fun u => f (i a,u)) y k' (j a)
      hb (hPatchRead hay) hBase
    let W := fun u => atlasCoord φ₂ (f (i a,u)) k'
    have hEq : W =ᶠ[𝓝 y] φ₂ (j a) k' ∘ w a := h'.2
    have hOverlap : AtlasSame O₂ φ₂ (j a,w a y) (k',W y) :=
      S_4_3_ray_common_target_comparison_v2.join_same_trans hb (S_4_3_ray_common_target_comparison_v2.join_same_symm hb
        (show AtlasSame O₂ φ₂ (f (i a,y)) (j a,w a y) from ⟨hay.2.1,rfl⟩))
        ⟨hBase,rfl⟩
    let hC := hData₂.1.2.1
    have hCN : c₂ (j a) k' (w a y) ≠ 0 := by
      have hBack := hb.2.2.2.2.1 _ _ hOverlap.1
      have hProd := hC.1.2.2 _ _ (j a) _ hOverlap.1 hBack
      rw [hC.1.2.1 _ _ ((hb.2.1 _ _).2 hOverlap.1)] at hProd
      intro hz
      rw [hz,mul_zero] at hProd
      exact zero_ne_one hProd
    have hTransD := (hb.2.2.2.1 (j a) k').differentiableAt
      ((hb.2.1 (j a) k').1.mem_nhds hOverlap.1)
    refine ⟨c₂ (j a) k' (w a y) * μ,mul_ne_zero hCN hμ,?_⟩
    intro v
    rw [← ha₀]
    change α₂ k' (W y) (fderiv ℂ W y v) = _
    rw [hEq.self_of_nhds, hEq.fderiv_eq,
      (hTransD.hasFDerivAt.comp y (hPatchRead hay).2.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    exact (hC.2.2.2.2 _ _ _ hOverlap.1 _).trans (by rw [hPatch v,mul_assoc])
  · have hLocal (a : Patch) (y : S_4_3_ray_common_target_comparison_v2.ChartCoord) (hy : y ∈ D a) :
        DifferentiableAt ℂ (w a) y ∧ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i a,y) (j a,w a y) ∧
        (∀ r s, DifferentiableAt ℂ (fun u => C a u r s) y) ∧
        IsRayFiberMap (C a y) (H₂ (j a) (w a y)) (H₁ (i a) y)
          (I₂ (j a) (w a y)) (Y₂ (j a) (w a y)) (T₂ (j a) (w a y))
          (I₁ (i a) y) (Y₁ (i a) y) (T₁ (i a) y) := by
      have hW := hPatchRead hy
      have hMid := hPatchMid hy
      have hF₁ := hB₁.2.2 (i a) (l a) y (hSub _ hy.1) hy.2.2.2
      have hF₂ := hB₂.2.2 (j a) (l a) (w a y) hy.2.2.1 hMid.1
      dsimp only at hF₁ hF₂
      rw [← hMid.2] at hF₂
      refine ⟨hW.2,(S_4_3_ray_common_target_comparison_v2.join_graph_at ha hb (fun i => (hV i).2) hf hy.1).2 ⟨hy.2.1,rfl⟩,
        ?_,hAlg.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF₂ (hAlg.1 _ _ _ _ _ _ _ _ _ hF₁)⟩
      have hNear : ∀ᶠ u in 𝓝 y, u ∈ D a := (hD a).mem_nhds hy
      have hNear₁ : ∀ᶠ u in 𝓝 y, u ∈ V₁ (i a) ∧ AtlasInChart O₃ (f₁ (i a,u)) (l a) :=
        hNear.mono fun _ hu => ⟨hSub _ hu.1,hu.2.2.2⟩
      have hNear₂ : ∀ᶠ u in 𝓝 (w a y), u ∈ V₂ (j a) ∧ AtlasInChart O₃ (f₂ (j a,u)) (l a) :=
        (show ∀ᶠ u in 𝓝 (w a y), u ∈ V₂ (j a) from (hV₂ _).1.mem_nhds hy.2.2.1).and
          (S_4_3_ray_common_target_comparison_v2.join_map_chart hChart hc hf₂ hy.2.2.1 hMid.1).1
      have hB₁d (r s : Fin 6) := (hB₁.1 (i a) (l a) r s).differentiableAt hNear₁
      have hB₂d (r s : Fin 6) := ((hB₂.1 (j a) (l a) r s).differentiableAt hNear₂).comp y hW.2
      exact S_4_3_ray_common_target_comparison_v2.join_matrix_product_diff
        (hInv S_4_3_ray_common_target_comparison_v2.ChartCoord (Fin 6) (B₁ (i a) (l a)) y hB₁d hF₁.2.1) hB₂d
    have hPair (a b : Patch) (y y' : S_4_3_ray_common_target_comparison_v2.ChartCoord) (hy : y ∈ D a) (hy' : y' ∈ D b)
        (hs : AtlasSame O₁ φ₁ (i a,y) (i b,y')) :
        AtlasSame O₂ φ₂ (j a,w a y) (j b,w b y') ∧
          C b y' * G₂ (j a) (j b) (w a y) = G₁ (i a) (i b) y * C a y := by
      have hF := hf.1 (i a,y) (i b,y') hy.1 hy'.1 hs
      have ht : AtlasSame O₂ φ₂ (j a,w a y) (j b,w b y') :=
        S_4_3_ray_common_target_comparison_v2.join_same_trans hb (S_4_3_ray_common_target_comparison_v2.join_same_symm hb
          (show AtlasSame O₂ φ₂ (f (i a,y)) (j a,w a y) from ⟨hy.2.1,rfl⟩))
          (S_4_3_ray_common_target_comparison_v2.join_same_trans hb hF ⟨hy'.2.1,rfl⟩)
      have hM := hB₁.2.1 (i a) (i b) (l a) (l b) y y'
        (hSub _ hy.1) (hSub _ hy'.1) hs hy.2.2.2 hy'.2.2.2
      have hN := hB₂.2.1 (j a) (j b) (l a) (l b) (w a y) (w b y')
        hy.2.2.1 hy'.2.2.1 ht (hPatchMid hy).1 (hPatchMid hy').1
      rw [← (hPatchMid hy).2] at hN
      let A₁ := B₁ (i a) (l a) y
      let A₂ := B₁ (i b) (l b) y'
      let B₁' := B₂ (j a) (l a) (w a y)
      let B₂' := B₂ (j b) (l b) (w b y')
      let G := G₃ (l a) (l b) (atlasCoord φ₃ (f₁ (i a,y)) (l a))
      have hu₁ : IsUnit A₁.det := isUnit_iff_ne_zero.2
        (hB₁.2.2 (i a) (l a) y (hSub _ hy.1) hy.2.2.2).2.1
      have hu₂ : IsUnit A₂.det := isUnit_iff_ne_zero.2
        (hB₁.2.2 (i b) (l b) y' (hSub _ hy'.1) hy'.2.2.2).2.1
      change A₂ * G₁ (i a) (i b) y = G * A₁ at hM
      change B₂' * G₂ (j a) (j b) (w a y) = G * B₁' at hN
      refine ⟨ht,?_⟩
      change A₂⁻¹ * B₂' * G₂ (j a) (j b) (w a y) =
        G₁ (i a) (i b) y * (A₁⁻¹ * B₁')
      calc
        _ = A₂⁻¹ * (G * B₁') := by rw [Matrix.mul_assoc,hN]
        _ = A₂⁻¹ * (G * A₁ * (A₁⁻¹ * B₁')) := by
          rw [Matrix.mul_assoc G,Matrix.mul_nonsing_inv_cancel_left _ _ hu₁]
        _ = _ := by
          rw [← hM,← Matrix.mul_assoc A₂⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ hu₂]
    have hCoverage (k : ι) (y : S_4_3_ray_common_target_comparison_v2.ChartCoord) (hy : y ∈ V k) :
        ∃ a : Patch, AtlasPatchContains O₁ φ₁ i D a (k,y) := by
      obtain ⟨a,ha₀,_,hay⟩ := hPointPatch (p := (k,y)) hy
      have hY : AtlasSame O₁ φ₁ (k,y) (k,y) := S_4_3_ray_common_target_comparison_v2.join_same_refl ha ((hV k).2 hy)
      change i a = k at ha₀
      refine ⟨a,?_⟩
      change AtlasInChart O₁ (k,y) (i a) ∧ atlasCoord φ₁ (k,y) (i a) ∈ D a
      rw [ha₀]
      have hCoord : atlasCoord φ₁ (k,y) k = y := hY.2
      exact ⟨hY.1,by rw [hCoord]; exact hay⟩
    obtain ⟨B,hB,_⟩ := hGlue ι κ Patch U₁ O₁ φ₁ G₁ H₁ I₁ Y₁ T₁ U₂ O₂ φ₂ G₂ H₂ I₂ Y₂ T₂
      V f i j D w C ha hb hData₁.2.1 hData₂.2.1 hData₁.2.2.1 hData₂.2.2.1
      hData₁.2.2.2.1 hData₂.2.2.2.1 hData₁.2.2.2.2.1 hData₂.2.2.2.2.1
      (fun k => (hV k).1) hf hD hLocal hPair hCoverage
    exact ⟨B,hB⟩

theorem S_4_3_ray_common_target_comparison_v2.join_image_unique {ι κ : Type} {U O φ U' O' φ' V}
    {f : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (ha : IsHoloAtlas 5 U O φ) (hb : IsHoloAtlas 5 U' O' φ')
    (hf : IsAtlasMapOn O φ O' φ' V f)
    {p : S_4_3_ray_common_target_comparison_v2.AtlasPoint ι} {q q' : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    (hq : AtlasMapsTo O φ O' φ' V f p q) (hq' : AtlasMapsTo O φ O' φ' V f p q') :
    AtlasSame O' φ' q q' := by
  obtain ⟨r,hr,hV,he⟩ := hq
  obtain ⟨r',hr',hV',he'⟩ := hq'
  have hrr := S_4_3_ray_common_target_comparison_v2.join_same_trans ha (S_4_3_ray_common_target_comparison_v2.join_same_symm ha hr) hr'
  exact S_4_3_ray_common_target_comparison_v2.join_same_trans hb (S_4_3_ray_common_target_comparison_v2.join_same_symm hb he)
    (S_4_3_ray_common_target_comparison_v2.join_same_trans hb (hf.1 r r' hV hV' hrr) he')

theorem S_4_3_ray_common_target_comparison_v2.join_onto_ruling_coordinates {κ ν : Type} {U₂ O₂ φ₂ U₃ O₃ φ₃ V₂}
    {f₂ : S_4_3_ray_common_target_comparison_v2.AtlasPoint κ → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν}
    {Q₂ : Bool → Bool → ℂ × ℂ → S_4_3_ray_common_target_comparison_v2.AtlasPoint κ}
    {Q₃ : Bool → Bool → ℂ × ℂ → S_4_3_ray_common_target_comparison_v2.AtlasPoint ν}
    (hb : IsHoloAtlas 5 U₂ O₂ φ₂) (hc : IsHoloAtlas 5 U₃ O₃ φ₃)
    (hf₂ : IsAtlasMapOn O₂ φ₂ O₃ φ₃ V₂ f₂)
    (hemb : IsSkyEmbedding O₃ φ₃ Q₃)
    (r s : Bool → ℂ → Bool × ℂ)
    (hMaps : ∀ a b z, AtlasMapsTo O₂ φ₂ O₃ φ₃ V₂ f₂ (Q₂ a b z)
      (Q₃ (r a z.1).1 (s b z.2).1 ((r a z.1).2,(s b z.2).2)))
    (hOnto : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₂ φ₂ O₃ φ₃ V₂ f₂ (Q₂ a' b' z') (Q₃ a b z)) :
    ∃ (r' s' : Bool → ℂ → Bool × ℂ),
      (∀ a z, P1Same (r (r' a z).1 (r' a z).2).1 (r (r' a z).1 (r' a z).2).2 a z) ∧
      (∀ b z, P1Same (s (s' b z).1 (s' b z).2).1 (s (s' b z).1 (s' b z).2).2 b z) := by
  classical
  have hr : ∀ (a : Bool) (z : ℂ), ∃ (u : Bool) (v : ℂ), P1Same (r u v).1 (r u v).2 a z := by
    intro a z
    obtain ⟨a',b',z',h⟩ := hOnto a false (z,0)
    have he := S_4_3_ray_common_target_comparison_v2.join_image_unique hb hc hf₂ (hMaps a' b' z') h
    exact ⟨a',z'.1,(hemb.1 _ _ _ _ _ _ he).1⟩
  have hs : ∀ (b : Bool) (z : ℂ), ∃ (u : Bool) (v : ℂ), P1Same (s u v).1 (s u v).2 b z := by
    intro b z
    obtain ⟨a',b',z',h⟩ := hOnto false b (0,z)
    have he := S_4_3_ray_common_target_comparison_v2.join_image_unique hb hc hf₂ (hMaps a' b' z') h
    exact ⟨b',z'.2,(hemb.1 _ _ _ _ _ _ he).2⟩
  choose u v huv using hr
  choose u' v' huv' using hs
  exact ⟨fun a z => (u a z,v a z),fun b z => (u' b z,v' b z),huv,huv'⟩

theorem S_4_3_ray_common_target_comparison_v2
    (hChart : T_4_2_ray_atlas_chart) (hGlue : T_4_3_glue_ray_bundle_comparison)
    (hAlg : T_4_3_ray_fiber_map_algebra) (hInv : T_matrix_inv_differentiableAt) :
    T_4_3_ray_common_target_comparison := by
  intro Λ ι κ ν S₁ S₂ S₃ hS₁ hS₂ hS₃ h₁ h₂ hC₁ hC₂ hBase₁ hBase₂ hOnto₁ hOnto₂
  rcases S₁ with ⟨U₁,O₁,φ₁,α₁,c₁,Q₁,G₁,H₁,I₁,Y₁,T₁⟩
  rcases S₂ with ⟨U₂,O₂,φ₂,α₂,c₂,Q₂,G₂,H₂,I₂,Y₂,T₂⟩
  rcases S₃ with ⟨U₃,O₃,φ₃,α₃,c₃,Q₃,G₃,H₃,I₃,Y₃,T₃⟩
  rcases h₁ with ⟨ψ₁,V₁,W₁,f₁,bk₁,B₁⟩
  rcases h₂ with ⟨ψ₂,V₂,W₂,f₂,bk₂,B₂⟩
  change IsRayObject Λ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁ at hS₁
  change IsRayObject Λ U₂ O₂ φ₂ α₂ c₂ Q₂ G₂ H₂ I₂ Y₂ T₂ at hS₂
  change IsRayObject Λ U₃ O₃ φ₃ α₃ c₃ Q₃ G₃ H₃ I₃ Y₃ T₃ at hS₃
  change ψ₁ =ᶠ[𝓝 (0 : MPt)] id at hBase₁
  change ψ₂ =ᶠ[𝓝 (0 : MPt)] id at hBase₂
  change (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, ∃ a' b' z',
    AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁ f₁ (Q₁ x a' b' z') (Q₃ (ψ₁ x) a b z)) at hOnto₁
  change (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, ∃ a' b' z',
    AtlasMapsTo O₂ φ₂ O₃ φ₃ V₂ f₂ (Q₂ x a' b' z') (Q₃ (ψ₂ x) a b z)) at hOnto₂
  let ha := hS₁.1.1.1
  let hb := hS₂.1.1.1
  let hc := hS₃.1.1.1
  rcases hC₁ with ⟨_,_,_,hV₁,hW₁,hf₁,hb₁,hInv₁,hBack₁,hContact₁,hMap₁,hBd₁,hBT₁,hB₁⟩
  rcases hC₂ with ⟨_,_,_,hV₂,hW₂,hf₂,hb₂,hInv₂,hBack₂,hContact₂,hMap₂,hBd₂,hBT₂,hB₂⟩
  let V := fun i => {y | y ∈ V₁ i ∧ AtlasIn O₃ φ₃ W₂ (f₁ (i,y))}
  let W := fun j => {y | y ∈ V₂ j ∧ AtlasIn O₃ φ₃ W₁ (f₂ (j,y))}
  obtain ⟨f,hV,hf,hSelect,hGraph⟩ := S_4_3_ray_common_target_comparison_v2.join_forward hChart ha hb hc hV₁.1 hV₂.1 hW₂.1 hf₁ hf₂ hb₂
    (fun p q => ⟨hInv₂ p q,hBack₂ p q⟩)
  obtain ⟨bk,hW,hbk,_,hGraph'⟩ := S_4_3_ray_common_target_comparison_v2.join_forward hChart hb ha hc hV₂.1 hV₁.1 hW₁.1 hf₂ hf₁ hb₁
    (fun p q => ⟨hInv₁ p q,hBack₁ p q⟩)
  have hVsub : ∀ i, V i ⊆ V₁ i := fun _ _ hy => hy.1
  have hv : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a b z, p = Q₁ 0 a b z} := by
    refine ⟨hV,?_⟩
    rintro p ⟨a,b,z,rfl⟩
    obtain ⟨r,s,hR⟩ := hMap₁.self_of_nhds
    have h0 : ψ₁ 0 = 0 := hBase₁.self_of_nhds
    have h0' : ψ₂ 0 = 0 := hBase₂.self_of_nhds
    have hOnto := hOnto₂.self_of_nhds
    rw [h0'] at hOnto
    have hh := hR a b z
    rw [h0] at hh
    obtain ⟨a',b',z',hq⟩ := hOnto (r a z.1).1 (s b z.2).1 ((r a z.1).2,(s b z.2).2)
    obtain ⟨t,ht,hVT,_⟩ := (hGraph _ _).2 ⟨_,hh,hq⟩
    exact ⟨t,ht,hVT⟩
  have hw : IsAtlasNbhd U₂ O₂ φ₂ W {p | ∃ a b z, p = Q₂ 0 a b z} := by
    refine ⟨hW,?_⟩
    rintro p ⟨a,b,z,rfl⟩
    obtain ⟨r,s,hR⟩ := hMap₂.self_of_nhds
    have h0 : ψ₂ 0 = 0 := hBase₂.self_of_nhds
    have h0' : ψ₁ 0 = 0 := hBase₁.self_of_nhds
    have hOnto := hOnto₁.self_of_nhds
    rw [h0'] at hOnto
    have hh := hR a b z
    rw [h0] at hh
    obtain ⟨a',b',z',hq⟩ := hOnto (r a z.1).1 (s b z.2).1 ((r a z.1).2,(s b z.2).2)
    obtain ⟨t,ht,hVT,_⟩ := (hGraph' _ _).2 ⟨_,hh,hq⟩
    exact ⟨t,ht,hVT⟩
  have hBack p q : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q ↔ AtlasMapsTo O₂ φ₂ O₁ φ₁ W bk q p := by
    rw [hGraph,hGraph']
    exact exists_congr fun _ => and_comm
  have hSkies : ∀ᶠ x in 𝓝 (0 : MPt), ∃ (r s : Bool → ℂ → Bool × ℂ), ∀ a b z,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (Q₁ x a b z)
        (Q₂ x (r a z.1).1 (s b z.2).1 ((r a z.1).2,(s b z.2).2)) := by
    have hS := hS₃.1.1.2.2.2
    filter_upwards [hMap₁,hMap₂,hOnto₂,hBase₁,hBase₂,hS] with x hx₁ hx₂ hOnto hxB₁ hxB₂ hSky
    have hEq₁ : ψ₁ x = x := hxB₁
    have hEq₂ : ψ₂ x = x := hxB₂
    rw [hEq₁] at hx₁
    rw [hEq₂] at hx₂ hOnto
    obtain ⟨r₁,s₁,hR₁⟩ := hx₁
    obtain ⟨r₂,s₂,hR₂⟩ := hx₂
    obtain ⟨u,v,hu,hv⟩ := S_4_3_ray_common_target_comparison_v2.join_onto_ruling_coordinates hb hc hf₂ hSky.2.1 r₂ s₂ hR₂ hOnto
    refine ⟨fun a z => u (r₁ a z).1 (r₁ a z).2,fun b z => v (s₁ b z).1 (s₁ b z).2,?_⟩
    intro a b z
    let R := r₁ a z.1
    let S := s₁ b z.2
    let P := u R.1 R.2
    let Q := v S.1 S.2
    have hCmp := hSky.1 (r₂ P.1 P.2).1 (s₂ Q.1 Q.2).1 ((r₂ P.1 P.2).2,(s₂ Q.1 Q.2).2)
      R.1 S.1 (R.2,S.2) ⟨hu R.1 R.2,hv S.1 S.2⟩
    obtain ⟨q,hq,hVq,he⟩ := hR₂ P.1 Q.1 (P.2,Q.2)
    exact (hGraph _ _).2 ⟨_,hR₁ a b z,⟨q,hq,hVq,S_4_3_ray_common_target_comparison_v2.join_same_trans hc he hCmp⟩⟩
  obtain ⟨hContact,B,hBundle⟩ := S_4_3_ray_common_target_comparison_v2.join_isomorphism_enrichment hChart hGlue hAlg hInv
    hS₁.1 hS₂.1 hS₃.1 hV hV₂.1 hVsub hf hf₁ hf₂ hSelect hContact₁ hContact₂
    ⟨hBd₁,hBT₁,hB₁⟩ ⟨hBd₂,hBT₂,hB₂⟩
  refine ⟨(id,V,W,f,bk,B),?_,EventuallyEq.rfl⟩
  exact ⟨analyticAt_id,rfl,hasFDerivAt_id (0 : MPt),hv,hw,hf,hbk,
    fun p q => (hBack p q).1,fun p q => (hBack p q).2,
    hContact,hSkies,hBundle.1,hBundle.2.1,hBundle.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
