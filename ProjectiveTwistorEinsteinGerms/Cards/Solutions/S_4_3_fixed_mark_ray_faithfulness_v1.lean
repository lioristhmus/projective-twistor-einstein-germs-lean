module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_ray_faithfulness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_point_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_near_sky_chart_union
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_vertical_ray_rigidity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem faithfulness_symm {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm,he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem faithfulness_trans {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (g : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hg,hf⟩ := g
  obtain ⟨hmem,hco⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨hmem,hco.symm.trans (by rwa [he])⟩

private theorem faithfulness_map_source {ι κ : Type} {U O φ O' φ' V f}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q : ι × (Fin 5 → ℂ)} {r : κ × (Fin 5 → ℂ)}
    (h : AtlasSame O φ p q) :
    AtlasMapsTo O φ O' φ' V f p r ↔ AtlasMapsTo O φ O' φ' V f q r := by
  constructor
  · rintro ⟨s,hs,hV,ht⟩
    exact ⟨s,faithfulness_trans ha (faithfulness_symm ha h) hs,hV,ht⟩
  · rintro ⟨s,hs,hV,ht⟩
    exact ⟨s,faithfulness_trans ha h hs,hV,ht⟩

private theorem faithfulness_cocycle {ι : Type} {U O φ G}
    (hG : IsHoloBundle (ι := ι) (n := 5) U O φ 6 G)
    {p q r} (hp : AtlasSame O φ p q) (hq : AtlasSame O φ q r) :
    G q.1 r.1 q.2 * G p.1 q.1 p.2 = G p.1 r.1 p.2 := by
  have he : φ p.1 q.1 p.2 = q.2 := hp.2
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [he]; exact hq.1
  simpa only [he] using hG.2.2 p.1 q.1 r.1 p.2 hp.1 hmem

theorem S_4_3_fixed_mark_ray_faithfulness_v1 (hPoint : T_4_3_ray_comparison_point_unique)
    (hOpen : T_4_3_near_sky_chart_union) (hDiff : T_4_3_ray_comparison_difference)
    (hVertical : T_4_3_vertical_ray_rigidity) : T_4_3_fixed_mark_ray_faithfulness := by
  intro Λ ι _ S hS κ _ S' hS' g g' _ _ h₁ h₂ hC₁ hC₂ hBase
  have hP := hPoint Λ ι κ S S' h₁ h₂ hS hS' hC₁ hC₂ hBase
  have hD := hDiff Λ ι κ S S' h₁ h₂ hS hS' hC₁ hC₂
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h₁ with ⟨ψ₁,V₁,V₁',f₁,g₁,B₁⟩
  rcases h₂ with ⟨ψ₂,V₂,V₂',f₂,g₂,B₂⟩
  change ψ₁ =ᶠ[𝓝 (0 : MPt)] ψ₂ at hBase
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  change IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' at hS'
  have hInc := hS.1.1
  have ha := hInc.1
  have hb := hS'.1.1.1
  have hG := hS.1.2.1
  have hO := hOpen ι U O φ α c Q hInc
  obtain ⟨N,hN,hNo,hN0⟩ := _root_.eventually_nhds_iff.mp (hP.and hO)
  let W := fun i : ι => interior {y : Fin 5 → ℂ |
    ∃ x ∈ N, ∃ a b z, AtlasSame O φ (Q x a b z) (i,y)}
  have hW (i) : IsOpen (W i) ∧ W i ⊆ U i := by
    refine ⟨isOpen_interior,?_⟩
    intro y hy
    obtain ⟨x,_,a,b,z,hs⟩ := interior_subset hy
    exact (ha.2.1 _ _).2 (faithfulness_symm ha hs).1
  have hWinN {x : MPt} (hx : x ∈ N) {a b : Bool} {z : ℂ × ℂ} {i : ι} {y : Fin 5 → ℂ}
      (hy : AtlasSame O φ (Q x a b z) (i,y)) : y ∈ W i := by
    apply mem_interior_iff_mem_nhds.mpr
    have hn := (hN x hx).2 a b z i y hy N (hNo.mem_nhds hx)
    exact hn.mono fun v ⟨t,ht,s,hs⟩ => ⟨t,ht,a,b,s,hs⟩
  have hIn : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart O (Q x a b z) i →
      atlasCoord φ (Q x a b z) i ∈ W i :=
    (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ N from hNo.mem_nhds hN0).mono fun x hx a b z i hi =>
      hWinN hx ⟨hi,rfl⟩
  have hTwo : ∀ p : ι × (Fin 5 → ℂ), p.2 ∈ W p.1 →
      ∃ q, AtlasMapsTo O φ O' φ' V₁ f₁ p q ∧ AtlasMapsTo O φ O' φ' V₂ f₂ p q := by
    intro p hp
    obtain ⟨x,hx,a,b,z,hs⟩ := interior_subset hp
    obtain ⟨⟨q,hq⟩,he⟩ := (hN x hx).1 a b z
    exact ⟨q,(faithfulness_map_source ha hs).1 hq,(faithfulness_map_source ha hs).1 ((he q).1 hq)⟩
  have hPair : ∀ p : ι × (Fin 5 → ℂ), p.2 ∈ W p.1 →
      ∃ p₁ p₂, AtlasSame O φ p p₁ ∧ p₁.2 ∈ V₁ p₁.1 ∧
        AtlasSame O φ p p₂ ∧ p₂.2 ∈ V₂ p₂.1 ∧ AtlasSame O' φ' (f₁ p₁) (f₂ p₂) := by
    intro p hp
    obtain ⟨q,⟨p₁,hS₁,hV₁,hq₁⟩,⟨p₂,hS₂,hV₂,hq₂⟩⟩ := hTwo p hp
    exact ⟨p₁,p₂,hS₁,hV₁,hS₂,hV₂,faithfulness_trans hb hq₁ (faithfulness_symm hb hq₂)⟩
  obtain ⟨K,hKD,hKT,hKpres,hF⟩ := hD W hW hPair
  have hI := hVertical Λ ι U O φ α c Q G H I Y T hS W K (fun i => (hW i).1) hIn hKD hKT hKpres
  let W₀ := fun i : ι => interior {y : Fin 5 → ℂ | y ∈ W i ∧ K i y = 1}
  obtain ⟨N₀,hN₀,hN₀open,hN₀0⟩ := _root_.eventually_nhds_iff.mp (hIn.and hI)
  have hCentral {a b : Bool} {z : ℂ × ℂ} {i : ι} {y : Fin 5 → ℂ}
      (hs : AtlasSame O φ (Q 0 a b z) (i,y)) : y ∈ W₀ i := by
    apply mem_interior_iff_mem_nhds.mpr
    have hn := (hN 0 hN0).2 a b z i y hs N₀ (hN₀open.mem_nhds hN₀0)
    filter_upwards [hn] with v hv
    obtain ⟨x,hx,w,hV⟩ := hv
    have he : atlasCoord φ (Q x a b w) i = v := hV.2
    change v ∈ W i ∧ K i v = 1
    rw [← he]
    exact ⟨(hN₀ x hx).1 a b w i hV.1,(hN₀ x hx).2 a b w i hV.1⟩
  change RayComparisonGermEq U O φ Q G O' φ' ψ₁ V₁ f₁ B₁ ψ₂ V₂ f₂ B₂
  refine ⟨hBase,W₀,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    exact ⟨isOpen_interior,fun y hy => (hW i).2 (interior_subset hy).1⟩
  · rintro p ⟨a,b,z,rfl⟩
    obtain ⟨q,⟨p,hp,_,_⟩⟩ := ((hN 0 hN0).1 a b z).1
    exact ⟨p,hp,hCentral hp⟩
  · rintro p ⟨r,hr,hWr⟩
    have hw : r.2 ∈ W r.1 := (interior_subset hWr).1
    obtain ⟨x,⟨p₁,hs₁,hv₁,_⟩,⟨p₂,hs₂,hv₂,_⟩⟩ := hTwo r hw
    exact ⟨⟨p₁,faithfulness_trans ha hr hs₁,hv₁⟩,⟨p₂,faithfulness_trans ha hr hs₂,hv₂⟩⟩
  · rintro p q ⟨r,hr,hWr⟩
    have hw : r.2 ∈ W r.1 := (interior_subset hWr).1
    obtain ⟨x,hx,a,b,z,hs⟩ := interior_subset hw
    have hps := faithfulness_trans ha hs (faithfulness_symm ha hr)
    exact (faithfulness_map_source ha hps).symm.trans
      (((hN x hx).1 a b z).2 q |>.trans (faithfulness_map_source ha hps))
  · rintro i i₂ j y y₂ hy hy₂ ⟨p,hp,hWp⟩ hs hj
    let r := (i,y)
    let s := (i₂,y₂)
    have hw : p.2 ∈ W p.1 := (interior_subset hWp).1
    have hOne : K p.1 p.2 = 1 := (interior_subset hWp).2
    have hpr : AtlasSame O φ p r := faithfulness_symm ha hp
    have hps : AtlasSame O φ p s := faithfulness_trans ha hpr hs
    have he := hF p r s j hw hy hy₂ hpr hps hj
    rw [hOne,mul_one] at he
    have hInv := faithfulness_cocycle hG hpr hp
    have hpU : p.2 ∈ U p.1 := (hW p.1).2 hw
    rw [hG.2.1 _ _ hpU] at hInv
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hInv)
    apply hu.mul_right_cancel
    rw [mul_assoc,faithfulness_cocycle hG hpr hs]
    exact he.symm

end ProjectiveTwistorEinsteinGerms.Cards
