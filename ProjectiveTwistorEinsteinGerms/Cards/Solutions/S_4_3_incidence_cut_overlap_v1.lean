module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_cut_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_plaque_canonical_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_incidence_cuts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_charted_plaque_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_inverse_overlap

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem cut_overlap_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem cut_overlap_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_incidence_cut_overlap_v1 (hfamily : T_4_3_incidence_plaque_canonical_flow)
    (hcuts : T_4_3_two_incidence_cuts) (hhit : T_4_3_charted_plaque_hit)
    (hback : T_4_3_plaque_inverse_overlap) : T_4_3_incidence_cut_overlap := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec κ U' O' φ' lab F γ ρ R K Tm hR hρ hT
    hF hf hg hv hU htarget a b a' b' z z' i j k l e e' w w' bk' p p' q q' y₀ y₀' X X'
    hsame hi hj he he' heq heq' hd hd' hw hw'
  have ha := hobj.1.1.1
  have hs : AtlasSame O φ (Q 0 a b z) (i,y₀) := ⟨hi.self_of_nhds,rfl⟩
  have hs' : AtlasSame O φ (Q 0 a' b' z') (j,y₀') := ⟨hj.self_of_nhds,rfl⟩
  have center := cut_overlap_trans ha (cut_overlap_symm ha hs) (cut_overlap_trans ha (cut_overlap_symm ha hsame) hs')
  obtain ⟨dh,hh,reg,hpl⟩ := hfamily Λ ι U O φ α c Q G H I Y T hobj g hrec F γ ρ R K Tm
    hR hρ hT hF hf hg hv a b z i (lab k) w e he heq hd hi
    (hw.mono fun y h => ⟨h.1,by rw [← hU k]; exact h.2.1,h.2.2⟩)
  obtain ⟨ds,sz,hmatch⟩ := hcuts ι U O φ α c Q hobj.1.1 a b a' b' z z' i j p p' e e' hsame
    hi.self_of_nhds hj he he' heq heq' hd hd'
  have forward := hhit ι κ U O φ O' φ' U' lab F γ Tm i j k l p y₀ y₀' w w' X X'
    (fun y => X' y 0 p) ha center (htarget k l) hT dh hh reg hpl
    (hw.mono fun _ h => h.2.1) ds sz hmatch (hw'.mono fun _ h => h.2)
  have reverse := hback ι κ U O φ O' φ' i j k l y₀ y₀' w w' bk' ha center forward
    (hw'.mono fun _ h => h.1)
  filter_upwards [forward,reverse] with u h₁ h₂
  exact ⟨h₁,h₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
