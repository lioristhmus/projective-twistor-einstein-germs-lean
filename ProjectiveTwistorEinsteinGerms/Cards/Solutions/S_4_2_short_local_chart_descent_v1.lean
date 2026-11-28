module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_local_chart_descent

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Topology Filter

theorem S_4_2_short_local_chart_descent_v1 : T_4_2_short_local_chart_descent := by
  intro C B X _ _ _ π D a q W hπ hD ha hinj hW
  obtain ⟨N,hNW,hN,hq⟩ := mem_nhds_iff.mp hW
  let U := π '' N
  have hU : IsOpen U := hπ N hN
  let V := a ⁻¹' U
  have hV : IsOpen V := hU.preimage ha
  let vB := fun b : V => b.val.val
  let vX := fun b : V => a b.val
  have atN (v : C) (hv : v ∈ N) : ContinuousAt W v ∧ ∃ h : W v ∈ D, a ⟨W v,h⟩ = π v := hNW hv
  have openB : IsOpenMap vB := hD.isOpenMap_subtype_val.comp hV.isOpenMap_subtype_val
  have openX : IsOpenMap vX := by
    intro S hS
    have image : vX '' S = π '' (N ∩ W ⁻¹' (vB '' S)) := by
      ext y
      constructor
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨v,hv,he⟩ := b.property
        obtain ⟨hWv,hvW⟩ := (atN v hv).2
        have eq := hinj (hvW.trans he)
        exact ⟨v,⟨hv,b,hb,(congrArg Subtype.val eq).symm⟩,he⟩
      · rintro ⟨v,⟨hv,b,hb,eb⟩,rfl⟩
        obtain ⟨hWv,hvW⟩ := (atN v hv).2
        have e : b.val = ⟨W v,hWv⟩ := Subtype.ext eb
        exact ⟨b,hb,(congrArg a e).trans hvW⟩
    rw [image]
    apply hπ
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    exact inter_mem (hN.mem_nhds hv.1) ((atN v hv.1).1.tendsto ((openB S hS).mem_nhds hv.2))
  have emb : IsOpenEmbedding vX := .of_continuous_injective_isOpenMap
    (ha.comp continuous_subtype_val) (hinj.comp Subtype.val_injective) openX
  obtain ⟨hw,he⟩ := (atN q hq).2
  have hv : (⟨W q,hw⟩ : D) ∈ V := by
    change a _ ∈ U
    rw [he]
    exact ⟨q,hq,rfl⟩
  exact ⟨V,hV,emb,⟨⟨⟨W q,hw⟩,hv⟩,he⟩⟩
end ProjectiveTwistorEinsteinGerms.Cards
