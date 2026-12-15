module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compatible_core_neighbourhoods

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Topology

theorem S_4_3_compatible_core_neighbourhoods_v1 : T_4_3_compatible_core_neighbourhoods := by
  intro A _ K D P R hK hp hr
  classical
  let C := fun a b => {u : (Fin 5 → ℂ) × (Fin 5 → ℂ) | R a b u.1 u.2}
  have pieces (a b : A) : ∃ L M : Set (Fin 5 → ℂ), IsOpen L ∧ IsOpen M ∧
      K a ⊆ L ∧ K b ⊆ M ∧ L ×ˢ M ⊆ C a b := by
    have hi : K a ×ˢ K b ⊆ interior (C a b) := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact mem_interior_iff_mem_nhds.mpr (hr a b x hx y hy)
    obtain ⟨L,M,hL,hM,ha,hb,hsub⟩ :=
      generalized_tube_lemma (hK a).1 (hK b).1 isOpen_interior hi
    exact ⟨L,M,hL,hM,ha,hb,hsub.trans interior_subset⟩
  choose L M hL hM hKL hKM hLM using pieces
  let W := fun a => ((D a ∩ interior {y | P a y}) ∩ (⋂ b, L a b)) ∩ (⋂ b, M b a)
  refine ⟨W,?_,?_⟩
  · intro a
    refine ⟨(((hK a).2.1.inter isOpen_interior).inter (isOpen_iInter_of_finite (hL a))).inter
      (isOpen_iInter_of_finite fun b => hM b a),?_,fun _ h => h.1.1.1,
      fun _ h => interior_subset h.1.1.2⟩
    intro y hy
    exact ⟨⟨⟨(hK a).2.2 hy,mem_interior_iff_mem_nhds.mpr (hp a y hy)⟩,
      mem_iInter.mpr fun b => hKL a b hy⟩,mem_iInter.mpr fun b => hKM b a hy⟩
  · intro a b x hx y hy
    have hxy : (x,y) ∈ L a b ×ˢ M a b := ⟨mem_iInter.mp hx.1.2 b,mem_iInter.mp hy.2 a⟩
    exact hLM a b hxy

end ProjectiveTwistorEinsteinGerms.Cards
