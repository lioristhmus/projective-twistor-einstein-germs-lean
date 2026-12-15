module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_section_gluing
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_sky_normal_section_gluing_v1 : T_4_2_sky_normal_section_gluing := by
  classical
  intro ι κ O φ σ W U cover s localSec agree
  let t (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
    if h : ∃ i, z ∈ (U i).domain a b then s h.choose a b z A else 0
  have val (i a b z) (hi : z ∈ (U i).domain a b) (A : ι) : t a b z A = s i a b z A := by
    have existsI : ∃ j, z ∈ (U j).domain a b := ⟨i,hi⟩
    unfold t
    rw [dite_eq_left existsI]
    exact agree _ i a b z existsI.choose_spec hi A
  refine ⟨t,⟨?_,val⟩,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro a b z A absent
      by_cases h : ∃ i, z ∈ (U i).domain a b
      · obtain ⟨i,hi⟩ := h
        rw [val i a b z hi A]
        exact (localSec i).1 a b z A fun h => absent ⟨(cover a b z).mpr ⟨i,hi⟩,h.2⟩
      · exact dite_eq_right h
    · intro a b z A hz ha
      obtain ⟨i,hi⟩ := (cover a b z).mp hz
      obtain ⟨V,hV⟩ := (localSec i).2.1 a b z A hi ha
      refine ⟨V,?_⟩
      filter_upwards [hV] with y hy
      exact ⟨(cover a b y).mpr ⟨i,hy.1⟩,hy.2.1,hy.2.2.1,hy.2.2.2.trans (val i a b y hy.1 A).symm⟩
    · intro a b z a' b' z' A B hz same ha hb v hv
      obtain ⟨i,hi⟩ := (cover a b z).mp hz
      have hi' := ((U i).invariant same).mp hi
      rw [val i a' b' z' hi' B]
      exact (localSec i).2.2 _ _ _ _ _ _ _ _ hi same ha hb v (hv.trans (val i a b z hi A))
  · intro t' ht
    funext a b z A
    by_cases hz : z ∈ W.domain a b
    · obtain ⟨i,hi⟩ := (cover a b z).mp hz
      exact (ht.2 i a b z hi A).trans (val i a b z hi A).symm
    · have empty : ¬ ∃ i, z ∈ (U i).domain a b := fun h => hz ((cover a b z).mpr h)
      rw [ht.1.1 a b z A (fun h => hz h.1)]
      simp [t,empty]
end ProjectiveTwistorEinsteinGerms.Cards
