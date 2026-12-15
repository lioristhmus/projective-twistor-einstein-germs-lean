module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_same_two_presentations_buffered_pair_cover_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma h4lc_shrink_cover {X I : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (K : Set X) (U : I → Set X)
    (hK : IsCompact K) (hU : ∀ i, IsOpen (U i)) (hCover : K ⊆ ⋃ i, U i) :
    ∃ V : I → Set X, K ⊆ ⋃ i, V i ∧ (∀ i, IsOpen (V i)) ∧
      ∀ i, closure (V i) ⊆ U i := by
  classical
  have hLabelExists (x : K) : ∃ i, x.val ∈ U i := mem_iUnion.mp (hCover x.property)
  choose label hLabel using hLabelExists
  have hAround (x : K) : ∃ L : Set X, IsCompact L ∧ x.val ∈ interior L ∧ L ⊆ U (label x) := by
    obtain ⟨L,hLc,hLi,hLs⟩ :=
      exists_compact_between (isCompact_singleton (x := x.val)) (hU (label x))
        (Set.singleton_subset_iff.mpr (hLabel x))
    exact ⟨L,hLc,hLi (Set.mem_singleton _),hLs⟩
  choose L hLc hLi hLs using hAround
  obtain ⟨cs,hcs⟩ := hK.elim_finite_subcover (fun x : K => interior (L x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hLi ⟨x,hx⟩⟩)
  let B (i : I) : Set X := ⋃ x ∈ cs.filter (fun x => label x = i), L x
  have hBc (i : I) : IsCompact (B i) :=
    (cs.filter (fun x => label x = i)).isCompact_biUnion (fun x _ => hLc x)
  have hBs (i : I) : B i ⊆ U i := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    obtain ⟨hMem,hy'⟩ := mem_iUnion.mp hx
    have hi := (Finset.mem_filter.mp hMem).2
    exact hi ▸ hLs x hy'
  refine ⟨fun i => interior (B i), ?_, fun _ => isOpen_interior, ?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hcs hy)
    obtain ⟨hxcs,hyx⟩ := mem_iUnion.mp hx
    have hIn : L x ⊆ B (label x) := fun _ hz =>
      mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hxcs,rfl⟩,hz⟩⟩
    exact mem_iUnion.mpr ⟨label x,interior_mono hIn hyx⟩
  · intro i
    exact (closure_minimal interior_subset (hBc i).isClosed).trans (hBs i)

theorem S_h_4c2d_same_two_presentations_buffered_pair_cover_v1_v1 : T_h_4c2d_same_two_presentations_buffered_pair_cover_v1 := by
  intro X A B _ _ _ _ _ K S T hK hoS hoT hS hT
  obtain ⟨S',hCovS,hSo,hSs⟩ :=
    h4lc_shrink_cover K S hK hoS hS
  obtain ⟨T',hCovT,hTo,hTs⟩ :=
    h4lc_shrink_cover K T hK hoT hT
  let U := fun ab : A × B => S' ab.1 ∩ T' ab.2
  have hCov : K ⊆ ⋃ ab, U ab := by
    intro q hq
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hCovS hq)
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hCovT hq)
    exact Set.mem_iUnion.mpr ⟨(a,b),ha,hb⟩
  refine ⟨S',T',fun a => ⟨hSo a,hSs a⟩,fun b => ⟨hTo b,hTs b⟩,
    Set.inter_eq_left.mpr hCov,?_,Set.inter_eq_left.mpr ?_⟩
  · intro ab
    refine ⟨(hSo ab.1).inter (hTo ab.2),hK.inter_right isClosed_closure,?_⟩
    intro q hq
    exact ⟨hSs ab.1 (closure_mono Set.inter_subset_left hq),
      hTs ab.2 (closure_mono Set.inter_subset_right hq)⟩
  · intro q hq
    obtain ⟨ab,hb⟩ := Set.mem_iUnion.mp (hCov hq)
    exact Set.mem_iUnion.mpr ⟨ab,hq,subset_closure hb⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
