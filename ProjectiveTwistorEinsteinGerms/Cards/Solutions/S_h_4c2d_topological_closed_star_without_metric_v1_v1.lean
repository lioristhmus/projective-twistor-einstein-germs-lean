module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

theorem S_h_4c2d_topological_closed_star_without_metric_v1_v1 :
    T_h_4c2d_topological_closed_star_without_metric_v1 := by
  classical
  intro X _ _ _ K P hK hP
  have hex : ∀ x : K, ∃ L : Set X,
      IsCompact L ∧ x.val ∈ interior L ∧ L ⊆ P x := by
    intro x
    obtain ⟨L, hL, hx, hsub⟩ :=
      exists_compact_between (isCompact_singleton (x := x.val)) (hP x).1
        (singleton_subset_iff.mpr (hP x).2)
    exact ⟨L, hL, hx (mem_singleton x.val), hsub⟩
  choose L hLc hLin hLP using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (L x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hLin ⟨x,hx⟩⟩)
  have hpick : ∀ y : K, ∃ j : ↥s, y.val ∈ interior (L j.val) := by
    intro y
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs y.property)
    obtain ⟨hjs, hj⟩ := mem_iUnion.mp hj
    exact ⟨⟨j,hjs⟩, hj⟩
  choose pick hPick using hpick
  let Q (y : K) (j : ↥s) : Set X :=
    if y.val ∈ L j.val then P j.val else (L j.val)ᶜ
  let V (y : K) : Set X := interior (L (pick y).val) ∩ ⋂ j : ↥s, Q y j
  have hV (y : K) : IsOpen (V y) ∧ y.val ∈ V y := by
    refine ⟨isOpen_interior.inter (isOpen_iInter_of_finite ?_), hPick y, mem_iInter.mpr ?_⟩
    · intro j
      by_cases hy : y.val ∈ L j.val
      · simpa only [Q, ite_eq_left hy] using (hP j.val).1
      · simpa only [Q, ite_eq_right hy] using (hLc j.val).isClosed.isOpen_compl
    · intro j
      by_cases hy : y.val ∈ L j.val
      · simpa only [Q, ite_eq_left hy] using hLP j.val hy
      · simpa only [Q, ite_eq_right hy, mem_compl_iff] using hy
  have hsmall : ∀ y : K, ∃ U : Set X,
      IsOpen U ∧ y.val ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ V y := by
    intro y
    obtain ⟨C, hc, hy, hCV⟩ :=
      exists_compact_between (isCompact_singleton (x := y.val)) (hV y).1
        (singleton_subset_iff.mpr (hV y).2)
    have hsub : closure (interior C) ⊆ C := closure_minimal interior_subset hc.isClosed
    exact ⟨interior C, isOpen_interior, hy (mem_singleton y.val),
      hc.of_isClosed_subset isClosed_closure hsub,hsub.trans hCV⟩
  choose U hUo hUin hUc hUV using hsmall
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hUin ⟨x,hx⟩⟩)
  let N := Fintype.card ↥t
  let e : Fin N ≃ ↥t := (Fintype.equivFin ↥t).symm
  let y (a : Fin N) : K := (e a).val
  let W (a : Fin N) : Set X := U (y a)
  refine ⟨N, W, fun a => (pick (y a)).val, ?_, fun a => hUo (y a), ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hzt, hz⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨e.symm ⟨z,hzt⟩, ?_⟩
    simpa only [W, y, Equiv.apply_symm_apply] using hz
  · intro a
    have hCompact : IsCompact (h4ClosedStar W a) := by
      unfold h4ClosedStar
      apply isCompact_iUnion
      intro b
      by_cases hb : (closure (W a) ∩ closure (W b)).Nonempty
      · simpa only [ite_eq_left hb, W] using hUc (y b)
      · rw [ite_eq_right hb]
        exact isCompact_empty
    refine ⟨hCompact,?_⟩
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (show x ∈ ⋃ b : Fin N, if (closure (W a) ∩ closure (W b)).Nonempty then closure (W b) else ∅ from hx)
    by_cases hmeet : (closure (W a) ∩ closure (W b)).Nonempty
    · rw [ite_eq_left hmeet] at hb
      let j := pick (y a)
      have hLa : closure (W a) ⊆ L j.val :=
        fun z hz => interior_subset ((hUV (y a) hz).1)
      have hQb : closure (W b) ⊆ Q (y b) j :=
        fun z hz => (mem_iInter.mp (hUV (y b) hz).2) j
      have h_in : (y b).val ∈ L j.val := by
        by_contra h_out
        obtain ⟨z, hza, hzb⟩ := hmeet
        have hzq := hQb hzb
        rw [show Q (y b) j = (L j.val)ᶜ by simp only [Q, ite_eq_right h_out]] at hzq
        exact hzq (hLa hza)
      simpa only [Q, ite_eq_left h_in] using hQb hb
    · rw [ite_eq_right hmeet] at hb
      exact False.elim hb

end ProjectiveTwistorEinsteinGerms.Cards
end
