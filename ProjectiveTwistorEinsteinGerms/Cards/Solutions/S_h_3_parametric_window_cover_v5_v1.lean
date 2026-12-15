module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parametric_window_cover_v5

import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- Requiring the entire translated closed ball to stay in a compact core
is a closed condition on its centre, even for an infinite-dimensional base. -/
private lemma compactAngles {E : Type} [NormedAddCommGroup E]
    {C : Set (E × H3ModQ)} (hC : IsCompact C) (p : E) {η : ℝ} (he : 0 < η) :
    IsCompact {q : H3ModQ | closedBall (p,q) η ⊆ C} := by
  have eq : {q : H3ModQ | closedBall (p,q) η ⊆ C} =
      ⋂ y ∈ closedBall (0 : E × H3ModQ) η, (fun q : H3ModQ => (p,q) + y) ⁻¹' C := by
    ext q
    constructor
    · intro h
      refine mem_iInter.mpr fun y => mem_iInter.mpr fun hy => ?_
      change (p,q) + y ∈ C
      apply h
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simpa only [mem_closedBall, dist_zero_right] using hy
    · intro h z hz
      have hy : z - (p,q) ∈ closedBall (0 : E × H3ModQ) η := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact hz
      have h' : (p,q) + (z - (p,q)) ∈ C := mem_iInter.mp (mem_iInter.mp h _ ) hy
      simpa only [add_sub_cancel] using h'
  apply (hC.image continuous_snd).of_isClosed_subset
  · rw [eq]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      hC.isClosed.preimage ((continuous_const.prodMk continuous_id).add continuous_const)
  · intro q hq
    exact ⟨(p,q),hq (mem_closedBall_self he.le),rfl⟩

/-- Choose angular subcovers at a parameter, intersect their finitely many
parameter windows with the margin ball, then apply compactness on the base. -/
theorem S_h_3_parametric_window_cover_v5_v1 : T_h_3_parametric_window_cover_v5 := by
  classical
  intro D I K _ _ _ B a C η slot W V same hB hC he hall ho hw
  have localCover (b : ↥B) : ∃ S : Set D, IsOpen S ∧ b.val ∈ S ∧
      ∃ (α : Type) (_ : Fintype α) (j : α → K) (U : α → Set H3ModQ),
        (∀ i, S ⊆ W (j i) ∧ IsOpen (U i) ∧ IsPreconnected (U i) ∧
          (U i).Nonempty ∧ U i ⊆ V (j i) ∧
          ∀ s ∈ S, ∀ u ∈ U i, ((s,0),u) ∈ C (slot (j i))) ∧
        ∀ γ w, ∃ i, ∃ q ∈ U i, same γ w (slot (j i)) q := by
    let A := fun i => {q : H3ModQ | closedBall ((b.val,0),q) η ⊆ C i}
    have hc (i) : IsCompact (A i) := compactAngles (hC i) (b.val,0) he
    have patch (i) (z : ↥(A i)) : ∃ (k : K) (r : ℝ),
        slot k = i ∧ b.val ∈ W k ∧ 0 < r ∧ r ≤ η ∧ ball z.val r ⊆ V k := by
      obtain ⟨k,hk,hb,hz⟩ := hw _ b.property i z.val z.property
      obtain ⟨ρ,hρ,hs⟩ := isOpen_iff.mp (ho k).2 _ hz
      exact ⟨k,min ρ η,hk,hb,lt_min hρ he,min_le_right _ _,
        (ball_subset_ball (min_le_left _ _)).trans hs⟩
    choose k r hr using patch
    obtain ⟨F,hF⟩ : ∃ F : ∀ i, Finset ↥(A i), ∀ i, A i ⊆ ⋃ z ∈ F i, ball z.val (r i z) := by
      have ex (i) := (hc i).elim_finite_subcover (fun z : ↥(A i) => ball z.val (r i z))
        (fun _ => isOpen_ball) (fun q hq =>
          mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (hr i ⟨q,hq⟩).2.2.1⟩)
      exact Classical.axiomOfChoice ex
    let α := (i : I) × ↥(F i)
    let j := fun t : α => k t.1 t.2.val
    let S := ball b.val η ∩ ⋂ t : α, W (j t)
    refine ⟨S,isOpen_ball.inter (isOpen_iInter_of_finite fun t => (ho (j t)).1),
      ⟨mem_ball_self he,mem_iInter.mpr fun t => (hr t.1 t.2.val).2.1⟩,
      α,inferInstance,j,fun t => ball t.2.val.val (r t.1 t.2.val),?_,?_⟩
    · intro t
      obtain ⟨hk,_,hp,hle,hsub⟩ := hr t.1 t.2.val
      refine ⟨fun _ hs => mem_iInter.mp hs.2 t,isOpen_ball,(convex_ball _ _).isPreconnected,
        ⟨_,mem_ball_self hp⟩,hsub,?_⟩
      intro s hs u hu
      have ht : slot (j t) = t.1 := hk
      rw [ht]
      apply t.2.val.property
      rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_self]
      exact max_le (max_le (mem_ball.mp hs.1).le he.le) ((mem_ball.mp hu).le.trans hle)
    · intro γ w
      obtain ⟨i,q,hs,hq⟩ := hall _ b.property γ w
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hF i hq)
      obtain ⟨m,g⟩ := mem_iUnion.mp hz
      refine ⟨⟨i,z,m⟩,q,g,?_⟩
      change same γ w (slot (k i z)) q
      rw [(hr i z).1]
      exact hs
  choose S hS using localCover
  obtain ⟨L,hL⟩ := hB.elim_finite_subcover S (fun b => (hS b).1)
    (fun b hb => mem_iUnion.mpr ⟨⟨b,hb⟩,(hS ⟨b,hb⟩).2.1⟩)
  exact ⟨L,S,hL,fun b _ => hS b⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
