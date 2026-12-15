module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_fibre_charts_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_module_coordinate_v5

import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

open Metric

theorem S_h_3_fixed_fibre_charts_v5_v1 (coord : T_h_3_realized_module_coordinate_v5) :
    T_h_3_fixed_fibre_charts_v5 := by
  classical
  intro D ι I _ _ _ O p lab N core η Y angle same hU hstd hV hk he hall
  let K := fun i => {q : H3ModQ | ∀ y ∈ closedBall (0 : H3ModQ) η, (p,q+y) ∈ core i}
  have sub (i) (q : H3ModQ) (h : q ∈ K i) : (p,q) ∈ core i := by
    simpa only [add_zero] using h 0 (mem_closedBall_self he.le)
  have ck (i) : IsCompact (K i) := by
    have h : IsClosed (K i) := by
      have eq : K i = ⋂ y ∈ closedBall (0 : H3ModQ) η,
          (fun q : H3ModQ => (p,q+y)) ⁻¹' core i := by
        ext u; simp [K]
      rw [eq]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        (hk i).1.isClosed.preimage (continuous_const.prodMk (continuous_id.add continuous_const))
    exact ((hk i).1.image continuous_snd).of_isClosed_subset h (fun z hz => ⟨(p,z),sub i z hz,rfl⟩)
  have fix (i) (z : ↥(K i)) :
      ∃ (A : H3FibreWindowV5) (r : ℝ), H3FibreWindowFitsV5 O p (lab i) (N i) A ∧
        0 < r ∧ ball z.val r ⊆ A.V ∧ ∀ u ∈ ball z.val r, (p,u) ∈ core i := by
    have hp := (hk i).2 z.val (sub i z.val z.property)
    obtain ⟨V,r,F,G,ho,_,hz,hs,hp',h1,h2,h3,_⟩ :=
      coord O _ _ (hV i) p hp.1 hU hstd _ hp.2
    obtain ⟨ρ,hρ,mem⟩ := isOpen_iff.mp ho _ hz
    refine ⟨⟨z.val,V,r,F,G⟩,min ρ η,⟨hV i,hp.1,hs,h1,h2,h3⟩,
      lt_min hρ he,(ball_subset_ball (min_le_left _ _)).trans mem,?_⟩
    intro u hu
    have hw : u-z.val ∈ closedBall (0 : H3ModQ) η := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact ((mem_ball.mp hu).trans_le (min_le_right _ _)).le
    simpa only [add_sub_cancel] using z.property _ hw
  choose A r hr using fix
  obtain ⟨F,hF⟩ : ∃ F : ∀ i, Finset ↥(K i), ∀ i, K i ⊆ ⋃ z ∈ F i, ball z.val (r i z) := by
    have ex (i) := (ck i).elim_finite_subcover (fun z : ↥(K i) => ball z.val (r i z))
      (fun _ => isOpen_ball) (fun q hq =>
        mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (hr i ⟨q,hq⟩).2.1⟩)
    exact Classical.axiomOfChoice ex
  let α := (i : I) × ↥(F i)
  refine ⟨α,inferInstance,fun b => b.1,fun b => A b.1 b.2.val,
    fun b => ball b.2.val.val (r b.1 b.2.val),?_,?_⟩
  · intro b
    have hb := hr b.1 b.2.val
    exact ⟨hb.1,isOpen_ball,(convex_ball _ _).isPreconnected,
      ⟨_,mem_ball_self hb.2.1⟩,hb.2.2.1,hb.2.2.2⟩
  intro γ w
  obtain ⟨i,q,hs,hq⟩ := hall γ w
  have hi : q ∈ K i := by
    intro y hy
    apply hq
    rw [mem_closedBall,Prod.dist_eq,dist_self,dist_eq_norm,add_sub_cancel_left]
    exact max_le he.le (by simpa only [mem_closedBall,dist_zero_right] using hy)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hF i hi)
  obtain ⟨m,g⟩ := mem_iUnion.mp hz
  exact ⟨⟨i,z,m⟩,q,g,hs⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
