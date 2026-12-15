module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_incidence_patch_cores
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Metric Set
open scoped Topology

theorem S_4_3_compact_incidence_patch_cores_v1 : T_4_3_compact_incidence_patch_cores := by
  intro K hK P q hP
  classical
  have hr (z : K) := Metric.isOpen_iff.mp (hP z).1 ((0 : MPt),z.val) (hP z).2.1
  choose R hR hball using hr
  let r := fun z : K => R z / 2
  let B := fun z : K => Metric.ball z.val (r z)
  have hp (z : K) : 0 < r z := half_pos (hR z)
  have cover : K ⊆ ⋃ z : K, B z := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (hp _)⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball) cover
  let W := ⋂ z : t, Metric.ball (0 : MPt) (r z.val)
  have hW : (0 : MPt) ∈ W := mem_iInter.mpr fun z => mem_ball_self (hp z.val)
  refine ⟨t,r,W,isOpen_iInter_of_finite (fun _ => isOpen_ball),hW,ht,?_⟩
  intro z hz
  have sub : W ×ˢ Metric.closedBall z.val (r z) ⊆ P z := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    apply hball z
    change dist (x,w) ((0 : MPt),z.val) < R z
    rw [Prod.dist_eq]
    apply max_lt
    · exact lt_trans (mem_iInter.mp hx ⟨z,hz⟩) (half_lt_self (hR z))
    · exact lt_of_le_of_lt hw (half_lt_self (hR z))
  have hnear : MapsTo (fun w : ℂ × ℂ => ((0 : MPt),w)) (Metric.closedBall z.val (r z)) (P z) :=
    fun _ hw => sub ⟨hW,hw⟩
  exact ⟨hp z,sub,(isCompact_closedBall z.val (r z)).image_of_continuousOn
    ((hP z).2.2.comp (continuous_const.prodMk continuous_id).continuousOn hnear)⟩

end ProjectiveTwistorEinsteinGerms.Cards
