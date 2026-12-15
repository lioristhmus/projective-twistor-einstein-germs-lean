module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_tube_shrink_v1
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric Set
open scoped Topology

theorem S_9_7_finite_contact_tube_shrink_v1_v1 : T_9_7_finite_contact_tube_shrink_v1 := by
  classical
  intro ι J _ U O phi K chart parent hAtlas hK hOpen hCore
  let graph (j : J) : Set (Fin 4 → P9Pt) := {z | ∀ a b, z a ∈ O (chart j a) (chart j b) ∧
    phi (chart j a) (chart j b) (z a) = z b}
  have hClosed : ∀ j (z : Fin 4 → P9Pt), z ∈ closure (graph j) →
      (∀ a, z a ∈ U (chart j a)) → z ∈ graph j := by
    intro j z hz hU a b
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hz
    have ha := ((continuous_apply a).tendsto z).comp hlim
    have hb := ((continuous_apply b).tendsto z).comp hlim
    exact hAtlas.2.2.2.2.2.2.2 (chart j a) (chart j b) (z a) (hU a) (z b) (hU b)
      ⟨fun n => s n a, fun n => (hs n a b).1, ha, by
        have he : (fun n => phi (chart j a) (chart j b) (s n a)) = fun n => s n b :=
          funext fun n => (hs n a b).2
        rwa [he]⟩
  let S (j : J) : Set (Fin 4 → P9Pt) := univ.pi (fun a => K (chart j a))
  let good (j : J) : Set (Fin 4 → P9Pt) := (fun z => z 0) ⁻¹' parent j ∪ (closure (graph j))ᶜ
  have hGood (j : J) : IsOpen (good j) :=
    ((hOpen j).preimage (continuous_apply 0)).union isClosed_closure.isOpen_compl
  have hSub (j : J) : S j ⊆ good j := by
    intro z hz
    have hKz : ∀ a, z a ∈ K (chart j a) := fun a => hz a (mem_univ a)
    by_cases h : z ∈ closure (graph j)
    · exact Or.inl (hCore j z hKz (hClosed j z h fun a => (hK (chart j a)).2 (hKz a)))
    · exact Or.inr h
  have hδ : ∀ j, ∃ δ : ℝ, 0 < δ ∧ thickening δ (S j) ⊆ good j := fun j =>
    (isCompact_univ_pi fun a => (hK (chart j a)).1).exists_thickening_subset_open (hGood j) (hSub j)
  choose δ hδpos hδsub using hδ
  let U' (i : ι) := U i ∩ ⋂ j, thickening (δ j) (K i)
  refine ⟨U', fun i => ⟨(hAtlas.1 i).inter (isOpen_iInter_of_finite (fun _ => isOpen_thickening)), ?_, inter_subset_left⟩, ?_⟩
  · intro z hz
    exact ⟨(hK i).2 hz, mem_iInter.mpr fun j => self_subset_thickening (hδpos j) (K i) hz⟩
  · intro j z hz hGraph
    have hz' : ∀ a, ∃ x ∈ K (chart j a), dist (z a) x < δ j := fun a =>
      mem_thickening_iff.mp (mem_iInter.mp (hz a).2 j)
    choose x hx hDist using hz'
    have hxS : x ∈ S j := fun a _ => hx a
    have hDist' := (dist_pi_lt_iff (hδpos j)).mpr hDist
    have hzGood := hδsub j (mem_thickening_iff.mpr ⟨x, hxS, hDist'⟩)
    exact hzGood.resolve_right (fun hn => hn (subset_closure hGraph))

end ProjectiveTwistorEinsteinGerms.Cards

end
