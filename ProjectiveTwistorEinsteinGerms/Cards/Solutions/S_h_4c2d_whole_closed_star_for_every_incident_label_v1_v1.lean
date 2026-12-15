module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_whole_closed_star_for_every_incident_label_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

theorem S_h_4c2d_whole_closed_star_for_every_incident_label_v1_v1
    (hStar : T_h_4c2d_topological_closed_star_without_metric_v1) :
    T_h_4c2d_whole_closed_star_for_every_incident_label_v1 := by
  classical
  intro X I _ _ _ _ K core parent hK hClosed hParent
  let B : K → I → Set X := fun x i =>
    if x.val ∈ core i then parent x i else (core i)ᶜ
  let U : K → Set X := fun x => ⋂ i, B x i
  have hUOpen (x : K) : IsOpen (U x) := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : x.val ∈ core i
    · simpa only [B, ite_eq_left hi] using (hParent x i hi).1
    · simpa only [B, ite_eq_right hi] using (hClosed i).isOpen_compl
  have hOwn (x : K) : x.val ∈ U x := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : x.val ∈ core i
    · simpa only [B, ite_eq_left hi] using (hParent x i hi).2
    · simpa only [B, ite_eq_right hi, mem_compl_iff] using hi
  obtain ⟨N, W, center, hKc, hWo, hBound⟩ := hStar K U hK (fun x => ⟨hUOpen x,hOwn x⟩)
  refine ⟨N, W, center, hKc, hWo, ?_⟩
  intro b i hi
  obtain ⟨y, hy, hCore⟩ := hi
  have hRead (z : X) (hz : z ∈ h4ClosedStar W b) : z ∈ B (center b) i :=
    mem_iInter.mp ((hBound b).2 hz) i
  by_cases hc : (center b).val ∈ core i
  · refine ⟨hc, ?_⟩
    intro z hz
    simpa only [B, ite_eq_left hc] using hRead z hz
  · have hNo : y ∉ core i := by
      simpa only [B, ite_eq_right hc, mem_compl_iff] using hRead y hy
    exact (hNo hCore).elim

end ProjectiveTwistorEinsteinGerms.Cards
end
