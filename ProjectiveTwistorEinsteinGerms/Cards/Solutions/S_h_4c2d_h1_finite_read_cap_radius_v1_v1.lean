module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_finite_read_cap_radius_v1
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology Metric

theorem S_h_4c2d_h1_finite_read_cap_radius_v1_v1 :
    T_h_4c2d_h1_finite_read_cap_radius_v1 := by
  intro ι Y X _ _ _ K U read hK hU hCont hIn
  classical
  by_cases hι : Nonempty ι
  · have hUniv : (Finset.univ : Finset ι).Nonempty :=
      ⟨Classical.choice hι, Finset.mem_univ _⟩
    have hLoc : ∀ i, ∃ ε > (0 : ℝ), thickening ε (read i '' K i) ⊆ U i := fun i =>
      ((hK i).image_of_continuousOn (hCont i)).exists_thickening_subset_open (hU i)
        (fun _ ⟨s, hs, he⟩ => he ▸ hIn i hs)
    choose ε hε hεU using hLoc
    let δ : ℝ := (Finset.univ : Finset ι).inf' hUniv ε / 2
    have hInf : 0 < (Finset.univ : Finset ι).inf' hUniv ε :=
      (Finset.lt_inf'_iff hUniv).2 (fun i _ => hε i)
    refine ⟨δ, half_pos hInf, ?_⟩
    intro i s hs r hr x hx
    have hLe : (Finset.univ : Finset ι).inf' hUniv ε ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
    have hLt : r < ε i := hr.trans_lt (by dsimp only [δ]; linarith)
    exact hεU i (Metric.mem_thickening_iff.mpr
      ⟨read i s, ⟨s, hs, rfl⟩, (Metric.mem_closedBall.mp hx).trans_lt hLt⟩)
  · exact ⟨1, zero_lt_one, fun i => False.elim (hι ⟨i⟩)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
