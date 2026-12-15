module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_2_sky_p1_refined_section_zero_v1
    (h0 : T_holo_entire_negative_growth_zero) : T_4_2_sky_p1_refined_section_zero := by
  classical
  intro ι U g hU hcover hcoord hg hagree hglue
  let G (s : Bool) (z : ℂ) := g s (hcover s z).choose z
  have local_eq (s : Bool) (i : ι) (z : ℂ) (hz : z ∈ U s i) : G s z = g s i z :=
    hagree s _ i z ⟨(hcover s z).choose_spec, hz⟩
  have hG (s : Bool) : Differentiable ℂ (G s) := by
    intro z
    obtain ⟨i, hi⟩ := hcover s z
    have n := (hU s i).mem_nhds hi
    have eq : G s =ᶠ[𝓝 z] g s i := by
      filter_upwards [n] with q hq
      exact local_eq s i q hq
    exact ((hg s i).differentiableAt n).congr_of_eventuallyEq eq
  have hn (z : ℂ) (hz : z ≠ 0) : G false z = z⁻¹ * G true z⁻¹ := by
    obtain ⟨i, hi⟩ := hcover false z
    rw [local_eq false i z hi, local_eq true i z⁻¹ ((hcoord i z hz).mp hi)]
    exact hglue i z hz hi
  have hs (z : ℂ) (hz : z ≠ 0) : G true z = z⁻¹ * G false z⁻¹ := by
    have eq := hn z⁻¹ (inv_ne_zero hz)
    rw [inv_inv] at eq
    rw [eq, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have zeroN := h0 (-1) (G false) (G true) (by decide) (hG false) (hG true).continuous
    (by simpa only [zpow_neg_one] using hn)
  have zeroS := h0 (-1) (G true) (G false) (by decide) (hG true) (hG false).continuous
    (by simpa only [zpow_neg_one] using hs)
  intro s i z hz
  rw [← local_eq s i z hz]
  cases s
  · exact zeroN z
  · exact zeroS z

end ProjectiveTwistorEinsteinGerms.Cards
