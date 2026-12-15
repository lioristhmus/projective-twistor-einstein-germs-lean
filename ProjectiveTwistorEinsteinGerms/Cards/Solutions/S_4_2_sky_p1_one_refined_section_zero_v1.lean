module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_2_sky_p1_one_refined_section_zero_v1 (hpoly : T_holo_entire_polynomial_growth) :
    T_4_2_sky_p1_one_refined_section_zero := by
  classical
  intro ι U g hU hcover hcoord hg hagree hglue hzero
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
  have hn (z : ℂ) (hz : z ≠ 0) : G false z = z * G true z⁻¹ := by
    obtain ⟨i, hi⟩ := hcover false z
    rw [local_eq false i z hi, local_eq true i z⁻¹ ((hcoord i z hz).mp hi)]
    exact hglue i z hz hi
  have hs (z : ℂ) (hz : z ≠ 0) : G true z = z * G false z⁻¹ := by
    have eq := hn z⁻¹ (inv_ne_zero hz)
    rw [inv_inv] at eq
    rw [eq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have origin (s : Bool) : G s 0 = 0 := hzero s _ (hcover s 0).choose_spec
  let k (s : Bool) := iteratedDeriv 1 (G s) 0
  have affine (s : Bool) (z : ℂ) : G s z = k s * z := by
    cases s
    · simpa [k, Finset.sum_range_succ, origin false] using
        hpoly 1 (G false) (G true) (hG false) (hG true).continuous
          (fun w hw => by simpa using hn w hw) z
    · simpa [k, Finset.sum_range_succ, origin true] using
        hpoly 1 (G true) (G false) (hG true) (hG false).continuous
          (fun w hw => by simpa using hs w hw) z
  have compare (z : ℂ) (hz : z ≠ 0) : k false * z = k true := by
    have eq := hn z hz
    rw [affine false z, affine true z⁻¹, mul_left_comm z, mul_inv_cancel₀ hz, mul_one] at eq
    exact eq
  have one : k false = k true := by simpa using compare 1 one_ne_zero
  have two := compare 2 (by norm_num)
  have nzero : k false = 0 := by linear_combination two - one
  have szero : k true = 0 := one.symm.trans nzero
  intro s i z hz
  rw [← local_eq s i z hz, affine s z]
  cases s
  · rw [nzero, zero_mul]
  · rw [szero, zero_mul]

end ProjectiveTwistorEinsteinGerms.Cards
