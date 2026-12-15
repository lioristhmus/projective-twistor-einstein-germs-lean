module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

open ProjectiveTwistorEinsteinGerms.AnalyticSquareRoot

theorem S_d_1_marked_density_frame_comparison_v1 : T_d_1_marked_density_frame_comparison := by
  intro E _ _ p a b c ha hb hb0 hc mark
  let u := fun z => (a z / b z) / c ^ 2
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc
  have hu : AnalyticAt ℂ u p := (ha.div hb hb0).div analyticAt_const hc2
  have up : u p = 1 := by
    dsimp [u]
    rw [← mark]
    field_simp
  let r := fun z => c * branch (u z)
  have hr : AnalyticAt ℂ r p :=
    analyticAt_const.fun_mul ((up.symm ▸ analyticAt_branch_one).comp hu)
  have rp : r p = c := by simp [r,up,branch_one]
  have hdom : ∀ᶠ z in 𝓝 p, u z ∈ domain :=
    hu.continuousAt (isOpen_domain.mem_nhds (up.symm ▸ one_mem_domain))
  have bun : ∀ᶠ z in 𝓝 p, b z ≠ 0 := hb.continuousAt.eventually_ne hb0
  have props : ∀ᶠ z in 𝓝 p, r z ≠ 0 ∧ r z ^ 2 * b z = a z := by
    filter_upwards [hdom,bun] with z hz hzb
    refine ⟨mul_ne_zero hc (branch_ne_zero hz), ?_⟩
    calc
      r z ^ 2 * b z = (branch (u z) * branch (u z)) * (c ^ 2 * b z) := by dsimp [r]; ring
      _ = u z * (c ^ 2 * b z) := by rw [branch_mul_branch hz]
      _ = a z := by dsimp [u]; field_simp
  refine ⟨r,hr,rp,props,?_⟩
  intro s hs sp sq
  have nz : s p + r p ≠ 0 := by rw [sp,rp,← two_mul]; exact mul_ne_zero (by norm_num) hc
  have sum := (hs.add hr.continuousAt).eventually_ne nz
  filter_upwards [props,bun,sq,sum] with z h hz hsq hn
  have h2 : s z ^ 2 = r z ^ 2 := mul_right_cancel₀ hz (hsq.trans h.2.symm)
  have eq0 : (s z - r z) * (s z + r z) = 0 := by linear_combination h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq0).resolve_right hn)

end ProjectiveTwistorEinsteinGerms.Cards
