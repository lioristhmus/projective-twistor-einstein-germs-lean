module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_curve_velocity

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_affine_curve_velocity_v1 : T_4_3_affine_curve_velocity := by
  intro F Y T V s hT hline hF
  obtain ⟨j, hj⟩ : ∃ j, T j ≠ 0 := by
    by_contra! hc
    exact hT (funext hc)
  let u : ℂ → ℂ := fun r => (F r j - Y j) / T j
  have hu : HasDerivAt u (V j / T j) s := ((hasDerivAt_pi.mp hF j).sub_const _).div_const _
  have heq : F =ᶠ[𝓝 s] fun r => Y + u r • T := by
    filter_upwards [hline] with r hr
    obtain ⟨k, hk⟩ := hr
    have he : u r = k := by
      dsimp [u]
      rw [hk]
      simp [hj]
    rw [he, hk]
  exact ⟨_, hF.unique (((hasDerivAt_const s Y).add (hu.smul_const T)).congr_of_eventuallyEq heq) |>.trans (zero_add _)⟩

end ProjectiveTwistorEinsteinGerms.Cards
