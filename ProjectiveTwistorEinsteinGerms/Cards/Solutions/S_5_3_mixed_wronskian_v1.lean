module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_mixed_wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_mixed_wronskian_v1 : T_5_3_mixed_wronskian := by
  intro A _ _ D κ y dy z dz hopen hconn hy hz s hs t ht
  have stationary (u : ℂ) (hu : u ∈ D) :
      HasDerivAt (fun v => y v * dz v - z v * dy v) 0 u := by
    obtain ⟨hy₁, hy₂⟩ := hy u hu
    obtain ⟨hz₁, hz₂⟩ := hz u hu
    convert (hy₁.fun_mul hz₂).fun_sub (hz₁.fun_mul hy₂) using 1
    ring
  exact hopen.is_const_of_deriv_eq_zero hconn
    (fun u hu => (stationary u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (stationary u hu).deriv) hs ht

end ProjectiveTwistorEinsteinGerms.Cards
