module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedDeriv_cauchy_bound
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter Set
open scoped Topology

/-- Apply the scalar Cauchy bound on translated discs and sum the four squared
bounds. The larger differentiation discs have radius 2d and lie in the parent. -/
theorem S_4_2_short_graph_cauchy_v1 (hC : T_holo_iteratedDeriv_cauchy_bound) :
    T_4_2_short_graph_cauchy := by
  intro G d M hd hM hG hb u hu
  let U : Set ℂ := ball 0 (4*d)
  have hu' := mem_ball_zero_iff.mp hu
  have huU : u ∈ U := mem_ball_zero_iff.mpr (by linarith)
  have hV := hG.deriv isOpen_ball
  have h1 (z : ℂ) (hz : z ∈ U) := (hG z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have h2 := (hV u huU).differentiableAt (isOpen_ball.mem_nhds huU)
  refine ⟨(h1 u huU).hasDerivAt,h2.hasDerivAt,?_⟩
  have hnear : ball u (2*d) ⊆ U := by
    intro z hz
    have htr := dist_triangle z u 0
    change dist z 0 < 4*d
    change dist z u < 2*d at hz
    simp only [dist_zero_right] at htr ⊢
    linarith
  let B := 2*M/d^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcoord (p : Fin 2 × Fin 2) : ‖deriv (deriv G) u p‖ ≤ B := by
    let pr := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 × Fin 2 => ℂ) p
    let f := fun z => G z p
    have hdf (z : ℂ) (hz : z ∈ U) : HasDerivAt f (deriv G z p) z :=
      pr.hasFDerivAt.comp_hasDerivAt z (h1 z hz).hasDerivAt
    have hf' : DifferentiableOn ℂ f (ball u (2*d)) :=
      fun z hz => (hdf z (hnear hz)).differentiableAt.differentiableWithinAt
    have hfB (z : ℂ) (hz : z ∈ closedBall u d) : ‖f z‖ ≤ M :=
      (norm_le_pi_norm (G z).ofLp p).trans (hb z (hnear (closedBall_subset_ball (by linarith) hz)))
    have hc := hC f u d (2*d) M hd (by linarith) hf' hfB 2
    have he : deriv f =ᶠ[𝓝 u] (fun z => deriv G z p) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds huU) (fun z hz => (hdf z hz).deriv)
    have hproj : HasDerivAt (fun z => deriv G z p) (deriv (deriv G) u p) u :=
      pr.hasFDerivAt.comp_hasDerivAt u h2.hasDerivAt
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, he.deriv_eq, hproj.deriv,
      Nat.factorial_two, Nat.cast_ofNat, B] using hc
  let v := deriv (deriv G) u
  have hsum : ‖v‖ ^ 2 ≤ 4 * B^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 2 × Fin 2, B^2 :=
        Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) hB).2 (hcoord i))
      _ = 4 * B ^ 2 := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have hv : ‖v‖ ≤ 2*B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hB)).1
    nlinarith only [hsum]
  calc
    ‖v‖ ≤ 2*B := hv
    _ = 4*M/d^2 := by dsimp [B]; ring

end ProjectiveTwistorEinsteinGerms.Cards
