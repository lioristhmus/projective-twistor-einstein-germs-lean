module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_coordinates
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open WithLp Filter
open scoped Topology

/-- Sum the four squared component bounds and differentiate the parameter identity. -/
theorem S_4_2_short_graph_coordinates_v1 : T_4_2_short_graph_coordinates := by
  intro G U p hU hcoord u hu hd
  let v := G u
  have hsup : ‖v.ofLp‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le v)
  have hsum : ‖v‖ ^ 2 ≤ 4 * ‖v.ofLp‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 2 × Fin 2, ‖v.ofLp‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
          (norm_le_pi_norm v.ofLp i))
      _ = 4 * ‖v.ofLp‖ ^ 2 := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have htwo : ‖v‖ ≤ 2 * ‖v.ofLp‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
    nlinarith only [hsum]
  have hpr : HasDerivAt (fun z => G z p) (deriv G u p) u :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 × Fin 2 => ℂ) p).hasFDerivAt.comp_hasDerivAt u
      hd.hasDerivAt
  have he : (fun z => G z p) =ᶠ[𝓝 u] id :=
    Filter.mem_of_superset (hU.mem_nhds hu) (fun z hz => hcoord z hz)
  have hone : deriv G u p = 1 := hpr.unique ((hasDerivAt_id u).congr_of_eventuallyEq he)
  refine ⟨hsup,htwo,hone,?_⟩
  simpa only [hone,norm_one] using PiLp.norm_apply_le (deriv G u) p

end ProjectiveTwistorEinsteinGerms.Cards
