module

public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BanachSeriesDerivative

open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- This is a theorem on a GENERAL Banach input,not only a scalar complex
curve. The common bounds concern actual Frechet derivatives on a joint ball. -/
theorem hasFDerivAt_tsum_local
    [IsRCLikeNormedField 𝕜]
    (f : ℕ → E → F) (f' : ℕ → E → E →L[𝕜] F) (p : E)
    (hsum : Summable (fun r => f r p))
    (hlocal : ∃ ε > 0, ∃ g : ℕ → ℝ, Summable g ∧
      ∀ q ∈ Metric.ball p ε, ∀ r, HasFDerivAt (f r) (f' r q) q ∧ ‖f' r q‖ ≤ g r) :
    HasFDerivAt (fun q => ∑' r, f r q) (∑' r, f' r p) p := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨ε,hε,g,hg,hball⟩ := hlocal
  exact hasFDerivAt_tsum_of_isPreconnected hg Metric.isOpen_ball (convex_ball p ε).isPreconnected
    (fun r q hq => (hball q hq r).1) (fun r q hq => (hball q hq r).2)
    (Metric.mem_ball_self hε) hsum (Metric.mem_ball_self hε)

theorem summable_local_derivatives (f' : ℕ → E → E →L[𝕜] F) (p : E)
    (hlocal : ∃ ε > 0, ∃ g : ℕ → ℝ, Summable g ∧
      ∀ q ∈ Metric.ball p ε, ∀ r, ‖f' r q‖ ≤ g r) : Summable (fun r => f' r p) := by
  obtain ⟨ε,hε,g,hg,hball⟩ := hlocal
  exact Summable.of_norm_bounded hg (hball p (Metric.mem_ball_self hε))

end ProjectiveTwistorEinsteinGerms.BanachSeriesDerivative
end
