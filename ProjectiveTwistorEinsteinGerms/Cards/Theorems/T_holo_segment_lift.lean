module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- Lifting an analytic function to continuous paths along a compact time segment: if
`f : E × ℂ → X` (with `X` complete) is analytic at every point `(p₀, s)`, `s ∈ [0, 1]`, then the
path-valued map `p ↦ (s ↦ f (p, s))` is represented, near `p₀`, by a map into
`C([0, 1], X)` that is analytic at `p₀`. -/
def T_holo_segment_lift : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : E × ℂ → X) (p₀ : E),
    (∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → AnalyticAt ℂ f (p₀, (s : ℂ))) →
    ∃ L : E → C(Set.Icc (0 : ℝ) 1, X), AnalyticAt ℂ L p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ s : Set.Icc (0 : ℝ) 1, L p s = f (p, ((s : ℝ) : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards
