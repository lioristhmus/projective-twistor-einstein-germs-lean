module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- First half of `ker o_m = im ι` (manuscript D.5, C.3): for `m ≥ 2` and every record `U`,
`𝖯(v(U)°)°` is a trace-free Hessian of a degree-`m` polynomial. -/
def T_5_symbol_kernel_fwd : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ U : D5W m,
    d5SchoutenTF (d5TF (d5RadialMetric (m - 2) U)) ∈ d5HessImage m

end ProjectiveTwistorEinsteinGerms.Cards
