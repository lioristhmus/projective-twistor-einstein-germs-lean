module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `ker o_m = im ι` on representatives (manuscript D.5, 3285–3289; C.3, 2926–2933;
C.5, 3038–3041): for `m ≥ 2`, `𝖯(v(U)°)°` is a trace-free Hessian of a degree-`m`
polynomial, and conversely if `h ∈ P_m ⊗ Sym²₀` has `𝖯(h)° ∈ Hess₀ P_m` then
`h − v(U)° ∈ 𝖪(P_{m+1} ⊗ V)` for some record `U`. -/
def T_5_symbol_kernel : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ U : D5W m, d5SchoutenTF (d5TF (d5RadialMetric (m - 2) U)) ∈ d5HessImage m) ∧
    (∀ h ∈ d5SymTF m, d5SchoutenTF h ∈ d5HessImage m →
      ∃ U : D5W m, h - d5TF (d5RadialMetric (m - 2) U) ∈ d5KillingImage (m + 1))

end ProjectiveTwistorEinsteinGerms.Cards
