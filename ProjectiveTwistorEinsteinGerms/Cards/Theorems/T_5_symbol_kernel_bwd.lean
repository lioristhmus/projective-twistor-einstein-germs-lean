module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Second half of `ker o_m = im ι` (manuscript D.5, 3285–3289; C.3, 2926–2933; C.5,
3038–3041): for `m ≥ 2`, if `h ∈ P_m ⊗ Sym²₀` has `𝖯(h)° ∈ Hess₀ P_m`, then
`h − v(U)° ∈ 𝖪(P_{m+1} ⊗ V)` for some record `U`. -/
def T_5_symbol_kernel_bwd : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ h ∈ d5SymTF m, d5SchoutenTF h ∈ d5HessImage m →
    ∃ U : D5W m, h - d5TF (d5RadialMetric (m - 2) U) ∈ d5KillingImage (m + 1)

end ProjectiveTwistorEinsteinGerms.Cards
