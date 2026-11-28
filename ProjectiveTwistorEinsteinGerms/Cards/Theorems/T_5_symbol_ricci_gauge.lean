module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Conformal Ricci-flat gauge (manuscript D.5, 3285–3289): for `m ≥ 2`, if a symmetric
two-tensor `h` with homogeneous coefficients of degree `m` has `𝖯(h)° ∈ Hess₀ P_m`, then for some
`g ∈ P_m` the metric polynomial `h + g η` is Ricci-flat (`g = 2f`, plus a multiple of
`q = η_ab x^a x^b` when `m = 2`). -/
def T_5_symbol_ricci_gauge : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ h : D5Tensor, (∀ a b, h a b ∈ d5Hom m) → (∀ a b, h a b = h b a) →
    d5SchoutenTF h ∈ d5HessImage m →
      ∃ g ∈ d5Hom m, d5LinRicci (h + d5EtaMul g) = 0

end ProjectiveTwistorEinsteinGerms.Cards
