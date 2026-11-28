module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The exact symbol sequence of §5 (manuscript 1023–1037, `eq:gg-optical-symbol-exact-sequence`,
proved in D.5): for every weight `m ≥ 2`, the four maps are well defined with
`o_m[h] = [𝖯(h)°]`, `d_m[A] = d div A`, `Π[h] = ` the free record of `h`, `ι U = [v(U)°]`, and
`0 → W⁺_{m−2} ⊕ W⁻_{m−2} →ι 𝒞_{m+1} →o_m 𝒬_m →d_m Z²_{m−4} → 0` is exact, with
`Π ι = 1`; for `m < 4` the map `d_m` is zero and for `m = 2` the space `𝒬₂` is zero. -/
def T_5_symbol_exact_sequence : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ h : d5SymTF m, ∃ hP : d5SchoutenTF h.1 ∈ d5SymTF (m - 2),
      d5Obstruction m (Submodule.Quotient.mk h) = Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP⟩) ∧
    (∀ A : d5SymTF (m - 2),
      ((d5SymbolD m (Submodule.Quotient.mk A) : D5Z m) : D5Tensor) = d5Ext (d5Div A.1)) ∧
    (∀ h : d5SymTF m, d5Record m (Submodule.Quotient.mk h) = d5RecordFun (m - 2) h.1) ∧
    (∀ U : D5W m, ∃ hv : d5TF (d5RadialMetric (m - 2) U) ∈ d5SymTF m,
      d5Iota m U = Submodule.Quotient.mk ⟨d5TF (d5RadialMetric (m - 2) U), hv⟩) ∧
    Function.Injective (d5Iota m) ∧
    LinearMap.range (d5Iota m) = LinearMap.ker (d5Obstruction m) ∧
    LinearMap.range (d5Obstruction m) = LinearMap.ker (d5SymbolD m) ∧
    Function.Surjective (d5SymbolD m) ∧
    (∀ U : D5W m, d5Record m (d5Iota m U) = U) ∧
    (m < 4 → ∀ y : D5Q m, d5SymbolD m y = 0) ∧
    (m = 2 → ∀ y : D5Q m, y = 0)

end ProjectiveTwistorEinsteinGerms.Cards
