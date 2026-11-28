module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The representative-level facts that make `o_m`, `d_m`, `Π_{m+1}`, `ι_{m+1}` well defined
(manuscript 1031, C.2–C.3 2902, D.5 3268–3270), for every weight `m ≥ 2`:
`𝖯(h)°` of `h ∈ P_m ⊗ Sym²₀` lies in `P_{m−2} ⊗ Sym²₀`; `d div A` of `A ∈ P_{m−2} ⊗ Sym²₀`
lies in `Z²_{m−4}` (zero when `m < 4`); `v(U)°` lies in `P_m ⊗ Sym²₀`; `𝖯(𝖪ξ)°` is a
trace-free Hessian of a degree-`m` polynomial for `ξ ∈ P_{m+1} ⊗ V`; `d div Hess₀ f = 0`;
the free record of `𝖪ξ` vanishes; and the record readout and `U ↦ v(U)` are linear. -/
def T_5_symbol_rep_facts : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ h ∈ d5SymTF m, d5SchoutenTF h ∈ d5SymTF (m - 2)) ∧
    (∀ A ∈ d5SymTF (m - 2), d5Ext (d5Div A) ∈ d5Target m) ∧
    (∀ U : D5W m, d5TF (d5RadialMetric (m - 2) U) ∈ d5SymTF m) ∧
    (∀ ξ ∈ d5HomVec (m + 1), d5SchoutenTF (d5Killing ξ) ∈ d5HessImage m) ∧
    (∀ f ∈ d5Hom m, d5Ext (d5Div (d5Hess0 f)) = 0) ∧
    (∀ ξ ∈ d5HomVec (m + 1), d5RecordFun (m - 2) (d5Killing ξ) = 0) ∧
    IsLinearMap ℂ (d5RecordFun (m - 2)) ∧
    IsLinearMap ℂ (d5RadialMetric (m - 2))

end ProjectiveTwistorEinsteinGerms.Cards
