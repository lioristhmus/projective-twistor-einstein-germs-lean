module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import ProjectiveTwistorEinsteinGerms.Paper.HighestKernel

/-!
# The symbol spaces of §5 (manuscript 1019–1035, C.2 2802–2812, D.4 3240–3247)

For the weight `m ≥ 2` (contact degree `n = m + 1`):

* `𝒬_m = (P_{m−2} ⊗ Sym²₀V^*) / Hess₀ P_m` (`eq:gg-optical-obstruction-class`,
  `eq:gg-app-hessian-quotient`): `D5Q m`.
* `𝒞_{m+1} ≅ (P_m ⊗ Sym²₀V^*) / 𝖪(P_{m+1} ⊗ V)` (`eq:gg-contact-conformal-quotient` with
  `n = m + 1 ≥ 3`): `D5C m`. The identification with `H¹(Q, ℱ_{m+1})` is the content of C.2
  and is not part of this definition.
* `W⁺_{m−2} ⊕ W⁻_{m−2}`: `D5W m`, the same types as `D_residue_records`.
* `Z²_{m−4}`: closed polynomial two-forms of coefficient degree `m − 4`, and `0` when
  `m < 4` ("Negative polynomial degrees mean zero", 1037): `D5Z m`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `𝒬_m = (P_{m−2} ⊗ Sym²₀V^*) / Hess₀ P_m`. -/
abbrev D5Q (m : ℕ) : Type :=
  ↥(d5SymTF (m - 2)) ⧸ (d5HessImage m).comap (d5SymTF (m - 2)).subtype

/-- `𝒞_{m+1} = (P_m ⊗ Sym²₀V^*) / 𝖪(P_{m+1} ⊗ V)`. -/
abbrev D5C (m : ℕ) : Type :=
  ↥(d5SymTF m) ⧸ (d5KillingImage (m + 1)).comap (d5SymTF m).subtype

/-- The record space `W⁺_{m−2} ⊕ W⁻_{m−2}`. -/
abbrev D5W (m : ℕ) : Type := Spinor.FreePlus ℂ (m - 2) × Spinor.FreeMinus ℂ (m - 2)

/-- `Z²_{m−4}` inside the polynomial two-tensors; zero for `m < 4`. -/
def d5Target (m : ℕ) : Submodule ℂ D5Tensor := if 4 ≤ m then d5ClosedTwo (m - 4) else ⊥

/-- `Z²_{m−4}` as a type. -/
abbrev D5Z (m : ℕ) : Type := ↥(d5Target m)

end ProjectiveTwistorEinsteinGerms.Cards
