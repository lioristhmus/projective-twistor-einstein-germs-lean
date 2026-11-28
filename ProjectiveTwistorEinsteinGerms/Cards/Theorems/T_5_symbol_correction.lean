module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Milestone for the unnumbered symbol claims of §5 (manuscript 1023–1038), with C.3
(`Π ι = 1`, 2932), C.5 (uniqueness of `L_m`, 3042–3043) and D.5 (3263–3323). It is the algebraic
core used in the proof of Theorem 5.5 (sentences T2, T5), not Theorem 5.5 itself. `𝒞_{m+1}` is the
C.2 quotient model; its identification with `H¹(Q, ℱ_{m+1})` (1024, C.2 2803–2827) and of `o_m`
with the intrinsic obstruction (D.4) are separate claims. For every weight `m ≥ 2`:
* the maps `o_m[h] = [𝖯(h)°]`, `d_m[A] = d div A`, `Π[h]`, `ι U = [v(U)°]` are well defined
  and `0 → W⁺_{m−2} ⊕ W⁻_{m−2} →ι 𝒞_{m+1} →o_m 𝒬_m →d_m Z²_{m−4} → 0` is exact with `Π ι = 1`
  (`d_m = 0` for `m < 4`, `𝒬₂ = 0`);
* `L_m` is the unique linear inverse of `o_m` from `ker d_m` to `ker Π`, `o_m L_m = 1` on
  `ker d_m`, and `L_m o_m = 1 − ι Π`;
* for `a ∈ ker d_m` and a record difference `Z`, `Δc = −L_m a + ι Z` is the unique class with
  `o_m Δc = −a` and `Π Δc = Z`;
* replacing `(a, Z)` by `(a + o_m v, Z − Π v)` changes `Δc` into `Δc − v`. -/
def T_5_symbol_correction : Prop :=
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
    (m = 2 → ∀ y : D5Q m, y = 0) ∧
    (∃! L : LinearMap.ker (d5SymbolD m) →ₗ[ℂ] LinearMap.ker (d5Record m),
      ∀ y, d5Obstruction m (L y : D5C m) = (y : D5Q m)) ∧
    (∀ y ∈ LinearMap.ker (d5SymbolD m),
      d5Record m (d5L m y) = 0 ∧ d5Obstruction m (d5L m y) = y) ∧
    (∀ y ∈ LinearMap.ker (d5SymbolD m), ∀ x : D5C m,
      d5Record m x = 0 → d5Obstruction m x = y → x = d5L m y) ∧
    (∀ y ∈ LinearMap.ker (d5SymbolD m), ∀ y' ∈ LinearMap.ker (d5SymbolD m), ∀ c : ℂ,
      d5L m (y + c • y') = d5L m y + c • d5L m y') ∧
    (∀ x : D5C m, d5L m (d5Obstruction m x) = x - d5Iota m (d5Record m x)) ∧
    (∀ a ∈ LinearMap.ker (d5SymbolD m), ∀ Z : D5W m,
      d5Obstruction m (-d5L m a + d5Iota m Z) = -a ∧
        d5Record m (-d5L m a + d5Iota m Z) = Z ∧
        ∀ c : D5C m, d5Obstruction m c = -a → d5Record m c = Z → c = -d5L m a + d5Iota m Z) ∧
    (∀ a ∈ LinearMap.ker (d5SymbolD m), ∀ (Z : D5W m) (v : D5C m),
      -d5L m (a + d5Obstruction m v) + d5Iota m (Z - d5Record m v) =
        (-d5L m a + d5Iota m Z) - v)

end ProjectiveTwistorEinsteinGerms.Cards
