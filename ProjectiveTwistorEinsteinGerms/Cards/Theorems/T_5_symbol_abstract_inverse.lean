module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Pure linear algebra behind `L_m` (manuscript 1037–1038, 1056–1058, 1074–1076, D.5
3313–3323): for `ι : W → C`, `o : C → Q`, `d : Q → Z`, `p : C → W` with `p ∘ ι = 1`,
`im ι = ker o` and `im o = ker d`, the chosen inverse `L = d5SymbolInverse o p` is the unique
inverse of `o` on `ker p` over `ker d`, satisfies `L o = 1 − ι p`, the correction
`Δc = −L a + ι Z` is the unique class with `o Δc = −a`, `p Δc = Z`, and replacing `(a, Z)` by
`(a + o v, Z − p v)` changes `Δc` by `−v`. -/
def T_5_symbol_abstract_inverse : Prop :=
  ∀ (W C Q Z : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Z] [Module ℂ Z]
    (ι : W →ₗ[ℂ] C) (o : C →ₗ[ℂ] Q) (d : Q →ₗ[ℂ] Z) (p : C →ₗ[ℂ] W),
    (∀ U, p (ι U) = U) → LinearMap.range ι = LinearMap.ker o →
    LinearMap.range o = LinearMap.ker d →
    (∃! L : LinearMap.ker d →ₗ[ℂ] LinearMap.ker p, ∀ y, o (L y : C) = (y : Q)) ∧
    (∀ y ∈ LinearMap.ker d,
      p (d5SymbolInverse o p y) = 0 ∧ o (d5SymbolInverse o p y) = y) ∧
    (∀ y ∈ LinearMap.ker d, ∀ x, p x = 0 → o x = y → x = d5SymbolInverse o p y) ∧
    (∀ y ∈ LinearMap.ker d, ∀ y' ∈ LinearMap.ker d, ∀ c : ℂ,
      d5SymbolInverse o p (y + c • y') =
        d5SymbolInverse o p y + c • d5SymbolInverse o p y') ∧
    (∀ x, d5SymbolInverse o p (o x) = x - ι (p x)) ∧
    (∀ a ∈ LinearMap.ker d, ∀ Z₀ : W,
      o (-d5SymbolInverse o p a + ι Z₀) = -a ∧ p (-d5SymbolInverse o p a + ι Z₀) = Z₀ ∧
        ∀ c, o c = -a → p c = Z₀ → c = -d5SymbolInverse o p a + ι Z₀) ∧
    (∀ a ∈ LinearMap.ker d, ∀ (Z₀ : W) (v : C),
      -d5SymbolInverse o p (a + o v) + ι (Z₀ - p v) = (-d5SymbolInverse o p a + ι Z₀) - v)

end ProjectiveTwistorEinsteinGerms.Cards
