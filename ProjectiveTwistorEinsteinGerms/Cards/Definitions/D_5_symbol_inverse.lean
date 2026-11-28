module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

/-!
# The fixed inverse `L_m` (manuscript 1037–1038, C.5 3038–3043)

`L_m : ker d_m → ker Π_{m+1}` is the inverse of `o_m` on the zero-record complement: for a
symbol `y`, `L_m y` is the class `x` with `Π x = 0` and `o_m x = y`. It is defined for an
arbitrary pair `(o, Π)` of linear maps by choice (`Classical.epsilon`); the exactness of the
symbol sequence makes the choice unique on `ker d_m`. Off `ker d_m` the value is unspecified
and is never used.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For linear maps `o : C → Q` and `p : C → W`, a preimage of `y` under `o` inside `ker p`
(chosen; unique when `p ∘ ι = 1` and `ker o = im ι`). -/
def d5SymbolInverse {C Q W : Type*} [AddCommGroup C] [Module ℂ C] [AddCommGroup Q]
    [Module ℂ Q] [AddCommGroup W] [Module ℂ W] (o : C →ₗ[ℂ] Q) (p : C →ₗ[ℂ] W) (y : Q) : C :=
  Classical.epsilon fun x : C => p x = 0 ∧ o x = y

/-- `L_m : 𝒬_m → 𝒞_{m+1}`, the inverse of `o_m` on `ker Π_{m+1}`. -/
def d5L (m : ℕ) : D5Q m → D5C m :=
  d5SymbolInverse (C := D5C m) (Q := D5Q m) (W := D5W m) (d5Obstruction m) (d5Record m)

end ProjectiveTwistorEinsteinGerms.Cards
