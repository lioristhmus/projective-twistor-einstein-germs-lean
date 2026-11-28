module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Higher chain rule for an affine change of variables: if `f` is `C^n` on an open set `U`
and `L x + c ∈ U` for a continuous linear map `L`, then the `n`-th derivative of
`y ↦ f (L y + c)` at `x` in the directions `v i` is the `n`-th derivative of `f` at
`L x + c` in the directions `L (v i)`. -/
def T_holo_iteratedFDeriv_comp_affine : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : F → ℂ) (U : Set F) (L : E →L[ℂ] F) (c : F) (x : E) (n : ℕ),
    IsOpen U → ContDiffOn ℂ n f U → L x + c ∈ U → ∀ v : Fin n → E,
      iteratedFDeriv ℂ n (fun y => f (L y + c)) x v =
        iteratedFDeriv ℂ n f (L x + c) (fun i => L (v i))

end ProjectiveTwistorEinsteinGerms.Cards
