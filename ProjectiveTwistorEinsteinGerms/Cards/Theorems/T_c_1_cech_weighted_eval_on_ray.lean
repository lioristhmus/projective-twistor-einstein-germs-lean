module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_cech_class_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Internal auxiliary card (Appendix C.1): if `f` and `g` have ray derivatives given by the same
tensor along `k` and `c • k` (`c ≠ 0`), then `c f - g` takes the same value along the affine ray. -/
def T_c_1_cech_weighted_eval_on_ray : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (k : MPt) (H : D5Tensor) (f g : D5Poly),
    wRayD k f = (1/2 : ℂ) • wTensorValue H k →
    wRayD (c • k) g = (1/2 : ℂ) • wTensorValue H (c • k) →
    ∀ (x : MPt) (t : ℂ),
      c * eval (wHitPoint x k t) f - eval (wHitPoint x k t) g =
        c * eval x f - eval x g

end ProjectiveTwistorEinsteinGerms.Cards
