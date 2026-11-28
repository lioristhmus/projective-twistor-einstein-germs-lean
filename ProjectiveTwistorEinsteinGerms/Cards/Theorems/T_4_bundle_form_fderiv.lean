module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Product rule for the bilinear form `H(u, w) = uᵀ M w` of `ℂ⁶` with varying matrix and
vectors: if the entries of `M` and the vectors `u, w` are differentiable at `p`, so is
`q ↦ uᵀ M w`, with derivative `dM(u, w) + M(du, w) + M(u, dw)`. -/
def T_4_bundle_form_fderiv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : E → Matrix (Fin 6) (Fin 6) ℂ)
    (u w : E → (Fin 6 → ℂ)) (p : E),
    (∀ i j, DifferentiableAt ℂ (fun q => M q i j) p) → DifferentiableAt ℂ u p →
    DifferentiableAt ℂ w p →
    DifferentiableAt ℂ (fun q => bundleForm (M q) (u q) (w q)) p ∧
    ∀ δ : E, fderiv ℂ (fun q => bundleForm (M q) (u q) (w q)) p δ =
      bundleForm (Matrix.of fun i j => fderiv ℂ (fun q => M q i j) p δ) (u p) (w p) +
        bundleForm (M p) (fderiv ℂ u p δ) (w p) + bundleForm (M p) (u p) (fderiv ℂ w p δ)

end ProjectiveTwistorEinsteinGerms.Cards
