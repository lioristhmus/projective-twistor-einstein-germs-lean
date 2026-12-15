module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_tractor_split

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The identification in the last sentence of manuscript line 640 is the
explicit scale-plane and solder map. It sends the canonical selected section
and the canonical position to the supplied sections, and identifies the
coordinate tractor form of the recovered metric with the recovered Gram form. -/
def T_4_3_tractor_scale_split : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    let J := rayTractorSplit Λ A ιI ξ x
    (∀ u, J.mulVec u = u 0 • (ιI x + (Λ / 6) • ξ x) + rayTheta A ξ x (trMu u) +
      u 5 • ξ x) ∧
    (∀ σ μ ρ, J.mulVec (trVec σ μ ρ) =
      σ • (ιI x + (Λ / 6) • ξ x) + rayTheta A ξ x μ + ρ • ξ x) ∧
    J.mulVec (trI Λ) = ιI x ∧ J.mulVec trX = ξ x ∧
    (∀ v, J.mulVec (trTheta v) = rayTheta A ξ x v) ∧
    ((Hm x).transpose = Hm x →
      bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 →
      bundleForm (Hm x) (ξ x) (ξ x) = 0 →
      bundleForm (Hm x) (ιI x) (ξ x) = 1 →
      bundleForm (Hm x) (ξ x) (ιI x) = 1 →
      (∀ v, bundleForm (Hm x) (ιI x) (rayTheta A ξ x v) = 0 ∧
        bundleForm (Hm x) (ξ x) (rayTheta A ξ x v) = 0) →
      (rayMetric A ξ Hm x).det ≠ 0 →
      J.transpose * Hm x * J = trFormMatAt (rayMetric A ξ Hm x) ∧ J.det ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
