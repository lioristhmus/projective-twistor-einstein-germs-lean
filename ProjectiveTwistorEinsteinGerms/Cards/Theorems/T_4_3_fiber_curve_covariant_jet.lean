module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- For the given q-fiber and any regular holomorphic curve parametrization, the projected velocity is nonzero and null for the recovered metric. The second covariant derivative of X in the supplied comparison frame is proportional to its first derivative. Only curve jet data is supplied. -/
def T_4_3_fiber_curve_covariant_jet : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in nhds (0 : MPt), IsRegularNormalAt Λ A ιI ξ Hm x) →
      ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (i : ι)
        (γ V : ℂ → MPt) (z W : ℂ → ℂ × ℂ) (s : ℂ) (d : MPt),
        γ s = x → AtlasInChart O (Q x a b (z s)) i →
        (∀ᶠ r in nhds s, HasDerivAt γ (V r) r ∧ HasDerivAt z (W r) r) →
        HasDerivAt V d s → (V s,W s) ≠ 0 →
        (∀ᶠ r in nhds s, atlasCoord φ (Q (γ r) a b (z r)) i = atlasCoord φ (Q x a b (z s)) i) →
        V s ≠ 0 ∧ metricPair (rayMetric A ξ Hm x) (V s) (V s) = 0 ∧
        ∃ k : ℂ, (fderiv ℂ (fun y => rayTheta A ξ y (V s)) x (V s) +
          rayTheta A ξ x d + (fun l => ∑ j, A x l j (V s) * rayTheta A ξ x (V s) j)) =
            k • rayTheta A ξ x (V s)

end ProjectiveTwistorEinsteinGerms.Cards
