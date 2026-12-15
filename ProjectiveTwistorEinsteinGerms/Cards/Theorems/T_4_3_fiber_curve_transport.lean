module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- For any chartwise curve in an actual q-fiber of the supplied incidence, its evaluation frame obeys the transport law, X has tangent in the fixed supplied translation line, and every regular incidence velocity has nonzero base velocity. The chart coordinate is locally constant along the curve. -/
def T_4_3_fiber_curve_transport : Prop :=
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
      ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (i : ι)
        (γ : ℂ → MPt) (z : ℂ → ℂ × ℂ) (s : ℂ) (v : MPt) (w : ℂ × ℂ),
        γ s = x → AtlasInChart O (Q x a b (z s)) i →
        HasDerivAt γ v s → HasDerivAt z w s →
        (∀ᶠ r in nhds s, atlasCoord φ (Q (γ r) a b (z r)) i = atlasCoord φ (Q x a b (z s)) i) →
        ((v,w) ≠ 0 → v ≠ 0) ∧
        (∀ k, HasDerivAt (fun r => E (γ r) k a b (z r) i)
          (∑ l, A x l k v • E x l a b (z s) i) s) ∧
        (∃ u : ℂ, (∑ k, rayTheta A ξ x v k • E x k a b (z s) i) =
          u • T i (atlasCoord φ (Q x a b (z s)) i))

end ProjectiveTwistorEinsteinGerms.Cards
