module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- Proposition 4.3(ii), manuscript line 642: every regular holomorphic curve germ in a fiber of the given incidence, in any chart containing its center, projects to a regular null pregeodesic of every metric germ recovered from that same ray object. The conclusion uses the Christoffel symbols of that metric. -/
def T_4_3_qfiber_null_pregeodesic : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ g, RayRecovers O φ Q G H I Y T g →
      ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (i : ι) (γ : ℂ → MPt) (z : ℂ → ℂ × ℂ) (s : ℂ),
        γ s = x → AtlasInChart O (Q x a b (z s)) i →
        AnalyticAt ℂ γ s → AnalyticAt ℂ z s → (deriv γ s,deriv z s) ≠ 0 →
        (∀ᶠ r in nhds s, atlasCoord φ (Q (γ r) a b (z r)) i = atlasCoord φ (Q x a b (z s)) i) →
        deriv γ s ≠ 0 ∧ metricPair (g x) (deriv γ s) (deriv γ s) = 0 ∧
        ∃ k : ℂ, deriv (deriv γ) s + christoffelAction g x (deriv γ s) (deriv γ s) = k • deriv γ s

end ProjectiveTwistorEinsteinGerms.Cards
