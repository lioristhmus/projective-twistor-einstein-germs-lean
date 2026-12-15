module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Transfer the ambient angular immersion and the submersion to every
product chart of the quadric. The chart of the target may differ from
the input angular chart. -/
def T_h_1_native_sky_geometry_v1 : Prop :=
  ∀ (V : Set P9Pt) (O : K5Chart → K5Chart → Set P9Pt)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (Y : K5Chart → MPt → ℂ × ℂ → P9Pt) (x : MPt) (r : ℝ),
    let K := closedBall (0 : ℂ × ℂ) r
    IsHoloAtlas 5 (fun _ => V) O φ →
    (∀ a b q, ∃ i, AtlasInChart O (Q x a b q) i) →
    (∀ a b q i, AtlasInChart O (Q x a b q) i →
      ∀ᶠ u : MPt × (ℂ × ℂ) in 𝓝 (x,q), AtlasInChart O (Q u.1 a b u.2) i) →
    (∀ᶠ x' in 𝓝 x, ∀ a b q i, AtlasInChart O (Q x' a b q) i →
      ∃ w ∈ K, P1P1Same a b q i.2 i.1 w ∧ atlasCoord φ (Q x' a b q) i = Y i x' w) →
    (∀ i, InjOn (Y i x) K ∧ ∀ q ∈ K,
      DifferentiableAt ℂ (Y i x) q ∧
      DifferentiableAt ℂ (fun t : MPt × (ℂ × ℂ) => Y i t.1 t.2) (x,q) ∧
      Function.Injective (fderiv ℂ (Y i x) q) ∧
      Function.Surjective (fderiv ℂ (fun t : MPt × (ℂ × ℂ) => Y i t.1 t.2) (x,q)) ∧
      ∀ u, α i (Y i x q) (fderiv ℂ (Y i x) q u) = 0) →
    IsSkyEmbedding O φ (Q x) ∧
    (∀ a b z j, AtlasInChart O (Q x a b z) j → ∀ w : ℂ × ℂ,
      α j (atlasCoord φ (Q x a b z) j)
        (fderiv ℂ (fun z' => atlasCoord φ (Q x a b z') j) z w) = 0) ∧
    (∀ a b z j, AtlasInChart O (Q x a b z) j →
      Function.Surjective (fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
        atlasCoord φ (Q y.1 a b y.2) j) (x,z)))

end ProjectiveTwistorEinsteinGerms.Cards
end
