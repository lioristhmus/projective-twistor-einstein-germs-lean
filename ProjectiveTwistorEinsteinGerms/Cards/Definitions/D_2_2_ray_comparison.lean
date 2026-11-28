module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_object
public import Mathlib.Analysis.Analytic.Basic

/-!
# Fixed-mark enriched comparisons of ray objects (manuscript 188, 644)

A comparison of two ray objects at the fixed mark consists of
* a germ `ψ` of `M` at the mark with `ψ 0 = 0` and `Dψ(0) = id` (fixed mark; the spin
  lift is the identity of the marked frame);
* a biholomorphic germ `f` of the contact fivefolds along the central skies (with
  inverse `f'`), preserving the contact structure (`f^* α' = μ α` with `μ ≠ 0`);
* for `x` near the mark, `f` maps the sky `Q_x` into `Q'_{ψ x}` (surjectivity onto the sky is not
  part of the definition) preserving the ordered
  rulings: `f ∘ Q_x = Q'_{ψ x} ∘ (r₁ × r₂)` for maps `r₁, r₂` of `ℙ¹`;
* a holomorphic bundle isomorphism `B : 𝒱 → f^* 𝒱'` (chartwise matrices) compatible with
  the transitions and preserving `H`, `I` and the affine line `𝒜`.
`IsRayComparison … ψ V V' f f' B` says that the given data `(ψ, V, V', f, f', B)` is such a
comparison (a morphism of `𝔖_Λ` at the fixed mark); `RayComparable` is its existence, the "≃"
of `𝔖_Λ` at the fixed mark. `RayComparisonGermEq` says that two comparisons agree as germs:
the same germ `ψ`, the same point map near the central sky, the same bundle map there.
Full faithfulness (manuscript 607, 644) is stated with `IsRayComparison` and
`RayComparisonGermEq`: comparisons induce isometries `ψ`, every fixed-mark isometry is the `ψ` of
a comparison, and a comparison is determined (as a germ) by its `ψ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- `f` maps the atlas point `p` (through a representative in `V`) to the point `q`. -/
def AtlasMapsTo {ι κ : Type} {n m : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (O' : κ → κ → Set (Fin m → ℂ))
    (φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)) (V : ι → Set (Fin n → ℂ))
    (f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)) (p : ι × (Fin n → ℂ)) (q : κ × (Fin m → ℂ)) :
    Prop :=
  ∃ p₀, AtlasSame O φ p p₀ ∧ p₀.2 ∈ V p₀.1 ∧ AtlasSame O' φ' (f p₀) q

/-- The data `(ψ, V, V', f, f', B)` is a fixed-mark comparison of the two ray objects. -/
def IsRayComparison {ι κ : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
    AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 ∧
    IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
    IsAtlasNbhd U' O' φ' V' {q | ∃ a b z, q = Q' 0 a b z} ∧
    IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ V' f' ∧
    (∀ p q, AtlasMapsTo O φ O' φ' V f p q → AtlasMapsTo O' φ' O φ V' f' q p) ∧
    (∀ p q, AtlasMapsTo O' φ' O φ V' f' q p → AtlasMapsTo O φ O' φ' V f p q) ∧
    (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w,
        α' j (atlasCoord φ' (f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y w) = μ * α i y w) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O φ O' φ' V f (Q x a b z)
        (Q' (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
    (∀ (i : ι) (j : κ) a b, DifferentiableOn ℂ (fun y => B i j y a b)
      {y | y ∈ V i ∧ AtlasInChart O' (f (i, y)) j}) ∧
    (∀ (i i₂ : ι) (j j₂ : κ) (y y₂ : Fin 5 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O φ (i, y) (i₂, y₂) → AtlasInChart O' (f (i, y)) j →
      AtlasInChart O' (f (i₂, y₂)) j₂ →
      B i₂ j₂ y₂ * G i i₂ y = G' j j₂ (atlasCoord φ' (f (i, y)) j) * B i j y) ∧
    (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
      let y' := atlasCoord φ' (f (i, y)) j
      (B i j y).transpose * H' j y' * B i j y = H i y ∧ (B i j y).det ≠ 0 ∧
      (B i j y).mulVec (I i y) = I' j y' ∧
      (∃ e : ℂ, e ≠ 0 ∧ (B i j y).mulVec (T i y) = e • T' j y') ∧
      (∃ t : ℂ, (B i j y).mulVec (Y i y) = Y' j y' + t • T' j y'))

/-- The two ray objects are comparable at the fixed mark: some data is a comparison. -/
def RayComparable {ι κ : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : Prop :=
  ∃ (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
    IsRayComparison U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T' ψ V V' f f' B

/-- Two comparisons `(ψ, V, f, B)` and `(ψ₂, V₂, f₂, B₂)` between the same ray objects agree as
germs: `ψ` and `ψ₂` agree near the mark, and there is a chartwise neighborhood `W` of the central
sky such that every point with a representative in `W` has representatives in `V` and in `V₂`
(possibly in other charts), and, for every point with a representative in `W`, the two point
maps send it to the same points (read through any representatives in `V`, `V₂`), and the bundle
maps agree up to the transition `G` between the representatives used. The conditions do not
depend on the choice of representatives, so the relation is transitive (a lemma). -/
def RayComparisonGermEq {ι κ : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (O' : κ → κ → Set (Fin 5 → ℂ)) (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (ψ₂ : MPt → MPt) (V₂ : ι → Set (Fin 5 → ℂ))
    (f₂ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (B₂ : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ψ =ᶠ[𝓝 (0 : MPt)] ψ₂ ∧
  ∃ W : ι → Set (Fin 5 → ℂ), IsAtlasNbhd U O φ W {p | ∃ a b z, p = Q 0 a b z} ∧
    (∀ p : ι × (Fin 5 → ℂ), AtlasIn O φ W p → AtlasIn O φ V p ∧ AtlasIn O φ V₂ p) ∧
    (∀ (p : ι × (Fin 5 → ℂ)) (q : κ × (Fin 5 → ℂ)), AtlasIn O φ W p →
      (AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O φ O' φ' V₂ f₂ p q)) ∧
    (∀ (i i₂ : ι) (j : κ) (y y₂ : Fin 5 → ℂ), y ∈ V i → y₂ ∈ V₂ i₂ →
      AtlasIn O φ W (i, y) → AtlasSame O φ (i, y) (i₂, y₂) → AtlasInChart O' (f (i, y)) j →
      B₂ i₂ j y₂ * G i i₂ y = B i j y)

end ProjectiveTwistorEinsteinGerms.Cards
