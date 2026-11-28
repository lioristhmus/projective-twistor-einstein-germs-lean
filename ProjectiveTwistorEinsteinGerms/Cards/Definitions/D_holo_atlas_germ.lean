module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

/-!
# Points, holomorphic maps and germ comparisons for holomorphic atlas presentations

A point of the glued manifold is represented by a chart index and coordinates
`(i, x)` with `x ∈ U i`. Two representatives are the same point when the second is
the transition image of the first (`AtlasSame`). Holomorphy of a map into an atlas
is read in one chart containing the image point (`IsAtlasHolAt`). Germs along a set
`S` of atlas points are compared on neighborhoods: chartwise open subsets `V i ⊆ U i`
containing a representative of every point of `S` (`IsAtlasNbhd`). A germ comparison
is a pair of mutually inverse holomorphic maps on such neighborhoods matching the
two sets (`AtlasGermIso`). Every notion is invariant under the choice of
representatives; no quotient type is formed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The coordinates in chart `j` of the atlas point `p = (i, x)`: `φ i j x`. -/
def atlasCoord {ι : Type} {n : ℕ} (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (p : ι × (Fin n → ℂ)) (j : ι) : Fin n → ℂ :=
  φ p.1 j p.2

/-- `p` and `q` represent the same point: `p` lies in the overlap with the chart of `q`
and its transition image is `q`. -/
def AtlasSame {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (p q : ι × (Fin n → ℂ)) : Prop :=
  p.2 ∈ O p.1 q.1 ∧ φ p.1 q.1 p.2 = q.2

/-- `p` lies in chart `j` (in the overlap of its own chart with chart `j`). -/
def AtlasInChart {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (p : ι × (Fin n → ℂ)) (j : ι) : Prop :=
  p.2 ∈ O p.1 j

/-- The point `p` has a representative inside the chartwise sets `V`. -/
def AtlasIn {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (V : ι → Set (Fin n → ℂ))
    (p : ι × (Fin n → ℂ)) : Prop :=
  ∃ q : ι × (Fin n → ℂ), AtlasSame O φ p q ∧ q.2 ∈ V q.1

/-- A map `f` from a normed space into the atlas is holomorphic at `y`, read in chart `j`:
near `y` the image lies in chart `j`, and its chart-`j` coordinates are complex
differentiable at `y`. -/
def IsAtlasHolAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} {n : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (f : E → ι × (Fin n → ℂ)) (y : E) (j : ι) : Prop :=
  (∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') j) ∧
    DifferentiableAt ℂ (fun y' => atlasCoord φ (f y') j) y

/-- `f` is holomorphic at every point of `D` (in some chart). -/
def IsAtlasHolOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} {n : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (D : Set E) (f : E → ι × (Fin n → ℂ)) : Prop :=
  ∀ y ∈ D, ∃ j, IsAtlasHolAt O φ f y j

/-- `V` is a chartwise open neighborhood (inside the atlas) of the set `S` of atlas points. -/
def IsAtlasNbhd {ι : Type} {n : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (V : ι → Set (Fin n → ℂ)) (S : Set (ι × (Fin n → ℂ))) : Prop :=
  (∀ i, IsOpen (V i) ∧ V i ⊆ U i) ∧ ∀ p ∈ S, AtlasIn O φ V p

/-- `f` is a holomorphic map of glued manifolds on the chartwise neighborhood `V`:
it respects the identification of representatives and is holomorphic in each source
chart. -/
def IsAtlasMapOn {ι κ : Type} {n m : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (O' : κ → κ → Set (Fin m → ℂ)) (φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ))
    (V : ι → Set (Fin n → ℂ)) (f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)) : Prop :=
  (∀ p q : ι × (Fin n → ℂ), p.2 ∈ V p.1 → q.2 ∈ V q.1 → AtlasSame O φ p q →
    AtlasSame O' φ' (f p) (f q)) ∧
  (∀ p : ι × (Fin n → ℂ), p.2 ∈ V p.1 →
    ∃ j, IsAtlasHolAt O' φ' (fun x => f (p.1, x)) p.2 j)

/-- The germs of two glued manifolds along the sets `S`, `S'` are biholomorphic:
there are holomorphic maps on neighborhoods of `S` and `S'`, inverse to each other
where defined, sending `S` onto `S'` (as sets of points). -/
def AtlasGermIso {ι κ : Type} {n : ℕ}
    (U : ι → Set (Fin n → ℂ)) (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (U' : κ → Set (Fin n → ℂ)) (O' : κ → κ → Set (Fin n → ℂ))
    (φ' : κ → κ → (Fin n → ℂ) → (Fin n → ℂ))
    (S : Set (ι × (Fin n → ℂ))) (S' : Set (κ × (Fin n → ℂ))) : Prop :=
  ∃ (V : ι → Set (Fin n → ℂ)) (V' : κ → Set (Fin n → ℂ))
    (f : ι × (Fin n → ℂ) → κ × (Fin n → ℂ)) (f' : κ × (Fin n → ℂ) → ι × (Fin n → ℂ)),
    IsAtlasNbhd U O φ V S ∧ IsAtlasNbhd U' O' φ' V' S' ∧
    IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ V' f' ∧
    (∀ p, p.2 ∈ V p.1 → AtlasIn O' φ' V' (f p) → ∃ q, AtlasSame O' φ' (f p) q ∧
      q.2 ∈ V' q.1 ∧ AtlasSame O φ (f' q) p) ∧
    (∀ q, q.2 ∈ V' q.1 → AtlasIn O φ V (f' q) → ∃ p, AtlasSame O φ (f' q) p ∧
      p.2 ∈ V p.1 ∧ AtlasSame O' φ' (f p) q) ∧
    (∀ p ∈ S, ∃ q ∈ S', ∃ p₀, AtlasSame O φ p p₀ ∧ p₀.2 ∈ V p₀.1 ∧
      AtlasSame O' φ' (f p₀) q) ∧
    (∀ q ∈ S', ∃ p ∈ S, ∃ q₀, AtlasSame O' φ' q q₀ ∧ q₀.2 ∈ V' q₀.1 ∧
      AtlasSame O φ (f' q₀) p)

end ProjectiveTwistorEinsteinGerms.Cards
