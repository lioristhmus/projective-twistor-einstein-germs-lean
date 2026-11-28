module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections
public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric

/-!
# Sky incidence (manuscript line 170)

A contact fivefold `Z` is a holomorphic atlas of dimension `5` (the index type of the charts is
arbitrary here; finiteness is quantified in the theorem statements) with a holomorphic
contact structure `(α, c)` (contact line `𝓛` with transitions `c`). The family of skies
is a map `Q : M → (ℙ¹ × ℙ¹ → Z)` over the germ of `M` at the mark `0`, in the marked
coordinates `M ⊆ (Index → ℂ) = S ⊗ S'`; `Q x a b z` is the image of the point with
coordinates `z` in the product chart `(a, b)`. The ordered rulings are the two factors
of the parametrization. The correspondence is `F = M × (ℙ¹ × ℙ¹)`, `p` the first
projection and `q (x, z) = Q x z`.

Conditions, for `x` near the mark:
* `Q` is jointly holomorphic, and each `Q x` is a well-defined embedding of `ℙ¹ × ℙ¹`
  (so `Q_x` is an embedded compact surface with its two rulings);
* each `Q_x` is Legendrian: `α` vanishes on its tangent planes;
* `𝓛|_{Q_x} ≅ 𝒪(1,1)`: `𝓛|_{Q_x} ⊗ 𝒪(-1,-1)` has a nowhere vanishing holomorphic section;
* completeness: the contact Kodaira map `v ↦ α(∂_v Q)` is a bijection from `T_x M` onto
  the holomorphic sections of `𝓛|_{Q_x}`;
* the `q`-fibers are one-dimensional: `q` is a submersion `F → Z` (dimension `6 → 5`);
  their nontrivial projection to `M` is the injectivity of `dQ_x` (embedding).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Marked coordinates on the parameter germ `M`: `S ⊗ S'`-indexed vectors. -/
abbrev MPt := FixedTangent.Index → ℂ

/-- The contact Kodaira map: the chart-`j` coefficient of `α(∂_v Q)` at the sky point
`(a, b, z)` of `Q_x`. -/
def skyKod {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (x v : MPt) (a b : Bool)
    (z : ℂ × ℂ) (j : ι) : ℂ :=
  α j (atlasCoord φ (Q x a b z) j) (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) j) x v)

/-- The conditions on one sky `Q_x` of a sky incidence. -/
def IsSkyAt {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (x : MPt) : Prop :=
  IsSkyChartCompatible O φ (Q x) ∧ IsSkyEmbedding O φ (Q x) ∧
  (∀ a b z j, AtlasInChart O (Q x a b z) j → ∀ w : ℂ × ℂ,
    α j (atlasCoord φ (Q x a b z) j) (fderiv ℂ (fun z' => atlasCoord φ (Q x a b z') j) z w) = 0) ∧
  (∃ s, IsSkyLineSection O φ c (Q x) (-1) (-1) s ∧ SkyNowhereZero O (Q x) s) ∧
  (∀ v : MPt, (∀ a b z j, AtlasInChart O (Q x a b z) j → skyKod φ α Q x v a b z j = 0) →
    v = 0) ∧
  (∀ s, IsSkyLineSection O φ c (Q x) 0 0 s → ∃ v : MPt,
    ∀ a b z j, AtlasInChart O (Q x a b z) j → s a b z j = skyKod φ α Q x v a b z j) ∧
  (∀ a b z j, AtlasInChart O (Q x a b z) j →
    Function.Surjective
      (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (x, z)))

/-- A sky incidence: contact fivefold atlas, holomorphic family of skies over the germ of
`M` at the mark, with the conditions of `IsSkyAt` for every `x` near the mark. -/
def IsSkyIncidence {ι : Type} (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) : Prop :=
  IsHoloAtlas 5 U O φ ∧ IsHoloContact U O φ α c ∧
  (∃ W ∈ 𝓝 (0 : MPt), ∀ a b,
    IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), IsSkyAt O φ α c Q x)

end ProjectiveTwistorEinsteinGerms.Cards
