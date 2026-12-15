module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

/-!
# Definition 2.3: classes of `β` and fixed-mark ordinary comparisons (manuscript 213)

`OrdinaryClassEquiv`: two Čech cocycles of `L^{-6}` on the atlas cover define the same
class of the germ along `ℓ`: on a chartwise neighborhood of `ℓ` their difference is the
coboundary `lam_ij^6 · b_j ∘ φ_ij - b_i` of a holomorphic cochain.

`OrdinaryComparable`: a fixed-mark ordinary comparison preserving all the data: a germ
`ψ` of `M` (`ψ 0 = 0`, `Dψ 0 = id`); a biholomorphic germ `f` of the threefolds along `ℓ`
(inverse `f'`) mapping each line `ℓ_x` onto `ℓ'_{ψ x}`, with `ℓ_0` mapped onto `ℓ'_0`
by the identity of `ℙ(S'_o)`; a line bundle isomorphism `f_L : L → f^* L'` (chartwise
nonzero coefficients `E`, `s' = E s`) compatible with the transitions; preservation of
the root `α` (`aK`), the form `τ`, the calibration `κ` (`κ_t ∘ f_L|_ℓ = κ_s`), and the
class of `β`. The class comparison is made on the product cover `(i, i')`, where `β`
restricts and `f^* β'` pulls back.

The calibration `κ_t ∘ f_L|_ℓ = κ_s` is imposed at every representative of a point of `ℓ_0`
in a chart `i` whose coordinates lie in `V i` (not only at the stored representative), as
`κ_i = E_{ii'} · κ'_{i'}` (`κ` has `L^{-1} ⊗ 𝒪(1)` coefficients, `f_L` has `s' = E s`). By
`IsAtlasNbhd`, every point of `ℓ_0` has such a representative, so the condition is never
vacuous; at the identity comparison (`E = lam`) it is the transition rule of `κ`.

At the identity comparison the witnesses are `E = lam` and `b = -β` (not `b = 0`): the last
conjunct compares two different cochains on the product cover (`β_ij` and the transported
`β_{i'j'}`), and the cocycle rule gives `β_ij - lam_{ii'}^6 β_{i'j'} = δ(-β)`. The statement is
an equality of classes, as in manuscript line 213. That `OrdinaryComparable` is an equivalence
relation (symmetry, transitivity) uses the injectivity of Čech `H¹` of a cover into `H¹`
for the space. The moving comparison with `j_B` is outside this definition.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- `β` and `β'` define the same class in `H¹` of the germ of `L^{-6}` along `ℓ_0`. -/
def OrdinaryClassEquiv {ι : Type} (U : ι → Set (Fin 3 → ℂ))
    (O : ι → ι → Set (Fin 3 → ℂ)) (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (β β' : ι → ι → (Fin 3 → ℂ) → ℂ) : Prop :=
  ∃ (V : ι → Set (Fin 3 → ℂ)) (b : ι → (Fin 3 → ℂ) → ℂ),
    IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
    (∀ i, DifferentiableOn ℂ (b i) (V i)) ∧
    ∀ i j, ∀ y ∈ O i j, y ∈ V i → φ i j y ∈ V j →
      β i j y - β' i j y = lam i j y ^ 6 * b j (φ i j y) - b i y

/-- Fixed-mark ordinary comparison of two ordinary objects. -/
def OrdinaryComparable {ι κ' : Type}
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ) (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ)
    (U' : κ' → Set (Fin 3 → ℂ)) (O' : κ' → κ' → Set (Fin 3 → ℂ))
    (φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ))
    (lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ) (aK' : κ' → (Fin 3 → ℂ) → ℂ)
    (τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (β' : κ' → κ' → (Fin 3 → ℂ) → ℂ)
    (κc' : Bool → ℂ → κ' → ℂ) : Prop :=
  ∃ (ψ : MPt → MPt) (V : ι → Set (Fin 3 → ℂ)) (V' : κ' → Set (Fin 3 → ℂ))
    (f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)) (f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
    (E : ι → κ' → (Fin 3 → ℂ) → ℂ) (b : ι → κ' → (Fin 3 → ℂ) → ℂ),
    AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 ∧
    IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
    IsAtlasNbhd U' O' φ' V' {q | ∃ a ζ, q = ℓ' 0 a ζ} ∧
    IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ V' f' ∧
    (∀ p q, AtlasMapsTo O φ O' φ' V f p q → AtlasMapsTo O' φ' O φ V' f' q p) ∧
    (∀ p q, AtlasMapsTo O' φ' O φ V' f' q p → AtlasMapsTo O φ O' φ' V f p q) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O φ O' φ' V f (ℓ x a ζ) (ℓ' (ψ x) (r a ζ).1 (r a ζ).2)) ∧
    (∀ a ζ, AtlasMapsTo O φ O' φ' V f (ℓ 0 a ζ) (ℓ' 0 a ζ)) ∧
    (∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E i i' y)
      {y | y ∈ V i ∧ AtlasInChart O' (f (i, y)) i'} ∧
      DifferentiableOn ℂ (fun y => b i i' y) {y | y ∈ V i ∧ AtlasInChart O' (f (i, y)) i'}) ∧
    (∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O φ (i, y) (i₂, y₂) → AtlasInChart O' (f (i, y)) i' →
      AtlasInChart O' (f (i₂, y₂)) i₂' →
      E i₂ i₂' y₂ * lam i i₂ y = lam' i' i₂' (atlasCoord φ' (f (i, y)) i') * E i i' y) ∧
    (∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ V i → AtlasInChart O' (f (i, y)) i' →
      E i i' y ≠ 0 ∧
      aK' i' (atlasCoord φ' (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ' (f (i, y')) i') y).det =
        E i i' y ^ 4 * aK i y ∧
      ∀ w, τ' i' (atlasCoord φ' (f (i, y)) i')
          (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) i') y w) = E i i' y ^ 2 * τ i y w) ∧
    (∀ a ζ (i : ι) (i' : κ'), AtlasInChart O (ℓ 0 a ζ) i →
      atlasCoord φ (ℓ 0 a ζ) i ∈ V i →
      AtlasInChart O' (f (i, atlasCoord φ (ℓ 0 a ζ) i)) i' →
      AtlasInChart O' (ℓ' 0 a ζ) i' →
      κ a ζ i = E i i' (atlasCoord φ (ℓ 0 a ζ) i) * κc' a ζ i') ∧
    (∀ (i j : ι) (i' j' : κ') (y : Fin 3 → ℂ), y ∈ O i j → y ∈ V i → φ i j y ∈ V j →
      AtlasInChart O' (f (i, y)) i' → AtlasInChart O' (f (j, φ i j y)) j' →
      β i j y - E i i' y ^ 6 * β' i' j' (atlasCoord φ' (f (i, y)) i') =
        lam i j y ^ 6 * b j j' (φ i j y) - b i i' y)

end ProjectiveTwistorEinsteinGerms.Cards
