module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_bundle_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_p1p1_standard

/-!
# Maps of `ℙ¹ × ℙ¹` into an atlas, and sections of bundles along them

A map of `ℙ¹ × ℙ¹` into the glued manifold is given on the four standard product charts
(`D_holo_p1p1_standard`: `false` = north coordinate `ζ`, `true` = south `ξ = 1/ζ`, in
each factor) by `σ a b z`, an atlas point. It is well defined when representatives of
the same point of `ℙ¹ × ℙ¹` go to the same point (`IsSkyChartCompatible`).

A section along `σ` of a rank-`r` bundle `G`, twisted by `𝒪(k, l)`, is given by its
fiber coordinates `s a b z i` in every bundle chart `i` containing `σ a b z`: they change
by `G` between bundle charts, and by the multipliers `ζ^k`, `η^l` between the charts of
`ℙ¹ × ℙ¹` (the same convention as `IsP1P1Section`). The scalar version is for line
bundles with scalar transitions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(a, z)` and `(a', z')` represent the same point of `ℙ¹` in the standard charts. -/
def P1Same (a : Bool) (z : ℂ) (a' : Bool) (z' : ℂ) : Prop :=
  (a = a' ∧ z = z') ∨ (a ≠ a' ∧ z ≠ 0 ∧ z' = z⁻¹)

/-- `(a, b, z)` and `(a', b', z')` represent the same point of `ℙ¹ × ℙ¹`. -/
def P1P1Same (a b : Bool) (z : ℂ × ℂ) (a' b' : Bool) (z' : ℂ × ℂ) : Prop :=
  P1Same a z.1 a' z'.1 ∧ P1Same b z.2 b' z'.2

/-- `σ` is a well-defined map from `ℙ¹ × ℙ¹` into the glued manifold. -/
def IsSkyChartCompatible {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) :
    Prop :=
  ∀ a b z a' b' z', P1P1Same a b z a' b' z' → AtlasSame O φ (σ a b z) (σ a' b' z')

/-- `σ` is an embedding: injective on points of `ℙ¹ × ℙ¹`, with injective derivative in
every chart containing the image point. -/
def IsSkyEmbedding {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) :
    Prop :=
  (∀ a b z a' b' z', AtlasSame O φ (σ a b z) (σ a' b' z') → P1P1Same a b z a' b' z') ∧
  (∀ a b z j, AtlasInChart O (σ a b z) j →
    Function.Injective (fderiv ℂ (fun z' => atlasCoord φ (σ a b z') j) z))

/-- `s` is a holomorphic section along `σ` of the rank-`r` bundle `G`, twisted by `𝒪(k, l)`. -/
def IsSkyVecSection {ι : Type} {n r : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (k l : ℤ)
    (s : Bool → Bool → ℂ × ℂ → ι → (Fin r → ℂ)) : Prop :=
  (∀ a b i, DifferentiableOn ℂ (fun z => s a b z i) {z | AtlasInChart O (σ a b z) i}) ∧
  (∀ a b z i j, AtlasInChart O (σ a b z) i → AtlasInChart O (σ a b z) j →
    s a b z j = (G i j (atlasCoord φ (σ a b z) i)).mulVec (s a b z i)) ∧
  (∀ (b : Bool) (z : ℂ × ℂ) i, z.1 ≠ 0 → AtlasInChart O (σ false b z) i →
    AtlasInChart O (σ true b (z.1⁻¹, z.2)) i →
    s false b z i = z.1 ^ k • s true b (z.1⁻¹, z.2) i) ∧
  (∀ (a : Bool) (z : ℂ × ℂ) i, z.2 ≠ 0 → AtlasInChart O (σ a false z) i →
    AtlasInChart O (σ a true (z.1, z.2⁻¹)) i →
    s a false z i = z.2 ^ l • s a true (z.1, z.2⁻¹) i)

/-- `s` is a holomorphic section along `σ` of the line bundle `lam`, twisted by `𝒪(k, l)`. -/
def IsSkyLineSection {ι : Type} {n : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (lam : ι → ι → (Fin n → ℂ) → ℂ)
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (k l : ℤ)
    (s : Bool → Bool → ℂ × ℂ → ι → ℂ) : Prop :=
  (∀ a b i, DifferentiableOn ℂ (fun z => s a b z i) {z | AtlasInChart O (σ a b z) i}) ∧
  (∀ a b z i j, AtlasInChart O (σ a b z) i → AtlasInChart O (σ a b z) j →
    s a b z j = lam i j (atlasCoord φ (σ a b z) i) * s a b z i) ∧
  (∀ (b : Bool) (z : ℂ × ℂ) i, z.1 ≠ 0 → AtlasInChart O (σ false b z) i →
    AtlasInChart O (σ true b (z.1⁻¹, z.2)) i →
    s false b z i = z.1 ^ k * s true b (z.1⁻¹, z.2) i) ∧
  (∀ (a : Bool) (z : ℂ × ℂ) i, z.2 ≠ 0 → AtlasInChart O (σ a false z) i →
    AtlasInChart O (σ a true (z.1, z.2⁻¹)) i →
    s a false z i = z.2 ^ l * s a true (z.1, z.2⁻¹) i)

/-- A section along `σ` vanishes nowhere. -/
def SkyNowhereZero {ι : Type} {n : ℕ} {F : Type} [Zero F] (O : ι → ι → Set (Fin n → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (s : Bool → Bool → ℂ × ℂ → ι → F) : Prop :=
  ∀ a b z i, AtlasInChart O (σ a b z) i → s a b z i ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
