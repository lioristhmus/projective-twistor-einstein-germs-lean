module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Glue the restrictions at a fixed parameter of the joint ordinary
comparison on the closed hemispheres. The coordinate map is the prescribed
hit map itself. The inverse agrees as an atlas germ with every specified
local inverse, and the lift and comparison cochain restrict to the given
germs in every visible chart. -/
def T_7_4_same_ordinary_atlas_v5 : Prop :=
  ∀ {ι : Type} {Λ₀ : ℂ} (Z : OrdinaryTuple Bool) (W : OrdinaryTuple ι)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (X : Point → Point)
    (σ : Bool → Point × ℂ → ℂ)
    (Y : Bool → (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
    (D : Bool → ι → Set (Fin 3 → ℂ))
    (N d : Bool → ι → (Fin 3 → ℂ) → ℂ),
    IsOrdinaryTuple Λ₀ Z → IsOrdinaryTuple Λ₀ W → Z.ℓ = e1QuotientSkyLine H →
    let c := fun z : ℂ => (![0,0,z] : Fin 3 → ℂ)
    let F := fun a i y => atlasCoord W.φ (Y a y) i
    (∀ a (z : ℂ), ‖z‖ ≤ 1 → H a (0,z) = c z ∧ ContinuousAt (H a) (0,z) ∧
      Y a (c z) = W.ℓ 0 a z ∧ (∃ i, c z ∈ D a i) ∧
      ∀ᶠ u in 𝓝 ((0 : Point),z), ‖u.2‖ ≤ 1 →
        AtlasSame W.O W.φ (Y a (H a u)) (W.ℓ (X u.1) a (σ a u))) →
    (∀ a i, IsOpen (D a i) ∧ ∀ y ∈ D a i, AtlasInChart W.O (Y a y) i) →
    (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i →
      Z.κ a z a = N a i (c z) * W.κ a z i ∧
      ∃ I : (Fin 3 → ℂ) → (Fin 3 → ℂ),
        (∀ᶠ w in 𝓝 (F a i (c z)), DifferentiableAt ℂ I w ∧ F a i (I w) = w) ∧
        ∀ᶠ y in 𝓝 (c z), I (F a i y) = y ∧ y ∈ Z.U a ∧
          DifferentiableAt ℂ (F a i) y ∧ DifferentiableAt ℂ (N a i) y ∧
          DifferentiableAt ℂ (d a i) y ∧ N a i y ≠ 0 ∧
          W.aK i (F a i y) * (transJac (F a i) y).det = N a i y ^ 4 * Z.aK a y ∧
          ∀ w, W.τ i (F a i y) (fderiv ℂ (F a i) y w) = N a i y ^ 2 * Z.τ a y w) →
    (∀ a i j (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i → c z ∈ D a j →
      ∀ᶠ y in 𝓝 (c z), N a j y = W.lam i j (F a i y) * N a i y ∧
        0 - N a i y ^ 6 * W.β i j (F a i y) = d a j y - d a i y) →
    (∀ z : ℂ, ‖z‖ = 1 → ∀ i j, c z ∈ D false i → c z⁻¹ ∈ D true j →
      ∀ᶠ y in 𝓝 (c z), let w := Z.φ false true y
        F false i y ∈ W.O i j ∧ W.φ i j (F false i y) = F true j w ∧
        N true j w * Z.lam false true y = W.lam i j (F false i y) * N false i y ∧
        Z.β false true y - N false i y ^ 6 * W.β i j (F false i y) =
          Z.lam false true y ^ 6 * d true j w - d false i y) →
    let f := fun p : Bool × (Fin 3 → ℂ) => Y p.1 p.2
    ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
      (g : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
      (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd Z.U Z.O Z.φ V {p | ∃ a z, p = Z.ℓ 0 a z} ∧
      IsAtlasNbhd W.U W.O W.φ V' {p | ∃ a z, p = W.ℓ 0 a z} ∧
      IsAtlasMapOn Z.O Z.φ W.O W.φ V f ∧ IsAtlasMapOn W.O W.φ Z.O Z.φ V' g ∧
      (∀ p q, AtlasMapsTo Z.O Z.φ W.O W.φ V f p q ↔ AtlasMapsTo W.O W.φ Z.O Z.φ V' g q p) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a z,
        AtlasMapsTo Z.O Z.φ W.O W.φ V f (Z.ℓ x a z) (W.ℓ (X x) (r a z).1 (r a z).2)) ∧
      (∀ a z, AtlasMapsTo Z.O Z.φ W.O W.φ V f (Z.ℓ 0 a z) (W.ℓ 0 a z)) ∧
      (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ D a i →
        (∀ᶠ y in 𝓝 (c z), y ∈ V a ∧ L a i y = N a i y ∧ v a i y = d a i y) ∧
        ∀ I : (Fin 3 → ℂ) → (Fin 3 → ℂ), ContinuousAt I (F a i (c z)) →
          I (F a i (c z)) = c z → (∀ᶠ w in 𝓝 (F a i (c z)), F a i (I w) = w) →
          ∀ᶠ w in 𝓝 (F a i (c z)), w ∈ V' i ∧ AtlasSame Z.O Z.φ (g (i,w)) (a,I w) ∧
            L a i (I w) = N a i (I w) ∧ v a i (I w) = d a i (I w)) ∧
      let U := fun a i => {y | y ∈ V a ∧ AtlasInChart W.O (Y a y) i}
      (∀ a i, IsOpen (U a i) ∧ DifferentiableOn ℂ (F a i) (U a i) ∧
        DifferentiableOn ℂ (L a i) (U a i) ∧ DifferentiableOn ℂ (v a i) (U a i) ∧
        ∀ y ∈ U a i, L a i y ≠ 0 ∧
          W.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * Z.aK a y ∧
          ∀ w, W.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * Z.τ a y w) ∧
      (∀ a b i j y w, y ∈ U a i → w ∈ U b j → AtlasSame Z.O Z.φ (a,y) (b,w) →
        L b j w * Z.lam a b y = W.lam i j (F a i y) * L a i y ∧
        Z.β a b y - L a i y ^ 6 * W.β i j (F a i y) = Z.lam a b y ^ 6 * v b j w - v a i y) ∧
      ∀ a z b i, AtlasInChart Z.O (Z.ℓ 0 a z) b → atlasCoord Z.φ (Z.ℓ 0 a z) b ∈ U b i →
        AtlasInChart W.O (W.ℓ 0 a z) i →
        Z.κ a z b = L b i (atlasCoord Z.φ (Z.ℓ 0 a z) b) * W.κ a z i

end ProjectiveTwistorEinsteinGerms.Cards
end
