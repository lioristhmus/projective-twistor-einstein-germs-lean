module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_proj_cotangent_v1

/-!
# Theorem 8.2 (Block CL-B): Projectivized Cotangent Contact Germ & Conormal Sky Comparison (`T_8_2_cotangent_contact_comparison_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the contact-geometric core
of Theorem 8.2 (the v1.1 manuscript, §8.2 L1592–1624):

1. **Projectivized cotangent contact 5-fold (`CL1`)**: for every 3D holomorphic atlas `(U, O, φ)`,
   `projCotangent` yields an `IsHoloAtlas 5` and an `IsHoloContact` structure with tautological
   1-form `projCotAlpha` and contact line transition `projCotC φ`.
2. **Annihilator map `C(z) = Ann(dρ(𝒟_z))` & automatic local biholomorphism via Levi pairing
   (`CL4`–`CL5`, L1601–1615)**: for every 5D contact manifold `(U, O, φ, α, c)`, 3D complex
   manifold `(U3, O3, φ3)`, and alpha-submersion `(V, ρ)` (`IsAlphaSubmersion`):
   - unique nonzero annihilator covector `ξ = annihilatorCovector α φ3 ρ i y j`;
   - well-defined holomorphic atlas map `C = annihilatorMap α φ3 ρ : V → ℙ(T^* Z_3)` covering `ρ`;
   - exact tautological contact pullback `C^* α_taut = (ξ l)⁻¹ • α` intertwining `c` and `projCotC`;
   - bijective differential `dC` at every point of `V` (proved from `IsHoloContact` nondegeneracy
     and symmetry of second derivatives, without assuming injectivity of `dC`), yielding local
     holomorphic inverses;
   - conormal landing `IsConormalToCurve` for any Legendrian family projecting onto a curve.
3. **Compact-surface germ biholomorphism extension (`CL7`, L1619)**: any holomorphic atlas map
   between finite-atlas 5D complex manifolds (`[Nonempty ι]`) that is a local biholomorphism along
   a compact chart-covered subset `K` and injective on `K` modulo `AtlasSame` restricts to an actual
   `AtlasGermIso` on open neighborhoods of `K` and its image.
4. **Unconditional flat chiral limit comparisons on BOTH axes (`U⁻ = 0` and `U⁺ = 0`, L1623)**:
   `flatTwistor3` (`Z₀ = Tot(𝒪(1)²)`) and `flatRayContact` (`D_5_flat_incidence_charts`) are
   holomorphic contact atlases; both chiral submersions `flatAlphaSubmersionPlus` and
   `flatAlphaSubmersionMinus` satisfy `IsAlphaSubmersion`; their annihilator maps yield explicit
   `IsContactSkyComparison`s sending `flatRaySky x` onto `flatConormalSkyPlus x` (resp.
   `flatConormalSkyMinus x`, with spin factors and rulings interchanged) for all `x : MPt`, with
   exact conormal landing and `𝒪(1, 1)` contact line intertwining.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- Theorem 8.2 (Block CL-B): independent `ℙ(T^* Z)` contact 5-fold atlas, general annihilator
local biholomorphism and conormal landing from `IsAlphaSubmersion`, compact-surface germ
biholomorphism extension (L1619), and unconditional flat chiral limit `IsContactSkyComparison` on
both pure chiral axes (`U⁻ = 0` and `U⁺ = 0`). -/
def T_8_2_cotangent_contact_comparison_v1 : Prop :=
  -- (1) Projectivized cotangent bundle of any 3D complex manifold is a 5D holomorphic contact manifold
  (∀ (ι : Type) (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)),
    IsHoloAtlas 3 U O φ →
    IsHoloAtlas 5 (projCotU U) (projCotO O φ) (projCotPhi φ) ∧
    IsHoloContact (projCotU U) (projCotO O φ) (projCotPhi φ) projCotAlpha (projCotC φ)) ∧
  -- (2) General annihilator map C(z) = Ann(dρ(𝒟_z)): uniqueness, contact pullback, local biholomorphism, conormal landing
  (∀ (ι κ : Type)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (U3 : κ → Set (Fin 3 → ℂ)) (O3 : κ → κ → Set (Fin 3 → ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsHoloAtlas 3 U3 O3 φ3 →
    IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ →
    let C := annihilatorMap α φ3 ρ
    -- (2a) Unique nonzero annihilator covector and atlas-map well-definedness covering ρ
    (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O3 (ρ (i, y)) j →
      let ξ := annihilatorCovector α φ3 ρ i y j
      ξ ≠ 0 ∧ IsAnnihilatorCovector α φ3 ρ i y j ξ ∧
      ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ' → ξ' = ξ) ∧
    IsAtlasMapOn O φ (projCotO O3 φ3) (projCotPhi φ3) V C ∧
    (∀ (i : ι) (y : Fin 5 → ℂ), y ∈ V i →
      (C (i, y)).2 ∈ projCotU U3 (C (i, y)).1 ∧
      projCotProj (C (i, y)) = ρ (i, y)) ∧
    -- (2b) Exact tautological contact pullback and contact-line intertwining
    (∀ (i : ι) (y : Fin 5 → ℂ) (jl : κ × Fin 3), y ∈ V i →
      AtlasInChart (projCotO O3 φ3) (C (i, y)) jl →
      let ξ := annihilatorCovector α φ3 ρ i y jl.1
      ξ jl.2 ≠ 0 ∧
      (∀ v : Fin 5 → ℂ,
        projCotAlpha jl (atlasCoord (projCotPhi φ3) (C (i, y)) jl)
          (fderiv ℂ (fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl) y v) =
          (ξ jl.2)⁻¹ * α i y v)) ∧
    (∀ (i₁ i₂ : ι) (jl₁ jl₂ : κ × Fin 3) (y₁ y₂ : Fin 5 → ℂ),
      y₁ ∈ V i₁ → y₂ ∈ V i₂ → AtlasSame O φ (i₁, y₁) (i₂, y₂) →
      AtlasInChart (projCotO O3 φ3) (C (i₁, y₁)) jl₁ →
      AtlasInChart (projCotO O3 φ3) (C (i₂, y₂)) jl₂ →
      (annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2)⁻¹ * c i₁ i₂ y₁ =
        projCotC φ3 jl₁ jl₂ (atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₁) *
          (annihilatorCovector α φ3 ρ i₁ y₁ jl₁.1 jl₁.2)⁻¹) ∧
    -- (2c) Automatic local biholomorphism via perfect contact Levi pairing (L1611–1613)
    (∀ (i : ι) (y : Fin 5 → ℂ) (jl : κ × Fin 3), y ∈ V i →
      AtlasInChart (projCotO O3 φ3) (C (i, y)) jl →
      let f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl
      Function.Bijective (fderiv ℂ f_loc y) ∧
      ∃ (W_src W_tgt : Set (Fin 5 → ℂ)) (g_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
        IsOpen W_src ∧ IsOpen W_tgt ∧ y ∈ W_src ∧ f_loc y ∈ W_tgt ∧
        W_src ⊆ V i ∧ W_tgt ⊆ projCotU U3 jl ∧
        (∀ y' ∈ W_src, AtlasInChart (projCotO O3 φ3) (C (i, y')) jl ∧ f_loc y' ∈ W_tgt) ∧
        DifferentiableOn ℂ f_loc W_src ∧ DifferentiableOn ℂ g_loc W_tgt ∧
        (∀ y' ∈ W_src, g_loc (f_loc y') = y') ∧
        (∀ w' ∈ W_tgt, g_loc w' ∈ W_src ∧ f_loc (g_loc w') = w')) ∧
    -- (2d) Conormal landing for Legendrian curves projecting onto a 3-fold curve (L1614–1615)
    (∀ (i : ι) (σ : ℂ → Fin 5 → ℂ) (γ : ℂ → κ × (Fin 3 → ℂ)) (ζ : ℂ),
      σ ζ ∈ V i → DifferentiableAt ℂ σ ζ →
      α i (σ ζ) (deriv σ ζ) = 0 →
      (∀ᶠ ζ' in 𝓝 ζ, AtlasSame O3 φ3 (ρ (i, σ ζ')) (γ ζ')) →
      IsConormalToCurve φ3 γ ζ (C (i, σ ζ)))) ∧
  -- (3) Compact-surface germ biholomorphism extension (L1619)
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι]
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (K : ι → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    (∀ i, IsOpen (V i) ∧ V i ⊆ U i) →
    (∀ i, IsCompact (K i) ∧ K i ⊆ V i) →
    (∀ i, ∀ y ∈ V i, (f (i, y)).2 ∈ U' (f (i, y)).1) →
    IsAtlasMapOn O φ O' φ' V f →
    (∀ i, ∀ y ∈ K i, ∀ j, AtlasInChart O' (f (i, y)) j →
      Function.Bijective (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y)) →
    (∀ i₁ i₂, ∀ y₁ ∈ K i₁, ∀ y₂ ∈ K i₂,
      AtlasSame O' φ' (f (i₁, y₁)) (f (i₂, y₂)) → AtlasSame O φ (i₁, y₁) (i₂, y₂)) →
    let S : Set (ι × (Fin 5 → ℂ)) := {p | p.2 ∈ K p.1}
    let S' : Set (κ × (Fin 5 → ℂ)) := f '' S
    ∃ (W : ι → Set (Fin 5 → ℂ)) (W' : κ → Set (Fin 5 → ℂ))
      (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
      (∀ i, W i ⊆ V i) ∧
      IsAtlasNbhd U O φ W S ∧ IsAtlasNbhd U' O' φ' W' S' ∧
      IsAtlasMapOn O φ O' φ' W f ∧ IsAtlasMapOn O' φ' O φ W' f' ∧
      (∀ p q, AtlasMapsTo O φ O' φ' W f p q → AtlasMapsTo O' φ' O φ W' f' q p) ∧
      (∀ p q, AtlasMapsTo O' φ' O φ W' f' q p → AtlasMapsTo O φ O' φ' W f p q) ∧
      AtlasGermIso U O φ U' O' φ' S S') ∧
  -- (4) Unconditional flat chiral limit contact-sky comparisons on both pure axes (U⁻ = 0 and U⁺ = 0)
  (IsHoloAtlas 3 flatTwistorU flatTwistorO flatTwistorPhi ∧
    IsHoloAtlas 5 flatRayU k5Overlap k5Transition ∧
    IsHoloContact flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier ∧
    IsAlphaSubmersion flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM)
      flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionPlus ∧
    IsAlphaSubmersion flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM)
      flatTwistorU flatTwistorO flatTwistorPhi flatRayU flatAlphaSubmersionMinus ∧
    (∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ),
      IsConormalToCurve flatTwistorPhi (fun ζ => flatTwistorLinePlus x b ζ) z.2
        (flatConormalSkyPlus x a b z) ∧
      IsConormalToCurve flatTwistorPhi (fun ϱ => flatTwistorLineMinus x a ϱ) z.1
        (flatConormalSkyMinus x a b z)) ∧
    (∃ (V : K5Chart → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
      (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsContactSkyComparison
        flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier flatRaySky
        (projCotU flatTwistorU) (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        projCotAlpha (projCotC flatTwistorPhi) flatConormalSkyPlus
        id V V' (annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionPlus) f' μ) ∧
    (∃ (V : K5Chart → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
      (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsContactSkyComparison
        flatRayU k5Overlap k5Transition (fun _ => k5AlphaCLM) k5Multiplier flatRaySky
        (projCotU flatTwistorU) (projCotO flatTwistorO flatTwistorPhi) (projCotPhi flatTwistorPhi)
        projCotAlpha (projCotC flatTwistorPhi) flatConormalSkyMinus
        id V V' (annihilatorMap (fun _ => k5AlphaCLM) flatTwistorPhi flatAlphaSubmersionMinus) f' μ))

end ProjectiveTwistorEinsteinGerms.Cards

end
