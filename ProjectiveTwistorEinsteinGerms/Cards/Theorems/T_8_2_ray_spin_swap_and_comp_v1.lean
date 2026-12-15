module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_curved_chiral_cotangent_v1

/-!
# Theorem 8.2 (Block CL-C2): Spin-Factor Swap Functor and Contact-Sky Comparison Composition (`T_8_2_ray_spin_swap_and_comp_v1`)

Pure statement card packaging the functorial machinery needed to transport the curved `U⁻ = 0`
cotangent comparison of `T_8_2_curved_alpha_submersion_v1` to:
1. the opposite pure-chiral axis `U⁺ = 0` (via the strict involution `spinSwapRayTuple` and
   `spinSwapRayHom`, preserving `IsRayObjectT`, `RayRecoversT`, `IsRayComparisonT`,
   `IsContactDualTranslation`, `IsProp81ChartComparison`, and `IsFixedMarkIsometryVia`);
2. arbitrary independently admitted ray objects `IsRayObjectT Λ S` (converting any
   `IsRayComparisonT` into an `IsContactSkyComparison` with canonical contact-line multiplier
   `rayComparisonContactMult`, composing `IsContactSkyComparison`s along the central sky,
   transporting `IsContactSkyComparison` across `spinSwapRayTuple` / `curvedConormalSkySwapped`,
   and lifting local contact biholomorphisms into `IsCotangentChartLift`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem 8.2 (Block CL-C2): strict involutivity and preservation properties of
`spinSwapRayTuple` / `spinSwapRayHom`, conversion of `IsRayComparisonT` to `IsContactSkyComparison`,
general composition of `IsContactSkyComparison`s, chirality-swapped conormal sky transport, and
holomorphic `P81SourceComparison` chart lifts into `ℙ(T^* Z_±)`. -/
def T_8_2_ray_spin_swap_and_comp_v1 : Prop :=
  -- (1) Strict involutive spin-factor swap functor on ray objects, comparisons, and Prop 8.1 charts
  ((∀ (ι : Type) (S : RayTuple ι), spinSwapRayTuple (spinSwapRayTuple S) = S) ∧
    (∀ (ι κ : Type) (h : RayHom ι κ), spinSwapRayHom (spinSwapRayHom h) = h) ∧
    (∀ (F : Point → Point) (g h : MetricField),
      IsFixedMarkIsometryVia F g h →
      IsFixedMarkIsometryVia (fun x => spinSwapPoint (F (spinSwapPoint x)))
        (spinSwapMetric g) (spinSwapMetric h)) ∧
    (∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι),
      IsRayObjectT Λ S → IsRayObjectT Λ (spinSwapRayTuple S)) ∧
    (∀ (ι : Type) (S : RayTuple ι) (g : MetricField),
      RayRecoversT S g → RayRecoversT (spinSwapRayTuple S) (spinSwapMetric g)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
      IsRayComparisonT S₁ S₂ h →
      IsRayComparisonT (spinSwapRayTuple S₁) (spinSwapRayTuple S₂) (spinSwapRayHom h)) ∧
    (∀ (ι : Type) (S : RayTuple ι) (V : ι → Set (Fin 5 → ℂ))
        (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal →
      IsContactDualTranslation (spinSwapRayTuple S) V Tcal) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
        (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (h : RayHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison),
      IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
      IsProp81ChartComparison (spinSwapRayTuple S₁) (spinSwapRayTuple S₂)
        V₁ Tcal₁ V₂ Tcal₂ (spinSwapRayHom h) i j A)) ∧
  -- (2) Ray comparison -> IsContactSkyComparison with canonical multiplier intertwining c, c'
  (∀ (Λ : ℂ) (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
    IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayComparisonT S₁ S₂ h →
    match S₁, S₂, h with
    | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, _, _, _, _),
      (U₂, O₂, φ₂, α₂, c₂, Q₂, _, _, _, _, _),
      (ψ, V, V', f, f', _) =>
      IsContactSkyComparison
        U₁ O₁ φ₁ α₁ c₁ Q₁
        U₂ O₂ φ₂ α₂ c₂ Q₂
        ψ V V' f f' (rayComparisonContactMult α₁ φ₂ α₂ f)) ∧
  -- (3) Composition of IsContactSkyComparison along the compact central sky
  (∀ (ι κ ν : Type)
    (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
    (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₁ : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q₁ : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
    (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₂ : κ → κ → (Fin 5 → ℂ) → ℂ)
    (Q₂ : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (U₃ : ν → Set (Fin 5 → ℂ)) (O₃ : ν → ν → Set (Fin 5 → ℂ))
    (φ₃ : ν → ν → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₃ : ν → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₃ : ν → ν → (Fin 5 → ℂ) → ℂ)
    (Q₃ : MPt → Bool → Bool → ℂ × ℂ → ν × (Fin 5 → ℂ))
    (ψ₁₂ ψ₂₃ : MPt → MPt)
    (V₁ : ι → Set (Fin 5 → ℂ)) (V₂ W₂ : κ → Set (Fin 5 → ℂ)) (W₃ : ν → Set (Fin 5 → ℂ))
    (f₁₂ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f₂₁ : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (f₂₃ : κ × (Fin 5 → ℂ) → ν × (Fin 5 → ℂ)) (f₃₂ : ν × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (μ₁₂ : ι → κ → (Fin 5 → ℂ) → ℂ) (μ₂₃ : κ → ν → (Fin 5 → ℂ) → ℂ),
    IsHoloAtlas 5 U₁ O₁ φ₁ → IsHoloContact U₁ O₁ φ₁ α₁ c₁ →
    IsHoloAtlas 5 U₂ O₂ φ₂ → IsHoloContact U₂ O₂ φ₂ α₂ c₂ →
    IsHoloAtlas 5 U₃ O₃ φ₃ → IsHoloContact U₃ O₃ φ₃ α₃ c₃ →
    IsContactSkyComparison U₁ O₁ φ₁ α₁ c₁ Q₁ U₂ O₂ φ₂ α₂ c₂ Q₂ ψ₁₂ V₁ V₂ f₁₂ f₂₁ μ₁₂ →
    IsContactSkyComparison U₂ O₂ φ₂ α₂ c₂ Q₂ U₃ O₃ φ₃ α₃ c₃ Q₃ ψ₂₃ W₂ W₃ f₂₃ f₃₂ μ₂₃ →
    (∀ a b z, ∃ a' b' z',
      AtlasMapsTo O₂ φ₂ O₃ φ₃ W₂ f₂₃ (Q₂ 0 a' b' z') (Q₃ 0 a b z)) →
    ∃ (V₁' : ι → Set (Fin 5 → ℂ)) (W₃' : ν → Set (Fin 5 → ℂ))
      (f₁₃ : ι × (Fin 5 → ℂ) → ν × (Fin 5 → ℂ)) (f₃₁ : ν × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ₁₃ : ι → ν → (Fin 5 → ℂ) → ℂ),
      (∀ i, V₁' i ⊆ V₁ i) ∧ (∀ k, W₃' k ⊆ W₃ k) ∧
      (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ) (k : ν),
        y ∈ V₁' i → AtlasInChart O₂ (f₁₂ (i, y)) j →
        atlasCoord φ₂ (f₁₂ (i, y)) j ∈ W₂ j →
        AtlasInChart O₃ (f₁₃ (i, y)) k →
        AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) ∧
        μ₁₃ i k y = μ₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) * μ₁₂ i j y) ∧
      IsContactSkyComparison U₁ O₁ φ₁ α₁ c₁ Q₁ U₃ O₃ φ₃ α₃ c₃ Q₃
        (ψ₂₃ ∘ ψ₁₂) V₁' W₃' f₁₃ f₃₁ μ₁₃) ∧
  -- (4) Transport of IsContactSkyComparison from spinSwapRayTuple S to curvedConormalSkySwapped
  (∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (E_sw : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ_sw : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
    (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
    IsContactSkyComparison
      U O φ α c (fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1))
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E_sw H Γ)
      ψ_sw V V' f f' μ →
    IsContactSkyComparison
      U O φ α c Q
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSkySwapped E_sw H Γ)
      (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x))) V V' f f' μ) ∧
  -- (5) Local holomorphic P81SourceComparison chart lift from an IsContactSkyComparison
  (∀ (ι κ : Type)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (μ : ι → κ → (Fin 5 → ℂ) → ℂ),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c →
    IsHoloAtlas 5 U' O' φ' → IsHoloContact U' O' φ' α' c' →
    IsContactSkyComparison U O φ α c Q U' O' φ' α' c' Q' ψ V V' f f' μ →
    ∀ (i : ι) (y₀ : Fin 5 → ℂ) (j : κ),
      y₀ ∈ V i → AtlasInChart O' (f (i, y₀)) j →
      atlasCoord φ' (f (i, y₀)) j ∈ V' j →
      ∃ A : P81SourceComparison,
        y₀ ∈ A.ray.source ∧
        (∀ y ∈ A.ray.source, A.shift y = 0) ∧
        IsCotangentChartLift O' φ' α α' V f μ i j A)

end ProjectiveTwistorEinsteinGerms.Cards

end
