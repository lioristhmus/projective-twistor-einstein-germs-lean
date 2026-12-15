module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

/-!
# Intrinsic Contact-Dual Calibration and Chart Comparisons (`T_8_1_contact_dual_calibration_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving for every independently admitted
ray object `IsRayObjectT Λ S` (finite chart atlas):
1. Every chart neighborhood of any central-sky point is covered by nearby skies `Q x` (`x ∈ W₀`).
2. Existence (with central-sky saturation across all charts covering the central sky) and germ
   uniqueness of the intrinsic contact-dual translation frame `IsContactDualTranslation S V Tcal`
   (via recognition to the canonical ray geometry and pullback along
   `T_8_1_comparison_frame_pullback_v1`).
3. Existence of holomorphic calibrated contact-affine chart transitions
   `IsCalibratedChartTransition S V Tcal i i' Φ` at every central-sky overlap point.
4. Existence of holomorphic Proposition 8.1 contact-affine chart comparisons
   `IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A` for any `IsRayComparisonT S₁ S₂ h`.

Manuscript reference: the v1.1 manuscript, §8.1 Proposition 8.1
(L1517–1565).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Central-sky neighborhood covering, existence (with central-sky saturation across all charts)
and germ uniqueness of the intrinsic contact-dual translation frame `IsContactDualTranslation`,
existence of calibrated chart transitions `IsCalibratedChartTransition`, and existence of
Proposition 8.1 contact-affine chart comparisons `IsProp81ChartComparison`. -/
def T_8_1_contact_dual_calibration_v1 : Prop :=
  -- (1) Central-sky neighborhood covering by nearby skies
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
        ∀ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) →
          ∀ᶠ y in 𝓝 (atlasCoord φ (Q 0 a b z₀) i),
            ∃ x ∈ W₀, ∃ z : ℂ × ℂ,
              AtlasInChart O (Q x a b z) i ∧ atlasCoord φ (Q x a b z) i = y) ∧
  -- (2) Existence (saturated over all central-sky chart representatives) and germ uniqueness of
  --     `IsContactDualTranslation`
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    (∃ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal ∧
      match S with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
          atlasCoord φ (Q 0 a b z₀) i ∈ V i) ∧
    ∀ (V₁ V₂ : ι → Set (Fin 5 → ℂ)) (Tcal₁ Tcal₂ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V₁ Tcal₁ → IsContactDualTranslation S V₂ Tcal₂ →
      match S with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
          atlasCoord φ (Q 0 a b z₀) i ∈ V₁ i → atlasCoord φ (Q 0 a b z₀) i ∈ V₂ i →
          Tcal₁ i =ᶠ[𝓝 (atlasCoord φ (Q 0 a b z₀) i)] Tcal₂ i) ∧
  -- (3) Existence of calibrated contact-affine chart transitions
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal →
      match S with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i i' : ι),
          AtlasInChart O (Q 0 a b z₀) i → AtlasInChart O (Q 0 a b z₀) i' →
          atlasCoord φ (Q 0 a b z₀) i ∈ V i → atlasCoord φ (Q 0 a b z₀) i' ∈ V i' →
          ∃ Φ : P81SourceComparison,
            atlasCoord φ (Q 0 a b z₀) i ∈ Φ.ray.source ∧
            IsCalibratedChartTransition S V Tcal i i' Φ) ∧
  -- (4) Existence of Proposition 8.1 contact-affine chart comparisons
  (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayComparisonT S₁ S₂ h →
      ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₂ V₂ Tcal₂ →
        match S₁, S₂, h with
        | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
          (_, O₂, φ₂, _, _, _, _, _, _, _, _),
          (_, V, V', f, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i →
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
            y₀ ∈ V i → y₀ ∈ V₁ i →
            AtlasInChart O₂ (f (i, y₀)) j →
            atlasCoord φ₂ (f (i, y₀)) j ∈ V' j →
            atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j →
            ∃ A : P81SourceComparison,
              y₀ ∈ A.ray.source ∧
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A)

end ProjectiveTwistorEinsteinGerms.Cards

end
