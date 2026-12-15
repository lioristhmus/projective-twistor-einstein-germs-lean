module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_ray_affine_reality_v1

/-!
# Section 8.4 Blocks LR5–LR6 Core: Antiholomorphic Conjugation Functor on Ray Objects and Prop 8.1 Charts (`T_8_4_ray_reality_functor_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) packaging the algebraic and geometric
conjugation functoriality used by `T_8_4_ray_affine_reality_v1`:
1. Strict involutivity (`conjRayTuple`, `conjRayHom`, `conjP81Comparison`) and `P81SourceComparison`
   conjugation functoriality (`affine`, `comp`, `inverse`, `identity`, `IsContactAffine`,
   `P81OverlapSquare`);
2. Functorial preservation of `IsRayObjectT`, `RayRecoversT`, `IsRayComparisonT`,
   `RayComparisonGermEqT`, `IsContactDualTranslation`, `IsCalibratedChartTransition`,
   `IsProp81ChartComparison`, and holomorphic square-root branch conjugation of `A.unit`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_4_ray_reality_functor_v1 : Prop :=
  -- (1) Strict involutivity and P81SourceComparison conjugation functoriality
  ((∀ (ι : Type) (S : RayTuple ι), conjRayTuple (conjRayTuple S) = S) ∧
    (∀ (ι κ : Type) (h : RayHom ι κ), conjRayHom (conjRayHom h) = h) ∧
    (∀ A : P81SourceComparison, conjP81Comparison (conjP81Comparison A) = A) ∧
    (∀ (A : P81SourceComparison) (p : P81AffineChart),
      (conjP81Comparison A).affine p = conjAffinePt (A.affine (conjAffinePt p))) ∧
    (∀ (A B : P81SourceComparison),
      (conjP81Comparison A).comp (conjP81Comparison B) = conjP81Comparison (A.comp B)) ∧
    (∀ (A : P81SourceComparison),
      (conjP81Comparison A).inverse = conjP81Comparison A.inverse) ∧
    (∀ (U : Set P81RayChart) (hU : IsOpen U)
        (hU' : IsOpen (conjVec ⁻¹' U)),
      conjP81Comparison (P81SourceComparison.identity U hU) =
        P81SourceComparison.identity (conjVec ⁻¹' U) hU') ∧
    (∀ (A : P81SourceComparison) (α β : P81ContactForm),
      A.IsContactAffine α β →
      (conjP81Comparison A).IsContactAffine
        (fun y => conjCLM (α (conjVec y))) (fun y => conjCLM (β (conjVec y)))) ∧
    (∀ (before after : OpenPartialHomeomorph P81RayChart P81RayChart)
        (F G : P81RayChart → P81RayChart) (D E S : Set P81RayChart),
      P81OverlapSquare before after F G D E S →
      P81OverlapSquare (conjP81Ray before) (conjP81Ray after)
        (fun y => conjVec (F (conjVec y))) (fun y => conjVec (G (conjVec y)))
        (conjVec ⁻¹' D) (conjVec ⁻¹' E) (conjVec ⁻¹' S))) ∧
  -- (2) Functorial preservation of ray objects, recovery, comparisons, calibrations, and Prop 8.1 charts
  ((∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι),
      IsRayObjectT Λ S → IsRayObjectT (star Λ) (conjRayTuple S)) ∧
    (∀ (ι : Type) (S : RayTuple ι) (g : MetricField),
      RayRecoversT S g → RayRecoversT (conjRayTuple S) (conjMetric g)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
      IsRayComparisonT S₁ S₂ h →
      IsRayComparisonT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h₁ h₂ : RayHom ι κ),
      RayComparisonGermEqT S₁ S₂ h₁ h₂ →
      RayComparisonGermEqT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h₁) (conjRayHom h₂)) ∧
    (∀ (ι : Type) (S : RayTuple ι)
        (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal →
      IsContactDualTranslation (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)) ∧
    (∀ (ι : Type) (S : RayTuple ι)
        (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (i i' : ι) (Φ : P81SourceComparison),
      IsCalibratedChartTransition S V Tcal i i' Φ →
      IsCalibratedChartTransition (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)
        i i' (conjP81Comparison Φ)) ∧
    (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
        (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (h : RayHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison),
      IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
      IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
        (conjAtlasSets V₁) (conjVecField Tcal₁) (conjAtlasSets V₂) (conjVecField Tcal₂)
        (conjRayHom h) i j (conjP81Comparison A)) ∧
    (∀ (A : P81SourceComparison) (y₀ : P81RayChart) (r : P81RayChart → ℂ) (r₀ : ℂ),
      AnalyticAt ℂ r y₀ → r y₀ = r₀ →
      (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = A.unit z) →
      let rc : P81RayChart → ℂ := fun z => star (r (conjVec z))
      AnalyticAt ℂ rc (conjVec y₀) ∧ rc (conjVec y₀) = star r₀ ∧
      (∀ᶠ z in 𝓝 (conjVec y₀), rc z ≠ 0 ∧ rc z ^ 2 = (conjP81Comparison A).unit z)))

end ProjectiveTwistorEinsteinGerms.Cards

end
