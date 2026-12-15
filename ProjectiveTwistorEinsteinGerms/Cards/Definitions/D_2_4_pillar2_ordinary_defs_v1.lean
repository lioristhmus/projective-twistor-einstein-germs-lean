module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_recovered_affine_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Theorem 2.4 Pillar 2 Packaging Definitions (`D_2_4_pillar2_ordinary_defs_v1`)

Pure definition card packaging the Pillar 2 (§7, Appendix E, §8.1, manuscript L227–243)
propositions for unified single-`P` assembly in `T_2_4_main_correspondence_v1`:
- `HasRayRecordClassification` (`T_2_4_ray_record_classification`)
- `HasProp81ContactAffineComparisons` (`T_8_1_prop81_contact_affine_comparison_v1`)
- `HasProp73OrdinaryRegistration` (`T_7_3_ordinary_registration`)
- `HasThm74OrdinaryCounitsAndCrossInverses P` (`T_7_4_ordinary_counits_and_cross_inverses` at `P`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators

/-- Object-level ray classification by the two original free curvature records. -/
def HasRayRecordClassification : Prop :=
  ∀ Λ : ℂ,
    (∀ a : OriginalInputRep, IsOriginalInput a →
      ∃ (ι : Type) (_ : Fintype ι) (S : RayTuple ι)
        (g : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
        IsRayObjectT Λ S ∧ RayRecoversT S g ∧
        ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g δ ρ) ∧ OriginalInputEquiv (germInput Λ g δ ρ) a) ∧
    (∀ (ι κ : Type), Fintype ι → Fintype κ → ∀ (S : RayTuple ι) (S' : RayTuple κ)
      (g g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S → IsRayObjectT Λ S' → RayRecoversT S g → RayRecoversT S' g' →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ, IsOriginalInput (germInput Λ g δ₁ ρ₁) →
        IsOriginalInput (germInput Λ g' δ₂ ρ₂) →
        OriginalInputEquiv (germInput Λ g δ₁ ρ₁) (germInput Λ g' δ₂ ρ₂) →
          RayComparableT S S') ∧
    (∀ (ι κ : Type), Fintype ι → Fintype κ → ∀ (S : RayTuple ι) (S' : RayTuple κ)
      (g g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S → IsRayObjectT Λ S' → RayRecoversT S g → RayRecoversT S' g' →
      RayComparableT S S' →
        germPlusRecord Λ g = germPlusRecord Λ g' ∧ germMinusRecord Λ g = germMinusRecord Λ g') ∧
    (∀ (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
      ∃ g, RayRecoversT S g ∧ IsMarkedEinsteinGerm Λ g) ∧
    (∀ g, IsMarkedEinsteinGerm Λ g → ∃ (ι : Type) (_ : Fintype ι) (S : RayTuple ι)
      (g' : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ),
      IsRayObjectT Λ S ∧ RayRecoversT S g' ∧ FixedMarkIsometric g' g)

/-- Full Proposition 8.1 contact-affine source comparisons and affine-operator identities. -/
def HasProp81ContactAffineComparisons : Prop :=
  -- (1) Existence of initialized marked exponentials, unique germ f = Exp₂ ∘ Exp₁⁻¹, lifted ray
  --     comparison h, central-sky saturated calibrated frames (Vₐ, Tcalₐ), non-vacuous coverage
  --     at every central-sky point, chart comparisons A = (K, d, u), retention of I and -Λ/3,
  --     and unique holomorphic central compatible square root of A.unit (L1519–1548, 1557).
  (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
      ∀ (g₁ g₂ : MetricField), RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        germPlusRecord Λ g₁ = germPlusRecord Λ g₂ →
        germMinusRecord Λ g₁ = germMinusRecord Λ g₂ →
        ∃ (χ₁ ψ₁ χ₂ ψ₂ : Point → Point) (h : RayHom ι κ)
          (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsSourceMarkedExponential g₁ χ₁ ψ₁ ∧
          IsSourceMarkedExponential g₂ χ₂ ψ₂ ∧
          IsFixedMarkIsometryVia (χ₂ ∘ ψ₁) g₁ g₂ ∧
          (∀ F : Point → Point, IsFixedMarkIsometryVia F g₁ g₂ →
            F =ᶠ[𝓝 (0 : Point)] (χ₂ ∘ ψ₁)) ∧
          IsRayComparisonT S₁ S₂ h ∧
          (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (χ₂ ∘ ψ₁) ∧
          IsContactDualTranslation S₁ V₁ Tcal₁ ∧
          IsContactDualTranslation S₂ V₂ Tcal₂ ∧
          match S₁, S₂, h with
          | (_, O₁, φ₁, _, _, Q₁, _, H₁, I₁, _, _),
            (_, O₂, φ₂, _, _, Q₂, _, H₂, I₂, _, _),
            (_, V, V', f, _, _) =>
            (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 a b z₀) i →
              atlasCoord φ₁ (Q₁ 0 a b z₀) i ∈ V₁ i) ∧
            (∀ (a b : Bool) (z₀ : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 a b z₀) j →
              atlasCoord φ₂ (Q₂ 0 a b z₀) j ∈ V₂ j) ∧
            (∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i : ι) (j : κ),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i ∧
              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
              y₀ ∈ V i ∧ y₀ ∈ V₁ i ∧
              AtlasInChart O₂ (f (i, y₀)) j ∧
              atlasCoord φ₂ (f (i, y₀)) j ∈ V' j ∧
              atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j) ∧
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i →
              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
              y₀ ∈ V i → y₀ ∈ V₁ i →
              AtlasInChart O₂ (f (i, y₀)) j →
              atlasCoord φ₂ (f (i, y₀)) j ∈ V' j →
              atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j →
              ∃ A : P81SourceComparison,
                y₀ ∈ A.ray.source ∧
                IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A ∧
                (∀ y ∈ A.ray.source,
                  bundleForm (H₁ i y) (I₁ i y) (I₁ i y) = -Λ / 3 ∧
                  bundleForm (H₂ j (A.ray y)) (I₂ j (A.ray y)) (I₂ j (A.ray y)) = -Λ / 3) ∧
                ∀ r₀ : ℂ, r₀ ^ 2 = A.unit y₀ →
                  ∃ r : P81RayChart → ℂ, AnalyticAt ℂ r y₀ ∧ r y₀ = r₀ ∧
                    (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = A.unit z) ∧
                    ∀ s : P81RayChart → ℂ, ContinuousAt s y₀ → s y₀ = r₀ →
                      (∀ᶠ z in 𝓝 y₀, s z ^ 2 = A.unit z) → s =ᶠ[𝓝 y₀] r) ∧
  -- (2) Overlap conjugacy (P81OverlapSquare) for both contact Φ.ray and calibrated affine Φ.affine
  --     transitions (L1549–1555).
  (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayComparisonT S₁ S₂ h →
      ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₂ V₂ Tcal₂ →
        match S₁, S₂, h with
        | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
          (_, _, φ₂, _, _, _, _, _, _, _, _),
          (_, _, _, f, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ i₂ : ι) (j₁ j₂ : κ)
            (Φ₁ Φ₂ A₁ A₂ : P81SourceComparison),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ → AtlasInChart O₁ (Q₁ 0 a b z₀) i₂ →
            let y₀₁ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
            let y₀₂ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₂
            y₀₁ ∈ Φ₁.ray.source → y₀₁ ∈ A₁.ray.source → y₀₂ ∈ A₂.ray.source →
            atlasCoord φ₂ (f (i₁, y₀₁)) j₁ ∈ Φ₂.ray.source →
            IsCalibratedChartTransition S₁ V₁ Tcal₁ i₁ i₂ Φ₁ →
            IsCalibratedChartTransition S₂ V₂ Tcal₂ j₁ j₂ Φ₂ →
            IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₁ j₁ A₁ →
            IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₂ j₂ A₂ →
            ∃ (S : Set P81RayChart)
              (Φ₁Aff Φ₂Aff : OpenPartialHomeomorph P81AffineChart P81AffineChart),
              IsOpen S ∧ y₀₁ ∈ S ∧
              Φ₁Aff.source = Φ₁.affineSource ∧ (∀ p, Φ₁Aff p = Φ₁.affine p) ∧
              Φ₂Aff.source = Φ₂.affineSource ∧ (∀ p, Φ₂Aff p = Φ₂.affine p) ∧
              P81OverlapSquare Φ₁.ray Φ₂.ray A₁.ray A₂.ray A₁.ray.source A₂.ray.source S ∧
              (∀ w ∈ A₁.ray '' S, Φ₂.ray w = A₂.ray (Φ₁.ray (A₁.ray.symm w))) ∧
              P81OverlapSquare Φ₁Aff Φ₂Aff A₁.affine A₂.affine
                A₁.affineSource A₂.affineSource (S ×ˢ Set.univ) ∧
              ∀ p ∈ A₁.affine '' (S ×ˢ Set.univ),
                Φ₂.affine p = A₂.affine (Φ₁.affine (A₁.inverse.affine p))) ∧
  -- (3) Composition, identity, and inverse coherence on open neighborhoods U ×ˢ Set.univ
  --     (L1559–1567).
  ((∀ (Λ : ℂ) (ι κ μ : Type), Fintype ι → Fintype κ → Fintype μ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (S₃ : RayTuple μ)
      (h₁₂ : RayHom ι κ) (h₂₃ : RayHom κ μ) (h₁₃ : RayHom ι μ),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayObjectT Λ S₃ →
      IsRayComparisonT S₁ S₂ h₁₂ → IsRayComparisonT S₂ S₃ h₂₃ → IsRayComparisonT S₁ S₃ h₁₃ →
      (fun x => RayHom.base h₂₃ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] RayHom.base h₁₃ →
      ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₃ : μ → Set (Fin 5 → ℂ)) (Tcal₃ : μ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S₁ V₁ Tcal₁ →
        IsContactDualTranslation S₂ V₂ Tcal₂ →
        IsContactDualTranslation S₃ V₃ Tcal₃ →
        match S₁ with
        | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι) (i₂ : κ) (i₃ : μ)
            (A₁₂ A₂₃ A₁₃ : P81SourceComparison),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
            y₀ ∈ A₁₂.ray.source → A₁₂.ray y₀ ∈ A₂₃.ray.source → y₀ ∈ A₁₃.ray.source →
            IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ A₁₂ →
            IsProp81ChartComparison S₂ S₃ V₂ Tcal₂ V₃ Tcal₃ h₂₃ i₂ i₃ A₂₃ →
            IsProp81ChartComparison S₁ S₃ V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ A₁₃ →
            ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
              U ⊆ (A₁₂.comp A₂₃).ray.source ∧ U ⊆ A₁₃.ray.source ∧
              Set.EqOn (A₁₂.comp A₂₃).ray A₁₃.ray U ∧
              Set.EqOn (A₁₂.comp A₂₃).unit A₁₃.unit U ∧
              Set.EqOn (A₁₂.comp A₂₃).shift A₁₃.shift U ∧
              Set.EqOn (A₁₂.comp A₂₃).affine A₁₃.affine (U ×ˢ Set.univ)) ∧
   (∀ (Λ : ℂ) (ι : Type), Fintype ι →
    ∀ (S : RayTuple ι) (h : RayHom ι ι),
      IsRayObjectT Λ S → IsRayComparisonT S S h →
      RayHom.base h =ᶠ[𝓝 (0 : MPt)] id →
      ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S V Tcal →
        match S with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (A : P81SourceComparison),
            AtlasInChart O (Q 0 a b z₀) i →
            let y₀ := atlasCoord φ (Q 0 a b z₀) i
            y₀ ∈ A.ray.source →
            IsProp81ChartComparison S S V Tcal V Tcal h i i A →
            ∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧ U ⊆ A.ray.source ∧
              Set.EqOn A.ray (P81SourceComparison.identity U hU).ray U ∧
              Set.EqOn A.unit (P81SourceComparison.identity U hU).unit U ∧
              Set.EqOn A.shift (P81SourceComparison.identity U hU).shift U ∧
              Set.EqOn A.affine (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
   (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h₁₂ : RayHom ι κ) (h₂₁ : RayHom κ ι),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
      IsRayComparisonT S₁ S₂ h₁₂ → IsRayComparisonT S₂ S₁ h₂₁ →
      (fun x => RayHom.base h₂₁ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] id →
      ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₂ V₂ Tcal₂ →
        match S₁ with
        | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ) (A₁₂ A₂₁ : P81SourceComparison),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i →
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
            y₀ ∈ A₁₂.ray.source → A₁₂.ray y₀ ∈ A₂₁.ray.source →
            IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i j A₁₂ →
            IsProp81ChartComparison S₂ S₁ V₂ Tcal₂ V₁ Tcal₁ h₂₁ j i A₂₁ →
            ∃ W : Set P81RayChart, IsOpen W ∧ A₁₂.ray y₀ ∈ W ∧
              W ⊆ A₂₁.ray.source ∧ W ⊆ A₁₂.inverse.ray.source ∧
              Set.EqOn A₂₁.ray A₁₂.inverse.ray W ∧
              Set.EqOn A₂₁.unit A₁₂.inverse.unit W ∧
              Set.EqOn A₂₁.shift A₁₂.inverse.shift W ∧
              Set.EqOn A₂₁.affine A₁₂.inverse.affine (W ×ˢ Set.univ))) ∧
  -- (4) Germ uniqueness across arbitrary ray comparisons over the same fixed-mark isometry germ
  --     and arbitrary contact-dual calibrations (L1557–1567).
  (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
    ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h h' : RayHom ι κ),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
      IsRayComparisonT S₁ S₂ h → IsRayComparisonT S₁ S₂ h' →
      RayHom.base h =ᶠ[𝓝 (0 : MPt)] RayHom.base h' →
      ∀ (V₁ V₁' : ι → Set (Fin 5 → ℂ)) (Tcal₁ Tcal₁' : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V₂ V₂' : κ → Set (Fin 5 → ℂ)) (Tcal₂ Tcal₂' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₁ V₁' Tcal₁' →
        IsContactDualTranslation S₂ V₂ Tcal₂ → IsContactDualTranslation S₂ V₂' Tcal₂' →
        match S₁ with
        | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
          ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ) (A A' : P81SourceComparison),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i →
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
            y₀ ∈ A.ray.source → y₀ ∈ A'.ray.source →
            IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
            IsProp81ChartComparison S₁ S₂ V₁' Tcal₁' V₂' Tcal₂' h' i j A' →
            ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
              U ⊆ A.ray.source ∧ U ⊆ A'.ray.source ∧
              Set.EqOn A.ray A'.ray U ∧
              Set.EqOn A.unit A'.unit U ∧
              Set.EqOn A.shift A'.shift U ∧
              Set.EqOn A.affine A'.affine (U ×ˢ Set.univ)) ∧
  -- (5) Transversal slice independence & affine-operator / Cauchy-translation package
  --     (L1534–1546, L1569–1585):
  --     (5a) Recovered affine clock linearity and canonical short-ray buffered hit join on every
  --          admitted ray object (S, g);
  --     (5b) Flat contact Lie derivative, affine operator bracket [X̂_{h,χ}, X̂_{k,ψ}], and
  --          adapted Cauchy matrix translation χ = -∂_s a_s|_0 = ∂_s b_s|_0.
  ((∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (g : MetricField), RayRecoversT S g →
        IsMarkedEinsteinGerm Λ g ∧
        (∃ (κ : Type) (S' : RayTuple κ), IsRayObjectT Λ S' ∧ IsCanonicalRayOf Λ g S' ∧
          ∃ (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
            (γ : Point → Point → ℂ → Point) (tr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
            (ρ R r₁ K Tm : ℝ),
            0 < r₁ ∧ 5 * r₁ ≤ R ∧ 3 * R ≤ Tm ∧ R < ρ ∧ 0 < K ∧
            IsRadialFrameOn g R F ∧ IsGeodesicFlowOn g R K Tm γ ∧
            IsTractorTransportOn Λ g R K Tm γ tr ∧
            match S, S' with
            | (U, O, φ, α, _, Q, _, _, _, _, _), (U', O', φ', α', c', Q', G', H', I', Y', T') =>
              IsCanonicalRayTractorAtlas Λ g lab F γ tr R K Tm U' O' φ' c' G' H' I' Y' T' ∧
              ∀ (a b : Bool) (z₀ : ℂ × ℂ),
                ∃ P : RayIncidencePatch ι κ,
                  P.sourceSpin = (a, b) ∧
                  IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ ∧
                  ∀ (W : Set MPt), W ∈ 𝓝 (0 : MPt) →
                    SourceRecoveredAffineClockAt Λ S g F γ Tm lab W P z₀) ∧
        (∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
          (ρ R K T : ℝ), IsHitFlowData g F γ ρ R K T ∧
          ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (j : Bool × Bool) (w : Fin 5 → ℂ),
            w ∈ canonChart R j →
            let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
            ∀ A : Quotient L, shortChartIncidence g F γ r R K T j w A →
              ∃ hit : ShortDirection g (40 * r), shortRep hit (hitBase j w) (canonDir F j w) ∧
                ∀ (Q : ShortDirection g r) (y v : Point), Quotient.mk L Q = A → shortRep Q y v →
                  ∃ Q' : ShortDirection g (40 * r), shortRep Q' y v ∧
                    shortFlowRelated g γ (40 * r) R K T hit Q')) ∧
   (∀ (h : P9Pt → ℂ) (x v : P9Pt),
      p81ContactLieDerivative h x v = p9D 0 h x * p81ContactForm x v) ∧
   (∀ (U : Set P9Pt), IsOpen U →
      ∀ (h k χ ψ : P9Pt → ℂ),
        AnalyticOnNhd ℂ h U → AnalyticOnNhd ℂ k U →
        AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ ψ U →
        ∀ (p : P9Pt × ℂ), p.1 ∈ U →
          let V := p81AffineVector h χ
          let W := p81AffineVector k ψ
          let F := p81AffineVector (p9Bracket h k) (p81AffineBracketTranslation h k χ ψ)
          (fderiv ℂ W p (V p) - fderiv ℂ V p (W p) = F p) ∧
          ∀ f : P9Pt × ℂ → ℂ, AnalyticAt ℂ f p →
            p81AffineOperator h χ (p81AffineOperator k ψ f) p -
              p81AffineOperator k ψ (p81AffineOperator h χ f) p =
                p81AffineOperator (p9Bracket h k) (p81AffineBracketTranslation h k χ ψ) f p) ∧
   (∀ (h : P9Pt → ℂ) (φ : ℂ → P9Pt → P9Pt) (si sj : ℂ → P9Pt → P57State ℂ)
        (B : ℂ → P9Pt → P57Matrix ℂ) (c : ℂ → P9Pt → ℂˣ) (z : P9Pt),
      let T := fun s y => p57Adapt (φ s) (si s) (sj s) (B s) y
      let b := fun s y => T s y 0 1
      let C := fun s y => (c s y : ℂ)
      let a := fun s y => p57Translation (b s y) (c s y)
      let K := fun s => p57AffineMap (φ s) (c s) (a s)
      let χ := fun y => deriv (fun s => b s y) 0
      let p₀ := (z, (0 : ℂ))
      AnalyticAt ℂ h z →
      AnalyticAt ℂ (fun p : P9Pt × ℂ => φ p.2 p.1) p₀ →
      AnalyticAt ℂ (fun p : P9Pt × ℂ => b p.2 p.1) p₀ →
      AnalyticAt ℂ (fun p : P9Pt × ℂ => C p.2 p.1) p₀ →
      (∀ᶠ y in 𝓝 z, φ 0 y = y ∧ C 0 y = 1 ∧ a 0 y = 0 ∧
        HasDerivAt (fun s => φ s y) (-p81ContactVector h y) 0) →
      (∀ᶠ p in 𝓝 p₀,
        (B p.2 p.1).mulVec (p57Column (sj p.2 p.1)) =
          p57Column (si p.2 (φ p.2 p.1)) ∧
        (B p.2 p.1).det = C p.2 p.1 ∧
        ∀ v : P9Pt, p81ContactForm (φ p.2 p.1) (fderiv ℂ (φ p.2) p.1 v) =
          C p.2 p.1 * p81ContactForm p.1 v) →
      HasDerivAt (fun s => C s z) (-p9D 0 h z) 0 ∧
      HasDerivAt (fun s => a s z) (-χ z) 0 ∧
      AnalyticAt ℂ χ z ∧
      ∃ q : P9Pt × ℂ → P9Pt,
        let J := fun s (p : P9Pt × ℂ) =>
          let y := q (p.1, s)
          (y, b s y + C s y * p.2)
        (∀ᶠ p in 𝓝 p₀, ∀ τ : ℂ,
          p57ProjectiveChart (T p.2 p.1) τ (K p.2 (p.1, τ)).2 ∧
          J p.2 (K p.2 (p.1, τ)) = (p.1, τ) ∧
          K p.2 (J p.2 (p.1, τ)) = (p.1, τ)) ∧
        (∀ (τ : ℂ) (γ : ℂ → P9Pt × ℂ) (v : P9Pt × ℂ),
          γ 0 = (z, τ) → HasDerivAt γ v 0 →
          HasDerivAt (fun s => K s (γ s)) (v - p81AffineVector h χ (z, τ)) 0 ∧
          HasDerivAt (fun s => J s (γ s)) (v + p81AffineVector h χ (z, τ)) 0) ∧
        ∀ (τ : ℂ) (f : P9Pt × ℂ → ℂ), AnalyticAt ℂ f (z, τ) →
          HasDerivAt (fun s => f (J s (z, τ))) (p81AffineOperator h χ f (z, τ)) 0))

/-- Proposition 7.3 ordinary registration rule `Γ : 𝒜_Λ → 𝔚_Λ`, right-inverse, bounds, and §E.5 filtration. -/
def HasProp73OrdinaryRegistration : Prop :=
  -- (1) Characterization of `OriginalInputEquiv` via exact free curvature records
  (∀ (a₁ a₂ : OriginalInputRep), IsOriginalInput a₁ → IsOriginalInput a₂ →
    (OriginalInputEquiv a₁ a₂ ↔
      residueFlatRecordPlus (residueFlatContourPlus a₁.1.2.2) =
        residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2) ∧
      residueFlatRecordMinus (residueFlatContourMinus a₁.2.2.2) =
        residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2))) ∧
  -- (2) Actual registration `Γ(a) := ordinaryRegister Λ a ∈ 𝔚_Λ` and first counit `d_rec ∘ Γ = 1`
  (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
    let W := ordinaryRegister Λ a
    IsOrdinaryRegisteredObj Λ a W ∧
    IsOrdinaryTuple Λ W ∧
    IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2))
      (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2)) ∧
    ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
      residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) ∧
    ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
      residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ W) ∧
    OriginalInputEquiv (ordinaryTupleDecodeInput Λ W) a ∧
    OriginalInputEquiv a (ordinaryTupleDecodeInput Λ W)) ∧
  -- (3) `OriginalInputEquiv`-invariance of `Γ` up to `OrdinaryTupleComparable`
  (∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
    IsOriginalInput a₁ → IsOriginalInput a₂ → OriginalInputEquiv a₁ a₂ →
    OrdinaryTupleComparable (ordinaryRegister Λ a₁) (ordinaryRegister Λ a₂) ∧
    OrdinaryTupleComparable (ordinaryRegister Λ a₂) (ordinaryRegister Λ a₁)) ∧
  -- (4) Right-inverse `P_Z(K_Z ψ) = ψ`, compact `K_Z` norm bound, and §E.5 filtration preservation
  (∀ (Λ : ℂ) (W : OrdinaryTuple Bool)
      (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
    IsNormalizedQuotientOrdinary Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q W.aK W.τ W.β W.κ →
    W.ℓ = e1QuotientSkyLine H_q →
    W.lam = e1TwoChartBundleTrans h E_q W.φ Γ_q →
    IsNegMasslessOn h E_q ρ ψ →
    (∀ i j, W.β i j = e1TwoChartCocycle h E_q W.φ Γ_q (e1PenroseInverse h E_q W.φ Γ_q ψ) i j) →
    (∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
      e1CurvedContour2Chart h E_q H_q Γ_q (W.β false true) x B = ψ x B) ∧
    (∀ K : Set (Fin 3 → ℂ), IsCompact K → K ⊆ W.O false true →
      ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
        ∀ (M₀ M₁ : ℝ), 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ x ∈ closedBall (0 : Point) r₁, ∀ B : Fin 4 → SpinIndex,
            ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
          ∀ z ∈ K, ‖W.β false true z‖ ≤ C * (M₀ + M₁)) ∧
    (∀ n : ℕ, e1FieldVanishes n ψ →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} (W.β false true)))

/-- Theorem 7.4 independent decoder `d_rec`, both ordinary counits, and single-`P` cross-inverses. -/
def HasThm74OrdinaryCounitsAndCrossInverses (P : GenerationPresentation) : Prop :=
  -- (1) Independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` on ALL independent `W ∈ 𝔚_Λ`
  (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    (∃! p : ((r : ℕ) → Spinor.FreePlus ℂ r) × ((r : ℕ) → Spinor.FreeMinus ℂ r),
      IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ p.1 p.2) ∧
    IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)
      (ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ W) ∧
    generationPlus (ordinaryTupleDecodeInput Λ W) =
      ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
    generationMinus (ordinaryTupleDecodeInput Λ W) =
      ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) ∧
  -- (2) Both counits (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`) and full equivalence classification
  (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
    IsOrdinaryTuple Λ (ordinaryRegister Λ a) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) ∧
    OriginalInputEquiv (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) a ∧
    OriginalInputEquiv a (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a))) ∧
  (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    OrdinaryTupleComparable (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W)) W ∧
    OrdinaryTupleComparable W (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W))) ∧
  (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
    IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
    (OrdinaryTupleComparable W₁ W₂ ↔
      OriginalInputEquiv (ordinaryTupleDecodeInput Λ W₁) (ordinaryTupleDecodeInput Λ W₂))) ∧
  -- (3) Theorem 2.4 cross-inverses `𝒢 ∘ d_rec : 𝔚_Λ → 𝔖_Λ` and `Γ ∘ ℰ : 𝔖_Λ → 𝔚_Λ` for any fixed `P`
  (
    -- (3a) `𝔚_Λ → 𝔖_Λ → 𝔚_Λ`: `(Γ ∘ ℰ) ∘ (𝒢 ∘ d_rec) ≃ id_{𝔚_Λ}` on ALL independent `W ∈ 𝔚_Λ`
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      let aW := ordinaryTupleDecodeInput Λ W
      HasSinglePUnifiedGeneration P (singleGenerationInput Λ aW) ∧
      ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
        IsGeneratedRayAtOne (singleGenerationInput Λ aW) Wc B 0 →
        ∃ gW : MetricField,
          RayRecoversT (B.ray 0 1) gW ∧
          IsMarkedEinsteinGerm Λ gW ∧
          germPlusRecord Λ gW = ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
          germMinusRecord Λ gW = ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
          (∃ δ ρ : ℝ, IsOriginalInput (germInput Λ gW δ ρ) ∧
            OriginalInputEquiv (germInput Λ gW δ ρ) aW) ∧
          (∀ δ ρ : ℝ, IsOriginalInput (germInput Λ gW δ ρ) →
            OriginalInputEquiv (germInput Λ gW δ ρ) aW ∧
            OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ gW δ ρ)) W ∧
            OrdinaryTupleComparable W (ordinaryRegister Λ (germInput Λ gW δ ρ)))) ∧
    -- (3b) `𝔖_Λ → 𝔚_Λ → 𝔖_Λ`: `(𝒢 ∘ d_rec) ∘ (Γ ∘ ℰ) ≃ id_{𝔖_Λ}` on ALL independent `S ∈ 𝔖_Λ`
    (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      (∃ gS : MetricField, RayRecoversT S gS ∧ IsMarkedEinsteinGerm Λ gS) ∧
      ∀ gS : MetricField, RayRecoversT S gS →
        IsMarkedEinsteinGerm Λ gS ∧
        (∃ δ ρ : ℝ, IsOriginalInput (germInput Λ gS δ ρ)) ∧
        ∀ δ ρ : ℝ, IsOriginalInput (germInput Λ gS δ ρ) →
          let WS := ordinaryRegister Λ (germInput Λ gS δ ρ)
          let aDec := ordinaryTupleDecodeInput Λ WS
          IsOrdinaryTuple Λ WS ∧
          IsOriginalInput aDec ∧
          OriginalInputEquiv aDec (germInput Λ gS δ ρ) ∧
          HasSinglePUnifiedGeneration P (singleGenerationInput Λ aDec) ∧
          ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
            IsGeneratedRayAtOne (singleGenerationInput Λ aDec) Wc B 0 →
            ∃ g' : MetricField,
              RayRecoversT (B.ray 0 1) g' ∧
              IsMarkedEinsteinGerm Λ g' ∧
              FixedMarkIsometric g' gS ∧
              FixedMarkIsometric gS g' ∧
              (∃ h₁ : RayHom K5Chart ι,
                IsRayComparisonT (B.ray 0 1) S h₁ ∧ IsFixedMarkIsometryVia (RayHom.base h₁) g' gS) ∧
              (∃ h₂ : RayHom ι K5Chart,
                IsRayComparisonT S (B.ray 0 1) h₂ ∧ IsFixedMarkIsometryVia (RayHom.base h₂) gS g') ∧
              RayComparableT (B.ray 0 1) S ∧
              RayComparableT S (B.ray 0 1) ∧
              (∀ h h' : RayHom K5Chart ι,
                IsRayComparisonT (B.ray 0 1) S h → IsRayComparisonT (B.ray 0 1) S h' →
                (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
                RayComparisonGermEqT (B.ray 0 1) S h h') ∧
              (∀ h h' : RayHom ι K5Chart,
                IsRayComparisonT S (B.ray 0 1) h → IsRayComparisonT S (B.ray 0 1) h' →
                (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
                RayComparisonGermEqT S (B.ray 0 1) h h')) ∧
    -- (3c) Mutual equivalence preservation between `𝔚_Λ` and `𝔖_Λ`
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ → OrdinaryTupleComparable W₁ W₂ →
      ∀ (Wc₁ Wc₂ : CartanGenerationWitness 0)
        (B₁ B₂ : AnalyticGenerationNormalization 0),
        IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0 →
        IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0 →
        RayComparableT (B₁.ray 0 1) (B₂.ray 0 1) ∧ RayComparableT (B₂.ray 0 1) (B₁.ray 0 1)) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type), Fintype ι₁ → Fintype ι₂ →
      ∀ (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂) (g₁ g₂ : MetricField),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        RayComparableT S₁ S₂ →
        ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
          IsOriginalInput (germInput Λ g₁ δ₁ ρ₁) →
          IsOriginalInput (germInput Λ g₂ δ₂ ρ₂) →
          OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ g₁ δ₁ ρ₁))
            (ordinaryRegister Λ (germInput Λ g₂ δ₂ ρ₂)) ∧
          OrdinaryTupleComparable (ordinaryRegister Λ (germInput Λ g₂ δ₂ ρ₂))
            (ordinaryRegister Λ (germInput Λ g₁ δ₁ ρ₁))))

end ProjectiveTwistorEinsteinGerms.Cards

end
