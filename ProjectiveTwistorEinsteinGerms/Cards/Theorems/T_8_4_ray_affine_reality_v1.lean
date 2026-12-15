module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_ray_affine_reality_v1

/-!
# Section 8.4 Blocks LR5–LR6: Induced Antiholomorphic Reality on Ray Objects and Proposition 8.1 Contact-Affine Comparisons (`T_8_4_ray_affine_reality_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the ray-geometry and
contact-affine reality layers of Proposition 8.4 (manuscript §8.4, L1687–1699, and Theorem 2.4
L243–245):

1. **Strict involutivity and algebraic functoriality:**
   - `conjRayTuple (conjRayTuple S) = S`, `conjRayHom (conjRayHom h) = h`,
     `conjP81Comparison (conjP81Comparison A) = A`;
   - `conjP81Comparison` intertwines `affine` with `conjAffinePt`, commutes with `comp`, `inverse`,
     and `identity`, and preserves `P81OverlapSquare` and `IsContactAffine`.
2. **Functorial preservation of `𝔖_Λ`, metric recovery, comparisons, calibrations, and Prop 8.1 charts:**
   - `IsRayObjectT Λ S → IsRayObjectT (star Λ) (conjRayTuple S)`;
   - `RayRecoversT S g → RayRecoversT (conjRayTuple S) (conjMetric g)`;
   - `IsRayComparisonT S₁ S₂ h → IsRayComparisonT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h)`;
   - `RayComparisonGermEqT S₁ S₂ h₁ h₂ → RayComparisonGermEqT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h₁) (conjRayHom h₂)`;
   - `IsContactDualTranslation S V Tcal → IsContactDualTranslation (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)`;
   - `IsCalibratedChartTransition S V Tcal i i' Φ → IsCalibratedChartTransition (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal) i i' (conjP81Comparison Φ)`;
   - `IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A → IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂) (conjAtlasSets V₁) (conjVecField Tcal₁) (conjAtlasSets V₂) (conjVecField Tcal₂) (conjRayHom h) i j (conjP81Comparison A)`,
     together with unique holomorphic square-root branch conjugation of `A.unit`.
3. **Grand Lorentzian Reality Equivalence for arbitrary ray objects `S ∈ 𝔖_Λ` (`Λ : ℝ`, `Fintype ι`):**
   For any `IsRayObjectT (Λ : ℂ) S` recovering `g`, the following five conditions are equivalent:
   - (i) `∃ gR, IsMarkedRealLorentzEinsteinGerm Λ gR ∧ ∃ h, IsComplexificationOf h gR ∧ FixedMarkIsometric g h`;
   - (ii) `FixedMarkIsometric g (conjMetric g)`;
   - (iii) `IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)`;
   - (iv) `RayComparableT S (conjRayTuple S)`;
   - (v) `∃ h, IsRayRealityInvolution S h`;
   and moreover if `IsLorentzRealGerm g` holds directly (e.g. `IsComplexificationOf g gR`), then
   every `h` witnessing `IsRayComparisonT S (conjRayTuple S) h` satisfies `h.1 =ᶠ[𝓝 0] id`.
4. **Contact-Affine Reality Involution and Commutation with Proposition 8.1 Comparisons (Block LR6):**
   - For any real `Λ : ℝ` and Lorentz-real ray object `S` with `IsRayRealityInvolution S J`,
     any Proposition 8.1 chart comparison `C` representing `J` on chart pair `(i, j)` satisfies
     involutivity `C.comp (conjP81Comparison C) = identity` and `conjP81Comparison C = C.inverse`
     on an open neighborhood `U ×ˢ Set.univ` (and for `S` recovering a `σ`-real germ, `J` exists
     with `J.1 =ᶠ[𝓝 0] id`).
   - For ANY two Lorentz-real ray objects `S₁, S₂` with `IsRayRealityInvolution S₁ J₁` and
     `IsRayRealityInvolution S₂ J₂` and ANY fixed-mark comparison `h : S₁ → S₂`, the reality
     involutions commute with `h` at the base (`J₂.1 ∘ h.1 =ᶠ (conjRayHom h).1 ∘ J₁.1`) and with
     all Proposition 8.1 contact-affine chart comparisons (`C_h.comp C_J₂ = C_J₁.comp (conjP81Comparison C_h)`
     on an open neighborhood `U ×ˢ Set.univ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_4_ray_affine_reality_v1 : Prop :=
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
      (∀ᶠ z in 𝓝 (conjVec y₀), rc z ≠ 0 ∧ rc z ^ 2 = (conjP81Comparison A).unit z))) ∧
  -- (3) Grand Lorentzian Reality Equivalence for arbitrary ray objects S ∈ 𝔖_Λ (Λ : ℝ)
  (∀ (Λ : ℝ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT (Λ : ℂ) S →
    ∀ (g : MetricField), RayRecoversT S g →
      ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
        FixedMarkIsometric g (conjMetric g)) ∧
      (FixedMarkIsometric g (conjMetric g) ↔
        IsLorentzRealRecordPair (Λ : ℂ)
          (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
      (IsLorentzRealRecordPair (Λ : ℂ)
          (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
        RayComparableT S (conjRayTuple S)) ∧
      (RayComparableT S (conjRayTuple S) ↔
        ∃ h : RayHom ι ι, IsRayRealityInvolution S h) ∧
      (IsLorentzRealGerm g →
        ∃ h : RayHom ι ι, IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id) ∧
      (IsLorentzRealGerm g →
        ∀ h : RayHom ι ι, IsRayComparisonT S (conjRayTuple S) h →
          IsRayRealityInvolution S h ∧ h.1 =ᶠ[𝓝 (0 : MPt)] id)) ∧
  -- (4) Contact-Affine Reality Involution and Commutation with Proposition 8.1 Comparisons
  ((∀ (Λ : ℝ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT (Λ : ℂ) S →
      ∀ (J : RayHom ι ι), IsRayRealityInvolution S J →
      ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S V Tcal →
        match S with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i j : ι) (C C_rev : P81SourceComparison),
            AtlasInChart O (Q 0 a b z₀) i →
            let y₀ := atlasCoord φ (Q 0 a b z₀) i
            y₀ ∈ C.ray.source → C.ray y₀ ∈ C_rev.ray.source →
            IsProp81ChartComparison S (conjRayTuple S)
              V Tcal (conjAtlasSets V) (conjVecField Tcal) J i j C →
            IsProp81ChartComparison (conjRayTuple S) S
              (conjAtlasSets V) (conjVecField Tcal) V Tcal (conjRayHom J) j i C_rev →
            (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
              U ⊆ (C.comp C_rev).ray.source ∧
              Set.EqOn (C.comp C_rev).ray (P81SourceComparison.identity U hU).ray U ∧
              Set.EqOn (C.comp C_rev).unit (P81SourceComparison.identity U hU).unit U ∧
              Set.EqOn (C.comp C_rev).shift (P81SourceComparison.identity U hU).shift U ∧
              Set.EqOn (C.comp C_rev).affine
                (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
            (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
              W ⊆ C_rev.ray.source ∧ W ⊆ C.inverse.ray.source ∧
              Set.EqOn C_rev.ray C.inverse.ray W ∧
              Set.EqOn C_rev.unit C.inverse.unit W ∧
              Set.EqOn C_rev.shift C.inverse.shift W ∧
              Set.EqOn C_rev.affine C.inverse.affine (W ×ˢ Set.univ))) ∧
          (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (C : P81SourceComparison),
            AtlasInChart O (Q 0 a b z₀) i →
            let y₀ := atlasCoord φ (Q 0 a b z₀) i
            y₀ ∈ C.ray.source → C.ray y₀ ∈ (conjP81Comparison C).ray.source →
            IsProp81ChartComparison S (conjRayTuple S)
              V Tcal (conjAtlasSets V) (conjVecField Tcal) J i i C →
            (∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧
              U ⊆ (C.comp (conjP81Comparison C)).ray.source ∧
              Set.EqOn (C.comp (conjP81Comparison C)).ray
                (P81SourceComparison.identity U hU).ray U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).unit
                (P81SourceComparison.identity U hU).unit U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).shift
                (P81SourceComparison.identity U hU).shift U ∧
              Set.EqOn (C.comp (conjP81Comparison C)).affine
                (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ)) ∧
            (∃ W : Set P81RayChart, IsOpen W ∧ C.ray y₀ ∈ W ∧
              W ⊆ (conjP81Comparison C).ray.source ∧ W ⊆ C.inverse.ray.source ∧
              Set.EqOn (conjP81Comparison C).ray C.inverse.ray W ∧
              Set.EqOn (conjP81Comparison C).unit C.inverse.unit W ∧
              Set.EqOn (conjP81Comparison C).shift C.inverse.shift W ∧
              Set.EqOn (conjP81Comparison C).affine C.inverse.affine (W ×ˢ Set.univ)))) ∧
    (∀ (Λ : ℝ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ),
        IsRayObjectT (Λ : ℂ) S₁ → IsRayObjectT (Λ : ℂ) S₂ →
        ∀ (J₁ : RayHom ι ι) (J₂ : RayHom κ κ) (h : RayHom ι κ),
          IsRayRealityInvolution S₁ J₁ → IsRayRealityInvolution S₂ J₂ →
          IsRayComparisonT S₁ S₂ h →
          (fun x => J₂.1 (h.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => (conjRayHom h).1 (J₁.1 x)) ∧
          ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
            (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
            IsContactDualTranslation S₁ V₁ Tcal₁ →
            IsContactDualTranslation S₂ V₂ Tcal₂ →
            match S₁ with
            | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
              ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ i₁' : ι) (i₂ i₂' : κ)
                (C_h C_J₁ C_J₂ C_h_conj : P81SourceComparison),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                y₀ ∈ C_h.ray.source → C_h.ray y₀ ∈ C_J₂.ray.source →
                y₀ ∈ C_J₁.ray.source → C_J₁.ray y₀ ∈ C_h_conj.ray.source →
                IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₁ i₂ C_h →
                IsProp81ChartComparison S₁ (conjRayTuple S₁)
                  V₁ Tcal₁ (conjAtlasSets V₁) (conjVecField Tcal₁) J₁ i₁ i₁' C_J₁ →
                IsProp81ChartComparison S₂ (conjRayTuple S₂)
                  V₂ Tcal₂ (conjAtlasSets V₂) (conjVecField Tcal₂) J₂ i₂ i₂' C_J₂ →
                IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
                  (conjAtlasSets V₁) (conjVecField Tcal₁)
                  (conjAtlasSets V₂) (conjVecField Tcal₂)
                  (conjRayHom h) i₁' i₂' C_h_conj →
                ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                  U ⊆ (C_h.comp C_J₂).ray.source ∧
                  U ⊆ (C_J₁.comp C_h_conj).ray.source ∧
                  Set.EqOn (C_h.comp C_J₂).ray (C_J₁.comp C_h_conj).ray U ∧
                  Set.EqOn (C_h.comp C_J₂).unit (C_J₁.comp C_h_conj).unit U ∧
                  Set.EqOn (C_h.comp C_J₂).shift (C_J₁.comp C_h_conj).shift U ∧
                  Set.EqOn (C_h.comp C_J₂).affine (C_J₁.comp C_h_conj).affine (U ×ˢ Set.univ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
