module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ray_affine_physical_hom_v1

/-!
# Section 8.3 Block RA Core: Moving Base Pullback Admissibility and Contact-Affine Pullback Equivalences (`T_8_3_ray_affine_pullback_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) packaging the moving-base pullback
foundation used by `T_8_3_ray_affine_physical_hom_v1`:
1. Existence of a shrunk `IsRayPullbackAdmissible` radius `ρ₂ ≤ ρ₀` for any canonical normal chart
   of an independently admitted ray object `IsRayObjectT Λ S₂` (finite chart atlas);
2. Moving-base equivalences with `rayBasePullback`:
   - `IsRayPhysicalComparison S₁ S₂ ↔ (moving base & spin lift) ∧ IsRayComparisonT S₁ (rayBasePullback h.1 S₂)`,
   - `IsContactDualTranslationAt S₂ (F 0) ↔ IsContactDualTranslation (rayBasePullback F S₂)`,
   - `IsMovingProp81ChartComparison S₁ S₂ h ↔ IsProp81ChartComparison S₁ (rayBasePullback h.1 S₂) (id, ...)`;
3. Sky-family tube lemma (`IsAtlasNbhd` along `Q 0` persists for `Q x` near `0`), identity ray
   comparison `IsRayComparisonT S S (idRayHom S)`, local right-inverse lemma, physical-base
   Jacobian nonvanishing, and `Q`-germ congruence lemmas for comparisons, calibrations, and Prop 8.1
   charts.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback Filter Set
open scoped Topology BigOperators Matrix

def T_8_3_ray_affine_pullback_v1 : Prop :=
  -- (1) Shrinking canonical normal charts to IsRayPullbackAdmissible
  (∀ (Λ : ℂ) (κ : Type), Fintype κ → ∀ (S₂ : RayTuple κ), IsRayObjectT Λ S₂ →
    ∀ (g₂ : MetricField), RayRecoversT S₂ g₂ →
      ∀ (hN₂ : MetricField) (ρ₀ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₀ E₂ φ₂ ψ₂ →
        ∃ ρ₂ > 0, ρ₂ ≤ ρ₀ ∧ IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) ∧
  -- (2) Moving ray physical comparison ↔ fixed-mark comparison into rayBasePullback
  (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
      (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (h : RayHom ι κ) (A : FullSpinGroup.Spin),
    IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.1 0 ∧
        ψ₂ (h.1 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.1 0)) = h.1 0 ∧
        HasFDerivAt h.1
          (Matrix.toLin' ((jacobian φ₂ (ψ₂ (h.1 0)) * E₂ (ψ₂ (h.1 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsRayComparisonT S₁ (rayBasePullback h.1 S₂)
        (id, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2)) ∧
  -- (3) Moving contact-dual calibration and Prop 8.1 chart comparison ↔ pullback equivalences
  ((∀ (Λ : ℂ) (κ : Type) (S₂ : RayTuple κ) (F : Point → Point)
      (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    AnalyticAt ℂ F 0 → (jacobian F 0).det ≠ 0 →
    IsRayObjectT Λ (rayBasePullback F S₂) →
    (IsContactDualTranslationAt S₂ (F 0) V₂ Tcal₂ ↔
      IsContactDualTranslation (rayBasePullback F S₂) V₂ Tcal₂)) ∧
   (∀ (Λ : ℂ) (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
      (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (h : RayHom ι κ) (i : ι) (j : κ) (C : P81SourceComparison),
    AnalyticAt ℂ h.1 0 → (jacobian h.1 0).det ≠ 0 →
    IsRayObjectT Λ (rayBasePullback h.1 S₂) →
    (IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j C ↔
      IsProp81ChartComparison S₁ (rayBasePullback h.1 S₂) V₁ Tcal₁ V₂ Tcal₂
        (id, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2) i j C))) ∧
  -- (4) Tube lemma, identity ray comparison, local right-inverse, Jacobian nonvanishing, and Q-congruences
  ((∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ (V : ι → Set (Fin 5 → ℂ)),
      match S with
      | (U, O, φ, _, _, Q, _, _, _, _, _) =>
        IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} →
        ∀ᶠ x in 𝓝 (0 : MPt), IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q x a b z}) ∧
   (∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι), IsRayObjectT Λ S →
    IsRayComparisonT S S (idRayHom S)) ∧
   (∀ (φ ψ : Point → Point) (a : Point),
    AnalyticAt ℂ φ a → AnalyticAt ℂ ψ (φ a) →
    (fun x => ψ (φ x)) =ᶠ[𝓝 a] id →
    (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id) ∧
   (∀ (Λ : ℂ) (g₂ hN₂ : MetricField) (ρ₂ : ℝ)
      (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
    IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
    ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
      ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂ →
      HasFDerivAt F
        (Matrix.toLin' ((jacobian φ₂ (ψ₂ (F 0)) * E₂ (ψ₂ (F 0))) *
          FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
      (jacobian F 0).det ≠ 0) ∧
   (∀ (ι κ : Type)
      (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c₁ : ι → ι → (Fin 5 → ℂ) → ℂ)
      (Q₁ : MPt → Bool → Bool → (ℂ × ℂ) → ι × (Fin 5 → ℂ))
      (G₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I₁ Y₁ T₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
      (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c₂ : κ → κ → (Fin 5 → ℂ) → ℂ)
      (Q₂ Q₂' : MPt → Bool → Bool → (ℂ × ℂ) → κ × (Fin 5 → ℂ))
      (G₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I₂ Y₂ T₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (h : RayHom ι κ),
    Q₂ =ᶠ[𝓝 (0 : MPt)] Q₂' →
    IsRayComparisonT (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) h →
    IsRayComparisonT (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂', G₂, H₂, I₂, Y₂, T₂) h) ∧
   (∀ (ι : Type)
      (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
      (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
      (Q₁ Q₂ : MPt → Bool → Bool → (ℂ × ℂ) → ι × (Fin 5 → ℂ))
      (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    Q₁ =ᶠ[𝓝 (0 : MPt)] Q₂ →
    IsContactDualTranslation (U, O, φ, α, c, Q₁, G, H, I, Y, T) V Tcal →
    IsContactDualTranslation (U, O, φ, α, c, Q₂, G, H, I, Y, T) V Tcal) ∧
   (∀ (ι κ : Type)
      (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c₁ : ι → ι → (Fin 5 → ℂ) → ℂ)
      (Q₁ : MPt → Bool → Bool → (ℂ × ℂ) → ι × (Fin 5 → ℂ))
      (G₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I₁ Y₁ T₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
      (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c₂ : κ → κ → (Fin 5 → ℂ) → ℂ)
      (Q₂ Q₂' : MPt → Bool → Bool → (ℂ × ℂ) → κ × (Fin 5 → ℂ))
      (G₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I₂ Y₂ T₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (h : RayHom ι κ) (i : ι) (j : κ) (C : P81SourceComparison),
    AnalyticAt ℂ h.1 0 → h.1 0 = 0 → Q₂ =ᶠ[𝓝 (0 : MPt)] Q₂' →
    IsProp81ChartComparison (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) V₁ Tcal₁ V₂ Tcal₂ h i j C →
    IsProp81ChartComparison (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂', G₂, H₂, I₂, Y₂, T₂) V₁ Tcal₁ V₂ Tcal₂ h i j C))

end ProjectiveTwistorEinsteinGerms.Cards

end