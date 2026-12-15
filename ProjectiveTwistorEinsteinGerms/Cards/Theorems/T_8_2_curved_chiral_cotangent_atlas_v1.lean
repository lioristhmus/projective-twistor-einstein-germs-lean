module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_curved_chiral_cotangent_v1

/-!
# Theorem 8.2 (Block CL-C3): Full Curved Pure-Chiral Cotangent Atlas, Selected-Section, and Contact-Affine Commutation (`T_8_2_curved_chiral_cotangent_atlas_v1`)

Pure statement card assembling the full curved Theorem 8.2
(the v1.1 manuscript, §8.2 L1588–1624) on BOTH pure chiral axes
(`U⁻ = 0` and `U⁺ = 0`), at EVERY numerical scalar `Λ : ℂ` (including `Λ = 0`) and EVERY algebraic
Weyl/Petrov type:

1. **Positive pure-chiral axis (`U⁻ = 0`) for arbitrary admitted `IsRayObjectT Λ S`**:
   every independently admitted ray object `S` recovering a pure-positive Einstein germ `g` has an
   actual `IsContactSkyComparison` to `(ℙ(T^* Z_+), curvedConormalSky E H Γ)` (with `Z_+` an
   ordinary object of `𝔚_Λ`, `β = 0`, `IsOrdinaryPhysicalScale ... h`, `markScalarCurvature h / 4 =
   Λ = markScalarCurvature g / 4`, conormal sky landing `IsConormalToCurve` along `ℓ_{ψ x}`, and
   exact selected-section alignment `H_S(I_S, I_S) = -Λ/3 = -(markScalarCurvature h / 4)/3`).
2. **Negative pure-chiral axis (`U⁺ = 0`) for arbitrary admitted `IsRayObjectT Λ S`**:
   via `T_7_2_swap_transport`, `T_7_2_alpha_quotient_ordinary_swapped`, and `spinSwapPoint`, every
   independently admitted ray object `S` recovering a pure-negative Einstein germ `g` has an actual
   `IsContactSkyComparison` to `(ℙ(T^* Z_-), curvedConormalSkySwapped (spinSwapFrame E) H Γ)`
   displaying the explicit role reversal of `ℓ*_x = ℓ_swap(spinSwapPoint x)` (first ruling `(a, z.1)`)
   and the conormal fiber `ℙ(N^*_{ℓ*_x/Z_-})` (second ruling `(b, z.2)`), with `IsOrdinaryPhysicalScale
   ... (spinSwapMetric h)`, `markScalarCurvature (spinSwapMetric h) / 4 = Λ`, and `-Λ/3` alignment.
3. **Commutation of Proposition 8.1 contact-affine comparisons `(K, d, u)` between ANY two admitted
   ray objects `S₁, S₂` with the `ℙ(T^* Z_±)` comparison (BOTH chiral axes `U⁻ = 0` and `U⁺ = 0`)**:
   for any `S₁, S₂` sharing the same pure-chiral free records, they compare into ONE COMMON
   `ℙ(T^* Z_±)` through a canonical transit ray object `S_can` (`IsCanonicalRayOf`, with
   contact-dual calibration `IsContactDualTranslation S_can V_can Tcal_can`, recognition
   comparisons `h₁, h₂` satisfying `h₁.1 = ψ₁`, `h₂.1 = ψ₂`, base commutation
   `ψ₂ ∘ RayHom.base h₁₂ =ᶠ ψ₁`, and `S_can → ℙ(T^* Z_±)` `IsContactSkyComparison`). Around every
   central-sky point, the Proposition 8.1 chart comparisons `A₁₂, A₁, A₂` (`IsProp81ChartComparison`,
   which independently pin `A₁.shift, A₂.shift` and selected-section recognition transport
   `B I = trI Λ`) and the zero-shift canonical cotangent chart lift `A_can` (`IsCotangentChartLift`,
   `∀ z ∈ A_can.ray.source, A_can.shift z = 0`) satisfy the Proposition 8.1 triangle commutation
   `A₁₂.comp A₂ = A₁`, independent factorizations `A₁.comp A_can = A₁_cot` and
   `A₂.comp A_can = A₂_cot`, and cotangent commutation `A₁₂.comp A₂_cot = A₁_cot` in `ray`, `unit`,
   `shift`, and `affine` (on `U ×ˢ Set.univ`, and on `A₂_cot.ray.source ×ˢ Set.univ` for
   `A₂.comp A_can = A₂_cot`), while retaining `H(I, I) = -Λ / 3` and
   `markScalarCurvature h_phys / 4 = Λ`.
4. **Explicit `ε = 1` generated ray object `B.ray p 1` specialization (BOTH chiral axes)**:
   via `T_2_4_generated_ray_at_one_bridge_v1`, every pure-positive or pure-negative `ε = 1`
   generated ray object `B.ray p 1` satisfies `IsGeneratedRayAtOne a W B p` and the Clause (1)–(2)
   `ℙ(T^* Z_±)` `IsContactSkyComparison`, ordinary-scale, and `-a.label p / 3` alignment
   conclusions (and Clause (3) applies directly to `B.ray p 1` via `IsGeneratedRayAtOne`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Full curved Theorem 8.2 (Block CL-C3): `ℙ(T^* Z_±)` `IsContactSkyComparison`, selected-section
and physical-scale alignment, Proposition 8.1 contact-affine commutation across arbitrary admitted
ray objects `S₁, S₂`, and `ε = 1` generated ray object `B.ray p 1` specialization on BOTH pure
chiral axes (`U⁻ = 0` and `U⁺ = 0`) at all `Λ : ℂ` (including `Λ = 0`) and arbitrary Weyl type. -/
def T_8_2_curved_chiral_cotangent_atlas_v1 : Prop :=
  -- (1) Pure positive chiral axis (U⁻ = 0) for arbitrary independently admitted ray object S
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ g : MetricField, RayRecoversT S g → IsPurePositiveChiralRecord Λ g →
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      IsFixedMarkIsometryVia ψ g h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      IsSelfDualWeylOn Λ h ρ E ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
      markScalarCurvature h / 4 = Λ ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (curvedConormalSky E H3 Γ x a b z)) (ℓ x b z.2) ∧
        IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (curvedConormalSky E H3 Γ x a b z)) ∧
      match S with
      | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
        (∀ i, ∀ y ∈ U i,
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -Λ / 3 ∧
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature h / 4) / 3) ∧
        IsContactSkyComparison
          U O φ α c Q
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          (curvedConormalSky E H3 Γ)
          ψ V V' f f' μ) ∧
  -- (2) Pure negative chiral axis (U⁺ = 0) for arbitrary independently admitted ray object S
  --     (explicit spinSwapPoint connection and ℓ*_x vs conormal fiber role reversal)
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ g : MetricField, RayRecoversT S g → IsPureNegativeChiralRecord Λ g →
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      let h_sw := spinSwapMetric h
      let E_sw := spinSwapFrame E
      let ℓstar : Point → Bool → ℂ → Bool × (Fin 3 → ℂ) :=
        fun x => ℓ_swap (spinSwapPoint x)
      let Q'Minus := curvedConormalSkySwapped E_sw H3 Γ
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      IsFixedMarkIsometryVia ψ g h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      IsAntiSelfDualWeylOn Λ h ρ E ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h_sw E_sw R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ h_sw ∧
      markScalarCurvature h_sw / 4 = Λ ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (Q'Minus x a b z)) (ℓstar x a z.1) ∧
        IsConormalToCurve φ3 (fun ϱ => ℓstar x a ϱ) z.1 (Q'Minus x a b z)) ∧
      match S with
      | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
        (∀ i, ∀ y ∈ U i,
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -Λ / 3 ∧
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature h_sw / 4) / 3) ∧
        IsContactSkyComparison
          U O φ α c Q
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          Q'Minus
          ψ V V' f f' μ) ∧
  -- (3) Commutation of Proposition 8.1 contact-affine comparisons (K, d, u) between ANY two
  --     independently admitted ray objects S₁, S₂ with the common ℙ(T^* Z_±) comparison
  --     (both pure chiral axes: U⁻ = 0 and U⁺ = 0)
  ((∀ (Λ : ℂ) (ι₁ ι₂ : Type), Fintype ι₁ → Fintype ι₂ →
    ∀ (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
      ∀ (g₁ g₂ : MetricField), RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        germPlusRecord Λ g₁ = germPlusRecord Λ g₂ →
        germMinusRecord Λ g₁ = germMinusRecord Λ g₂ →
        IsPurePositiveChiralRecord Λ g₁ →
        ∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
          (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
          (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
          (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
          (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
          (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
          (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
          (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (aK : Bool → (Fin 3 → ℂ) → ℂ)
          (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
          (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (κ : Bool → ℂ → Bool → ℂ)
          (S_can : RayTuple (Bool × Bool))
          (V_can : (Bool × Bool) → Set (Fin 5 → ℂ))
          (Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
          (W_can : (Bool × Bool) → Set (Fin 5 → ℂ))
          (W'_can : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f'_can : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ))
          (μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (ψ₁ ψ₂ : MPt → MPt)
          (V₁_cot : ι₁ → Set (Fin 5 → ℂ)) (V₁'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f₁' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ))
          (μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (V₂_cot : ι₂ → Set (Fin 5 → ℂ)) (V₂'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f₂' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₂ × (Fin 5 → ℂ))
          (μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (h₁₂ : RayHom ι₁ ι₂)
          (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
          (∀ i j y, β i j y = 0) ∧
          IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
          IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
          markScalarCurvature h / 4 = Λ ∧
          IsRayObjectT Λ S_can ∧ RayRecoversT S_can h ∧ IsCanonicalRayOf Λ h S_can ∧
          IsContactDualTranslation S_can V_can Tcal_can ∧
          IsRayComparisonT S₁ S_can h₁ ∧ h₁.1 = ψ₁ ∧
          IsRayComparisonT S₂ S_can h₂ ∧ h₂.1 = ψ₂ ∧
          IsFixedMarkIsometryVia ψ₁ g₁ h ∧ IsFixedMarkIsometryVia ψ₂ g₂ h ∧
          IsRayComparisonT S₁ S₂ h₁₂ ∧
          IsFixedMarkIsometryVia (RayHom.base h₁₂) g₁ g₂ ∧
          (fun x => ψ₂ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] ψ₁ ∧
          IsContactDualTranslation S₁ V₁_cal Tcal₁ ∧
          IsContactDualTranslation S₂ V₂_cal Tcal₂ ∧
          match S₁, S₂, S_can with
          | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, H₁, I₁, _, _),
            (U₂, O₂, φ₂, α₂, c₂, Q₂, _, H₂, I₂, _, _),
            (U_can, O_can, φ_can, α_can, c_can, Q_can, _, _, _, _, _) =>
            IsContactSkyComparison
              U_can O_can φ_can α_can c_can Q_can
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              (curvedConormalSky E H3 Γ) id W_can W'_can C_can f'_can μ_can ∧
            IsContactSkyComparison
              U₁ O₁ φ₁ α₁ c₁ Q₁
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              (curvedConormalSky E H3 Γ) ψ₁ V₁_cot V₁'_cot f₁ f₁' μ₁ ∧
            IsContactSkyComparison
              U₂ O₂ φ₂ α₂ c₂ Q₂
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              (curvedConormalSky E H3 Γ) ψ₂ V₂_cot V₂'_cot f₂ f₂' μ₂ ∧
            ∀ (a b : Bool) (z₀ : ℂ × ℂ),
              ∃ (i₁ : ι₁) (i₂ : ι₂) (k : Bool × Bool) (jl : Bool × Fin 3)
                (A₁₂ A₁ A₂ A_can A₁_cot A₂_cot : P81SourceComparison) (U : Set P81RayChart),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ ∧
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                IsOpen U ∧ y₀ ∈ U ∧
                U ⊆ A₁₂.ray.source ∧ U ⊆ A₁.ray.source ∧ U ⊆ (A₁₂.comp A₂).ray.source ∧
                U ⊆ (A₁.comp A_can).ray.source ∧ U ⊆ A₁_cot.ray.source ∧
                U ⊆ (A₁₂.comp A₂_cot).ray.source ∧
                IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂ ∧
                IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁ ∧
                IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂ ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
                  W_can C_can μ_can k jl A_can ∧
                (∀ z ∈ A_can.ray.source, A_can.shift z = 0) ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
                  V₁_cot f₁ μ₁ i₁ jl A₁_cot ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
                  V₂_cot f₂ μ₂ i₂ jl A₂_cot ∧
                Set.EqOn (A₁₂.comp A₂).ray A₁.ray U ∧
                Set.EqOn (A₁₂.comp A₂).unit A₁.unit U ∧
                Set.EqOn (A₁₂.comp A₂).shift A₁.shift U ∧
                Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ) ∧
                Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U ∧
                Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U ∧
                Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U ∧
                Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
                A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source ∧
                Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ) ∧
                Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U ∧
                Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U ∧
                Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U ∧
                Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
                ∀ y ∈ U,
                  bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
                  bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3) ∧
   (∀ (Λ : ℂ) (ι₁ ι₂ : Type), Fintype ι₁ → Fintype ι₂ →
    ∀ (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂),
      IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
      ∀ (g₁ g₂ : MetricField), RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        germPlusRecord Λ g₁ = germPlusRecord Λ g₂ →
        germMinusRecord Λ g₁ = germMinusRecord Λ g₂ →
        IsPureNegativeChiralRecord Λ g₁ →
        ∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
          (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
          (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
          (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
          (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
          (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
          (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
          (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (aK : Bool → (Fin 3 → ℂ) → ℂ)
          (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
          (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (κ : Bool → ℂ → Bool → ℂ)
          (S_can_sw : RayTuple (Bool × Bool))
          (V_can : (Bool × Bool) → Set (Fin 5 → ℂ))
          (Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
          (W_can : (Bool × Bool) → Set (Fin 5 → ℂ))
          (W'_can : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f'_can : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ))
          (μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (ψ₁ ψ₂ : MPt → MPt)
          (V₁_cot : ι₁ → Set (Fin 5 → ℂ)) (V₁'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f₁' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ))
          (μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (V₂_cot : ι₂ → Set (Fin 5 → ℂ)) (V₂'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f₂' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₂ × (Fin 5 → ℂ))
          (μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
          (h₁₂ : RayHom ι₁ ι₂)
          (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          let h_sw := spinSwapMetric h
          let E_sw := spinSwapFrame E
          let Q'Minus := curvedConormalSkySwapped E_sw H3 Γ
          let S_can := spinSwapRayTuple S_can_sw
          IsShortLeafQuotient h_sw E_sw R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
          (∀ i j y, β i j y = 0) ∧
          IsOrdinaryObject Λ U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
          IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ h_sw ∧
          markScalarCurvature h_sw / 4 = Λ ∧
          IsRayObjectT Λ S_can_sw ∧ RayRecoversT S_can_sw h_sw ∧ IsCanonicalRayOf Λ h_sw S_can_sw ∧
          IsRayObjectT Λ S_can ∧ RayRecoversT S_can h ∧
          IsContactDualTranslation S_can V_can Tcal_can ∧
          IsRayComparisonT S₁ S_can h₁ ∧ h₁.1 = ψ₁ ∧
          IsRayComparisonT S₂ S_can h₂ ∧ h₂.1 = ψ₂ ∧
          IsFixedMarkIsometryVia ψ₁ g₁ h ∧ IsFixedMarkIsometryVia ψ₂ g₂ h ∧
          IsRayComparisonT S₁ S₂ h₁₂ ∧
          IsFixedMarkIsometryVia (RayHom.base h₁₂) g₁ g₂ ∧
          (fun x => ψ₂ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] ψ₁ ∧
          IsContactDualTranslation S₁ V₁_cal Tcal₁ ∧
          IsContactDualTranslation S₂ V₂_cal Tcal₂ ∧
          match S₁, S₂, S_can with
          | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, H₁, I₁, _, _),
            (U₂, O₂, φ₂, α₂, c₂, Q₂, _, H₂, I₂, _, _),
            (U_can, O_can, φ_can, α_can, c_can, Q_can, _, _, _, _, _) =>
            IsContactSkyComparison
              U_can O_can φ_can α_can c_can Q_can
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              Q'Minus id W_can W'_can C_can f'_can μ_can ∧
            IsContactSkyComparison
              U₁ O₁ φ₁ α₁ c₁ Q₁
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              Q'Minus ψ₁ V₁_cot V₁'_cot f₁ f₁' μ₁ ∧
            IsContactSkyComparison
              U₂ O₂ φ₂ α₂ c₂ Q₂
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              Q'Minus ψ₂ V₂_cot V₂'_cot f₂ f₂' μ₂ ∧
            ∀ (a b : Bool) (z₀ : ℂ × ℂ),
              ∃ (i₁ : ι₁) (i₂ : ι₂) (k : Bool × Bool) (jl : Bool × Fin 3)
                (A₁₂ A₁ A₂ A_can A₁_cot A₂_cot : P81SourceComparison) (U : Set P81RayChart),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ ∧
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                IsOpen U ∧ y₀ ∈ U ∧
                U ⊆ A₁₂.ray.source ∧ U ⊆ A₁.ray.source ∧ U ⊆ (A₁₂.comp A₂).ray.source ∧
                U ⊆ (A₁.comp A_can).ray.source ∧ U ⊆ A₁_cot.ray.source ∧
                U ⊆ (A₁₂.comp A₂_cot).ray.source ∧
                IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂ ∧
                IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁ ∧
                IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂ ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
                  W_can C_can μ_can k jl A_can ∧
                (∀ z ∈ A_can.ray.source, A_can.shift z = 0) ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
                  V₁_cot f₁ μ₁ i₁ jl A₁_cot ∧
                IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
                  V₂_cot f₂ μ₂ i₂ jl A₂_cot ∧
                Set.EqOn (A₁₂.comp A₂).ray A₁.ray U ∧
                Set.EqOn (A₁₂.comp A₂).unit A₁.unit U ∧
                Set.EqOn (A₁₂.comp A₂).shift A₁.shift U ∧
                Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ) ∧
                Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U ∧
                Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U ∧
                Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U ∧
                Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
                A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source ∧
                Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source ∧
                Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ) ∧
                Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U ∧
                Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U ∧
                Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U ∧
                Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
                ∀ y ∈ U,
                  bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
                  bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3)) ∧
  -- (4) Explicit ε = 1 generated ray object B.ray p 1 specialization on BOTH pure chiral axes
  (∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
      (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby,
      IsGeneratedRayAtOne a W B p ∧
      ((∀ r : ℕ, generationMinus (a.input p) r = 0) →
        ∃ g : MetricField,
          RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
          IsPurePositiveChiralRecord (a.label p) g ∧
          markScalarCurvature g / 4 = a.label p ∧
          (∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
            (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
            (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
            (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
            (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
            (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
            (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
            (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
            (aK : Bool → (Fin 3 → ℂ) → ℂ)
            (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
            (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
            (κ : Bool → ℂ → Bool → ℂ)
            (ψ : MPt → MPt) (V : K5Chart → Set (Fin 5 → ℂ))
            (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
            (f : K5Chart × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
            (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
            (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
            IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
            (∀ i j y, β i j y = 0) ∧
            IsOrdinaryObject (a.label p) U3 O3 φ3 ℓ lam aK τ β κ ∧
            IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
            IsFixedMarkIsometryVia ψ g h ∧
            match B.ray p 1 with
            | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
              (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
              IsContactSkyComparison
                U O φ α c Q
                (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
                (curvedConormalSky E H3 Γ) ψ V V' f f' μ)) ∧
      ((∀ r : ℕ, generationPlus (a.input p) r = 0) →
        ∃ g : MetricField,
          RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
          IsPureNegativeChiralRecord (a.label p) g ∧
          markScalarCurvature g / 4 = a.label p ∧
          (∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
            (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
            (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
            (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
            (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
            (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
            (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
            (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
            (aK : Bool → (Fin 3 → ℂ) → ℂ)
            (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
            (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
            (κ : Bool → ℂ → Bool → ℂ)
            (ψ : MPt → MPt) (V : K5Chart → Set (Fin 5 → ℂ))
            (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
            (f : K5Chart × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
            (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
            (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
            IsShortLeafQuotient (spinSwapMetric h) (spinSwapFrame E) R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
            (∀ i j y, β i j y = 0) ∧
            IsOrdinaryObject (a.label p) U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
            IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ (spinSwapMetric h) ∧
            IsFixedMarkIsometryVia ψ g h ∧
            match B.ray p 1 with
            | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
              (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
              IsContactSkyComparison
                U O φ α c Q
                (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
                (curvedConormalSkySwapped (spinSwapFrame E) H3 Γ) ψ V V' f f' μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
