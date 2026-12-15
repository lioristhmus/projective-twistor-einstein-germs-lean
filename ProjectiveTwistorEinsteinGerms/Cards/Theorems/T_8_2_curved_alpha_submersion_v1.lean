module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_curved_chiral_cotangent_v1

/-!
# Theorem 8.2 (Block CL-C1): Curved Alpha-Submersion and Conormal Sky Comparison (`T_8_2_curved_alpha_submersion_v1`)

Pure statement card proving the curved positive-chiral (`U⁻ = 0`) core of Theorem 8.2
(the v1.1 manuscript, §8.2 L1594–1621) at every `Λ : ℂ` (including
`Λ = 0`) and arbitrary Weyl/Petrov type:

1. **Radial frame uniqueness**: any two radial orthonormal frames `E, F` for a marked normal
   Einstein metric `h` coincide on their common ball `Metric.ball 0 (min ρ R)`.
2. **Curved `U⁻ = 0` alpha-submersion & actual `IsContactSkyComparison` for normal `(h, ρ, E)`**:
   for every `(h, ρ, E)` with `IsMarkedNormalEinsteinOn Λ h ρ`, `IsRadialFrameOn h ρ E`, and
   `IsSelfDualWeylOn Λ h ρ E`:
   - `T_4_2_ray_canonical` supplies the canonical ray object `S_can = canonicalRayTuple Λ h F γ P R T`
     (`IsRayObjectT Λ S_can`, `RayRecoversT S_can h`, `IsCanonicalRayOf Λ h S_can`);
   - `T_7_2_alpha_quotient_ordinary_core` supplies the separated short alpha-leaf quotient `Z_+(h)`
     with `IsShortLeafQuotient h E`, `β = 0`, `IsOrdinaryObject Λ`, `IsOrdinaryPhysicalScale ... h`,
     and `markScalarCurvature h / 4 = Λ`;
   - `ρPlus := curvedAlphaSubmersion (Equiv.refl _) H` satisfies `IsAlphaSubmersion` on an open
     neighborhood `V_sub` of the central sky of `S_can`;
   - the annihilator map `CPlus := annihilatorMap ... ρPlus` sends every nearby sky `Q_can x a b z`
     onto the intrinsic curved conormal sky `curvedConormalSky E H Γ x a (!b) (z.1, -z.2)`
     (covering `ℓ_x` and satisfying `IsConormalToCurve`), is injective on the compact central sky,
     and extends via `T_8_2_cotangent_contact_comparison_v1` Clauses (2)+(3) to an actual
     `IsContactSkyComparison` between `S_can` and `(ℙ(T^* Z_+), curvedConormalSky E H Γ)` with
     base map `id`, forward map `CPlus`, and explicit annihilator multiplier `μ`.
3. **General marked Einstein germ `U⁻ = 0` corollary**: for every `IsMarkedEinsteinGerm Λ g` with
   `IsPurePositiveChiralRecord Λ g`, supplies a fixed-mark isometric normal representative `(h, ρ, E)`
   with `markScalarCurvature g / 4 = Λ` and the complete curved `IsContactSkyComparison` of (2).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem 8.2 (Block CL-C1): radial frame uniqueness, curved `U⁻ = 0` alpha-submersion
`IsAlphaSubmersion`, conormal sky landing `IsConormalToCurve`, and actual `IsContactSkyComparison`
between the canonical curved ray contact 5-fold `Z_ray(h)` and `ℙ(T^* Z_+(h))` for every `Λ : ℂ`
(including `Λ = 0`) and arbitrary self-dual Weyl curvature. -/
def T_8_2_curved_alpha_submersion_v1 : Prop :=
  -- (1) Uniqueness of the radial orthonormal frame on the common ball
  (∀ (Λ : ℂ) (h : MetricField) (ρ R : ℝ) (E F : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → 0 < R → IsRadialFrameOn h ρ E → IsRadialFrameOn h R F →
    ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x) ∧
  -- (2) Curved U⁻ = 0 alpha-submersion and actual IsContactSkyComparison for normal (h, ρ, E)
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E → IsSelfDualWeylOn Λ h ρ E →
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ)
      (R₀ r : ℝ) (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (V_sub W : (Bool × Bool) → Set (Fin 5 → ℂ))
      (W' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ)),
      let e := Equiv.refl (Bool × Bool)
      let S_can := canonicalRayTuple Λ h F γ P R T
      let U5 := fun i => canonChart R (e i)
      let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
      let φ5 := hitTransition F γ T R e
      let α5 := hilbertForm h F e
      let c5 := hitContactScale F γ T e φ5
      let Q5 := skyFamily F γ T R e
      let ρPlus := curvedAlphaSubmersion e H
      let CPlus := annihilatorMap α5 φ3 ρPlus
      let Q'Plus := curvedConormalSky E H Γ
      let μ : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
        fun i jl y => (annihilatorCovector α5 φ3 ρPlus i y jl.1 jl.2)⁻¹
      IsHitFlowData h F γ ρ₀ R K T ∧
      IsTractorTransportOn Λ h R K T γ P ∧
      IsHitTransition F γ T R e φ5 ∧
      IsRayObjectT Λ S_can ∧
      RayRecoversT S_can h ∧
      IsCanonicalRayOf Λ h S_can ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
      markScalarCurvature h / 4 = Λ ∧
      IsHoloAtlas 5 (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) ∧
      IsHoloContact (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) ∧
      IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus ∧
      (∀ i, W i ⊆ V_sub i) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (Q'Plus x a b z)) (ℓ x b z.2) ∧
        IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (Q'Plus x a b z)) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
          (Q5 x a b z) (Q'Plus x a (!b) (z.1, -z.2))) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
          (Q5 0 a (!b) (z.1, -z.2)) (Q'Plus 0 a b z)) ∧
      IsContactSkyComparison
        U5 O5 φ5 α5 c5 Q5
        (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) Q'Plus
        id W W' CPlus f' μ) ∧
  -- (3) General marked Einstein germ U⁻ = 0 corollary
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → IsPurePositiveChiralRecord Λ g →
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧ IsSelfDualWeylOn Λ h ρ E ∧
      ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ)
        (R₀ r : ℝ) (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
        (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
        (H : Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
        (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
        (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
        (aK : Bool → (Fin 3 → ℂ) → ℂ)
        (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
        (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
        (κ : Bool → ℂ → Bool → ℂ)
        (V_sub W : (Bool × Bool) → Set (Fin 5 → ℂ))
        (W' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
        (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ)),
        let e := Equiv.refl (Bool × Bool)
        let S_can := canonicalRayTuple Λ h F γ P R T
        let U5 := fun i => canonChart R (e i)
        let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
        let φ5 := hitTransition F γ T R e
        let α5 := hilbertForm h F e
        let c5 := hitContactScale F γ T e φ5
        let Q5 := skyFamily F γ T R e
        let ρPlus := curvedAlphaSubmersion e H
        let CPlus := annihilatorMap α5 φ3 ρPlus
        let Q'Plus := curvedConormalSky E H Γ
        let μ : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
          fun i jl y => (annihilatorCovector α5 φ3 ρPlus i y jl.1 jl.2)⁻¹
        IsHitFlowData h F γ ρ₀ R K T ∧
        IsTractorTransportOn Λ h R K T γ P ∧
        IsRayObjectT Λ S_can ∧
        RayRecoversT S_can h ∧
        IsCanonicalRayOf Λ h S_can ∧
        0 < R₀ ∧ R₀ ≤ ρ ∧
        IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ ∧
        (∀ i j y, β i j y = 0) ∧
        IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
        IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
        markScalarCurvature h / 4 = Λ ∧
        IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus ∧
        (∀ i, W i ⊆ V_sub i) ∧
        IsContactSkyComparison
          U5 O5 φ5 α5 c5 Q5
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) Q'Plus
          id W W' CPlus f' μ)

end ProjectiveTwistorEinsteinGerms.Cards

end
