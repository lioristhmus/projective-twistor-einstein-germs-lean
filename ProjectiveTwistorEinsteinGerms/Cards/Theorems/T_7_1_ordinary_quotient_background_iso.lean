module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

/-!
# Fixed-mark background biholomorphism and calibrated bundle isomorphism `Z(h) ≃ W` (Boundary B1 / §7.1)

Given:
1. An arbitrary independent unlabeled ordinary object `W = (U, O, φ, ℓ, lam, aK, τ, β, κ)`
   (arbitrary index type `ι : Type`, no contactness assumption on `τ`) equipped with its physical
   scale `(r_W, g, E_W, k_W)` and incidence pullback identities from `T_7_1_ordinary_incidence_pullback`;
2. A local analytic isometry `χ` (`χ 0 = 0`, `Dχ 0 = id`) from `(h, E_q)` to `(g, E_W)` together
   with its analytic `SL(2, ℂ) × SL(2, ℂ)` spin-frame lift `(r₁, A, B)` from
   `T_7_1_isometry_spin_gauge_lift`;
3. A separated short alpha-leaf quotient `Z(h) = (U_q, O_q, φ_q, Ψ_q, H_q, Γ_q, ℓ_q)` with
   `R₀ ≤ r₁`, equipped with its descended `(tFactor, lam_q, aK_q, τ_q, κ_q)` from
   `T_7_2_alpha_form_descent` and `T_7_2_universal_calibration`;

constructs:
* the fixed-mark 3D biholomorphic comparison germ `(V', V, f', f)` along `ℓ_q 0 ↦ ℓ 0` with
  `f' (a, z) = ℓ (χ (alphaSection a z).1) a (spinMobius (B (alphaSection a z).1) a (z 2))`,
  mapping `ℓ_q x ↦ ℓ (χ x)` near `0` and `ℓ_q 0 ↦ ℓ 0` identically;
* the explicit calibrated holomorphic line-bundle isomorphism `E'_cal` on all of `U_q`
  (`E'_cal a i z = s * (spinMobiusMult * k_W)⁻¹` with `s² = 1`) preserving transitions,
  nonvanishing, the canonical root `aK` (`E'⁴`), the weighted 1-form `τ` (`E'²`), and the central
  calibration `κ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Background fixed-mark biholomorphism and calibrated line-bundle isomorphism (preserving
`lam`, `aK`, `τ`, and `κ`) from any sufficiently small separated short alpha-leaf quotient `Z(h)`
to any independent ordinary object `W`. -/
def T_7_1_ordinary_quotient_background_iso : Prop :=
  ∀ {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {κ : Bool → ℂ → ι → ℂ}
    {r_W : ℝ} {g : MetricField} {E_W : MPt → Matrix Index Index ℂ}
    {k_W : MPt → Bool → ℂ → ι → ℂ}
    {h : MetricField} {E_q : Point → Matrix Index Index ℂ}
    {r₁ : ℝ} {χ : Point → Point} {A B : Point → Matrix SpinIndex SpinIndex ℂ}
    {R₀ r : ℝ}
    {U_q : Bool → Set (Fin 3 → ℂ)} {O_q : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ}
    {H_q : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)}
    {tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ}
    {lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK_q : Bool → (Fin 3 → ℂ) → ℂ}
    {τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {κ_q : Bool → ℂ → Bool → ℂ},
    -- Hypotheses on the target ordinary object `W` and its Card 2 incidence pullback data
    IsHoloAtlas 3 U O φ →
    IsHoloLineBundle U O φ lam →
    (∀ i, DifferentiableOn ℂ (aK i) (U i) ∧ ∀ y ∈ U i, aK i y ≠ 0) →
    (∀ i, DifferentiableOn ℂ (τ i) (U i)) →
    0 < r_W →
    (∀ a, IsAtlasHolOn O φ (ball (0 : MPt) r_W ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2)) →
    (∀ x ∈ ball (0 : MPt) r_W, (E_W x).det ≠ 0) →
    (∀ x ∈ ball (0 : MPt) r_W,
      IsLineEmbedding O φ (ℓ x) ∧ IsLineCentralCalibration O φ lam τ (ℓ x) (k_W x)) →
    (∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → k_W 0 a ζ i = κ a ζ i) →
    (∀ a i, DifferentiableOn ℂ (fun p : MPt × ℂ => k_W p.1 a p.2 i)
      {p : MPt × ℂ | p.1 ∈ ball (0 : MPt) r_W ∧ AtlasInChart O (ℓ p.1 a p.2) i}) →
    (∀ (a : Bool) (p : Point × ℂ) (i : ι),
      p.1 ∈ ball (0 : Point) r_W → AtlasInChart O (ℓ p.1 a p.2) i →
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p
          (alphaField g E_W a C p) = 0) ∧
      (∀ W : Point × ℂ,
        k_W p.1 a p.2 i ^ 2 *
          τ i (atlasCoord φ (ℓ p.1 a p.2) i)
            (fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W) =
          alphaThetaForm g E_W a p W) ∧
      (∀ W₀ W₁ W₂ : Point × ℂ,
        aK i (atlasCoord φ (ℓ p.1 a p.2) i) * k_W p.1 a p.2 i ^ 4 *
          (Matrix.of ![
            fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₀,
            fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₁,
            fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) p W₂]).det =
          alphaThreeForm g E_W a p W₀ W₁ W₂)) →
    -- Hypotheses on the spin-frame lift `(χ, A, B)` from Card 1
    0 < r₁ →
    (∀ x ∈ ball (0 : Point) r₁, (E_q x).det ≠ 0) →
    AnalyticOnNhd ℂ χ (ball (0 : Point) r₁) →
    χ 0 = 0 →
    (∀ x ∈ ball (0 : Point) r₁, χ x ∈ ball (0 : Point) r_W) →
    A 0 = 1 → B 0 = 1 →
    (∀ x ∈ ball (0 : Point) r₁, (A x).det = 1 ∧ (B x).det = 1 ∧
      ActualNonlinearMetricPullback.jacobian χ x * E_q x =
        E_W (χ x) * SpinTransportProduct.productMatrix (A x) (B x)) →
    (∀ a : Bool,
      AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobiusMult (B p.1) a p.2)
        (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) ∧
      AnalyticOnNhd ℂ (fun p : Point × ℂ => spinMobius (B p.1) a p.2)
        (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) ∧
      AnalyticOnNhd ℂ (spinIncidenceLift χ B a)
        (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4)) →
    (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
      spinMobiusMult (B p.1) a p.2 ≠ 0 ∧
      deriv (fun ζ => spinMobius (B p.1) a ζ) p.2 = (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 2 ∧
      (∀ W : Point × ℂ,
        alphaThetaForm h E_q a p W =
          spinMobiusMult (B p.1) a p.2 ^ 2 *
            alphaThetaForm g E_W a (spinIncidenceLift χ B a p)
              (fderiv ℂ (spinIncidenceLift χ B a) p W)) ∧
      (∀ C : SpinIndex,
        fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_q a C p) =
          spinMobiusMult (B p.1) a p.2 •
            ∑ D : SpinIndex, A p.1 D C •
              alphaField g E_W a D (spinIncidenceLift χ B a p))) →
    (∀ (x : Point) (ζ : ℂ), x ∈ ball (0 : Point) r₁ →
      ζ ∈ ball (0 : ℂ) 4 → ζ ≠ 0 → ζ⁻¹ ∈ ball (0 : ℂ) 4 →
      spinMobius (B x) false ζ ≠ 0 ∧
      (spinMobius (B x) false ζ)⁻¹ = spinMobius (B x) true ζ⁻¹ ∧
      spinMobiusMult (B x) false ζ * spinMobius (B x) false ζ =
        ζ * spinMobiusMult (B x) true ζ⁻¹) →
    -- Hypotheses on the separated short-leaf quotient `Z(h)` and its descended data
    0 < R₀ → R₀ ≤ r₁ →
    IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q →
    (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_q a)) →
    (∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) →
    IsHoloLineBundle U_q O_q φ_q lam_q →
    (∀ a, ∀ z ∈ O_q a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ_q a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam_q a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ_q a lam₀ z).1) (φ_q a (!a) z) /
          (tFactor a lam₀ z * (Γ_q a lam₀ z).2)) →
    (∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E_q a (Γ_q a lam₀ z) W =
        τ_q a z (fderiv ℂ (H_q a) (Γ_q a lam₀ z) W)) →
    (∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
      tFactor a lam₀ z ^ 4 * alphaThreeForm h E_q a (Γ_q a lam₀ z) W₀ W₁ W₂ =
        aK_q a z * (Matrix.of ![fderiv ℂ (H_q a) (Γ_q a lam₀ z) W₀,
          fderiv ℂ (H_q a) (Γ_q a lam₀ z) W₁, fderiv ℂ (H_q a) (Γ_q a lam₀ z) W₂]).det) →
    (∀ a, ∀ z ∈ U_q a, aK_q a z ≠ 0) →
    IsLineCentralCalibration O_q φ_q lam_q τ_q (ℓ_q 0) κ_q →
    -- Conclusion: fixed-mark biholomorphic comparison and calibrated bundle isomorphism
    ∃ (V' : Bool → Set (Fin 3 → ℂ)) (V : ι → Set (Fin 3 → ℂ))
      (f' : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
      (f : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
      (E'_cal : Bool → ι → (Fin 3 → ℂ) → ℂ) (s : ℂ),
      s ^ 2 = 1 ∧
      (∀ a z, f' (a, z) =
        ℓ (χ (alphaSection a z).1) a (spinMobius (B (alphaSection a z).1) a (z 2))) ∧
      (∀ a i z, E'_cal a i z =
        s * (spinMobiusMult (B (alphaSection a z).1) a (z 2) *
          k_W (χ (alphaSection a z).1) a
            (spinMobius (B (alphaSection a z).1) a (z 2)) i)⁻¹) ∧
      IsAtlasNbhd U_q O_q φ_q V' {q | ∃ a ζ, q = ℓ_q 0 a ζ} ∧
      IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
      IsAtlasMapOn O_q φ_q O φ U_q f' ∧
      IsAtlasMapOn O_q φ_q O φ V' f' ∧
      IsAtlasMapOn O φ O_q φ_q V f ∧
      (∀ p q, AtlasMapsTo O_q φ_q O φ V' f' p q → AtlasMapsTo O φ O_q φ_q V f q p) ∧
      (∀ p q, AtlasMapsTo O φ O_q φ_q V f p q → AtlasMapsTo O_q φ_q O φ V' f' q p) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∃ r_map : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo O_q φ_q O φ V' f' (ℓ_q x a ζ)
          (ℓ (χ x) (r_map a ζ).1 (r_map a ζ).2)) ∧
      (∀ a ζ, AtlasMapsTo O_q φ_q O φ V' f' (ℓ_q 0 a ζ) (ℓ 0 a ζ)) ∧
      (∀ (a : Bool) (i : ι), DifferentiableOn ℂ (fun z => E'_cal a i z)
        {z | z ∈ U_q a ∧ AtlasInChart O (f' (a, z)) i}) ∧
      (∀ (a b : Bool) (i j : ι) (z z₂ : Fin 3 → ℂ), z ∈ U_q a → z₂ ∈ U_q b →
        AtlasSame O_q φ_q (a, z) (b, z₂) → AtlasInChart O (f' (a, z)) i →
        AtlasInChart O (f' (b, z₂)) j →
        E'_cal b j z₂ * lam_q a b z =
          lam i j (atlasCoord φ (f' (a, z)) i) * E'_cal a i z) ∧
      (∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ), z ∈ U_q a → AtlasInChart O (f' (a, z)) i →
        E'_cal a i z ≠ 0 ∧
        aK i (atlasCoord φ (f' (a, z)) i) *
            (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det =
          E'_cal a i z ^ 4 * aK_q a z ∧
        ∀ w, τ i (atlasCoord φ (f' (a, z)) i)
            (fderiv ℂ (fun z' => atlasCoord φ (f' (a, z')) i) z w) =
          E'_cal a i z ^ 2 * τ_q a z w) ∧
      (∀ a ζ (b : Bool) (i : ι), AtlasInChart O_q (ℓ_q 0 a ζ) b →
        atlasCoord φ_q (ℓ_q 0 a ζ) b ∈ U_q b →
        AtlasInChart O (f' (b, atlasCoord φ_q (ℓ_q 0 a ζ) b)) i →
        AtlasInChart O (ℓ 0 a ζ) i →
        κ_q a ζ b = E'_cal b i (atlasCoord φ_q (ℓ_q 0 a ζ) b) * κ a ζ i)

end ProjectiveTwistorEinsteinGerms.Cards
