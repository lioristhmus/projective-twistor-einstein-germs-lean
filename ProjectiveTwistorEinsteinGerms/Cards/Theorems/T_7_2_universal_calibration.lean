module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Universal marking and calibration along every sky line `ℓ_x` (Lemma 7.2, PB-1b)

Given a separated short alpha-leaf quotient `IsShortLeafQuotient` equipped with the descended
parallel transport factor `tFactor`, line bundle `lam`, weighted 1-form `τ`, and canonical root `aK`
from `T_7_2_alpha_form_descent`, constructs at every point `x ∈ B_r^{L2}`:
* the orthonormal frame `Ex : MPt →L[ℂ] MPt` (`E x` on spin components);
* the reparametrized holomorphic line family `m y a ζ := ℓ (x + Ex y) a ζ`;
* the calibration `k` of `L|_{ℓ_x} ≅ 𝒪(1)` (`IsLineCentralCalibration`);
* the marking `u` of `N_{ℓ_x/Z_+} ≅ S_x ⊗ 𝒪(1)` (`IsOrdinaryMarking` and `IsOrdinaryRootCalibration`),
with `Ex = id` and `m = ℓ` at the mark `x = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped BigOperators Topology

/-- Block PB-1b: universal calibration and normal-bundle marking at every point `x ∈ B_r^{L2}`
of the short alpha-leaf quotient, specializing to `(κ, u₀)` at `x = 0`. -/
def T_7_2_universal_calibration : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK : Bool → (Fin 3 → ℂ) → ℂ)
    (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    0 < R₀ → R₀ ≤ ρ →
    IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ →
    -- Descent hypotheses from `T_7_2_alpha_form_descent`
    (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a)) →
    (∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) →
    IsHoloLineBundle U O φ lam →
    (∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2)) →
    (∀ i j, ∀ y ∈ O i j, ∀ w,
      τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w) →
    (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
        τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W)) →
    (∀ i j, ∀ y ∈ O i j,
      aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y) →
    (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
      tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
        aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
          fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det) →
    -- Universal fiber calibration and marking at every `x ∈ B_r^{L2}`
    (∀ x : MPt, ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
      ∃ (Ex : MPt →L[ℂ] MPt) (m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ))
        (k : Bool → ℂ → Bool → ℂ) (u : FixedTangent.SpinIndex → Bool → ℂ → Bool → (Fin 3 → ℂ)),
        (∀ v : MPt, Ex v = (E x).mulVec v) ∧
        Function.Injective Ex ∧
        (∀ y a ζ, m y a ζ = ℓ (x + Ex y) a ζ) ∧
        (∀ v v' : MPt, ∑ c, ∑ d, Ex v c * h x c d * Ex v' d =
          ∑ c, ∑ d, v c * FixedTangent.metric c d * v' d) ∧
        (∃ W ∈ 𝓝 (0 : MPt), ∀ a,
          IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => m y.1 a y.2)) ∧
        (∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ, ∃ a' ζ',
          AtlasSame O φ (m y a ζ) (ℓ (x + Ex y) a' ζ')) ∧
        IsLineEmbedding O φ (m 0) ∧
        IsOrdinaryMarking O φ m u ∧
        IsLineCentralCalibration O φ lam τ (m 0) k ∧
        IsOrdinaryRootCalibration O φ m aK k u)

end ProjectiveTwistorEinsteinGerms.Cards
