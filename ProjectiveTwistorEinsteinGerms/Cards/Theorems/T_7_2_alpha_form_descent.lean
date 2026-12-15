module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data

/-!
# Descent of the tautological line bundle, weighted 1-form `τ`, and canonical root `aK` (Lemma 7.2, PB-1a)

On the separated short alpha-leaf quotient `Z_+` of a marked normal Einstein metric `(h, E)` with
vanishing negative Weyl spinor, constructs:
1. the parallel transport factor `tFactor` along the short alpha leaves `Γ`;
2. the descended holomorphic line bundle `L` (`lam`, `IsHoloLineBundle U O φ lam`);
3. the descended weighted 1-form `τ ∈ H⁰(Ω¹ ⊗ L²)` with exact pullback identity
   `(tFactor a lam z)² · ϑ^a_{Γ(lam, z)}(W) = τ_a(z)(dH_a W)`;
4. the descended nowhere-vanishing canonical root `aK ∈ H⁰(K_{Z_+} ⊗ L⁴)` with exact pullback
   identity `(tFactor a lam z)⁴ · alphaThreeForm(W₀, W₁, W₂) = aK_a(z) · det₃(dH_a W₀, dH_a W₁, dH_a W₂)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- Block PB-1a: descent of `tFactor`, line bundle `lam`, weighted 1-form `τ`, and canonical root `aK`
onto any separated short alpha-leaf quotient of a marked normal Einstein metric with `Ψ⁻ = 0`. -/
def T_7_2_alpha_form_descent : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C D = 0) →
    0 < R₀ → R₀ ≤ ρ →
    (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
        alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
        alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
      fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
        fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p)) →
    IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ →
    ∃ (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)),
      -- Parallel transport factor `tFactor`
      (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a)) ∧
      (∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
        ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) ∧
      -- Descended holomorphic line bundle `L`
      IsHoloLineBundle U O φ lam ∧
      (∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam a (!a) z =
          tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
            (tFactor a lam₀ z * (Γ a lam₀ z).2)) ∧
      -- Descended weighted 1-form `τ ∈ H⁰(Ω¹ ⊗ L²)` and exact pullback
      (∀ i, DifferentiableOn ℂ (τ i) (U i)) ∧
      (∀ i j, ∀ y ∈ O i j, ∀ w,
        τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w) ∧
      (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
        tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
          τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W)) ∧
      -- Descended canonical root `aK ∈ H⁰(K_{Z_+} ⊗ L⁴)` and exact 3-form pullback
      (∀ i, DifferentiableOn ℂ (aK i) (U i) ∧ ∀ y ∈ U i, aK i y ≠ 0) ∧
      (∀ i j, ∀ y ∈ O i j,
        aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y) ∧
      (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
        tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
          aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
            fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det)

end ProjectiveTwistorEinsteinGerms.Cards
