module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.Basic

/-!
# Appendix E.1: Complete-fiber 2-chart reduction and curved negative contour `P_Z`

Definitions for restricting an arbitrary finite-atlas `L^{-6}` Čech 1-cocycle `β` along the
line family `ℓ_x` of an ordinary object (`IsOrdinaryUnlabeled`), trivializing `L|_{ℓ_x} ≅ 𝒪(1)`
by a holomorphic calibration family `k`, reducing to a standard 2-chart `𝒪(-6)` cocycle `F(x, ζ)`,
and taking the curved negative contour integral `P_Z(β)`.

All definitions here are purely descriptive (no conclusions or existence are assumed).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Holomorphic Čech 1-cocycle of `L^{-6}` on an ordinary threefold atlas `(O, φ, lam)`. -/
def IsOrdinaryCocycle {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (lam : ι → ι → (Fin 3 → ℂ) → ℂ)
    (β : ι → ι → (Fin 3 → ℂ) → ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (β i j) (O i j)) ∧
  (∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
    β i l y = β i j y + lam i j y ^ 6 * β j l (φ i j y))

/-- Holomorphic family of nowhere-vanishing calibrations `k x : L|_{ℓ_x} ≅ 𝒪(1)` on an open
neighborhood `W₀` of `0 ∈ MPt` (sections of `L^{-1} ⊗ 𝒪(1)` along each `ℓ_x`). -/
def IsLineCalibrationFamily {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ) (W₀ : Set MPt)
    (k : MPt → Bool → ℂ → ι → ℂ) : Prop :=
  IsOpen W₀ ∧ (0 : MPt) ∈ W₀ ∧
  (∀ a i, DifferentiableOn ℂ (fun p : MPt × ℂ => k p.1 a p.2 i)
    {p : MPt × ℂ | p.1 ∈ W₀ ∧ AtlasInChart O (ℓ p.1 a p.2) i}) ∧
  (∀ x ∈ W₀, ∀ a ζ i j, AtlasInChart O (ℓ x a ζ) i → AtlasInChart O (ℓ x a ζ) j →
    k x a ζ j = (lam i j (atlasCoord φ (ℓ x a ζ) i))⁻¹ * k x a ζ i) ∧
  (∀ x ∈ W₀, ∀ (ζ : ℂ) i, ζ ≠ 0 →
    AtlasInChart O (ℓ x false ζ) i → AtlasInChart O (ℓ x true ζ⁻¹) i →
    k x false ζ i = ζ * k x true ζ⁻¹ i) ∧
  (∀ x ∈ W₀, ∀ a ζ i, AtlasInChart O (ℓ x a ζ) i → k x a ζ i ≠ 0)

/-- Pullback of an `L^{-6}` atlas cocycle `β` along `ℓ_x`, trivialized as an `𝒪(-6)` cocycle
via `(k_i⁻¹)^6`: `c s i j (x, ζ) = (k x s ζ i)⁻¹ ^ 6 * β i j (atlasCoord φ (ℓ x s ζ) i)`. -/
def e1PullbackCocycle {ι : Type} (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)) (k : MPt → Bool → ℂ → ι → ℂ)
    (β : ι → ι → (Fin 3 → ℂ) → ℂ) (s : Bool) (i j : ι) (p : MPt × ℂ) : ℂ :=
  (k p.1 s p.2 i)⁻¹ ^ 6 * β i j (atlasCoord φ (ℓ p.1 s p.2) i)

/-- Standard north-frame spin weight `∏_{m=0}^3 π_{B_m}(ζ)` with `π_{0'} = 1, π_{1'} = ζ`. -/
def e1SpinWeight (B : Fin 4 → FixedTangent.SpinIndex) (ζ : ℂ) : ℂ :=
  ∏ i : Fin 4, p1LinearCoeff false ζ (B i)

/-- Fiber residue integral `(2πi)⁻¹ ∮_{|ζ|=1} π_{B₀} π_{B₁} π_{B₂} π_{B₃} F(x, ζ) dζ` of a
standard two-chart `𝒪(-6)` representative `F(x, ζ)`. -/
def e1FiberContour (F : MPt × ℂ → ℂ) (x : MPt) (B : Fin 4 → FixedTangent.SpinIndex) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun ζ : ℂ => e1SpinWeight B ζ * F (x, ζ)) 0 1

/-- `(F, b)` is a holomorphic standard two-chart reduction of `e1PullbackCocycle φ ℓ k β` on
`ball 0 r × {R⁻¹ < |ζ| < R}` (matching `T_cousin_p1_two_chart` with `m = -6`). -/
def IsFiberTwoChartReduction {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (k : MPt → Bool → ℂ → ι → ℂ) (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (r R : ℝ) (F : MPt × ℂ → ℂ) (b : Bool → ι → MPt × ℂ → ℂ) : Prop :=
  0 < r ∧ 1 < R ∧
  (∀ s, ∀ x ∈ Metric.ball (0 : MPt) r, ∀ ζ : ℂ, ‖ζ‖ < R →
    ∃ i, AtlasInChart O (ℓ x s ζ) i) ∧
  DifferentiableOn ℂ F (Metric.ball (0 : MPt) r ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}) ∧
  (∀ s i, DifferentiableOn ℂ (b s i)
    ({p : MPt × ℂ | AtlasInChart O (ℓ p.1 s p.2) i} ∩
      (Metric.ball (0 : MPt) r ×ˢ Metric.ball (0 : ℂ) R))) ∧
  (∀ s i j, ∀ p : MPt × ℂ, p.1 ∈ Metric.ball (0 : MPt) r → ‖p.2‖ < R →
    AtlasInChart O (ℓ p.1 s p.2) i → AtlasInChart O (ℓ p.1 s p.2) j →
    e1PullbackCocycle φ ℓ k β s i j p = b s j p - b s i p) ∧
  (∀ i j (x : MPt) (ζ : ℂ), x ∈ Metric.ball (0 : MPt) r → R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
    AtlasInChart O (ℓ x false ζ) i → AtlasInChart O (ℓ x true ζ⁻¹) j →
    e1PullbackCocycle φ ℓ k β false i j (x, ζ) - F (x, ζ) =
      ζ ^ (-6 : ℤ) * b true j (x, ζ⁻¹) - b false i (x, ζ))

/-- Relational definition of the curved negative contour field `ψ = P_Z(β)` on `ball 0 r`:
there exists a standard two-chart reduction `(F, b)` of `e1PullbackCocycle φ ℓ k β` whose
fiber residue integral equals `ψ` on `ball 0 r`. -/
def IsCurvedContourField {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (k : MPt → Bool → ℂ → ι → ℂ) (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (r : ℝ) (ψ : MPt → (Fin 4 → FixedTangent.SpinIndex) → ℂ) : Prop :=
  0 < r ∧ ∃ (R : ℝ) (F : MPt × ℂ → ℂ) (b : Bool → ι → MPt × ℂ → ℂ),
    IsFiberTwoChartReduction O φ ℓ k β r R F b ∧
    ∀ x ∈ Metric.ball (0 : MPt) r, ∀ B, ψ x B = e1FiberContour F x B

/-- Linear combination of two atlas Čech 1-cocycles. -/
def e1CocycleLinearComb {ι : Type} (c₁ c₂ : ℂ) (β₁ β₂ : ι → ι → (Fin 3 → ℂ) → ℂ) :
    ι → ι → (Fin 3 → ℂ) → ℂ :=
  fun i j y => c₁ * β₁ i j y + c₂ * β₂ i j y

end ProjectiveTwistorEinsteinGerms.Cards
