module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Appendix E.2. The quotient of a specified two-chart atlas

Fix every flow, hit, graph and overlap map. The quotient construction uses
orthonormality of the frame and invertibility of the free minors. It needs no
Einstein equation, scalar-curvature parameter or existence choice of another atlas.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

/-- Construct the intrinsic open Hausdorff quotient from the given convex
graph coordinates and their exact overlap laws. The embedded sky map is
the selected hit in the smaller angular chart. -/
def T_e_2_fixed_atlas_to_quotient_v1 : Prop :=
  ∀ (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (R₀ r rH : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
      0 < r → 2 * r < rH → rH ≤ R₀ →
      (∀ x ∈ ball (0 : Point) R₀, (E x)ᵀ * h x * E x = metric) →
      (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E a p).det ≠ 0) →
      (IsHoloAtlas 3 U O φ ∧
      -- Hit maps `H`, leaf graphs `Γ`, and flow `Ψ`
      (∀ a : Bool,
        AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
          (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)) ∧
        (∀ p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2, Ψ a 0 p = p) ∧
        AnalyticOnNhd ℂ (H a) (ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2) ∧
        AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
          (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
        (∀ z ∈ U a, (alphaSection a z).1 ∈ ball (0 : Point) rH ∧
          (alphaSection a z).2 ∈ ball (0 : ℂ) 2 ∧
          Γ a 0 z = alphaSection a z ∧ H a (alphaSection a z) = z) ∧
        (∀ p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2, ∀ A : SpinIndex,
          fderiv ℂ (H a) p (alphaFieldNorm h E a A p) = 0) ∧
        (∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
          p.2 ∈ ball (0 : ℂ) 2 →
          Γ a (alphaFree a p.1) (H a p) = p ∧
          (fderiv ℂ (H a) p (0, 1)) 2 ≠ 0) ∧
        (∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
          ‖p.2‖ < 4 / 3 → H a p ∈ U a) ∧
        (∀ p : Point × ℂ, ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
          p.2 ∈ ball (0 : ℂ) 2 → ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
          H a (Ψ a lam p) = H a p ∧
          HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ a mu p)
            ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 0 (Ψ a lam p)) +
              (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 1 (Ψ a lam p)))
            lam) ∧
        (∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
          (Γ a lam z).1 ∈ ball (0 : Point) rH ∧
          (Γ a lam z).2 ∈ ball (0 : ℂ) 2 ∧
          alphaFree a (Γ a lam z).1 = lam ∧
          H a (Γ a lam z) = z ∧
          HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
            ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 0 (Γ a lam z)) +
              (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 1 (Γ a lam z)))
            lam) ∧
        (∀ z ∈ U a, ∀ lam mu : Fin 2 → ℂ,
          lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) → mu ∈ ball (0 : Fin 2 → ℂ) (2 * r) →
          lam + mu ∈ ball (0 : Fin 2 → ℂ) (2 * r) →
          ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r →
          Ψ a mu (Γ a lam z) = Γ a (lam + mu) z) ∧
        (∀ z ∈ U a,
          Convex ℝ {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
          IsPreconnected {lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
          ∃ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
            ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r)) ∧
      -- Overlap exact hit formula, surjectivity, and membership criterion
      (∀ a : Bool, ∀ z ∈ O a (!a),
        (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
          ‖(WithLp.toLp 2 (Γ a lam z).1 : EuclideanSpace ℂ Index)‖ < r →
          (Γ a lam z).2 ≠ 0 ∧ (Γ a lam z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
          H (!a) (alphaChartSwap (Γ a lam z)) = φ a (!a) z) ∧
        (∃ p : Point × ℂ,
          ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r ∧
          p.2 ∈ ball (0 : ℂ) 2 ∧ p.2 ≠ 0 ∧ p.2⁻¹ ∈ ball (0 : ℂ) 2 ∧
          H a p = z ∧ H (!a) (alphaChartSwap p) = φ a (!a) z)) ∧
      (∀ (a : Bool) (p : Point × ℂ),
        ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r →
        p.2 ∈ ball (0 : ℂ) 2 → p.2 ≠ 0 → p.2⁻¹ ∈ ball (0 : ℂ) 2 →
        H a p ∈ U a → H (!a) (alphaChartSwap p) ∈ U (!a) →
        H a p ∈ O a (!a) ∧ φ a (!a) (H a p) = H (!a) (alphaChartSwap p)) ∧
      -- Exact central values and differentials at `x = 0`
      (∀ (a : Bool) (ζ : ℂ), ζ ∈ ball (0 : ℂ) 2 →
        H a (0, ζ) = ![0, 0, ζ] ∧
        ∀ dx dζ, fderiv ℂ (H a) (0, ζ) (dx, dζ) =
          ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ])) →
      IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ
        (fun x a ζ => if ‖ζ‖ ≤ 1 then (a, H a (x, ζ)) else (!a, H (!a) (x, ζ⁻¹)))

end ProjectiveTwistorEinsteinGerms.Cards
