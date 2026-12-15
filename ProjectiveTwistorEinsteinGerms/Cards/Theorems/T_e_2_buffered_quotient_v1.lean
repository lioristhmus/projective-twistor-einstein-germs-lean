module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1

/-!
# Appendix E.2. The quotient with the prescribed graph and overlap domains

For a single orthonormal frame use the given finite flow, hit and graph
satisfying the initialized identities and the common graph estimates. The
same chart formulas can then be used for every member of a parameter family.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

/-- Construct the short-leaf quotient on the displayed moving atlas. On a
genuine overlap the inverse angular coordinate stays admissible on the entire
free-coordinate parent, and every buffered hit equals the transition. -/
def T_e_2_buffered_quotient_v1 : Prop :=
  ∀ (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (R s t r M : ℝ)
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    0 < t → 4 * t ≤ s → s ≤ R → 0 < r → 1 ≤ M → 2 * r ≤ t / 2 →
    (M + 1) * r ≤ t / 2 → M * r < 1 / 16 →
    (∀ x ∈ ball (0 : Point) R, (E x)ᵀ * h x * E x = metric) →
    (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0) →
    (∀ a y z, Γ a y z = Ψ a y (alphaSection a z)) →
    (∀ a, AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) s ×ˢ (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2)))) →
    (∀ a, AnalyticOnNhd ℂ (H a) (ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2))) →
    (∀ a, AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) s ×ˢ
        {z : Fin 3 → ℂ | ‖z 0‖ < s ∧ ‖z 1‖ < s ∧ ‖z 2‖ < 7 / 2})) →
    (∀ a,
        (∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2), Ψ a 0 p = p) ∧
        (∀ y ∈ ball (0 : Fin 2 → ℂ) s, ∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2),
          Ψ a y p ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 ∧
          HasFDerivAt (fun u : Fin 2 → ℂ => Ψ a u p)
            ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 0 (Ψ a y p)) +
              (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
                (alphaFieldNorm h E a 1 (Ψ a y p))) y ∧
          alphaFree a (Ψ a y p).1 = alphaFree a p.1 + y) ∧
        (∀ y u : Fin 2 → ℂ, y ∈ ball (0 : Fin 2 → ℂ) s → u ∈ ball (0 : Fin 2 → ℂ) s →
          y + u ∈ ball (0 : Fin 2 → ℂ) s →
          ∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2),
            Ψ a y p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (7 / 2) →
            Ψ a u (Ψ a y p) = Ψ a (y + u) p) ∧
        (∀ ζ ∈ ball (0 : ℂ) (7 / 2), H a (0, ζ) = ![0, 0, ζ] ∧
          ∀ dx dζ, fderiv ℂ (H a) (0, ζ) (dx, dζ) =
            ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ]) ∧
        (∀ p ∈ ball (0 : Point) t ×ˢ ball (0 : ℂ) 2,
          Γ a (alphaFree a p.1) (H a p) = p ∧
          (fderiv ℂ (H a) p (0, 1)) 2 ≠ 0 ∧
          (∀ A : SpinIndex, fderiv ℂ (H a) p (alphaFieldNorm h E a A p) = 0) ∧
          ∀ y ∈ ball (0 : Fin 2 → ℂ) t, H a (Ψ a y p) = H a p) ∧
        (∀ z : Fin 3 → ℂ, ‖z 0‖ < t → ‖z 1‖ < t → ‖z 2‖ < 2 →
          Γ a 0 z = alphaSection a z ∧ H a (alphaSection a z) = z ∧
          ∀ y ∈ ball (0 : Fin 2 → ℂ) t,
            alphaFree a (Γ a y z).1 = y ∧ H a (Γ a y z) = z)) →
    (∀ a, (∀ x : Point, ‖x‖ ≤ t / 2 → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 →
          ‖H a (x, ζ) - ![0, 0, ζ]‖ ≤ M * ‖x‖) ∧
        ∀ z : Fin 3 → ℂ, ‖z 0‖ < (M + 1) * r → ‖z 1‖ < (M + 1) * r → ‖z 2‖ < 3 / 2 →
          (∀ y ∈ ball (0 : Fin 2 → ℂ) (2 * r), (Γ a y z).1 ∈ ball (0 : Point) t ∧
            ‖(Γ a y z).2 - z 2‖ < 1 / 16) ∧
          Convex ℝ {y ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ a y z).1 : EuclideanSpace ℂ Index)‖ < r} ∧
          IsPreconnected {y ∈ ball (0 : Fin 2 → ℂ) (2 * r) |
            ‖(WithLp.toLp 2 (Γ a y z).1 : EuclideanSpace ℂ Index)‖ < r}) →
    IsShortLeafQuotient h E R r (e2BufferedUV1 r M Γ) (e2BufferedOV1 r M H Γ)
      (e2BufferedPhiV1 H) Ψ H Γ
      (fun x a ζ => if ‖ζ‖ ≤ 1 then (a, H a (x, ζ)) else (!a, H (!a) (x, ζ⁻¹))) ∧
    ∀ a, ∀ z ∈ e2BufferedOV1 r M H Γ a (!a), ∀ y ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      103 / 200 < ‖(Γ a y z).2‖ ∧ (Γ a y z).2 ≠ 0 ∧ (Γ a y z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
      e2BufferedPhiV1 H a (!a) z = H (!a) (alphaChartSwap (Γ a y z))

end ProjectiveTwistorEinsteinGerms.Cards
