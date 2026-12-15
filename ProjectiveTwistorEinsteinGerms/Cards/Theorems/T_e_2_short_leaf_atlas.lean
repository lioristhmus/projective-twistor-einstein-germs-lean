module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Separated short alpha-leaf holomorphic atlas (Block SQ, part 1)

Intermediate theorem card constructing the 2-chart holomorphic atlas `(U, O, φ)`, commuting flow `Ψ`,
hit maps `H`, and leaf graphs `Γ` on `B_r^{L2} × D_2` with whole short-leaf convexity/connectedness,
overlap surjectivity, closed-graph Hausdorffness, exact central differentials, and nonvanishing
fiber velocity. Consumed by `S_e_2_short_leaf_quotient_v1` to assemble `T_e_2_short_leaf_quotient`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- Part 1 of Lemma E.2: holomorphic 3D atlas, commuting leaf graphs, hit maps, whole-leaf
convexity, overlap surjectivity, and nonvanishing fiber velocity from `negativeWeylSpinor = 0`. -/
def T_e_2_short_leaf_atlas : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C D = 0) →
    ∃ (R₀ r rH : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
      0 < r ∧ 2 * r < rH ∧ rH ≤ R₀ ∧ R₀ ≤ ρ ∧
      -- Normalized fields on `B_{R₀} × D_4`
      (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E a p).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
          alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
          alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
        fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
          fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p)) ∧
      -- Holomorphic 3D atlas on `Bool` charts
      IsHoloAtlas 3 U O φ ∧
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
          ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ])

end ProjectiveTwistorEinsteinGerms.Cards
