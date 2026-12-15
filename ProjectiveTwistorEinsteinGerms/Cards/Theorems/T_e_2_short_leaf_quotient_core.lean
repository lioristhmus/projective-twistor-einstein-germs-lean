module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient

/-!
# Core separated short alpha-leaf quotient (Appendix E.2 / E.6, Lemma E.2)

States the core version `T_e_2_short_leaf_quotient_core` directly from a marked normal Einstein
metric `h` with radial frame `E` and vanishing negative Weyl spinor `negativeWeylSpinor = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Core version of Lemma E.2: starting directly from a marked normal Einstein metric `h` on `B_ρ`
with radial orthonormal frame `E` and identically zero negative Weyl spinor, produces the separated
short alpha-leaf quotient `IsShortLeafQuotient`. -/
def T_e_2_short_leaf_quotient_core : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C D = 0) →
    ∃ (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)),
      0 < R₀ ∧ R₀ ≤ ρ ∧
      (∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
        (alphaFreeMinor E a p).det ≠ 0 ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E a A) p ∧
          alphaFree a (alphaFieldNorm h E a A p).1 = Pi.single A 1 ∧
          alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0) ∧
        (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E a A) p) ∧
        fderiv ℂ (alphaRelConn h E a 1) p (alphaFieldNorm h E a 0 p) =
          fderiv ℂ (alphaRelConn h E a 0) p (alphaFieldNorm h E a 1 p)) ∧
      IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ

end ProjectiveTwistorEinsteinGerms.Cards
