module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Lemma 7.2 (Block PB-2): ordinary object `Z(g_+)` from vanishing negative free records

Proves that the short alpha-leaf quotient of a marked Einstein germ with
`∀ r, germMinusRecord Λ g r = 0` carries a complete Definition 2.3 ordinary object structure
`IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ` with `β = 0` and physical scale `h`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Full Lemma 7.2 (Block PB-2): every marked Einstein germ `g` with vanishing negative free
records (`∀ r, germMinusRecord Λ g r = 0`) has a fixed-mark isometric marked normal Einstein
representative `(h, E)` whose separated short alpha-leaf quotient is an ordinary object of `𝔚_Λ`
with `β = 0` and physical scale `h`. -/
def T_7_2_alpha_quotient_ordinary : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germMinusRecord Λ g r = 0) →
    ∃ (h : MetricField) (ρ R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
      (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor Λ h E x A B C D = 0) ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O φ ℓ lam aK τ h

end ProjectiveTwistorEinsteinGerms.Cards
