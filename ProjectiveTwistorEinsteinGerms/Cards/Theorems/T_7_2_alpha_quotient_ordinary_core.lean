module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Core Lemma 7.2 (Block PB-2): ordinary object `Z(g_+)` from vanishing negative Weyl spinor

States the core version `T_7_2_alpha_quotient_ordinary_core` directly from a marked normal Einstein
metric `h` on `B_ρ` with radial frame `E` and `negativeWeylSpinor = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Core version of Lemma 7.2 (Block PB-2): from a marked normal Einstein metric `h` on `B_ρ`
with radial frame `E` and `negativeWeylSpinor = 0`, produces the separated short alpha-leaf
quotient equipped with a full Definition 2.3 ordinary object structure (`β = 0`, physical scale `h`,
and numerical label `Λ`). -/
def T_7_2_alpha_quotient_ordinary_core : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C D = 0) →
    ∃ (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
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
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O φ ℓ lam aK τ h

end ProjectiveTwistorEinsteinGerms.Cards
