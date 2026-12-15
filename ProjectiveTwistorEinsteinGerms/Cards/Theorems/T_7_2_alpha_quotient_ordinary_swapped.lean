module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_spin_swap
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_marking
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label

/-!
# Lemma 7.2, chirality-swapped version (Block PB-3b)

States the final sentence of Lemma 7.2 ("The statement with the spin factors interchanged also
holds"): if every positive free record of a marked Einstein germ `g` is zero, then its normal
representative `(h, E)` has identically zero positive Weyl spinor, and the beta-quotient
(realized as the alpha-quotient of the spin-factor swapped pair `(spinSwapMetric h, spinSwapFrame E)`)
carries a complete Definition 2.3 ordinary object structure with `β = 0` and physical scale
`spinSwapMetric h`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Block PB-3b (Lemma 7.2 with spin factors interchanged): if every positive free record of a
marked Einstein germ `g` vanishes, then it has a fixed-mark isometric marked normal Einstein
representative `(h, E)` with vanishing positive Weyl spinor whose spin-swapped short-leaf
quotient is an ordinary object of `𝔚_Λ` with `β = 0` and physical scale `spinSwapMetric h`. -/
def T_7_2_alpha_quotient_ordinary_swapped : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g → (∀ r, germPlusRecord Λ g r = 0) →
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
        positiveWeylSpinor Λ h E x A B C D = 0) ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient (spinSwapMetric h) (spinSwapFrame E) R₀ r U O φ Ψ H Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O φ ℓ lam aK τ (spinSwapMetric h)

end ProjectiveTwistorEinsteinGerms.Cards
