module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- Restrict a complete ordinary object and its actual physical scale to the
specified E.2 subatlas and use the E.1 transition there. The new cocycle may be any
analytic cocycle on this very subatlas, without extension to the larger charts. -/
def T_7_2_inner_ordinary_restriction_v1 : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (κ_q : Bool → ℂ → Bool → ℂ) (β₀ β' : Bool → Bool → (Fin 3 → ℂ) → ℂ),
    IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q →
    IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q →
    IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h →
    let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
      {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
      {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
    IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q →
    (∀ a b, ∀ z ∈ O' a b, lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z) →
    (∀ i j, DifferentiableOn ℂ (β' i j) (O' i j)) →
    (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β' i l z = β' i j z + lam_q i j z ^ 6 * β' j l (φ_q i j z)) →
    IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β' κ_q ∧
    IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h

end ProjectiveTwistorEinsteinGerms.Cards
