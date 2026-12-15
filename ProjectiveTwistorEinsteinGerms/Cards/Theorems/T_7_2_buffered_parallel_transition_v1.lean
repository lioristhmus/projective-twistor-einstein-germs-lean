module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_2_buffered_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- On the prescribed buffered restriction of an initialized graph, identify the
line factor of Lemma 7.2 with the E.1 factor on the entire smaller free-coordinate
parent. Both orientations of the transition and every induced cocycle use the
same restricted domains. -/
def T_7_2_buffered_parallel_transition_v1 : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
    (R₀ r M ε : ℝ) (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (_aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E_q →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E_q x A B C D = 0) →
    0 < R₀ → R₀ ≤ ρ →
    HasFlatCommutingAlpha h E_q R₀ →
    IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q →
    (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U_q a)) →
    (∀ a, ∀ z ∈ U_q a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) →
    IsHoloLineBundle U_q O_q φ_q lam_q →
    (∀ a, ∀ z ∈ O_q a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ_q a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam_q a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ_q a lam₀ z).1) (φ_q a (!a) z) /
          (tFactor a lam₀ z * (Γ_q a lam₀ z).2)) →
    (∀ a, ∀ z ∈ U_q a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E_q a (Γ_q a lam₀ z) W =
        τ_q a z (fderiv ℂ (H_q a) (Γ_q a lam₀ z) W)) →
    U_q = e2BufferedUV1 r M Γ_q →
    (∀ a y z, Γ_q a y z = Ψ_q a y (alphaSection a z)) →
    let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
      {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
      {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
    IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q →
      (∀ a, ∀ z ∈ U' a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
        tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z) ∧
      (∀ a b, ∀ z ∈ O' a b, lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z) ∧
      (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
        (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
            e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
              lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z)))

end ProjectiveTwistorEinsteinGerms.Cards
