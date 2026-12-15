module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

/-!
# Bridge from W1 `IsShortLeafQuotient` + `T_7_2_alpha_form_descent` to W3a `IsE2ShortLeafData` + `T_e_1_penrose_inverse`

Given a marked normal Einstein background `(Λ, h, ρ, E_q)` with `negativeWeylSpinor = 0`, a
separated short alpha-leaf quotient `IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q`
on a flat commuting parent (`0 < R₀ ≤ ρ`, `HasFlatCommutingAlpha h E_q R₀`), and descended data
`(tFactor, lam_q, aK_q, τ_q)` from `T_7_2_alpha_form_descent`:

1. Constructs a shrunk open sub-atlas `(U', O', φ_q)` (`U' a ⊆ U_q a`, `O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}`,
   containing an open neighborhood of the entire central line `ℓ_q 0`) and `0 < ε < r / 2` such
   that `IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q` holds;
2. Proves the exact parallel-frame identity `tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z`
   on `ball 0 (2 * r) ×ˢ U_q a` and the exact quotient line-bundle transition identity
   `lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z` on `O' a b`;
3. Proves `AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ)`, holomorphy and cocycle
   conditions for `e1TwoChartCocycle`, exact representation `β = e1TwoChartCocycle (β false true)`
   on `O'`, `OrdinaryClassEquiv` transfer from `(U', O', e1QuotientSkyLine H_q, e1TwoChartBundleTrans)`
   to `(U', O', ℓ_q, lam_q)` and `(U_q, O_q, ℓ_q, lam_q)`, and restriction `IsOrdinaryObject` /
   `OrdinaryComparable` between `(U', O')` and `(U_q, O_q)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Bridge from W1 (`IsShortLeafQuotient` + `T_7_2_alpha_form_descent`) to W3a
(`IsE2ShortLeafData` + `e1ParallelFactor1` + `e1TwoChartBundleTrans` + `e1TwoChartCocycle`). -/
def T_7_2_short_leaf_e2_bridge : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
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
    ∃ (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ)) (ε : ℝ),
      -- (1) Shrunk open sub-atlas `(U', O')` satisfying `IsE2ShortLeafData`
      (∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a) ∧
      (∀ a b, O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}) ∧
      IsAtlasNbhd U_q O_q φ_q U' {q | ∃ a ζ, q = ℓ_q 0 a ζ} ∧
      IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q ∧
      -- (2) Exact identification of `tFactor = e1ParallelFactor1` and `lam_q = e1TwoChartBundleTrans`
      (∀ a, ∀ z ∈ U' a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) r,
        tFactor a lam₀ z = e1ParallelFactor1 h E_q Γ_q a lam₀ z) ∧
      (∀ a b, ∀ z ∈ O' a b, lam_q a b z = e1TwoChartBundleTrans h E_q φ_q Γ_q a b z) ∧
      -- (3) Exact central sky-line identification `ℓ_q 0 ≃ e1QuotientSkyLine H_q 0`
      (∀ a ζ, AtlasSame O' φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ) ∧
        AtlasSame O_q φ_q (ℓ_q 0 a ζ) (e1QuotientSkyLine H_q 0 a ζ)) ∧
      -- (4) Holomorphy and cocycle law for `e1TwoChartCocycle`, and representation of any cocycle on `O'`
      (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O' false true) →
        (∀ i j, DifferentiableOn ℂ (e1TwoChartCocycle h E_q φ_q Γ_q b i j) (O' i j)) ∧
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          e1TwoChartCocycle h E_q φ_q Γ_q b i l z =
            e1TwoChartCocycle h E_q φ_q Γ_q b i j z +
              lam_q i j z ^ 6 * e1TwoChartCocycle h E_q φ_q Γ_q b j l (φ_q i j z))) ∧
      (∀ β : Bool → Bool → (Fin 3 → ℂ) → ℂ,
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          β i l z = β i j z + lam_q i j z ^ 6 * β j l (φ_q i j z)) →
        ∀ i j, ∀ z ∈ O' i j, β i j z = e1TwoChartCocycle h E_q φ_q Γ_q (β false true) i j z) ∧
      -- (5) `OrdinaryClassEquiv` transfer from W3a (`e1QuotientSkyLine`, `e1TwoChartBundleTrans`) to `(U', O', e1QuotientSkyLine, lam_q)` and `(U_q, O_q, ℓ_q, lam_q)`
      (∀ β₁ β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ,
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          β₁ i l z = β₁ i j z + lam_q i j z ^ 6 * β₁ j l (φ_q i j z)) →
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          β₂ i l z = β₂ i j z + lam_q i j z ^ 6 * β₂ j l (φ_q i j z)) →
        OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) (e1TwoChartBundleTrans h E_q φ_q Γ_q)
          (e1TwoChartCocycle h E_q φ_q Γ_q (β₁ false true))
          (e1TwoChartCocycle h E_q φ_q Γ_q (β₂ false true)) →
        OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β₁ β₂ ∧
        OrdinaryClassEquiv U_q O_q φ_q ℓ_q lam_q β₁ β₂) ∧
      -- (6) Restriction of `IsOrdinaryObject Λ` from `(U_q, O_q, ℓ_q)` to `(U', O', e1QuotientSkyLine H_q)`
      -- with any cocycle `β'`, and `OrdinaryComparable` from `OrdinaryClassEquiv`
      (∀ (κ_q : Bool → ℂ → Bool → ℂ) (β₀ β' : Bool → Bool → (Fin 3 → ℂ) → ℂ),
        IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q →
        IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h →
        (∀ i j, DifferentiableOn ℂ (β' i j) (O' i j)) →
        (∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
          β' i l z = β' i j z + lam_q i j z ^ 6 * β' j l (φ_q i j z)) →
        IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q ∧
        IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q h ∧
        (OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β' β₀ →
          OrdinaryComparable U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q
            U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q ∧
          OrdinaryComparable U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q
            U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q))

end ProjectiveTwistorEinsteinGerms.Cards
