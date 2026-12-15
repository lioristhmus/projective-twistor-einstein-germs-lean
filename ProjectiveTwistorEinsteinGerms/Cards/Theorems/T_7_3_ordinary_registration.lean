module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_5_filtration_families

/-!
# Proposition 7.3 (§7.2, manuscript L1408–1470): Ordinary Registration Rule `Γ : 𝒜_Λ → 𝔚_Λ`

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) for Proposition 7.3 over any
cosmological constant `Λ : ℂ` (including `Λ = 0`) and arbitrary Weyl type:

1. **Original-input equivalence characterization**: two valid original inputs `a₁, a₂`
   (`IsOriginalInput`) satisfy `OriginalInputEquiv a₁ a₂` iff their flat-contour free
   curvature records agree in every order (`generationPlus` and `generationMinus`).
2. **Actual registration `Γ(a) := ordinaryRegister Λ a ∈ 𝔚_Λ`**: for every `Λ : ℂ` and
   `IsOriginalInput a`, `Γ(a)` is an actual registered normalized two-chart short alpha-leaf
   quotient `(Z(g_+), K_Z(ψ))` (`IsOrdinaryRegisteredObj Λ a (Γ a)` and `IsOrdinaryTuple Λ (Γ a)`)
   carrying the exact decoded records `(U⁺(a), U⁻(a))` and satisfying the first counit
   `d_rec(Γ(a)) = a` (`OriginalInputEquiv` in both directions).
3. **Class well-definedness (`OriginalInputEquiv`-invariance)**: equivalent original inputs
   `OriginalInputEquiv a₁ a₂` map to fixed-mark comparable ordinary objects
   `OrdinaryTupleComparable (Γ a₁) (Γ a₂)` (both directions).
4. **Right-inverse, compact `K_Z` norm bound, and §E.5 finite-jet filtration compatibility**:
   for every registered witness `(h, ρ, E_q, R₀, r, ε, H_q, Γ_q, ψ)` with `β = K_Z(ψ)`,
   `P_Z(β false true) = ψ` on `ball 0 ε`, every compact `K ⊆ O false true` enjoys a uniform
   derivative-linear `K_Z` bound, and spatial vanishing order `n` of `ψ` implies line-normal
   vanishing order `n` of `β false true` along `ℓ_0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped Topology

/-- Proposition 7.3 (§7.2): the registration rule `Γ : 𝒜_Λ → 𝔚_Λ` (`ordinaryRegister`) is a
well-defined map from `OriginalInputEquiv`-classes of `IsOriginalInput` to `OrdinaryTupleComparable`-classes
of `IsOrdinaryTuple Λ` (for arbitrary `Λ : ℂ`, including `Λ = 0`), satisfying the first counit
`d_rec ∘ Γ = 1`, exact right-inverse `P_Z ∘ K_Z = id`, uniform compact `K_Z` bounds, and §E.5
finite-jet filtration preservation. -/
def T_7_3_ordinary_registration : Prop :=
  -- (1) Characterization of `OriginalInputEquiv` via exact free curvature records
  (∀ (a₁ a₂ : OriginalInputRep), IsOriginalInput a₁ → IsOriginalInput a₂ →
    (OriginalInputEquiv a₁ a₂ ↔
      residueFlatRecordPlus (residueFlatContourPlus a₁.1.2.2) =
        residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2) ∧
      residueFlatRecordMinus (residueFlatContourMinus a₁.2.2.2) =
        residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2))) ∧
  -- (2) Actual registration `Γ(a) := ordinaryRegister Λ a ∈ 𝔚_Λ` and first counit `d_rec ∘ Γ = 1`
  (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
    let W := ordinaryRegister Λ a
    IsOrdinaryRegisteredObj Λ a W ∧
    IsOrdinaryTuple Λ W ∧
    IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2))
      (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2)) ∧
    ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
      residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) ∧
    ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
      residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) ∧
    IsOriginalInput (ordinaryTupleDecodeInput Λ W) ∧
    OriginalInputEquiv (ordinaryTupleDecodeInput Λ W) a ∧
    OriginalInputEquiv a (ordinaryTupleDecodeInput Λ W)) ∧
  -- (3) `OriginalInputEquiv`-invariance of `Γ` up to `OrdinaryTupleComparable`
  (∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
    IsOriginalInput a₁ → IsOriginalInput a₂ → OriginalInputEquiv a₁ a₂ →
    OrdinaryTupleComparable (ordinaryRegister Λ a₁) (ordinaryRegister Λ a₂) ∧
    OrdinaryTupleComparable (ordinaryRegister Λ a₂) (ordinaryRegister Λ a₁)) ∧
  -- (4) Right-inverse `P_Z(K_Z ψ) = ψ`, compact `K_Z` norm bound, and §E.5 filtration preservation
  (∀ (Λ : ℂ) (W : OrdinaryTuple Bool)
      (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
    IsNormalizedQuotientOrdinary Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q W.aK W.τ W.β W.κ →
    W.ℓ = e1QuotientSkyLine H_q →
    W.lam = e1TwoChartBundleTrans h E_q W.φ Γ_q →
    IsNegMasslessOn h E_q ρ ψ →
    (∀ i j, W.β i j = e1TwoChartCocycle h E_q W.φ Γ_q (e1PenroseInverse h E_q W.φ Γ_q ψ) i j) →
    (∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
      e1CurvedContour2Chart h E_q H_q Γ_q (W.β false true) x B = ψ x B) ∧
    (∀ K : Set (Fin 3 → ℂ), IsCompact K → K ⊆ W.O false true →
      ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
        ∀ (M₀ M₁ : ℝ), 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ x ∈ closedBall (0 : Point) r₁, ∀ B : Fin 4 → SpinIndex,
            ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
          ∀ z ∈ K, ‖W.β false true z‖ ≤ C * (M₀ + M₁)) ∧
    (∀ n : ℕ, e1FieldVanishes n ψ →
      e1LineNormalVanishesOn n {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} (W.β false true)))

end ProjectiveTwistorEinsteinGerms.Cards
