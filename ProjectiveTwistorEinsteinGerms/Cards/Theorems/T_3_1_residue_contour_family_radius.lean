module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A common radius for the flat contour fields of bounded holomorphic families. (1) For a
bounded holomorphic family `F_t` (`t ∈ T`, `T ⊆ ℂ^k` open) of representatives on one standard
neighborhood `(δ, ρ)`, there is a holomorphic family of positive lists `U_t` with one factorial
bound such that, for every `t ∈ T`, every component of `C⁺[F_t]` is `n` times complex
differentiable on the ball `‖x‖ < δ/2` (the same ball for all `t`), and the positive free record
of `C⁺[F_t]` of order `r` is `U_t r`; likewise a negative family `U_t` for `C⁻[F_t]`.
(2) For a holomorphic positive family `U_t` and a holomorphic negative family `V_t` on the same
`T`, there is one `ε > 0`, independent of `t`, such that for every `t ∈ T` the fields
`C⁺[F₂[U_t]]` and `C⁻[F₋₆[V_t]]` are `n` times complex differentiable on `‖x‖ < ε` and their free
records are `U_t r` and `V_t r`. -/
def T_3_1_residue_contour_family_radius : Prop :=
  (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ),
      IsCechBoundedFamily k T δ ρ F →
      (∃ U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r, IsResidueHoloPlusFamily k T U ∧
        ∀ t ∈ T,
          (∀ (A : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourPlus (F t) x A)
              (Metric.ball (0 : ResidueFlatPoint) (δ / 2))) ∧
          ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus (F t)) r = U t r) ∧
      (∃ U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r, IsResidueHoloMinusFamily k T U ∧
        ∀ t ∈ T,
          (∀ (B : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourMinus (F t) x B)
              (Metric.ball (0 : ResidueFlatPoint) (δ / 2))) ∧
          ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus (F t)) r = U t r)) ∧
  (∀ (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r)
      (V : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r),
      IsResidueHoloPlusFamily k T U → IsResidueHoloMinusFamily k T V →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T,
        ((∀ (A : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourPlus (residueEncoderPlus (U t)) x A)
              (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
          ∀ r : ℕ, residueFlatRecordPlus
            (residueFlatContourPlus (residueEncoderPlus (U t))) r = U t r) ∧
        ((∀ (B : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourMinus (residueEncoderMinus (V t)) x B)
              (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
          ∀ r : ℕ, residueFlatRecordMinus
            (residueFlatContourMinus (residueEncoderMinus (V t))) r = V t r))

end ProjectiveTwistorEinsteinGerms.Cards
