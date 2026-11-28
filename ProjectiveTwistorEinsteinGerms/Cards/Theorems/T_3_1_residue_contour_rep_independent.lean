module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The flat contour fields do not depend on the representative of the class. Positive side
(weight `2`): if `F₁` is a representative on `(δ₁, ρ₁)`, `F₂` on `(δ₂, ρ₂)`, and they are
cohomologous in the direct limit, then there is `ε > 0` such that `C⁺[F₁]_A(x) = C⁺[F₂]_A(x)` for
all `‖x‖ < ε` and all `A` (equality of field germs), hence the positive free records at the origin
agree in every order `r`. Moreover, for every list `U` with the factorial bound and every
representative `F` on `(δ, ρ)` cohomologous to the encoder `F₂[U]` (given on any `(δ', ρ')`), there
is `ε > 0` with `C⁺[F] = C⁺[F₂[U]]` on `‖x‖ < ε`, and the positive free record of `C⁺[F]` of order
`r` is `U_r` for every `r`. The negative side (weight `-6`, `C⁻`, `F₋₆[U]`) is the same. -/
def T_3_1_residue_contour_rep_independent : Prop :=
  ((∀ (δ₁ ρ₁ : ℝ) (F₁ : CechPt → ℂ) (δ₂ ρ₂ : ℝ) (F₂ : CechPt → ℂ),
      IsCechRep δ₁ ρ₁ F₁ → IsCechRep δ₂ ρ₂ F₂ → CechCohomologous 2 δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ →
      ∃ ε : ℝ, 0 < ε ∧
        (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ A : Fin 4 → Fin 2,
          residueFlatContourPlus F₁ x A = residueFlatContourPlus F₂ x A) ∧
        ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus F₁) r =
          residueFlatRecordPlus (residueFlatContourPlus F₂) r) ∧
    ∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
      ∀ (δ ρ : ℝ) (F : CechPt → ℂ) (δ' ρ' : ℝ), IsCechRep δ ρ F →
        CechCohomologous 2 δ ρ F δ' ρ' (residueEncoderPlus U) →
        ∃ ε : ℝ, 0 < ε ∧
          (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ A : Fin 4 → Fin 2,
            residueFlatContourPlus F x A = residueFlatContourPlus (residueEncoderPlus U) x A) ∧
          ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus F) r = U r) ∧
  ((∀ (δ₁ ρ₁ : ℝ) (F₁ : CechPt → ℂ) (δ₂ ρ₂ : ℝ) (F₂ : CechPt → ℂ),
      IsCechRep δ₁ ρ₁ F₁ → IsCechRep δ₂ ρ₂ F₂ → CechCohomologous (-6) δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ →
      ∃ ε : ℝ, 0 < ε ∧
        (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ B : Fin 4 → Fin 2,
          residueFlatContourMinus F₁ x B = residueFlatContourMinus F₂ x B) ∧
        ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus F₁) r =
          residueFlatRecordMinus (residueFlatContourMinus F₂) r) ∧
    ∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
      ∀ (δ ρ : ℝ) (F : CechPt → ℂ) (δ' ρ' : ℝ), IsCechRep δ ρ F →
        CechCohomologous (-6) δ ρ F δ' ρ' (residueEncoderMinus U) →
        ∃ ε : ℝ, 0 < ε ∧
          (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ B : Fin 4 → Fin 2,
            residueFlatContourMinus F x B = residueFlatContourMinus (residueEncoderMinus U) x B) ∧
          ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus F) r = U r)

end ProjectiveTwistorEinsteinGerms.Cards
