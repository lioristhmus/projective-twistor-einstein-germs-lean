module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 3.1, exactness of the encoders (proof lines 306–323). For every factorially
bounded positive list `U`, the flat contour field `C⁺` of `F₂[U]` is, on a ball around
`x = 0` (radius chosen after `U`), infinitely complex differentiable in `x`, totally
symmetric, and satisfies the flat massless equation `ε^{AB} ∂_{AA'} C⁺_{BCDE} = 0`
(written `∂_{0A'} C⁺_{1CDE} = ∂_{1A'} C⁺_{0CDE}`); and for every `r` its free record of
order `r` is `U_r`. The same holds for negative lists, `F₋₆[U]`, `C⁻` and
`ε^{A'B'} ∂_{AA'} C⁻_{B'C'D'E'} = 0`. -/
def T_3_1_residue_flat_contour_records : Prop :=
  (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (A : Fin 4 → Fin 2) (n : ℕ),
        ContDiffOn ℂ n (fun x => residueFlatContourPlus (residueEncoderPlus U) x A)
          (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
      (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε,
        ∀ (A : Fin 4 → Fin 2) (σ : Equiv.Perm (Fin 4)),
          residueFlatContourPlus (residueEncoderPlus U) x (A ∘ σ) =
            residueFlatContourPlus (residueEncoderPlus U) x A) ∧
      (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ (A' : Fin 2) (B : Fin 3 → Fin 2),
        fderiv ℂ (fun y => residueFlatContourPlus (residueEncoderPlus U) y
            (Matrix.vecCons 1 B)) x (residueFlatUnit 0 A') =
          fderiv ℂ (fun y => residueFlatContourPlus (residueEncoderPlus U) y
            (Matrix.vecCons 0 B)) x (residueFlatUnit 1 A')) ∧
      ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus (residueEncoderPlus U)) r = U r) ∧
  (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (B : Fin 4 → Fin 2) (n : ℕ),
        ContDiffOn ℂ n (fun x => residueFlatContourMinus (residueEncoderMinus U) x B)
          (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
      (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε,
        ∀ (B : Fin 4 → Fin 2) (σ : Equiv.Perm (Fin 4)),
          residueFlatContourMinus (residueEncoderMinus U) x (B ∘ σ) =
            residueFlatContourMinus (residueEncoderMinus U) x B) ∧
      (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ (A : Fin 2) (B : Fin 3 → Fin 2),
        fderiv ℂ (fun y => residueFlatContourMinus (residueEncoderMinus U) y
            (Matrix.vecCons 1 B)) x (residueFlatUnit A 0) =
          fderiv ℂ (fun y => residueFlatContourMinus (residueEncoderMinus U) y
            (Matrix.vecCons 0 B)) x (residueFlatUnit A 1)) ∧
      ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus (residueEncoderMinus U)) r = U r)

end ProjectiveTwistorEinsteinGerms.Cards
