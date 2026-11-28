module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalGermUniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_original_input

/-!
# The free records of a marked metric germ and its original input (manuscript 255–264)

For a metric germ `g` in the marked coordinates and a numerical `Λ`, the free records
`U_r^± ∈ W_r^±` are read at the mark `0` from the ordered covariant derivatives
`∇^r R` (`riemannJet`), in the marked frame (`LinearEquiv.refl`), by
`sourceProjection`: the scalar part `(Λ/3)(η_ad η_bc - η_bd η_ac)` is removed at
order `0`, the Weyl spinors are read by `-1/4 ε^{A'B'} ε^{C'D'} C_{AA'BB'CC'DD'}`
(and the primed analogue), and both spin factors are symmetrized by averages.

The decoder `𝔈_Λ → 𝒜_Λ` sends `g` to the pair of encoders `F₂[U⁺]`, `F₋₆[U⁻]` of
Theorem 3.1, taken on a standard neighborhood `(δ, ρ)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The pair `(U_r⁺, U_r⁻)` of free records of `g` at the mark, at order `r`. -/
def germRecordPair (Λ : ℂ) (g : MetricField) (r : ℕ) :
    Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  FiniteCurvature.sourceProjection r Λ
    (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g) 0)

/-- The complete positive free record `r ↦ U_r⁺` of `g`. -/
def germPlusRecord (Λ : ℂ) (g : MetricField) (r : ℕ) : Spinor.FreePlus ℂ r :=
  (germRecordPair Λ g r).1

/-- The complete negative free record `r ↦ U_r⁻` of `g`. -/
def germMinusRecord (Λ : ℂ) (g : MetricField) (r : ℕ) : Spinor.FreeMinus ℂ r :=
  (germRecordPair Λ g r).2

/-- The original input of `g`: the encoders `F₂[U⁺]`, `F₋₆[U⁻]` of its free records,
as representatives on the standard neighborhood `(δ, ρ)`. -/
def germInput (Λ : ℂ) (g : MetricField) (δ ρ : ℝ) : OriginalInputRep :=
  ((δ, ρ, residueEncoderPlus (germPlusRecord Λ g)),
    (δ, ρ, residueEncoderMinus (germMinusRecord Λ g)))

end ProjectiveTwistorEinsteinGerms.Cards
