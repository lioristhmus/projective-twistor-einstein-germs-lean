module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- The fixed open overlap for the actual disk family also carries the same
flat reference phase throughout a parameter neighborhood. -/
def T_9_7_stored_uniform_zero_phase_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ p₀ ∈ B.nearby, ∀ R : ℝ, 1 < R → R < B.Tc →
    ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
    ∃ (Ω : Set (GenerationParam k)) (r : ℝ),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B.nearby ∧ 0 < r ∧
      let U := ball z r
      U ⊆ k5Overlap i j ∧
      (∀ p ∈ Ω, ∀ ε ∈ closedBall (0 : ℂ) R, U ⊆ (B.ray p ε).2.1 i j) ∧
      ∀ p ∈ Ω,
        Set.EqOn (storedPoint (B.Y p 0) i j) (k5Transition i j) U ∧
        Set.EqOn (fun y => B.Y p 0 (.multiplier i j false) y) (k5Multiplier i j) U ∧
        Set.EqOn (f1ContactSymplect (storedPoint (B.Y p 0) i j) (B.Y p 0 (.multiplier i j false)))
          (f1ContactSymplect (k5Transition i j) (k5Multiplier i j))
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}

end ProjectiveTwistorEinsteinGerms.Cards

end
