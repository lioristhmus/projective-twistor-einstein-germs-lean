module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The actual conic phase maps preserve the stored contact cocycle,
with the reciprocal contact multiplier transporting the cone scale. -/
def T_9_7_stored_phase_cocycle_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, ∀ t ∈ Metric.closedBall (0 : ℂ) B.Tc,
    let S := B.ray p t
    let J := fun i j : K5Chart => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S.2.1 i j}
    let A := fun i j : K5Chart =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    (∀ i q, q ∈ f1ConicSector → f1PhaseToContact q ∈ B.D.chart i → A i i q = q) ∧
    (∀ i j q, q ∈ J i j →
      A i j q ∈ J j i ∧ A j i (A i j q) = q ∧
      f1PhaseToContact (A i j q) = storedPoint (B.Y p t) i j (f1PhaseToContact q)) ∧
    ∀ i j l q, q ∈ J i j → A i j q ∈ J j l →
      q ∈ J i l ∧ A j l (A i j q) = A i l q

end ProjectiveTwistorEinsteinGerms.Cards

end
