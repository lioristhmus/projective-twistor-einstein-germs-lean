module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Simultaneously restrict a finite family of actual stored edges so that
every image belongs to its prescribed fixed open target for the full
amplitude disk. Each restriction keeps its assigned compact overlap core
and uses the same flat phase at zero. -/
def T_9_7_stored_finite_edge_parent_shrinks_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    ∀ (η : Type) [Finite η] (i j : η → K5Chart) (C U V : η → Set P9Pt),
      (∀ e, IsCompact (C e) ∧ C e ⊆ {z | CompactModelSkyOverlap (i e) (j e) z} ∧
        IsOpen (U e) ∧ C e ⊆ U e ∧ IsOpen (V e) ∧ MapsTo (k5Transition (i e) (j e)) (C e) (V e)) →
      ∃ (Ω : Set (GenerationParam k)) (G : η → Set P9Pt),
        IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
        ∀ e, IsOpen (G e) ∧ C e ⊆ G e ∧ G e ⊆ U e ∧
          (∀ p ∈ Ω, EqOn (A (i e) (j e) p 0) (A₀ (i e) (j e)) (tube (G e))) ∧
          ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ q ∈ tube (G e),
            f1PhaseToContact q ∈ (B.ray p t).2.1 (i e) (j e) ∧
            A (i e) (j e) p t q ∈ tube (V e) ∧
            f1PhaseToContact (A (i e) (j e) p t q) =
              storedPoint (B.Y p t) (i e) (j e) (f1PhaseToContact q)

end ProjectiveTwistorEinsteinGerms.Cards

end
