module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Inside any prescribed intermediate target containing the compact overlap
core, one common parameter neighborhood and an open spatial shrink keep the
fractional forward/inverse path in that target. The path is formed from the
same stored phase on both arms and at time zero. -/
def T_9_7_stored_mixed_phase_parent_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    let C := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
    ∀ V : K5Chart → K5Chart → Set P9Pt,
      (∀ i j, IsOpen (V i j) ∧ C i j ⊆ V i j) →
      ∃ (Ω : Set (GenerationParam k)) (U : K5Chart → K5Chart → Set P9Pt),
        IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
        ∀ i j, IsOpen (U i j) ∧ C i j ⊆ U i j ∧ U i j ⊆ V i j ∧
          ∀ p ∈ Ω, ∀ s ∈ Metric.closedBall (0 : ℂ) Rs, ∀ ε ∈ Metric.closedBall (0 : ℂ) Re,
          ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ tube (U i j),
            let Φ := fun r => A j i p 0 (A i j p (r * ε) q)
            let Ψ := fun w => A j i p (s * ε) (A i j p 0 w)
            Ψ (Φ (((1 - σ : ℝ) : ℂ) * s)) ∈ tube (V i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
