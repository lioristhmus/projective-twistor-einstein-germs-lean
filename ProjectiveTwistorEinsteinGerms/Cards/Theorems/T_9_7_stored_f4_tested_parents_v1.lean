module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- The five F.4 edge tests have fixed common parents for their actual
phase maps, including the reverse test into the prescribed opposite
window. Every parent retains its double, triple or quadruple sky core. -/
def T_9_7_stored_f4_tested_parents_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    let C₂ := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
    let C₃ := fun i j l : K5Chart => C₂ i j ∩ C₂ i l
    let C₄ := fun i j l m : K5Chart => C₂ i j ∩ (C₂ i l ∩ C₂ i m)
    ∀ (U : K5Chart → Set P9Pt) (Q : K5Chart → K5Chart → Set P9Pt),
      (∀ i, IsOpen (U i) ∧ C₂ i i ⊆ U i) →
      (∀ i j, IsOpen (Q i j) ∧ C₂ i j ⊆ Q i j) →
      ∃ (Ω : Set (GenerationParam k)) (O_par O : K5Chart → K5Chart → Set P9Pt)
        (O3_par O3 : K5Chart → K5Chart → K5Chart → Set P9Pt)
        (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set P9Pt),
        IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
        let Edge := fun i j X Y =>
          (∀ p ∈ Ω, EqOn (A i j p 0) (A₀ i j) (tube X)) ∧
          ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ q ∈ tube X,
            f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q j i)
        (∀ i j, IsOpen (O_par i j) ∧ C₂ i j ⊆ O_par i j ∧
          O_par i j ⊆ U i ∧ O_par i j ⊆ Q i j ∧ Edge i j (O_par i j) (U j)) ∧
        (∀ i j, IsOpen (O i j) ∧ C₂ i j ⊆ O i j ∧ O i j ⊆ O_par i j ∧
          Edge i j (O i j) (O_par j i)) ∧
        (∀ i j l, IsOpen (O3_par i j l) ∧ C₃ i j l ⊆ O3_par i j l ∧
          O3_par i j l ⊆ O_par i j ∧ O3_par i j l ⊆ O_par i l ∧
          Edge i j (O3_par i j l) (O j l)) ∧
        (∀ i j l, IsOpen (O3 i j l) ∧ C₃ i j l ⊆ O3 i j l ∧
          O3 i j l ⊆ O3_par i j l ∧ O3 i j l ⊆ O i j ∧ O3 i j l ⊆ O i l ∧
          Edge i j (O3 i j l) (O3_par j l i)) ∧
        ∀ i j l m, IsOpen (O4 i j l m) ∧ C₄ i j l m ⊆ O4 i j l m ∧
          O4 i j l m ⊆ O3 i j l ∧ O4 i j l m ⊆ O3 i l m ∧ O4 i j l m ⊆ O3 i j m ∧
          Edge i j (O4 i j l m) (O3 j l m)

end ProjectiveTwistorEinsteinGerms.Cards

end
