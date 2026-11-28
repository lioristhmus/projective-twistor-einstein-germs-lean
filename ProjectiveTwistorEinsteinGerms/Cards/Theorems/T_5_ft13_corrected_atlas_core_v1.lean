module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Guarded Optical Contact Atlas Core (`FT13CorrectedAtlasCore`)

Statement card bundling `fixedOpticalWeight_eq_guarded` and
`fixed_corrected_contact_atlas_guarded`: adding the convergent series of guarded Appendix C.1
lifts of `opticalTrialClass` yields a finite contact stage satisfying
`OpticalContactUpdateLawsIndependent` and all-pair cubic gauge membership.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped NNReal

def T_5_ft13_corrected_atlas_core_v1 : Prop :=
  (∀ {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation) (R : ℝ≥0)
    (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection →
    ∀ (δ r : ℝ), r ≤ R → ∀ (m : ℕ) (i j : K5Chart) {w : P9Pt},
    w ∈ sec5TubeOverlap δ r j i →
    fixedOpticalWeight n a p C P R m i j w =
      P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w) ∧
  (∀ {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation),
    IsGenerationPresentation P →
    ∀ (R : ℝ≥0) (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection →
    ∀ (δ r M B : ℝ), 0 < δ → 1 < r → r ≤ R → 0 ≤ B →
    IsFiniteContactStage C →
    (∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j) →
    (∀ i j w, w ∈ sec5TubeOverlap δ r i j →
      stagePointJetBody (n + 1) (C.point i j w) = k5Transition i j w) →
    (∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z) →
    (∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) →
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    (∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M * B ^ m) →
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      let D := addOpticalContactClass n P C H e r
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w)
          (D.logCoeff i j (n + 1) w - C.logCoeff i j (n + 1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n + 1) (D.point i j z d - C.point i j z d) (n + 1)))

end ProjectiveTwistorEinsteinGerms.Cards
