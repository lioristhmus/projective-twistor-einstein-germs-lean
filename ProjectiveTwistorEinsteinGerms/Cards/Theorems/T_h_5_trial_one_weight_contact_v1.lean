module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set

/-- Vary the actual contact trial of the same execution in one Appendix C weight.
The parameter is a single complex number, independent of the original input family. -/
def T_h_5_trial_one_weight_contact_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k},
    IsP59RepairPresentation P →
    HasSec5ExecutionTranscript P a E →
    p ∈ a.base →
    HasNonCircularSec5TrialStageAt P a E N p →
    ∀ (δcap rcap : ℝ), 0 < δcap → 1 < rcap →
    let C := E.trial N p
    let prev := E.stage N p
    ∃ δ r : ℝ, 0 < δ ∧ 1 < r ∧ r < 3 ∧ δ ≤ δcap ∧ r ≤ rcap ∧
      (∀ i, k5Tube δ r ⊆ prev.chart i ∧ k5Tube δ r ⊆ C.chart i) ∧
      (∀ i j, sec5TubeOverlap δ r i j ⊆ prev.overlap i j ∧
        sec5TubeOverlap δ r i j ⊆ C.overlap i j) ∧
      ∀ (m : ℕ) (v : D5C (m+2)),
        let H := fun t : ℂ => P.liftCorrection (m+2) (t • v)
        let Cvar := fun t : ℂ => addOpticalContactClass N P C (H t) δ r
        (∀ t : ℂ, OpticalContactUpdateLawsIndependent N P C (Cvar t) (H t) ∧
          (∀ i j, H t i j ∈ k5CubicGauge ((Cvar t).overlap j i)) ∧
          ∀ i j, P.independent i j → ∀ z ∈ (Cvar t).overlap j i,
            ∀ n ≤ N, (Cvar t).logCoeff i j n z = prev.logCoeff i j n z) ∧
        (∀ i j z, (Cvar 0).point i j z = C.point i j z) ∧
        (Cvar 0).logCoeff = C.logCoeff ∧
        IsFamilyUniformContactData P (Set.univ : Set (GenerationParam 1)) δ r
          (fun u => Cvar (u 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
