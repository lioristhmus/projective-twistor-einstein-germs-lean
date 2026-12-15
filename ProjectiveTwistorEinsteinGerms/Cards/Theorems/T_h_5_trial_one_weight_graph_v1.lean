module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set

/-- Recompute the finitely normalized incidence graphs of an actual trial and its one-weight
variations on one domain for the variation parameter, with the original density and the
normalized graph at variation zero. -/
def T_h_5_trial_one_weight_graph_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    {V : Set (GenerationParam k)} {δprev Rprev rPt rDir η : ℝ},
    IsP59RepairPresentation P → HasFixedRuleSec5Transcript P a E →
    IsFamilyUniformStageData P a V δprev Rprev rPt rDir η
      (fun q => (E.stage N q, E.readout N q)) →
    p ∈ V → HasNonCircularSec5TrialStageAt P a E N p →
    let old := E.trial N p
    let prev := E.stage N p
    ∀ (m : ℕ) (v : D5C (m+2)),
    let H := fun t : ℂ => P.liftCorrection (m+2) (t • v)
    let W := ball (0 : GenerationParam 1) 1
    ∃ (δ r δ' r' rb rd ω β R : ℝ)
      (G : GenerationParam 1 → K5Chart → MPt → K5Dir → JetAlgebra (N+1)),
      0 < δ ∧ 1 < r ∧ r < 3 ∧ 0 < δ' ∧ δ' ≤ δ ∧ 1 < r' ∧ r' ≤ r ∧
      0 < β ∧ β ≤ rb ∧ rb ≤ (E.trialReadout N p).pointRadius ∧ 1 < R ∧ R ≤ rd ∧ R ≤ (E.trialReadout N p).directionRadius ∧
      let S := fun u : GenerationParam 1 =>
        let B := addOpticalContactClass N P old (H (u 0)) δ r
        { B with
          chart := fun _ => k5Tube δ' r'
          overlap := supplementTubeOverlap δ' r'
          graph := G u }
      IsFamilyUniformGraphData P W δ' r' rb rd ω S ∧
      (∀ i j, supplementTubeOverlap δ' r' i j ⊆ old.overlap i j) ∧
      (∀ u ∈ W, ∀ x ∈ ball (0 : MPt) rb, ∀ i q, q ∈ ball (0 : K5Dir) rd →
        restriction N ((S u).graph i x q) = prev.graph i x q) ∧
      (∀ x ∈ ball (0 : MPt) β, ∀ i q, q ∈ ball (0 : K5Dir) R →
        (S 0).graph i x q = old.graph i x q) ∧
      ∀ u ∈ W,
        (∀ i j, H (u 0) i j ∈ k5CubicGauge ((S u).overlap j i)) ∧
        ∀ i j z, z ∈ (S u).overlap i j → ∀ d,
          (S u).point i j z d - old.point i j z d =
            -(p81ContactVector (H (u 0) i j) (k5Transition i j z) d) • highestGenerator N

end ProjectiveTwistorEinsteinGerms.Cards

end
