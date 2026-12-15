module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_d9_executed_finite_trial_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- Apply the D.9 readout to the actual recomputed one-weight trial and compare on a common
retained Čech cover. The record and the optical class are read from the two raw metrics. -/
def T_h_5_trial_one_weight_d9_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    {V : Set (GenerationParam k)} {δprev Rprev rPt rDir η : ℝ},
    IsP59RepairPresentation P → HasFixedRuleSec5Transcript P a E →
    IsFamilyUniformStageData P a V δprev Rprev rPt rDir η
      (fun q => (E.stage N q,E.readout N q)) →
    p ∈ V → HasNonCircularSec5TrialStageAt P a E N p →
    ∀ (m : ℕ) (v : D5C (m+2)), d5Record (m+2) v = 0 →
    let C := E.trial N p
    let T₀ := E.trialReadout N p
    let g₀ := T₀.lift.rawMetric
    let A₀ : d5SymTF m := ft3TrialSchoutenOf N g₀ (m+2)
    let W := ball (0 : GenerationParam 1) 1
    ∃ (δ r δ' r' rb rd ρ R : ℝ) (d : ℂ → MPt → ℂ)
      (G : GenerationParam 1 → K5Chart → MPt → K5Dir → JetAlgebra (N+1)),
      1 < R ∧
      let S := fun u : GenerationParam 1 =>
        let B := addOpticalContactClass N P C (P.liftCorrection (m+2) ((u 0) • v)) δ r
        { B with
          chart := fun _ => k5Tube δ' r'
          overlap := supplementTubeOverlap δ' r'
          graph := G u }
      let r₀ := h5D9Cochain C T₀ R (m+2)
      IsFamilyUniformGraphData P W δ' r' rb rd ρ S ∧
      ∃ (hr₀ : WKernelZ1 R (m+2) r₀)
        (I : WWeightedH1 R (m+2) ≃ₗ[ℂ] D5Q (m+2)),
        let c₀ : D5Q (m+2) := I (Submodule.Quotient.mk (⟨r₀,hr₀⟩ : wKernelCocycles R (m+2)))
        c₀ = Submodule.Quotient.mk A₀ ∧
        c₀ = (E.stage (N+1) p).opticalClass (m+2) ∧
        (∀ (r : wKernelCocycles R (m+2)) (A : d5SymTF m) (u : WChart0),
          WConnects R (m+2) r A.1 u → I (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
        ∀ u ∈ W, ∃ T : SourceStageReadout,
          HasSec5StageTrialTheorem55Hyp P (S u) T rb rd ρ R d ∧
          let g := T.lift.rawMetric
          let A : d5SymTF m := ft3TrialSchoutenOf N g (m+2)
          let r₁ := h5D9Cochain (S u) T R (m+2)
          (∀ s t : P1P1Chart, ∀ z ∈ p1p1Overlap R s t,
            r₁ s t z - r₀ s t z = wDelta (wTrialPrimitive (A.1 - A₀.1)) s t z) ∧
          trialCoefficientRecord g (N+1) m = (E.stage (N+1) p).trialRecord (m+2) ∧
          ∃ hr₁ : WKernelZ1 R (m+2) r₁,
            let c₁ : D5Q (m+2) := I (Submodule.Quotient.mk (⟨r₁,hr₁⟩ : wKernelCocycles R (m+2)))
            c₁ = c₀ + (u 0) • d5Obstruction (m+2) v ∧
            ∀ Z : D5W (m+2),
              -d5L (m+2) c₁ + d5Iota (m+2) Z =
                (-d5L (m+2) c₀ + d5Iota (m+2) Z) - (u 0) • v

end ProjectiveTwistorEinsteinGerms.Cards

end
