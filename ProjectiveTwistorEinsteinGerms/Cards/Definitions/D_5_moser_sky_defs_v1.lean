module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_sky_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

/-!
# Moser nine-direction trial metric and native sky quadratic definitions (Section 5, v1)

Pure definition card collecting the non-colliding metric-readout definitions from
`WholeSkyMetricFromSpatialRows` (`TrialMetricFromNineGraphs.lean` and
`ActualSkyLabelsFromNativeQuadrics.lean`), reusing all registered symbols from
`D_5_2_nine_direction_grid`, `D_6_3_launch_comparison_defs_v1`, and `D_5_trial_sky_label`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

def trialMetricSpinIndex (i : Index) : Fin 4 := ![![0, 2], ![1, 3]] i.1 i.2

/-- Unpack the symmetric inverse conformal tensor in the marked spin order. -/
def trialUnpack (u : Fin 10 → ℂ) : Matrix Index Index ℂ :=
  let m : Fin 4 → Fin 4 → ℂ :=
    ![![u 0, u 1, u 2, u 3], ![u 1, u 4, u 5, u 6], ![u 2, u 5, u 7, u 8], ![u 3, u 6, u 8, u 9]]
  fun i j => m (trialMetricSpinIndex i) (trialMetricSpinIndex j)

def trialNineDirectionSystem (f : ℂ → MPt → K5Dir → ℂ) (b : ℂ × MPt) :=
  nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (f b.1) b.2 j))

def trialNineDirectionCoefficients (f : ℂ → MPt → K5Dir → ℂ) (b : ℂ × MPt) :=
  ((trialNineDirectionSystem f b)⁻¹).mulVec nineTraceRhs

/-- Computes the covariant metric solely from the nine sampled spatial
differentials. No metric or solution of a null equation is an input. -/
def trialMetricOfGraph (f : ℂ → MPt → K5Dir → ℂ) (e : ℂ) : MetricField :=
  fun x => (trialUnpack (trialNineDirectionCoefficients f (e, x)))⁻¹

/-- Truncate the actual covector's quadratic energy in each native sky chart.
The same inverse metric is used at every angle and in all four charts. -/
def nativeSkyQuadratic (N : ℕ) (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ)
    (G : ℂ → Point → Matrix Index Index ℂ) (x : Point) (σ : P1P1Chart) (p : ℂ × ℂ) : JetAlgebra N :=
  jetTrunc N (fun e => trialSkyEnergy (fun q => F σ (e, q)) (G e x) (x, ![p.1, p.2]))

end ProjectiveTwistorEinsteinGerms.Cards
