module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

/-- The actual Moser source vanishes to first order at every point of each
compact central sky chart. The derivative includes the angular directions. -/
def T_6_3_actual_hilbert_gap_first_jet_on_compact_sky : Prop :=
  ∀ {P : GenerationPresentation}, (IsGenerationPresentation P) → ∀ {Λ : ℂ}, ∀ {g : MetricField}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {F : Point → Matrix Index Index ℂ}, (IsMarkedNormalEinsteinOn Λ g ρ) → (0 < R) → (IsRadialFrameOn g R F) → ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → actualHilbertGap P g F i z = 0 ∧
      HasFDerivAt (actualHilbertGap P g F i) (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z

end ProjectiveTwistorEinsteinGerms.Cards
