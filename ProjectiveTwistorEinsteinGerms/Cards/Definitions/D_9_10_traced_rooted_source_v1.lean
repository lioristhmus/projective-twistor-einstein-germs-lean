module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- An actual clock, using the same normalized stored tuple, ray and Cartan flow on
the full analytic neighbourhood and closed amplitude disk. -/
def HasTracedSourceClock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  ∃ (ρX ρ : ℝ) (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ),
        ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
          let Y := B.Y p ε
          let S := B.ray p ε
          let S₀ := W.ray p ε
          S = normalizedTractorCompletion Y S₀ S ∧
          B.comparison p ε = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 ∧
          HasAN49ClockReadout P.physicalChart (W.frame p ε) (W.geodesic p ε)
            Y S W.timeRadius ρX ρ (cu p ε)

/-- The choice of the analytic normalization has to retain its clock before
the overlap request. Thus the old-unit calculation and the new family
calculation access one normalization, with no assumption about the
coincidence of independent choices. -/
abbrev TracedRootedClockSkyFiniteSpec {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (run : Sec5ExecutionTranscript k × FiniteGenerationNormalization k) : Prop :=
  let E := run.1
  let F := run.2
  HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
  HasFixedRuleSec5Transcript P a E ∧ HasNonCircularSec5TrialStages P a E ∧
  HasFiniteSixComponentSectionProlongation P a E F ∧ IsFullFiniteSourceNormalizationV2 P a E F ∧
  (∀ p ∈ F.nearby, ∀ N : ℕ,
    HasH5ExecutedClockPreservationAt P a E N p ∧ HasH5ActualOneWeightResponseAt P E N p) ∧
  ∀ req : SameSourceAnalyticRequest P a, ∃ Bn, HasTracedSourceClock P req.W Bn ∧ SameRootedClockSkyAnalyticSpec F req Bn

abbrev TracedRootedClockSkySource (P : GenerationPresentation) : Prop :=
  ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a → ∃ run, TracedRootedClockSkyFiniteSpec P a run

def tracedRootedSourceRun {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :=
  (src a ha).choose

theorem tracedRootedSourceRunSpecWithClock {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
    TracedRootedClockSkyFiniteSpec P a (tracedRootedSourceRun src a ha) :=
  (src a ha).choose_spec

theorem tracedRootedSourceRunSpec {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
    SameRootedClockSkyFiniteSpec P a (tracedRootedSourceRun src a ha) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h⟩ := tracedRootedSourceRunSpecWithClock src a ha
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun req => ?_⟩
  obtain ⟨B, _, hB⟩ := h req
  exact ⟨B,hB⟩

def tracedRootedSourceNormalization {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) :=
  ((tracedRootedSourceRunSpecWithClock src a ha).2.2.2.2.2.2 req).choose

theorem tracedRootedSourceNormalizationSpec {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) :
    SameRootedClockSkyAnalyticSpec (tracedRootedSourceRun src a ha).2 req (tracedRootedSourceNormalization src a ha req) :=
  ((tracedRootedSourceRunSpecWithClock src a ha).2.2.2.2.2.2 req).choose_spec.2

theorem tracedRootedSourceClock {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) :
    HasTracedSourceClock P req.W (tracedRootedSourceNormalization src a ha req) :=
  ((tracedRootedSourceRunSpecWithClock src a ha).2.2.2.2.2.2 req).choose_spec.1

theorem tracedRootedSourceOverlapExists {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :
    ∃ overlaps, SameRootedClockSkyOverlapSpec req windows (tracedRootedSourceNormalization src a ha req) overlaps := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := tracedRootedSourceNormalizationSpec src a ha req
  exact h windows

def tracedRootedSourceOverlaps {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :=
  (tracedRootedSourceOverlapExists src a ha req windows).choose

theorem tracedRootedSourceOverlapSpec {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc) :
    SameRootedClockSkyOverlapSpec req windows (tracedRootedSourceNormalization src a ha req) (tracedRootedSourceOverlaps src a ha req windows) :=
  (tracedRootedSourceOverlapExists src a ha req windows).choose_spec

def tracedRootedSourceOperator {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (req : SameSourceAnalyticRequest P a) (windows : SameSourceOverlapRequest req.Tc)
    (p : GenerationParam k) (hp : p ∈ (tracedRootedSourceOverlaps src a ha req windows).Ω) :
    SameRootedGeneratedOperator :=
  let h := tracedRootedSourceOverlapSpec src a ha req windows
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp).choose

def tracedRootedSourceSelection {P : GenerationPresentation} (src : TracedRootedClockSkySource P) :
    SameRootedSourceSelection P where
  finite a ha := tracedRootedSourceRun src a ha
  analytic a ha req := tracedRootedSourceNormalization src a ha req
  domain a ha req windows := (tracedRootedSourceOverlaps src a ha req windows).Ω
  operator a ha req windows p hp := tracedRootedSourceOperator src a ha req windows p hp

end ProjectiveTwistorEinsteinGerms.Cards
end
