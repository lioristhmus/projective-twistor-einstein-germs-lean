module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_series
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMetricTaylorCurvature
public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateRicci

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator MvPowerSeries Filter
open scoped BigOperators Topology

/-- `f` is analytic at the origin and `s` is its spatial Taylor series. -/
def MarkedTrial.Represents (f : Point → ℂ) (s : SSeries) : Prop := ∃ hf : AnalyticAt ℂ f 0, taylor f hf = s

/-- Ricci tensor of an actual coordinate metric field, with its ordinary inverse. -/
def MarkedTrial.nativeRic (g : CoordinateFields.MetricField) (a b : Index) (x : Point) : ℂ :=
  WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x a b

/-- Same contractions and divisions as generationTraceFreeSchouten. -/
def MarkedTrial.nativeP (g : CoordinateFields.MetricField) (a b : Index) (x : Point) : ℂ :=
  (nativeRic g a b x - ((∑ i, ∑ j, (g x)⁻¹ i j * nativeRic g i j x)/4) * g x a b)/2

end

section
open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator Amplitude MvPowerSeries Filter
open scoped BigOperators Topology

/-- Metric families in amplitude and spatial point. -/
abbrev MarkedTrial.MetricFamily := ℂ × Point → Matrix Index Index ℂ
abbrev MarkedTrial.JointMetric (M : MetricFamily) := ∀ i j, Joint (fun p => M p i j)

/-- The trace-free Schouten rows of the actual slice metric at each amplitude. -/
def MarkedTrial.actualP (M : MetricFamily) (a b : Index) : Family :=
  fun p => nativeP (fun x => M (p.1,x)) a b p.2

def MarkedTrial.SliceData (G I : AMatrix) (F : Index → Index → Family) (e : ℂ) : Prop :=
  IsUnit ((atAmplitude e).mapMatrix G).det ∧
    (atAmplitude e).mapMatrix I = ((atAmplitude e).mapMatrix G)⁻¹ ∧
    ∀ a b, Represents (fun x => F a b (e,x)) (atAmplitude e (familyP G I a b))

def MarkedTrial.SliceRegular (M : MetricFamily) (e : ℂ) : Prop :=
  (∀ i j, AnalyticAt ℂ (fun x : Point => M (e,x) i j) 0) ∧ (M (e,0)).det ≠ 0 ∧
    ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, M (e,x) i j = M (e,x) j i

end

end ProjectiveTwistorEinsteinGerms.Cards
