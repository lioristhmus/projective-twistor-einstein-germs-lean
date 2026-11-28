module

public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedLorentzPrefix
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedRealMetricFrame
public import ProjectiveTwistorEinsteinGerms.Curvature.FrameContraction
public import ProjectiveTwistorEinsteinGerms.Analysis.NormalizedProfiles

/-!
# The actual normalized finite wave family in the selected real coordinates

Every chosen coherent direction uses the original moment profile and signed
amplitude division. The same metric/inverse/native tensor and solder are
jointly analytic on one actual open domain of the full real parameter space.
This wave family is not a nonlinear Einstein family.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedWaveFamily

open Module FixedTangent PlaneWaves LorentzWavePair SelectedCoherentBasis
open SelectedLorentzPrefix NormalizedProfiles FiniteMoments TimeGauge CoordinateCovariantJets
open scoped BigOperators

abbrev Modes (N : ℕ) := ComplexIndex N × Fin (N + 1)
abbrev Joint (N : ℕ) := Parameters N × Point

def amplitude (N : ℕ) (m : Modes N) : ℂ := sourceAmplitude N m.1.1 1 1 m.2
def frequency (N : ℕ) (m : Modes N) : ℝ := sourceFrequency N m.2
def null (N : ℕ) (m : Modes N) : Covector := nullCovector (point N m.1.1 m.1.2)
def polarization (N : ℕ) (m : Modes N) : Covector := gaugedPolarization (point N m.1.1 m.1.2)

def coefficientCLM (N : ℕ) : Parameters N →L[ℝ] (Modes N → ℂ) :=
  ContinuousLinearMap.pi (fun m =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (m.1, 0)) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (m.1, 1)))

theorem coefficient_eq_selected (N : ℕ) (c : Parameters N) (m : Modes N) :
    coefficientCLM N c m = SelectedRealParameters.coefficients N m.1.1
      (regroup N c m.1.1) m.1.2 := by
  rw [SelectedRealParameters.coefficients_apply]
  change (c (m.1, 0) : ℂ) + Complex.I * (c (m.1, 1) : ℂ) =
    (c (m.1, 0) : ℂ) + (c (m.1, 1) : ℂ) * Complex.I
  rw [mul_comm Complex.I]

theorem normalized_amplitude (N : ℕ) (c : Parameters N) (m : Modes N) :
    coefficientCLM N c m * amplitude N m = sourceAmplitude N m.1.1
      (SelectedRealParameters.coefficients N m.1.1 (regroup N c m.1.1) m.1.2) 1 m.2 := by
  rw [coefficient_eq_selected]
  unfold amplitude sourceAmplitude modeAmplitude
  ring

def lift (N : ℕ) (u : Joint N) : FiniteWaveFamily.Joint (Modes N ⊕ Modes N) :=
  (pairedParameters (coefficientCLM N u.1), u.2)

theorem analyticAt_lift (N : ℕ) (u : Joint N) : AnalyticAt ℝ (lift N) u := by
  have hc : AnalyticAt ℝ (fun z : Joint N => (coefficientCLM N z.1, z.2)) u :=
    (((coefficientCLM N).analyticAt u.1).comp analyticAt_fst).prod analyticAt_snd
  exact (analyticAt_pairedJoint (coefficientCLM N u.1, u.2)).comp
    (f := fun z : Joint N => (coefficientCLM N z.1, z.2)) hc

def metric (N : ℕ) (u : Joint N) : Matrix Index Index ℂ :=
  pairedMetric (amplitude N) (frequency N) (null N) (polarization N) (coefficientCLM N u.1) u.2

def inverse (N : ℕ) (u : Joint N) : Matrix Index Index ℂ :=
  pairedInverse (amplitude N) (frequency N) (null N) (polarization N) (coefficientCLM N u.1) u.2

def domain (N : ℕ) : Set (Joint N) :=
  {u | lift N u ∈ FiniteAnalyticFrame.domain (pairedParameters (amplitude N))
    (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))}

theorem isOpen_domain (N : ℕ) : IsOpen (domain N) :=
  (FiniteAnalyticFrame.isOpen_domain _ _ _ _).preimage
    (continuous_iff_continuousAt.mpr (fun u => (analyticAt_lift N u).continuousAt))

theorem lift_zero (N : ℕ) (x : Point) : lift N (0, x) = (0, x) := by
  simp only [lift, map_zero, pairedParameters_zero]

theorem zero_mem_domain (N : ℕ) (x : Point) : (0, x) ∈ domain N := by
  change lift N (0, x) ∈ FiniteAnalyticFrame.domain (pairedParameters (amplitude N))
    (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))
  rw [lift_zero]
  exact FiniteAnalyticFrame.zero_mem_domain _ _ _ _ x

theorem metric_zero (N : ℕ) (x : Point) : metric N (0, x) = FixedTangent.metric := by
  change FiniteWaveFamily.metric _ _ _ _ (lift N (0, x)) = _
  rw [lift_zero]
  exact FiniteWaveFamily.metric_zero _ _ _ _ x

theorem metric_reality (N : ℕ) (c : Parameters N) (x : Point) (hx : sigma x = x) :
    sigmaMatrix (metric N (c, x)) = metric N (c, x) :=
  pairedMetric_reality _ _ _ _ _ _ hx

theorem inverse_on_domain (N : ℕ) (u : Joint N) (hu : u ∈ domain N) :
    metric N u * inverse N u = 1 ∧ inverse N u * metric N u = 1 :=
  FiniteWaveFamily.inverse_on_domain _ _ _ _ (lift N u) hu.2

theorem analyticAt_metric (N : ℕ) (u : Joint N) (a b : Index) :
    AnalyticAt ℝ (fun z => metric N z a b) u := by
  have h := (FiniteWaveFamily.analyticAt_metric_component (pairedParameters (amplitude N))
    (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))
      (lift N u) a b).restrictScalars (𝕜 := ℝ)
  exact h.comp (f := lift N) (analyticAt_lift N u)

theorem analyticAt_inverse (N : ℕ) (u : Joint N) (hu : u ∈ domain N) (a b : Index) :
    AnalyticAt ℝ (fun z => inverse N z a b) u := by
  have h := (FiniteWaveFamily.analyticAt_inverse_component (pairedParameters (amplitude N))
    (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))
      (lift N u) hu.2 a b).restrictScalars (𝕜 := ℝ)
  exact h.comp (f := lift N) (analyticAt_lift N u)

theorem analyticAt_nativeJet (N : ℕ) (u : Joint N) (hu : u ∈ domain N)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℝ (fun z : Joint N => nativeJet (fun x => metric N (z.1, x))
      (fun x => inverse N (z.1, x)) r z.2 v) u := by
  have h := (MultiParameterNativeJets.analyticAt_finite_nativeJet (pairedParameters (amplitude N))
    (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))
      (lift N u) hu.2 r v).restrictScalars (𝕜 := ℝ)
  exact h.comp (f := lift N) (analyticAt_lift N u)

theorem analyticAt_solder (N : ℕ) (u : Joint N) (hu : u ∈ domain N) (v : Point) (a : Index) :
    AnalyticAt ℝ (fun z => MetricSolder.solder (metric N z) v a) u := by
  have h := (MetricSolder.analyticAt_solder_component
    (FiniteWaveFamily.analyticAt_metric_component (pairedParameters (amplitude N))
      (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N))
        (lift N u)) (AnalyticMetricFrame.admissible_of_mem_domain
          (M := FiniteWaveFamily.metric (pairedParameters (amplitude N))
            (pairedFrequency (frequency N)) (pairedCovectors (null N)) (pairedCovectors (polarization N)))
          (u := lift N u) hu.1) v a).restrictScalars (𝕜 := ℝ)
  exact h.comp (f := lift N) (analyticAt_lift N u)

def movingJet (N : ℕ) (u : Joint N) (r : ℕ) (v : Slots r → Index) : ℂ :=
  FrameContraction.transform (fun a => MetricSolder.solder (metric N u) (Pi.single a 1))
    (nativeJet (fun x => metric N (u.1, x)) (fun x => inverse N (u.1, x)) r u.2) v

theorem analyticAt_movingJet (N : ℕ) (u : Joint N) (hu : u ∈ domain N)
    (r : ℕ) (v : Slots r → Index) : AnalyticAt ℝ (fun z => movingJet N z r v) u := by
  unfold movingJet FrameContraction.transform
  apply Finset.analyticAt_fun_sum
  intro w _
  exact (Finset.analyticAt_fun_prod Finset.univ (fun s _ =>
    analyticAt_solder N u hu (Pi.single (v s) 1) (w s))).fun_mul
      (analyticAt_nativeJet N u hu r w)

end ProjectiveTwistorEinsteinGerms.SelectedWaveFamily
