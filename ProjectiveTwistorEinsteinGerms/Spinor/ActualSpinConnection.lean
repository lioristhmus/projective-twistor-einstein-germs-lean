module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveFamily

/-!
# Extracting the two spin connections from the actual metric solder and LC

The fixed half partial traces are applied to S inverse (partial S + Gamma S).
For the actual finite and selected wave families all metric, analytic-domain,
inverse and eta-skew hypotheses are derived. The selected parameters are real,
while the spatial coordinates remain independently complex. This does not
construct analytic parallel transport or an Einstein solution.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualSpinConnection

open FixedTangent PlaneWaves CoordinateFields MetricFrameConnection SpinConnectionAlgebra
open scoped BigOperators Topology
open Filter

def unprimed (g inverse : MetricField) (x : Point) (a : Index) : SpinMatrix :=
  alpha (frameConnection g inverse x a)

def primed (g inverse : MetricField) (x : Point) (a : Index) : SpinMatrix :=
  beta (frameConnection g inverse x a)

def lowerUnprimed (g inverse : MetricField) (x : Point) (a : Index) : SpinMatrix :=
  lowerMatrix (unprimed g inverse x a)

def lowerPrimed (g inverse : MetricField) (x : Point) (a : Index) : SpinMatrix :=
  lowerMatrix (primed g inverse x a)

theorem actual_eta_skew (g inverse : MetricField) (x : Point)
    (hx : x ∈ AnalyticMetricFrame.domain g) (hM : ∀ y b c, g y b c = g y c b)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (hi : g x * inverse x = 1)
    (a : Index) : EtaSkew (frameConnection g inverse x a) :=
  frameConnection_eta_skew g inverse x hx hM hg hi a

theorem actual_decomposition (g inverse : MetricField) (x : Point)
    (hx : x ∈ AnalyticMetricFrame.domain g) (hM : ∀ y b c, g y b c = g y c b)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) x) (hi : g x * inverse x = 1)
    (a : Index) :
    TraceFree (unprimed g inverse x a) ∧ TraceFree (primed g inverse x a) ∧
      frameConnection g inverse x a = tensorSum (unprimed g inverse x a) (primed g inverse x a) ∧
      EpsilonSkew (unprimed g inverse x a) ∧ EpsilonSkew (primed g inverse x a) := by
  have hs := actual_eta_skew g inverse x hx hM hg hi a
  exact ⟨trace_alpha _ hs, trace_beta _ hs, decomposition _ hs,
    alpha_epsilon_skew _ hs, beta_epsilon_skew _ hs⟩

section Finite

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem finite_spatial_domain (c : FiniteWaveFamily.Parameters ι) (x : Point)
    (hu : (c, x) ∈ FiniteAnalyticFrame.domain amplitude τ k p) :
    x ∈ AnalyticMetricFrame.domain (FiniteWaveGeometry.metricField amplitude τ k p c) := by
  have hf : AnalyticAt ℂ (fun y : Point => (c, y)) x := analyticAt_const.prod analyticAt_id
  have he := hf.continuousAt.tendsto.eventually
    ((AnalyticMetricFrame.isOpen_domain (FiniteWaveFamily.metric amplitude τ k p)).mem_nhds hu.1)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he] with y hy
  exact AnalyticMetricFrame.admissible_of_mem_domain
    (M := FiniteWaveFamily.metric amplitude τ k p) (u := (c, y)) hy

theorem finite_spatial_analytic (c : FiniteWaveFamily.Parameters ι) (x : Point) (b d : Index) :
    AnalyticAt ℂ (fun y => FiniteWaveGeometry.metricField amplitude τ k p c y b d) x :=
  (FiniteWaveFamily.analyticAt_metric_component amplitude τ k p (c, x) b d).comp
    (analyticAt_const.prod analyticAt_id)

theorem finite_eta_skew (c : FiniteWaveFamily.Parameters ι) (x : Point)
    (hu : (c, x) ∈ FiniteAnalyticFrame.domain amplitude τ k p) (a : Index) :
    EtaSkew (frameConnection (FiniteWaveGeometry.metricField amplitude τ k p c)
      (FiniteWaveGeometry.inverseField amplitude τ k p c) x a) := by
  apply actual_eta_skew _ _ x (finite_spatial_domain amplitude τ k p c x hu)
  · intro y b d
    exact FiniteAnalyticFrame.metric_symmetric amplitude τ k p (c, y) b d
  · exact finite_spatial_analytic amplitude τ k p c x
  · exact (FiniteWaveFamily.inverse_on_domain amplitude τ k p (c, x) hu.2).1

end Finite

theorem selected_eta_skew (N : ℕ) (c : SelectedLorentzPrefix.Parameters N) (x : Point)
    (hu : (c, x) ∈ SelectedWaveFamily.domain N) (a : Index) :
    EtaSkew (frameConnection (fun y => SelectedWaveFamily.metric N (c, y))
      (fun y => SelectedWaveFamily.inverse N (c, y)) x a) := by
  exact finite_eta_skew (LorentzWavePair.pairedParameters (SelectedWaveFamily.amplitude N))
    (LorentzWavePair.pairedFrequency (SelectedWaveFamily.frequency N))
    (LorentzWavePair.pairedCovectors (SelectedWaveFamily.null N))
    (LorentzWavePair.pairedCovectors (SelectedWaveFamily.polarization N))
    (LorentzWavePair.pairedParameters (SelectedWaveFamily.coefficientCLM N c)) x hu a

/-- The same actual selected family has two uniquely extracted epsilon connections. -/
theorem selected_decomposition (N : ℕ) (c : SelectedLorentzPrefix.Parameters N) (x : Point)
    (hu : (c, x) ∈ SelectedWaveFamily.domain N) (a : Index) :
    let g := fun y => SelectedWaveFamily.metric N (c, y);
    let inverse := fun y => SelectedWaveFamily.inverse N (c, y);
    TraceFree (unprimed g inverse x a) ∧ TraceFree (primed g inverse x a) ∧
      frameConnection g inverse x a = tensorSum (unprimed g inverse x a) (primed g inverse x a) ∧
      EpsilonSkew (unprimed g inverse x a) ∧ EpsilonSkew (primed g inverse x a) := by
  have hs := selected_eta_skew N c x hu a
  exact ⟨trace_alpha _ hs, trace_beta _ hs, decomposition _ hs,
    alpha_epsilon_skew _ hs, beta_epsilon_skew _ hs⟩

theorem selected_lower_decomposition (N : ℕ) (c : SelectedLorentzPrefix.Parameters N) (x : Point)
    (hu : (c, x) ∈ SelectedWaveFamily.domain N) (a : Index) :
    let g := fun y => SelectedWaveFamily.metric N (c, y);
    let inverse := fun y => SelectedWaveFamily.inverse N (c, y);
    -(frameConnection g inverse x a).transpose =
      tensorSum (lowerUnprimed g inverse x a) (lowerPrimed g inverse x a) :=
  lower_decomposition _ (selected_eta_skew N c x hu a)

end ProjectiveTwistorEinsteinGerms.ActualSpinConnection
