module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameBasis
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveFamily

/-!
# The constructed frame on the entire independent finite-parameter family

The parameters here are the original full finite space, not one selected
line. The common open domain retains the actual finite metric and its inverse.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteAnalyticFrame

open FixedTangent PlaneWaves MetricFrameOperations Module
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

def domain : Set (FiniteWaveFamily.Joint ι) :=
  AnalyticMetricFrame.domain (FiniteWaveFamily.metric amplitude τ k p) ∩
    FiniteWaveFamily.domain amplitude τ k p

theorem metric_symmetric (u : FiniteWaveFamily.Joint ι) (a b : Index) :
    FiniteWaveFamily.metric amplitude τ k p u a b = FiniteWaveFamily.metric amplitude τ k p u b a := by
  unfold FiniteWaveFamily.metric
  rw [FixedTangent.metric_symmetric a b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold wave
  ring

theorem isOpen_domain : IsOpen (domain amplitude τ k p) :=
  (AnalyticMetricFrame.isOpen_domain _).inter (FiniteWaveFamily.domain_open amplitude τ k p)

theorem zero_mem_domain (x : Point) : (0, x) ∈ domain amplitude τ k p :=
  ⟨AnalyticMetricFrame.mem_domain_of_flat
    (FiniteWaveFamily.analyticAt_metric_component amplitude τ k p (0, x))
    (FiniteWaveFamily.metric_zero amplitude τ k p x),
    FiniteWaveFamily.zero_mem_domain amplitude τ k p x⟩

theorem analyticAt_frame (u : FiniteWaveFamily.Joint ι) (hu : u ∈ domain amplitude τ k p)
    (j : Fin 4) (a : Index) : AnalyticAt ℂ (fun z =>
      IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p z) j a) u :=
  AnalyticMetricFrame.analyticAt_frame (FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u)
    hu.1 j a

theorem frame_gram (u : FiniteWaveFamily.Joint ι) (hu : u ∈ domain amplitude τ k p) (j l : Fin 4) :
    pair (FiniteWaveFamily.metric amplitude τ k p u)
      (IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p u) j)
      (IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p u) l) =
        if j = l then (if j = 0 then 1 else -1) else 0 :=
  AnalyticMetricFrame.frame_gram hu.1 (metric_symmetric amplitude τ k p u) j l

def basis (u : FiniteWaveFamily.Joint ι) (hu : u ∈ domain amplitude τ k p) : Basis (Fin 4) ℂ Point :=
  MetricFrameBasis.basis (FiniteWaveFamily.metric amplitude τ k p u)
    (AnalyticMetricFrame.admissible_of_mem_domain hu.1) (metric_symmetric amplitude τ k p u)

theorem basis_apply (u : FiniteWaveFamily.Joint ι) (hu : u ∈ domain amplitude τ k p) (j : Fin 4) :
    basis amplitude τ k p u hu j =
      IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p u) j :=
  MetricFrameBasis.basis_apply _ _ _ j

theorem frame_fixed (u : FiniteWaveFamily.Joint ι) (hu : u ∈ domain amplitude τ k p)
    (hr : LorentzWavePair.sigmaMatrix (FiniteWaveFamily.metric amplitude τ k p u) =
      FiniteWaveFamily.metric amplitude τ k p u) (j : Fin 4) :
    LorentzWavePair.sigma (IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p u) j) =
      IndefiniteMetricFrame.frameVector (FiniteWaveFamily.metric amplitude τ k p u) j :=
  AnalyticMetricFrame.frame_fixed hu.1 hr j

end ProjectiveTwistorEinsteinGerms.FiniteAnalyticFrame
