module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameBasis
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedNativeJets

/-!
# Constructed analytic orthonormal basis for the same paired wave metric

The open domain also retains the same actual inverse. Complex and restricted
real analyticity, the Gram matrix, background mark and Hermitian reality are
proved for the explicit vectors. A full-spin lift and the CK Einstein family
are not supplied here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedAnalyticFrame

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate PairedNativeJets
open FiniteWaveGeometry MetricFrameOperations Module
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)

def metric (u : JointPartials.Joint) : Matrix Index Index ℂ :=
  complexMetricField amplitude τ κ lam μ u.1 u.2

theorem analyticAt_metric_component (u : JointPartials.Joint) (a b : Index) :
    AnalyticAt ℂ (fun z => metric amplitude τ κ lam μ z a b) u :=
  (FiniteWaveFamily.analyticAt_metric_component (pairedParameters amplitude) (pairedFrequency τ)
    (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
    (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
    (FiniteNativeVariation.lineMap (fun _ => 1) u) a b).comp
      (FiniteNativeVariation.analyticAt_lineMap (fun _ => 1) u)

theorem metric_zero (x : Point) : metric amplitude τ κ lam μ (0, x) = FixedTangent.metric := by
  unfold metric complexMetricField metricField
  rw [parameterLine_zero]
  exact FiniteWaveFamily.metric_zero _ _ _ _ x

theorem metric_symmetric (u : JointPartials.Joint) (a b : Index) :
    metric amplitude τ κ lam μ u a b = metric amplitude τ κ lam μ u b a := by
  unfold metric complexMetricField metricField FiniteWaveFamily.metric
  rw [FixedTangent.metric_symmetric a b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold wave
  ring

def domain : Set JointPartials.Joint :=
  AnalyticMetricFrame.domain (metric amplitude τ κ lam μ) ∩
    {u | (metric amplitude τ κ lam μ u).det ≠ 0}

theorem isOpen_domain : IsOpen (domain amplitude τ κ lam μ) := by
  have hc : Continuous (fun u => (metric amplitude τ κ lam μ u).det) :=
    continuous_iff_continuousAt.mpr (fun u =>
      (AnalyticMatrixInverse.analyticAt_det _
        (analyticAt_metric_component amplitude τ κ lam μ u)).continuousAt)
  exact (AnalyticMetricFrame.isOpen_domain _).inter (isOpen_ne.preimage hc)

theorem zero_mem_domain (x : Point) : (0, x) ∈ domain amplitude τ κ lam μ := by
  constructor
  · exact AnalyticMetricFrame.mem_domain_of_flat
      (analyticAt_metric_component amplitude τ κ lam μ (0, x)) (metric_zero amplitude τ κ lam μ x)
  · change (metric amplitude τ κ lam μ (0, x)).det ≠ 0
    rw [metric_zero]
    exact FiniteWaveFamily.det_metric_ne_zero

def frameVector (u : JointPartials.Joint) (j : Fin 4) : Point :=
  IndefiniteMetricFrame.frameVector (metric amplitude τ κ lam μ u) j

theorem analyticAt_frame (u : JointPartials.Joint) (hu : u ∈ domain amplitude τ κ lam μ)
    (j : Fin 4) (a : Index) :
    AnalyticAt ℂ (fun z => frameVector amplitude τ κ lam μ z j a) u :=
  AnalyticMetricFrame.analyticAt_frame (analyticAt_metric_component amplitude τ κ lam μ u) hu.1 j a

theorem frame_gram (u : JointPartials.Joint) (hu : u ∈ domain amplitude τ κ lam μ) (j k : Fin 4) :
    pair (metric amplitude τ κ lam μ u) (frameVector amplitude τ κ lam μ u j)
      (frameVector amplitude τ κ lam μ u k) =
      if j = k then (if j = 0 then 1 else -1) else 0 :=
  AnalyticMetricFrame.frame_gram hu.1 (metric_symmetric amplitude τ κ lam μ u) j k

theorem frame_zero (x : Point) (j : Fin 4) :
    frameVector amplitude τ κ lam μ (0, x) j = PhysicalFrame.frame j := by
  unfold frameVector
  rw [metric_zero, IndefiniteMetricFrame.frameVector_metric]

def basis (u : JointPartials.Joint) (hu : u ∈ domain amplitude τ κ lam μ) : Basis (Fin 4) ℂ Point :=
  MetricFrameBasis.basis (metric amplitude τ κ lam μ u) (AnalyticMetricFrame.admissible_of_mem_domain hu.1)
    (metric_symmetric amplitude τ κ lam μ u)

theorem basis_apply (u : JointPartials.Joint) (hu : u ∈ domain amplitude τ κ lam μ) (j : Fin 4) :
    basis amplitude τ κ lam μ u hu j = frameVector amplitude τ κ lam μ u j :=
  MetricFrameBasis.basis_apply _ _ _ j

theorem inverse_on_domain (u : JointPartials.Joint) (hu : u ∈ domain amplitude τ κ lam μ) :
    metric amplitude τ κ lam μ u * complexInverseField amplitude τ κ lam μ u.1 u.2 = 1 ∧
      complexInverseField amplitude τ κ lam μ u.1 u.2 * metric amplitude τ κ lam μ u = 1 := by
  change metric amplitude τ κ lam μ u * (metric amplitude τ κ lam μ u)⁻¹ = 1 ∧
    (metric amplitude τ κ lam μ u)⁻¹ * metric amplitude τ κ lam μ u = 1
  exact ⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu.2),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu.2)⟩

theorem metric_ofReal (s : ℝ) (x : Point) :
    metric amplitude τ κ lam μ ((s : ℂ), x) = NormalizedRealWaves.pairedMetricField amplitude τ
      (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s x :=
  congrFun (complexMetricField_ofReal amplitude τ κ lam μ s) x

theorem real_frame_fixed (s : ℝ) (x : Point)
    (hu : ((s : ℂ), x) ∈ domain amplitude τ κ lam μ) (hx : sigma x = x) (j : Fin 4) :
    sigma (frameVector amplitude τ κ lam μ ((s : ℂ), x) j) =
      frameVector amplitude τ κ lam μ ((s : ℂ), x) j := by
  have hM : sigmaMatrix (metric amplitude τ κ lam μ ((s : ℂ), x)) =
      metric amplitude τ κ lam μ ((s : ℂ), x) := by
    rw [metric_ofReal]
    exact pairedMetric_reality amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) (fun _ => (s : ℂ)) x hx
  exact AnalyticMetricFrame.frame_fixed hu.1 hM j

theorem analyticAt_real_frame (u : ℝ × ↥hermitianSubspace)
    (hu : ((u.1 : ℂ), (u.2 : Point)) ∈ domain amplitude τ κ lam μ) (j : Fin 4) (a : Index) :
    AnalyticAt ℝ (fun z : ℝ × ↥hermitianSubspace =>
      frameVector amplitude τ κ lam μ ((z.1 : ℂ), (z.2 : Point)) j a) u := by
  have he : AnalyticAt ℝ (fun z : ℝ × ↥hermitianSubspace => ((z.1 : ℂ), (z.2 : Point))) u :=
    ((Complex.ofRealCLM.analyticAt u.1).comp analyticAt_fst).prod
      ((hermitianSubspace.subtypeL.analyticAt u.2).comp analyticAt_snd)
  have hr : AnalyticAt ℝ (fun z : JointPartials.Joint =>
      frameVector amplitude τ κ lam μ z j a) ((u.1 : ℂ), (u.2 : Point)) :=
    (analyticAt_frame amplitude τ κ lam μ _ hu j a).restrictScalars
  exact hr.comp (f := fun z : ℝ × ↥hermitianSubspace => ((z.1 : ℂ), (z.2 : Point))) he

end ProjectiveTwistorEinsteinGerms.PairedAnalyticFrame
