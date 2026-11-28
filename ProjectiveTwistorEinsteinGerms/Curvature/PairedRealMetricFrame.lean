module

public import ProjectiveTwistorEinsteinGerms.Curvature.RealMetricFrame
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteAnalyticFrame

/-!
# Actual real orthonormal bases for the entire Lorentz-paired finite family

The coefficients range over the original finite complex space, regarded as
real, and the points over the original Hermitian fixed space. The coefficient
pairing is c/conj(c), with the same finite metric and the same inverse.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedRealMetricFrame

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate MetricFrameOperations
open IndefiniteMetricFrame RealMetricFrame Module
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

def lift (u : (ι → ℂ) × ↥hermitianSubspace) : FiniteWaveFamily.Joint (ι ⊕ ι) :=
  (pairedParameters u.1, (u.2 : Point))

theorem analyticAt_lift (u : (ι → ℂ) × ↥hermitianSubspace) : AnalyticAt ℝ lift u :=
  ((analyticAt_pairedParameters u.1).comp analyticAt_fst).prod
    ((hermitianSubspace.subtypeL.analyticAt u.2).comp analyticAt_snd)

def metric (u : (ι → ℂ) × ↥hermitianSubspace) : Matrix Index Index ℂ :=
  pairedMetric amplitude τ k p u.1 (u.2 : Point)

def domain : Set ((ι → ℂ) × ↥hermitianSubspace) :=
  {u | lift u ∈ FiniteAnalyticFrame.domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p)}

theorem isOpen_domain : IsOpen (domain amplitude τ k p) :=
  (FiniteAnalyticFrame.isOpen_domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p)).preimage
      (continuous_iff_continuousAt.mpr (fun u => (analyticAt_lift u).continuousAt))

theorem zero_mem_domain (x : ↥hermitianSubspace) : (0, x) ∈ domain amplitude τ k p := by
  change (pairedParameters (0 : ι → ℂ), (x : Point)) ∈ FiniteAnalyticFrame.domain
    (pairedParameters amplitude) (pairedFrequency τ) (pairedCovectors k) (pairedCovectors p)
  rw [pairedParameters_zero]
  exact FiniteAnalyticFrame.zero_mem_domain _ _ _ _ (x : Point)

theorem metric_symmetric (u : (ι → ℂ) × ↥hermitianSubspace) (a b : Index) :
    metric amplitude τ k p u a b = metric amplitude τ k p u b a :=
  FiniteAnalyticFrame.metric_symmetric (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (lift u) a b

theorem metric_reality (u : (ι → ℂ) × ↥hermitianSubspace) :
    sigmaMatrix (metric amplitude τ k p u) = metric amplitude τ k p u :=
  pairedMetric_reality amplitude τ k p u.1 (u.2 : Point) ((mem_hermitianSubspace _).mp u.2.property)

theorem admissible_metric (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) :
    Admissible (metric amplitude τ k p u) :=
  AnalyticMetricFrame.admissible_of_mem_domain
    (M := FiniteWaveFamily.metric (pairedParameters amplitude) (pairedFrequency τ)
      (pairedCovectors k) (pairedCovectors p)) (u := lift u) hu.1

def basis (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) :
    Basis (Fin 4) ℝ ↥hermitianSubspace :=
  realBasis (metric amplitude τ k p u) (admissible_metric amplitude τ k p u hu)
    (metric_symmetric amplitude τ k p u) (metric_reality amplitude τ k p u)

theorem basis_apply (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) (j : Fin 4) :
    (basis amplitude τ k p u hu j : Point) = frameVector (metric amplitude τ k p u) j :=
  realBasis_apply _ _ _ _ j

theorem basis_gram (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) (j l : Fin 4) :
    realPair (metric amplitude τ k p u) (basis amplitude τ k p u hu j) (basis amplitude τ k p u hu l) =
      if j = l then (if j = 0 then 1 else -1) else 0 :=
  realBasis_gram _ _ _ _ j l

theorem metric_restriction (u : (ι → ℂ) × ↥hermitianSubspace) (x y : ↥hermitianSubspace) :
    (realPair (metric amplitude τ k p u) x y : ℂ) = pair (metric amplitude τ k p u) (x : Point) (y : Point) :=
  realPair_cast _ (metric_reality amplitude τ k p u) x y

theorem analyticAt_frame (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p)
    (j : Fin 4) (a : Index) : AnalyticAt ℝ (fun z => frameVector (metric amplitude τ k p z) j a) u := by
  have h : AnalyticAt ℝ (fun v : FiniteWaveFamily.Joint (ι ⊕ ι) => frameVector
      (FiniteWaveFamily.metric (pairedParameters amplitude) (pairedFrequency τ)
        (pairedCovectors k) (pairedCovectors p) v) j a) (lift u) :=
    (FiniteAnalyticFrame.analyticAt_frame (pairedParameters amplitude) (pairedFrequency τ)
      (pairedCovectors k) (pairedCovectors p) (lift u) hu j a).restrictScalars
  exact h.comp (f := lift) (analyticAt_lift u)

theorem analyticAt_solder_component (u : (ι → ℂ) × ↥hermitianSubspace)
    (hu : u ∈ domain amplitude τ k p) (v : Point) (a : Index) :
    AnalyticAt ℝ (fun z => MetricSolder.solder (metric amplitude τ k p z) v a) u := by
  unfold MetricSolder.solder
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.fun_mul (analyticAt_frame amplitude τ k p u hu j a)

theorem solder_pair (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) (x y : Point) :
    pair (metric amplitude τ k p u) (MetricSolder.solder (metric amplitude τ k p u) x)
      (MetricSolder.solder (metric amplitude τ k p u) y) = pair FixedTangent.metric x y :=
  MetricSolder.solder_pair _ (admissible_metric amplitude τ k p u hu) (metric_symmetric amplitude τ k p u) x y

theorem inverse_on_domain (u : (ι → ℂ) × ↥hermitianSubspace) (hu : u ∈ domain amplitude τ k p) :
    metric amplitude τ k p u * pairedInverse amplitude τ k p u.1 (u.2 : Point) = 1 ∧
      pairedInverse amplitude τ k p u.1 (u.2 : Point) * metric amplitude τ k p u = 1 :=
  FiniteWaveFamily.inverse_on_domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (lift u) hu.2

theorem basis_zero (x : ↥hermitianSubspace) (j : Fin 4) :
    (basis amplitude τ k p (0, x) (zero_mem_domain amplitude τ k p x) j : Point) = PhysicalFrame.frame j := by
  rw [basis_apply]
  unfold metric pairedMetric
  rw [pairedParameters_zero, FiniteWaveFamily.metric_zero, frameVector_metric]

end ProjectiveTwistorEinsteinGerms.PairedRealMetricFrame
