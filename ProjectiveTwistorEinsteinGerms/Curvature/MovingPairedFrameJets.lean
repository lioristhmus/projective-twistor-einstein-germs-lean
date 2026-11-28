module

public import ProjectiveTwistorEinsteinGerms.Curvature.FrameContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedAnalyticFrame
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedNativeReadouts

/-!
# Actual all-slot native jets in the constructed metric solder

The same paired metric, inverse and native covariant derivatives are used.
All r+4 slots are transformed by its actual analytic solder. At the flat
background the native tensor is zero, so its first variation equals the
original fixed-coordinate variation. This constructs no spin covering lift
and no nonlinear Einstein family.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MovingPairedFrameJets

open FixedTangent PlaneWaves ComplexConjugate LorentzWavePair
open FiniteWaveGeometry CoordinateCovariantJets PairedNativeJets
open PairedNativeReadouts OrderZeroCurvature

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)

def columns (u : JointPartials.Joint) (a : Index) : Point :=
  MetricSolder.solder (PairedAnalyticFrame.metric amplitude τ κ lam μ u) (Pi.single a 1)

theorem columns_zero (x : Point) :
    columns amplitude τ κ lam μ (0, x) = fun a => Pi.single a 1 := by
  funext a
  unfold columns
  rw [PairedAnalyticFrame.metric_zero, MetricSolder.solder_metric]

theorem analyticAt_columns (u : JointPartials.Joint)
    (hu : u ∈ PairedAnalyticFrame.domain amplitude τ κ lam μ) (a b : Index) :
    AnalyticAt ℂ (fun z => columns amplitude τ κ lam μ z a b) u :=
  MetricSolder.analyticAt_solder_component
    (PairedAnalyticFrame.analyticAt_metric_component amplitude τ κ lam μ u)
    (AnalyticMetricFrame.admissible_of_mem_domain hu.1) (Pi.single a 1) b

def complexJet (u : JointPartials.Joint) (r : ℕ) (v : Slots r → Index) : ℂ :=
  FrameContraction.transform (columns amplitude τ κ lam μ u)
    (nativeJet (complexMetricField amplitude τ κ lam μ u.1)
      (complexInverseField amplitude τ κ lam μ u.1) r u.2) v

def realJet (s : ℝ) (x : Point) (r : ℕ) (v : Slots r → Index) : ℂ :=
  FrameContraction.transform (fun a => MetricSolder.solder
    (realMetricField amplitude τ κ lam μ s x) (Pi.single a 1))
    (nativeJet (realMetricField amplitude τ κ lam μ s)
      (realInverseField amplitude τ κ lam μ s) r x) v

theorem complexJet_ofReal (s : ℝ) (x : Point) (r : ℕ) (v : Slots r → Index) :
    complexJet amplitude τ κ lam μ ((s : ℂ), x) r v = realJet amplitude τ κ lam μ s x r v := by
  have hc : columns amplitude τ κ lam μ ((s : ℂ), x) = fun a =>
      MetricSolder.solder (realMetricField amplitude τ κ lam μ s x) (Pi.single a 1) := by
    funext a
    unfold columns PairedAnalyticFrame.metric
    rw [complexMetricField_ofReal]
    rfl
  unfold complexJet realJet
  rw [hc, complexMetricField_ofReal, complexInverseField_ofReal]
  rfl

theorem background_native_zero (r : ℕ) :
    nativeJet (complexMetricField amplitude τ κ lam μ 0)
      (complexInverseField amplitude τ κ lam μ 0) r = 0 := by
  simpa only [complexMetricField, complexInverseField, parameterLine_zero] using
    finite_background_nativeJet_zero (pairedParameters amplitude) (pairedFrequency τ)
      (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
      (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a))) r

theorem analyticAt_complexJet_joint (r : ℕ) (x : Point) (v : Slots r → Index) :
    AnalyticAt ℂ (fun u => complexJet amplitude τ κ lam μ u r v) (0, x) :=
  FrameContraction.analyticAt_transform
    (analyticAt_columns amplitude τ κ lam μ (0, x)
      (PairedAnalyticFrame.zero_mem_domain amplitude τ κ lam μ x))
    (analyticAt_complex_nativeJet_joint amplitude τ κ lam μ r x) v

theorem hasDerivAt_complexJet (r : ℕ) (x : Point) (v : Slots r → Index) :
    HasDerivAt (fun s : ℂ => complexJet amplitude τ κ lam μ (s, x) r v)
      (deriv (fun s : ℂ => nativeJet (complexMetricField amplitude τ κ lam μ s)
        (complexInverseField amplitude τ κ lam μ s) r x v) 0) 0 := by
  apply FrameContraction.hasDerivAt_transform_identity_zero
  · intro a b
    exact (analyticAt_columns amplitude τ κ lam μ (0, x)
      (PairedAnalyticFrame.zero_mem_domain amplitude τ κ lam μ x) a b).comp
        (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
  · intro w
    exact (analyticAt_complex_nativeJet amplitude τ κ lam μ r x w).differentiableAt.hasDerivAt
  · intro w
    rw [background_native_zero]
    rfl
  · exact columns_zero amplitude τ κ lam μ x

theorem deriv_realJet (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun s : ℝ => realJet amplitude τ κ lam μ s x r v) 0 =
      deriv (fun s : ℝ => nativeJet (realMetricField amplitude τ κ lam μ s)
        (realInverseField amplitude τ κ lam μ s) r x v) 0 := by
  have h := (hasDerivAt_complexJet amplitude τ κ lam μ r x v).comp_ofReal
  rw [← deriv_paired_native_eq_complex amplitude τ κ lam μ r x v] at h
  simpa only [complexJet_ofReal, realMetricField, realInverseField] using h.deriv

def realTensor (s : ℝ) (x : Point) (r : ℕ) (D : Fin r → Index) : Tensor :=
  fun a b c d => realJet amplitude τ κ lam μ s x r (Sum.elim D ![a, b, c, d])

theorem deriv_readPlus (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readPlus (realTensor amplitude τ κ lam μ s x r D) a b c d) 0 =
      deriv (fun s : ℝ => readPlus (nativeTensor
        (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s)
          r D x) a b c d) 0 := by
  let T' : Tensor := fun e f g h => deriv (fun s : ℂ => nativeJet
    (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0
  have hf := WaveMetricGeometry.hasDerivAt_readPlus
    (fun s => fun e f g h => complexJet amplitude τ κ lam μ (s, x) r (Sum.elim D ![e, f, g, h]))
    T' (fun e f g h => hasDerivAt_complexJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])) a b c d
  have hn := WaveMetricGeometry.hasDerivAt_readPlus
    (fun s => nativeTensor (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r D x)
    T' (fun e f g h => (analyticAt_complex_nativeJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])).differentiableAt.hasDerivAt) a b c d
  calc
    _ = readPlus T' a b c d := by
      simpa only [realTensor, complexJet_ofReal] using! hf.comp_ofReal.deriv
    _ = _ := by
      simpa only [nativeTensor, complexMetricField_ofReal, complexInverseField_ofReal,
        realMetricField, realInverseField] using hn.comp_ofReal.deriv.symm

theorem deriv_readMinus (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readMinus (realTensor amplitude τ κ lam μ s x r D) a b c d) 0 =
      deriv (fun s : ℝ => readMinus (nativeTensor
        (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s)
          r D x) a b c d) 0 := by
  let T' : Tensor := fun e f g h => deriv (fun s : ℂ => nativeJet
    (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0
  have hf := WaveMetricGeometry.hasDerivAt_readMinus
    (fun s => fun e f g h => complexJet amplitude τ κ lam μ (s, x) r (Sum.elim D ![e, f, g, h]))
    T' (fun e f g h => hasDerivAt_complexJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])) a b c d
  have hn := WaveMetricGeometry.hasDerivAt_readMinus
    (fun s => nativeTensor (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r D x)
    T' (fun e f g h => (analyticAt_complex_nativeJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])).differentiableAt.hasDerivAt) a b c d
  calc
    _ = readMinus T' a b c d := by
      simpa only [realTensor, complexJet_ofReal] using! hf.comp_ofReal.deriv
    _ = _ := by
      simpa only [nativeTensor, complexMetricField_ofReal, complexInverseField_ofReal,
        realMetricField, realInverseField] using hn.comp_ofReal.deriv.symm

end ProjectiveTwistorEinsteinGerms.MovingPairedFrameJets
