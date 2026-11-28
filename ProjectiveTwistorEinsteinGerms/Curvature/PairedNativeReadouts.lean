module

public import ProjectiveTwistorEinsteinGerms.Curvature.PairedNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedReadouts

/-!
# Actual signed native readouts of the same paired real metric

All derivative slots of the actual native tensor are retained. Both signed
readouts are the original epsilon contractions. Moving orthonormal/spin frames
and a nonlinear Einstein solution are not supplied by these identities.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedNativeReadouts

open FixedTangent PlaneWaves OrderZeroCurvature CoordinateCovariantJets
open PairedNativeJets OrderedNativeJets OrderedReadouts OrderedWaveJets

def nativeTensor (g inverse : CoordinateFields.MetricField) (r : ℕ)
    (D : Fin r → Index) (x : Point) : Tensor := fun a b c d =>
  nativeJet g inverse r x (Sum.elim D ![a, b, c, d])

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)

def realMetricField (s : ℝ) : CoordinateFields.MetricField :=
  NormalizedRealWaves.pairedMetricField amplitude τ
    (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s

def realInverseField (s : ℝ) : CoordinateFields.MetricField :=
  NormalizedRealWaves.pairedInverseField amplitude τ
    (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s

theorem deriv_readPlus_components (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readPlus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
    readPlus (fun e f g h => deriv (fun s : ℝ => nativeJet
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0) a b c d := by
  have hc := WaveMetricGeometry.hasDerivAt_readPlus
    (fun s => nativeTensor (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r D x)
    (fun e f g h => deriv (fun s : ℂ => nativeJet
      (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0)
    (fun e f g h => (analyticAt_complex_nativeJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])).differentiableAt.hasDerivAt) a b c d
  have hr : deriv (fun s : ℝ => readPlus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
      readPlus (fun e f g h => deriv (fun s : ℂ => nativeJet
        (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
        r x (Sum.elim D ![e, f, g, h])) 0) a b c d := by
    simpa only [nativeTensor, realMetricField, realInverseField,
      complexMetricField_ofReal, complexInverseField_ofReal] using hc.comp_ofReal.deriv
  rw [hr]
  apply congrArg (fun C : Tensor => readPlus C a b c d)
  funext e f g h
  exact (deriv_paired_native_eq_complex amplitude τ κ lam μ r x (Sum.elim D ![e, f, g, h])).symm

theorem deriv_readMinus_components (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readMinus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
    readMinus (fun e f g h => deriv (fun s : ℝ => nativeJet
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0) a b c d := by
  have hc := WaveMetricGeometry.hasDerivAt_readMinus
    (fun s => nativeTensor (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r D x)
    (fun e f g h => deriv (fun s : ℂ => nativeJet
      (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
      r x (Sum.elim D ![e, f, g, h])) 0)
    (fun e f g h => (analyticAt_complex_nativeJet amplitude τ κ lam μ r x
      (Sum.elim D ![e, f, g, h])).differentiableAt.hasDerivAt) a b c d
  have hr : deriv (fun s : ℝ => readMinus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
      readMinus (fun e f g h => deriv (fun s : ℂ => nativeJet
        (complexMetricField amplitude τ κ lam μ s) (complexInverseField amplitude τ κ lam μ s)
        r x (Sum.elim D ![e, f, g, h])) 0) a b c d := by
    simpa only [nativeTensor, realMetricField, realInverseField,
      complexMetricField_ofReal, complexInverseField_ofReal] using hc.comp_ofReal.deriv
  rw [hr]
  apply congrArg (fun C : Tensor => readMinus C a b c d)
  funext e f g h
  exact (deriv_paired_native_eq_complex amplitude τ κ lam μ r x (Sum.elim D ![e, f, g, h])).symm

theorem deriv_native_readPlus_ordered (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readPlus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
    orderedPartial (List.ofFn D) (fun y => deriv (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) y) a b c d) 0) x := by
  rw [deriv_readPlus_components]
  simp only [realMetricField, realInverseField]
  simp_rw [deriv_paired_native_ordered]
  change readPlus (fun e f g h => orderedPartial (List.ofFn D) (fun y => deriv (fun s : ℝ =>
    WaveMetricGeometry.weyl (realMetricField amplitude τ κ lam μ s)
      (realInverseField amplitude τ κ lam μ s) y e f g h) 0) x) a b c d = _
  simp only [realMetricField, realInverseField]
  rw [← orderedPartial_readPlus _ (analyticAt_paired_weyl_variation amplitude τ κ lam μ)]
  apply congrArg (fun F : Point → ℂ => orderedPartial (List.ofFn D) F x)
  funext y
  exact (deriv_readPlus_components amplitude τ κ lam μ 0 Fin.elim0 y a b c d).symm

theorem deriv_native_readMinus_ordered (r : ℕ) (D : Fin r → Index) (x : Point) (a b c d : SpinIndex) :
    deriv (fun s : ℝ => readMinus (nativeTensor
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) r D x) a b c d) 0 =
    orderedPartial (List.ofFn D) (fun y => deriv (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (realMetricField amplitude τ κ lam μ s) (realInverseField amplitude τ κ lam μ s) y) a b c d) 0) x := by
  rw [deriv_readMinus_components]
  simp only [realMetricField, realInverseField]
  simp_rw [deriv_paired_native_ordered]
  change readMinus (fun e f g h => orderedPartial (List.ofFn D) (fun y => deriv (fun s : ℝ =>
    WaveMetricGeometry.weyl (realMetricField amplitude τ κ lam μ s)
      (realInverseField amplitude τ κ lam μ s) y e f g h) 0) x) a b c d = _
  simp only [realMetricField, realInverseField]
  rw [← orderedPartial_readMinus _ (analyticAt_paired_weyl_variation amplitude τ κ lam μ)]
  apply congrArg (fun F : Point → ℂ => orderedPartial (List.ofFn D) F x)
  funext y
  exact (deriv_readMinus_components amplitude τ κ lam μ 0 Fin.elim0 y a b c d).symm

end ProjectiveTwistorEinsteinGerms.PairedNativeReadouts
