module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedCoordinateFreeJets

/-!
# Actual native first variations of the same Lorentz-paired real metric

The independent-complex extension is the existing mixed finite-wave family.
Its restriction is proved equal to the same paired real metric and inverse.
The native operator and original ordered coordinate operator are unchanged.
Moving frames and the free-list Jacobian are separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedNativeJets

open FixedTangent PlaneWaves ComplexConjugate LorentzWavePair
open FiniteWaveGeometry CoordinateCovariantJets OrderedNativeJets OrderedWaveJets

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)

def complexMetricField (s : ℂ) : CoordinateFields.MetricField :=
  metricField (pairedParameters amplitude) (pairedFrequency τ)
    (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
    (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
    (parameterLine (fun _ => 1) s)

def complexInverseField (s : ℂ) : CoordinateFields.MetricField :=
  inverseField (pairedParameters amplitude) (pairedFrequency τ)
    (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
    (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
    (parameterLine (fun _ => 1) s)

theorem complexMetricField_ofReal (s : ℝ) :
    complexMetricField amplitude τ κ lam μ (s : ℂ) =
      NormalizedRealWaves.pairedMetricField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s :=
  (NormalizedRealWaves.pairedMetricField_spin amplitude τ κ lam μ s).symm

theorem complexInverseField_ofReal (s : ℝ) :
    complexInverseField amplitude τ κ lam μ (s : ℂ) =
      NormalizedRealWaves.pairedInverseField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s :=
  (NormalizedRealWaves.pairedInverseField_spin amplitude τ κ lam μ s).symm

theorem analyticAt_complex_nativeJet_joint (r : ℕ) (x : Point) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z : JointPartials.Joint => nativeJet
      (complexMetricField amplitude τ κ lam μ z.1)
      (complexInverseField amplitude τ κ lam μ z.1) r z.2 v) (0, x) := by
  let a₂ := pairedParameters amplitude
  let τ₂ := pairedFrequency τ
  let k₂ := MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a))
  let p₂ := MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a))
  have hu : FiniteNativeVariation.lineMap (fun _ : ι ⊕ ι => (1 : ℂ)) (0, x) ∈
      FiniteWaveFamily.domain a₂ τ₂ k₂ p₂ := by
    simpa only [FiniteNativeVariation.lineMap, parameterLine_zero] using
      FiniteWaveFamily.zero_mem_domain a₂ τ₂ k₂ p₂ x
  have h := FiniteNativeVariation.analyticAt_nativeJet_line a₂ τ₂ k₂ p₂
    (fun _ => 1) (0, x) hu r v
  exact h

theorem analyticAt_complex_nativeJet (r : ℕ) (x : Point) (v : Slots r → Index) :
    AnalyticAt ℂ (fun s : ℂ => nativeJet
      (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r x v) 0 :=
  (analyticAt_complex_nativeJet_joint amplitude τ κ lam μ r x v).comp
    (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)

theorem deriv_paired_native_eq_complex (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun s : ℝ => nativeJet
      (NormalizedRealWaves.pairedMetricField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s)
      (NormalizedRealWaves.pairedInverseField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s) r x v) 0 =
    deriv (fun s : ℂ => nativeJet
      (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r x v) 0 := by
  have h := (analyticAt_complex_nativeJet amplitude τ κ lam μ r x v).differentiableAt.hasDerivAt.comp_ofReal
  simpa only [complexMetricField_ofReal, complexInverseField_ofReal] using h.deriv

theorem deriv_complex_native_ordered (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun s : ℂ => nativeJet
      (complexMetricField amplitude τ κ lam μ s)
      (complexInverseField amplitude τ κ lam μ s) r x v) 0 =
    orderedPartial (coordinateWord v) (fun y => deriv (fun s : ℂ =>
      WaveMetricGeometry.weyl
        (complexMetricField amplitude τ κ lam μ s)
        (complexInverseField amplitude τ κ lam μ s) y
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) 0) x :=
  deriv_finite_native_ordered (pairedParameters amplitude) (pairedFrequency τ)
    (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
    (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
    (fun _ => 1) r x v

theorem deriv_paired_native_ordered (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun s : ℝ => nativeJet
      (NormalizedRealWaves.pairedMetricField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s)
      (NormalizedRealWaves.pairedInverseField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s) r x v) 0 =
    orderedPartial (coordinateWord v) (fun y => deriv (fun s : ℝ =>
      WaveMetricGeometry.weyl
        (NormalizedRealWaves.pairedMetricField amplitude τ
          (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s)
        (NormalizedRealWaves.pairedInverseField amplitude τ
          (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s) y
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) 0) x := by
  rw [deriv_paired_native_eq_complex, deriv_complex_native_ordered]
  apply congrArg (fun F : Point → ℂ => orderedPartial (coordinateWord v) F x)
  funext y
  exact (deriv_paired_native_eq_complex amplitude τ κ lam μ 0 y (curvatureSlots v)).symm

theorem analyticAt_paired_weyl_variation (x : Point) (a b c d : Index) :
    AnalyticAt ℂ (fun y => deriv (fun s : ℝ => WaveMetricGeometry.weyl
      (NormalizedRealWaves.pairedMetricField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s)
      (NormalizedRealWaves.pairedInverseField amplitude τ
        (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) s)
        y a b c d) 0) x := by
  let v : Slots 0 → Index := Sum.elim Fin.elim0 ![a, b, c, d]
  have h := JointPartials.analyticAt_parameterPartial
    (analyticAt_complex_nativeJet_joint amplitude τ κ lam μ 0 x v)
  have hs := h.comp (f := fun y : Point => ((0 : ℂ), y))
    (analyticAt_const.prod analyticAt_id)
  apply hs.congr
  exact Filter.Eventually.of_forall (fun y =>
    (deriv_paired_native_eq_complex amplitude τ κ lam μ 0 y v).symm)

end ProjectiveTwistorEinsteinGerms.PairedNativeJets
