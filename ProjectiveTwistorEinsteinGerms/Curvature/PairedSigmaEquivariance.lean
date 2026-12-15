module

public import ProjectiveTwistorEinsteinGerms.Curvature.LorentzWavePair

/-!
# Full complex sigma-equivariance of the same actual paired wave metric

Both chiral terms are transformed by the existing wave_sigma formula. The
coordinate x remains independently complex; no continuation from its real
slice is assumed. The inverse statement concerns the same ordinary matrix
inverse on its actual determinant domain. Invariance of the additional
Gram--Schmidt admissibility domain is a separate statement, not asserted here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedSigmaEquivariance

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate
open scoped BigOperators

theorem wave_positive_sigma (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (a b : Index) :
    wave amplitude τ k p (sigma x) a b =
      conj (wave (conj amplitude) (-τ) (sigma k) (sigma p) x a.swap b.swap) := by
  simpa [sigma_sigma] using
    wave_sigma (conj amplitude) (-τ) (sigma k) (sigma p) x a b

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem pairedMetric_expansion (c : ι → ℂ) (x : Point) (a b : Index) :
    pairedMetric amplitude τ k p c x a b = metric a b +
      ∑ j, (c j * wave (amplitude j) (τ j) (k j) (p j) x a b +
        conj (c j) * wave (conj (amplitude j)) (-τ j) (sigma (k j)) (sigma (p j)) x a b) := by
  unfold pairedMetric FiniteWaveFamily.metric
  rw [Fintype.sum_sum_type]
  simp only [pairedParameters, pairedFrequency, pairedCovectors,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

theorem pairedMetric_sigma (c : ι → ℂ) (x : Point) :
    pairedMetric amplitude τ k p c (sigma x) =
      sigmaMatrix (pairedMetric amplitude τ k p c x) := by
  ext a b
  change pairedMetric amplitude τ k p c (sigma x) a b =
    conj (pairedMetric amplitude τ k p c x a.swap b.swap)
  rw [pairedMetric_expansion amplitude τ k p c (sigma x) a b,
    pairedMetric_expansion amplitude τ k p c x a.swap b.swap]
  have hplus (j : ι) : wave (amplitude j) (τ j) (k j) (p j) (sigma x) a b =
      conj (wave (conj (amplitude j)) (-τ j) (sigma (k j)) (sigma (p j)) x a.swap b.swap) :=
    wave_positive_sigma (amplitude j) (τ j) (k j) (p j) x a b
  have hminus (j : ι) :
      wave (conj (amplitude j)) (-τ j) (sigma (k j)) (sigma (p j)) (sigma x) a b =
        conj (wave (amplitude j) (τ j) (k j) (p j) x a.swap b.swap) :=
    wave_sigma (amplitude j) (τ j) (k j) (p j) x a b
  have hcc (z : ℂ) : conj (conj z) = z := by simp
  have hm : conj (metric a.swap b.swap) = metric a b :=
    congrFun (congrFun sigmaMatrix_metric a) b
  simp only [hplus, hminus, map_add, map_sum, map_mul, hcc, hm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
theorem sigmaMatrix_det (M : Matrix Index Index ℂ) : (sigmaMatrix M).det = conj M.det := by
  let e : Index ≃ Index := Equiv.prodComm SpinIndex SpinIndex
  change ((starRingEnd ℂ).mapMatrix (Matrix.reindex e e M)).det = conj M.det
  rw [← (starRingEnd ℂ).map_det, Matrix.det_reindex_self]

theorem pairedDomain_sigma (c : ι → ℂ) (x : Point) :
    (c, sigma x) ∈ pairedDomain amplitude τ k p ↔ (c, x) ∈ pairedDomain amplitude τ k p := by
  change (pairedMetric amplitude τ k p c (sigma x)).det ≠ 0 ↔
    (pairedMetric amplitude τ k p c x).det ≠ 0
  rw [pairedMetric_sigma, sigmaMatrix_det]
  constructor
  · intro h hz
    apply h
    rw [hz, map_zero]
  · intro h hz
    apply h
    have he := congrArg conj hz
    simpa using he

theorem pairedInverse_sigma (c : ι → ℂ) (x : Point)
    (hu : (c, x) ∈ pairedDomain amplitude τ k p) :
    pairedInverse amplitude τ k p c (sigma x) =
      sigmaMatrix (pairedInverse amplitude τ k p c x) := by
  have huσ := (pairedDomain_sigma amplitude τ k p c x).mpr hu
  have hi := FiniteWaveFamily.inverse_on_domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters c, x) hu
  have hs := FiniteWaveFamily.inverse_on_domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters c, sigma x) huσ
  have hir : pairedMetric amplitude τ k p c x * pairedInverse amplitude τ k p c x = 1 := hi.1
  have hsl : pairedInverse amplitude τ k p c (sigma x) * pairedMetric amplitude τ k p c (sigma x) = 1 := hs.2
  have hr : pairedMetric amplitude τ k p c (sigma x) *
      sigmaMatrix (pairedInverse amplitude τ k p c x) = 1 := by
    rw [pairedMetric_sigma, ← sigmaMatrix_mul, hir, sigmaMatrix_one]
  exact left_inv_eq_right_inv hsl hr

end ProjectiveTwistorEinsteinGerms.PairedSigmaEquivariance
