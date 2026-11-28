module

public import ProjectiveTwistorEinsteinGerms.Curvature.PhysicalFrame
public import ProjectiveTwistorEinsteinGerms.Spinor.CoherentPowers

/-!
# The original coherent polarization in actual physical time gauge

The denominator is evaluated on the normalized Hermitian time vector. The
gauge changes the metric wave but preserves its actual linearized curvature.
No nonlinear Einstein existence or perturbed orthonormal frame is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TimeGauge

open FixedTangent PlaneWaves PhysicalFrame ComplexConjugate
open scoped BigOperators

def kappa (z : ℂ) (a : SpinIndex) : ℂ := z ^ a.val

theorem kappa_original (z : ℂ) (a : SpinIndex) :
    kappa z a = Spinor.kappaCovector z (Spinor.basisVector ℂ a) :=
  (Spinor.kappaCovector_basis z a).symm

def lambda (z : ℂ) (a : SpinIndex) : ℂ := conj (kappa z a)

def mu (a : SpinIndex) : ℂ := if a = 1 then 1 else 0

def nullCovector (z : ℂ) : Covector := spinCovector (kappa z) (lambda z)

def polarization (z : ℂ) : Covector := spinCovector (kappa z) mu

def denominator (z : ℂ) : ℂ := 1 + z * conj z

theorem denominator_eq_real (z : ℂ) :
    denominator z = ((1 + Complex.normSq z : ℝ) : ℂ) := by
  simp [denominator, Complex.mul_conj]

theorem denominator_re_pos (z : ℂ) : 0 < (denominator z).re := by
  rw [denominator_eq_real]
  change 0 < 1 + Complex.normSq z
  have h := Complex.normSq_nonneg z
  linarith

theorem denominator_ne_zero (z : ℂ) : denominator z ≠ 0 := by
  intro h
  have hp := denominator_re_pos z
  rw [h] at hp
  exact (lt_irrefl 0) hp

theorem phase_null_raw_time (z : ℂ) :
    phase (nullCovector z) (rawFrame 0) = denominator z := by
  norm_num [phase, nullCovector, spinCovector, kappa, lambda, rawFrame,
    denominator, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem phase_polarization_raw_time (z : ℂ) :
    phase (polarization z) (rawFrame 0) = z := by
  norm_num [phase, polarization, spinCovector, kappa, mu, rawFrame,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem halfRoot_ne_zero : halfRoot ≠ 0 := by
  intro h
  have hs := halfRoot_sq
  rw [h] at hs
  norm_num at hs

theorem phase_frame (q : Covector) (j : Fin 4) :
    phase q (frame j) = halfRoot * phase q (rawFrame j) := by
  unfold phase frame
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem phase_null_time (z : ℂ) :
    phase (nullCovector z) (frame 0) = halfRoot * denominator z := by
  rw [phase_frame, phase_null_raw_time]

theorem phase_null_time_ne_zero (z : ℂ) : phase (nullCovector z) (frame 0) ≠ 0 := by
  rw [phase_null_time]
  exact mul_ne_zero halfRoot_ne_zero (denominator_ne_zero z)

theorem phase_polarization_time (z : ℂ) :
    phase (polarization z) (frame 0) = halfRoot * z := by
  rw [phase_frame, phase_polarization_raw_time]

def beta (z : ℂ) : ℂ := z / denominator z

theorem beta_physical_time (z : ℂ) :
    beta z = phase (polarization z) (frame 0) / phase (nullCovector z) (frame 0) := by
  rw [phase_polarization_time, phase_null_time]
  unfold beta
  field_simp [halfRoot_ne_zero, denominator_ne_zero z]

def gaugedMu (z : ℂ) (a : SpinIndex) : ℂ := mu a - beta z * lambda z a

def gaugedPolarization (z : ℂ) : Covector :=
  fun a => polarization z a - beta z * nullCovector z a

theorem gaugedPolarization_spin (z : ℂ) :
    gaugedPolarization z = spinCovector (kappa z) (gaugedMu z) := by
  funext a
  simp only [gaugedPolarization, polarization, nullCovector, spinCovector, gaugedMu]
  ring

theorem determinant_original (z : ℂ) : determinant (lambda z) mu = 1 := by
  norm_num [determinant, lambda, kappa, mu]

theorem determinant_gauge (lam m : SpinIndex → ℂ) (b : ℂ) :
    determinant lam (fun a => m a - b * lam a) = determinant lam m := by
  unfold determinant
  ring

theorem determinant_gaugedMu (z : ℂ) : determinant (lambda z) (gaugedMu z) = 1 := by
  change determinant (lambda z) (fun a => mu a - beta z * lambda z a) = 1
  rw [determinant_gauge, determinant_original]

theorem phase_sub_mul (q r : Covector) (b : ℂ) (x : Point) :
    phase (fun a => q a - b * r a) x = phase q x - b * phase r x := by
  unfold phase
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem phase_gauged_raw_time (z : ℂ) :
    phase (gaugedPolarization z) (rawFrame 0) = 0 := by
  change phase (fun a => polarization z a - beta z * nullCovector z a) (rawFrame 0) = 0
  rw [phase_sub_mul, phase_polarization_raw_time, phase_null_raw_time]
  unfold beta
  rw [div_mul_cancel₀ _ (denominator_ne_zero z), sub_self]

theorem phase_gauged_time (z : ℂ) : phase (gaugedPolarization z) (frame 0) = 0 := by
  rw [phase_frame, phase_gauged_raw_time, mul_zero]

theorem nullCovector_null (z : ℂ) : pairing (nullCovector z) (nullCovector z) = 0 :=
  spin_null (kappa z) (lambda z)

theorem gaugedPolarization_null (z : ℂ) :
    pairing (gaugedPolarization z) (gaugedPolarization z) = 0 := by
  rw [gaugedPolarization_spin]
  exact spin_null (kappa z) (gaugedMu z)

theorem gaugedPolarization_transverse (z : ℂ) :
    pairing (nullCovector z) (gaugedPolarization z) = 0 := by
  rw [gaugedPolarization_spin]
  exact spin_pairing_zero (kappa z) (lambda z) (gaugedMu z)

theorem wedge_gauge (k p : Covector) (b : ℂ) (a c : Index) :
    wedge k (fun i => p i - b * k i) a c = wedge k p a c := by
  unfold wedge
  ring

theorem wedge_gaugedPolarization (z : ℂ) (a b : Index) :
    wedge (nullCovector z) (gaugedPolarization z) a b =
      wedge (nullCovector z) (polarization z) a b :=
  wedge_gauge _ _ _ _ _

theorem linear_curvature_gauge (amplitude : ℂ) (τ : ℝ) (k p : Covector) (b : ℂ)
    (x : Point) (a c d e : Index) :
    CoordinateCurvature.linear (hessian amplitude τ k (fun i => p i - b * k i) x) a c d e =
      CoordinateCurvature.linear (hessian amplitude τ k p x) a c d e := by
  simp only [linear_wave, wedge_gauge]

theorem linear_curvature_gaugedPolarization (amplitude : ℂ) (τ : ℝ) (z : ℂ)
    (x : Point) (a b c d : Index) :
    CoordinateCurvature.linear (hessian amplitude τ (nullCovector z) (gaugedPolarization z) x)
        a b c d =
      CoordinateCurvature.linear (hessian amplitude τ (nullCovector z) (polarization z) x)
        a b c d :=
  linear_curvature_gauge amplitude τ _ _ _ x a b c d

end ProjectiveTwistorEinsteinGerms.TimeGauge
