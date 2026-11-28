module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelTransport
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelMetric

open FixedTangent FormalNormalMetric FormalRadialization FormalParallelTransport
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def radialMetric (g : Metric R) : TimeMatrix R := fun i j => radial (g i j)

section Calculus
omit [Algebra ℂ R]

theorem derivative_mul (A B : TimeMatrix R) :
    derivative (A * B) = derivative A * B + A * derivative B := by
  funext i j
  change PowerSeries.derivative (∑ k : Index, A i k * B k j) =
    (∑ k : Index, PowerSeries.derivative (A i k) * B k j) +
      ∑ k : Index, A i k * PowerSeries.derivative (B k j)
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem derivative_transpose (A : TimeMatrix R) :
    derivative A.transpose = (derivative A).transpose := rfl

end Calculus

theorem radialMetric_initial (g : Metric R) (hg : IsMarkedMetric g) :
    (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
      (radialMetric g) = eta := by
  funext i j
  change PowerSeries.constantCoeff (radial (g i j)) = eta i j
  rw [radial_constant]
  unfold eta
  exact congrArg MvPowerSeries.C (congrArg (fun M : Matrix Index Index R => M i j) hg.2)

/-- The actual metric-compatibility equation along the same radial curve. -/
theorem radialMetric_equation (g : Metric R) (hg : IsMarkedMetric g) :
    derivative (radialMetric g) =
      (connection g).transpose * radialMetric g + radialMetric g * connection g := by
  funext i k
  change PowerSeries.derivative (radial (g i k)) =
    (∑ a : Index, connection g a i * radial (g a k)) +
      ∑ a : Index, radial (g i a) * connection g a k
  calc
    _ = ∑ j : Index, ∑ a : Index,
        PowerSeries.C (MvPowerSeries.X j) *
          (radial (g i a) * radial (christoffel g a j k) +
            radial (g k a) * radial (christoffel g a j i)) := by
      rw [derivative_radial]
      apply Finset.sum_congr rfl
      intro j _
      rw [metric_compatibility g hg i j k,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_add,map_mul,map_mul]
    _ = _ := by
      rw [Finset.sum_comm,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [connection_apply,connection_apply,Finset.sum_mul,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg.1 k a]
      ring

/-- Constancy proved by the actual derivative coefficients and complex integer units. -/
theorem derivative_zero_constant (f : PowerSeries (Series R))
    (hf : PowerSeries.derivative f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_C]
  | succ n =>
      have hn := congrArg (PowerSeries.coeff n) hf
      rw [PowerSeries.coeff_derivative,map_zero] at hn
      have hi := congrArg (fun z : Series R => z * FormalLinearODE.inverseSuccessor (Series R) n) hn
      have hz : PowerSeries.coeff (n + 1) f = 0 := by
        simpa only [mul_assoc,FormalLinearODE.successor_inverse,mul_one,zero_mul] using hi
      rw [hz]
      simp only [PowerSeries.coeff_C,Nat.succ_ne_zero,ite_false]

def energy (g : Metric R) : TimeMatrix R :=
  (transport g).transpose * radialMetric g * transport g

theorem energy_derivative (g : Metric R) (hg : IsMarkedMetric g) :
    derivative (energy g) = 0 := by
  have hneg (A : TimeMatrix R) : (-A).transpose = -A.transpose := rfl
  have hp : derivative (transport g) = -(connection g * transport g) :=
    eq_neg_of_add_eq_zero_left (transport_equation g)
  unfold energy
  rw [derivative_mul,derivative_mul,derivative_transpose,hp,radialMetric_equation g hg,
    hneg,Matrix.transpose_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  abel

theorem energy_initial (g : Metric R) (hg : IsMarkedMetric g) :
    (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
      (energy g) = eta := by
  unfold energy
  rw [map_mul,map_mul]
  change ((PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
    (transport g)).transpose *
      (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix (radialMetric g) *
        (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix (transport g) = eta
  rw [transport_initial,radialMetric_initial g hg,Matrix.transpose_one]
  have h (E : Matrix Index Index (Series R)) : (1 : Matrix Index Index (Series R)) * E * 1 = E := by
    rw [one_mul,mul_one]
  exact h eta

/-- The constructed parallel initial frame preserves the original complex bilinear metric. -/
theorem transport_preserves_metric (g : Metric R) (hg : IsMarkedMetric g) :
    (transport g).transpose * radialMetric g * transport g =
      (PowerSeries.C : Series R →+* PowerSeries (Series R)).mapMatrix eta := by
  have hd := energy_derivative g hg
  have h0 := energy_initial g hg
  funext i j
  change energy g i j = PowerSeries.C (eta i j)
  rw [derivative_zero_constant (energy g i j)
    (congrArg (fun M : TimeMatrix R => M i j) hd)]
  exact congrArg PowerSeries.C (congrArg (fun M : Metric R => M i j) h0)

def reverseTransport (g : Metric R) : TimeMatrix R := (transport g)⁻¹

theorem transport_determinant_isUnit (g : Metric R) : IsUnit (transport g).det := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,transport_initial,Matrix.det_one]
  exact isUnit_one

theorem transport_mul_reverse (g : Metric R) : transport g * reverseTransport g = 1 :=
  Matrix.mul_nonsing_inv (transport g) (transport_determinant_isUnit g)

theorem reverse_mul_transport (g : Metric R) : reverseTransport g * transport g = 1 :=
  Matrix.nonsing_inv_mul (transport g) (transport_determinant_isUnit g)

end ProjectiveTwistorEinsteinGerms.FormalParallelMetric
