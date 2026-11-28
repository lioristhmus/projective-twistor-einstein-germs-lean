module

public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal finite Jacobi equations over complex coefficient algebras

For a finite matrix of formal coefficient series, construct the vector solution
of `J'' + K J = 0`, with `J(0) = 0`, `J'(0) = v`. This is the coefficient-recursion
part of Appendix A.4. Identifying `K` with the completed radial curvature and
constructing a spatial formal metric are further obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {ι : Type*} [Fintype ι]

def denominator (n : ℕ) : ℕ := (n + 2) * (n + 1)

/-- Division by a fixed positive integer, via the given complex-algebra structure. -/
def inverseDenominator (R : Type*) [CommRing R] [Algebra ℂ R] (n : ℕ) : R :=
  algebraMap ℂ R ((denominator n : ℂ)⁻¹)

theorem denominator_inverse (n : ℕ) :
    (denominator n : R) * inverseDenominator R n = 1 := by
  have hd : (denominator n : ℂ) ≠ 0 := by
    exact_mod_cast (show denominator n ≠ 0 by simp [denominator])
  rw [inverseDenominator, ← map_natCast (algebraMap ℂ R) (denominator n),
    ← map_mul, mul_inv_cancel₀ hd, map_one]

theorem inverse_denominator (n : ℕ) :
    inverseDenominator R n * (denominator n : R) = 1 := by
  rw [mul_comm, denominator_inverse]

def convolution (K : ι → ι → PowerSeries R) (a : ℕ → ι → R) (n : ℕ) (i : ι) : R :=
  ∑ j, ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (K i j) * a (n - k) j

/-- Explicit recursion; no existence or inverse operation is assumed as a field. -/
def coefficients (K : ι → ι → PowerSeries R) (v : ι → R) : ℕ → ι → R
  | 0 => 0
  | 1 => v
  | n + 2 => fun i => - (inverseDenominator R n *
      ∑ j, ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (K i j) * coefficients K v (n - k) j)
termination_by n => n
decreasing_by omega

theorem coefficients_step (K : ι → ι → PowerSeries R) (v : ι → R) (n : ℕ) (i : ι) :
    coefficients K v (n + 2) i =
      - (inverseDenominator R n * convolution K (coefficients K v) n i) := by
  rw [coefficients]
  rfl

theorem coefficients_equation (K : ι → ι → PowerSeries R) (v : ι → R)
    (n : ℕ) (i : ι) :
    (denominator n : R) * coefficients K v (n + 2) i +
      convolution K (coefficients K v) n i = 0 := by
  rw [coefficients_step, mul_neg, ← mul_assoc, denominator_inverse, one_mul,
    neg_add_cancel]

omit [Algebra ℂ R] in
theorem convolution_congr (K : ι → ι → PowerSeries R) (a b : ℕ → ι → R)
    (n : ℕ) (i : ι) (h : ∀ m ≤ n, a m = b m) :
    convolution K a n i = convolution K b n i := by
  unfold convolution
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [h (n - k) (Nat.sub_le n k)]

theorem coefficients_unique (K : ι → ι → PowerSeries R) (v : ι → R)
    (a : ℕ → ι → R) (h0 : a 0 = 0) (h1 : a 1 = v)
    (heq : ∀ n i, (denominator n : R) * a (n + 2) i + convolution K a n i = 0) :
    a = coefficients K v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coefficients] using h0
    | succ n =>
      cases n with
      | zero =>
        change a 1 = coefficients K v 1
        simpa only [coefficients] using h1
      | succ n =>
        funext i
        have hs : convolution K a n i = convolution K (coefficients K v) n i :=
          convolution_congr K a _ n i (fun m hm => ih m (by omega))
        have ha := heq n i
        rw [hs] at ha
        have hc := coefficients_equation K v n i
        have hmul : (denominator n : R) * a (n + 2) i =
            (denominator n : R) * coefficients K v (n + 2) i :=
          add_right_cancel (ha.trans hc.symm)
        have hi := congrArg (fun z : R => inverseDenominator R n * z) hmul
        simpa only [← mul_assoc, inverse_denominator, one_mul] using hi

def series (K : ι → ι → PowerSeries R) (v : ι → R) (i : ι) : PowerSeries R :=
  PowerSeries.mk (fun n => coefficients K v n i)

@[simp]
theorem series_coeff (K : ι → ι → PowerSeries R) (v : ι → R) (n : ℕ) (i : ι) :
    PowerSeries.coeff n (series K v i) = coefficients K v n i := by
  simp only [series, PowerSeries.coeff_mk]

omit [Algebra ℂ R] in
theorem coeff_derivative_twice (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (PowerSeries.derivative f)) =
      (denominator n : R) * PowerSeries.coeff (n + 2) f := by
  simp only [PowerSeries.coeff_derivative, denominator, Nat.cast_mul, Nat.add_assoc,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

omit [Algebra ℂ R] in
theorem coeff_action (K : ι → ι → PowerSeries R) (f : ι → PowerSeries R)
    (n : ℕ) (i : ι) :
    PowerSeries.coeff n (∑ j, K i j * f j) =
      convolution K (fun m j => PowerSeries.coeff m (f j)) n i := by
  rw [map_sum]
  unfold convolution
  apply Finset.sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l : ℕ => PowerSeries.coeff k (K i j) * PowerSeries.coeff l (f j)) n

/-- The literal formal differential equation and its two initial conditions. -/
def IsSolution (K : ι → ι → PowerSeries R) (v : ι → R) (f : ι → PowerSeries R) : Prop :=
  (∀ i, PowerSeries.coeff 0 (f i) = 0) ∧
  (∀ i, PowerSeries.coeff 1 (f i) = v i) ∧
  (∀ i, PowerSeries.derivative (PowerSeries.derivative (f i)) + ∑ j, K i j * f j = 0)

theorem series_equation (K : ι → ι → PowerSeries R) (v : ι → R) (i : ι) :
    PowerSeries.derivative (PowerSeries.derivative (series K v i)) +
      ∑ j, K i j * series K v j = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_derivative_twice, coeff_action, map_zero]
  simpa only [series_coeff] using coefficients_equation K v n i

theorem series_isSolution (K : ι → ι → PowerSeries R) (v : ι → R) :
    IsSolution K v (series K v) := by
  refine ⟨?_, ?_, series_equation K v⟩
  · intro i
    simp only [series_coeff, coefficients, Pi.zero_apply]
  · intro i
    simp only [series_coeff, coefficients]

theorem isSolution_unique (K : ι → ι → PowerSeries R) (v : ι → R)
    (f : ι → PowerSeries R) (h : IsSolution K v f) : f = series K v := by
  have heq := coefficients_unique K v (fun n i => PowerSeries.coeff n (f i))
    (funext h.1) (funext h.2.1) (fun n i => by
      have hn := congrArg (PowerSeries.coeff n) (h.2.2 i)
      simpa only [map_add, map_zero, coeff_derivative_twice, coeff_action] using hn)
  funext i
  apply PowerSeries.ext
  intro n
  simpa only [series_coeff] using congrFun (congrFun heq n) i

theorem existsUnique_solution (K : ι → ι → PowerSeries R) (v : ι → R) :
    ∃! f : ι → PowerSeries R, IsSolution K v f :=
  ⟨series K v, series_isSolution K v, fun f hf => isSolution_unique K v f hf⟩

end ProjectiveTwistorEinsteinGerms.FormalJacobi
