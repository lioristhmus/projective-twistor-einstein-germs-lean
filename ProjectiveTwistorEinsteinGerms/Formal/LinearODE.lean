module

public import ProjectiveTwistorEinsteinGerms.Formal.Jacobi

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalLinearODE

open scoped BigOperators
open FormalJacobi (convolution convolution_congr coeff_action)

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {ι : Type*} [Fintype ι]

/-- Division by n+1 in the original commutative complex coefficient algebra. -/
def inverseSuccessor (R : Type*) [CommRing R] [Algebra ℂ R] (n : ℕ) : R :=
  algebraMap ℂ R (((n + 1 : ℕ) : ℂ)⁻¹)

theorem successor_inverse (n : ℕ) : (n + 1 : R) * inverseSuccessor R n = 1 := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [inverseSuccessor,← Nat.cast_add_one n,← map_natCast (algebraMap ℂ R) (n + 1),
    ← map_mul,mul_inv_cancel₀ hn,map_one]

theorem inverse_successor (n : ℕ) : inverseSuccessor R n * (n + 1 : R) = 1 := by
  rw [mul_comm,successor_inverse]

/-- Finite first-order coefficient recursion; no solution is an input field. -/
def coefficients (A : ι → ι → PowerSeries R) (v : ι → R) : ℕ → ι → R
  | 0 => v
  | n + 1 => fun i => - (inverseSuccessor R n *
      ∑ j, ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (A i j) * coefficients A v (n - k) j)
termination_by n => n
decreasing_by omega

theorem coefficients_zero (A : ι → ι → PowerSeries R) (v : ι → R) :
    coefficients A v 0 = v := by rw [coefficients]

theorem coefficients_step (A : ι → ι → PowerSeries R) (v : ι → R)
    (n : ℕ) (i : ι) :
    coefficients A v (n + 1) i =
      - (inverseSuccessor R n * convolution A (coefficients A v) n i) := by
  rw [coefficients]
  rfl

theorem coefficients_equation (A : ι → ι → PowerSeries R) (v : ι → R)
    (n : ℕ) (i : ι) :
    (n + 1 : R) * coefficients A v (n + 1) i +
      convolution A (coefficients A v) n i = 0 := by
  rw [coefficients_step,mul_neg,← mul_assoc,successor_inverse,one_mul,neg_add_cancel]

theorem coefficients_unique (A : ι → ι → PowerSeries R) (v : ι → R)
    (a : ℕ → ι → R) (h0 : a 0 = v)
    (heq : ∀ (n : ℕ) (i : ι), (n + 1 : R) * a (n + 1) i + convolution A a n i = 0) :
    a = coefficients A v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa only [coefficients_zero] using h0
      | succ n =>
          funext i
          have hs : convolution A a n i = convolution A (coefficients A v) n i :=
            convolution_congr A a _ n i (fun m hm => ih m (by omega))
          have ha := heq n i
          rw [hs] at ha
          have hc := coefficients_equation A v n i
          have hm : (n + 1 : R) * a (n + 1) i =
              (n + 1 : R) * coefficients A v (n + 1) i :=
            add_right_cancel (ha.trans hc.symm)
          have hi := congrArg (fun z : R => inverseSuccessor R n * z) hm
          simpa only [← mul_assoc,inverse_successor,one_mul] using hi

def series (A : ι → ι → PowerSeries R) (v : ι → R) (i : ι) : PowerSeries R :=
  PowerSeries.mk (fun n => coefficients A v n i)

theorem series_coeff (A : ι → ι → PowerSeries R) (v : ι → R) (n : ℕ) (i : ι) :
    PowerSeries.coeff n (series A v i) = coefficients A v n i := by
  simp only [series,PowerSeries.coeff_mk]

omit [Algebra ℂ R] in
theorem coeff_derivative (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative f) =
      (n + 1 : R) * PowerSeries.coeff (n + 1) f := by
  rw [PowerSeries.coeff_derivative]
  ring

/-- The actual initialized first-order equation f' + A f = 0. -/
def IsSolution (A : ι → ι → PowerSeries R) (v : ι → R)
    (f : ι → PowerSeries R) : Prop :=
  (∀ i, PowerSeries.coeff 0 (f i) = v i) ∧
  (∀ i, PowerSeries.derivative (f i) + ∑ j, A i j * f j = 0)

theorem series_equation (A : ι → ι → PowerSeries R) (v : ι → R) (i : ι) :
    PowerSeries.derivative (series A v i) + ∑ j, A i j * series A v j = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_add,coeff_derivative,coeff_action,map_zero]
  simpa only [series_coeff] using coefficients_equation A v n i

theorem series_isSolution (A : ι → ι → PowerSeries R) (v : ι → R) :
    IsSolution A v (series A v) := by
  refine ⟨?_,series_equation A v⟩
  intro i
  rw [series_coeff,coefficients_zero]

theorem isSolution_unique (A : ι → ι → PowerSeries R) (v : ι → R)
    (f : ι → PowerSeries R) (hf : IsSolution A v f) : f = series A v := by
  have heq := coefficients_unique A v (fun n i => PowerSeries.coeff n (f i))
    (funext hf.1) (fun n i => by
      have hn := congrArg (PowerSeries.coeff n) (hf.2 i)
      simpa only [map_add,map_zero,coeff_derivative,coeff_action] using hn)
  funext i
  apply PowerSeries.ext
  intro n
  simpa only [series_coeff] using congrFun (congrFun heq n) i

theorem existsUnique_solution (A : ι → ι → PowerSeries R) (v : ι → R) :
    ∃! f : ι → PowerSeries R, IsSolution A v f :=
  ⟨series A v,series_isSolution A v,fun f hf => isSolution_unique A v f hf⟩

end ProjectiveTwistorEinsteinGerms.FormalLinearODE
