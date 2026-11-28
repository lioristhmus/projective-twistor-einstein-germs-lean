module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Universal finite-input Jacobi coefficient polynomials

Each fixed solution coefficient is the evaluation of a single complex
multivariable polynomial. The variables are a finite matrix-coefficient prefix
and the initial velocity. No field assumption is made on the evaluation ring.
This precedes the radial-curvature and spatial-metric bridges in Appendix A.4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

variable {ι : Type*} [Fintype ι]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The finitely many matrix-prefix and velocity input coordinates. -/
abbrev Input (ι : Type*) (n : ℕ) := (Fin n × ι × ι) ⊕ ι

instance instFintypeInput (n : ℕ) : Fintype (Input ι n) :=
  inferInstanceAs (Fintype ((Fin n × ι × ι) ⊕ ι))

def universalMatrix (n : ℕ) (i j : ι) : PowerSeries (MvPolynomial (Input ι n) ℂ) :=
  PowerSeries.mk (fun k => if h : k < n then
    MvPolynomial.X (Sum.inl (⟨k, h⟩, i, j)) else 0)

def universalVelocity (n : ℕ) (i : ι) : MvPolynomial (Input ι n) ℂ :=
  MvPolynomial.X (Sum.inr i)

def inputValues (n : ℕ) (K : ι → ι → PowerSeries R) (v : ι → R) : Input ι n → R
  | .inl (k, i, j) => PowerSeries.coeff k.val (K i j)
  | .inr i => v i

/-- A literal finite-variable polynomial, uniformly independent of the evaluation algebra. -/
def universalCoefficientPolynomial (n : ℕ) (i : ι) : MvPolynomial (Input ι n) ℂ :=
  coefficients (universalMatrix n) (universalVelocity n) n i

omit [Fintype ι] in
theorem eval_universalMatrix_coeff (n : ℕ) (K : ι → ι → PowerSeries R)
    (v : ι → R) (k : ℕ) (hk : k < n) (i j : ι) :
    PowerSeries.coeff k
      (PowerSeries.map (MvPolynomial.aeval (inputValues n K v)).toRingHom
        (universalMatrix n i j)) = PowerSeries.coeff k (K i j) := by
  rw [PowerSeries.coeff_map]
  change MvPolynomial.aeval (inputValues n K v)
    (PowerSeries.coeff k (universalMatrix n i j)) = PowerSeries.coeff k (K i j)
  rw [universalMatrix, PowerSeries.coeff_mk, dite_eq_left hk, MvPolynomial.aeval_X]
  rfl

omit [Fintype ι] in
theorem eval_universalVelocity (n : ℕ) (K : ι → ι → PowerSeries R)
    (v : ι → R) (i : ι) :
    MvPolynomial.aeval (inputValues n K v) (universalVelocity n i) = v i := by
  rw [universalVelocity, MvPolynomial.aeval_X]
  rfl

theorem universalCoefficientPolynomial_evaluates (n : ℕ) (i : ι)
    (K : ι → ι → PowerSeries R) (v : ι → R) :
    MvPolynomial.aeval (inputValues n K v) (universalCoefficientPolynomial n i) =
      coefficients K v n i := by
  change (MvPolynomial.aeval (inputValues n K v)).toRingHom
    (coefficients (universalMatrix n) (universalVelocity n) n i) = coefficients K v n i
  rw [map_coefficients]
  have hv : (fun j => (MvPolynomial.aeval (inputValues n K v)).toRingHom
      (universalVelocity n j)) = v := by
    funext j
    exact eval_universalVelocity n K v j
  rw [hv]
  exact congrFun (coefficients_congr_prefix _ K v n
    (fun k hk a b => eval_universalMatrix_coeff n K v k hk a b)) i

end ProjectiveTwistorEinsteinGerms.FormalJacobi
