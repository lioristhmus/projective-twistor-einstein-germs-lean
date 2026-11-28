module

public import ProjectiveTwistorEinsteinGerms.Amplitude.Algebra

/-!
# Actual finite amplitude restrictions

These are the quotient maps between the coefficient algebras used by the
finite source execution in Sections 5–6. No corrected geometry or cochain
inverse is assumed or constructed here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Amplitude

/-- The actual coefficient restriction `A_m → A_n` for `n ≤ m`. -/
def truncate {n m : ℕ} (h : n ≤ m) : JetAlgebra m →ₐ[ℂ] JetAlgebra n :=
  AdjoinRoot.mapAlgHom (AlgHom.id ℂ ℂ) (vanishingPolynomial m)
    (vanishingPolynomial n) (by
      change vanishingPolynomial n ∣ (vanishingPolynomial m).map (RingHom.id ℂ)
      rw [Polynomial.map_id]
      exact pow_dvd_pow Polynomial.X (Nat.add_le_add_right h 1))

@[simp]
theorem truncate_parameter {n m : ℕ} (h : n ≤ m) :
    truncate h (parameter m) = parameter n := by
  simp [truncate, parameter, AdjoinRoot.mapAlgHom]

@[simp]
theorem truncate_refl (n : ℕ) : truncate (le_refl n) = AlgHom.id ℂ (JetAlgebra n) := by
  apply AdjoinRoot.algHom_ext
  change truncate (le_refl n) (parameter n) = parameter n
  exact truncate_parameter _

theorem truncate_comp {n m l : ℕ} (h : n ≤ m) (k : m ≤ l) :
    (truncate h).comp (truncate k) = truncate (h.trans k) := by
  apply AdjoinRoot.algHom_ext
  change truncate h (truncate k (parameter l)) = truncate (h.trans k) (parameter l)
  simp only [truncate_parameter]

/-- The adjacent reduction in the actual amplitude tower. -/
abbrev restriction (N : ℕ) : JetAlgebra (N + 1) →ₐ[ℂ] JetAlgebra N :=
  truncate (Nat.le_succ N)

@[simp]
theorem restriction_parameter (N : ℕ) :
    restriction N (parameter (N + 1)) = parameter N :=
  truncate_parameter (Nat.le_succ N)

/-- The highest amplitude class in `A_(N+1)`. -/
def highestGenerator (N : ℕ) : JetAlgebra (N + 1) :=
  parameter (N + 1) ^ (N + 1)

@[simp]
theorem restriction_highestGenerator (N : ℕ) :
    restriction N (highestGenerator N) = 0 := by
  simp only [highestGenerator, map_pow, restriction_parameter, parameter_pow_succ]

theorem parameter_mul_highestGenerator (N : ℕ) :
    parameter (N + 1) * highestGenerator N = 0 := by
  rw [highestGenerator, ← pow_succ', parameter_pow_succ]

end ProjectiveTwistorEinsteinGerms.Amplitude
