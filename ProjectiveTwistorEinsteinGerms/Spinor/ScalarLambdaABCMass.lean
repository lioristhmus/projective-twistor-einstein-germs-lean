module

public import ProjectiveTwistorEinsteinGerms.Spinor.ScalarTwoInputAtom
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCSpencerMass
public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerABCAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ScalarLambdaABCMass

open FixedTangent Spinor FixedValenceDiagram FixedValenceAtomicMass
open ScalarTwoInputAtom ActualABCAssembly DoubleLowerOutputProjection
open scoped BigOperators

/-- Explicit ORIGINAL C-only coefficient, on two distinct ordered
inputs. Lambda is still input zero, not a fixed coefficient. -/
def payload (γ : ℂ) (n m : ℕ) : ABCAtomicMass.Blocks (degrees n) (degrees m) n m :=
  (0, 0, γ • coefficient n m)

theorem mass_payload (γ : ℂ) (n m : ℕ) : ABCAtomicMass.mass (payload γ n m) ≤ ‖γ‖ := by
  rw [payload, DoubleLowerABCAssembly.C_only_mass, atomicMass_smul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (coefficient_mass_le_one n m) (norm_nonneg γ)

theorem assemble_payload (γ : ℂ) (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    ABCAtomicMass.assemble (payload γ n m) (inputs n m Λ T) =
      restoreC n m ((γ * Λ) • T) := by
  rw [payload, DoubleLowerABCAssembly.C_only_assemble]
  change (fun ab : SpinIndex × SpinIndex => lowerBoth n m (γ • (coefficient n m).val (inputs n m Λ T)) ab.1 ab.2) = _
  rw [coefficient_apply, smul_smul]
  rfl

/-- The exact (n+m)/6 coefficient derived from the ORIGINAL scalar
curvature matrices and coefficient-one free-index sum. -/
def curvature_payload (n m : ℕ) : ABCAtomicMass.Blocks (degrees n) (degrees m) n m :=
  payload (((n + m : ℕ) : ℂ) / 6) n m

theorem mass_curvature (n m : ℕ) :
    ABCAtomicMass.mass (curvature_payload n m) ≤ (((n + m : ℕ) : ℝ) / 6) := by
  calc
    _ ≤ ‖((n + m : ℕ) : ℂ) / 6‖ := mass_payload _ n m
    _ = _ := by
      rw [norm_div, Complex.norm_natCast]
      norm_num

/-- SAME weighted infimum mass and original three Spencer coefficients;
the physical degree-product gate is explicit. -/
theorem scaled_mass_curvature (n m : ℕ) (hprod : 5 ≤ (n + 1) * (m + 1)) :
    ABCAtomicMass.mass (ABCSpencerMass.scale (curvature_payload n m)) ≤
      (5 / 24 : ℝ) * ((n + m : ℕ) : ℝ) := by
  calc
    _ ≤ (5 / 4 : ℝ) * ABCAtomicMass.mass (curvature_payload n m) :=
      ABCSpencerMass.mass_le_five_four hprod _
    _ ≤ (5 / 4 : ℝ) * (((n + m : ℕ) : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left (mass_curvature n m) (by norm_num)
    _ = _ := by ring

theorem native_bound (r n m : ℕ) (hsum : n + m = 2 * r + 4)
    (hprod : 5 ≤ (n + 1) * (m + 1)) :
    ABCAtomicMass.mass (ABCSpencerMass.scale (curvature_payload n m)) ≤
      (5 / 6 : ℝ) * ((r + 1 : ℕ) : ℝ) := by
  have h := scaled_mass_curvature n m hprod
  rw [hsum] at h
  apply h.trans
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- Literal original positive native degrees, including r=0. -/
theorem positive_bound (r : ℕ) :
    ABCAtomicMass.mass (ABCSpencerMass.scale (curvature_payload (r + 4) r)) ≤
      (5 / 6 : ℝ) * ((r + 1 : ℕ) : ℝ) :=
  native_bound r (r + 4) r (by omega) (by nlinarith [Nat.zero_le r])

/-- Literal original negative native degrees; factors are not identified. -/
theorem negative_bound (r : ℕ) :
    ABCAtomicMass.mass (ABCSpencerMass.scale (curvature_payload r (r + 4))) ≤
      (5 / 6 : ℝ) * ((r + 1 : ℕ) : ℝ) :=
  native_bound r r (r + 4) (by omega) (by nlinarith [Nat.zero_le r])

end ProjectiveTwistorEinsteinGerms.ScalarLambdaABCMass
end
