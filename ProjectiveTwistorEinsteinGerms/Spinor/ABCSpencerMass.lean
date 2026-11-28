module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCSpencerMass

open FixedTangent Spinor FixedValenceDiagram FixedValenceAtomicMass
open ABCAtomicMass ActualABCAssembly

/-- Exactly the three original Spencer coefficients, on the original
fixed-valence diagram spans. The actual operator identity on raw tensors
is MInputABCImageAction.MInput_ABC_scaling. -/
def scale {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) : Blocks p q n m :=
  ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) • B.1,
   (((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) • B.2.1,
   ((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
     (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) • B.2.2)

theorem mass_scale {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) :
    mass (scale B) =
      2 * ‖((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)‖ * atomicMass B.1 +
      2 * ‖((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)‖ * atomicMass B.2.1 +
      ‖(((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)‖ * atomicMass B.2.2 := by
  change 2 * atomicMass ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) • B.1) +
    2 * atomicMass ((((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) • B.2.1) +
    atomicMass (((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
      (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) • B.2.2) = _
  rw [atomicMass_smul, atomicMass_smul, atomicMass_smul]
  ring

/-- Evaluation is the SAME explicit coefficient-scaled raw ABC family,
on every full input, retaining every original ordered factor. -/
theorem assemble_scale {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i : Fin a, MixedInput ℂ (p i) (q i)) :
    assemble (scale B) U =
      restoreA n m ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) • B.1.val U) +
      restoreB n m ((((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) • B.2.1.val U) +
      restoreC n m (((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) • B.2.2.val U) := rfl

private theorem upper_norm_le (N : ℕ) : ‖(N : ℂ) / ((N : ℂ) + 1)‖ ≤ 1 := by
  have he : (N : ℂ) / ((N : ℂ) + 1) = (N : ℂ) / ((N + 1 : ℕ) : ℂ) := by
    simp only [Nat.cast_add, Nat.cast_one]
  rw [he, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr
  exact_mod_cast Nat.le_succ N

private theorem lower_norm_le (N M : ℕ) (h : 5 ≤ N * M) :
    ‖(N : ℂ) * (M : ℂ) / ((N : ℂ) * (M : ℂ) - 1)‖ ≤ (5 : ℝ) / 4 := by
  have h1 : 1 ≤ N * M := by omega
  have he : (N : ℂ) * (M : ℂ) / ((N : ℂ) * (M : ℂ) - 1) =
      ((N * M : ℕ) : ℂ) / ((N * M - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub h1]
    simp only [Nat.cast_mul, Nat.cast_one]
  rw [he, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hp : (0 : ℝ) < ((N * M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N * M - 1)
  apply (div_le_iff₀ hp).mpr
  have hr : (5 : ℝ) ≤ ((N * M : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith

/-- Original weights (2,2,1), BOTH original atomic infima, and the
physical Spencer factor. No arity or derivative-order loss is inserted. -/
theorem mass_le_five_four {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : 5 ≤ (n + 1) * (m + 1)) (B : Blocks p q n m) :
    mass (scale B) ≤ (5 / 4 : ℝ) * mass B := by
  have hA := mul_le_mul_of_nonneg_right (upper_norm_le (n + 1)) (atomicMass_nonneg B.1)
  have hB := mul_le_mul_of_nonneg_right (upper_norm_le (m + 1)) (atomicMass_nonneg B.2.1)
  have hC := mul_le_mul_of_nonneg_right (lower_norm_le (n + 1) (m + 1) h) (atomicMass_nonneg B.2.2)
  rw [mass_scale]
  unfold mass
  nlinarith [atomicMass_nonneg B.1, atomicMass_nonneg B.2.1]

theorem bound_preserved {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : 5 ≤ (n + 1) * (m + 1)) (B : Blocks p q n m) (K : ℝ) (hB : mass B ≤ K) :
    mass (scale B) ≤ (5 / 4 : ℝ) * K :=
  (mass_le_five_four h B).trans (mul_le_mul_of_nonneg_left hB (by norm_num))

end ProjectiveTwistorEinsteinGerms.ABCSpencerMass
end
