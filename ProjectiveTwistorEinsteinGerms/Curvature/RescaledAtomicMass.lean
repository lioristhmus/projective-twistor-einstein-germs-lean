module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedTransferProduct
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.RescaledAtomicMass

open FixedTangent Spinor ABCRawRestoration FullTensorHermitianNorm FixedValenceAtomicMass
open OrderedLinearBudget OrderedTransferProduct
open scoped BigOperators

theorem mass_eq_weighted {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : ABCAtomicMass.Blocks p q n m) :
    ABCAtomicMass.mass B = weightedMass (atomicMass B.1) (atomicMass B.2.1) (atomicMass B.2.2) := rfl

/-- Rescale the SAME three original fixed-valence infimum masses.
No norm instance, atom, input valence or raw inclusion is changed. -/
def gamma {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B : ABCAtomicMass.Blocks p q n m) : ℝ := rescale r (ABCAtomicMass.mass B)

theorem gamma_nonneg {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B : ABCAtomicMass.Blocks p q n m) : 0 ≤ gamma r B :=
  rescale_nonneg r _ (ABCAtomicMass.mass_nonneg B)

theorem gamma_zero {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ) :
    gamma r (0 : ABCAtomicMass.Blocks p q n m) = 0 := by
  simp only [gamma, ABCAtomicMass.mass_zero, rescale, mul_zero]

theorem gamma_eq_zero_iff {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B : ABCAtomicMass.Blocks p q n m) : gamma r B = 0 ↔ B = 0 := by
  have hw : 4 * (PInfinity / P r) ≠ 0 :=
    (mul_pos (by norm_num) (div_pos PInfinity_pos (P_pos r))).ne'
  constructor
  · intro h
    change 4 * (PInfinity / P r) * ABCAtomicMass.mass B = 0 at h
    exact (ABCAtomicMass.mass_eq_zero_iff B).mp ((mul_eq_zero.mp h).resolve_left hw)
  · rintro rfl
    exact gamma_zero r

theorem gamma_add_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B C : ABCAtomicMass.Blocks p q n m) : gamma r (B + C) ≤ gamma r B + gamma r C := by
  unfold gamma
  calc
    _ ≤ rescale r (ABCAtomicMass.mass B + ABCAtomicMass.mass C) :=
      rescale_mono r (ABCAtomicMass.mass_add_le B C)
    _ = _ := by unfold rescale; ring

theorem gamma_smul {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ) (z : ℂ)
    (B : ABCAtomicMass.Blocks p q n m) : gamma r (z • B) = ‖z‖ * gamma r B := by
  unfold gamma
  rw [ABCAtomicMass.mass_smul, rescale_mul]

theorem four_mass_le_gamma {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B : ABCAtomicMass.Blocks p q n m) : 4 * ABCAtomicMass.mass B ≤ gamma r B :=
  rescale_dominates r _ (ABCAtomicMass.mass_nonneg B)

/-- Original ordered-component Hermitian output and original raw lower
restorations. The same valence premise as the existing mass theorem is retained. -/
theorem norm_assemble_le_gamma {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (B : ABCAtomicMass.Blocks p q n m)
    (hvalence : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4)
    (U : ∀ i : Fin a, MixedInput ℂ (p i) (q i)) :
    ‖outerTensor (n + 1) (m + 1) (ABCAtomicMass.assemble B U)‖ ≤
      gamma r B * ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  exact (ABCAtomicMass.norm_assemble_le_four_mass B hvalence U).trans
    (mul_le_mul_of_nonneg_right (four_mass_le_gamma r B)
      (Finset.prod_nonneg fun i _ => fullNorm_nonneg (p i) (q i) (U i)))

/-- These are explicitly conditional applications to actual coefficient
spaces. Their raw-transfer premises are still open for the original Q recursion. -/
theorem gamma_linear_of_raw {a b : ℕ} {p q : Fin a → ℕ} {s t : Fin b → ℕ}
    {n m k l : ℕ} (r : ℕ) (B : ABCAtomicMass.Blocks p q n m)
    (D : ABCAtomicMass.Blocks s t k l)
    (h : ABCAtomicMass.mass D ≤ c (r + 1) * ABCAtomicMass.mass B) :
    gamma (r + 1) D ≤ gamma r B :=
  linear_renormalization_bound r _ _ h

theorem gamma_nonlinear_of_raw {a b d : ℕ} {p q : Fin a → ℕ} {s t : Fin b → ℕ}
    {u v : Fin d → ℕ} {n m k l i j : ℕ} (r order : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (B : ABCAtomicMass.Blocks p q n m) (C : ABCAtomicMass.Blocks s t k l)
    (D : ABCAtomicMass.Blocks u v i j)
    (h : ABCAtomicMass.mass D ≤
      K / ((order + 1 : ℕ) : ℝ) * ABCAtomicMass.mass B * ABCAtomicMass.mass C) :
    gamma (r + 1) D ≤ K / (4 * ((order + 1 : ℕ) : ℝ)) * gamma r B * gamma order C :=
  nonlinear_renormalization_bound r order K _ _ _ hK
    (ABCAtomicMass.mass_nonneg B) (ABCAtomicMass.mass_nonneg C) h

end ProjectiveTwistorEinsteinGerms.RescaledAtomicMass
end
