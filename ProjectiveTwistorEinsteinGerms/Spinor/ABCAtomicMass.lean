module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRawRestoration
public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramAtomicNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCAtomicMass

open FixedTangent Spinor TensorProduct FixedValenceDiagram FixedValenceAtomicMass
open DiagramAtomicNorm FullTensorHermitianNorm ActualABCAssembly ABCRawRestoration
open scoped BigOperators

/-- Ambient ordered coefficient space of the three ACTUAL fixed-valence
diagram spans. Membership of the original Q recursion is a separate theorem. -/
abbrev Blocks {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :=
  diagramSpan p q n (m + 2) × diagramSpan p q (n + 2) m × diagramSpan p q n m

def mass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) : ℝ :=
  2 * atomicMass B.1 + 2 * atomicMass B.2.1 + atomicMass B.2.2

theorem mass_nonneg {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) :
    0 ≤ mass B := by
  unfold mass
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (atomicMass_nonneg B.1))
    (mul_nonneg (by norm_num) (atomicMass_nonneg B.2.1))) (atomicMass_nonneg B.2.2)

theorem mass_zero {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} :
    mass (0 : Blocks p q n m) = 0 := by
  simp [mass, atomicMass_zero]

theorem mass_add_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B C : Blocks p q n m) :
    mass (B + C) ≤ mass B + mass C := by
  have hA := atomicMass_add_le B.1 C.1
  have hB := atomicMass_add_le B.2.1 C.2.1
  have hC := atomicMass_add_le B.2.2 C.2.2
  change 2 * atomicMass (B.1 + C.1) + 2 * atomicMass (B.2.1 + C.2.1) +
    atomicMass (B.2.2 + C.2.2) ≤ mass B + mass C
  unfold mass
  linarith

theorem mass_smul {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (z : ℂ) (B : Blocks p q n m) :
    mass (z • B) = ‖z‖ * mass B := by
  change 2 * atomicMass (z • B.1) + 2 * atomicMass (z • B.2.1) +
    atomicMass (z • B.2.2) = ‖z‖ * mass B
  rw [atomicMass_smul, atomicMass_smul, atomicMass_smul]
  unfold mass
  ring

theorem mass_eq_zero_iff {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m) :
    mass B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have hA := atomicMass_nonneg B.1
    have hB := atomicMass_nonneg B.2.1
    have hC := atomicMass_nonneg B.2.2
    unfold mass at h
    have eA : atomicMass B.1 = 0 := by linarith
    have eB : atomicMass B.2.1 = 0 := by linarith
    have eC : atomicMass B.2.2 = 0 := by linarith
    exact Prod.ext ((atomicMass_eq_zero_iff B.1).mp eA)
      (Prod.ext ((atomicMass_eq_zero_iff B.2.1).mp eB) ((atomicMass_eq_zero_iff B.2.2).mp eC))
  · rintro rfl
    exact mass_zero

/-- Evaluation of the same actual coefficient maps, followed by their
original raw-lower inclusions. The two spin factors are never identified. -/
def assemble {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (B : Blocks p q n m)
    (U : ∀ i : Fin a, MixedInput ℂ (p i) (q i)) :
    (SpinIndex × SpinIndex) → MixedInput ℂ (n + 1) (m + 1) :=
  restoreA n m (B.1.val U) + restoreB n m (B.2.1.val U) + restoreC n m (B.2.2.val U)

/-- These edge bounds FOLLOW from the input/output valence budget.
They are not extra restrictions in the definition of a permitted atom. -/
theorem A_edges_le_one {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4) :
    edgeCount p q n (m + 2) ≤ 1 := by
  unfold edgeCount
  omega

theorem B_edges_le_one {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4) :
    edgeCount p q (n + 2) m ≤ 1 := by
  unfold edgeCount
  omega

theorem C_edges_le_two {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4) :
    edgeCount p q n m ≤ 2 := by
  unfold edgeCount
  omega

theorem diagramBound_le_two {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (h : edgeCount p q n m ≤ 2) : diagramBound p q n m ≤ 2 := by
  have he : (edgeCount p q n m : ℝ) ≤ 2 := by exact_mod_cast h
  unfold diagramBound
  calc
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    _ = 2 := Real.rpow_one _

theorem fullNorm_atomic_le_two {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) (h : edgeCount p q n m ≤ 2)
    (U : ∀ i : Fin a, MixedInput ℂ (p i) (q i)) :
    fullNorm n m (B.val U) ≤ 2 * atomicMass B * ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  apply (fullNorm_atomic_le B U).trans
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (diagramBound_le_two h) (atomicMass_nonneg B))
  exact Finset.prod_nonneg fun i _ => fullNorm_nonneg (p i) (q i) (U i)

/-- Full original ordered-component norm, controlled by the SAME weighted
infimum mass. The valence budget must still be derived for the actual Q list. -/
theorem norm_assemble_le_four_mass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m)
    (hvalence : (∑ i : Fin a, p i) + (∑ i : Fin a, q i) ≤ n + m + 4)
    (U : ∀ i : Fin a, MixedInput ℂ (p i) (q i)) :
    ‖outerTensor (n + 1) (m + 1) (assemble B U)‖ ≤
      4 * mass B * ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  let P : ℝ := ∏ i : Fin a, fullNorm (p i) (q i) (U i)
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => fullNorm_nonneg (p i) (q i) (U i)
  have hA := fullNorm_atomic_le_two B.1 (le_trans (A_edges_le_one hvalence) (by norm_num)) U
  have hB := fullNorm_atomic_le_two B.2.1 (le_trans (B_edges_le_one hvalence) (by norm_num)) U
  have hC := fullNorm_atomic_le_two B.2.2 (C_edges_le_two hvalence) U
  rw [assemble, outerTensor_add, outerTensor_add]
  calc
    _ ≤ (‖outerTensor (n + 1) (m + 1) (restoreA n m (B.1.val U))‖ +
          ‖outerTensor (n + 1) (m + 1) (restoreB n m (B.2.1.val U))‖) +
          ‖outerTensor (n + 1) (m + 1) (restoreC n m (B.2.2.val U))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ 2 * fullNorm n (m + 2) (B.1.val U) + 2 * fullNorm (n + 2) m (B.2.1.val U) +
          2 * fullNorm n m (B.2.2.val U) :=
      add_le_add (add_le_add (restoreA_norm_le n m _) (restoreB_norm_le n m _)) (restoreC_norm_le n m _)
    _ ≤ 4 * (atomicMass B.1 + atomicMass B.2.1 + atomicMass B.2.2) * P := by
      dsimp only [P] at *
      nlinarith
    _ ≤ 4 * mass B * P := by
      have hm : atomicMass B.1 + atomicMass B.2.1 + atomicMass B.2.2 ≤ mass B := by
        unfold mass
        linarith [atomicMass_nonneg B.1, atomicMass_nonneg B.2.1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hP

end ProjectiveTwistorEinsteinGerms.ABCAtomicMass
end
