module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAssemblyLinear
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCSpencerMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCNineBlockMass

open FixedTangent Spinor FixedValenceAtomicMass ABCAtomicMass ABCAssemblyLinear
open scoped BigOperators

/-- ORIGINAL raw-block masses, in the order A,B,C. -/
def rawMass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m) (i : Fin 3) : ℝ :=
  ![atomicMass B.1, atomicMass B.2.1, atomicMass B.2.2] i

def weight : Fin 3 → ℝ := ![2, 2, 1]

/-- The already derived local inverse-degree constants. Inner C uses
one chosen lower factor; there is no sum over its two possible choices. -/
def localLoss : Fin 3 → Fin 3 → ℝ :=
  ![![12, 10, 24], ![10, 12, 24], ![4, 4, 4]]

theorem rawMass_nonneg {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m) (i : Fin 3) : 0 ≤ rawMass B i := by
  fin_cases i <;> exact atomicMass_nonneg _

theorem weighted_rawMass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m) : (∑ i : Fin 3, weight i * rawMass B i) = mass B := by
  simp [Fin.sum_univ_succ, weight, rawMass, mass, add_assoc]

theorem localLoss_le (i j : Fin 3) : localLoss i j ≤ 12 * weight i * weight j := by
  fin_cases i <;> fin_cases j <;> norm_num [localLoss, weight]

/-- Aggregate nine coefficient witnesses in the SAME original spans.
The explicit cell inequalities must still be instantiated from the
actual insertion cases; this theorem does not assume native Q membership. -/
theorem sum_mass_bound {a b c : ℕ} {P Q : Fin a → ℕ} {p q : Fin b → ℕ}
    {R S : Fin c → ℕ} {N M k l x y : ℕ}
    (B : Blocks P Q N M) (C : Blocks p q k l) (t : ℕ)
    (D : Fin 3 → Fin 3 → Blocks R S x y)
    (hD : ∀ i j, mass (D i j) ≤
      localLoss i j / ((t + 1 : ℕ) : ℝ) * rawMass B i * rawMass C j) :
    mass (∑ i, ∑ j, D i j) ≤
      (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  have hsum : mass (∑ i, ∑ j, D i j) ≤ ∑ i, ∑ j, mass (D i j) := by
    exact (mass_sum_le Finset.univ _).trans
      (Finset.sum_le_sum (fun i _ => mass_sum_le Finset.univ (D i)))
  have hcell (i j : Fin 3) : mass (D i j) ≤
      (12 / ((t + 1 : ℕ) : ℝ)) * (weight i * rawMass B i) * (weight j * rawMass C j) := by
    apply (hD i j).trans
    calc
      _ ≤ (12 * weight i * weight j) / ((t + 1 : ℕ) : ℝ) * rawMass B i * rawMass C j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (localLoss_le i j) (by positivity))
            (rawMass_nonneg B i)) (rawMass_nonneg C j)
      _ = _ := by ring
  calc
    _ ≤ ∑ i, ∑ j,
        (12 / ((t + 1 : ℕ) : ℝ)) * (weight i * rawMass B i) * (weight j * rawMass C j) :=
      hsum.trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcell i j)))
    _ = (12 / ((t + 1 : ℕ) : ℝ)) *
        (∑ i, weight i * rawMass B i) * (∑ j, weight j * rawMass C j) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [weighted_rawMass, weighted_rawMass]

/-- The finite sum keeps its literal full-input source readout. The
SAME original Spencer coefficient scale gives the sharper factor15,
well below the published K0=2^24. Actual Q/I_i matching is separate. -/
theorem source_and_Spencer_bound {a b c : ℕ} {P Q : Fin a → ℕ} {p q : Fin b → ℕ}
    {R S : Fin c → ℕ} {N M k l x y : ℕ}
    (B : Blocks P Q N M) (C : Blocks p q k l) (t : ℕ)
    (D : Fin 3 → Fin 3 → Blocks R S x y)
    (hD : ∀ i j, mass (D i j) ≤
      localLoss i j / ((t + 1 : ℕ) : ℝ) * rawMass B i * rawMass C j)
    (hprod : 5 ≤ (x + 1) * (y + 1)) :
    ∃ E : Blocks R S x y,
      (∀ U : ∀ i, MixedInput ℂ (R i) (S i),
        assemble E U = ∑ i, ∑ j, assemble (D i j) U) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C ∧
      mass (ABCSpencerMass.scale E) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C := by
  let E := ∑ i, ∑ j, D i j
  have hm : mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C :=
    sum_mass_bound B C t D hD
  refine ⟨E, ?_, hm, ?_⟩
  · intro U
    change assemble (∑ i, ∑ j, D i j) U = _
    rw [assemble_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact assemble_sum Finset.univ (D i) U
  · calc
      _ ≤ (5 / 4 : ℝ) * ((12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass C) :=
        ABCSpencerMass.bound_preserved hprod E _ hm
      _ = _ := by ring

end ProjectiveTwistorEinsteinGerms.ABCNineBlockMass
end
