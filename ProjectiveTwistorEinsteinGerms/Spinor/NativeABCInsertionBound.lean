module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualNineInsertionWitnesses

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NativeABCInsertionBound

open FixedTangent Spinor BiTensorDiagonal FixedValenceOpeningAtoms
open DiagramBlockEmbedding OuterPairRepresentationCore ABCAtomicMass ABCInsertionSource

/-- Stripped ABC ranks of the original outer W_(r-1) coefficient. -/
def outerLeft (r : ℕ) (negative : Bool) : ℕ := if negative then r - 2 else r + 2

def outerRight (r : ℕ) (negative : Bool) : ℕ := if negative then r + 2 else r - 2

/-- Stripped ABC ranks of the original inserted W_t coefficient. -/
def innerLeft (t : ℕ) (negative : Bool) : ℕ := if negative then t - 1 else t + 3

def innerRight (t : ℕ) (negative : Bool) : ℕ := if negative then t + 3 else t - 1

/-- All physical degree gates follow from the actual eligible order
range, independently for the two chiralities. -/
theorem native_gates (r t : ℕ) (outerNegative innerNegative : Bool)
    (ht : 0 < t) (htr : t ≤ r - 2) :
    t ≤ innerLeft t innerNegative + 1 ∧
    t ≤ innerRight t innerNegative + 1 ∧
    t + 1 ≤ outerLeft r outerNegative + 2 ∧
    t + 1 ≤ outerRight r outerNegative + 2 ∧
    5 ≤ (outerLeft r outerNegative + 2) * (outerRight r outerNegative + 2) := by
  have hr : 3 ≤ r := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases innerNegative <;> simp [innerLeft] <;> omega
  · cases innerNegative <;> simp [innerRight] <;> omega
  · cases outerNegative <;> simp [outerLeft] <;> omega
  · cases outerNegative <;> simp [outerRight] <;> omega
  · have hL : 3 ≤ outerLeft r outerNegative + 2 := by
      cases outerNegative
      · change 3 ≤ r + 2 + 2
        omega
      · change 3 ≤ r - 2 + 2
        omega
    have hR : 3 ≤ outerRight r outerNegative + 2 := by
      cases outerNegative
      · change 3 ≤ r - 2 + 2
        omega
      · change 3 ≤ r + 2 + 2
        omega
    nlinarith

/-- Actual full original insertion source and SAME coefficient masses
at both original native rank patterns, with all degree gates discharged.
Original-Q span membership and the three valence budgets are separate
premises; no source or mass witness is assumed. -/
theorem exists_native {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (r t : ℕ) (outerNegative innerNegative : Bool)
    (hp : P v = innerLeft t innerNegative + 1)
    (hq : Q v = innerRight t innerNegative + 1)
    (B : Blocks P Q (outerLeft r outerNegative) (outerRight r outerNegative))
    (D : Blocks p q (innerLeft t innerNegative) (innerRight t innerNegative))
    (hA : edgeBudget P Q (outerLeft r outerNegative) (outerRight r outerNegative + 2) ≤ 1)
    (hB : edgeBudget P Q (outerLeft r outerNegative + 2) (outerRight r outerNegative) ≤ 1)
    (hC : edgeBudget P Q (outerLeft r outerNegative) (outerRight r outerNegative) ≤ 2)
    (ht : 0 < t) (htr : t ≤ r - 2) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q)
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (outerLeft r outerNegative + 2) (outerRight r outerNegative + 2)
          (assemble E U z) =
          insertionSource P Q v p q (outerLeft r outerNegative) (outerRight r outerNegative)
            (innerLeft t innerNegative) (innerRight t innerNegative) hp hq U z B D) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass (ABCSpencerMass.scale E) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  obtain ⟨htk, htl, htN, htM, hprod⟩ := native_gates r t outerNegative innerNegative ht htr
  exact ActualNineInsertionWitnesses.exists_full_insertion P Q v p q
    (outerLeft r outerNegative) (outerRight r outerNegative)
    (innerLeft t innerNegative) (innerRight t innerNegative) hp hq B D t
    hA hB hC ht htk htl htN htM hprod

end ProjectiveTwistorEinsteinGerms.NativeABCInsertionBound
end
