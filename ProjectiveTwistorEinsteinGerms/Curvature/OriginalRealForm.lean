module

public import ProjectiveTwistorEinsteinGerms.Algebra.MaximalRealForm
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteParameterPolynomials

/-!
# Polynomial identity on the original finite Lorentz-real free prefix

The negative mixed records have the opposite factor order. We construct
actual original tensor-product inputs from arbitrary positive records and
their conjugates. The conclusion is an identity in independent complex
variables, not a reality restriction on the final input space.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open Spinor HighestCurvature
open scoped ComplexConjugate

abbrev RecordPosition (N : ℕ) :=
  Σ r : Fin (N + 1), Fin ((r.val + 4) + 1) × Fin (r.val + 1)

def prefixRealEquiv (N : ℕ) :
    PrefixVariable N ≃ MaximalRealForm.Variables (RecordPosition N) where
  toFun
    | .inl _ => .inl ()
    | .inr ⟨r, t, k⟩ => .inr (t != 0, ⟨r, k⟩)
  invFun
    | .inl _ => .inl ()
    | .inr (false, ⟨r, k⟩) => .inr ⟨r, 0, k⟩
    | .inr (true, ⟨r, k⟩) => .inr ⟨r, 1, k⟩
  left_inv := by
    intro x
    rcases x with u | ⟨r, t, k⟩
    · cases u
      rfl
    · fin_cases t <;> rfl
  right_inv := by
    intro x
    rcases x with u | ⟨b, r, k⟩
    · cases u
      rfl
    · cases b <;> rfl

def LorentzRealPrefix (N : ℕ) (U : FreeLists ℂ) : Prop :=
  ∀ r, r ≤ N → ∀ (a : Fin ((r + 4) + 1)) (j : Fin (r + 1)),
    mixedComponent ℂ r (r + 4) j a (U r).2 =
      conj (mixedComponent ℂ (r + 4) r a j (U r).1)

def realLists (N : ℕ) (z : RecordPosition N → ℂ) : FreeLists ℂ := fun r =>
  if h : r ≤ N then
    ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
        (fun k => z ⟨⟨r, Nat.lt_succ_of_le h⟩, k⟩),
      (mixedRecordLinearEquiv ℂ r (r + 4)).symm
        (fun k => conj (z ⟨⟨r, Nat.lt_succ_of_le h⟩, (k.2, k.1)⟩)))
  else 0

theorem realLists_plus (N : ℕ) (z : RecordPosition N → ℂ) (r : ℕ) (h : r ≤ N)
    (a : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    mixedComponent ℂ (r + 4) r a j (realLists N z r).1 =
      z ⟨⟨r, Nat.lt_succ_of_le h⟩, (a, j)⟩ := by
  simp only [realLists, dite_eq_left h]
  exact mixedComponent_inverse ℂ (r + 4) r _ a j

theorem realLists_minus (N : ℕ) (z : RecordPosition N → ℂ) (r : ℕ) (h : r ≤ N)
    (a : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    mixedComponent ℂ r (r + 4) j a (realLists N z r).2 =
      conj (z ⟨⟨r, Nat.lt_succ_of_le h⟩, (a, j)⟩) := by
  simp only [realLists, dite_eq_left h]
  exact mixedComponent_inverse ℂ r (r + 4) _ j a

theorem realLists_lorentzReal (N : ℕ) (z : RecordPosition N → ℂ) :
    LorentzRealPrefix N (realLists N z) := by
  intro r h a j
  rw [realLists_minus N z r h a j, realLists_plus N z r h a j]

theorem prefixAssignment_realLists (N : ℕ) (z : RecordPosition N → ℂ) (t : ℝ) :
    prefixAssignment (realLists N z) (t : ℂ) N =
      MaximalRealForm.realFormPoint t z ∘ prefixRealEquiv N := by
  funext x
  rcases x with u | ⟨r, b, a, j⟩
  · cases u
    rfl
  · have hr : r.val ≤ N := Nat.le_of_lt_succ r.isLt
    fin_cases b <;>
      simp [prefixAssignment, includePrefixVariable, recordAssignment, prefixRealEquiv,
        MaximalRealForm.realFormPoint, realLists_plus N z r.val hr a j,
        realLists_minus N z r.val hr a j]

/-- Vanishing on actual original Lorentz-real tensor-product inputs and real
numerical Lambda forces a polynomial identity on all independent complex inputs. -/
theorem eq_zero_of_original_real_prefix (N : ℕ) (p : PrefixPolynomial N)
    (h : ∀ (U : FreeLists ℂ), LorentzRealPrefix N U → ∀ t : ℝ,
      prefixEvaluation U (t : ℂ) N p = 0) : p = 0 := by
  have he : MvPolynomial.rename (prefixRealEquiv N) p = 0 := by
    apply MaximalRealForm.eq_zero_of_realForm
    intro t z
    rw [MvPolynomial.aeval_rename, ← prefixAssignment_realLists]
    exact h (realLists N z) (realLists_lorentzReal N z) t
  exact (MvPolynomial.rename_eq_zero_iff_of_injective p (prefixRealEquiv N).injective).mp he

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
