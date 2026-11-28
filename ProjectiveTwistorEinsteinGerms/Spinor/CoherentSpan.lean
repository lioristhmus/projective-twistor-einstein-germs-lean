module

public import ProjectiveTwistorEinsteinGerms.Spinor.CoherentPowers
public import ProjectiveTwistorEinsteinGerms.Algebra.ConjugateMonomials
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Actual coherent tensor powers span the original mixed spinor input
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open Submodule
open scoped ComplexConjugate

theorem span_coherentRealMixed (n m : ℕ) :
    span ℂ (Set.range (coherentRealMixed n m)) = ⊤ := by
  have h := (span_flip_eq_top_iff_linearIndependent
    (f := CoherentMonomials.value n m)).mpr (CoherentMonomials.linearIndependent_value n m)
  rw [← Submodule.map_eq_top_iff (e := mixedRecordLinearEquiv ℂ n m), Submodule.map_span]
  rw [← Set.range_comp]
  change span ℂ (Set.range (fun z : ℂ =>
    mixedRecordLinearEquiv ℂ n m (coherentRealMixed n m z))) = ⊤
  have hf : (fun z : ℂ => mixedRecordLinearEquiv ℂ n m (coherentRealMixed n m z)) =
      flip (CoherentMonomials.value n m) := by
    funext z k
    exact congrFun (mixedRecord_coherentRealMixed n m z) k
  rw [hf]
  exact h

/-- The exact positive-chirality tensor family used by the finite witness proof. -/
theorem span_coherentPlus (r : ℕ) : span ℂ (Set.range (coherentPlus r)) = ⊤ :=
  span_coherentRealMixed (r + 4) r

end ProjectiveTwistorEinsteinGerms.Spinor
