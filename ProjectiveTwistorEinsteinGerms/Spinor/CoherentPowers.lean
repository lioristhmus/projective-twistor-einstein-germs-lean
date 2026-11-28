module

public import ProjectiveTwistorEinsteinGerms.Spinor.MixedRecords

/-!
# Actual coherent covariant tensor powers

The covector kappa(z) has components (1,z). Its product in every slot is an
actual symmetric multilinear form, with literal count record z^a and no
binomial or factorial factor. Both tensor-product factors are constructed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent TensorProduct
open scoped BigOperators ComplexConjugate

def kappaCovector (z : ℂ) : Space ℂ →ₗ[ℂ] ℂ :=
  LinearMap.proj 0 + z • LinearMap.proj 1

theorem kappaCovector_basis (z : ℂ) (a : SpinIndex) :
    kappaCovector z (basisVector ℂ a) = z ^ a.val := by
  fin_cases a <;> simp [kappaCovector, basisVector]

def coherentForm (n : ℕ) (z : ℂ) : symmetricForms ℂ n :=
  ⟨(MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ => kappaCovector z), by
    intro σ v
    simpa only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Function.comp_apply] using Equiv.prod_comp σ (fun i => kappaCovector z (v i))⟩

theorem coherentForm_apply (n : ℕ) (z : ℂ) (v : Fin n → Space ℂ) :
    (coherentForm n z).val v = ∏ i, kappaCovector z (v i) := rfl

theorem generalRecord_coherentForm (n : ℕ) (z : ℂ) (a : Fin (n + 1)) :
    generalRecord ℂ (coherentForm n z) a = z ^ a.val := by
  change (coherentForm n z).val (fun i => basisVector ℂ (canonicalSlots a i)) = _
  rw [coherentForm_apply]
  simp_rw [kappaCovector_basis]
  rw [Finset.prod_pow_eq_pow_sum]
  have h := congrArg Fin.val (onesCount_canonicalSlots a)
  change (∑ i, (canonicalSlots a i).val) = a.val at h
  rw [h]

theorem coherentForm_eq_fromRecord (n : ℕ) (z : ℂ) :
    coherentForm n z = fromRecord ℂ n (fun a => z ^ a.val) := by
  apply (recordLinearEquiv ℂ n).injective
  funext a
  change generalRecord ℂ (coherentForm n z) a =
    generalRecord ℂ (fromRecord ℂ n (fun a => z ^ a.val)) a
  rw [generalRecord_fromRecord, generalRecord_coherentForm]

def coherentMixed (n m : ℕ) (z w : ℂ) : MixedInput ℂ n m :=
  coherentForm n z ⊗ₜ[ℂ] coherentForm m w

theorem mixedComponent_coherentMixed (n m : ℕ) (z w : ℂ)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent ℂ n m a j (coherentMixed n m z w) = z ^ a.val * w ^ j.val := by
  rw [coherentMixed, mixedComponent_tmul, generalRecord_coherentForm, generalRecord_coherentForm]

def coherentRealMixed (n m : ℕ) (z : ℂ) : MixedInput ℂ n m :=
  coherentMixed n m z (conj z)

theorem mixedRecord_coherentRealMixed (n m : ℕ) (z : ℂ) :
    mixedRecordLinearEquiv ℂ n m (coherentRealMixed n m z) =
      fun k => z ^ k.1.val * (conj z) ^ k.2.val := by
  funext k
  rcases k with ⟨a, j⟩
  rw [mixedRecordLinearEquiv_apply]
  exact mixedComponent_coherentMixed n m z (conj z) a j

def coherentPlus (r : ℕ) (z : ℂ) : FreePlus ℂ r := coherentRealMixed (r + 4) r z

end ProjectiveTwistorEinsteinGerms.Spinor
