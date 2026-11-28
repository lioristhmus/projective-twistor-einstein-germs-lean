module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedInput
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalGroupedInvolution

open FixedTangent Spinor FiniteCurvature FullTensorHermitianNorm
open NormalizedQGroupedInput OriginalLorentzInputKappa
open scoped BigOperators ComplexConjugate

/-- Conjugation exchanges the two actual covariant spin factors. -/
def mixedKappa (n m : ℕ) (X : MixedInput ℂ n m) : MixedInput ℂ m n :=
  (mixedRecordLinearEquiv ℂ m n).symm
    (fun k => conj (mixedComponent ℂ n m k.2 k.1 X))

theorem mixedKappa_component (n m : ℕ) (X : MixedInput ℂ n m)
    (a : Fin (m+1)) (b : Fin (n+1)) :
    mixedComponent ℂ m n a b (mixedKappa n m X) =
      conj (mixedComponent ℂ n m b a X) :=
  mixedComponent_inverse ℂ m n _ a b

theorem mixedKappa_add (n m : ℕ) (X Y : MixedInput ℂ n m) :
    mixedKappa n m (X+Y) = mixedKappa n m X + mixedKappa n m Y := by
  apply mixedComponent_ext ℂ
  intro a b
  simp only [mixedKappa_component,map_add]

theorem mixedKappa_smul (n m : ℕ) (c : ℂ) (X : MixedInput ℂ n m) :
    mixedKappa n m (c • X) = conj c • mixedKappa n m X := by
  apply mixedComponent_ext ℂ
  intro a b
  simp only [mixedKappa_component,map_smul,map_mul,smul_eq_mul]

theorem mixedKappa_involutive (n m : ℕ) (X : MixedInput ℂ n m) :
    mixedKappa m n (mixedKappa n m X) = X := by
  apply mixedComponent_ext ℂ
  intro a b
  simp only [mixedKappa_component,starRingEnd_self_apply]

/-- Full ordered multiplicities are retained; only the two index factors permute. -/
theorem mixedKappa_norm (n m : ℕ) (X : MixedInput ℂ n m) :
    fullNorm m n (mixedKappa n m X) = fullNorm n m X := by
  apply (sq_eq_sq₀ (fullNorm_nonneg _ _ _) (fullNorm_nonneg _ _ _)).mp
  simp only [fullNorm_sq_eq,mixedKappa_component,Complex.norm_conj,Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Whole grouped record: exchange chiralities/factors and conjugate Lambda.
There is still exactly one scalar coordinate at rank zero and none above it. -/
def groupedKappa (j : ℕ) (X : GroupedInput j) : GroupedInput j :=
  ((mixedKappa j (j+4) X.1.2,mixedKappa (j+4) j X.1.1),
    fun k => conj (X.2 k))

theorem groupedKappa_add (j : ℕ) (X Y : GroupedInput j) :
    groupedKappa j (X+Y) = groupedKappa j X + groupedKappa j Y := by
  apply Prod.ext
  · apply Prod.ext
    · exact mixedKappa_add _ _ _ _
    · exact mixedKappa_add _ _ _ _
  · funext k
    exact map_add (starRingEnd ℂ) _ _

theorem groupedKappa_smul (j : ℕ) (c : ℂ) (X : GroupedInput j) :
    groupedKappa j (c • X) = conj c • groupedKappa j X := by
  apply Prod.ext
  · apply Prod.ext
    · exact mixedKappa_smul _ _ _ _
    · exact mixedKappa_smul _ _ _ _
  · funext k
    exact map_mul (starRingEnd ℂ) _ _

theorem groupedKappa_involutive (j : ℕ) (X : GroupedInput j) :
    groupedKappa j (groupedKappa j X) = X := by
  apply Prod.ext
  · apply Prod.ext
    · exact mixedKappa_involutive _ _ _
    · exact mixedKappa_involutive _ _ _
  · funext k
    exact starRingEnd_self_apply (X.2 k)

theorem groupedKappa_norm (j : ℕ) (X : GroupedInput j) :
    groupedNorm j (groupedKappa j X) = groupedNorm j X := by
  apply (sq_eq_sq₀ (groupedNorm_nonneg _ _) (groupedNorm_nonneg _ _)).mp
  simp only [groupedNorm_sq,groupedKappa,mixedKappa_norm,Complex.norm_conj]
  ring

theorem groupedKappa_zero (j : ℕ) : groupedKappa j 0 = 0 := by
  apply (groupedNorm_eq_zero_iff j _).mp
  rw [groupedKappa_norm]
  exact (groupedNorm_eq_zero_iff j _).mpr rfl

/-- Exact agreement with the existing original free-list involution,including Lambda. -/
theorem originalGrouped_kappa (U : FreeLists ℂ) (Λ : ℂ) (j : ℕ) :
    groupedKappa j (originalGrouped U Λ j) =
      originalGrouped (listsKappa U) (conj Λ) j := rfl

/-- Both record-storage factors use (big,small); no second storage swap is inserted. -/
theorem original_record_assignment_kappa (U : FreeLists ℂ) (Λ : ℂ)
    (z : RecordVariable) :
    recordAssignment (listsKappa U) (conj Λ) z =
      conj (recordAssignment U Λ (recordKappa z)) :=
  recordAssignment_listsKappa U Λ z

end ProjectiveTwistorEinsteinGerms.OriginalGroupedInvolution
