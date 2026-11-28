module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalUpperRowsTensorBridge
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerComplementaryInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQCompatibility
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerEnergy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalQRecursion

open FixedTangent Spinor FiniteCurvature HighestCurvature FullTensorHermitianNorm OriginalLeadingHermitianBound
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal OriginalHorizontalHighestInsertion
open OriginalRecordHorizontalBracket OriginalHorizontalQCompatibility
open ActualHorizontalQUpperProjection ActualQUpperPolynomial OriginalUpperRowsTensorBridge
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerLaplacian ActualSpencerKernel
open ActualSpencerComplementaryInverse
open scoped BigOperators

def HQplus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index) : Index → FreePlus ℂ r :=
  plusRows r (derivativeRows U Λ r (HRecord a))

def HQminus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index) : Index → FreeMinus ℂ r :=
  minusRows r (derivativeRows U Λ r (HRecord a))

theorem double_plus_rows_apply (r : ℕ) (P : Index → QRow r → ℂ)
    (a b : Index) (s : FullIndex (r + 4) r) :
    doubleReadout (r + 4) r (fun c => plusRows r (P c)) (a, (b, s)) =
      P a (b, ((0 : Fin 2), (onesCount s.1, onesCount s.2))) := by
  change mixedComponent ℂ (r + 4) r (onesCount s.1) (onesCount s.2)
    ((mixedRecordLinearEquiv ℂ (r + 4) r).symm (fun k => P a (b, ((0 : Fin 2), k)))) = _
  rw [mixedComponent_inverse]

theorem double_minus_rows_apply (r : ℕ) (P : Index → QRow r → ℂ)
    (a b : Index) (s : FullIndex r (r + 4)) :
    doubleReadout r (r + 4) (fun c => minusRows r (P c)) (a, (b, s)) =
      P a (b, ((1 : Fin 2), (onesCount s.2, onesCount s.1))) := by
  change mixedComponent ℂ r (r + 4) (onesCount s.1) (onesCount s.2)
    ((mixedRecordLinearEquiv ℂ r (r + 4)).symm
      (fun k => P a (b, ((1 : Fin 2), (k.2, k.1))))) = _
  rw [mixedComponent_inverse]

theorem inserted_Qplus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index)
    (s : FullIndex (r + 4) r) :
    fullTensor (r + 4) r (basisInsertion b (r + 4) r (Qplus U Λ a (r + 1))) s =
      recordEvaluation U Λ (QRecord a (r + 1)
        (nextProjection b r ((0 : Fin 2), (onesCount s.1, onesCount s.2)))) := by
  rw [fullTensor_basisInsertion_apply, fullTensor_apply]
  simp only [prepend, onesCount_cons]
  unfold Qplus
  rw [mixedComponent_inverse]
  rfl

theorem inserted_Qminus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index)
    (s : FullIndex r (r + 4)) :
    fullTensor r (r + 4) (basisInsertion b r (r + 4) (Qminus U Λ a (r + 1))) s =
      recordEvaluation U Λ (QRecord a (r + 1)
        (nextProjection b r ((1 : Fin 2), (onesCount s.2, onesCount s.1)))) := by
  rw [fullTensor_basisInsertion_apply, fullTensor_apply]
  simp only [prepend, onesCount_cons]
  unfold Qminus
  rw [mixedComponent_inverse]
  rfl

/-- This source lies in the actual delta image by the original Cartan
identity, rather than by an arbitrary antisymmetric surjectivity claim. -/
theorem original_delta_Qplus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    deltaReadout (r + 4) r (fun a => Qplus U Λ a (r + 1)) =
      -doubleReadout (r + 4) r (Kplus U Λ r) - doubleReadout (r + 4) r (HQplus U Λ r) +
        tau (r + 4) r (doubleReadout (r + 4) r (HQplus U Λ r)) := by
  ext x
  rcases x with ⟨a, b, s⟩
  rw [deltaReadout_apply, map_sub]
  change fullTensor (r + 4) r (basisInsertion b (r + 4) r (Qplus U Λ a (r + 1))) s -
      fullTensor (r + 4) r (basisInsertion a (r + 4) r (Qplus U Λ b (r + 1))) s =
    -doubleReadout (r + 4) r (Kplus U Λ r) (a, (b, s)) -
      doubleReadout (r + 4) r (HQplus U Λ r) (a, (b, s)) +
      doubleReadout (r + 4) r (HQplus U Λ r) (b, (a, s))
  rw [inserted_Qplus, inserted_Qplus]
  rw [show Kplus U Λ r = (fun c => plusRows r (KRows U Λ r c)) from rfl,
    show HQplus U Λ r = (fun c => plusRows r (derivativeRows U Λ r (HRecord c))) from rfl]
  simp only [double_plus_rows_apply, KRows, derivativeRows]
  have h := congrArg (recordEvaluation U Λ)
    (deltaQ_recursion a b r ((0 : Fin 2), (onesCount s.1, onesCount s.2)))
  simpa only [deltaQ, map_sub, map_neg, map_add] using h

theorem original_delta_Qminus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    deltaReadout r (r + 4) (fun a => Qminus U Λ a (r + 1)) =
      -doubleReadout r (r + 4) (Kminus U Λ r) - doubleReadout r (r + 4) (HQminus U Λ r) +
        tau r (r + 4) (doubleReadout r (r + 4) (HQminus U Λ r)) := by
  ext x
  rcases x with ⟨a, b, s⟩
  rw [deltaReadout_apply, map_sub]
  change fullTensor r (r + 4) (basisInsertion b r (r + 4) (Qminus U Λ a (r + 1))) s -
      fullTensor r (r + 4) (basisInsertion a r (r + 4) (Qminus U Λ b (r + 1))) s =
    -doubleReadout r (r + 4) (Kminus U Λ r) (a, (b, s)) -
      doubleReadout r (r + 4) (HQminus U Λ r) (a, (b, s)) +
      doubleReadout r (r + 4) (HQminus U Λ r) (b, (a, s))
  rw [inserted_Qminus, inserted_Qminus]
  rw [show Kminus U Λ r = (fun c => minusRows r (KRows U Λ r c)) from rfl,
    show HQminus U Λ r = (fun c => minusRows r (derivativeRows U Λ r (HRecord c))) from rfl]
  simp only [double_minus_rows_apply, KRows, derivativeRows]
  have h := congrArg (recordEvaluation U Λ)
    (deltaQ_recursion a b r ((1 : Fin 2), (onesCount s.2, onesCount s.1)))
  simpa only [deltaQ, map_sub, map_neg, map_add] using h

theorem JAdjoint_sub (n m : ℕ) (A B : EuclideanSpace ℂ (DoubleIndex n m)) :
    JAdjointInput n m (A - B) = JAdjointInput n m A - JAdjointInput n m B := by
  apply outer_pairing_ext (n + 1) (m + 1)
  intro D
  rw [outerReadout_sub]
  simp only [← JAdjoint_pairing, inner_sub_right]

theorem normalized_Qplus_recursion (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (fun a => Qplus U Λ a (r + 1)) = MInput (r + 4) r
      (JAdjointInput (r + 4) r (tau (r + 4) r (doubleReadout (r + 4) r (HQplus U Λ r)) -
        doubleReadout (r + 4) r (Kplus U Λ r))) := by
  let A := doubleReadout (r + 4) r (HQplus U Λ r)
  let K := doubleReadout (r + 4) r (Kplus U Λ r)
  have hA : JAdjointInput (r + 4) r A = 0 := actual_HQ_plus_adjoint_zero U Λ r
  have he : -K - A + tau (r + 4) r A = (tau (r + 4) r A - K) - A := by module
  have h := recover_of_equations (r + 4) r (rank_product_gt_one r) _ _
    (original_delta_Qplus U Λ r) (actual_Q_plus_projector_zero U Λ (r + 1))
  change MInput (r + 4) r (JAdjointInput (r + 4) r (-K - A + tau (r + 4) r A)) = _ at h
  have hj : JAdjointInput (r + 4) r (-K - A + tau (r + 4) r A) =
      JAdjointInput (r + 4) r (tau (r + 4) r A - K) := by
    rw [he, JAdjoint_sub, hA]
    apply outerReadout_injective (r + 4 + 1) (r + 1)
    rw [outerReadout_sub, outerReadout_zero, sub_zero]
  rw [hj] at h
  exact h.symm

theorem normalized_Qminus_recursion (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (fun a => Qminus U Λ a (r + 1)) = MInput r (r + 4)
      (JAdjointInput r (r + 4) (tau r (r + 4) (doubleReadout r (r + 4) (HQminus U Λ r)) -
        doubleReadout r (r + 4) (Kminus U Λ r))) := by
  let A := doubleReadout r (r + 4) (HQminus U Λ r)
  let K := doubleReadout r (r + 4) (Kminus U Λ r)
  have hA : JAdjointInput r (r + 4) A = 0 := actual_HQ_minus_adjoint_zero U Λ r
  have he : -K - A + tau r (r + 4) A = (tau r (r + 4) A - K) - A := by module
  have hn : 1 < (r + 1) * (r + 4 + 1) := by
    simpa only [Nat.mul_comm] using rank_product_gt_one r
  have h := recover_of_equations r (r + 4) hn _ _
    (original_delta_Qminus U Λ r) (actual_Q_minus_projector_zero U Λ (r + 1))
  change MInput r (r + 4) (JAdjointInput r (r + 4) (-K - A + tau r (r + 4) A)) = _ at h
  have hj : JAdjointInput r (r + 4) (-K - A + tau r (r + 4) A) =
      JAdjointInput r (r + 4) (tau r (r + 4) A - K) := by
    rw [he, JAdjoint_sub, hA]
    apply outerReadout_injective (r + 1) (r + 4 + 1)
    rw [outerReadout_sub, outerReadout_zero, sub_zero]
  rw [hj] at h
  exact h.symm

theorem initial_Qplus_zero (U : FreeLists ℂ) (Λ : ℂ) :
    (fun a => Qplus U Λ a 0) = 0 := by
  funext a
  apply mixedComponent_ext
  intro i j
  simp only [Pi.zero_apply, map_zero]
  unfold Qplus
  rw [mixedComponent_inverse, QRecord_zero, map_zero]

theorem initial_Qminus_zero (U : FreeLists ℂ) (Λ : ℂ) :
    (fun a => Qminus U Λ a 0) = 0 := by
  funext a
  apply mixedComponent_ext
  intro i j
  simp only [Pi.zero_apply, map_zero]
  unfold Qminus
  rw [mixedComponent_inverse, QRecord_zero, map_zero]

theorem evaluated_HQ_finite_chain (U : FreeLists ℂ) (Λ : ℂ) (a b : Index)
    (r : ℕ) (p : ProjectionRow r) :
    recordEvaluation U Λ (HRecord a (QRecord b r p)) =
      ∑ j : Fin r, ∑ q : ProjectionRow j.val,
        recordEvaluation U Λ
          (MvPolynomial.pderiv (.inr ⟨j.val, q⟩ : RecordVariable) (QRecord b r p)) *
          (recordEvaluation U Λ (leadingRecord a j.val q) +
            recordEvaluation U Λ (QRecord a j.val q)) := by
  rw [HRecord_QRecord_chain]
  simp only [map_sum, map_mul, map_add]

theorem leading_plus_actual_input (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index)
    (i : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    recordEvaluation U Λ (leadingRecord a r ((0 : Fin 2), (i, j))) =
      mixedComponent ℂ (r + 4) r i j (insertPlus a r (U (r + 1)).1) := by
  change _ = mixedComponent ℂ (r + 4) r i j
    ((mixedRecordLinearEquiv ℂ (r + 4) r).symm _)
  rw [mixedComponent_inverse]
  simp [leadingRecord, originalRecordVariable, recordEvaluation, recordAssignment]

theorem leading_minus_actual_input (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index)
    (i : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    recordEvaluation U Λ (leadingRecord a r ((1 : Fin 2), (i, j))) =
      mixedComponent ℂ r (r + 4) j i (insertMinus a r (U (r + 1)).2) := by
  change _ = mixedComponent ℂ r (r + 4) j i
    ((mixedRecordLinearEquiv ℂ r (r + 4)).symm _)
  rw [mixedComponent_inverse]
  simp [leadingRecord, originalRecordVariable, recordEvaluation, recordAssignment]

theorem evaluated_HQ_rank_zero (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (p : ProjectionRow 0) :
    recordEvaluation U Λ (HRecord a (QRecord b 0 p)) = 0 := by
  rw [QRecord_zero, map_zero, map_zero]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalQRecursion
end
