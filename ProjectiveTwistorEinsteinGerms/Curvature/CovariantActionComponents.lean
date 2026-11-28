module

public import ProjectiveTwistorEinsteinGerms.Curvature.CovariantAction

/-!
# The full-vector covariant action equals the source component polynomial

The sum over derivative plus curvature slots is split without dropping any
term. Replacing a derivative vector corresponds to the original ordered list
set operation. This identifies the undifferentiated commutator right side;
ordered prefix differentiation remains the constructed polynomial derivation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent OrderZeroCurvature OrderedCurvature
open scoped BigOperators

theorem covariantAction_components (F : RawFamily) (r : ℕ) (v : Fin r → Index)
    (a b : Index) (q : Fin 4 → Index) :
    covariantAction (curvatureOperator F (Pi.single a 1) (Pi.single b 1))
      (familyTensor F r) (fun s => Pi.single (Sum.elim v q s) 1) =
      -(∑ i : Fin r, ∑ e, (∑ d, metricInverse e d * F [] a b (v i) d) *
        F (List.ofFn (Function.update v i e)) (q 0) (q 1) (q 2) (q 3)) -
      ∑ k : Fin 4, ∑ e, (∑ d, metricInverse e d * F [] a b (q k) d) *
        F (List.ofFn v) ((Function.update q k e) 0) ((Function.update q k e) 1)
          ((Function.update q k e) 2) ((Function.update q k e) 3) := by
  have hd (i : Fin r) (e : Index) :
      components (familyTensor F r)
        (fun j => Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inl j))
        (Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inr 0))
        (Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inr 1))
        (Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inr 2))
        (Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inr 3)) =
        F (List.ofFn (Function.update v i e)) (q 0) (q 1) (q 2) (q 3) := by
    have hv : (fun j => Function.update (Sum.elim v q) (Sum.inl i) e (Sum.inl j)) =
        Function.update v i e := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update, hj]
    rw [components_familyTensor, hv]
    simp [Function.update]
  have hc (k : Fin 4) (e : Index) :
      components (familyTensor F r)
        (fun j => Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inl j))
        (Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inr 0))
        (Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inr 1))
        (Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inr 2))
        (Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inr 3)) =
        F (List.ofFn v) ((Function.update q k e) 0) ((Function.update q k e) 1)
          ((Function.update q k e) 2) ((Function.update q k e) 3) := by
    have hv : (fun j => Function.update (Sum.elim v q) (Sum.inr k) e (Sum.inl j)) = v := by
      funext j
      simp [Function.update]
    rw [components_familyTensor, hv]
    simp [Function.update]
  rw [covariantAction_basis, Fintype.sum_sum_type]
  simp only [hd, hc, Sum.elim_inl, Sum.elim_inr, curvatureOperator_basis,
    neg_add, sub_eq_add_neg]

private theorem ofFn_update_get (v : List Index) (i : Fin v.length) (e : Index) :
    List.ofFn (Function.update v.get i e) = v.set i e := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    by_cases hji : j = i.val
    · subst j
      simp
    · simp [Function.update, Fin.ext_iff, hji, Ne.symm hji]

theorem evaluate_slotAction_covariant (F : RawFamily) (v : List Index)
    (a b : Index) (q : Fin 4 → Index) :
    evaluate F (slotAction v a b q) =
      covariantAction (curvatureOperator F (Pi.single a 1) (Pi.single b 1))
        (familyTensor F v.length) (fun s => Pi.single (Sum.elim v.get q s) 1) := by
  rw [covariantAction_components, evaluate_slotAction]
  simp only [ofFn_update_get, List.ofFn_get]

end ProjectiveTwistorEinsteinGerms.TensorCurvature
