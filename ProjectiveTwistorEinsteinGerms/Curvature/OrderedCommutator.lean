module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedPolynomial

/-!
# Full covariant-slot commutators and their constructed lower terms

The inverse metric raises the last lowered output. The action includes every
derivative slot and all four curvature slots. Prefix differentiation is the
ordered polynomial derivation, so its lower term is constructed, not supplied
as an arbitrary common correction.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature
open scoped BigOperators

def raised (a b c e : Index) : Poly :=
  ∑ d, MvPolynomial.C (metricInverse e d) * symbol [] ![a, b, c, d]

def slotAction (v : List Index) (a b : Index) (q : Fin 4 → Index) : Poly :=
  -(∑ i : Fin v.length, ∑ e, raised a b (v.get i) e * symbol (v.set i e) q) -
    ∑ k : Fin 4, ∑ e, raised a b (q k) e * symbol v (Function.update q k e)

theorem raised_mem_bounded (n : ℕ) (a b c e : Index) : raised a b c e ∈ bounded n := by
  apply (bounded n).sum_mem
  intro d _
  exact (bounded n).mul_mem ((bounded n).algebraMap_mem _)
    (symbol_mem_bounded [] _ (Nat.zero_le n))

theorem slotAction_mem_bounded (v : List Index) (a b : Index) (q : Fin 4 → Index) :
    slotAction v a b q ∈ bounded v.length := by
  apply (bounded v.length).sub_mem
  · apply (bounded v.length).neg_mem
    apply (bounded v.length).sum_mem
    intro i _
    apply (bounded v.length).sum_mem
    intro e _
    exact (bounded v.length).mul_mem (raised_mem_bounded _ _ _ _ _)
      (symbol_mem_bounded _ _ (by simp))
  · apply (bounded v.length).sum_mem
    intro k _
    apply (bounded v.length).sum_mem
    intro e _
    exact (bounded v.length).mul_mem (raised_mem_bounded _ _ _ _ _)
      (symbol_mem_bounded _ _ (Nat.le_refl _))

theorem evaluate_raised (F : RawFamily) (a b c e : Index) :
    evaluate F (raised a b c e) =
      ∑ d, metricInverse e d * F [] a b c d := by
  simp [raised, evaluate, symbol]

theorem evaluate_slotAction (F : RawFamily) (v : List Index) (a b : Index)
    (q : Fin 4 → Index) :
    evaluate F (slotAction v a b q) =
      -(∑ i : Fin v.length, ∑ e,
        (∑ d, metricInverse e d * F [] a b (v.get i) d) *
          F (v.set i e) (q 0) (q 1) (q 2) (q 3)) -
      ∑ k : Fin 4, ∑ e,
        (∑ d, metricInverse e d * F [] a b (q k) d) *
          F v ((Function.update q k e) 0) ((Function.update q k e) 1)
            ((Function.update q k e) 2) ((Function.update q k e) 3) := by
  simp only [slotAction, map_sub, map_neg, map_sum, map_mul, evaluate_raised, evaluate_symbol]

def correction (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) : Poly :=
  orderedDerivative pre (slotAction suf a b q)

theorem correction_mem_bounded (pre suf : List Index) (a b : Index)
    (q : Fin 4 → Index) : correction pre suf a b q ∈
      bounded (suf.length + pre.length) :=
  orderedDerivative_mem_bounded pre (slotAction_mem_bounded suf a b q)

def CommutatorAt (r : ℕ) (F : RawFamily) : Prop :=
  ∀ (pre suf : List Index) (a b : Index) (q : Fin 4 → Index),
    pre.length + suf.length + 2 = r →
    F (pre ++ (a :: b :: suf)) (q 0) (q 1) (q 2) (q 3) -
      F (pre ++ (b :: a :: suf)) (q 0) (q 1) (q 2) (q 3) =
        evaluate F (correction pre suf a b q)

def CommutatorIdentities (F : RawFamily) : Prop := ∀ r, CommutatorAt r F

theorem highest_adjacent_difference {r : ℕ} {F G : RawFamily}
    (hF : CommutatorAt r F) (hG : CommutatorAt r G)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index)
    (hs : SameThrough (suf.length + pre.length) F G)
    (hr : pre.length + suf.length + 2 = r) :
    (F (pre ++ (a :: b :: suf)) (q 0) (q 1) (q 2) (q 3) -
      G (pre ++ (a :: b :: suf)) (q 0) (q 1) (q 2) (q 3)) -
    (F (pre ++ (b :: a :: suf)) (q 0) (q 1) (q 2) (q 3) -
      G (pre ++ (b :: a :: suf)) (q 0) (q 1) (q 2) (q 3)) = 0 := by
  have hf := hF pre suf a b q hr
  have hg := hG pre suf a b q hr
  have he := evaluate_eq_of_bounded (correction_mem_bounded pre suf a b q) hs
  linear_combination hf - hg + he

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
