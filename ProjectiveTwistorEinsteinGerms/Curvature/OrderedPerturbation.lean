module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedBianchi

/-!
# Every homogeneous highest tensor is a genuine finite top-order perturbation

Only order-r components are changed. The constructed commutator correction
stays fixed because it uses variables through r-2. No unique infinite raw
family, geometric existence or extra completion field is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature

def tupleOfWord {r : ℕ} (v : List Index) (h : v.length = r) : Fin r → Index :=
  fun i => v.get (Fin.cast h.symm i)

theorem ofFn_tupleOfWord {r : ℕ} (v : List Index) (h : v.length = r) :
    List.ofFn (tupleOfWord v h) = v := by
  subst r
  change List.ofFn (List.get v) = v
  exact List.ofFn_get v

theorem tupleOfWord_ofFn {r : ℕ} (v : Fin r → Index) (h : (List.ofFn v).length = r) :
    tupleOfWord (List.ofFn v) h = v := by
  funext i
  unfold tupleOfWord
  rw [List.get_ofFn]
  congr 1

def liftTop {r : ℕ} (J : HighestCurvature.Jet r) : RawFamily :=
  fun v => if h : v.length = r then J (tupleOfWord v h) else 0

private theorem liftTop_of_length {r : ℕ} (J : HighestCurvature.Jet r)
    (v : List Index) (h : v.length = r) : liftTop J v = J (tupleOfWord v h) := by
  simp only [liftTop, dite_eq_left h]

theorem liftTop_ofFn {r : ℕ} (J : HighestCurvature.Jet r) (v : Fin r → Index) :
    liftTop J (List.ofFn v) = J v := by
  rw [liftTop_of_length J _ (by simp), tupleOfWord_ofFn]

theorem liftTop_below {r : ℕ} (J : HighestCurvature.Jet r) (v : List Index)
    (h : v.length < r) : liftTop J v = 0 := by
  simp only [liftTop, dite_eq_right (Nat.ne_of_lt h)]

private theorem exists_tuple_perm {r : ℕ} (v w : Fin r → Index)
    (h : (List.ofFn v).Perm (List.ofFn w)) : ∃ σ : Equiv.Perm (Fin r), v ∘ σ = w := by
  classical
  have hc (a : Index) : Fintype.card {i : Fin r // w i = a} =
      Fintype.card {i : Fin r // v i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    have he := (h.map (fun x => if x = a then (1 : ℕ) else 0)).sum_eq
    simpa only [← List.ofFn_comp', List.sum_ofFn] using he.symm
  let e (a : Index) : {i : Fin r // w i = a} ≃ {i : Fin r // v i = a} :=
    Fintype.equivOfCardEq (hc a)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map e i

theorem liftTop_perm {r : ℕ} {J : HighestCurvature.Jet r}
    (hJ : HighestCurvature.Compatible J) {v w : List Index} (h : v.Perm w) :
    liftTop J v = liftTop J w := by
  by_cases hv : v.length = r
  · have hw : w.length = r := h.length_eq.symm.trans hv
    rw [liftTop_of_length J v hv, liftTop_of_length J w hw]
    have ht : (List.ofFn (tupleOfWord v hv)).Perm (List.ofFn (tupleOfWord w hw)) := by
      rw [ofFn_tupleOfWord, ofFn_tupleOfWord]
      exact h
    obtain ⟨σ, hσ⟩ := exists_tuple_perm _ _ ht
    simpa only [hσ] using (hJ.derivative_perm σ (tupleOfWord v hv)).symm
  · have hw : w.length ≠ r := fun hw => hv (h.length_eq.trans hw)
    simp only [liftTop, dite_eq_right hv, dite_eq_right hw]

def perturb {r : ℕ} (F : RawFamily) (J : HighestCurvature.Jet r) : RawFamily := F + liftTop J

theorem perturb_below {r : ℕ} (F : RawFamily) (J : HighestCurvature.Jet r) :
    SameBelow r (perturb F J) F := by
  intro v hv
  change F v + liftTop J v = F v
  rw [liftTop_below J v hv, add_zero]

theorem topDifference_perturb {r : ℕ} (F : RawFamily) (J : HighestCurvature.Jet r) :
    topDifference r (perturb F J) F = J := by
  funext v
  change F (List.ofFn v) + liftTop J (List.ofFn v) - F (List.ofFn v) = J v
  rw [liftTop_ofFn, add_sub_cancel_left]

private theorem liftTop_innermostBianchi {r : ℕ} {J : HighestCurvature.Jet r}
    (hJ : HighestCurvature.Compatible J) : InnermostBianchiAt r (liftTop J) := by
  intro pre a b c d e hr
  subst r
  have he (z : Index) : List.ofFn (Fin.snoc pre.get z) = pre ++ [z] := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get, List.concat_eq_append]
  have hz := hJ.bianchi (Fin.last pre.length) (Fin.snoc pre.get (0, 0)) a b c d e
  simp only [Fin.update_snoc_last] at hz
  rw [← he a, ← he b, ← he c, liftTop_ofFn, liftTop_ofFn, liftTop_ofFn]
  exact hz

private theorem algebraic_add {T U : Tensor} (hT : IsAlgebraic T) (hU : IsAlgebraic U) :
    IsAlgebraic (T + U) where
  first_swap a b c d := by
    change T b a c d + U b a c d = -(T a b c d + U a b c d)
    rw [hT.first_swap, hU.first_swap]
    ring
  last_swap a b c d := by
    change T a b d c + U a b d c = -(T a b c d + U a b c d)
    rw [hT.last_swap, hU.last_swap]
    ring
  pair_swap a b c d := by
    change T c d a b + U c d a b = T a b c d + U a b c d
    rw [hT.pair_swap, hU.pair_swap]
  bianchi a b c d := by
    change (T a b c d + U a b c d) + (T b c a d + U b c a d) +
      (T c a b d + U c a b d) = 0
    linear_combination hT.bianchi a b c d + hU.bianchi a b c d

private theorem ricci_add (T U : Tensor) (b c : Index) :
    ricci (T + U) b c = ricci T b c + ricci U b c := by
  simp only [ricci, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem perturb_AtOrder {r : ℕ} {Λ : ℂ} {F : RawFamily} {J : HighestCurvature.Jet r}
    (hF : AtOrder r Λ F) (hJ : HighestCurvature.Compatible J) :
    AtOrder r Λ (perturb F J) where
  algebraic v hv := by
    change IsAlgebraic (F v + liftTop J v)
    rw [liftTop_of_length J v hv]
    exact algebraic_add (hF.algebraic v hv) (hJ.algebraic _)
  ricci v hv b c := by
    change ricci (F v + liftTop J v) b c = _
    rw [ricci_add, liftTop_of_length J v hv, hF.ricci v hv, hJ.ricci_zero, add_zero]
  bianchi pre a b c d e hr := by
    have hf := hF.bianchi pre a b c d e hr
    have hj := liftTop_innermostBianchi hJ pre a b c d e hr
    simp only [perturb, Pi.add_apply]
    linear_combination hf + hj
  commutator pre suf a b q hr := by
    have hs : SameThrough (suf.length + pre.length) (perturb F J) F := by
      intro v hv
      exact perturb_below F J v (by omega)
    have he := evaluate_eq_of_bounded (correction_mem_bounded pre suf a b q) hs
    have ht := liftTop_perm hJ ((List.Perm.swap a b suf).append_left pre)
    have hv := congrArg (fun T : Tensor => T (q 0) (q 1) (q 2) (q 3)) ht
    have hf := hF.commutator pre suf a b q hr
    rw [he]
    simp only [perturb, Pi.add_apply]
    linear_combination hf - hv

theorem attainable_difference_iff {r : ℕ} {Λ : ℂ} {F : RawFamily}
    (hF : AtOrder r Λ F) (J : HighestCurvature.Jet r) :
    (∃ G : RawFamily, AtOrder r Λ G ∧ SameBelow r G F ∧ topDifference r G F = J) ↔
      HighestCurvature.Compatible J := by
  constructor
  · rintro ⟨G, hG, hs, hJ⟩
    exact hJ ▸ topDifference_compatible hG hF hs
  · intro hJ
    exact ⟨perturb F J, perturb_AtOrder hF hJ, perturb_below F J, topDifference_perturb F J⟩

theorem free_inputs_attainable {r : ℕ} {Λ : ℂ} {F : RawFamily} (hF : AtOrder r Λ F)
    (U : Spinor.FreePlus ℂ r) (V : Spinor.FreeMinus ℂ r) :
    ∃ G : RawFamily, AtOrder r Λ G ∧ SameBelow r G F ∧
      topDifference r G F = HighestCurvature.ofInputs U V := by
  exact (attainable_difference_iff hF _).mpr (HighestCurvature.ofInputs_compatible U V)

theorem free_inputs_with_readouts {r : ℕ} {Λ : ℂ} {F : RawFamily} (hF : AtOrder r Λ F)
    (U : Spinor.FreePlus ℂ r) (V : Spinor.FreeMinus ℂ r) :
    ∃ G : RawFamily, AtOrder r Λ G ∧ SameBelow r G F ∧
      HighestCurvature.plusInput (topDifference r G F) = U ∧
      HighestCurvature.minusInput (topDifference r G F) = V := by
  obtain ⟨G, hG, hs, ht⟩ := free_inputs_attainable hF U V
  refine ⟨G, hG, hs, ?_, ?_⟩
  · rw [ht, HighestCurvature.plusInput_ofInputs]
  · rw [ht, HighestCurvature.minusInput_ofInputs]

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
