module

public import ProjectiveTwistorEinsteinGerms.Spinor.InlineOccurrenceOrder
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordExpansion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.InlineWordIdentity

open InlineOccurrenceOrder OrderedWordExpansion

def inlineWord {ι : Type*} {a b : ℕ} (v : Fin (a + 1)) (s : Fin a → ι) (w : Fin b → ι) : List ι :=
  List.ofFn (fun j => Fin.append s w ((equiv v).symm j))

/-- Exact LIST identity, not merely equality after commutative evaluation.
Equal labels remain repeated entries and every original position is retained. -/
theorem inline_word_eq {ι : Type*} {a b : ℕ} (v : Fin (a + 1)) (s : Fin a → ι) (w : Fin b → ι) :
    inlineWord v s w = (List.ofFn s).take v.val ++ List.ofFn w ++ (List.ofFn s).drop v.val := by
  have hv : v.val ≤ a := by omega
  apply List.ext_getElem
  · simp only [inlineWord, List.length_ofFn, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hv]
    omega
  · intro i hi _
    have hi' : i < a + b := by simpa only [inlineWord, List.length_ofFn] using hi
    simp only [inlineWord, List.getElem_ofFn]
    change Fin.append s w ((equiv v).symm ⟨i, hi'⟩) = _
    by_cases hp : i < v.val
    · rw [prefix_inverse v _ hp, Fin.append_left]
      simp [Nat.min_eq_left hv, hp]
    · by_cases hm : i - v.val < b
      · rw [inner_inverse v ⟨i, hi'⟩ (by change v.val ≤ i; omega)
          (by change i < v.val + b; omega), Fin.append_right]
        simp [List.getElem_append, Nat.min_eq_left hv, hp, hm]
      · rw [suffix_inverse v ⟨i, hi'⟩ (by change v.val + b ≤ i; omega), Fin.append_left]
        have hn : ¬ i < v.val + b := by omega
        simp only [List.getElem_append, List.length_append, List.length_take, List.length_ofFn,
          Nat.min_eq_left hv, dite_eq_right hn, List.getElem_drop, List.getElem_ofFn]
        apply congrArg s
        apply Fin.ext
        change i - b = v.val + (i - (v.val + b))
        omega

theorem erased_splice {ι : Type*} (outer : List ι) (i : ℕ) (inner : List ι) :
    (outer.eraseIdx i).take i ++ inner ++ (outer.eraseIdx i).drop i =
      outer.take i ++ inner ++ outer.drop (i + 1) := by
  induction outer generalizing i with
  | nil => simp
  | cons z outer ih =>
    cases i with
    | zero => simp
    | succ i => simpa using congrArg (List.cons z) (ih i)

theorem external_word {ι : Type*} : ∀ (a : ℕ) (outer : Fin (a + 1) → ι) (v : Fin (a + 1)),
    List.ofFn (fun i => outer (v.succAbove i)) = (List.ofFn outer).eraseIdx v.val
  | 0, outer, v => by
    have hv : v = 0 := by apply Fin.ext; omega
    subst v
    simp [List.ofFn_succ]
  | a + 1, outer, v => by
    refine Fin.cases ?_ (fun k => ?_) v
    · simp [List.ofFn_succ]
    · rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ, List.eraseIdx_cons_succ]
      rw [external_word a (fun i => outer i.succ) k]

/-- The same original specified position used by the outer coefficient. -/
theorem splice_original {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
    (outer : Fin (a + 1) → ι) (inner : Fin b → ι) :
    inlineWord v (fun i => outer (v.succAbove i)) inner =
      (List.ofFn outer).take v.val ++ List.ofFn inner ++ (List.ofFn outer).drop (v.val + 1) := by
  rw [inline_word_eq, external_word a outer v]
  exact erased_splice (List.ofFn outer) v.val (List.ofFn inner)

theorem multiply_word_right {ι : Type*} (P : Expansion ι) (w : List ι) :
    multiply P (word w) = P.map (fun t => (t.1, t.2 ++ w)) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rcases t with ⟨c, u⟩
    change (c * 1, u ++ w) :: multiply P (word w) = (c, u ++ w) :: P.map (fun t => (t.1, t.2 ++ w))
    rw [mul_one, ih]

theorem multiply_atom_left {ι : Type*} (z : ι) (P : Expansion ι) :
    multiply (atom z) P = P.map (fun t => (t.1, z :: t.2)) := by
  simp only [multiply, atom, word, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    one_mul, List.singleton_append]

/-- Enumerate positions in their ORIGINAL order before collecting any
coefficients. Inner term order, zero coefficients and duplicates are retained. -/
def positionExpansion {ι : Type*} (D : ι → Expansion ι) (pre : List ι) : List ι → Expansion ι
  | [] => []
  | z :: suf => (D z).map (fun t => (t.1, pre ++ t.2 ++ suf)) ++ positionExpansion D (pre ++ [z]) suf

theorem position_expansion {ι : Type*} (D : ι → Expansion ι) (pre suf : List ι) :
    positionExpansion D pre suf = (wordDerivative D suf).map (fun t => (t.1, pre ++ t.2)) := by
  induction suf generalizing pre with
  | nil => rfl
  | cons z suf ih =>
    simp only [positionExpansion, wordDerivative, multiply_word_right, multiply_atom_left,
      List.map_append, List.map_map, ih, Function.comp_def, List.append_assoc, List.singleton_append]

/-- Exact equality with the native original Leibniz word operation.
No equality of only aggregated commutative polynomials is substituted. -/
theorem positions_are_native_derivative {ι : Type*} (D : ι → Expansion ι) (w : List ι) :
    positionExpansion D [] w = wordDerivative D w := by
  have hid : (fun t : ℂ × List ι => (t.1, t.2)) = id := by
    funext t
    rcases t with ⟨c, u⟩
    rfl
  simpa only [List.nil_append, hid, List.map_id] using position_expansion D [] w

end ProjectiveTwistorEinsteinGerms.InlineWordIdentity
end
