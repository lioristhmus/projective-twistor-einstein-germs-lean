module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiNormalizedProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedProductSelection

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery BiTensorDiagonal
open BiTensorDifferentiation ActualBiTensorSelection FiniteTensorProduct
open BiNormalizedProduct NormalizedProductAssignments
open scoped BigOperators

abbrev Words := List SpinIndex × List SpinIndex
abbrev Term := ℝ × List Words

variable {ι : Type*}

def branchWeight (p q : ι → ℕ) (i : ι) (is : List ι)
    (w z : List SpinIndex) (a b : Words) : ℝ :=
  splitWeight (q i) (rankSum q is) z.length b *
    splitWeight (p i) (rankSum p is) w.length a

/-- Ordered derivative-position assignments. List multiplicities are retained
even when factor labels or selected spin labels repeat. -/
def terms (p q : ι → ℕ) : List ι → List SpinIndex → List SpinIndex → List Term
  | [], w, z => if w = [] ∧ z = [] then [(1, [])] else []
  | i :: is, w, z => (splits z).flatMap (fun b => (splits w).flatMap (fun a =>
      (terms p q is a.2 b.2).map (fun t =>
        (branchWeight p q i is w z a b * t.1, (a.1, b.1) :: t.2))))

def normalizedValue (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    List ι → List Words → BiPoly
  | [], _ => 1
  | _ :: _, [] => 0
  | i :: is, (w, z) :: ws =>
      leftNormalized (p i) w (rightNormalized (q i) z (jointDiagonal _ _ (U i))) *
        normalizedValue p q U is ws

def selectedValue (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    List ι → List Words → BiPoly
  | [], _ => 1
  | _ :: _, [] => 0
  | i :: is, (w, z) :: ws =>
      jointDiagonal _ _ (selectedBoth (p i) (q i) w z (U i)) *
        selectedValue p q U is ws

def admissibleWords (p q : ι → ℕ) : List ι → List Words → Prop
  | [], ws => ws = []
  | _ :: _, [] => False
  | i :: is, (w, z) :: ws =>
      w.length ≤ p i ∧ z.length ≤ q i ∧ admissibleWords p q is ws

theorem flatMap_sum {α β E : Type*} [AddCommMonoid E]
    (L : List α) (F : α → List β) (v : β → E) :
    ((L.flatMap F).map v).sum = (L.map (fun a => ((F a).map v).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem weight_cons_map (c : ℝ) (ws : Words) (L : List Term) :
    ((L.map (fun t => (c * t.1, ws :: t.2))).map Prod.fst).sum =
      c * (L.map Prod.fst).sum := by
  simp only [List.map_map, Function.comp_def, List.sum_map_mul_left]

theorem value_cons_map (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (i : ι) (is : List ι) (ws : Words) (c : ℝ) (L : List Term) :
    ((L.map (fun t => (c * t.1, ws :: t.2))).map
      (fun t => (t.1 : ℂ) • normalizedValue p q U (i :: is) t.2)).sum =
      (c : ℂ) • (leftNormalized (p i) ws.1
        (rightNormalized (q i) ws.2 (jointDiagonal _ _ (U i))) *
          (L.map (fun t => (t.1 : ℂ) • normalizedValue p q U is t.2)).sum) := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [List.map_cons, List.sum_cons, normalizedValue, Complex.ofReal_mul,
        smul_add, mul_add, mul_smul_comm, smul_smul, ih]

theorem left_nil (n : ℕ) (P : BiPoly) : leftNormalized n [] P = P := by
  apply MvPolynomial.ext
  intro d
  simp [leftNormalized_coeff, normalized, wordDerivative]

theorem right_nil (m : ℕ) (P : BiPoly) : rightNormalized m [] P = P := by
  simp [rightNormalized, rightWordDerivative]

theorem left_zero_cons (a : SpinIndex) (w : List SpinIndex) (P : BiPoly) :
    leftNormalized 0 (a :: w) P = 0 := by
  apply MvPolynomial.ext
  intro d
  simp [leftNormalized_coeff, normalized]

theorem right_zero_cons (a : SpinIndex) (w : List SpinIndex) (P : BiPoly) :
    rightNormalized 0 (a :: w) P = 0 := by
  simp [rightNormalized]

theorem joint_product_cons (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (i : ι) (is : List ι) :
    jointDiagonal _ _ (product p q U (i :: is)) =
      jointDiagonal _ _ (U i) * jointDiagonal _ _ (product p q U is) := by
  simp only [joint_product, List.map_cons, List.prod_cons]

/-- Exact formula on the original factorial-averaged product, for every
ordered input list and both independent selected derivative words. -/
theorem normalized_product (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (is : List ι) (w z : List SpinIndex) :
    leftNormalized (rankSum p is) w
      (rightNormalized (rankSum q is) z (jointDiagonal _ _ (product p q U is))) =
      ((terms p q is w z).map (fun t => (t.1 : ℂ) • normalizedValue p q U is t.2)).sum := by
  induction is generalizing w z with
  | nil =>
      rw [joint_product]
      simp only [rankSum, List.map_nil, List.prod_nil]
      cases w with
      | nil =>
          cases z with
          | nil => simp [terms, normalizedValue, left_nil, right_nil]
          | cons b z => simp [terms, right_zero_cons]
      | cons a w =>
          cases z with
          | nil => simp [terms, right_nil, left_zero_cons]
          | cons b z => simp [terms, right_zero_cons]
  | cons i is ih =>
      rw [joint_product_cons]
      change leftNormalized (p i + rankSum p is) w
        (rightNormalized (q i + rankSum q is) z
          (jointDiagonal _ _ (U i) * jointDiagonal _ _ (product p q U is))) = _
      rw [actual_both_binary]
      simp only [terms, flatMap_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      rw [value_cons_map, ← ih a.2 b.2]
      rfl

theorem terms_nonneg (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (t : Term) (ht : t ∈ terms p q is w z) : 0 ≤ t.1 := by
  induction is generalizing w z t with
  | nil =>
      simp only [terms] at ht
      split_ifs at ht with h
      · simp only [List.mem_singleton] at ht; subst t; norm_num
      · simp at ht
  | cons i is ih =>
      simp only [terms, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨b, _, a, _, v, hv, rfl⟩ := ht
      exact mul_nonneg (mul_nonneg (splitWeight_nonneg _ _ _ _)
        (splitWeight_nonneg _ _ _ _)) (ih _ _ v hv)

/-- Every input occurrence keeps one pair of selected words. -/
theorem terms_length (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (t : Term) (ht : t ∈ terms p q is w z) : t.2.length = is.length := by
  induction is generalizing w z t with
  | nil =>
      simp only [terms] at ht
      split_ifs at ht with h
      · simp only [List.mem_singleton] at ht; subst t; rfl
      · simp at ht
  | cons i is ih =>
      simp only [terms, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨b, _, a, _, v, hv, rfl⟩ := ht
      simpa only [List.length_cons] using congrArg Nat.succ (ih _ _ v hv)

/-- The per-node factorial ratios telescope probabilistically. Invalid tail
selections have zero parent weight and do not create an arity factor. -/
theorem total_weight_one (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (hw : w.length ≤ rankSum p is) (hz : z.length ≤ rankSum q is) :
    ((terms p q is w z).map Prod.fst).sum = 1 := by
  induction is generalizing w z with
  | nil =>
      have hw0 : w = [] := by simpa using (Nat.le_zero.mp hw)
      have hz0 : z = [] := by simpa using (Nat.le_zero.mp hz)
      subst w; subst z; simp [terms]
  | cons i is ih =>
      simp only [terms, flatMap_sum, weight_cons_map]
      have each (a b : Words) :
          branchWeight p q i is w z a b *
            ((terms p q is a.2 b.2).map Prod.fst).sum = branchWeight p q i is w z a b := by
        by_cases ht : a.2.length ≤ rankSum p is ∧ b.2.length ≤ rankSum q is
        · rw [ih a.2 b.2 ht.1 ht.2, mul_one]
        · have hbad : rankSum p is < a.2.length ∨ rankSum q is < b.2.length := by omega
          rcases hbad with hp | hq
          · have he := splitWeight_unavailable_factor (p i) (rankSum p is) w.length a (Or.inr hp)
            simp [branchWeight, he]
          · have he := splitWeight_unavailable_factor (q i) (rankSum q is) z.length b (Or.inr hq)
            simp [branchWeight, he]
      apply Eq.trans (b := ((splits z).map (fun b => ((splits w).map
        (fun a => branchWeight p q i is w z a b)).sum)).sum)
      · apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        exact each a b
      · exact binary_joint_weight_sum (p i) (q i) (rankSum p is) (rankSum q is) w z hw hz

/-- Nonzero coefficients use only available actual slots of EACH input. -/
theorem nonzero_admissible (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (t : Term) (ht : t ∈ terms p q is w z) (hn : t.1 ≠ 0) :
    admissibleWords p q is t.2 := by
  induction is generalizing w z t with
  | nil =>
      simp only [terms] at ht
      split_ifs at ht with h
      · simp only [List.mem_singleton] at ht; subst t; rfl
      · simp at ht
  | cons i is ih =>
      simp only [terms, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨b, _, a, _, v, hv, rfl⟩ := ht
      have hb : branchWeight p q i is w z a b ≠ 0 := (mul_ne_zero_iff.mp hn).1
      have hvn : v.1 ≠ 0 := (mul_ne_zero_iff.mp hn).2
      have hL : splitWeight (p i) (rankSum p is) w.length a ≠ 0 := (mul_ne_zero_iff.mp hb).2
      have hR : splitWeight (q i) (rankSum q is) z.length b ≠ 0 := (mul_ne_zero_iff.mp hb).1
      refine ⟨?_, ?_, ih _ _ v hv hvn⟩
      · by_contra h
        exact hL (splitWeight_unavailable_factor _ _ _ a (Or.inl (Nat.lt_of_not_ge h)))
      · by_contra h
        exact hR (splitWeight_unavailable_factor _ _ _ b (Or.inl (Nat.lt_of_not_ge h)))

theorem normalizedValue_eq_selectedValue (p q : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (is : List ι) (ws : List Words)
    (h : admissibleWords p q is ws) :
    normalizedValue p q U is ws = selectedValue p q U is ws := by
  induction is generalizing ws with
  | nil => rfl
  | cons i is ih =>
      cases ws with
      | nil => exact False.elim h
      | cons a ws =>
          obtain ⟨hw, hz, ht⟩ := h
          change leftNormalized (p i) a.1
            (rightNormalized (q i) a.2 (jointDiagonal _ _ (U i))) *
              normalizedValue p q U is ws = _
          rw [← selectedBoth_joint _ _ _ _ _ hw hz, ih ws ht]
          rfl

/-- Faithful joint equality for the SAME actual selected finite tensor
product, all ordered factors and both physical spin variables. -/
theorem actual_selected_product (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (is : List ι) (w z : List SpinIndex)
    (hw : w.length ≤ rankSum p is) (hz : z.length ≤ rankSum q is) :
    jointDiagonal _ _ (selectedBoth (rankSum p is) (rankSum q is) w z (product p q U is)) =
      ((terms p q is w z).map (fun t => (t.1 : ℂ) • selectedValue p q U is t.2)).sum := by
  rw [selectedBoth_joint _ _ _ _ _ hw hz, normalized_product]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hn : t.1 = 0
  · simp only [hn, Complex.ofReal_zero, zero_smul]
  · rw [normalizedValue_eq_selectedValue p q U is t.2 (nonzero_admissible p q is w z t ht hn)]

theorem ordered_budget (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (hw : w.length ≤ rankSum p is) (hz : z.length ≤ rankSum q is)
    (F : Term → ℝ) (C : ℝ) (hF : ∀ t ∈ terms p q is w z, F t ≤ C) :
    ((terms p q is w z).map (fun t => t.1 * F t)).sum ≤ C := by
  have hs (L : List Term) (hL : ∀ t ∈ L, 0 ≤ t.1 ∧ F t ≤ C) :
      (L.map (fun t => t.1 * F t)).sum ≤ (L.map (fun t => t.1 * C)).sum := by
    induction L with
    | nil => simp
    | cons t L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hL t (by simp)).2 (hL t (by simp)).1)
          (ih (fun v hv => hL v (by simp [hv])))
  calc
    _ ≤ ((terms p q is w z).map (fun t => t.1 * C)).sum :=
      hs _ (fun t ht => ⟨terms_nonneg p q is w z t ht, hF t ht⟩)
    _ = C := by rw [List.sum_map_mul_right, total_weight_one p q is w z hw hz, one_mul]

/-- Every selected position is assigned once, in each independent spin. -/
theorem terms_balance (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (t : Term) (ht : t ∈ terms p q is w z) :
    (t.2.map (fun a => a.1.length)).sum = w.length ∧
      (t.2.map (fun a => a.2.length)).sum = z.length := by
  induction is generalizing w z t with
  | nil =>
      simp only [terms] at ht
      split_ifs at ht with h
      · obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_singleton] at ht
        subst t
        exact ⟨rfl, rfl⟩
      · simp at ht
  | cons i is ih =>
      simp only [terms, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨b, hb, a, ha, v, hv, rfl⟩ := ht
      have hA := split_lengths w a ha
      have hB := split_lengths z b hb
      obtain ⟨hL, hR⟩ := ih _ _ v hv
      simp only [List.map_cons, List.sum_cons]
      constructor <;> omega

/-- Total output ranks of the actual selected factors in their original order. -/
def selectedRanks (p q : ι → ℕ) : List ι → List Words → ℕ × ℕ
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)
  | i :: is, a :: ws =>
      (remainingSlots (p i) a.1 + (selectedRanks p q is ws).1,
       remainingSlots (q i) a.2 + (selectedRanks p q is ws).2)

theorem selectedRanks_budget (p q : ι → ℕ) (is : List ι) (ws : List Words)
    (h : admissibleWords p q is ws) :
    (selectedRanks p q is ws).1 + (ws.map (fun a => a.1.length)).sum = rankSum p is ∧
      (selectedRanks p q is ws).2 + (ws.map (fun a => a.2.length)).sum = rankSum q is := by
  induction is generalizing ws with
  | nil => subst ws; exact ⟨rfl, rfl⟩
  | cons i is ih =>
      cases ws with
      | nil => exact False.elim h
      | cons a ws =>
          obtain ⟨hw, hz, ht⟩ := h
          obtain ⟨hL, hR⟩ := ih ws ht
          simp only [selectedRanks, List.map_cons, List.sum_cons,
            remainingSlots_eq_sub, rankSum]
          constructor <;> omega

/-- Nonzero terms have exactly the original selected output valence,
not merely an upper bound or a different target tensor space. -/
theorem actual_term_valence (p q : ι → ℕ) (is : List ι) (w z : List SpinIndex)
    (t : Term) (ht : t ∈ terms p q is w z) (hn : t.1 ≠ 0) :
    selectedRanks p q is t.2 =
      (remainingSlots (rankSum p is) w, remainingSlots (rankSum q is) z) := by
  obtain ⟨hL, hR⟩ := selectedRanks_budget p q is t.2 (nonzero_admissible p q is w z t ht hn)
  obtain ⟨hW, hZ⟩ := terms_balance p q is w z t ht
  apply Prod.ext <;> simp only [remainingSlots_eq_sub] <;> omega

/-- Every admissible selected factor product is an ORIGINAL actual tensor
of the stated ranks. Its existence is derived by actual symmetric products. -/
theorem selectedValue_exists (p q : ι → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (is : List ι) (ws : List Words) (h : admissibleWords p q is ws) :
    ∃ T : MixedInput ℂ (selectedRanks p q is ws).1 (selectedRanks p q is ws).2,
      jointDiagonal _ _ T = selectedValue p q U is ws := by
  induction is generalizing ws with
  | nil =>
      refine ⟨product p q U [], ?_⟩
      change jointDiagonal (rankSum p []) (rankSum q []) (product p q U []) = 1
      rw [joint_product]
      rfl
  | cons i is ih =>
      cases ws with
      | nil => exact False.elim h
      | cons a ws =>
          obtain ⟨hw, hz, ht⟩ := h
          obtain ⟨T, hT⟩ := ih ws ht
          refine ⟨SymmetricTensorProduct.symmetricProduct _ _ _ _
            (selectedBoth (p i) (q i) a.1 a.2 (U i)) T, ?_⟩
          simp only [selectedRanks]
          rw [SymmetricTensorProduct.joint_symmetricProduct, hT]
          rfl

end ProjectiveTwistorEinsteinGerms.OrderedProductSelection
end
