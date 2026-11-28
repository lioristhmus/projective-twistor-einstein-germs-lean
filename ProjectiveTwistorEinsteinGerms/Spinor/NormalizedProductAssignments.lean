module

public import ProjectiveTwistorEinsteinGerms.Arithmetic.NormalizedAssignmentWeights
public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedLowerProduct
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedProductAssignments

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open scoped BigOperators

/-- Each derivative POSITION chooses one factor. Repeated labels are not merged. -/
def splits : List SpinIndex → List (List SpinIndex × List SpinIndex)
  | [] => [([], [])]
  | a :: w => (splits w).map (fun z => (a :: z.1, z.2)) ++
      (splits w).map (fun z => (z.1, a :: z.2))

theorem split_lengths (w : List SpinIndex) (z : List SpinIndex × List SpinIndex)
    (hz : z ∈ splits w) : z.1.length + z.2.length = w.length := by
  induction w generalizing z with
  | nil => simp only [splits, List.mem_singleton] at hz; subst z; rfl
  | cons a w ih =>
      simp only [splits, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · simp only [List.length_cons]; have := ih v hv; omega
      · simp only [List.length_cons]; have := ih v hv; omega

/-- Exact ordinary Leibniz on the original word, before normalization. -/
theorem word_product (w : List SpinIndex) (f g : Poly) :
    wordDerivative w (f * g) =
      ((splits w).map (fun z => wordDerivative z.1 f * wordDerivative z.2 g)).sum := by
  induction w generalizing f g with
  | nil => simp [splits, wordDerivative]
  | cons a w ih =>
      rw [wordDerivative, pderiv_mul, wordDerivative_add, ih, ih]
      simp only [splits, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, wordDerivative]

theorem falling_step (p q a b : ℕ) :
    p.descFactorial (a + 1) * q.descFactorial b +
        p.descFactorial a * q.descFactorial (b + 1) =
      (p + q - (a + b)) * (p.descFactorial a * q.descFactorial b) := by
  by_cases ha : a ≤ p
  · by_cases hb : b ≤ q
    · rw [Nat.descFactorial_succ p a, Nat.descFactorial_succ q b]
      have he : (p - a) + (q - b) = p + q - (a + b) := by omega
      calc
        _ = ((p - a) + (q - b)) * (p.descFactorial a * q.descFactorial b) := by ring
        _ = _ := by rw [he]
    · have hz : q.descFactorial b = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hb)
      simp [hz]
  · have hz : p.descFactorial a = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge ha)
    simp [hz]

/-- Per-position assignments have exactly the original falling-factorial
total, without replacing their multiplicities by an arity estimate. -/
theorem split_falling_sum (p q : ℕ) (w : List SpinIndex) :
    ((splits w).map (fun z => p.descFactorial z.1.length *
      q.descFactorial z.2.length)).sum = (p + q).descFactorial w.length := by
  induction w with
  | nil => simp [splits]
  | cons a w ih =>
      simp only [splits, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.length_cons]
      have hs (L : List (List SpinIndex × List SpinIndex))
          (hL : ∀ z ∈ L, z.1.length + z.2.length = w.length) :
          (L.map (fun z => p.descFactorial (z.1.length + 1) *
            q.descFactorial z.2.length)).sum +
          (L.map (fun z => p.descFactorial z.1.length *
            q.descFactorial (z.2.length + 1))).sum =
          (p + q - w.length) *
            (L.map (fun z => p.descFactorial z.1.length *
              q.descFactorial z.2.length)).sum := by
        induction L with
        | nil => simp
        | cons z L ihL =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have he := falling_step p q z.1.length z.2.length
            rw [hL z (by simp)] at he
            have ht := ihL (fun v hv => hL v (by simp [hv]))
            omega
      rw [hs _ (split_lengths w), ih, Nat.descFactorial_succ]

def splitWeight (p q h : ℕ) (z : List SpinIndex × List SpinIndex) : ℝ :=
  ((p.descFactorial z.1.length : ℝ) * (q.descFactorial z.2.length : ℝ)) /
    ((p + q).descFactorial h : ℝ)

theorem splitWeight_nonneg (p q h : ℕ) (z : List SpinIndex × List SpinIndex) :
    0 ≤ splitWeight p q h z := by unfold splitWeight; positivity

theorem splitWeight_sum (p q : ℕ) (w : List SpinIndex) (hw : w.length ≤ p + q) :
    ((splits w).map (splitWeight p q w.length)).sum = 1 := by
  have he : ((splits w).map (fun z => (p.descFactorial z.1.length : ℝ) *
      (q.descFactorial z.2.length : ℝ))).sum =
        ((p + q).descFactorial w.length : ℝ) := by
    have hc (L : List (List SpinIndex × List SpinIndex)) :
        (L.map (fun z => (p.descFactorial z.1.length : ℝ) *
          (q.descFactorial z.2.length : ℝ))).sum =
        ((L.map (fun z => p.descFactorial z.1.length *
          q.descFactorial z.2.length)).sum : ℕ) := by
      induction L with
      | nil => simp
      | cons z L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add,
          Nat.cast_mul, ih]
    rw [hc, split_falling_sum]
  have hd : ((p + q).descFactorial w.length : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hw))
  change ((splits w).map (fun z =>
    ((p.descFactorial z.1.length : ℝ) * (q.descFactorial z.2.length : ℝ)) *
      ((p + q).descFactorial w.length : ℝ)⁻¹)).sum = 1
  rw [List.sum_map_mul_right, he, mul_inv_cancel₀ hd]

/-- This equality also covers saturation: an excessive local word has zero
derivative by the proved homogeneous-degree bound. -/
theorem recover_word (p : ℕ) (w : List SpinIndex) (f : Poly)
    (hf : f.IsHomogeneous p) :
    wordDerivative w f = (p.descFactorial w.length : ℂ) • normalized p w f := by
  by_cases hw : w.length ≤ p
  · simp only [normalized, smul_smul,
      mul_inv_cancel₀ (normalization_ne_zero p w.length hw), one_smul]
  · rw [normalized, wordDerivative_above_degree p f hf w (Nat.lt_of_not_ge hw)]
    simp only [smul_zero]

/-- Exact normalized mixed partials use the original falling factorial in
every factor. Available selections give the convex formula below. -/
theorem normalized_word_product (p q : ℕ) (w : List SpinIndex) (f g : Poly)
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous q) :
    normalized (p + q) w (f * g) =
      ((splits w).map (fun z => (splitWeight p q w.length z : ℂ) •
        (normalized p z.1 f * normalized q z.2 g))).sum := by
  have point (z : List SpinIndex × List SpinIndex) :
      (((p + q).descFactorial w.length : ℂ))⁻¹ •
          (wordDerivative z.1 f * wordDerivative z.2 g) =
        (splitWeight p q w.length z : ℂ) •
          (normalized p z.1 f * normalized q z.2 g) := by
    rw [recover_word p z.1 f hf, recover_word q z.2 g hg]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    dsimp only [splitWeight]
    push_cast
    ring
  have hs (L : List (List SpinIndex × List SpinIndex)) :
      (((p + q).descFactorial w.length : ℂ))⁻¹ •
          (L.map (fun z => wordDerivative z.1 f * wordDerivative z.2 g)).sum =
        (L.map (fun z => (splitWeight p q w.length z : ℂ) •
          (normalized p z.1 f * normalized q z.2 g))).sum := by
    induction L with
    | nil => simp
    | cons z L ih => simp only [List.map_cons, List.sum_cons, smul_add, point, ih]
  rw [normalized, word_product]
  exact hs (splits w)

/-- Omitting a saturated-out factor leaves the exact position sum unchanged. -/
theorem splitWeight_unavailable_factor (p q h : ℕ)
    (z : List SpinIndex × List SpinIndex)
    (hz : p < z.1.length ∨ q < z.2.length) : splitWeight p q h z = 0 := by
  rcases hz with hp | hq
  · simp [splitWeight, Nat.descFactorial_eq_zero_iff_lt.mpr hp]
  · simp [splitWeight, Nat.descFactorial_eq_zero_iff_lt.mpr hq]

/-- Even though every derivative position branches, convex averaging does
not multiply a common budget by the number of positions or assignments. -/
theorem split_budget (p q : ℕ) (w : List SpinIndex) (hw : w.length ≤ p + q)
    (F : (List SpinIndex × List SpinIndex) → ℝ) (C : ℝ)
    (hF : ∀ z ∈ splits w, F z ≤ C) :
    ((splits w).map (fun z => splitWeight p q w.length z * F z)).sum ≤ C := by
  have hs (L : List (List SpinIndex × List SpinIndex))
      (hL : ∀ z ∈ L, F z ≤ C) :
      (L.map (fun z => splitWeight p q w.length z * F z)).sum ≤
        (L.map (fun z => splitWeight p q w.length z * C)).sum := by
    induction L with
    | nil => simp
    | cons z L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (hL z (by simp))
          (splitWeight_nonneg p q w.length z))
          (ih (fun v hv => hL v (by simp [hv])))
  calc
    _ ≤ ((splits w).map (fun z => splitWeight p q w.length z * C)).sum := hs _ hF
    _ = C := by rw [List.sum_map_mul_right, splitWeight_sum p q w hw, one_mul]

/-- The actual normalized product AND nonnegative weight-one certificate,
for arbitrary homogeneous inputs and every available selected word. -/
theorem normalized_product_convex (p q : ℕ) (w : List SpinIndex)
    (hw : w.length ≤ p + q) (f g : Poly)
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous q) :
    normalized (p + q) w (f * g) =
      ((splits w).map (fun z => (splitWeight p q w.length z : ℂ) •
        (normalized p z.1 f * normalized q z.2 g))).sum ∧
      ((splits w).map (splitWeight p q w.length)).sum = 1 ∧
      (∀ z ∈ splits w, 0 ≤ splitWeight p q w.length z) := by
  exact ⟨normalized_word_product p q w f g hf hg, splitWeight_sum p q w hw,
    fun z _ => splitWeight_nonneg p q w.length z⟩

end ProjectiveTwistorEinsteinGerms.NormalizedProductAssignments
end
