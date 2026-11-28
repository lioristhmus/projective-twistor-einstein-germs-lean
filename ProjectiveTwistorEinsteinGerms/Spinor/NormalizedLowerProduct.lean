module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedFreeIndexPolynomial
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedLowerProduct

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial
open scoped BigOperators

/-- Apply every selected derivative once, preserving its word position. -/
def wordDerivative : List SpinIndex → Poly → Poly
  | [], f => f
  | a :: w, f => wordDerivative w (pderiv a f)

/-- One pair per position, retaining repeated labels and deleting exactly
that occurrence. The other derivative positions keep their original order. -/
def erasurePairs : List SpinIndex → List (SpinIndex × List SpinIndex)
  | [] => []
  | a :: w => (a, w) :: (erasurePairs w).map (fun t => (t.1, a :: t.2))

def openingSum (w : List SpinIndex) (f : Poly) (c : SpinIndex) : Poly :=
  ((erasurePairs w).map (fun t => epsilonLower t.1 c • wordDerivative t.2 f)).sum

def normalized (p : ℕ) (w : List SpinIndex) (f : Poly) : Poly :=
  ((p.descFactorial w.length : ℕ) : ℂ)⁻¹ • wordDerivative w f

def normalizedOpening (p : ℕ) (w : List SpinIndex) (f : Poly) (c : SpinIndex) : Poly :=
  ((erasurePairs w).map (fun t => epsilonLower t.1 c • normalized p t.2 f)).sum

theorem erasurePairs_length (w : List SpinIndex) : (erasurePairs w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [erasurePairs, ih]

theorem erasurePairs_get (w : List SpinIndex) (j : ℕ) :
    (erasurePairs w)[j]? = (w[j]?).map (fun a => (a, w.eraseIdx j)) := by
  induction w generalizing j with
  | nil => simp [erasurePairs]
  | cons a w ih =>
    cases j with
    | zero => simp [erasurePairs]
    | succ j => simp [erasurePairs, ih, Function.comp_def]

theorem erased_length (w : List SpinIndex) (t : SpinIndex × List SpinIndex)
    (ht : t ∈ erasurePairs w) : t.2.length = w.length - 1 := by
  induction w generalizing t with
  | nil => simp [erasurePairs] at ht
  | cons a w ih =>
    simp only [erasurePairs, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · simp
    · have hw : 0 < w.length := by
        cases w with
        | nil => simp [erasurePairs] at hs
        | cons b w => simp
      simp only [List.length_cons, ih s hs, Nat.add_sub_cancel]
      omega

theorem wordDerivative_zero (w : List SpinIndex) : wordDerivative w (0 : Poly) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa only [wordDerivative, map_zero] using ih

theorem wordDerivative_add (w : List SpinIndex) (f g : Poly) :
    wordDerivative w (f + g) = wordDerivative w f + wordDerivative w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih => simp only [wordDerivative, map_add, ih]

theorem wordDerivative_smul (w : List SpinIndex) (z : ℂ) (f : Poly) :
    wordDerivative w (z • f) = z • wordDerivative w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [wordDerivative, (pderiv _).map_smul, ih]

theorem wordDerivative_pderiv_comm (w : List SpinIndex) (a : SpinIndex) (f : Poly) :
    wordDerivative w (pderiv a f) = pderiv a (wordDerivative w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    change wordDerivative w (pderiv b (pderiv a f)) = pderiv a (wordDerivative w (pderiv b f))
    rw [pderiv_comm b a]
    exact ih (pderiv b f)

theorem wordDerivative_cons_outer (a : SpinIndex) (w : List SpinIndex) (f : Poly) :
    wordDerivative (a :: w) f = pderiv a (wordDerivative w f) :=
  wordDerivative_pderiv_comm w a f

theorem pderiv_lower (a c : SpinIndex) (f : Poly) :
    pderiv a (lower f c) = lower (pderiv a f) c + epsilonLower a c • f := by
  fin_cases a <;> fin_cases c <;> simp [lower, epsilonLower]
  all_goals ring

/-- The ordinary product rule, with exactly one signed opened term for
each incident position and with no partner-degree multiplier. -/
theorem wordDerivative_lower (w : List SpinIndex) (f : Poly) (c : SpinIndex) :
    wordDerivative w (lower f c) = lower (wordDerivative w f) c + openingSum w f c := by
  induction w generalizing f with
  | nil => simp [wordDerivative, openingSum, erasurePairs]
  | cons a w ih =>
    rw [wordDerivative, pderiv_lower, wordDerivative_add, wordDerivative_smul, ih]
    simp only [wordDerivative, openingSum, erasurePairs, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def]
    ring

theorem normalizedOpening_factor (p : ℕ) (w : List SpinIndex) (f : Poly) (c : SpinIndex) :
    normalizedOpening p w f c = ((p.descFactorial (w.length - 1) : ℕ) : ℂ)⁻¹ •
      openingSum w f c := by
  have hs (l : List (SpinIndex × List SpinIndex))
      (hl : ∀ t ∈ l, t.2.length = w.length - 1) :
      (l.map (fun t => epsilonLower t.1 c • normalized p t.2 f)).sum =
        ((p.descFactorial (w.length - 1) : ℕ) : ℂ)⁻¹ •
          (l.map (fun t => epsilonLower t.1 c • wordDerivative t.2 f)).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [normalized, hl t (by simp), ih (fun s hs => hl s (by simp [hs]))]
      congr 1
      exact smul_comm _ _ _
  exact hs _ (erased_length w)

theorem normalization_ne_zero (p h : ℕ) (hh : h ≤ p) :
    ((p.descFactorial h : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hh)

theorem ratio_cancel (x y z : ℂ) (hx : x ≠ 0) :
    (x / y) * (x * z)⁻¹ = (y * z)⁻¹ := by
  rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
  calc
    _ = (x * x⁻¹) * (z⁻¹ * y⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hx, one_mul]

/-- The interior source formula: every normalized derivative and every
single-position deletion uses its actual falling factorial. -/
theorem normalized_lower_interior (n : ℕ) (w : List SpinIndex) (f : Poly) (c : SpinIndex)
    (hh : w.length < n + 1) :
    normalized (n + 1) w (lower f c) =
      ((((n + 1 - w.length : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) •
          lower (normalized n w f) c +
        (((n + 1 : ℕ) : ℂ))⁻¹ • normalizedOpening n w f c := by
  cases w with
  | nil =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [normalized, wordDerivative, normalizedOpening, erasurePairs, div_self hn]
  | cons a w =>
    have hx : (((n - w.length : ℕ) : ℂ)) ≠ 0 := by
      have hn : 0 < n - w.length := by simp only [List.length_cons] at hh; omega
      exact_mod_cast Nat.ne_of_gt hn
    have hfirst :
        ((((n + 1 - (w.length + 1) : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) *
            ((n.descFactorial (w.length + 1) : ℕ) : ℂ)⁻¹ =
          (((n + 1).descFactorial (w.length + 1) : ℕ) : ℂ)⁻¹ := by
      rw [Nat.succ_sub_succ, Nat.descFactorial_succ, Nat.succ_descFactorial_succ,
        Nat.cast_mul, Nat.cast_mul]
      exact ratio_cancel _ _ _ hx
    have hopen : (((n + 1 : ℕ) : ℂ))⁻¹ * ((n.descFactorial w.length : ℕ) : ℂ)⁻¹ =
        (((n + 1).descFactorial (w.length + 1) : ℕ) : ℂ)⁻¹ := by
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
    rw [normalized, wordDerivative_lower, smul_add, normalizedOpening_factor]
    simp only [normalized, List.length_cons, Nat.add_sub_cancel, lower_smul, smul_smul]
    rw [hfirst, hopen]

/-- Homogeneous differentiation is proved from monomial support, without
requiring the unavailable EulerIdentity compiled dependency. -/
theorem pderiv_homogeneous_successor (n : ℕ) (f : Poly) (h : f.IsHomogeneous (n + 1))
    (a : SpinIndex) : (pderiv a f).IsHomogeneous n := by
  classical
  change f.IsWeightedHomogeneous 1 (n + 1) at h
  change (pderiv a f).IsWeightedHomogeneous 1 n
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at h
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq => ?_) (fun z p _ hp => ?_) h
  · rintro _ ⟨m, hm, rfl⟩
    simp only [single_eq_monomial, pderiv_monomial, one_mul]
    by_cases ha : m a = 0
    · rw [ha, Nat.cast_zero, monomial_zero]
      exact isWeightedHomogeneous_zero ℂ 1 n
    · apply isWeightedHomogeneous_monomial
      rw [← add_right_cancel_iff (a := 1), ← hm]
      exact Finsupp.weight_sub_single_add (w := (1 : SpinIndex → ℕ)) ha
  · rw [map_zero]
    exact isWeightedHomogeneous_zero ℂ 1 n
  · rw [map_add]
    exact hp.add hq
  · rw [(pderiv _).map_smul]
    exact (weightedHomogeneousSubmodule ℂ 1 n).smul_mem z hp

theorem wordDerivative_above_degree (n : ℕ) (f : Poly) (hf : f.IsHomogeneous n)
    (w : List SpinIndex) (hw : n < w.length) : wordDerivative w f = 0 := by
  induction n generalizing f w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons a w => rw [wordDerivative, homogeneous_zero_derivative f hf a, wordDerivative_zero]
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons a w =>
      exact ih (pderiv a f) (pderiv_homogeneous_successor n f hf a) w (by
        simp only [List.length_cons] at hw
        omega)

/-- Saturation h=p: the lower summand is absent, so the expression never
mentions the zero denominator (p-1)_p. -/
theorem normalized_lower_saturated (n : ℕ) (w : List SpinIndex) (f : Poly) (c : SpinIndex)
    (hf : f.IsHomogeneous n) (hw : w.length = n + 1) :
    normalized (n + 1) w (lower f c) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • normalizedOpening n w f c := by
  rw [normalized, wordDerivative_lower,
    wordDerivative_above_degree n f hf w (by omega)]
  have hz : lower (0 : Poly) c = 0 := by simp [lower]
  rw [hz, zero_add, normalizedOpening_factor, smul_smul, hw]
  simp only [Nat.add_sub_cancel]
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]

theorem zero_selected_derivatives (p : ℕ) (f : Poly) (c : SpinIndex) :
    normalized p [] (lower f c) = lower f c ∧ normalizedOpening p [] f c = 0 := by
  simp [normalized, wordDerivative, normalizedOpening, erasurePairs]

theorem contract_add (T S : FreePoly) :
    contract (fun c => T c + S c) = contract T + contract S := by
  simp only [contract, mul_add]
  ring

theorem contract_smul (z : ℂ) (T : FreePoly) :
    contract (fun c => z • T c) = z • contract T := by
  simp only [contract, mul_smul_comm, smul_add]

/-- Multiplication by u kills the retained raw lower term. Exactly 1/p
remains before the alternating edge is paired with its partner. -/
theorem contract_normalized_lower (n : ℕ) (w : List SpinIndex) (f : Poly) :
    contract (fun c => normalized (n + 1) w (lower f c)) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • contract (fun c => normalizedOpening n w f c) := by
  cases w with
  | nil =>
    simp [normalized, wordDerivative, normalizedOpening, erasurePairs, contract, lower]
    ring
  | cons a w =>
    have he : (fun c => normalized (n + 1) (a :: w) (lower f c)) =
        fun c => ((((n + 1).descFactorial (w.length + 1) : ℕ) : ℂ))⁻¹ •
          lower (wordDerivative (a :: w) f) c +
          ((((n + 1).descFactorial (w.length + 1) : ℕ) : ℂ))⁻¹ • openingSum (a :: w) f c := by
      funext c
      rw [normalized, wordDerivative_lower, smul_add]
      rfl
    have ho : (fun c => normalizedOpening n (a :: w) f c) =
        fun c => (((n.descFactorial w.length : ℕ) : ℂ))⁻¹ • openingSum (a :: w) f c := by
      funext c
      rw [normalizedOpening_factor]
      rfl
    rw [he, ho, contract_add, contract_smul, contract_smul, contract_lower, smul_zero,
      zero_add, contract_smul, smul_smul]
    congr 1
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]

theorem alternating_pair_forward (b c : SpinIndex) :
    (∑ a : SpinIndex, epsilonUpper b a * epsilonLower a c) =
      if b = c then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]

theorem alternating_pair_reverse (b c : SpinIndex) :
    (∑ a : SpinIndex, epsilonUpper a b * epsilonLower a c) =
      -(if b = c then 1 else 0) := by
  fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]

theorem wordDerivative_homogeneous (p : ℕ) (w : List SpinIndex) (g : Poly)
    (hg : g.IsHomogeneous p) (hw : w.length ≤ p) :
    (wordDerivative w g).IsHomogeneous (p - w.length) := by
  induction w generalizing p g with
  | nil => simpa only [wordDerivative, List.length_nil, Nat.sub_zero] using hg
  | cons a w ih =>
    cases p with
    | zero => simp at hw
    | succ p =>
      simpa only [wordDerivative, List.length_cons, Nat.succ_sub_succ] using
        ih p (pderiv a g) (pderiv_homogeneous_successor p g hg a) (by
          simp only [List.length_cons] at hw
          omega)

/-- Euler's released-partner factor cancels the falling-factorial ratio.
Thus an opened edge contributes no extra partner-degree multiplier. -/
theorem released_partner_cancel (p : ℕ) (w : List SpinIndex) (g : Poly)
    (hg : g.IsHomogeneous p) (hw : w.length < p) :
    contract (fun a => normalized p (a :: w) g) = normalized p w g := by
  have hx : (((p - w.length : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hw)
  simp only [contract, normalized, List.length_cons, wordDerivative_cons_outer,
    mul_smul_comm, ← smul_add]
  rw [euler_two (p - w.length) (wordDerivative w g)
    (wordDerivative_homogeneous p w g hg (Nat.le_of_lt hw)), smul_smul]
  congr 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, mul_inv_rev]
  calc
    _ = (((p.descFactorial w.length : ℕ) : ℂ))⁻¹ *
        ((((p - w.length : ℕ) : ℂ))⁻¹ * (((p - w.length : ℕ) : ℂ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hx, mul_one]

end ProjectiveTwistorEinsteinGerms.NormalizedLowerProduct
end
