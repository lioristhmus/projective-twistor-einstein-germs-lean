module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedPolynomial
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedWordExpansion

open scoped BigOperators

/-- Finite ordered terms BEFORE collecting coefficients. Opposite coefficients
and repeated words remain separate entries. Multiplication concatenates factors. -/
abbrev Expansion (σ : Type*) := List (ℂ × List σ)

def word {σ : Type*} (v : List σ) : Expansion σ := [(1, v)]
def atom {σ : Type*} (z : σ) : Expansion σ := word [z]
def constant {σ : Type*} (c : ℂ) : Expansion σ := [(c, [])]
def scale {σ : Type*} (c : ℂ) (P : Expansion σ) : Expansion σ :=
  P.map (fun t => (c * t.1, t.2))
def negate {σ : Type*} (P : Expansion σ) : Expansion σ := scale (-1) P
def subtract {σ : Type*} (P Q : Expansion σ) : Expansion σ := P ++ negate Q
def multiply {σ : Type*} (P Q : Expansion σ) : Expansion σ :=
  P.flatMap (fun t => Q.map (fun u => (t.1 * u.1, t.2 ++ u.2)))

/-- Only the order of ADDITIVE summands is chosen. No input factor is sorted. -/
def finiteSum {ι σ : Type*} [Fintype ι] (F : ι → Expansion σ) : Expansion σ :=
  Finset.univ.toList.flatMap F

def wordWeight {σ : Type*} (w : σ → ℕ) : List σ → ℕ
  | [] => 0
  | z :: v => w z + wordWeight w v

theorem wordWeight_append {σ : Type*} (w : σ → ℕ) (u v : List σ) :
    wordWeight w (u ++ v) = wordWeight w u + wordWeight w v := by
  induction u with
  | nil => simp [wordWeight]
  | cons z u ih => simp only [List.cons_append, wordWeight, ih, Nat.add_assoc]

/-- Every individual nonzero-coefficient term has this weight, including
terms that will cancel after commutative polynomial evaluation. -/
def Homogeneous {σ : Type*} (w : σ → ℕ) (n : ℕ) (P : Expansion σ) : Prop :=
  ∀ t ∈ P, t.1 ≠ 0 → wordWeight w t.2 = n

theorem homogeneous_nil {σ : Type*} (w : σ → ℕ) (n : ℕ) : Homogeneous w n [] := by
  intro t ht
  cases ht

theorem homogeneous_word {σ : Type*} (w : σ → ℕ) (v : List σ) :
    Homogeneous w (wordWeight w v) (word v) := by
  intro t ht _
  have he : t = (1, v) := by simpa only [word, List.mem_singleton] using ht
  subst t
  rfl

theorem homogeneous_atom {σ : Type*} (w : σ → ℕ) (z : σ) :
    Homogeneous w (w z) (atom z) := by
  simpa only [atom, wordWeight, Nat.add_zero] using homogeneous_word w [z]

theorem homogeneous_constant {σ : Type*} (w : σ → ℕ) (c : ℂ) :
    Homogeneous w 0 (constant c) := by
  intro t ht _
  have he : t = (c, []) := by simpa only [constant, List.mem_singleton] using ht
  subst t
  rfl

theorem homogeneous_append {σ : Type*} {w : σ → ℕ} {n : ℕ} {P Q : Expansion σ}
    (hP : Homogeneous w n P) (hQ : Homogeneous w n Q) : Homogeneous w n (P ++ Q) := by
  intro t ht hn
  rcases List.mem_append.mp ht with h | h
  · exact hP t h hn
  · exact hQ t h hn

theorem homogeneous_scale {σ : Type*} {w : σ → ℕ} {n : ℕ} (c : ℂ) {P : Expansion σ}
    (hP : Homogeneous w n P) : Homogeneous w n (scale c P) := by
  intro t ht hn
  obtain ⟨⟨d, v⟩, hd, rfl⟩ := List.mem_map.mp ht
  exact hP (d, v) hd (mul_ne_zero_iff.mp hn).2

theorem homogeneous_scale_zero {σ : Type*} (w : σ → ℕ) (n : ℕ) (P : Expansion σ) :
    Homogeneous w n (scale 0 P) := by
  intro t ht hn
  obtain ⟨⟨d, v⟩, _, rfl⟩ := List.mem_map.mp ht
  exact False.elim (hn (zero_mul d))

theorem homogeneous_subtract {σ : Type*} {w : σ → ℕ} {n : ℕ} {P Q : Expansion σ}
    (hP : Homogeneous w n P) (hQ : Homogeneous w n Q) : Homogeneous w n (subtract P Q) :=
  homogeneous_append hP (homogeneous_scale (-1) hQ)

theorem homogeneous_multiply {σ : Type*} {w : σ → ℕ} {n m : ℕ} {P Q : Expansion σ}
    (hP : Homogeneous w n P) (hQ : Homogeneous w m Q) :
    Homogeneous w (n + m) (multiply P Q) := by
  intro t ht hn
  obtain ⟨⟨c, u⟩, hc, hrest⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨d, v⟩, hd, rfl⟩ := List.mem_map.mp hrest
  exact (wordWeight_append w u v).trans
    (congrArg₂ (· + ·) (hP (c, u) hc (mul_ne_zero_iff.mp hn).1)
      (hQ (d, v) hd (mul_ne_zero_iff.mp hn).2))

theorem homogeneous_finiteSum {ι σ : Type*} [Fintype ι] {w : σ → ℕ} {n : ℕ}
    (F : ι → Expansion σ) (hF : ∀ i, Homogeneous w n (F i)) :
    Homogeneous w n (finiteSum F) := by
  intro t ht hn
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  exact hF i t hi hn

def wordValue {σ A : Type*} [Monoid A] (f : σ → A) : List σ → A
  | [] => 1
  | z :: v => f z * wordValue f v

theorem wordValue_append {σ A : Type*} [Monoid A] (f : σ → A) (u v : List σ) :
    wordValue f (u ++ v) = wordValue f u * wordValue f v := by
  induction u with
  | nil => simp [wordValue]
  | cons z u ih => simp only [List.cons_append, wordValue, ih, mul_assoc]

def evaluate {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A) : Expansion σ → A
  | [] => 0
  | (c, v) :: P => c • wordValue f v + evaluate f P

theorem evaluate_append {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A)
    (P Q : Expansion σ) : evaluate f (P ++ Q) = evaluate f P + evaluate f Q := by
  induction P with
  | nil => simp [evaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      simp only [List.cons_append, evaluate, ih, add_assoc]

theorem evaluate_word {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A) (v : List σ) :
    evaluate f (word v) = wordValue f v := by simp [word, evaluate]

theorem evaluate_atom {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A) (z : σ) :
    evaluate f (atom z) = f z := by simp [atom, evaluate_word, wordValue]

theorem evaluate_constant {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A) (c : ℂ) :
    evaluate f (constant c) = algebraMap ℂ A c := by
  simp [constant, evaluate, wordValue, Algebra.smul_def]

theorem evaluate_scale {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A)
    (c : ℂ) (P : Expansion σ) : evaluate f (scale c P) = c • evaluate f P := by
  induction P with
  | nil => simp [scale, evaluate]
  | cons t P ih =>
      rcases t with ⟨d, v⟩
      change (c * d) • wordValue f v + evaluate f (scale c P) =
        c • (d • wordValue f v + evaluate f P)
      rw [ih, smul_add, smul_smul]

theorem evaluate_subtract {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A)
    (P Q : Expansion σ) : evaluate f (subtract P Q) = evaluate f P - evaluate f Q := by
  simp only [subtract, evaluate_append, negate, evaluate_scale, neg_one_smul, sub_eq_add_neg]

theorem evaluate_multiply {σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A)
    (P Q : Expansion σ) : evaluate f (multiply P Q) = evaluate f P * evaluate f Q := by
  have hm (c : ℂ) (u : List σ) :
      evaluate f (Q.map (fun t => (c * t.1, u ++ t.2))) =
        (c • wordValue f u) * evaluate f Q := by
    induction Q with
    | nil => simp [evaluate]
    | cons t Q ih =>
        rcases t with ⟨d, v⟩
        simp only [List.map_cons, evaluate, ih, wordValue_append, mul_add, Algebra.smul_def, map_mul]
        ring
  induction P with
  | nil => simp [multiply, evaluate]
  | cons t P ih =>
      rcases t with ⟨c, u⟩
      change evaluate f (Q.map (fun t => (c * t.1, u ++ t.2)) ++ multiply P Q) =
        (c • wordValue f u + evaluate f P) * evaluate f Q
      rw [evaluate_append, hm, ih, add_mul]

theorem evaluate_flatMap {ι σ A : Type*} [CommRing A] [Algebra ℂ A] (f : σ → A)
    (L : List ι) (F : ι → Expansion σ) :
    evaluate f (L.flatMap F) = (L.map (fun i => evaluate f (F i))).sum := by
  induction L with
  | nil => simp [evaluate]
  | cons i L ih => simp only [List.flatMap_cons, evaluate_append, List.map_cons, List.sum_cons, ih]

theorem evaluate_finiteSum {ι σ A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (f : σ → A) (F : ι → Expansion σ) :
    evaluate f (finiteSum F) = ∑ i : ι, evaluate f (F i) := by
  rw [finiteSum, evaluate_flatMap]
  exact Finset.sum_map_toList _ _

/-- Replace one specified factor at a time, in its original position. -/
def wordDerivative {σ : Type*} (D : σ → Expansion σ) : List σ → Expansion σ
  | [] => []
  | z :: v => multiply (D z) (word v) ++ multiply (atom z) (wordDerivative D v)

def derive {σ : Type*} (D : σ → Expansion σ) (P : Expansion σ) : Expansion σ :=
  P.flatMap (fun t => scale t.1 (wordDerivative D t.2))

theorem homogeneous_wordDerivative {σ : Type*} {w : σ → ℕ} {s : ℕ}
    (D : σ → Expansion σ) (hD : ∀ z, Homogeneous w (w z + s) (D z)) (v : List σ) :
    Homogeneous w (wordWeight w v + s) (wordDerivative D v) := by
  induction v with
  | nil => exact homogeneous_nil w _
  | cons z v ih =>
      have hL := homogeneous_multiply (hD z) (homogeneous_word w v)
      have hR := homogeneous_multiply (homogeneous_atom w z) ih
      have he : w z + s + wordWeight w v = w z + wordWeight w v + s := by omega
      rw [he] at hL
      apply homogeneous_append hL
      simpa only [Nat.add_assoc] using hR

theorem homogeneous_derive {σ : Type*} {w : σ → ℕ} {n s : ℕ}
    (D : σ → Expansion σ) (hD : ∀ z, Homogeneous w (w z + s) (D z))
    {P : Expansion σ} (hP : Homogeneous w n P) : Homogeneous w (n + s) (derive D P) := by
  intro t ht hn
  obtain ⟨⟨c, v⟩, hp, hrest⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨d, u⟩, hd, rfl⟩ := List.mem_map.mp hrest
  have hc := hP (c, v) hp (mul_ne_zero_iff.mp hn).1
  have hw := homogeneous_wordDerivative D hD v (d, u) hd (mul_ne_zero_iff.mp hn).2
  simpa only [hc] using hw

theorem evaluate_wordDerivative {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : σ → A) (D : σ → Expansion σ) (δ : Derivation ℂ A A)
    (hD : ∀ z, evaluate f (D z) = δ (f z)) (v : List σ) :
    evaluate f (wordDerivative D v) = δ (wordValue f v) := by
  induction v with
  | nil => simp [wordDerivative, evaluate, wordValue]
  | cons z v ih =>
      simp only [wordDerivative, evaluate_append, evaluate_multiply, evaluate_word, evaluate_atom,
        hD, ih, wordValue, Derivation.leibniz, smul_eq_mul]
      ring

theorem evaluate_derive {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (f : σ → A) (D : σ → Expansion σ) (δ : Derivation ℂ A A)
    (hD : ∀ z, evaluate f (D z) = δ (f z)) (P : Expansion σ) :
    evaluate f (derive D P) = δ (evaluate f P) := by
  induction P with
  | nil => simp [derive, evaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      change evaluate f (scale c (wordDerivative D v) ++ derive D P) =
        δ (c • wordValue f v + evaluate f P)
      rw [evaluate_append, evaluate_scale, evaluate_wordDerivative f D δ hD, ih, map_add]
      exact congrArg (fun x : A => x + δ (evaluate f P))
        (δ.toLinearMap.map_smul c (wordValue f v)).symm

end ProjectiveTwistorEinsteinGerms.OrderedWordExpansion
end
