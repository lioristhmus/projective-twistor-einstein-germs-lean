module

public import ProjectiveTwistorEinsteinGerms.Algebra.ConjugateMonomials
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exact finite square grid for coherent component records

All statements are exact. The grid width is the total-degree bound, and the
Schwartz-Zippel inequality is applied to an entire finite grid, not sampled.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoherentGrid

open scoped BigOperators ComplexConjugate
open CoherentMonomials

abbrev GridIndex (D : ℕ) := Fin (D + 1) × Fin (D + 1)
abbrev Polynomial := MvPolynomial (Fin 2) ℂ

def values (D : ℕ) : Finset ℂ :=
  Finset.univ.image (fun a : Fin (D + 1) => (a.val : ℂ))

theorem card_values (D : ℕ) : (values D).card = D + 1 := by
  classical
  rw [values, Finset.card_image_of_injective]
  · exact Fintype.card_fin (D + 1)
  · intro a b h
    exact Fin.ext (Nat.cast_injective h)

def point (D : ℕ) (a : GridIndex D) : ℂ :=
  (a.1.val : ℂ) + Complex.I * (a.2.val : ℂ)

theorem eq_zero_of_grid (D : ℕ) (p : Polynomial) (hd : p.totalDegree ≤ D)
    (h : ∀ a b : Fin (D + 1), MvPolynomial.aeval ![(a.val : ℂ), (b.val : ℂ)] p = 0) :
    p = 0 := by
  classical
  by_contra hp
  have hz : ∀ x ∈ Fintype.piFinset (fun _ : Fin 2 => values D), MvPolynomial.eval x p = 0 := by
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx 0)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx 1)
    have he : x = ![(a.val : ℂ), (b.val : ℂ)] := by
      funext i
      fin_cases i
      · exact ha.symm
      · exact hb.symm
    rw [he]
    simpa only [MvPolynomial.aeval_eq_eval] using h a b
  have hf : {x ∈ Fintype.piFinset (fun _ : Fin 2 => values D) | MvPolynomial.eval x p = 0} =
      Fintype.piFinset (fun _ : Fin 2 => values D) := Finset.filter_eq_self.mpr hz
  have hc : (0 : ℚ≥0) < (values D).card := by
    rw [card_values]
    exact_mod_cast Nat.succ_pos D
  have hs := MvPolynomial.schwartz_zippel_totalDegree hp (values D)
  simp only [hf, Fintype.card_piFinset_const, Nat.cast_pow,
    div_self (pow_ne_zero 2 (ne_of_gt hc))] at hs
  have ht : p.totalDegree < (values D).card := by
    rw [card_values]
    exact hd.trans_lt (Nat.lt_succ_self D)
  exact (not_le_of_gt ((div_lt_one hc).mpr (by exact_mod_cast ht))) hs

def positiveVariable : Polynomial :=
  MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1

def negativeVariable : Polynomial :=
  MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1

theorem totalDegree_positiveVariable : positiveVariable.totalDegree ≤ 1 := by
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C Complex.I : Polynomial) (MvPolynomial.X 1)
  have h : (MvPolynomial.C Complex.I * MvPolynomial.X 1 : Polynomial).totalDegree ≤ 1 := by
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using hm
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) h)

theorem totalDegree_negativeVariable : negativeVariable.totalDegree ≤ 1 := by
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C Complex.I : Polynomial) (MvPolynomial.X 1)
  have h : (MvPolynomial.C Complex.I * MvPolynomial.X 1 : Polynomial).totalDegree ≤ 1 := by
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using hm
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) h)

def cartesianMonomial (n m : ℕ) (k : Coordinate n m) : Polynomial :=
  positiveVariable ^ k.1.val * negativeVariable ^ k.2.val

theorem totalDegree_cartesianMonomial (n m : ℕ) (k : Coordinate n m) :
    (cartesianMonomial n m k).totalDegree ≤ n + m := by
  have ha := (MvPolynomial.totalDegree_pow positiveVariable k.1.val).trans
    (Nat.mul_le_mul_left k.1.val totalDegree_positiveVariable)
  have hj := (MvPolynomial.totalDegree_pow negativeVariable k.2.val).trans
    (Nat.mul_le_mul_left k.2.val totalDegree_negativeVariable)
  have hs := (MvPolynomial.totalDegree_mul
    (positiveVariable ^ k.1.val) (negativeVariable ^ k.2.val)).trans (Nat.add_le_add ha hj)
  have h0 := k.1.isLt
  have h1 := k.2.isLt
  change (cartesianMonomial n m k).totalDegree ≤ k.1.val * 1 + k.2.val * 1 at hs
  exact hs.trans (by omega)

def cartesianCombination (n m : ℕ) (c : Coordinate n m → ℂ) : Polynomial :=
  ∑ k, c k • cartesianMonomial n m k

theorem totalDegree_cartesianCombination (n m : ℕ) (c : Coordinate n m → ℂ) :
    (cartesianCombination n m c).totalDegree ≤ n + m := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_cartesianMonomial n m k)

theorem evaluate_cartesianCombination (n m : ℕ) (c : Coordinate n m → ℂ) (x y : ℝ) :
    MvPolynomial.aeval ![(x : ℂ), (y : ℂ)] (cartesianCombination n m c) =
      ∑ k, c k • value n m k ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simp [cartesianCombination, cartesianMonomial, positiveVariable, negativeVariable,
    value, sub_eq_add_neg]

def gridValue (n m D : ℕ) (k : Coordinate n m) (a : GridIndex D) : ℂ :=
  value n m k (point D a)

theorem linearIndependent_gridValue (n m D : ℕ) (hD : n + m ≤ D) :
    LinearIndependent ℂ (gridValue n m D) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hp : cartesianCombination n m c = 0 := by
    apply eq_zero_of_grid D _ ((totalDegree_cartesianCombination n m c).trans hD)
    intro a b
    have he := evaluate_cartesianCombination n m c (a.val : ℝ) (b.val : ℝ)
    have hz : (∑ k, c k • value n m k ((a.val : ℂ) + Complex.I * (b.val : ℂ))) = 0 := by
      simpa [gridValue, point] using congrFun hc (a, b)
    simpa using he.trans (by simpa using hz)
  have hz : ∑ k, c k • value n m k = 0 := by
    funext z
    have he := congrArg (MvPolynomial.aeval ![(z.re : ℂ), (z.im : ℂ)]) hp
    rw [evaluate_cartesianCombination, map_zero] at he
    have hez : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      simpa only [mul_comm] using Complex.re_add_im z
    simpa only [hez, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using he
  exact Fintype.linearIndependent_iff.mp (linearIndependent_value n m) c hz

end ProjectiveTwistorEinsteinGerms.CoherentGrid
