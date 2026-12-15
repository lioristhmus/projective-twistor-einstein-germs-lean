module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_2_mixed_einstein_defect_v1
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 9.2 (`S_9_2_mixed_einstein_defect_v1_v1`)

Clean, fast algebraic proof of:
1. Exact two-wave inverse, `det = 1`, Christoffel symbols, strictly triangular connection
   matrices in order `(x, v, u, y)`, exact Ricci and scalar curvature;
2. Single-wave opposite-chirality exact vacuum metrics, exact null coframes, and chiral readouts;
3. Concrete witness `f = u^3`, `q = x^2` over `P92DualRing = ℂ[t, s]/(t^2, s^2)` giving the
   nonzero obstruction class `[A_5] ∈ D5Q 5`;
4. Explicit removable mixed repair `H = (3/2) u^2 v x^2` with exact Ricci-flatness over `A`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent
open scoped BigOperators

private def p92CoordEquiv : Fin 4 ≃ FixedTangent.Index where
  toFun := ![p92U, p92V, p92X, p92Y]
  invFun i := if i = p92U then 0 else if i = p92V then 1 else if i = p92X then 2 else 3
  left_inv k := by fin_cases k <;> decide
  right_inv i := by rcases i with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private def p92OrderEquiv : Fin 4 ≃ FixedTangent.Index where
  toFun := p92Order
  invFun i := if i = p92X then 0 else if i = p92V then 1 else if i = p92U then 2 else 3
  left_inv k := by fin_cases k <;> decide
  right_inv i := by rcases i with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem p92_index_cases (i : FixedTangent.Index) :
    i = p92U ∨ i = p92V ∨ i = p92X ∨ i = p92Y := by
  rcases i with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [p92U, p92V, p92X, p92Y]

private theorem p92_sum_index {M : Type*} [AddCommMonoid M] (f : FixedTangent.Index → M) :
    ∑ i : FixedTangent.Index, f i = f p92U + f p92X + f p92Y + f p92V := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, p92U, p92V, p92X, p92Y, add_assoc]

private theorem p92_pderiv_smul (i : FixedTangent.Index) (c : ℂ) (p : D5Poly) :
    MvPolynomial.pderiv i (c • p) = c • MvPolynomial.pderiv i p := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul]

private theorem p92_pderiv_liftPoly (R : Type) [CommRing R] [Algebra ℂ R]
    (i : FixedTangent.Index) (p : D5Poly) :
    MvPolynomial.pderiv i (p92LiftPoly R p) = p92LiftPoly R (MvPolynomial.pderiv i p) := by
  unfold p92LiftPoly
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.map_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ih, MvPolynomial.pderiv_X]
    by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]

private theorem p92_pderiv_X_pow_complex (i j : FixedTangent.Index) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : D5Poly) ^ n) =
      if i = j then
        if n = 0 then 0 else (n : ℂ) • (MvPolynomial.X j : D5Poly) ^ (n - 1)
      else 0 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Pi.single_eq_same, smul_eq_mul, mul_one, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          Algebra.mul_smul_comm, Nat.cast_add, Nat.cast_one]
        rw [mul_comm (MvPolynomial.X i), ← pow_succ, add_smul ((m : ℂ) + 1) 1, one_smul, add_comm]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, ite_false, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero, add_zero]

private theorem p92_pderiv_evalCoord_complex (i j : FixedTangent.Index) (f : Polynomial ℂ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X j : D5Poly) f) =
      if i = j then Polynomial.aeval (MvPolynomial.X j : D5Poly) f.derivative else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    change MvPolynomial.pderiv i (MvPolynomial.C a * (MvPolynomial.X j : D5Poly) ^ n) =
      if i = j then MvPolynomial.C (a * (n : ℂ)) * (MvPolynomial.X j : D5Poly) ^ (n - 1) else 0
    rw [MvPolynomial.pderiv_C_mul, p92_pderiv_X_pow_complex]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Algebra.smul_def, map_mul,
          map_natCast]
        rw [← mul_assoc]
    · simp [hij]

private theorem p92_pderiv_evalCoord (R : Type) [CommRing R] [Algebra ℂ R]
    (i j : FixedTangent.Index) (f : Polynomial ℂ) :
    MvPolynomial.pderiv i (p92EvalCoord R j f) =
      if i = j then p92EvalCoord R j f.derivative else 0 := by
  unfold p92EvalCoord
  rw [p92_pderiv_liftPoly, p92_pderiv_evalCoord_complex]
  split_ifs
  · rfl
  · simp [p92LiftPoly]

private theorem p92_repaired_mul_inv (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) :
    p92RepairedMetric R t s f q H * p92RepairedInv R t s f q H = 1 ∧
    p92RepairedInv R t s f q H * p92RepairedMetric R t s f q H = 1 := by
  constructor <;>
  · funext a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [p92RepairedMetric, p92RepairedInv, p92TwoWaveMetric, p92TwoWaveInv,
        p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
        FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

private theorem p92_repaired_det (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) :
    (p92RepairedMetric R t s f q H).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self p92CoordEquiv]
  let Q : P92Poly R := MvPolynomial.C s * p92EvalCoord R p92X q
  let F : P92Poly R := MvPolynomial.C t * p92EvalCoord R p92U f + H
  have hsub : (p92RepairedMetric R t s f q H).submatrix p92CoordEquiv p92CoordEquiv =
      !![0, 1, 0, 0;
         1, Q, 0, 0;
         0, 0, F, -1;
         0, 0, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p92CoordEquiv, p92RepairedMetric, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor,
        p92U, p92V, p92X, p92Y, FixedTangent.metricOver, FixedTangent.metric,
        FixedTangent.epsilonLower, Q, F]
  rw [hsub, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove]
  norm_num

private theorem p92_pderiv_repairedMetric (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (i a b : FixedTangent.Index) :
    MvPolynomial.pderiv i (p92RepairedMetric R t s f q H a b) =
      (if a = p92X ∧ b = p92X then
        (if i = p92U then MvPolynomial.C t * p92EvalCoord R p92U f.derivative else 0) +
        MvPolynomial.pderiv i H
      else 0) +
      (if a = p92V ∧ b = p92V ∧ i = p92X then
        MvPolynomial.C s * p92EvalCoord R p92X q.derivative
      else 0) := by
  simp only [p92RepairedMetric, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, MvPolynomial.pderiv_C, zero_add]
  by_cases hax : a = p92X ∧ b = p92X
  · rcases hax with ⟨rfl, rfl⟩
    have hxv : p92X ≠ p92V := by decide
    simp only [hxv, and_self, false_and, ite_true, ite_false, mul_one, mul_zero,
      map_zero, add_zero, MvPolynomial.pderiv_C_mul, p92_pderiv_evalCoord]
    split_ifs <;> simp
  · by_cases hav : a = p92V ∧ b = p92V
    · rcases hav with ⟨rfl, rfl⟩
      have hvx : p92V ≠ p92X := by decide
      simp only [hvx, and_self, true_and, ite_true, ite_false, mul_one, mul_zero,
        map_zero, zero_add, add_zero, MvPolynomial.pderiv_C_mul, p92_pderiv_evalCoord]
      split_ifs <;> simp
    · have hnv' : ¬(a = p92V ∧ b = p92V ∧ i = p92X) := fun h => hav ⟨h.1, h.2.1⟩
      simp [hax, hav, hnv']

private theorem p92_lowerGamma_repaired (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (hHy : MvPolynomial.pderiv p92Y H = 0)
    (b c : FixedTangent.Index) :
    let g := p92RepairedMetric R t s f q H
    let df := p92EvalCoord R p92U f.derivative
    let dq := p92EvalCoord R p92X q.derivative
    p92LowerGamma g b c p92U =
      (if b = p92X ∧ c = p92X then -(p92Half R) * (MvPolynomial.C t * df + MvPolynomial.pderiv p92U H) else 0) ∧
    p92LowerGamma g b c p92V =
      (if b = p92X ∧ c = p92X then -(p92Half R) * MvPolynomial.pderiv p92V H
       else if (b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V) then p92Half R * MvPolynomial.C s * dq
       else 0) ∧
    p92LowerGamma g b c p92X =
      (if b = p92X ∧ c = p92X then p92Half R * MvPolynomial.pderiv p92X H
       else if (b = p92U ∧ c = p92X) ∨ (b = p92X ∧ c = p92U) then
         p92Half R * (MvPolynomial.C t * df + MvPolynomial.pderiv p92U H)
       else if (b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V) then
         p92Half R * MvPolynomial.pderiv p92V H
       else if b = p92V ∧ c = p92V then -(p92Half R) * MvPolynomial.C s * dq
       else 0) ∧
    p92LowerGamma g b c p92Y = 0 := by
  dsimp only [p92LowerGamma]
  simp only [p92_pderiv_repairedMetric]
  have hHy' : MvPolynomial.pderiv (1, 0) H = 0 := hHy
  rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
    rcases p92_index_cases c with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [p92U, p92V, p92X, p92Y, hHy'] <;>
    ring

private theorem p92_repairedInv_entries (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) :
    let gInv := p92RepairedInv R t s f q H
    gInv p92U p92U = -(MvPolynomial.C s * p92EvalCoord R p92X q) ∧
    gInv p92U p92X = 0 ∧ gInv p92U p92Y = 0 ∧ gInv p92U p92V = 1 ∧
    gInv p92V p92U = 1 ∧ gInv p92V p92X = 0 ∧ gInv p92V p92Y = 0 ∧ gInv p92V p92V = 0 ∧
    gInv p92X p92U = 0 ∧ gInv p92X p92X = 0 ∧ gInv p92X p92Y = -1 ∧ gInv p92X p92V = 0 ∧
    gInv p92Y p92U = 0 ∧ gInv p92Y p92X = -1 ∧
      gInv p92Y p92Y = -(MvPolynomial.C t * p92EvalCoord R p92U f + H) ∧ gInv p92Y p92V = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [p92RepairedInv, p92TwoWaveInv, p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower]
  ring

private theorem p92_gamma_repaired (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (hHy : MvPolynomial.pderiv p92Y H = 0)
    (m b c : FixedTangent.Index) :
    p92Gamma (p92RepairedMetric R t s f q H) (p92RepairedInv R t s f q H) m b c =
      let df := p92EvalCoord R p92U f.derivative
      let dq := p92EvalCoord R p92X q.derivative
      let eq := p92EvalCoord R p92X q
      if m = p92V ∧ b = p92X ∧ c = p92X then
        -(p92Half R) * (MvPolynomial.C t * df + MvPolynomial.pderiv p92U H)
      else if m = p92U ∧ b = p92X ∧ c = p92X then
        -(p92Half R) * MvPolynomial.pderiv p92V H +
          p92Half R * MvPolynomial.C s * eq * (MvPolynomial.C t * df + MvPolynomial.pderiv p92U H)
      else if m = p92Y ∧ b = p92X ∧ c = p92X then
        -(p92Half R) * MvPolynomial.pderiv p92X H
      else if m = p92Y ∧ ((b = p92U ∧ c = p92X) ∨ (b = p92X ∧ c = p92U)) then
        -(p92Half R) * (MvPolynomial.C t * df + MvPolynomial.pderiv p92U H)
      else if m = p92Y ∧ ((b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V)) then
        -(p92Half R) * MvPolynomial.pderiv p92V H
      else if m = p92Y ∧ b = p92V ∧ c = p92V then
        p92Half R * MvPolynomial.C s * dq
      else if m = p92U ∧ ((b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V)) then
        p92Half R * MvPolynomial.C s * dq
      else 0 := by
  have hl := p92_lowerGamma_repaired R t s f q H hHy b c
  have hi := p92_repairedInv_entries R t s f q H
  unfold p92Gamma
  rw [p92_sum_index]
  rcases p92_index_cases m with rfl | rfl | rfl | rfl
  · rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hl.1, hl.2.1]
    simp only [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide, true_and, false_and,
      ite_false, zero_mul, add_zero, one_mul]
    split_ifs <;> ring
  · rw [hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hl.1]
    simp only [show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide, true_and, false_and,
      ite_false, zero_mul, add_zero, one_mul]
  · rw [hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.2.2.2.1, hl.2.2.2]
    simp [show p92X ≠ p92V by decide, show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
  · rw [hi.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hl.2.2.1, hl.2.2.2]
    simp only [show p92Y ≠ p92V by decide, show p92Y ≠ p92U by decide, true_and, false_and,
      ite_false, zero_mul, mul_zero, add_zero, zero_add, neg_one_mul]
    split_ifs <;> ring

private theorem p92_connMat_repaired_triangular (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (hHy : MvPolynomial.pderiv p92Y H = 0)
    (b : FixedTangent.Index) (i j : Fin 4) (hij : i ≤ j) :
    p92ConnMat (p92RepairedMetric R t s f q H) (p92RepairedInv R t s f q H) b i j = 0 := by
  unfold p92ConnMat
  rw [p92_gamma_repaired R t s f q H hHy]
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hij; decide) |
      simp [p92Order, p92U, p92V, p92X, p92Y]

private theorem p92_ricci_eq_sum_raised {R : Type} [CommRing R] [Algebra ℂ R]
    (g gInv : P92Metric R) (hinv : gInv * g = 1) (b c : FixedTangent.Index) :
    p92Ricci g gInv b c = ∑ a, p92RaisedCurv g gInv a b c a := by
  unfold p92Ricci p92Curv
  apply Finset.sum_congr rfl
  intro a _
  calc
    ∑ d, gInv a d * ∑ m, g d m * p92RaisedCurv g gInv a b c m =
        ∑ d, ∑ m, gInv a d * g d m * p92RaisedCurv g gInv a b c m := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = ∑ m, (∑ d, gInv a d * g d m) * p92RaisedCurv g gInv a b c m := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
    _ = ∑ m, (if a = m then (1 : P92Poly R) else 0) * p92RaisedCurv g gInv a b c m := by
      apply Finset.sum_congr rfl
      intro m _
      have hm : (∑ d, gInv a d * g d m) = (1 : P92Metric R) a m := by
        simpa only [Matrix.mul_apply] using congrFun (congrFun hinv a) m
      rw [hm, Matrix.one_apply]
    _ = p92RaisedCurv g gInv a b c a := by simp

private theorem p92_strict_tri_traces {R : Type} [CommRing R] [Algebra ℂ R]
    (g gInv : P92Metric R)
    (htri : ∀ b : FixedTangent.Index, ∀ i j : Fin 4, i ≤ j → p92ConnMat g gInv b i j = 0) :
    (∀ b, (p92ConnMat g gInv b).trace = 0) ∧
    (∀ b c, (p92ConnMat g gInv b * p92ConnMat g gInv c).trace = 0) ∧
    (∀ b, ∑ a, p92Gamma g gInv a b a = 0) ∧
    (∀ b c, ∑ a, ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n c a = 0) := by
  have htr1 : ∀ b, (p92ConnMat g gInv b).trace = 0 := fun b => by
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_eq_zero fun i _ => htri b i i (le_refl i)
  have htr2 : ∀ b c, (p92ConnMat g gInv b * p92ConnMat g gInv c).trace = 0 := fun b c => by
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i ≤ k
    · rw [htri b i k hik, zero_mul]
    · have hki : k ≤ i := le_of_lt (lt_of_not_ge hik)
      rw [htri c k i hki, mul_zero]
  have hsum1 : ∀ b, ∑ a, p92Gamma g gInv a b a = 0 := fun b => by
    have hre := Fintype.sum_equiv p92OrderEquiv
      (fun i => p92Gamma g gInv (p92OrderEquiv i) b (p92OrderEquiv i))
      (fun a => p92Gamma g gInv a b a) (fun _ => rfl)
    rw [← hre]
    exact htr1 b
  have hsum2 : ∀ b c, ∑ a, ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n c a = 0 := fun b c => by
    have hre1 := Fintype.sum_equiv p92OrderEquiv
      (fun i => ∑ n, p92Gamma g gInv (p92OrderEquiv i) b n * p92Gamma g gInv n c (p92OrderEquiv i))
      (fun a => ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n c a) (fun _ => rfl)
    rw [← hre1]
    have hre2 : ∀ i, (∑ n, p92Gamma g gInv (p92OrderEquiv i) b n *
        p92Gamma g gInv n c (p92OrderEquiv i)) =
        ∑ k, p92ConnMat g gInv b i k * p92ConnMat g gInv c k i := fun i =>
      (Fintype.sum_equiv p92OrderEquiv
        (fun k => p92Gamma g gInv (p92OrderEquiv i) b (p92OrderEquiv k) *
          p92Gamma g gInv (p92OrderEquiv k) c (p92OrderEquiv i))
        (fun n => p92Gamma g gInv (p92OrderEquiv i) b n *
          p92Gamma g gInv n c (p92OrderEquiv i)) (fun _ => rfl)).symm
    simp_rw [hre2]
    exact htr2 b c
  exact ⟨htr1, htr2, hsum1, hsum2⟩

private theorem p92_ricci_of_strict_tri {R : Type} [CommRing R] [Algebra ℂ R]
    (g gInv : P92Metric R) (hinv : gInv * g = 1)
    (hsym : ∀ m b c, p92Gamma g gInv m b c = p92Gamma g gInv m c b)
    (htri : ∀ b : FixedTangent.Index, ∀ i j : Fin 4, i ≤ j → p92ConnMat g gInv b i j = 0)
    (b c : FixedTangent.Index) :
    p92Ricci g gInv b c = ∑ a, MvPolynomial.pderiv a (p92Gamma g gInv a b c) := by
  have ⟨_, _, hsum1, hsum2⟩ := p92_strict_tri_traces g gInv htri
  rw [p92_ricci_eq_sum_raised g gInv hinv b c]
  unfold p92RaisedCurv
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a, MvPolynomial.pderiv b (p92Gamma g gInv a a c) = 0 := by
    rw [← map_sum]
    have hs : ∑ a, p92Gamma g gInv a a c = 0 := by
      simp_rw [hsym _ _ c]
      exact hsum1 c
    rw [hs, map_zero]
  have h2 : ∑ a, ∑ n, p92Gamma g gInv a a n * p92Gamma g gInv n b c = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro n _
    rw [← Finset.sum_mul]
    have hs : ∑ a, p92Gamma g gInv a a n = 0 := by
      simp_rw [hsym _ _ n]
      exact hsum1 n
    rw [hs, zero_mul]
  have h3 : ∑ a, ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n a c = 0 := by
    have heq : (∑ a, ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n a c) =
        ∑ a, ∑ n, p92Gamma g gInv a b n * p92Gamma g gInv n c a := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro n _
      rw [hsym n a c]
    rw [heq]
    exact hsum2 b c
  rw [h1, h2, h3]
  ring

private theorem p92_gamma_symm {R : Type} [CommRing R] [Algebra ℂ R]
    (g gInv : P92Metric R) (hsym : ∀ a b, g a b = g b a) (m b c : FixedTangent.Index) :
    p92Gamma g gInv m b c = p92Gamma g gInv m c b := by
  unfold p92Gamma p92LowerGamma
  apply Finset.sum_congr rfl
  intro d _
  rw [hsym b c]
  ring

private theorem p92_repaired_symm (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (a b : FixedTangent.Index) :
    p92RepairedMetric R t s f q H a b = p92RepairedMetric R t s f q H b a := by
  simp only [p92RepairedMetric, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [FixedTangent.metricOver_symmetric R a b]
  have h1 : (a = p92X ∧ b = p92X) ↔ (b = p92X ∧ a = p92X) := and_comm
  have h2 : (a = p92V ∧ b = p92V) ↔ (b = p92V ∧ a = p92V) := and_comm
  simp [h1, h2]

private theorem p92_ricci_repaired (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) (hHy : MvPolynomial.pderiv p92Y H = 0)
    (b c : FixedTangent.Index) :
    p92Ricci (p92RepairedMetric R t s f q H) (p92RepairedInv R t s f q H) b c =
      if b = p92X ∧ c = p92X then
        p92Half R * MvPolynomial.C (t * s) * p92EvalCoord R p92X q *
            p92EvalCoord R p92U f.derivative.derivative -
          MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V H) +
          p92Half R * MvPolynomial.C s * p92EvalCoord R p92X q *
            MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92U H)
      else 0 := by
  have hinv := (p92_repaired_mul_inv R t s f q H).2
  have hsym := p92_gamma_symm (p92RepairedMetric R t s f q H) (p92RepairedInv R t s f q H)
    (p92_repaired_symm R t s f q H)
  have htri := p92_connMat_repaired_triangular R t s f q H hHy
  rw [p92_ricci_of_strict_tri _ _ hinv hsym htri b c, p92_sum_index]
  simp only [p92_gamma_repaired R t s f q H hHy]
  have hHyu : MvPolynomial.pderiv p92Y (MvPolynomial.pderiv p92U H) = 0 := by
    rw [MvPolynomial.pderiv_comm, hHy, map_zero]
  have hHyv : MvPolynomial.pderiv p92Y (MvPolynomial.pderiv p92V H) = 0 := by
    rw [MvPolynomial.pderiv_comm, hHy, map_zero]
  have hHyx : MvPolynomial.pderiv p92Y (MvPolynomial.pderiv p92X H) = 0 := by
    rw [MvPolynomial.pderiv_comm, hHy, map_zero]
  have hvu : MvPolynomial.pderiv p92V (MvPolynomial.pderiv p92U H) =
      MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V H) :=
    MvPolynomial.pderiv_comm p92V p92U H
  have h2half : p92Half R + p92Half R = 1 := by
    unfold p92Half
    rw [← map_add, ← map_add]
    norm_num
  rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
    rcases p92_index_cases c with rfl | rfl | rfl | rfl
  all_goals
    simp only [show p92U ≠ p92V by decide, show p92U ≠ p92X by decide, show p92U ≠ p92Y by decide,
      show p92V ≠ p92U by decide, show p92V ≠ p92X by decide, show p92V ≠ p92Y by decide,
      show p92X ≠ p92U by decide, show p92X ≠ p92V by decide, show p92X ≠ p92Y by decide,
      show p92Y ≠ p92U by decide, show p92Y ≠ p92V by decide, show p92Y ≠ p92X by decide,
      and_self, and_false, false_and, or_self, or_true, true_or, ite_true, ite_false,
      map_zero, map_add, map_neg, map_mul, Derivation.leibniz, smul_eq_mul, p92Half,
      MvPolynomial.pderiv_C, p92_pderiv_evalCoord, hHyu, hHyv, hHyx, hvu,
      mul_zero, add_zero, zero_add, neg_zero]
  have hhalf : MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) +
      MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) = (1 : P92Poly R) := h2half
  linear_combination -(MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V H)) * hhalf

private theorem p92_twoWave_eq_repaired (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) :
    p92TwoWaveMetric R t s f q = p92RepairedMetric R t s f q 0 ∧
    p92TwoWaveInv R t s f q = p92RepairedInv R t s f q 0 := by
  simp [p92RepairedMetric, p92RepairedInv]

private theorem p92_dual_t2 : p92T ^ 2 = 0 := by
  rw [p92T, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private theorem p92_dual_s2 : p92S ^ 2 = 0 := by
  rw [p92S, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private theorem p92_dual_ts_smul_inj (c : ℂ) (hc : c • (p92T * p92S) = 0) : c = 0 := by
  have hmem : (MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1) :
      MvPolynomial (Fin 2) ℂ) ∈ p92DualIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hsm : Ideal.Quotient.mk p92DualIdeal
        (MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
        c • (p92T * p92S) := by
      rw [Algebra.smul_def c (p92T * p92S), map_mul, map_mul]
      rfl
    rw [hsm]
    exact hc
  rw [p92DualIdeal, Ideal.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm0 : m 0 = 1 := by simp [m]
  have hm1 : m 1 = 1 := by simp [m]
  have ha0 : (a * (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)).coeff m = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    have hv : uv.2 ≠ Finsupp.single 0 2 := by
      intro heq
      have h0 : uv.1 0 + uv.2 0 = m 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv
      rw [heq, Finsupp.single_eq_same, hm0] at h0
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hv), mul_zero]
  have hb0 : (b * (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)).coeff m = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    have hv : uv.2 ≠ Finsupp.single 1 2 := by
      intro heq
      have h1 : uv.1 1 + uv.2 1 = m 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv
      rw [heq, Finsupp.single_eq_same, hm1] at h1
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hv), mul_zero]
  have hL : (MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1) :
      MvPolynomial (Fin 2) ℂ).coeff m = c := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  have hR : (a * MvPolynomial.X 0 ^ 2 + b * MvPolynomial.X 1 ^ 2).coeff m = 0 := by
    change (a * MvPolynomial.X 0 ^ 2).coeff m + (b * MvPolynomial.X 1 ^ 2).coeff m = 0
    rw [ha0, hb0, add_zero]
  rw [hab, hL] at hR
  exact hR

private theorem p92_wave1_curv (R : Type) [CommRing R] [Algebra ℂ R] (t : R) (f q : Polynomial ℂ)
    (a b c d : FixedTangent.Index) :
    p92Curv (p92TwoWaveMetric R t 0 f q) (p92TwoWaveInv R t 0 f q) a b c d =
      p92Half R * MvPolynomial.C t * p92EvalCoord R p92U f.derivative.derivative *
        p92Wedge p92U p92X a b * p92Wedge p92U p92X c d := by
  have htw := p92_twoWave_eq_repaired R t 0 f q
  let g1 := p92TwoWaveMetric R t 0 f q
  let g1Inv := p92TwoWaveInv R t 0 f q
  let alpha : P92Poly R := -(p92Half R) * MvPolynomial.C t * p92EvalCoord R p92U f.derivative
  let beta : P92Poly R := p92Half R * MvPolynomial.C t * p92EvalCoord R p92U f.derivative.derivative
  have hG : ∀ m i j, p92Gamma g1 g1Inv m i j =
      if (m = p92V ∧ i = p92X ∧ j = p92X) ∨
         (m = p92Y ∧ ((i = p92U ∧ j = p92X) ∨ (i = p92X ∧ j = p92U))) then alpha else 0 := by
    intro m i j
    dsimp only [g1, g1Inv, alpha]
    rw [htw.1, htw.2, p92_gamma_repaired R t 0 f q 0 (map_zero _)]
    rcases p92_index_cases m with rfl | rfl | rfl | rfl
    · simp [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide]
    · simp only [show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide, true_and, false_and,
        or_false, ite_false, map_zero, add_zero]
      split_ifs <;> ring
    · simp [show p92X ≠ p92V by decide, show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
    · rcases p92_index_cases i with rfl | rfl | rfl | rfl <;>
        rcases p92_index_cases j with rfl | rfl | rfl | rfl <;>
        simp [p92U, p92V, p92X, p92Y, mul_assoc]
  have hprod : ∀ m i j k, ∑ n, p92Gamma g1 g1Inv m i n * p92Gamma g1 g1Inv n j k = 0 := by
    intro m i j k
    apply Finset.sum_eq_zero
    intro n _
    rw [hG m i n, hG n j k]
    rcases p92_index_cases n with rfl | rfl | rfl | rfl <;>
      simp [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide,
        show p92V ≠ p92U by decide, show p92V ≠ p92X by decide, show p92V ≠ p92Y by decide,
        show p92X ≠ p92V by decide, show p92X ≠ p92Y by decide,
        show p92Y ≠ p92U by decide, show p92Y ≠ p92V by decide, show p92Y ≠ p92X by decide]
  have hd_alpha : ∀ k, MvPolynomial.pderiv k alpha = if k = p92U then -beta else 0 := by
    intro k
    have heq : alpha = MvPolynomial.C (-(algebraMap ℂ R (1 / 2 : ℂ)) * t) *
        p92EvalCoord R p92U f.derivative := by
      simp only [alpha, p92Half, map_mul, map_neg]
    rw [heq, MvPolynomial.pderiv_C_mul, p92_pderiv_evalCoord]
    split_ifs
    · simp only [beta, p92Half, map_mul, map_neg]; ring
    · simp
  have hdG : ∀ k m i j, MvPolynomial.pderiv k (p92Gamma g1 g1Inv m i j) =
      if k = p92U ∧ ((m = p92V ∧ i = p92X ∧ j = p92X) ∨
        (m = p92Y ∧ ((i = p92U ∧ j = p92X) ∨ (i = p92X ∧ j = p92U)))) then -beta else 0 := by
    intro k m i j
    rw [hG m i j]
    split_ifs with h1 h2 h3
    · rw [hd_alpha k, ite_eq_left_iff.mpr (fun hk => absurd h2.1 hk)]
    · rw [hd_alpha k, ite_eq_right_iff.mpr (fun hk => absurd ⟨hk, h1⟩ h2)]
    · exact absurd h3.2 h1
    · exact map_zero _
  have hR : ∀ m, p92RaisedCurv g1 g1Inv a b c m =
      if (m = p92V ∧ c = p92X) ∨ (m = p92Y ∧ c = p92U) then
        -beta * p92Wedge p92U p92X a b
      else 0 := by
    intro m
    unfold p92RaisedCurv
    simp only [Finset.sum_sub_distrib, hprod, sub_self, add_zero, hdG]
    rcases p92_index_cases m with rfl | rfl | rfl | rfl
    · simp [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide]
    · simp only [show p92V ≠ p92Y by decide, true_and, false_and, or_false]
      by_cases hc : c = p92X
      · subst hc
        simp only [and_true, ite_true, p92Wedge]
        rcases p92_index_cases a with rfl | rfl | rfl | rfl <;>
          rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
          simp [p92U, p92V, p92X, p92Y]
      · simp [hc]
    · simp [show p92X ≠ p92V by decide, show p92X ≠ p92Y by decide]
    · simp only [show p92Y ≠ p92V by decide, true_and, false_and, false_or]
      rcases p92_index_cases c with rfl | rfl | rfl | rfl
      · simp only [ite_true, show p92U ≠ p92X by decide, and_false, false_or, and_true, p92Wedge]
        rcases p92_index_cases a with rfl | rfl | rfl | rfl <;>
          rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
          simp [p92U, p92V, p92X, p92Y]
      · simp [show p92V ≠ p92U by decide, show p92V ≠ p92X by decide]
      · simp only [show p92X ≠ p92U by decide, ite_false, and_false, and_true, or_false]
        by_cases ha : a = p92U <;> by_cases hb : b = p92U <;> simp [ha, hb]
      · simp [show p92Y ≠ p92U by decide, show p92Y ≠ p92X by decide]
  change ∑ m, g1 d m * p92RaisedCurv g1 g1Inv a b c m = _
  rw [p92_sum_index, hR p92U, hR p92X, hR p92Y, hR p92V]
  simp only [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide,
    show p92X ≠ p92V by decide, show p92X ≠ p92Y by decide,
    show p92V ≠ p92Y by decide, show p92Y ≠ p92V by decide,
    false_and, true_and, or_false, false_or, ite_false, mul_zero, zero_add, add_zero]
  rcases p92_index_cases c with rfl | rfl | rfl | rfl <;>
    rcases p92_index_cases d with rfl | rfl | rfl | rfl <;>
    simp [g1, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower, p92Wedge, beta]

private theorem p92_wave2_curv (R : Type) [CommRing R] [Algebra ℂ R] (s : R) (f q : Polynomial ℂ)
    (a b c d : FixedTangent.Index) :
    p92Curv (p92TwoWaveMetric R 0 s f q) (p92TwoWaveInv R 0 s f q) a b c d =
      p92Half R * MvPolynomial.C s * p92EvalCoord R p92X q.derivative.derivative *
        p92Wedge p92X p92V a b * p92Wedge p92X p92V c d := by
  have htw := p92_twoWave_eq_repaired R 0 s f q
  let g2 := p92TwoWaveMetric R 0 s f q
  let g2Inv := p92TwoWaveInv R 0 s f q
  let gamma : P92Poly R := p92Half R * MvPolynomial.C s * p92EvalCoord R p92X q.derivative
  let delta : P92Poly R := p92Half R * MvPolynomial.C s * p92EvalCoord R p92X q.derivative.derivative
  have hG : ∀ m i j, p92Gamma g2 g2Inv m i j =
      if (m = p92Y ∧ i = p92V ∧ j = p92V) ∨
         (m = p92U ∧ ((i = p92V ∧ j = p92X) ∨ (i = p92X ∧ j = p92V))) then gamma else 0 := by
    intro m i j
    dsimp only [g2, g2Inv, gamma]
    rw [htw.1, htw.2, p92_gamma_repaired R 0 s f q 0 (map_zero _)]
    rcases p92_index_cases m with rfl | rfl | rfl | rfl
    · rcases p92_index_cases i with rfl | rfl | rfl | rfl <;>
        rcases p92_index_cases j with rfl | rfl | rfl | rfl <;>
        simp [p92U, p92V, p92X, p92Y]
    · simp [show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide]
    · simp [show p92X ≠ p92V by decide, show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
    · rcases p92_index_cases i with rfl | rfl | rfl | rfl <;>
        rcases p92_index_cases j with rfl | rfl | rfl | rfl <;>
        simp [p92U, p92V, p92X, p92Y]
  have hprod : ∀ m i j k, ∑ n, p92Gamma g2 g2Inv m i n * p92Gamma g2 g2Inv n j k = 0 := by
    intro m i j k
    apply Finset.sum_eq_zero
    intro n _
    rw [hG m i n, hG n j k]
    rcases p92_index_cases n with rfl | rfl | rfl | rfl <;>
      simp [show p92U ≠ p92V by decide, show p92U ≠ p92X by decide, show p92U ≠ p92Y by decide,
        show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide,
        show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide,
        show p92Y ≠ p92U by decide, show p92Y ≠ p92V by decide, show p92Y ≠ p92X by decide]
  have hd_gamma : ∀ k, MvPolynomial.pderiv k gamma = if k = p92X then delta else 0 := by
    intro k
    have heq : gamma = MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ) * s) *
        p92EvalCoord R p92X q.derivative := by
      simp only [gamma, p92Half, map_mul]
    rw [heq, MvPolynomial.pderiv_C_mul, p92_pderiv_evalCoord]
    split_ifs
    · simp only [delta, p92Half, map_mul]
    · simp
  have hdG : ∀ k m i j, MvPolynomial.pderiv k (p92Gamma g2 g2Inv m i j) =
      if k = p92X ∧ ((m = p92Y ∧ i = p92V ∧ j = p92V) ∨
        (m = p92U ∧ ((i = p92V ∧ j = p92X) ∨ (i = p92X ∧ j = p92V)))) then delta else 0 := by
    intro k m i j
    rw [hG m i j]
    split_ifs with h1 h2 h3
    · rw [hd_gamma k, ite_eq_left_iff.mpr (fun hk => absurd h2.1 hk)]
    · rw [hd_gamma k, ite_eq_right_iff.mpr (fun hk => absurd ⟨hk, h1⟩ h2)]
    · exact absurd h3.2 h1
    · exact map_zero _
  have hR : ∀ m, p92RaisedCurv g2 g2Inv a b c m =
      if (m = p92Y ∧ c = p92V) ∨ (m = p92U ∧ c = p92X) then
        delta * p92Wedge p92X p92V a b
      else 0 := by
    intro m
    unfold p92RaisedCurv
    simp only [Finset.sum_sub_distrib, hprod, sub_self, add_zero, hdG]
    rcases p92_index_cases m with rfl | rfl | rfl | rfl
    · simp only [show p92U ≠ p92Y by decide, true_and, false_and, false_or]
      rcases p92_index_cases c with rfl | rfl | rfl | rfl
      · simp [show p92U ≠ p92X by decide, show p92U ≠ p92V by decide]
      · simp only [show p92V ≠ p92X by decide, ite_false, and_false, and_true, false_or]
        by_cases ha : a = p92X <;> by_cases hb : b = p92X <;> simp [ha, hb]
      · simp only [ite_true, show p92X ≠ p92V by decide, and_false, or_false, and_true, p92Wedge]
        rcases p92_index_cases a with rfl | rfl | rfl | rfl <;>
          rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
          simp [p92U, p92V, p92X, p92Y]
      · simp [show p92Y ≠ p92X by decide, show p92Y ≠ p92V by decide]
    · simp [show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide]
    · simp [show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
    · simp only [show p92Y ≠ p92U by decide, true_and, false_and, or_false]
      by_cases hc : c = p92V
      · subst hc
        simp only [and_true, ite_true, p92Wedge]
        rcases p92_index_cases a with rfl | rfl | rfl | rfl <;>
          rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
          simp [p92U, p92V, p92X, p92Y]
      · simp [hc]
  change ∑ m, g2 d m * p92RaisedCurv g2 g2Inv a b c m = _
  rw [p92_sum_index, hR p92U, hR p92X, hR p92Y, hR p92V]
  simp only [show p92U ≠ p92Y by decide, show p92Y ≠ p92U by decide,
    show p92V ≠ p92Y by decide, show p92V ≠ p92U by decide,
    show p92X ≠ p92Y by decide, show p92X ≠ p92U by decide,
    false_and, true_and, or_false, false_or, ite_false, mul_zero, add_zero]
  rcases p92_index_cases c with rfl | rfl | rfl | rfl <;>
    rcases p92_index_cases d with rfl | rfl | rfl | rfl <;>
    simp [g2, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower, p92Wedge, delta]

private theorem p92_F3_derivs :
    p92F3.derivative = Polynomial.C 3 * Polynomial.X ^ 2 ∧
    p92F3.derivative.derivative = Polynomial.C 6 * Polynomial.X := by
  constructor
  · simp [p92F3, Polynomial.derivative_pow]
  · simp only [p92F3, Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one, Nat.cast_ofNat, pow_one,
      Nat.add_one_sub_one]
    rw [← mul_assoc, ← Polynomial.C_mul]
    norm_num

private theorem p92_evalCoord_X_pow (R : Type) [CommRing R] [Algebra ℂ R]
    (i : FixedTangent.Index) (n : ℕ) :
    p92EvalCoord R i (Polynomial.X ^ n) = MvPolynomial.X i ^ n := by
  simp [p92EvalCoord, p92LiftPoly]

private theorem p92_evalCoord_C_mul_X (R : Type) [CommRing R] [Algebra ℂ R]
    (i : FixedTangent.Index) (c : ℂ) :
    p92EvalCoord R i (Polynomial.C c * Polynomial.X) =
      MvPolynomial.C (algebraMap ℂ R c) * MvPolynomial.X i := by
  simp [p92EvalCoord, p92LiftPoly, MvPolynomial.map_C]

private theorem p92_pderiv_repairH :
    MvPolynomial.pderiv p92Y p92RepairH = 0 ∧
    MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V p92RepairH) =
      (3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) ∧
    MvPolynomial.pderiv p92V (MvPolynomial.pderiv p92U p92RepairH) =
      (3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) := by
  have hY : MvPolynomial.pderiv p92Y p92RepairH = 0 := by
    rw [p92RepairH, p92_pderiv_smul]
    simp only [Derivation.leibniz, smul_eq_mul, p92_pderiv_X_pow_complex, MvPolynomial.pderiv_X,
      show p92Y ≠ p92U by decide, show p92Y ≠ p92X by decide,
      Pi.single_eq_of_ne (show p92V ≠ p92Y by decide), ite_false,
      mul_zero, add_zero, smul_zero]
  have hV : MvPolynomial.pderiv p92V p92RepairH =
      (3 / 2 : ℂ) • (MvPolynomial.X p92U ^ 2 * MvPolynomial.X p92X ^ 2 : D5Poly) := by
    rw [p92RepairH, p92_pderiv_smul]
    simp only [Derivation.leibniz, smul_eq_mul, p92_pderiv_X_pow_complex, MvPolynomial.pderiv_X,
      show p92V ≠ p92U by decide, show p92V ≠ p92X by decide, ite_false,
      Pi.single_eq_same, mul_zero, add_zero, zero_add, mul_one]
    rw [mul_comm (MvPolynomial.X p92X ^ 2)]
  have hUV : MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V p92RepairH) =
      (3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) := by
    rw [hV, p92_pderiv_smul]
    simp only [Derivation.leibniz, smul_eq_mul, p92_pderiv_X_pow_complex,
      show p92U ≠ p92X by decide, ite_true, ite_false, Nat.reduceEqDiff,
      mul_zero, zero_add, Nat.cast_ofNat]
    rw [Algebra.mul_smul_comm, smul_smul, mul_comm (MvPolynomial.X p92X ^ 2)]
    norm_num
  exact ⟨hY, hUV, (MvPolynomial.pderiv_comm p92V p92U p92RepairH).trans hUV⟩

private theorem p92_linRicci_repair (b c : FixedTangent.Index) :
    d5LinRicci p92RepairTensor b c =
      if b = p92X ∧ c = p92X then
        (-3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly)
      else 0 := by
  have hHy1 : ∀ i : FixedTangent.Index, MvPolynomial.pderiv p92Y (MvPolynomial.pderiv i p92RepairH) = 0 :=
    fun i => by rw [MvPolynomial.pderiv_comm, p92_pderiv_repairH.1, map_zero]
  have hHy2 : ∀ i : FixedTangent.Index, MvPolynomial.pderiv i (MvPolynomial.pderiv p92Y p92RepairH) = 0 :=
    fun i => by rw [p92_pderiv_repairH.1, map_zero]
  have hEv : ∀ p q, d5LinRiemann p92RepairTensor p b c q =
      (1 / 2 : ℂ) •
        ((if b = p92X ∧ q = p92X then MvPolynomial.pderiv p (MvPolynomial.pderiv c p92RepairH) else 0) +
         (if p = p92X ∧ c = p92X then MvPolynomial.pderiv b (MvPolynomial.pderiv q p92RepairH) else 0) -
         (if b = p92X ∧ c = p92X then MvPolynomial.pderiv p (MvPolynomial.pderiv q p92RepairH) else 0) -
         (if p = p92X ∧ q = p92X then MvPolynomial.pderiv b (MvPolynomial.pderiv c p92RepairH) else 0)) := by
    intro p q
    simp only [d5LinRiemann, d5Ev2, d5Ev1, d5PD, LinearMap.pi_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Derivation.coeFn_coe, p92RepairTensor]
    split_ifs <;> simp
  have hSum : d5LinRicci p92RepairTensor b c =
      (1 : ℂ) • d5LinRiemann p92RepairTensor p92U b c p92V +
      (-1 : ℂ) • d5LinRiemann p92RepairTensor p92X b c p92Y +
      (-1 : ℂ) • d5LinRiemann p92RepairTensor p92Y b c p92X +
      (1 : ℂ) • d5LinRiemann p92RepairTensor p92V b c p92U := by
    simp only [d5LinRicci, d5Ev4, d5Ev2, d5Ev1, LinearMap.pi_apply,
      p92_sum_index, FixedTangent.metricInverse, FixedTangent.epsilonUpper,
      FixedTangent.epsilonLower, p92U, p92V, p92X, p92Y]
    norm_num
  rw [hSum, hEv p92U p92V, hEv p92X p92Y, hEv p92Y p92X, hEv p92V p92U]
  rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
    rcases p92_index_cases c with rfl | rfl | rfl | rfl
  all_goals
    simp only [show p92U ≠ p92X by decide, show p92V ≠ p92X by decide, show p92Y ≠ p92X by decide,
      and_self, and_false, false_and, ite_true, ite_false, hHy1, hHy2,
      p92_pderiv_repairH.2.1, p92_pderiv_repairH.2.2,
      sub_zero, zero_sub, add_zero, smul_zero, one_smul]
  simp only [smul_smul, ← neg_smul, ← add_smul]
  norm_num

private theorem p92_d5Div_eval (T : D5Tensor) (b : FixedTangent.Index) :
    d5Div T b =
      MvPolynomial.pderiv p92V (T p92U b) - MvPolynomial.pderiv p92Y (T p92X b) -
      MvPolynomial.pderiv p92X (T p92Y b) + MvPolynomial.pderiv p92U (T p92V b) := by
  simp only [d5Div, LinearMap.pi_apply, p92_sum_index, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, d5Ev2, d5Ev1, LinearMap.proj_apply, d5PD, Derivation.coeFn_coe,
    FixedTangent.metricInverse, FixedTangent.epsilonUpper, FixedTangent.epsilonLower,
    p92U, p92V, p92X, p92Y]
  norm_num
  ring

private theorem p92_part1 (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ) :
    let g := p92TwoWaveMetric R t s f q
    let gInv := p92TwoWaveInv R t s f q
    let df := p92EvalCoord R p92U f.derivative
    let ddf := p92EvalCoord R p92U f.derivative.derivative
    let dq := p92EvalCoord R p92X q.derivative
    let eq := p92EvalCoord R p92X q
    (∀ a b, g a b = g b a) ∧
    g * gInv = 1 ∧ gInv * g = 1 ∧ g.det = 1 ∧
    (∀ m b c : FixedTangent.Index,
      p92Gamma g gInv m b c =
        if m = p92V ∧ b = p92X ∧ c = p92X then
          -(p92Half R) * MvPolynomial.C t * df
        else if m = p92U ∧ b = p92X ∧ c = p92X then
          p92Half R * MvPolynomial.C (t * s) * eq * df
        else if m = p92Y ∧ ((b = p92U ∧ c = p92X) ∨ (b = p92X ∧ c = p92U)) then
          -(p92Half R) * MvPolynomial.C t * df
        else if m = p92Y ∧ b = p92V ∧ c = p92V then
          p92Half R * MvPolynomial.C s * dq
        else if m = p92U ∧ ((b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V)) then
          p92Half R * MvPolynomial.C s * dq
        else 0) ∧
    (∀ b : FixedTangent.Index, ∀ i j : Fin 4, i ≤ j → p92ConnMat g gInv b i j = 0) ∧
    (∀ b : FixedTangent.Index, (p92ConnMat g gInv b).trace = 0) ∧
    (∀ b c : FixedTangent.Index, (p92ConnMat g gInv b * p92ConnMat g gInv c).trace = 0) ∧
    (∀ b c : FixedTangent.Index,
      p92Ricci g gInv b c =
        if b = p92X ∧ c = p92X then
          p92Half R * MvPolynomial.C (t * s) * eq * ddf
        else 0) ∧
    p92Scalar g gInv = 0 := by
  have htw := p92_twoWave_eq_repaired R t s f q
  have hmul := p92_repaired_mul_inv R t s f q 0
  have hdet := p92_repaired_det R t s f q 0
  have hsym := p92_repaired_symm R t s f q 0
  have htri : ∀ b i j, i ≤ j →
      p92ConnMat (p92TwoWaveMetric R t s f q) (p92TwoWaveInv R t s f q) b i j = 0 := by
    rw [htw.1, htw.2]
    exact p92_connMat_repaired_triangular R t s f q 0 (map_zero _)
  have htr := p92_strict_tri_traces (p92TwoWaveMetric R t s f q) (p92TwoWaveInv R t s f q) htri
  have hric : ∀ b c, p92Ricci (p92TwoWaveMetric R t s f q) (p92TwoWaveInv R t s f q) b c =
      if b = p92X ∧ c = p92X then
        p92Half R * MvPolynomial.C (t * s) * p92EvalCoord R p92X q *
          p92EvalCoord R p92U f.derivative.derivative
      else 0 := by
    intro b c
    rw [htw.1, htw.2, p92_ricci_repaired R t s f q 0 (map_zero _) b c]
    simp
  refine ⟨htw.1 ▸ hsym, htw.1 ▸ htw.2 ▸ hmul.1, htw.1 ▸ htw.2 ▸ hmul.2, htw.1 ▸ hdet, ?_,
    htri, htr.1, htr.2.1, hric, ?_⟩
  · intro m b c
    rw [htw.1, htw.2, p92_gamma_repaired R t s f q 0 (map_zero _) m b c]
    rcases p92_index_cases m with rfl | rfl | rfl | rfl
    · simp only [show p92U ≠ p92V by decide, show p92U ≠ p92Y by decide, true_and, false_and,
        ite_false, map_zero, mul_zero, zero_add, add_zero, map_mul]
      split_ifs <;> ring
    · simp only [show p92V ≠ p92U by decide, show p92V ≠ p92Y by decide, true_and, false_and,
        ite_false, map_zero, add_zero]
      split_ifs <;> ring
    · simp [show p92X ≠ p92V by decide, show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
    · rcases p92_index_cases b with rfl | rfl | rfl | rfl <;>
        rcases p92_index_cases c with rfl | rfl | rfl | rfl <;>
        simp [p92U, p92V, p92X, p92Y, mul_assoc]
  · unfold p92Scalar
    simp only [hric, Fintype.sum_prod_type, Fin.sum_univ_two, p92X]
    simp [p92TwoWaveInv, p92FlatMetric, p92DiagTensor, p92U, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower]

private theorem p92_part2 (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ) :
    let g1 := p92TwoWaveMetric R t 0 f q
    let g1Inv := p92TwoWaveInv R t 0 f q
    let g2 := p92TwoWaveMetric R 0 s f q
    let g2Inv := p92TwoWaveInv R 0 s f q
    let ddf := p92EvalCoord R p92U f.derivative.derivative
    let ddq := p92EvalCoord R p92X q.derivative.derivative
    p92Ricci g1 g1Inv = 0 ∧
    (∀ w, 2 * (p92Wave1Coframe R t f w).det = ∑ a, ∑ b, g1 a b * w a * w b) ∧
    (∀ a b c d, p92Curv g1 g1Inv a b c d =
      p92Half R * MvPolynomial.C t * ddf *
        p92Wedge p92U p92X a b * p92Wedge p92U p92X c d) ∧
    p92ReadPlus (p92Curv g1 g1Inv) 0 0 0 0 = -(p92Half R) * MvPolynomial.C t * ddf ∧
    (∀ a' b' c' d', p92ReadMinus (p92Curv g1 g1Inv) a' b' c' d' = 0) ∧
    p92Ricci g2 g2Inv = 0 ∧
    (∀ w, 2 * (p92Wave2Coframe R s q w).det = ∑ a, ∑ b, g2 a b * w a * w b) ∧
    (∀ a b c d, p92Curv g2 g2Inv a b c d =
      p92Half R * MvPolynomial.C s * ddq *
        p92Wedge p92X p92V a b * p92Wedge p92X p92V c d) ∧
    (∀ a b c d, p92ReadPlus (p92Curv g2 g2Inv) a b c d = 0) ∧
    p92ReadMinus (p92Curv g2 g2Inv) 1 1 1 1 = -(p92Half R) * MvPolynomial.C s * ddq := by
  have h1 := p92_part1 R t 0 f q
  have h2 := p92_part1 R 0 s f q
  refine ⟨?_, ?_, p92_wave1_curv R t f q, ?_, ?_, ?_, ?_, p92_wave2_curv R s f q, ?_, ?_⟩
  · funext b c
    rw [h1.2.2.2.2.2.2.2.2.1 b c]
    simp
  · intro w
    simp [p92Wave1Coframe, Matrix.det_fin_two_of, Fintype.sum_prod_type, Fin.sum_univ_two,
      p92TwoWaveMetric, p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower, p92Half]
    have h2h : (2 : P92Poly R) * MvPolynomial.C (algebraMap ℂ R (2⁻¹ : ℂ)) = 1 := by
      rw [show (2 : P92Poly R) = MvPolynomial.C (algebraMap ℂ R (2 : ℂ)) by rw [map_ofNat, map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    linear_combination (MvPolynomial.C t * p92EvalCoord R (0, 0) f * w (0, 1) * w (0, 1)) * h2h
  · unfold p92ReadPlus
    simp only [p92_wave1_curv R t f q, p92Half]
    have h4 : MvPolynomial.C (algebraMap ℂ R (-(1 / 4 : ℂ))) * (4 : P92Poly R) = -1 := by
      rw [show (4 : P92Poly R) = MvPolynomial.C (algebraMap ℂ R (4 : ℂ)) by rw [map_ofNat, map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    have hsum : (∑ a' : Fin 2, ∑ b' : Fin 2, ∑ c' : Fin 2, ∑ d' : Fin 2,
        MvPolynomial.C (algebraMap ℂ R
          (FixedTangent.epsilonUpper a' b' * FixedTangent.epsilonUpper c' d')) *
        (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C t *
          p92EvalCoord R p92U f.derivative.derivative *
          p92Wedge p92U p92X (0, a') (0, b') * p92Wedge p92U p92X (0, c') (0, d'))) =
        (4 : P92Poly R) * (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C t *
          p92EvalCoord R p92U f.derivative.derivative) := by
      simp [Fin.sum_univ_two, FixedTangent.epsilonUpper, FixedTangent.epsilonLower, p92Wedge,
        p92U, p92X]
      ring
    rw [hsum]
    linear_combination (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C t *
      p92EvalCoord R p92U f.derivative.derivative) * h4
  · intro a' b' c' d'
    unfold p92ReadMinus
    simp only [p92_wave1_curv R t f q, Fin.sum_univ_two, FixedTangent.epsilonUpper,
      FixedTangent.epsilonLower, p92Wedge, p92U, p92X]
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;> simp
  · funext b c
    rw [h2.2.2.2.2.2.2.2.2.1 b c]
    simp
  · intro w
    simp [p92Wave2Coframe, Matrix.det_fin_two_of, Fintype.sum_prod_type, Fin.sum_univ_two,
      p92TwoWaveMetric, p92FlatMetric, p92DiagTensor, p92U, p92V, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower, p92Half]
    have h2h : (2 : P92Poly R) * MvPolynomial.C (algebraMap ℂ R (2⁻¹ : ℂ)) = 1 := by
      rw [show (2 : P92Poly R) = MvPolynomial.C (algebraMap ℂ R (2 : ℂ)) by rw [map_ofNat, map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    linear_combination (MvPolynomial.C s * p92EvalCoord R (0, 1) q * w (1, 1) * w (1, 1)) * h2h
  · intro a b c d
    unfold p92ReadPlus
    simp only [p92_wave2_curv R s f q, Fin.sum_univ_two, FixedTangent.epsilonUpper,
      FixedTangent.epsilonLower, p92Wedge, p92X, p92V]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
  · unfold p92ReadMinus
    simp only [p92_wave2_curv R s f q, p92Half]
    have h4 : MvPolynomial.C (algebraMap ℂ R (-(1 / 4 : ℂ))) * (4 : P92Poly R) = -1 := by
      rw [show (4 : P92Poly R) = MvPolynomial.C (algebraMap ℂ R (4 : ℂ)) by rw [map_ofNat, map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    have hsum : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        MvPolynomial.C (algebraMap ℂ R
          (FixedTangent.epsilonUpper a b * FixedTangent.epsilonUpper c d)) *
        (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C s *
          p92EvalCoord R p92X q.derivative.derivative *
          p92Wedge p92X p92V (a, 1) (b, 1) * p92Wedge p92X p92V (c, 1) (d, 1))) =
        (4 : P92Poly R) * (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C s *
          p92EvalCoord R p92X q.derivative.derivative) := by
      simp [Fin.sum_univ_two, FixedTangent.epsilonUpper, FixedTangent.epsilonLower, p92Wedge,
        p92X, p92V]
      ring
    rw [hsum]
    linear_combination (MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ)) * MvPolynomial.C s *
      p92EvalCoord R p92X q.derivative.derivative) * h4

private theorem p92_part3_analytic (t s : ℂ) :
    (∀ a b, AnalyticOnNhd ℂ (fun p => p92AnalyticTwoWave t s p a b) Set.univ) ∧
    p92AnalyticTwoWave t s 0 = FixedTangent.metric ∧
    ∀ p, (p92AnalyticTwoWave t s p).det = 1 := by
  have hev_eq : ∀ p a b, p92AnalyticTwoWave t s p a b =
      FixedTangent.metric a b +
        (if a = p92X ∧ b = p92X then t * p p92U ^ 3 else 0) +
        (if a = p92V ∧ b = p92V then s * p p92X ^ 2 else 0) := by
    intro p a b
    simp only [p92AnalyticTwoWave, p92TwoWaveMetric, p92FlatMetric, p92DiagTensor,
      p92F3, p92Q2, p92_evalCoord_X_pow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      FixedTangent.metricOver, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have hfun : (fun p => p92AnalyticTwoWave t s p a b) = fun p =>
        FixedTangent.metric a b +
          (if a = p92X ∧ b = p92X then t * p p92U ^ 3 else 0) +
          (if a = p92V ∧ b = p92V then s * p p92X ^ 2 else 0) :=
      funext fun p => hev_eq p a b
    rw [hfun]
    intro p _
    have hu : AnalyticAt ℂ (fun q : FixedTangent.Index → ℂ => q p92U) p :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FixedTangent.Index => ℂ) p92U).analyticAt p
    have hx : AnalyticAt ℂ (fun q : FixedTangent.Index → ℂ => q p92X) p :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FixedTangent.Index => ℂ) p92X).analyticAt p
    have h1 : AnalyticAt ℂ (fun q : FixedTangent.Index → ℂ =>
        if a = p92X ∧ b = p92X then t * q p92U ^ 3 else 0) p := by
      split_ifs
      · exact analyticAt_const.mul (hu.pow 3)
      · exact analyticAt_const
    have h2 : AnalyticAt ℂ (fun q : FixedTangent.Index → ℂ =>
        if a = p92V ∧ b = p92V then s * q p92X ^ 2 else 0) p := by
      split_ifs
      · exact analyticAt_const.mul (hx.pow 2)
      · exact analyticAt_const
    exact (analyticAt_const.add h1).add h2
  · ext a b
    rw [hev_eq 0 a b]
    simp
  · intro p
    have hdet := (p92_part1 ℂ t s p92F3 p92Q2).2.2.2.1
    have hmap : p92AnalyticTwoWave t s p =
        (MvPolynomial.eval p).mapMatrix (p92TwoWaveMetric ℂ t s p92F3 p92Q2) := rfl
    rw [hmap, ← RingHom.map_det, hdet, map_one]

private theorem p92_part3_A_calc :
    let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2
    let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
    p92SchoutenTF gA gAInv =
      (MvPolynomial.C (p92T * p92S) : P92Poly P92DualRing) •
        p92LiftTensor P92DualRing p92A5 ∧
    p92CovDeriv gA gAInv (p92Schouten gA gAInv) p92U p92X p92X -
      p92CovDeriv gA gAInv (p92Schouten gA gAInv) p92X p92U p92X =
      MvPolynomial.C (p92T * p92S) *
        p92LiftPoly P92DualRing ((3 / 2 : ℂ) • (MvPolynomial.X p92X ^ 2 : D5Poly)) := by
  dsimp only
  let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2
  let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
  have hA := p92_part1 P92DualRing p92T p92S p92F3 p92Q2
  have hRicA : ∀ b c, p92Ricci gA gAInv b c =
      if b = p92X ∧ c = p92X then
        MvPolynomial.C (p92T * p92S) *
          p92LiftPoly P92DualRing ((3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2))
      else 0 := by
    intro b c
    rw [hA.2.2.2.2.2.2.2.2.1 b c]
    split_ifs
    · rw [p92_F3_derivs.2, p92Q2, p92_evalCoord_X_pow, p92_evalCoord_C_mul_X]
      simp only [p92Half, p92LiftPoly, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
        MvPolynomial.map_C, MvPolynomial.map_X]
      have h3 : (MvPolynomial.C (algebraMap ℂ P92DualRing (1 / 2 : ℂ)) : P92Poly P92DualRing) *
          MvPolynomial.C (algebraMap ℂ P92DualRing (6 : ℂ)) =
          MvPolynomial.C (algebraMap ℂ P92DualRing (3 : ℂ)) := by
        rw [← map_mul, ← map_mul]
        norm_num
      linear_combination MvPolynomial.C p92T * MvPolynomial.C p92S * MvPolynomial.X p92X ^ 2 *
        MvPolynomial.X p92U * h3
    · rfl
  have hScalA : p92Scalar gA gAInv = 0 := hA.2.2.2.2.2.2.2.2.2
  have hSchA : ∀ b c, p92Schouten gA gAInv b c =
      if b = p92X ∧ c = p92X then
        MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing (p92A5 p92X p92X)
      else 0 := by
    intro b c
    unfold p92Schouten
    rw [hScalA, hRicA b c]
    split_ifs
    · simp only [p92Half, p92A5, p92LiftPoly, and_self, ite_true, MvPolynomial.smul_eq_C_mul,
        map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, mul_zero, zero_mul, sub_zero]
      have h32 : (MvPolynomial.C (algebraMap ℂ P92DualRing (1 / 2 : ℂ)) : P92Poly P92DualRing) *
          MvPolynomial.C (algebraMap ℂ P92DualRing (3 : ℂ)) =
          MvPolynomial.C (algebraMap ℂ P92DualRing (3 / 2 : ℂ)) := by
        rw [← map_mul, ← map_mul]
        norm_num
      linear_combination MvPolynomial.C p92T * MvPolynomial.C p92S * MvPolynomial.X p92U *
        MvPolynomial.X p92X ^ 2 * h32
    · simp
  have hTrSchA : ∑ p, ∑ q, gAInv p q * p92Schouten gA gAInv p q = 0 := by
    simp only [hSchA, Fintype.sum_prod_type, Fin.sum_univ_two, p92X]
    simp [gAInv, p92TwoWaveInv, p92FlatMetric, p92DiagTensor, p92U, p92X, p92Y,
      FixedTangent.metricOver, FixedTangent.metric, FixedTangent.epsilonLower]
  constructor
  · funext b c
    unfold p92SchoutenTF
    rw [hTrSchA, hSchA b c]
    simp only [Matrix.smul_apply, smul_eq_mul, p92LiftTensor, mul_zero, zero_mul, sub_zero]
    by_cases hbc : b = p92X ∧ c = p92X
    · rcases hbc with ⟨rfl, rfl⟩
      simp
    · simp [hbc, p92A5, p92LiftPoly]
  · unfold p92CovDeriv
    have hGx : ∀ i j, p92Gamma gA gAInv p92X i j = 0 := by
      intro i j
      rw [hA.2.2.2.2.1 p92X i j]
      simp [show p92X ≠ p92V by decide, show p92X ≠ p92U by decide, show p92X ≠ p92Y by decide]
    have hsum1 : ∑ m, p92Gamma gA gAInv m p92U p92X * p92Schouten gA gAInv m p92X = 0 := by
      apply Finset.sum_eq_zero; intro m _; rw [hSchA m p92X]
      by_cases hm : m = p92X
      · subst hm; rw [hGx, zero_mul]
      · simp [hm]
    have hsum2 : ∑ m, p92Gamma gA gAInv m p92U p92X * p92Schouten gA gAInv p92X m = 0 := by
      apply Finset.sum_eq_zero; intro m _; rw [hSchA p92X m]
      by_cases hm : m = p92X
      · subst hm; rw [hGx, zero_mul]
      · simp [hm]
    have hsum3 : ∑ m, p92Gamma gA gAInv m p92X p92U * p92Schouten gA gAInv m p92X = 0 := by
      apply Finset.sum_eq_zero; intro m _; rw [hSchA m p92X]
      by_cases hm : m = p92X
      · subst hm; rw [hGx, zero_mul]
      · simp [hm]
    have hsum4 : ∑ m, p92Gamma gA gAInv m p92X p92X * p92Schouten gA gAInv p92U m = 0 := by
      apply Finset.sum_eq_zero; intro m _; rw [hSchA p92U m]
      simp [show p92U ≠ p92X by decide]
    rw [hsum1, hsum2, hsum3, hsum4, hSchA p92X p92X, hSchA p92U p92X]
    simp only [and_self, ite_true, show p92U ≠ p92X by decide, and_true, ite_false,
      map_zero, sub_zero]
    rw [MvPolynomial.pderiv_C_mul, p92_pderiv_liftPoly]
    congr 1
    simp only [p92A5, and_self, ite_true]
    rw [p92_pderiv_smul, Derivation.leibniz, MvPolynomial.pderiv_X, p92_pderiv_X_pow_complex]
    simp [show p92U ≠ p92X by decide]

private theorem p92_part3_obs :
    d5Div p92A5 = 0 ∧
    (∀ phi : D5Poly, d5Hess0 phi ≠ p92A5) ∧
    ∃ hA5 : p92A5 ∈ d5SymTF (5 - 2), Submodule.Quotient.mk ⟨p92A5, hA5⟩ ≠ (0 : D5Q 5) := by
  have hDivA5 : d5Div p92A5 = 0 := by
    funext b
    rw [p92_d5Div_eval]
    simp only [p92A5, show p92U ≠ p92X by decide, show p92V ≠ p92X by decide,
      show p92Y ≠ p92X by decide, false_and, ite_false, map_zero, zero_sub, sub_zero, add_zero,
      Pi.zero_apply]
    split_ifs
    · rw [p92_pderiv_smul, Derivation.leibniz, MvPolynomial.pderiv_X, p92_pderiv_X_pow_complex]
      simp [show p92Y ≠ p92X by decide, Pi.single_eq_of_ne (show p92U ≠ p92Y by decide)]
    · simp
  have hNoHess : ∀ phi : D5Poly, d5Hess0 phi ≠ p92A5 := by
    intro phi hphi
    have hxx : d5Hess0 phi p92X p92X = p92A5 p92X p92X := congrFun (congrFun hphi p92X) p92X
    have hux : d5Hess0 phi p92U p92X = p92A5 p92U p92X := congrFun (congrFun hphi p92U) p92X
    have hxx' : MvPolynomial.pderiv p92X (MvPolynomial.pderiv p92X phi) =
        (3 / 2 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) := by
      simpa [d5Hess0, d5TF, d5Hess, d5EtaMul, d5PD, p92A5, p92X, FixedTangent.metric,
        FixedTangent.epsilonLower] using hxx
    have hux' : MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92X phi) = 0 := by
      simpa [d5Hess0, d5TF, d5Hess, d5EtaMul, d5PD, p92A5, p92U, p92X, FixedTangent.metric,
        FixedTangent.epsilonLower] using hux
    have hcomm : MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92X (MvPolynomial.pderiv p92X phi)) = 0 := by
      rw [MvPolynomial.pderiv_comm p92U p92X, hux', map_zero]
    rw [hxx'] at hcomm
    have heval := congrArg (MvPolynomial.eval (fun _ : FixedTangent.Index => (1 : ℂ))) hcomm
    rw [p92_pderiv_smul, Derivation.leibniz, MvPolynomial.pderiv_X,
      p92_pderiv_X_pow_complex] at heval
    simp only [show p92U ≠ p92X by decide, ite_false, Pi.single_eq_same, smul_eq_mul, mul_one,
      mul_zero, zero_add, MvPolynomial.smul_eq_C_mul, map_zero, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, one_pow] at heval
    norm_num at heval
  have hA5_mem : p92A5 ∈ d5SymTF (5 - 2) := by
    unfold d5SymTF
    rw [Submodule.mem_inf, Submodule.mem_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Submodule.mem_iInf]
      intro a
      rw [Submodule.mem_iInf]
      intro b
      change p92A5 a b ∈ d5Hom 3
      unfold p92A5
      split_ifs
      · exact (d5Hom 3).smul_mem (3 / 2 : ℂ)
          ((MvPolynomial.isHomogeneous_X ℂ p92U).mul
            ((MvPolynomial.isHomogeneous_X ℂ p92X).pow 2))
      · exact (d5Hom 3).zero_mem
    · rw [Submodule.mem_iInf]
      intro a
      rw [Submodule.mem_iInf]
      intro b
      change p92A5 a b - p92A5 b a = 0
      have hcomm : (a = p92X ∧ b = p92X) ↔ (b = p92X ∧ a = p92X) := and_comm
      simp [p92A5, hcomm]
    · change d5Trace p92A5 = 0
      simp [d5Trace, d5Ev2, d5Ev1, Fintype.sum_prod_type, Fin.sum_univ_two,
        FixedTangent.metricInverse, FixedTangent.epsilonUpper, FixedTangent.epsilonLower,
        p92A5, p92X]
  refine ⟨hDivA5, hNoHess, hA5_mem, ?_⟩
  intro hq0
  rw [Submodule.Quotient.mk_eq_zero] at hq0
  obtain ⟨phi, -, hphi⟩ := hq0
  exact hNoHess phi hphi

private theorem p92_part4 :
    d5Trace p92RepairTensor = 0 ∧
    d5Div p92RepairTensor = 0 ∧
    d5Lap p92RepairH = (6 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) ∧
    (∀ b c, d5LinRicci p92RepairTensor b c =
      if b = p92X ∧ c = p92X then
        (-3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly)
      else 0) ∧
    (let Hts : P92Poly P92DualRing :=
        MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
      let gRep := p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts
      let gRepInv := p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts
      gRep * gRepInv = 1 ∧ gRepInv * gRep = 1 ∧ gRep.det = 1 ∧
      p92Ricci gRep gRepInv = 0 ∧ p92Scalar gRep gRepInv = 0) := by
  have hTrH : d5Trace p92RepairTensor = 0 := by
    simp [d5Trace, d5Ev2, d5Ev1, Fintype.sum_prod_type, Fin.sum_univ_two,
      FixedTangent.metricInverse, FixedTangent.epsilonUpper, FixedTangent.epsilonLower,
      p92RepairTensor, p92X]
  have hDivH : d5Div p92RepairTensor = 0 := by
    funext b
    rw [p92_d5Div_eval]
    simp only [p92RepairTensor, show p92U ≠ p92X by decide, show p92V ≠ p92X by decide,
      show p92Y ≠ p92X by decide, false_and, ite_false, map_zero, zero_sub, sub_zero, add_zero,
      Pi.zero_apply]
    split_ifs
    · rw [p92_pderiv_repairH.1, neg_zero]
    · simp
  have hLapH : d5Lap p92RepairH =
      (6 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) := by
    have hHyx : MvPolynomial.pderiv p92X (MvPolynomial.pderiv p92Y p92RepairH) = 0 := by
      rw [p92_pderiv_repairH.1, map_zero]
    have hHxy : MvPolynomial.pderiv p92Y (MvPolynomial.pderiv p92X p92RepairH) = 0 := by
      rw [MvPolynomial.pderiv_comm, p92_pderiv_repairH.1, map_zero]
    have hexp : d5Lap p92RepairH =
        MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V p92RepairH) -
        MvPolynomial.pderiv p92X (MvPolynomial.pderiv p92Y p92RepairH) -
        MvPolynomial.pderiv p92Y (MvPolynomial.pderiv p92X p92RepairH) +
        MvPolynomial.pderiv p92V (MvPolynomial.pderiv p92U p92RepairH) := by
      simp only [d5Lap, d5Trace, d5Hess, p92_sum_index, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, d5Ev2, d5Ev1, LinearMap.pi_apply, LinearMap.proj_apply, d5PD,
        Derivation.coeFn_coe, FixedTangent.metricInverse, FixedTangent.epsilonUpper,
        FixedTangent.epsilonLower, p92U, p92V, p92X, p92Y]
      norm_num
      ring
    rw [hexp, hHyx, hHxy, p92_pderiv_repairH.2.1, p92_pderiv_repairH.2.2]
    simp only [sub_zero, ← add_smul]
    norm_num
  refine ⟨hTrH, hDivH, hLapH, p92_linRicci_repair, ?_⟩
  dsimp only
  let Hts : P92Poly P92DualRing :=
    MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
  have hHtsY : MvPolynomial.pderiv p92Y Hts = 0 := by
    dsimp only [Hts]
    rw [MvPolynomial.pderiv_C_mul, p92_pderiv_liftPoly, p92_pderiv_repairH.1]
    simp [p92LiftPoly]
  have hmul := p92_repaired_mul_inv P92DualRing p92T p92S p92F3 p92Q2 Hts
  have hdet := p92_repaired_det P92DualRing p92T p92S p92F3 p92Q2 Hts
  have hRic0 : p92Ricci (p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts)
      (p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts) = 0 := by
    funext b c
    rw [p92_ricci_repaired P92DualRing p92T p92S p92F3 p92Q2 Hts hHtsY b c]
    simp only [Matrix.zero_apply]
    split_ifs
    · have hsts : p92S * (p92T * p92S) = 0 := by
        calc
          p92S * (p92T * p92S) = p92T * p92S ^ 2 := by ring
          _ = 0 := by rw [p92_dual_s2, mul_zero]
      have h3rd : MvPolynomial.C p92S * p92EvalCoord P92DualRing p92X p92Q2 *
          MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92U Hts) = 0 := by
        dsimp only [Hts]
        rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
        calc
          MvPolynomial.C p92S * p92EvalCoord P92DualRing p92X p92Q2 *
              (MvPolynomial.C (p92T * p92S) *
                MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92U
                  (p92LiftPoly P92DualRing p92RepairH))) =
              MvPolynomial.C (p92S * (p92T * p92S)) * p92EvalCoord P92DualRing p92X p92Q2 *
                MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92U
                  (p92LiftPoly P92DualRing p92RepairH)) := by
            have hC : (MvPolynomial.C (p92S * (p92T * p92S)) : P92Poly P92DualRing) =
                MvPolynomial.C p92S * MvPolynomial.C (p92T * p92S) := map_mul _ _ _
            rw [hC]; ring
          _ = 0 := by rw [hsts, map_zero, zero_mul, zero_mul]
      have h2nd : MvPolynomial.pderiv p92U (MvPolynomial.pderiv p92V Hts) =
          MvPolynomial.C (p92T * p92S) *
            p92LiftPoly P92DualRing ((3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2)) := by
        dsimp only [Hts]
        rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, p92_pderiv_liftPoly,
          p92_pderiv_liftPoly, p92_pderiv_repairH.2.1]
      have h1st : p92Half P92DualRing * MvPolynomial.C (p92T * p92S) *
          p92EvalCoord P92DualRing p92X p92Q2 *
          p92EvalCoord P92DualRing p92U p92F3.derivative.derivative =
          MvPolynomial.C (p92T * p92S) *
            p92LiftPoly P92DualRing ((3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2)) := by
        rw [p92_F3_derivs.2, p92Q2, p92_evalCoord_X_pow, p92_evalCoord_C_mul_X]
        simp only [p92Half, p92LiftPoly, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
          MvPolynomial.map_C, MvPolynomial.map_X]
        have h3 : (MvPolynomial.C (algebraMap ℂ P92DualRing (1 / 2 : ℂ)) : P92Poly P92DualRing) *
            MvPolynomial.C (algebraMap ℂ P92DualRing (6 : ℂ)) =
            MvPolynomial.C (algebraMap ℂ P92DualRing (3 : ℂ)) := by
          rw [← map_mul, ← map_mul]
          norm_num
        linear_combination MvPolynomial.C p92T * MvPolynomial.C p92S * MvPolynomial.X p92X ^ 2 *
          MvPolynomial.X p92U * h3
      rw [h1st, h2nd, mul_assoc (p92Half P92DualRing), mul_assoc (p92Half P92DualRing), h3rd,
        mul_zero, sub_self, add_zero]
    · rfl
  have hScal0 : p92Scalar (p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts)
      (p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts) = 0 := by
    simp [p92Scalar, hRic0]
  exact ⟨hmul.1, hmul.2, hdet, hRic0, hScal0⟩

theorem S_9_2_mixed_einstein_defect_v1_v1 : T_9_2_mixed_einstein_defect_v1 := by
  unfold T_9_2_mixed_einstein_defect_v1
  have hts_ne : p92T * p92S ≠ 0 := fun h0 =>
    one_ne_zero (p92_dual_ts_smul_inj 1 (by simpa using h0))
  exact ⟨p92_part1, p92_part2,
    ⟨p92_dual_t2, p92_dual_s2, hts_ne, p92_dual_ts_smul_inj, p92_part3_analytic,
      p92_part3_A_calc, p92_part3_obs.1, p92_part3_obs.2.1, p92_part3_obs.2.2⟩,
    p92_part4⟩

end ProjectiveTwistorEinsteinGerms.Cards
