module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Data.Fin.Tuple.Basic

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Canonical finite-coordinate Taylor data from actual analytic germs

The homogeneous polynomial is obtained by summing every ordered basis word.
Its coefficients are independent of the chosen convergent multilinear
witness.  A finite family has one positive geometric bound and one actual
display domain, and its ordered-word expansion is absolutely summable there.

The absolutely summable word series is regrouped by its histogram to obtain
the actual monomial-indexed HasSum.  This is a theorem about the given
analytic germs; a formal CK recursion and convergence of a PDE solution
remain separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor

open scoped BigOperators Topology ENNReal NNReal

private abbrev Coordinate (N : Nat) := Fin N → ℂ
private abbrev MultiIndex (N : Nat) := Fin N →₀ ℕ
private abbrev Series (N : Nat) := FormalMultilinearSeries ℂ (Coordinate N) ℂ
private abbrev Words (N : Nat) := Σ n : Nat, Fin n → Fin N

private def degree {N : Nat} (a : MultiIndex N) : Nat := a.sum (fun _ k => k)

private def histogram {N n : Nat} (w : Fin n → Fin N) : MultiIndex N :=
  ∑ j : Fin n, Finsupp.single (w j) 1

private def basisWord {N n : Nat} (w : Fin n → Fin N) : Fin n → Coordinate N :=
  fun j => Pi.single (w j) (1 : ℂ)

private def wordPolynomial {N : Nat} {R : Type*} [CommSemiring R] (n : Nat)
    (c : (Fin n → Fin N) → R) : MvPolynomial (Fin N) R :=
  ∑ w : Fin n → Fin N, MvPolynomial.monomial (histogram w) (c w)

private def diagonalPolynomial {N : Nat} (p : Series N) (n : Nat) :
    MvPolynomial (Fin N) ℂ :=
  wordPolynomial n (fun w => p n (basisWord w))

private def grouped {N : Nat} (p : Series N) (a : MultiIndex N) : ℂ :=
  (diagonalPolynomial p (degree a)).coeff a

private def monomialValue {N : Nat} (a : MultiIndex N) (x : Coordinate N) : ℂ :=
  a.prod (fun i k => x i ^ k)

private def wordHistogram {N : Nat} (w : Words N) : MultiIndex N := histogram w.2

private def wordWeight {N : Nat} (p : Series N) (x : Coordinate N) (w : Words N) : ℂ :=
  p w.1 (basisWord w.2) * (∏ j : Fin w.1, x (w.2 j))

private theorem wordPolynomial_coeff {N : Nat} {R : Type*} [CommSemiring R]
    (n : Nat) (c : (Fin n → Fin N) → R) (a : MultiIndex N) :
    (wordPolynomial n c).coeff a =
      ∑ w : Fin n → Fin N, if histogram w = a then c w else 0 := by
  classical
  simp only [wordPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

private theorem monomial_histogram {N n : Nat} {R : Type*} [CommSemiring R]
    (w : Fin n → Fin N) :
    (MvPolynomial.monomial (histogram w) (1 : R) : MvPolynomial (Fin N) R) =
      ∏ j : Fin n, MvPolynomial.X (w j) := by
  simpa only [histogram, Finset.prod_const_one, MvPolynomial.X] using
    (MvPolynomial.monomial_sum_prod (R := R) Finset.univ
      (fun j : Fin n => Finsupp.single (w j) 1) (fun _ => (1 : R)))

private theorem histogram_product {N n : Nat} (w : Fin n → Fin N)
    (x : Coordinate N) :
    (histogram w).prod (fun i k => x i ^ k) = ∏ j : Fin n, x (w j) := by
  have h := congrArg (fun Q : MvPolynomial (Fin N) ℂ => MvPolynomial.eval x Q)
    (monomial_histogram (R := ℂ) w)
  simpa only [MvPolynomial.eval_monomial, one_mul, map_prod, MvPolynomial.eval_X] using h

private theorem diagonal_expansion {N : Nat} (p : Series N) (n : Nat)
    (x : Coordinate N) :
    p n (fun _ => x) =
      ∑ w : Fin n → Fin N, p n (basisWord w) * (∏ j : Fin n, x (w j)) := by
  classical
  have hx : (∑ i : Fin N, x i • Pi.single i (1 : ℂ)) = x := by
    ext j
    simp [Pi.single_apply, smul_eq_mul]
  calc
    _ = p n (fun _ : Fin n => ∑ i : Fin N, x i • Pi.single i (1 : ℂ)) :=
      congrArg (fun z : Coordinate N => p n (fun _ => z)) hx.symm
    _ = ∑ w : Fin n → Fin N,
        p n (fun j => x (w j) • Pi.single (w j) (1 : ℂ)) :=
      (p n).toMultilinearMap.map_sum
        (fun (_ : Fin n) (i : Fin N) => x i • Pi.single i (1 : ℂ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have h := (p n).toMultilinearMap.map_smul_univ
        (fun j : Fin n => x (w j)) (basisWord w)
      exact h.trans (mul_comm _ _)

private theorem eval_diagonalPolynomial {N : Nat} (p : Series N) (n : Nat)
    (x : Coordinate N) :
    MvPolynomial.eval x (diagonalPolynomial p n) = p n (fun _ => x) := by
  classical
  rw [diagonal_expansion]
  simp only [diagonalPolynomial, wordPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro w _
  rw [histogram_product]

private theorem diagonal_independent {N : Nat} {f : Coordinate N → ℂ}
    {p q : Series N} (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt f q 0)
    (n : Nat) (x : Coordinate N) :
    p n (fun _ => x) = q n (fun _ => x) := by
  have hzero : HasFPowerSeriesAt (0 : Coordinate N → ℂ) (p - q) 0 := by
    simpa only [sub_self] using hp.sub hq
  have h := hzero.apply_eq_zero n x
  change p n (fun _ => x) - q n (fun _ => x) = 0 at h
  exact sub_eq_zero.mp h

private theorem polynomial_independent {N : Nat} {f : Coordinate N → ℂ}
    {p q : Series N} (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt f q 0)
    (n : Nat) : diagonalPolynomial p n = diagonalPolynomial q n := by
  apply MvPolynomial.funext
  intro x
  rw [eval_diagonalPolynomial, eval_diagonalPolynomial]
  exact diagonal_independent hp hq n x

private theorem unit_word_polynomial {N : Nat} {R : Type*} [CommSemiring R]
    (n : Nat) :
    wordPolynomial n (fun _ : Fin n → Fin N => (1 : R)) =
      (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R)) ^ n := by
  unfold wordPolynomial
  simp_rw [monomial_histogram]
  simpa only [Finset.prod_const, Finset.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin n) (i : Fin N) =>
      (MvPolynomial.X i : MvPolynomial (Fin N) R))).symm

private theorem histogram_count {N : Nat} (a : MultiIndex N) :
    (∑ w : Fin (degree a) → Fin N,
      if histogram w = a then (1 : ℝ) else 0) = (a.multinomial : ℝ) := by
  classical
  have h := congrArg (fun Q : MvPolynomial (Fin N) ℝ => Q.coeff a)
    (unit_word_polynomial (N := N) (R := ℝ) (degree a))
  rw [wordPolynomial_coeff, MvPolynomial.coeff_sum_X_pow_of_fintype] at h
  simpa only [ite_eq_left (show a.sum (fun _ k => k) = degree a from rfl)] using h

private theorem norm_basisWord_le {N : Nat} (p : Series N) (n : Nat)
    (w : Fin n → Fin N) : ‖p n (basisWord w)‖ ≤ ‖p n‖ := by
  have h := (p n).le_opNorm (basisWord w)
  simpa only [basisWord, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using h

private theorem norm_grouped_le {N : Nat} (p : Series N) (a : MultiIndex N) :
    ‖grouped p a‖ ≤ ‖p (degree a)‖ * (a.multinomial : ℝ) := by
  classical
  rw [grouped, diagonalPolynomial, wordPolynomial_coeff]
  calc
    _ ≤ ∑ w : Fin (degree a) → Fin N,
        ‖if histogram w = a then p (degree a) (basisWord w) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ w : Fin (degree a) → Fin N,
        if histogram w = a then ‖p (degree a)‖ else 0 := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : histogram w = a
      · simpa only [ite_eq_left hw] using norm_basisWord_le p (degree a) w
      · simp only [ite_eq_right hw, norm_zero, le_refl]
    _ = ‖p (degree a)‖ * (a.multinomial : ℝ) := by
      rw [← histogram_count a]
      simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]

private theorem grouped_geometric_bound {N : Nat} (p : Series N) (M R : ℝ)
    (hp : ∀ n, ‖p n‖ ≤ M / R ^ n) (a : MultiIndex N) :
    ‖grouped p a‖ ≤ M * (a.multinomial : ℝ) / R ^ degree a := by
  calc
    _ ≤ ‖p (degree a)‖ * (a.multinomial : ℝ) := norm_grouped_le p a
    _ ≤ (M / R ^ degree a) * (a.multinomial : ℝ) :=
      mul_le_mul_of_nonneg_right (hp _) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem degree_eq_sum {N : Nat} (a : MultiIndex N) :
    degree a = ∑ i : Fin N, a i := by
  exact Finsupp.sum_fintype a (fun (_ : Fin N) (k : Nat) => k) (fun _ => rfl)

private theorem degree_histogram {N n : Nat} (w : Fin n → Fin N) :
    degree (histogram w) = n := by
  classical
  rw [degree_eq_sum]
  simp only [histogram, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp

private def histogramFiberEquiv {N : Nat} (a : MultiIndex N) :
    {w : Words N // wordHistogram w = a} ≃
      {w : Fin (degree a) → Fin N // histogram w = a} where
  toFun := by
    rintro ⟨⟨n, w⟩, hw⟩
    have hn : n = degree a := by
      calc
        n = degree (histogram w) := (degree_histogram w).symm
        _ = degree a := congrArg degree hw
    subst n
    exact ⟨w, hw⟩
  invFun w := ⟨⟨degree a, w.1⟩, w.2⟩
  left_inv := by
    rintro ⟨⟨n, w⟩, hw⟩
    have hn : n = degree a := by
      calc
        n = degree (histogram w) := (degree_histogram w).symm
        _ = degree a := congrArg degree hw
    subst n
    rfl
  right_inv := by
    rintro ⟨w, hw⟩
    rfl

private theorem grouped_subtype_sum {N : Nat} (p : Series N) (a : MultiIndex N) :
    grouped p a = ∑ w : {w : Fin (degree a) → Fin N // histogram w = a},
      p (degree a) (basisWord w.1) := by
  classical
  rw [grouped, diagonalPolynomial, wordPolynomial_coeff, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by intro w; simp) _

private theorem histogram_fiber_sum {N : Nat} (p : Series N) (x : Coordinate N)
    (a : MultiIndex N) :
    (∑' w : {w : Words N // wordHistogram w = a}, wordWeight p x w.1) =
      grouped p a * monomialValue a x := by
  classical
  let e := histogramFiberEquiv a
  rw [← e.symm.tsum_eq (fun w : {w : Words N // wordHistogram w = a} =>
    wordWeight p x w.1), tsum_fintype]
  change (∑ w : {w : Fin (degree a) → Fin N // histogram w = a},
    p (degree a) (basisWord w.1) * (∏ j : Fin (degree a), x (w.1 j))) =
      grouped p a * monomialValue a x
  have hm (w : {w : Fin (degree a) → Fin N // histogram w = a}) :
      (∏ j : Fin (degree a), x (w.1 j)) = monomialValue a x := by
    rw [← histogram_product]
    exact congrArg (fun b : MultiIndex N => b.prod (fun i k => x i ^ k)) w.2
  simp_rw [hm]
  rw [← Finset.sum_mul, grouped_subtype_sum]

private theorem regroup_word_series {N : Nat} (p : Series N) (x : Coordinate N) (v : ℂ)
    (habs : Summable (fun n : Nat => ∑ w : Fin n → Fin N,
      ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖))
    (hactual : HasSum (fun n : Nat => ∑ w : Fin n → Fin N,
      p n (basisWord w) * (∏ j : Fin n, x (w j))) v) :
    Summable (fun a : MultiIndex N => ‖grouped p a * monomialValue a x‖) ∧
      HasSum (fun a : MultiIndex N => grouped p a * monomialValue a x) v := by
  classical
  have hnorm : Summable (fun w : Words N => ‖wordWeight p x w‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype
      (fun w : Fin n → Fin N => ‖wordWeight p x ⟨n, w⟩‖)).summable, ?_⟩
    simpa only [tsum_fintype, wordWeight] using habs
  have hword : Summable (wordWeight p x) := hnorm.of_norm
  have hdegree := hword.hasSum.sigma
    (fun n => hasSum_fintype (fun w : Fin n → Fin N => wordWeight p x ⟨n, w⟩))
  have htotal : (∑' w : Words N, wordWeight p x w) = v := by
    apply hdegree.unique
    simpa only [wordWeight] using hactual
  have hwordActual : HasSum (wordWeight p x) v := by
    simpa only [htotal] using hword.hasSum
  have hcanonical : HasSum (fun a : MultiIndex N => grouped p a * monomialValue a x) v := by
    have hc := hwordActual.tsum_fiberwise wordHistogram
    change HasSum (fun a : MultiIndex N =>
      ∑' w : {w : Words N // wordHistogram w = a}, wordWeight p x w.1) v at hc
    simpa only [histogram_fiber_sum] using hc
  have hgroupnorm : Summable (fun a : MultiIndex N =>
      ∑' w : {w : Words N // wordHistogram w = a}, ‖wordWeight p x w.1‖) :=
    (hnorm.hasSum.tsum_fiberwise wordHistogram).summable
  have hle (a : MultiIndex N) : ‖grouped p a * monomialValue a x‖ ≤
      ∑' w : {w : Words N // wordHistogram w = a}, ‖wordWeight p x w.1‖ := by
    rw [← histogram_fiber_sum]
    exact norm_tsum_le_tsum_norm (hnorm.subtype _)
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgroupnorm, hcanonical⟩

private theorem word_norm_sum_le {N : Nat} (p : Series N) (n : Nat)
    (x : Coordinate N) :
    (∑ w : Fin n → Fin N, ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖) ≤
      ‖p n‖ * (∑ i : Fin N, ‖x i‖) ^ n := by
  have hprod : (∑ i : Fin N, ‖x i‖) ^ n =
      ∑ w : Fin n → Fin N, ∏ j : Fin n, ‖x (w j)‖ := by
    simpa only [Finset.prod_const, Finset.card_fin] using
      Fintype.prod_sum (fun (_ : Fin n) (i : Fin N) => ‖x i‖)
  rw [hprod, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right (norm_basisWord_le p n w)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

private theorem norm_le_sum_coordinate_norms {N : Nat} (x : Coordinate N) :
    ‖x‖ ≤ ∑ i : Fin N, ‖x i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)

private theorem sup_ball_inside_l1 {N : Nat} (R : ℝ) (x : Coordinate N)
    (hx : ‖x‖ < R / ((N : ℝ) + 1)) : (∑ i : Fin N, ‖x i‖) < R := by
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have hsmall := (lt_div_iff₀ hpos).mp hx
  calc
    _ ≤ ∑ _i : Fin N, ‖x‖ := Finset.sum_le_sum (fun i _ => norm_le_pi_norm x i)
    _ = (N : ℝ) * ‖x‖ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
    _ < R := by nlinarith

private theorem summable_word_norms {N : Nat} (p : Series N) (s : ℝ≥0)
    (hspr : (s : ℝ≥0∞) < p.radius) (x : Coordinate N)
    (hx : (∑ i : Fin N, ‖x i‖) < (s : ℝ)) :
    Summable (fun n : Nat => ∑ w : Fin n → Fin N,
      ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖) := by
  let a : ℝ≥0 := ⟨∑ i : Fin N, ‖x i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _)⟩
  have has : (a : ℝ≥0∞) < (s : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (show a < s from hx)
  have hg : Summable (fun n : Nat => ‖p n‖ * (a : ℝ) ^ n) :=
    p.summable_norm_mul_pow (r := a) (has.trans hspr)
  have hn (n : Nat) : 0 ≤ ∑ w : Fin n → Fin N,
      ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (n : Nat) : (∑ w : Fin n → Fin N,
      ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖) ≤
      ‖p n‖ * (a : ℝ) ^ n := word_norm_sum_le (N := N) p n x
  exact Summable.of_nonneg_of_le hn hb hg

private theorem actual_word_hasSum {N : Nat} (f : Coordinate N → ℂ)
    (p : Series N) (r : ℝ≥0∞) (hr : HasFPowerSeriesOnBall f p 0 r)
    (s : ℝ≥0) (hsr : (s : ℝ≥0∞) < r) (x : Coordinate N)
    (hx : (∑ i : Fin N, ‖x i‖) < (s : ℝ)) :
    HasSum (fun n : Nat => ∑ w : Fin n → Fin N,
      p n (basisWord w) * (∏ j : Fin n, x (w j))) (f x) := by
  have hxs : (‖x‖₊ : ℝ≥0∞) < (s : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < s from
      (norm_le_sum_coordinate_norms x).trans_lt hx)
  have hxdom : x ∈ Metric.eball (0 : Coordinate N) r :=
    mem_eball_zero_iff.mpr (hxs.trans hsr)
  have hactual : HasSum (fun n : Nat => p n (fun _ => x)) (f x) := by
    simpa only [zero_add] using hr.hasSum hxdom
  have hw : (fun n : Nat => p n (fun _ => x)) =
      (fun n : Nat => ∑ w : Fin n → Fin N,
        p n (basisWord w) * (∏ j : Fin n, x (w j))) := by
    funext n
    exact diagonal_expansion p n x
  rw [← hw]
  exact hactual

private theorem germ_word_data {N : Nat} (f : Coordinate N → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    ∃ (p : Series N) (s : ℝ≥0) (M : ℝ),
      0 < (s : ℝ) ∧ 0 < M ∧ HasFPowerSeriesAt f p 0 ∧
      (∀ n, ‖p n‖ ≤ M / (s : ℝ) ^ n) ∧
      ∀ x : Coordinate N, (∑ i : Fin N, ‖x i‖) < (s : ℝ) →
        Summable (fun n : Nat => ∑ w : Fin n → Fin N,
          ‖p n (basisWord w) * (∏ j : Fin n, x (w j))‖) ∧
        HasSum (fun n : Nat => ∑ w : Fin n → Fin N,
          p n (basisWord w) * (∏ j : Fin n, x (w j))) (f x) := by
  rcases hf with ⟨p, r, hr⟩
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hs : 0 < (s : ℝ) := by simpa using ENNReal.coe_pos.mp hs0
  have hspr : (s : ℝ≥0∞) < p.radius := hsr.trans_le hr.r_le
  obtain ⟨M, hM, hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs hspr
  refine ⟨p, s, M, hs, hM, ⟨r, hr⟩, hbound, ?_⟩
  intro x hx
  exact ⟨summable_word_norms p s hspr x hx, actual_word_hasSum f p r hr s hsr x hx⟩

/-- Canonical coefficients and one actual common absolutely convergent
ordered-word expansion. The final all-multiindex regrouping is separate. -/
private theorem exists_canonical_geometric_word_taylor
    (N L : Nat) (f : Fin L → (Fin N → ℂ) → ℂ)
    (hf : ∀ l, AnalyticAt ℂ (f l) (0 : Fin N → ℂ)) :
    ∃ (p : Fin L → FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ)
      (C : Fin L → MvPowerSeries (Fin N) ℂ) (M R : ℝ),
      0 < M ∧ 0 < R ∧
      (∀ l, HasFPowerSeriesAt (f l) (p l) (0 : Fin N → ℂ)) ∧
      (∀ l a, ‖MvPowerSeries.coeff a (C l)‖ ≤
        M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) ∧
      (∀ l (q : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ),
        HasFPowerSeriesAt (f l) q (0 : Fin N → ℂ) →
        ∀ a, MvPowerSeries.coeff a (C l) =
          ∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
            if (∑ j : Fin (a.sum (fun _ k => k)), Finsupp.single (w j) 1) = a then
              q (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ)) else 0) ∧
      (∀ l (x : Fin N → ℂ), (∑ i : Fin N, ‖x i‖) < R →
        Summable (fun n : Nat => ∑ w : Fin n → Fin N,
          ‖p l n (fun j => Pi.single (w j) (1 : ℂ)) * (∏ j : Fin n, x (w j))‖) ∧
        HasSum (fun n : Nat => ∑ w : Fin n → Fin N,
          p l n (fun j => Pi.single (w j) (1 : ℂ)) * (∏ j : Fin n, x (w j))) (f l x)) ∧
      ∀ x : Fin N → ℂ, ‖x‖ < R / ((N : ℝ) + 1) → (∑ i : Fin N, ‖x i‖) < R := by
  classical
  have hex := fun l : Fin L => germ_word_data (f l) (hf l)
  choose p s D hs hD hp hbound hvalues using hex
  let radii : Finset ℝ := insert 1 (Finset.univ.image (fun l : Fin L => (s l : ℝ)))
  have hne : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let R : ℝ := radii.min' hne
  have hR : 0 < R := by
    have hm : R ∈ radii := Finset.min'_mem radii hne
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
      rw [← hl]
      exact hs l
  have hRle (l : Fin L) : R ≤ (s l : ℝ) :=
    Finset.min'_le radii (s l : ℝ)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
  let M : ℝ := 1 + ∑ l : Fin L, D l
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ l : Fin L, D l := Finset.sum_nonneg (fun l _ => (hD l).le)
    dsimp only [M]
    linarith
  have hDle (l : Fin L) : D l ≤ M := by
    have hsum := Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ l)
    dsimp only [M]
    linarith
  have hcommon (l : Fin L) (n : Nat) : ‖p l n‖ ≤ M / R ^ n := by
    calc
      _ ≤ D l / (s l : ℝ) ^ n := hbound l n
      _ ≤ D l / R ^ n := div_le_div_of_nonneg_left (hD l).le (pow_pos hR n)
        (pow_le_pow_left₀ hR.le (hRle l) n)
      _ ≤ M / R ^ n := (div_le_div_iff_of_pos_right (pow_pos hR n)).mpr (hDle l)
  let C : Fin L → MvPowerSeries (Fin N) ℂ := fun l a => grouped (p l) a
  refine ⟨p, C, M, R, hM, hR, hp, ?_, ?_, ?_, ?_⟩
  · intro l a
    exact grouped_geometric_bound (p l) M R (hcommon l) a
  · intro l q hq a
    change (diagonalPolynomial (p l) (degree a)).coeff a = _
    rw [polynomial_independent (hp l) hq]
    exact wordPolynomial_coeff (degree a) (fun w => q (degree a) (basisWord w)) a
  · intro l x hx
    exact hvalues l x (hx.trans_le (hRle l))
  · intro x hx
    exact sup_ball_inside_l1 R x hx

/-- Actual finite analytic germs have witness-independent canonical
monomial coefficients, a common positive geometric bound, an absolutely
convergent monomial evaluation, and an original-sup-norm subball. -/
theorem exists_canonical_geometric_taylor
    (N L : Nat) (f : Fin L → (Fin N → ℂ) → ℂ)
    (hf : ∀ l, AnalyticAt ℂ (f l) (0 : Fin N → ℂ)) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∃ C : Fin L → MvPowerSeries (Fin N) ℂ,
        (∀ l a, ‖MvPowerSeries.coeff a (C l)‖ ≤
          M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) ∧
        (∀ l (x : Fin N → ℂ), (∑ i : Fin N, ‖x i‖) < R →
          Summable (fun a : Fin N →₀ ℕ =>
            ‖MvPowerSeries.coeff a (C l) * a.prod (fun i k => x i ^ k)‖) ∧
          HasSum (fun a : Fin N →₀ ℕ =>
            MvPowerSeries.coeff a (C l) * a.prod (fun i k => x i ^ k)) (f l x)) ∧
        (∀ l (q : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ),
          HasFPowerSeriesAt (f l) q (0 : Fin N → ℂ) →
          ∀ a, MvPowerSeries.coeff a (C l) =
            ∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
              if (∑ j : Fin (a.sum (fun _ k => k)), Finsupp.single (w j) 1) = a then
                q (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ)) else 0) ∧
        ∀ x : Fin N → ℂ, ‖x‖ < R / ((N : ℝ) + 1) → (∑ i : Fin N, ‖x i‖) < R := by
  obtain ⟨p, C, M, R, hM, hR, hp, hbound, hcanonical, hvalues, hball⟩ :=
    exists_canonical_geometric_word_taylor N L f hf
  refine ⟨M, R, hM, hR, C, hbound, ?_, hcanonical, hball⟩
  intro l x hx
  obtain ⟨habs, hactual⟩ := hvalues l x hx
  have hcoeff (a : MultiIndex N) : MvPowerSeries.coeff a (C l) = grouped (p l) a := by
    calc
      _ = ∑ w : Fin (degree a) → Fin N,
          if histogram w = a then p l (degree a) (basisWord w) else 0 := hcanonical l (p l) (hp l) a
      _ = grouped (p l) a :=
        (wordPolynomial_coeff (degree a) (fun w => p l (degree a) (basisWord w)) a).symm
  have hregroup := regroup_word_series (p l) x (f l x) habs hactual
  simpa only [hcoeff, monomialValue] using hregroup

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor

set_option autoImplicit false

/-!
# Actual coordinate differentiation and multiplication of canonical Taylor data

Canonicality is the ordered-word formula for every convergent multilinear
witness, without asserting uniqueness of raw multilinear maps.  The
derivative proof uses the actual `derivSeries` representation of `fderiv`.
The multiplication proof uses the actual local Leibniz identity and strong
induction on the multiindex degree, after the derivative identity is proved.

This file makes no assertion about nonlinear formal substitution, CK
convergence, or the scalar analytic majorant's coefficient recurrence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorCalculus

open scoped BigOperators Topology ENNReal
open Filter

/-- The same canonical coefficient condition supplied by
`exists_canonical_geometric_taylor`: every convergent witness gives the same
sum over the complete histogram fiber. -/
def IsCanonicalTaylor {N : Nat} (f : (Fin N → ℂ) → ℂ)
    (C : MvPowerSeries (Fin N) ℂ) : Prop :=
  ∀ p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ,
    HasFPowerSeriesAt f p (0 : Fin N → ℂ) →
    ∀ a, MvPowerSeries.coeff a C =
      ∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
        if (∑ j : Fin (a.sum (fun _ k => k)), Finsupp.single (w j) 1) = a then
          p (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ)) else 0

private abbrev Coordinate (N : Nat) := Fin N → ℂ
private abbrev Series (N : Nat) := FormalMultilinearSeries ℂ (Coordinate N) ℂ

private def basis {N : Nat} (i : Fin N) : Coordinate N := Pi.single i 1

private def histogram {N n : Nat} (w : Fin n → Fin N) : Fin N →₀ ℕ :=
  ∑ j : Fin n, Finsupp.single (w j) 1

private def basisWord {N n : Nat} (w : Fin n → Fin N) : Fin n → Coordinate N :=
  fun j => basis (w j)

private def poly {N : Nat} (p : Series N) (n : Nat) : MvPolynomial (Fin N) ℂ :=
  ∑ w : Fin n → Fin N, MvPolynomial.monomial (histogram w) (p n (basisWord w))

private theorem degree_eq_sum {N : Nat} (a : Fin N →₀ ℕ) :
    a.degree = a.sum (fun _ k => k) := rfl

private theorem poly_coeff {N : Nat} (p : Series N) (n : Nat) (a : Fin N →₀ ℕ) :
    (poly p n).coeff a = ∑ w : Fin n → Fin N,
      if histogram w = a then p n (basisWord w) else 0 := by
  classical
  simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

private theorem canonical_poly {N : Nat} {f : Coordinate N → ℂ}
    {C : MvPowerSeries (Fin N) ℂ} (hC : IsCanonicalTaylor f C)
    {p : Series N} (hp : HasFPowerSeriesAt f p 0) (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff a C = (poly p a.degree).coeff a := by
  rw [poly_coeff]
  exact hC p hp a

private theorem histogram_product {N n : Nat} (w : Fin n → Fin N)
    (x : Coordinate N) :
    (histogram w).prod (fun i k => x i ^ k) = ∏ j : Fin n, x (w j) := by
  classical
  have h : (MvPolynomial.monomial (histogram w) (1 : ℂ)) =
      ∏ j : Fin n, MvPolynomial.X (w j) := by
    simpa only [histogram, Finset.prod_const_one, MvPolynomial.X] using
      (MvPolynomial.monomial_sum_prod (R := ℂ) Finset.univ
        (fun j : Fin n => Finsupp.single (w j) 1) (fun _ => 1))
  have he := congrArg (MvPolynomial.eval x) h
  simpa only [MvPolynomial.eval_monomial, one_mul, map_prod, MvPolynomial.eval_X] using he

private theorem diagonal_expansion {N : Nat} (p : Series N) (n : Nat)
    (x : Coordinate N) :
    p n (fun _ => x) =
      ∑ w : Fin n → Fin N, p n (basisWord w) * (∏ j : Fin n, x (w j)) := by
  classical
  have hx : (∑ i : Fin N, x i • Pi.single i (1 : ℂ)) = x := by
    ext j
    simp [Pi.single_apply, smul_eq_mul]
  calc
    _ = p n (fun _ : Fin n => ∑ i : Fin N, x i • Pi.single i (1 : ℂ)) :=
      congrArg (fun z : Coordinate N => p n (fun _ => z)) hx.symm
    _ = ∑ w : Fin n → Fin N,
        p n (fun j => x (w j) • Pi.single (w j) (1 : ℂ)) :=
      (p n).toMultilinearMap.map_sum
        (fun (_ : Fin n) (i : Fin N) => x i • Pi.single i (1 : ℂ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have h := (p n).toMultilinearMap.map_smul_univ
        (fun j : Fin n => x (w j)) (basisWord w)
      exact h.trans (mul_comm _ _)

private theorem eval_poly {N : Nat} (p : Series N) (n : Nat) (x : Coordinate N) :
    MvPolynomial.eval x (poly p n) = p n (fun _ => x) := by
  classical
  rw [diagonal_expansion]
  simp only [poly, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro w _
  rw [histogram_product]

private theorem exists_canonical {N : Nat} (f : Coordinate N → ℂ)
    (hf : AnalyticAt ℂ f 0) : ∃ C, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hcanonical, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1 (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun p hp a => hcanonical 0 p hp a⟩

private theorem canonical_unique {N : Nat} {f : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor f D) : C = D := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [hC p hp a, hD p hp a]

private theorem canonical_congr {N : Nat} {f g : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hfg : f =ᶠ[𝓝 0] g)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) : C = D := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [hC p hp a, hD p (hp.congr hfg) a]

private theorem canonical_value {N : Nat} {f : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) : MvPowerSeries.coeff 0 C = f 0 := by
  obtain ⟨p, hp⟩ := hf
  rw [canonical_poly hC hp]
  have hpoly : poly p 0 = MvPolynomial.C (p 0 (fun _ => (0 : Coordinate N))) := by
    apply MvPolynomial.funext
    intro x
    rw [eval_poly, MvPolynomial.eval_C]
    exact congrArg (p 0) (by funext j; exact Fin.elim0 j)
  rw [show (0 : Fin N →₀ ℕ).degree = 0 from map_zero _, hpoly]
  simpa using hp.coeff_zero (fun _ => 0)

private theorem canonical_add_eq {N : Nat} {f g : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D E : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D)
    (hE : IsCanonicalTaylor (f + g) E) : E = C + D := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  apply MvPowerSeries.ext
  intro a
  rw [map_add, canonical_poly hE (hp.add hq), canonical_poly hC hp, canonical_poly hD hq]
  have hpoly : poly (p + q) a.degree = poly p a.degree + poly q a.degree := by
    classical
    simp only [poly, FormalMultilinearSeries.add_apply,
      _root_.add_apply, map_add, Finset.sum_add_distrib]
  rw [hpoly]
  rfl

private theorem canonical_add {N : Nat} {f g : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) :
    IsCanonicalTaylor (f + g) (C + D) := by
  obtain ⟨E, hE⟩ := exists_canonical (f + g) (hf.add hg)
  rw [← canonical_add_eq hf hg hC hD hE]
  exact hE

private def directionSeries {N : Nat} (p : Series N) (i : Fin N) : Series N :=
  (ContinuousLinearMap.apply ℂ ℂ (basis i)).compFormalMultilinearSeries p.derivSeries

private theorem direction_hasFPowerSeries {N : Nat} {f : Coordinate N → ℂ}
    {p : Series N} (hp : HasFPowerSeriesAt f p 0) (i : Fin N) :
    HasFPowerSeriesAt (fun x => fderiv ℂ f x (basis i)) (directionSeries p i) 0 := by
  obtain ⟨r, hr⟩ := hp
  refine ⟨r, ?_⟩
  exact (ContinuousLinearMap.apply ℂ ℂ (basis i)).comp_hasFPowerSeriesOnBall hr.fderiv

private theorem direction_analytic {N : Nat} {f : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (i : Fin N) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x (basis i)) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨directionSeries p i, direction_hasFPowerSeries hp i⟩

private theorem derivSeries_diagonal {N : Nat} (p : Series N) (n : Nat)
    (x y : Coordinate N) :
    p.derivSeries n (fun _ => x) y =
      ∑ j : Fin (1 + n), p (1 + n) (Function.update (fun _ => x) j y) := by
  classical
  simp only [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe,
    Function.comp_apply, map_sum, _root_.sum_apply,
    continuousMultilinearCurryFin1_apply, Matrix.zero_empty, Fin.snoc_zero,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  let e : Fin (1 + n) → {s : Finset (Fin (1 + n)) // s.card = n} :=
    fun j => ⟨{j}ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
        Nat.add_sub_cancel_left]⟩
  have he : Function.Bijective e := by
    constructor
    · intro j k h
      exact Finset.singleton_injective (compl_injective (Subtype.ext_iff.mp h))
    · rintro ⟨s, hs⟩
      have hc : sᶜ.card = 1 := by simp only [Finset.card_compl, Fintype.card_fin, hs,
        Nat.add_sub_cancel_right]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      refine ⟨j, Subtype.ext ?_⟩
      exact (congrArg (fun t : Finset (Fin (1 + n)) => tᶜ) hj).symm.trans (by simp)
  refine (Fintype.sum_bijective e he _ _ (fun j => ?_)).symm
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [e]
  · simp [e, hk]

private theorem eval_coordinate_hasDerivAt {N : Nat} (P : MvPolynomial (Fin N) ℂ)
    (x : Coordinate N) (i : Fin N) :
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (x + t • basis i) P)
      (MvPolynomial.eval x (MvPolynomial.pderiv i P)) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using
      hasDerivAt_const (0 : ℂ) c
  | add P Q hP hQ =>
    simpa only [map_add, Pi.add_apply] using! hP.add hQ
  | mul_X P j hP =>
    have hj : HasDerivAt (fun t : ℂ => (x + t • basis i) j) (basis i j) 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using!
        (((hasDerivAt_id (0 : ℂ)).mul_const (basis i j)).const_add (x j))
    have hd : MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j)) = basis i j := by
      rw [MvPolynomial.pderiv_X]
      by_cases h : j = i <;> simp [basis, h]
    simpa only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
      hd, zero_smul, add_zero, Pi.mul_apply] using! hP.mul hj

private def diagonalCLM {N : Nat} (k : Nat) : Coordinate N →L[ℂ] (Fin k → Coordinate N) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ (Coordinate N)

private theorem poly_direction {N : Nat} (p : Series N) (n : Nat) (i : Fin N) :
    poly (directionSeries p i) n = MvPolynomial.pderiv i (poly p (1 + n)) := by
  classical
  apply MvPolynomial.funext
  intro x
  rw [eval_poly]
  change p.derivSeries n (fun _ => x) (basis i) = _
  have hp := ((p (1 + n)).hasFDerivAt (fun _ => x)).comp x
    (diagonalCLM (N := N) (1 + n)).hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℂ => x + t • basis i) (basis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (basis i)).const_add x
  have h := hp.comp_hasDerivAt_of_eq (0 : ℂ) hcurve (by simp)
  have hv : ((p (1 + n)).linearDeriv (fun _ => x))
      (fun _ => basis i) = p.derivSeries n (fun _ => x) (basis i) := by
    simp only [derivSeries_diagonal, ContinuousMultilinearMap.linearDeriv_apply]
  have h' : HasDerivAt (fun t : ℂ => MvPolynomial.eval (x + t • basis i) (poly p (1 + n)))
      (p.derivSeries n (fun _ => x) (basis i)) 0 := by
    simpa only [Function.comp_def, eval_poly, ContinuousLinearMap.comp_apply,
      diagonalCLM, ContinuousLinearMap.coe_pi', ContinuousLinearMap.id_apply, hv] using! h
  exact (h'.unique (eval_coordinate_hasDerivAt (poly p (1 + n)) x i))

/-- Actual coordinate Fréchet differentiation has the ordinary monomial
coefficient rule for any two canonical representatives. -/
theorem canonical_coordinate_derivative {N : Nat} {f : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (i : Fin N)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C)
    (hD : IsCanonicalTaylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) D)
    (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff a D = (a i + 1 : ℂ) *
      MvPowerSeries.coeff (a + Finsupp.single i 1) C := by
  obtain ⟨p, hp⟩ := hf
  have hd := direction_hasFPowerSeries hp i
  rw [canonical_poly hD hd, poly_direction, MvPolynomial.coeff_pderiv]
  have hdeg : (a + Finsupp.single i 1).degree = 1 + a.degree := by
    simp only [map_add, Finsupp.degree_single, Nat.add_comm]
  rw [canonical_poly hC hp, hdeg]
  exact mul_comm _ _

private theorem derivative_canonical {N : Nat} {f : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (i : Fin N) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) :
    IsCanonicalTaylor (fun x => fderiv ℂ f x (basis i)) (MvPowerSeries.pderiv i C) := by
  obtain ⟨D, hD⟩ := exists_canonical _ (direction_analytic hf i)
  have hEq : D = MvPowerSeries.pderiv i C := by
    apply MvPowerSeries.ext
    intro a
    rw [canonical_coordinate_derivative hf i hC hD, MvPowerSeries.coeff_pderiv]
    exact mul_comm _ _
  rw [← hEq]
  exact hD

private theorem leibniz_germ {N : Nat} {f g : Coordinate N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (i : Fin N) :
    (fun x => fderiv ℂ (f * g) x (basis i)) =ᶠ[𝓝 0]
      (fun x => fderiv ℂ f x (basis i) * g x + f x * fderiv ℂ g x (basis i)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  filter_upwards [hp.eventually_differentiableAt, hq.eventually_differentiableAt] with x hfx hgx
  rw [fderiv_mul hfx hgx]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem canonical_mul_degree {N : Nat} (n : Nat) :
    ∀ (f g : Coordinate N → ℂ) (C D E : MvPowerSeries (Fin N) ℂ),
      AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      IsCanonicalTaylor f C → IsCanonicalTaylor g D → IsCanonicalTaylor (f * g) E →
      ∀ a : Fin N →₀ ℕ, a.degree = n →
        MvPowerSeries.coeff a E = MvPowerSeries.coeff a (C * D) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g C D E hf hg hC hD hE a han
    classical
    by_cases ha : a = 0
    · subst a
      calc
        _ = f 0 * g 0 := canonical_value (hf.mul hg) hE
        _ = MvPowerSeries.coeff 0 C * MvPowerSeries.coeff 0 D := by
          rw [canonical_value hf hC, canonical_value hg hD]
        _ = _ := by
          change MvPowerSeries.constantCoeff C * MvPowerSeries.constantCoeff D =
            MvPowerSeries.constantCoeff (C * D)
          exact (map_mul MvPowerSeries.constantCoeff C D).symm
    · obtain ⟨i, hi : a i ≠ 0⟩ := Finsupp.ne_iff.mp ha
      have hle : Finsupp.single i 1 ≤ a := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa using Nat.one_le_iff_ne_zero.mpr hi
        · simp only [Finsupp.single_eq_of_ne hj, zero_le]
      let b := a - Finsupp.single i 1
      have hba : b + Finsupp.single i 1 = a := tsub_add_cancel_of_le hle
      have hbdeg : b.degree < n := by
        rw [← han, ← hba]
        simp only [map_add, Finsupp.degree_single]
        exact Nat.lt_succ_self _
      let df := fun x => fderiv ℂ f x (basis i)
      let dg := fun x => fderiv ℂ g x (basis i)
      have hdf : AnalyticAt ℂ df 0 := direction_analytic hf i
      have hdg : AnalyticAt ℂ dg 0 := direction_analytic hg i
      have hdfC : IsCanonicalTaylor df (MvPowerSeries.pderiv i C) :=
        derivative_canonical hf i hC
      have hdgD : IsCanonicalTaylor dg (MvPowerSeries.pderiv i D) :=
        derivative_canonical hg i hD
      obtain ⟨P, hP⟩ := exists_canonical (df * g) (hdf.mul hg)
      obtain ⟨Q, hQ⟩ := exists_canonical (f * dg) (hf.mul hdg)
      have hPQ : IsCanonicalTaylor (df * g + f * dg) (P + Q) :=
        canonical_add (hdf.mul hg) (hf.mul hdg) hP hQ
      have hdp : IsCanonicalTaylor (fun x => fderiv ℂ (f * g) x (basis i))
          (MvPowerSeries.pderiv i E) := derivative_canonical (hf.mul hg) i hE
      have hEq : MvPowerSeries.pderiv i E = P + Q :=
        canonical_congr (direction_analytic (hf.mul hg) i) (leibniz_germ hf hg i) hdp hPQ
      have hPcoeff := ih b.degree hbdeg df g (MvPowerSeries.pderiv i C) D P
        hdf hg hdfC hD hP b rfl
      have hQcoeff := ih b.degree hbdeg f dg C (MvPowerSeries.pderiv i D) Q
        hf hdg hC hdgD hQ b rfl
      have he := congrArg (fun S : MvPowerSeries (Fin N) ℂ => MvPowerSeries.coeff b S) hEq
      rw [map_add, hPcoeff, hQcoeff] at he
      have hformal : MvPowerSeries.pderiv i (C * D) =
          MvPowerSeries.pderiv i C * D + C * MvPowerSeries.pderiv i D := by
        simpa only [smul_eq_mul, mul_comm, add_comm] using (MvPowerSeries.pderiv i).leibniz C D
      have ht := congrArg (fun S : MvPowerSeries (Fin N) ℂ => MvPowerSeries.coeff b S) hformal
      rw [map_add] at ht
      have heq : MvPowerSeries.coeff b (MvPowerSeries.pderiv i E) =
          MvPowerSeries.coeff b (MvPowerSeries.pderiv i (C * D)) := he.trans ht.symm
      rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hba] at heq
      have hne : (b i + 1 : ℂ) ≠ 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (b i)) : ((b i + 1 : Nat) : ℂ) ≠ 0)
      exact mul_right_cancel₀ hne heq

/-- Actual function multiplication gives the finite antidiagonal Cauchy
convolution for every choice of canonical representatives. -/
theorem canonical_function_product {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D E : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D)
    (hE : IsCanonicalTaylor (f * g) E) (a : Fin N →₀ ℕ) :
    MvPowerSeries.coeff a E =
      ∑ z ∈ Finset.antidiagonal a,
        MvPowerSeries.coeff z.1 C * MvPowerSeries.coeff z.2 D := by
  classical
  rw [canonical_mul_degree a.degree f g C D E hf hg hC hD hE a rfl,
    MvPowerSeries.coeff_mul]

/-- Canonical data exist simultaneously for the given two germs, their actual
product, and every actual coordinate derivative of the first germ, and satisfy
the derivative and Cauchy coefficient formulae above. -/
theorem exists_canonical_calculus (N : Nat) (f g : (Fin N → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ C D E : MvPowerSeries (Fin N) ℂ,
      ∃ H : Fin N → MvPowerSeries (Fin N) ℂ,
        IsCanonicalTaylor f C ∧ IsCanonicalTaylor g D ∧ IsCanonicalTaylor (f * g) E ∧
        (∀ i, IsCanonicalTaylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) (H i)) ∧
        (∀ i a, MvPowerSeries.coeff a (H i) = (a i + 1 : ℂ) *
          MvPowerSeries.coeff (a + Finsupp.single i 1) C) ∧
        (∀ a, MvPowerSeries.coeff a E =
          ∑ z ∈ Finset.antidiagonal a,
            MvPowerSeries.coeff z.1 C * MvPowerSeries.coeff z.2 D) := by
  classical
  obtain ⟨C, hC⟩ := exists_canonical f hf
  obtain ⟨D, hD⟩ := exists_canonical g hg
  obtain ⟨E, hE⟩ := exists_canonical (f * g) (hf.mul hg)
  have hH : ∀ i : Fin N, ∃ S, IsCanonicalTaylor (fun x => fderiv ℂ f x (basis i)) S :=
    fun i => exists_canonical _ (direction_analytic hf i)
  choose H hH using hH
  exact ⟨C, D, E, H, hC, hD, hE, hH,
    fun i a => canonical_coordinate_derivative hf i hC (hH i) a,
    fun a => canonical_function_product hf hg hC hD hE a⟩

/-- The constant canonical coefficient is the value of the actual function. -/
theorem canonical_zero_coefficient {N : Nat} {f : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) : MvPowerSeries.coeff 0 C = f 0 :=
  canonical_value hf hC

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorCalculus

/-!
# A common geometric bound for actual Taylor calculus data

The finite family consists of `f`, `g`, their actual product, and every
actual coordinate derivative of `f`.  The geometric Taylor existence
theorem is applied once to this entire family.  Its selected coefficients
then satisfy the coordinate derivative and finite Cauchy product formulae.

The norm is the original finite Pi norm.  The constants are chosen anew
for the whole family; no previous numerical bound for `f` is retained.
The calculus namespace imported from `FiniteCoordinateTaylor` is a
dependency of this statement.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorCalculusCommonBounds

open scoped BigOperators Topology

open FiniteCoordinateTaylorCalculus

/-- Indices `0`, `1`, `2` are `f`, `g`, and their actual product.
The index `i.succ.succ.succ` is the actual `i`-th coordinate derivative of `f`.
This indexes functions and does not change their original Pi norm. -/
def calculusFamily {N : Nat} (f g : (Fin N → ℂ) → ℂ) :
    Fin (N + 3) → (Fin N → ℂ) → ℂ :=
  Fin.cons f (Fin.cons g (Fin.cons (f * g)
    (fun i x => fderiv ℂ f x (Pi.single i (1 : ℂ)))))

private theorem family_zero {N : Nat} (f g : (Fin N → ℂ) → ℂ) :
    calculusFamily f g (0 : Fin (N + 3)) = f := rfl

private theorem family_one {N : Nat} (f g : (Fin N → ℂ) → ℂ) :
    calculusFamily f g (1 : Fin (N + 3)) = g := rfl

private theorem family_two {N : Nat} (f g : (Fin N → ℂ) → ℂ) :
    calculusFamily f g (2 : Fin (N + 3)) = f * g := rfl

private theorem family_derivative {N : Nat} (f g : (Fin N → ℂ) → ℂ) (i : Fin N) :
    calculusFamily f g i.succ.succ.succ =
      (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) := by
  simp only [calculusFamily, Fin.cons_succ]

private theorem coordinate_derivative_analytic {N : Nat} {f : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (i : Fin N) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) 0 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := hp
  refine ⟨(ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).compFormalMultilinearSeries
    p.derivSeries, r, ?_⟩
  exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall
    hr.fderiv

private theorem family_analytic {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∀ j : Fin (N + 3), AnalyticAt ℂ (calculusFamily f g j) 0 := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [calculusFamily, Fin.cons_zero] using hf
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [calculusFamily, Fin.cons_succ, Fin.cons_zero] using hg
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [calculusFamily, Fin.cons_succ, Fin.cons_zero] using hf.mul hg
      · simpa only [calculusFamily, Fin.cons_succ] using coordinate_derivative_analytic hf j

/-- One actual positive geometric bound and one original-sup-norm ball serve
the whole finite calculus family.  The derivative and product identities
hold for the same coefficients selected by that common-bound construction. -/
theorem exists_common_bounded_calculus (N : Nat) (f g : (Fin N → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∃ C : Fin (N + 3) → MvPowerSeries (Fin N) ℂ,
        (∀ j a, ‖MvPowerSeries.coeff a (C j)‖ ≤
          M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) ∧
        (∀ j, IsCanonicalTaylor (calculusFamily f g j) (C j)) ∧
        (∀ j (x : Fin N → ℂ), (∑ i : Fin N, ‖x i‖) < R →
          Summable (fun a : Fin N →₀ ℕ =>
            ‖MvPowerSeries.coeff a (C j) * a.prod (fun i k => x i ^ k)‖) ∧
          HasSum (fun a : Fin N →₀ ℕ =>
            MvPowerSeries.coeff a (C j) * a.prod (fun i k => x i ^ k))
              (calculusFamily f g j x)) ∧
        (∀ x : Fin N → ℂ, ‖x‖ < R / ((N : ℝ) + 1) →
          (∑ i : Fin N, ‖x i‖) < R) ∧
        (∀ j (x : Fin N → ℂ), ‖x‖ < R / ((N : ℝ) + 1) →
          Summable (fun a : Fin N →₀ ℕ =>
            ‖MvPowerSeries.coeff a (C j) * a.prod (fun i k => x i ^ k)‖) ∧
          HasSum (fun a : Fin N →₀ ℕ =>
            MvPowerSeries.coeff a (C j) * a.prod (fun i k => x i ^ k))
              (calculusFamily f g j x)) ∧
        (∀ (i : Fin N) (a : Fin N →₀ ℕ),
          MvPowerSeries.coeff a (C i.succ.succ.succ) = (a i + 1 : ℂ) *
            MvPowerSeries.coeff (a + Finsupp.single i 1) (C 0)) ∧
        (∀ a : Fin N →₀ ℕ, MvPowerSeries.coeff a (C 2) =
          ∑ z ∈ Finset.antidiagonal a,
            MvPowerSeries.coeff z.1 (C 0) * MvPowerSeries.coeff z.2 (C 1)) := by
  obtain ⟨M, R, hM, hR, C, hbound, hvalues, hcanonical, hball⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N (N + 3)
      (calculusFamily f g) (family_analytic hf hg)
  have hC : ∀ j, IsCanonicalTaylor (calculusFamily f g j) (C j) := by
    intro j p hp a
    exact hcanonical j p hp a
  have hC0 : IsCanonicalTaylor f (C 0) := by
    simpa only [family_zero] using hC (0 : Fin (N + 3))
  have hC1 : IsCanonicalTaylor g (C 1) := by
    simpa only [family_one] using hC (1 : Fin (N + 3))
  have hC2 : IsCanonicalTaylor (f * g) (C 2) := by
    simpa only [family_two] using hC (2 : Fin (N + 3))
  refine ⟨M, R, hM, hR, C, hbound, hC, hvalues, hball, ?_, ?_, ?_⟩
  · intro j x hx
    exact hvalues j x (hball x hx)
  · intro i a
    have hCi : IsCanonicalTaylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (C i.succ.succ.succ) := by
      simpa only [family_derivative] using hC i.succ.succ.succ
    exact canonical_coordinate_derivative hf i hC0 hCi a
  · intro a
    exact canonical_function_product hf hg hC0 hC1 hC2 a

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorCalculusCommonBounds

/-! Reconstruction of an actual analytic germ from literal geometric coefficient bounds. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor.CKGeometricSeriesReconstruction

open scoped BigOperators Topology ENNReal NNReal
open FiniteCoordinateTaylorCalculus

private def wordMap {N n : Nat} (w : Fin n → Fin N) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin N → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (w j))

private theorem wordMap_apply {N n : Nat} (w : Fin n → Fin N)
    (v : Fin n → Fin N → ℂ) : wordMap w v = ∏ j : Fin n, v j (w j) := by
  simp only [wordMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]

private theorem wordMap_norm_le {N n : Nat} (w : Fin n → Fin N) :
    ‖wordMap w‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [wordMap_apply, one_mul, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  exact norm_le_pi_norm (v j) (w j)

private def wordCoefficient {N n : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (w : Fin n → Fin N) : ℂ :=
  MvPowerSeries.coeff (histogram w) C / ((histogram w).multinomial : ℂ)

private def reconstructionSeries {N : Nat} (C : MvPowerSeries (Fin N) ℂ) :
    FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ :=
  fun n => ∑ w : Fin n → Fin N, wordCoefficient C w • wordMap w

private theorem multinomial_pos {N : Nat} (a : Fin N →₀ ℕ) : 0 < a.multinomial := by
  rw [Finsupp.multinomial_eq]
  exact Nat.multinomial_pos _ _

private theorem wordMap_basis {N n : Nat} (w u : Fin n → Fin N) :
    wordMap w (basisWord u) = if w = u then (1 : ℂ) else 0 := by
  classical
  by_cases h : w = u
  · subst w
    simp [wordMap_apply, basisWord]
  · rw [wordMap_apply, ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [basisWord, hj]

private theorem reconstructionSeries_basis {N n : Nat}
    (C : MvPowerSeries (Fin N) ℂ) (u : Fin n → Fin N) :
    reconstructionSeries C n (basisWord u) = wordCoefficient C u := by
  classical
  simp only [reconstructionSeries, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, wordMap_basis]
  simp

private theorem histogram_count_complex {N : Nat} (a : Fin N →₀ ℕ) :
    (∑ w : Fin (degree a) → Fin N,
      if histogram w = a then (1 : ℂ) else 0) = (a.multinomial : ℂ) := by
  classical
  have h := congrArg (fun Q : MvPolynomial (Fin N) ℂ => Q.coeff a)
    (unit_word_polynomial (N := N) (R := ℂ) (degree a))
  rw [wordPolynomial_coeff, MvPolynomial.coeff_sum_X_pow_of_fintype] at h
  simpa only [ite_eq_left (show a.sum (fun _ k => k) = degree a from rfl)] using h

private theorem reconstruction_grouped {N : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (a : Fin N →₀ ℕ) : grouped (reconstructionSeries C) a = MvPowerSeries.coeff a C := by
  classical
  have hm : (a.multinomial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (multinomial_pos a))
  rw [grouped, diagonalPolynomial, wordPolynomial_coeff]
  simp_rw [reconstructionSeries_basis]
  calc
    (∑ w : Fin (degree a) → Fin N,
      if histogram w = a then wordCoefficient C w else 0) =
      (MvPowerSeries.coeff a C / (a.multinomial : ℂ)) *
        (∑ w : Fin (degree a) → Fin N, if histogram w = a then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : histogram w = a
      · simp [wordCoefficient, hw]
      · simp [hw]
    _ = MvPowerSeries.coeff a C := by
      rw [histogram_count_complex]
      exact div_mul_cancel₀ _ hm

private theorem wordCoefficient_norm_le {N n : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (M R : ℝ) (_hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (w : Fin n → Fin N) : ‖wordCoefficient C w‖ ≤ M / R ^ n := by
  have hp : (0 : ℝ) < ((histogram w).multinomial : ℝ) := by
    exact_mod_cast multinomial_pos (histogram w)
  have hb := hC (histogram w)
  change ‖MvPowerSeries.coeff (histogram w) C‖ ≤
    M * ((histogram w).multinomial : ℝ) / R ^ degree (histogram w) at hb
  rw [degree_histogram] at hb
  rw [wordCoefficient, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ M * ((histogram w).multinomial : ℝ) / R ^ n := hb
    _ = (M / R ^ n) * ((histogram w).multinomial : ℝ) := by ring

private theorem reconstructionSeries_norm_le {N : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (M R : ℝ) (hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) (n : Nat) :
    ‖reconstructionSeries C n‖ ≤ (M / R ^ n) * (N : ℝ) ^ n := by
  classical
  calc
    _ ≤ ∑ w : Fin n → Fin N, ‖wordCoefficient C w • wordMap w‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin n → Fin N, M / R ^ n := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul]
      calc
        _ ≤ ‖wordCoefficient C w‖ * 1 :=
          mul_le_mul_of_nonneg_left (wordMap_norm_le w) (norm_nonneg _)
        _ ≤ M / R ^ n := by
          simpa only [mul_one] using wordCoefficient_norm_le C M R hR hC w
    _ = (M / R ^ n) * (N : ℝ) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

private theorem radius_lower_bound {N : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (M R : ℝ) (hM : 0 < M) (hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) :
    ENNReal.ofReal (R / ((N : ℝ) + 1)) ≤ (reconstructionSeries C).radius := by
  let s : ℝ := R / ((N : ℝ) + 1)
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs : 0 < s := div_pos hR hNp
  let sn : ℝ≥0 := ⟨s, hs.le⟩
  have hratio0 : 0 ≤ (N : ℝ) * s / R := by positivity
  have hratio : (N : ℝ) * s / R ≤ 1 := by
    apply (div_le_one hR).mpr
    have hh : ((N : ℝ) + 1) * s = R := by
      dsimp only [s]
      field_simp [ne_of_gt hNp]
    calc
      _ ≤ ((N : ℝ) + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      _ = R := hh
  have hb (n : Nat) : ‖reconstructionSeries C n‖ * (sn : ℝ) ^ n ≤ M := by
    calc
      _ ≤ ((M / R ^ n) * (N : ℝ) ^ n) * s ^ n :=
        mul_le_mul_of_nonneg_right (reconstructionSeries_norm_le C M R hR hC n)
          (pow_nonneg hs.le n)
      _ = M * ((N : ℝ) * s / R) ^ n := by
        simp only [mul_pow, div_pow]
        ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio) hM.le
      _ = M := mul_one M
  have hh := (reconstructionSeries C).le_radius_of_bound M hb
  change ENNReal.ofReal s ≤ (reconstructionSeries C).radius
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  exact hh

private theorem reconstruction_canonical {N : Nat} (C : MvPowerSeries (Fin N) ℂ)
    {f : (Fin N → ℂ) → ℂ}
    (hp : HasFPowerSeriesAt f (reconstructionSeries C) 0) : IsCanonicalTaylor f C := by
  intro q hq a
  calc
    _ = grouped (reconstructionSeries C) a := (reconstruction_grouped C a).symm
    _ = _ := by
      change (diagonalPolynomial (reconstructionSeries C) (degree a)).coeff a = _
      rw [polynomial_independent hp hq]
      exact wordPolynomial_coeff (degree a) (fun w => q (degree a) (basisWord w)) a

private theorem word_norm_sum_bound {N : Nat} (C : MvPowerSeries (Fin N) ℂ)
    (M R : ℝ) (hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (n : Nat) (x : Fin N → ℂ) :
    (∑ w : Fin n → Fin N,
      ‖reconstructionSeries C n (basisWord w) * (∏ j : Fin n, x (w j))‖) ≤
      (M / R ^ n) * (∑ i : Fin N, ‖x i‖) ^ n := by
  have hp : (∑ i : Fin N, ‖x i‖) ^ n =
      ∑ w : Fin n → Fin N, ∏ j : Fin n, ‖x (w j)‖ := by
    simpa only [Finset.prod_const, Finset.card_fin] using
      Fintype.prod_sum (fun (_ : Fin n) (i : Fin N) => ‖x i‖)
  rw [hp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [reconstructionSeries_basis, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right (wordCoefficient_norm_le C M R hR hC w)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

private theorem reconstruction_word_norm_summable {N : Nat}
    (C : MvPowerSeries (Fin N) ℂ) (M R : ℝ) (_hM : 0 < M) (hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (x : Fin N → ℂ) (hx : (∑ i : Fin N, ‖x i‖) < R) :
    Summable (fun n : Nat => ∑ w : Fin n → Fin N,
      ‖reconstructionSeries C n (basisWord w) * (∏ j : Fin n, x (w j))‖) := by
  let t : ℝ := (∑ i : Fin N, ‖x i‖) / R
  have ht0 : 0 ≤ t := div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hR.le
  have ht1 : t < 1 := (div_lt_one hR).mpr hx
  have hg : Summable (fun n : Nat => M * t ^ n) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left M
  apply Summable.of_nonneg_of_le (fun n =>
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)) _ hg
  intro n
  calc
    _ ≤ (M / R ^ n) * (∑ i : Fin N, ‖x i‖) ^ n := word_norm_sum_bound C M R hR hC n x
    _ = M * t ^ n := by
      dsimp only [t]
      rw [div_pow]
      ring

/-- Literal geometric coefficient control reconstructs an actual analytic germ
in the ORIGINAL finite Pi norm, including dimension zero. The FMS is constructed
from averaged coordinate-product maps; it is not a supplied witness. -/
theorem exists_analytic_of_geometric_coefficients (N : Nat)
    (C : MvPowerSeries (Fin N) ℂ) (M R : ℝ) (hM : 0 < M) (hR : 0 < R)
    (hC : ∀ a : Fin N →₀ ℕ, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) :
    0 < R / ((N : ℝ) + 1) ∧
      ∃ (f : (Fin N → ℂ) → ℂ)
        (p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ),
        HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal (R / ((N : ℝ) + 1))) ∧
        HasFPowerSeriesAt f p 0 ∧
        AnalyticOnNhd ℂ f (Metric.ball 0 (R / ((N : ℝ) + 1))) ∧
        IsCanonicalTaylor f C ∧
        (∀ n, ‖p n‖ ≤ (M / R ^ n) * (N : ℝ) ^ n) ∧
        (∀ x : Fin N → ℂ, ‖x‖ < R / ((N : ℝ) + 1) →
          Summable (fun a : Fin N →₀ ℕ =>
            ‖MvPowerSeries.coeff a C * a.prod (fun i k => x i ^ k)‖) ∧
          HasSum (fun a : Fin N →₀ ℕ =>
            MvPowerSeries.coeff a C * a.prod (fun i k => x i ^ k)) (f x)) := by
  let r : ℝ := R / ((N : ℝ) + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  let p := reconstructionSeries C
  let f : (Fin N → ℂ) → ℂ := p.sum
  have hrad : ENNReal.ofReal r ≤ p.radius := radius_lower_bound C M R hM hR hC
  have hrpos : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hpfull : HasFPowerSeriesOnBall f p 0 p.radius :=
    p.hasFPowerSeriesOnBall (hrpos.trans_le hrad)
  have hp : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal r) := hpfull.mono hrpos hrad
  have hmem (x : Fin N → ℂ) (hx : ‖x‖ < r) :
      x ∈ Metric.eball (0 : Fin N → ℂ) (ENNReal.ofReal r) := by
    rw [mem_eball_zero_iff]
    have hh : ENNReal.ofReal (‖x‖₊ : ℝ) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr hx
    rw [ENNReal.ofReal_coe_nnreal] at hh
    exact hh
  refine ⟨hr, f, p, hp, hp.hasFPowerSeriesAt, ?_,
    reconstruction_canonical C hp.hasFPowerSeriesAt,
    reconstructionSeries_norm_le C M R hR hC, ?_⟩
  · intro x hx
    apply hp.analyticAt_of_mem
    apply hmem
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  · intro x hx
    have hxmem := hmem x hx
    have hnorm := reconstruction_word_norm_summable C M R hM hR hC x
      (sup_ball_inside_l1 R x hx)
    have hactual : HasSum (fun n : Nat => ∑ w : Fin n → Fin N,
        p n (basisWord w) * (∏ j : Fin n, x (w j))) (f x) := by
      have hh := hp.hasSum hxmem
      have hd : (fun n : Nat => p n (fun _ => x)) =
          (fun n : Nat => ∑ w : Fin n → Fin N,
            p n (basisWord w) * (∏ j : Fin n, x (w j))) := by
        funext n
        exact diagonal_expansion p n x
      simpa only [zero_add, hd] using hh
    have hsum := regroup_word_series p x (f x) hnorm hactual
    simpa only [p, reconstruction_grouped, monomialValue] using hsum

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor.CKGeometricSeriesReconstruction

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor.FiniteCoordinateTaylorComposition

open scoped BigOperators Topology
open FiniteCoordinateTaylorCalculus

private def mapPolynomial {M n : Nat}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin M → ℂ) ℂ) :
    MvPolynomial (Fin M) ℂ :=
  wordPolynomial n (fun w => T (basisWord w))

private theorem eval_mapPolynomial {M n : Nat}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin M → ℂ) ℂ)
    (x : Fin M → ℂ) :
    MvPolynomial.eval x (mapPolynomial T) = T (fun _ => x) := by
  let r : FormalMultilinearSeries ℂ (Fin M → ℂ) ℂ :=
    Function.update 0 n T
  have h := eval_diagonalPolynomial r n x
  simpa only [diagonalPolynomial, r, Function.update_self, mapPolynomial] using h

private theorem mapPolynomial_sum {M n : Nat} {ι : Type*} (s : Finset ι)
    (T : ι → ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin M → ℂ) ℂ) :
    mapPolynomial (∑ i ∈ s, T i) = ∑ i ∈ s, mapPolynomial (T i) := by
  apply MvPolynomial.funext
  intro x
  simp only [eval_mapPolynomial, map_sum, _root_.sum_apply]

private theorem mapPolynomial_coeff_off {M n : Nat}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin M → ℂ) ℂ)
    (a : Fin M →₀ ℕ) (ha : a.degree ≠ n) : (mapPolynomial T).coeff a = 0 := by
  classical
  rw [mapPolynomial, wordPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro w _
  have hw : histogram w ≠ a := by
    intro he
    apply ha
    change degree a = n
    rw [← he]
    exact degree_histogram w
  simp only [ite_eq_right hw]

private def componentSeries {M N : Nat}
    (q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ)) (j : Fin N) :
    FormalMultilinearSeries ℂ (Fin M → ℂ) ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) j).compFormalMultilinearSeries q

private def outerPartialPolynomial {N : Nat}
    (p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ) (k : Nat) :
    MvPolynomial (Fin N) ℂ :=
  ∑ n ∈ Finset.range k, diagonalPolynomial p n

private def innerPartialPolynomial {M N : Nat}
    (q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ))
    (k : Nat) (j : Fin N) : MvPolynomial (Fin M) ℂ :=
  ∑ n ∈ Finset.Ico 1 k, diagonalPolynomial (componentSeries q j) n

/-- Purely finite polynomial equality, before selecting any homogeneous degree.
The inner constant term is intentionally ignored, exactly as in FMS.comp. -/
private theorem partial_polynomial_composition {M N : Nat}
    (p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ)
    (q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ)) (k l : Nat) :
    MvPolynomial.bind₁ (innerPartialPolynomial q l) (outerPartialPolynomial p k) =
      ∑ t ∈ FormalMultilinearSeries.compPartialSumTarget 0 k l,
        mapPolynomial (p.compAlongComposition q t.2) := by
  apply MvPolynomial.funext
  intro x
  have hb := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) x
    (innerPartialPolynomial q l) (outerPartialPolynomial p k)
  change MvPolynomial.eval x
      (MvPolynomial.bind₁ (innerPartialPolynomial q l) (outerPartialPolynomial p k)) =
    MvPolynomial.eval (fun j => MvPolynomial.eval x (innerPartialPolynomial q l j))
      (outerPartialPolynomial p k) at hb
  have hx : (fun j => MvPolynomial.eval x (innerPartialPolynomial q l j)) =
      ∑ n ∈ Finset.Ico 1 l, q n (fun _ => x) := by
    funext j
    simp only [innerPartialPolynomial, map_sum, eval_diagonalPolynomial,
      componentSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply',
      ContinuousLinearMap.proj_apply, Finset.sum_apply]
  rw [hb, hx]
  simp only [outerPartialPolynomial, map_sum, eval_diagonalPolynomial,
    eval_mapPolynomial]
  exact p.comp_partialSum q k l x

/-- Central finite kernel: only degree(a) contributes, and every composition
of that degree lies in the finite partial-sum target with cutoff degree(a)+1. -/
private theorem diagonal_composition_coefficient {M N : Nat}
    (p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ)
    (q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ))
    (a : Fin M →₀ ℕ) :
    (diagonalPolynomial (p.comp q) a.degree).coeff a =
      (MvPolynomial.bind₁ (innerPartialPolynomial q (a.degree + 1))
        (outerPartialPolynomial p (a.degree + 1))).coeff a := by
  classical
  let n := a.degree
  let T := FormalMultilinearSeries.compPartialSumTarget 0 (n + 1) (n + 1)
  let e : Composition n ↪ (Σ k, Composition k) := ⟨Sigma.mk n, sigma_mk_injective⟩
  let U := Finset.univ.map e
  let weight : (Σ k, Composition k) → ℂ :=
    fun t => (mapPolynomial (p.compAlongComposition q t.2)).coeff a
  have hsub : U ⊆ T := by
    intro t ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp ht
    change (⟨n, c⟩ : Σ k, Composition k) ∈
      FormalMultilinearSeries.compPartialSumTarget 0 (n + 1) (n + 1)
    rw [FormalMultilinearSeries.mem_compPartialSumTarget_iff]
    exact ⟨Nat.zero_le _, Nat.lt_succ_of_le c.length_le,
      fun j => Nat.lt_succ_of_le (c.blocksFun_le j)⟩
  have hzero (t : Σ k, Composition k) (_ht : t ∈ T) (htu : t ∉ U) :
      weight t = 0 := by
    obtain ⟨k, c⟩ := t
    have hkn : k ≠ n := by
      intro he
      subst k
      apply htu
      exact Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩
    exact mapPolynomial_coeff_off (p.compAlongComposition q c) a (Ne.symm hkn)
  have hsum : (∑ t ∈ T, weight t) =
      ∑ c : Composition n, weight ⟨n, c⟩ := by
    calc
      _ = ∑ t ∈ U, weight t := (Finset.sum_subset hsub hzero).symm
      _ = _ := by rw [Finset.sum_map]; rfl
  have he := congrArg (fun P : MvPolynomial (Fin M) ℂ => P.coeff a)
    (partial_polynomial_composition p q (n + 1) (n + 1))
  rw [MvPolynomial.coeff_sum] at he
  change (MvPolynomial.bind₁ (innerPartialPolynomial q (n + 1))
      (outerPartialPolynomial p (n + 1))).coeff a = ∑ t ∈ T, weight t at he
  rw [hsum] at he
  have hd : diagonalPolynomial (p.comp q) n =
      ∑ c : Composition n, mapPolynomial (p.compAlongComposition q c) := by
    change mapPolynomial ((p.comp q) n) = _
    rw [FormalMultilinearSeries.comp, mapPolynomial_sum]
  rw [hd, MvPolynomial.coeff_sum]
  exact he.symm

private theorem canonical_partial_polynomial {N : Nat}
    {f : (Fin N → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ}
    {C : MvPowerSeries (Fin N) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hC : IsCanonicalTaylor f C) (k : Nat) :
    C.truncTotal k = outerPartialPolynomial p k := by
  classical
  have hcoeff (a : Fin N →₀ ℕ) :
      MvPowerSeries.coeff a C = (diagonalPolynomial p a.degree).coeff a := by
    rw [diagonalPolynomial, wordPolynomial_coeff]
    exact hC p hp a
  apply MvPolynomial.ext
  intro a
  rw [outerPartialPolynomial, MvPolynomial.coeff_sum]
  by_cases ha : a.degree < k
  · rw [MvPowerSeries.coeff_truncTotal C ha, hcoeff]
    symm
    apply Finset.sum_eq_single a.degree
    · intro j _ hja
      exact mapPolynomial_coeff_off (p j) a (Ne.symm hja)
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr ha))
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero C (Nat.le_of_not_gt ha)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply mapPolynomial_coeff_off (p j) a
    intro he
    exact ha (he.symm ▸ Finset.mem_range.mp hj)

private theorem component_hasFPowerSeries {M N : Nat}
    {g : (Fin M → ℂ) → (Fin N → ℂ)}
    {q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ)}
    (hq : HasFPowerSeriesAt g q 0) (j : Fin N) :
    HasFPowerSeriesAt (fun x => g x j) (componentSeries q j) 0 := by
  obtain ⟨r, hr⟩ := hq
  refine ⟨r, ?_⟩
  simpa only [componentSeries, Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℂ) j).comp_hasFPowerSeriesOnBall hr

private theorem innerPartial_eq_outerPartial {M N : Nat}
    (q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ))
    (k : Nat) (j : Fin N) (hz : componentSeries q j 0 = 0) :
    innerPartialPolynomial q k j = outerPartialPolynomial (componentSeries q j) k := by
  classical
  have hsub : Finset.Ico 1 k ⊆ Finset.range k := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  apply Finset.sum_subset hsub
  intro n hn hnot
  have hn0 : n = 0 := by
    by_contra hne
    exact hnot (Finset.mem_Ico.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hne, Finset.mem_range.mp hn⟩)
  subst n
  simp [diagonalPolynomial, wordPolynomial, hz]

private theorem coe_bind_polynomials {M N : Nat}
    (Q : Fin N → MvPolynomial (Fin M) ℂ) (P : MvPolynomial (Fin N) ℂ) :
    ((MvPolynomial.bind₁ Q P : MvPolynomial (Fin M) ℂ) : MvPowerSeries (Fin M) ℂ) =
      MvPowerSeries.subst (R := ℂ) (fun j => (Q j : MvPowerSeries (Fin M) ℂ))
        (P : MvPowerSeries (Fin N) ℂ) := by
  let J : MvPolynomial (Fin M) ℂ →+* MvPowerSeries (Fin M) ℂ :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hc : J.comp MvPolynomial.C = MvPowerSeries.C := by
    apply RingHom.ext
    intro z
    exact MvPolynomial.coe_C z
  have h := MvPolynomial.hom_bind₁ J Q P
  rw [hc] at h
  rw [MvPowerSeries.subst_coe]
  change J (MvPolynomial.bind₁ Q P) =
    MvPolynomial.eval₂Hom MvPowerSeries.C (fun j => J (Q j)) P
  exact h

private theorem canonical_substitution_coefficient {M N : Nat}
    {f : (Fin N → ℂ) → ℂ} {g : (Fin M → ℂ) → (Fin N → ℂ)}
    {p : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ}
    {q : FormalMultilinearSeries ℂ (Fin M → ℂ) (Fin N → ℂ)}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0) (hg0 : g 0 = 0)
    {CF : MvPowerSeries (Fin N) ℂ} {CG : Fin N → MvPowerSeries (Fin M) ℂ}
    (hCF : IsCanonicalTaylor f CF) (hCG : ∀ j, IsCanonicalTaylor (fun x => g x j) (CG j))
    (a : Fin M →₀ ℕ) :
    MvPowerSeries.coeff a (MvPowerSeries.subst (R := ℂ) CG CF) =
      (diagonalPolynomial (p.comp q) a.degree).coeff a := by
  have hzero (j : Fin N) : (CG j).constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      canonical_zero_coefficient (component_hasFPowerSeries hq j).analyticAt (hCG j)]
    simpa only [Pi.zero_apply] using congrArg (fun y : Fin N → ℂ => y j) hg0
  have hqzero (j : Fin N) : componentSeries q j 0 = 0 := by
    ext v
    have h := (component_hasFPowerSeries hq j).coeff_zero v
    simpa only [hg0, Pi.zero_apply, zero_apply] using h
  let k := a.degree + 1
  have houter := canonical_partial_polynomial hp hCF k
  have hinner : (fun j => ((CG j).truncTotal k).toMvPowerSeries) =
      (fun j => (innerPartialPolynomial q k j : MvPowerSeries (Fin M) ℂ)) := by
    funext j
    have hj := (canonical_partial_polynomial (component_hasFPowerSeries hq j) (hCG j) k).trans
      (innerPartial_eq_outerPartial q k j (hqzero j)).symm
    exact congrArg (fun P : MvPolynomial (Fin M) ℂ => P.toMvPowerSeries) hj
  have ht := MvPowerSeries.truncTotal_subst (f := CF) (a := CG) (k := k) hzero
  have hc := congrArg (fun P : MvPolynomial (Fin M) ℂ => P.coeff a) ht
  have hak : a.degree < k := Nat.lt_succ_self _
  rw [MvPowerSeries.coeff_truncTotal _ hak,
    MvPowerSeries.coeff_truncTotal _ hak, houter, hinner] at hc
  calc
    _ = MvPowerSeries.coeff a
        (MvPowerSeries.subst (R := ℂ)
          (fun j => (innerPartialPolynomial q k j : MvPowerSeries (Fin M) ℂ))
          (outerPartialPolynomial p k : MvPowerSeries (Fin N) ℂ)) := hc
    _ = (MvPolynomial.bind₁ (innerPartialPolynomial q k)
        (outerPartialPolynomial p k)).coeff a := by
      rw [← coe_bind_polynomials, MvPolynomial.coeff_coe]
    _ = _ := (diagonal_composition_coefficient p q a).symm

/-- General actual composition, with ordinary formal substitution of the SAME
canonical scalar/component coefficients. HasSubst is derived from g(0)=0;
the composition FMS and its convergence come from the actual analytic germs.
The finite diagonal identity above is proved, not supplied as a witness. -/
theorem canonical_function_composition {M N : Nat}
    {f : (Fin N → ℂ) → ℂ} {g : (Fin M → ℂ) → (Fin N → ℂ)}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    {CF : MvPowerSeries (Fin N) ℂ} {CG : Fin N → MvPowerSeries (Fin M) ℂ}
    (hCF : IsCanonicalTaylor f CF) (hCG : ∀ j, IsCanonicalTaylor (fun x => g x j) (CG j)) :
    MvPowerSeries.HasSubst CG ∧
      IsCanonicalTaylor (fun x => f (g x)) (MvPowerSeries.subst (R := ℂ) CG CF) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have hzero (j : Fin N) : (CG j).constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      canonical_zero_coefficient (component_hasFPowerSeries hq j).analyticAt (hCG j)]
    simpa only [Pi.zero_apply] using congrArg (fun y : Fin N → ℂ => y j) hg0
  have ha : MvPowerSeries.HasSubst CG := MvPowerSeries.hasSubst_of_constantCoeff_zero hzero
  have hpf : HasFPowerSeriesAt f p (g 0) := by simpa only [hg0] using hp
  have hcomp : HasFPowerSeriesAt (fun x => f (g x)) (p.comp q) 0 := hpf.comp hq
  refine ⟨ha, ?_⟩
  intro r hr a
  calc
    _ = (diagonalPolynomial (p.comp q) a.degree).coeff a :=
      canonical_substitution_coefficient hp hq hg0 hCF hCG a
    _ = (diagonalPolynomial r a.degree).coeff a :=
      congrArg (fun P : MvPolynomial (Fin M) ℂ => P.coeff a)
        (polynomial_independent hcomp hr a.degree)
    _ = _ := wordPolynomial_coeff (degree a) (fun w => r (degree a) (basisWord w)) a

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylor.FiniteCoordinateTaylorComposition

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorGermExtensionality

open scoped BigOperators Topology
open Filter
open FiniteCoordinateTaylorCalculus

/-- Equality of canonical monomial series for two actual analytic germs
implies equality on some common neighborhood. The common evaluation ball
and actual HasSum facts are constructed from analyticity of the two germs;
neither convergence nor equality of raw multilinear witnesses is assumed. -/
theorem eventuallyEq_of_canonical_eq {N : Nat}
    {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f (0 : Fin N → ℂ))
    (hg : AnalyticAt ℂ g (0 : Fin N → ℂ))
    {CF CG : MvPowerSeries (Fin N) ℂ}
    (hCF : IsCanonicalTaylor f CF)
    (hCG : IsCanonicalTaylor g CG)
    (hcoeff : CF = CG) :
    f =ᶠ[𝓝 (0 : Fin N → ℂ)] g := by
  classical
  let family : Fin 2 → ((Fin N → ℂ) → ℂ) :=
    Fin.cases f (fun _ : Fin 1 => g)
  have hfamily : ∀ i, AnalyticAt ℂ (family i) (0 : Fin N → ℂ) := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact hf
    · exact hg
  obtain ⟨M, R, _hM, hR, D, _hbound, hvalues, hcanonical, hball⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 2 family hfamily
  obtain ⟨pf, hpf⟩ := hf
  obtain ⟨pg, hpg⟩ := hg
  have hD0 : D (0 : Fin 2) = CF := by
    apply MvPowerSeries.ext
    intro a
    exact (hcanonical (0 : Fin 2) pf hpf a).trans (hCF pf hpf a).symm
  have hD1 : D (1 : Fin 2) = CG := by
    apply MvPowerSeries.ext
    intro a
    exact (hcanonical (1 : Fin 2) pg hpg a).trans (hCG pg hpg a).symm
  have hden : 0 < (N : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
  have hr : 0 < R / ((N : ℝ) + 1) := div_pos hR hden
  filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℂ) hr] with x hx
  have hnorm : ‖x‖ < R / ((N : ℝ) + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hl1 : (∑ i : Fin N, ‖x i‖) < R := hball x hnorm
  have hsf : HasSum
      (fun a : Fin N →₀ Nat =>
        MvPowerSeries.coeff a (D (0 : Fin 2)) * a.prod (fun i k => x i ^ k))
      (f x) := (hvalues (0 : Fin 2) x hl1).2
  have hsg : HasSum
      (fun a : Fin N →₀ Nat =>
        MvPowerSeries.coeff a (D (1 : Fin 2)) * a.prod (fun i k => x i ^ k))
      (g x) := (hvalues (1 : Fin 2) x hl1).2
  rw [hD0] at hsf
  rw [hD1, ← hcoeff] at hsg
  exact hsf.unique hsg

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorGermExtensionality

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorAlgebra

open scoped BigOperators Topology
open FiniteCoordinateTaylorCalculus

private theorem choose_actual_canonical {N : Nat} (f : (Fin N → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    ∃ C : MvPowerSeries (Fin N) ℂ, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hC, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1
      (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun p hp a => hC 0 p hp a⟩

private theorem actual_zero_canonical {N : Nat} :
    IsCanonicalTaylor (fun _ : Fin N → ℂ => (0 : ℂ)) 0 := by
  classical
  obtain ⟨E, hE⟩ := choose_actual_canonical
    (fun _ : Fin N → ℂ => (0 : ℂ)) analyticAt_const
  have hzero : HasFPowerSeriesAt (fun _ : Fin N → ℂ => (0 : ℂ))
      (0 : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ) 0 := by
    simpa only [constFormalMultilinearSeries_zero] using
      (hasFPowerSeriesAt_const (𝕜 := ℂ) (E := Fin N → ℂ)
        (c := (0 : ℂ)) (e := (0 : Fin N → ℂ)))
  have hEq : E = 0 := by
    apply MvPowerSeries.ext
    intro a
    simpa using hE 0 hzero a
  simpa only [hEq] using hE

/-- The actual product has the product of the supplied canonical Taylor
series; a canonical product representative is constructed,not assumed. -/
theorem canonical_function_mul {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {CF CG : MvPowerSeries (Fin N) ℂ}
    (hCF : IsCanonicalTaylor f CF) (hCG : IsCanonicalTaylor g CG) :
    IsCanonicalTaylor (f * g) (CF * CG) := by
  classical
  obtain ⟨E, hE⟩ := choose_actual_canonical (f * g) (hf.mul hg)
  have hEq : E = CF * CG := by
    apply MvPowerSeries.ext
    intro a
    simpa only [MvPowerSeries.coeff_mul] using
      canonical_function_product hf hg hCF hCG hE a
  simpa only [hEq] using hE

/-- The actual sum has the sum of the supplied canonical Taylor series.
Only the actual addition of two convergent multilinear witnesses is used. -/
theorem canonical_function_add {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {CF CG : MvPowerSeries (Fin N) ℂ}
    (hCF : IsCanonicalTaylor f CF) (hCG : IsCanonicalTaylor g CG) :
    IsCanonicalTaylor (f + g) (CF + CG) := by
  classical
  obtain ⟨E, hE⟩ := choose_actual_canonical (f + g) (hf.add hg)
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have hEq : E = CF + CG := by
    apply MvPowerSeries.ext
    intro a
    rw [map_add, hE (p + q) (hp.add hq) a, hCF p hp a, hCG q hq a]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;>
      simp only [FormalMultilinearSeries.add_apply, _root_.add_apply, add_zero]
  simpa only [hEq] using hE

/-- Every actual finite sum has the finite sum of its canonical Taylor
series. The set may be empty,and no positivity of N or cardinality is used. -/
theorem canonical_function_finset_sum {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin N → ℂ) → ℂ)
    (C : ι → MvPowerSeries (Fin N) ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0)
    (hC : ∀ i ∈ s, IsCanonicalTaylor (f i) (C i)) :
    IsCanonicalTaylor (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  classical
  revert hf hC
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simpa only [Finset.sum_empty] using (actual_zero_canonical (N := N))
  | @insert i s hi ih =>
    intro hf hC
    have hfs : ∀ j ∈ s, AnalyticAt ℂ (f j) 0 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hCs : ∀ j ∈ s, IsCanonicalTaylor (f j) (C j) :=
      fun j hj => hC j (Finset.mem_insert_of_mem hj)
    have hsum : AnalyticAt ℂ (fun x => ∑ j ∈ s, f j x) 0 :=
      s.analyticAt_fun_sum hfs
    have hadd := canonical_function_add (hf i (Finset.mem_insert_self i s))
      hsum (hC i (Finset.mem_insert_self i s)) (ih hfs hCs)
    simpa only [Finset.sum_insert hi, Pi.add_def] using hadd

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorAlgebra

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorGermExtensionality

open scoped Topology
open Filter FiniteCoordinateTaylorCalculus

/-- Known equality of actual germs gives equality of their canonical
monomial series;the SAME actual witness is transported across the germ. -/
theorem canonical_eq_of_eventuallyEq {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hfg : f =ᶠ[𝓝 0] g)
    {CF CG : MvPowerSeries (Fin N) ℂ}
    (hCF : IsCanonicalTaylor f CF) (hCG : IsCanonicalTaylor g CG) : CF = CG := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [hCF p hp a, hCG p (hp.congr hfg) a]

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateTaylorGermExtensionality

