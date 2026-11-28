module

public import ProjectiveTwistorEinsteinGerms.Twistor.FiniteLaurentMiddle
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The original signed differential on actual finite holomorphic chart functions

The existing finite Stacks charts and middle complement are reused. The source
differential is south minus north. North and south evaluation use ordinary
nonnegative powers and are analytic even at their own chart zero. Only the
common-frame overlap identities require zeta nonzero.

This is a finite-support actual-function adapter. It does not construct
convergent infinite tails, the analytic quotient/direct limit, contour
coefficients, whole-line common domains, or Theorem 3.1.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SourceCechDifferential

open scoped BigOperators
open StacksS3a

abbrev Monomial := Fin 2 → ℤ
abbrev Laurent := Monomial →₀ ℂ
abbrev North (d : ℤ) := ↥(twistChart ℂ 1 d ({0} : Set (Fin 2)))
abbrev South (d : ℤ) := ↥(twistChart ℂ 1 d ({1} : Set (Fin 2)))

def sourceDifferential (d : ℤ) : North d × South d →ₗ[ℂ] Laurent :=
  -lineCechDiff ℂ d

theorem sourceDifferential_apply (d : ℤ) (a : North d) (b : South d) :
    sourceDifferential d (a, b) = b.val - a.val := by
  change -(lineCechDiff ℂ d (a, b)) = b.val - a.val
  rw [lineCechDiff_apply]
  abel

theorem range_sourceDifferential (d : ℤ) :
    LinearMap.range (sourceDifferential d) = LinearMap.range (lineCechDiff ℂ d) := by
  simp only [sourceDifferential, LinearMap.range_neg]

theorem source_middle_from_backend (d : ℤ) (f : Laurent)
    (hf : f ∈ twistChart ℂ 1 d (Set.univ : Set (Fin 2))) :
    ∃! b : ↥(lineNegativePart ℂ d),
      f - b.val ∈ LinearMap.range (sourceDifferential d) := by
  simpa only [range_sourceDifferential] using
    FiniteLaurentMiddle.exists_unique_middle ℂ d f hf

theorem north_support (d : ℤ) (a : North d) {e : Monomial}
    (he : e ∈ a.val.support) : e 0 + e 1 = d ∧ 0 ≤ e 1 :=
  mem_laurentMonomials_zero.mp ((mem_twistChart.mp a.property) he)

theorem south_support (d : ℤ) (b : South d) {e : Monomial}
    (he : e ∈ b.val.support) : e 0 + e 1 = d ∧ 0 ≤ e 0 :=
  mem_laurentMonomials_one.mp ((mem_twistChart.mp b.property) he)

def overlapEvalLinear (zeta : ℂ) : Laurent →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun e : Monomial => zeta ^ e 1)

def overlapEval (f : Laurent) (zeta : ℂ) : ℂ :=
  overlapEvalLinear zeta f

def northEval {d : ℤ} (a : North d) (zeta : ℂ) : ℂ :=
  ∑ e ∈ a.val.support, a.val e * zeta ^ (e 1).toNat

def southEval {d : ℤ} (b : South d) (xi : ℂ) : ℂ :=
  ∑ e ∈ b.val.support, b.val e * xi ^ (e 0).toNat

theorem overlapEval_sum (f : Laurent) (zeta : ℂ) :
    overlapEval f zeta = ∑ e ∈ f.support, f e * zeta ^ e 1 := by
  simp only [overlapEval, overlapEvalLinear, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul]

theorem overlapEval_sub (f g : Laurent) (zeta : ℂ) :
    overlapEval (f - g) zeta = overlapEval f zeta - overlapEval g zeta :=
  (overlapEvalLinear zeta).map_sub f g

theorem overlapEval_sourceDifferential (d : ℤ) (a : North d) (b : South d) (zeta : ℂ) :
    overlapEval (sourceDifferential d (a, b)) zeta =
      overlapEval b.val zeta - overlapEval a.val zeta := by
  rw [sourceDifferential_apply, overlapEval_sub]

theorem zpow_eq_pow_toNat (zeta : ℂ) (k : ℤ) (hk : 0 ≤ k) :
    zeta ^ k = zeta ^ k.toNat := by
  calc
    zeta ^ k = zeta ^ ((k.toNat : ℤ)) :=
      congrArg (fun n : ℤ => zeta ^ n) (Int.toNat_of_nonneg hk).symm
    _ = zeta ^ k.toNat := zpow_natCast zeta k.toNat

theorem overlapEval_north {d : ℤ} (a : North d) (zeta : ℂ) :
    overlapEval a.val zeta = northEval a zeta := by
  classical
  rw [overlapEval_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [zpow_eq_pow_toNat zeta (e 1) (north_support d a he).2]

theorem south_monomial_transition (d : ℤ) (e : Monomial)
    (hdegree : e 0 + e 1 = d) (he : 0 ≤ e 0)
    (zeta : ℂ) (hzeta : zeta ≠ 0) :
    zeta ^ d * (zeta⁻¹) ^ (e 0).toNat = zeta ^ e 1 := by
  calc
    zeta ^ d * (zeta⁻¹) ^ (e 0).toNat =
        zeta ^ d / zeta ^ e 0 := by
      rw [div_eq_mul_inv, inv_pow, zpow_eq_pow_toNat zeta (e 0) he]
    _ = zeta ^ (d - e 0) := (zpow_sub₀ hzeta d (e 0)).symm
    _ = zeta ^ e 1 := by congr 1; omega

theorem overlapEval_south {d : ℤ} (b : South d) (zeta : ℂ) (hzeta : zeta ≠ 0) :
    overlapEval b.val zeta = zeta ^ d * southEval b zeta⁻¹ := by
  classical
  rw [overlapEval_sum]
  unfold southEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hs := south_support d b he
  calc
    b.val e * zeta ^ e 1 =
        b.val e * (zeta ^ d * (zeta⁻¹) ^ (e 0).toNat) := by
      rw [south_monomial_transition d e hs.1 hs.2 zeta hzeta]
    _ = zeta ^ d * (b.val e * (zeta⁻¹) ^ (e 0).toNat) := by ac_rfl

theorem analyticAt_northEval {d : ℤ} (a : North d) (zeta : ℂ) :
    AnalyticAt ℂ (northEval a) zeta := by
  classical
  unfold northEval
  apply Finset.analyticAt_fun_sum
  intro e _
  exact analyticAt_const.fun_mul (analyticAt_id.pow _)

theorem analyticAt_southEval {d : ℤ} (b : South d) (xi : ℂ) :
    AnalyticAt ℂ (southEval b) xi := by
  classical
  unfold southEval
  apply Finset.analyticAt_fun_sum
  intro e _
  exact analyticAt_const.fun_mul (analyticAt_id.pow _)

theorem analyticAt_overlapEval (f : Laurent) (zeta : ℂ) (hzeta : zeta ≠ 0) :
    AnalyticAt ℂ (overlapEval f) zeta := by
  classical
  have he : overlapEval f = fun z : ℂ => ∑ e ∈ f.support, f e * z ^ e 1 :=
    funext (overlapEval_sum f)
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro e _
  exact analyticAt_const.fun_mul (analyticAt_id.zpow hzeta)

abbrev Fiber := Fin 2 → ℂ
abbrev FiberChart := Fiber × ℂ

def fiberMonomial (n : ℕ) (a : Fin (n + 1)) (w : Fiber) : ℂ :=
  w 0 ^ (n - a.val) * w 1 ^ a.val

def northTerm {d : ℤ} (n : ℕ) (a : Fin (n + 1)) (A : North d) (p : FiberChart) : ℂ :=
  fiberMonomial n a p.1 * northEval A p.2

def southTerm {d : ℤ} (n : ℕ) (a : Fin (n + 1)) (B : South d) (p : FiberChart) : ℂ :=
  fiberMonomial n a p.1 * southEval B p.2

def sourcePointDifference (m : ℤ) (A B : FiberChart → ℂ) (p : FiberChart) : ℂ :=
  p.2 ^ m * B ((fun i => p.1 i / p.2), p.2⁻¹) - A p

theorem analyticAt_fiber_coordinate (j : Fin 2) (p : FiberChart) :
    AnalyticAt ℂ (fun q : FiberChart => q.1 j) p :=
  (((ContinuousLinearMap.proj j : Fiber →L[ℂ] ℂ).analyticAt p.1).comp analyticAt_fst)

theorem analyticAt_northTerm {d : ℤ} (n : ℕ) (a : Fin (n + 1)) (A : North d)
    (p : FiberChart) : AnalyticAt ℂ (northTerm n a A) p := by
  unfold northTerm fiberMonomial
  exact (((analyticAt_fiber_coordinate 0 p).pow _).fun_mul
    ((analyticAt_fiber_coordinate 1 p).pow _)).fun_mul
      ((analyticAt_northEval A p.2).comp analyticAt_snd)

theorem analyticAt_southTerm {d : ℤ} (n : ℕ) (a : Fin (n + 1)) (B : South d)
    (p : FiberChart) : AnalyticAt ℂ (southTerm n a B) p := by
  unfold southTerm fiberMonomial
  exact (((analyticAt_fiber_coordinate 0 p).pow _).fun_mul
    ((analyticAt_fiber_coordinate 1 p).pow _)).fun_mul
      ((analyticAt_southEval B p.2).comp analyticAt_snd)

theorem fiberMonomial_div (n : ℕ) (a : Fin (n + 1)) (w : Fiber) (zeta : ℂ) :
    fiberMonomial n a (fun i => w i / zeta) =
      fiberMonomial n a w / zeta ^ n := by
  unfold fiberMonomial
  change (w 0 / zeta) ^ (n - a.val) * (w 1 / zeta) ^ a.val = _
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)]

theorem weighted_fiberMonomial (m : ℤ) (n : ℕ) (a : Fin (n + 1))
    (w : Fiber) (zeta : ℂ) (hzeta : zeta ≠ 0) :
    zeta ^ m * fiberMonomial n a (fun i => w i / zeta) =
      fiberMonomial n a w * zeta ^ (m - (n : ℤ)) := by
  rw [fiberMonomial_div, zpow_sub₀ hzeta, zpow_natCast]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem source_point_difference_eq (m : ℤ) (n : ℕ) (a : Fin (n + 1))
    (A : North (m - (n : ℤ))) (B : South (m - (n : ℤ)))
    (w : Fiber) (zeta : ℂ) (hzeta : zeta ≠ 0) :
    sourcePointDifference m (northTerm n a A) (southTerm n a B) (w, zeta) =
      fiberMonomial n a w *
        overlapEval (sourceDifferential (m - (n : ℤ)) (A, B)) zeta := by
  change zeta ^ m *
      (fiberMonomial n a (fun i => w i / zeta) * southEval B zeta⁻¹) -
      fiberMonomial n a w * northEval A zeta = _
  calc
    _ = (zeta ^ m * fiberMonomial n a (fun i => w i / zeta)) *
        southEval B zeta⁻¹ - fiberMonomial n a w * northEval A zeta := by
      rw [mul_assoc]
    _ = (fiberMonomial n a w * zeta ^ (m - (n : ℤ))) *
        southEval B zeta⁻¹ - fiberMonomial n a w * northEval A zeta := by
      rw [weighted_fiberMonomial m n a w zeta hzeta]
    _ = _ := by
      rw [overlapEval_sourceDifferential, overlapEval_south B zeta hzeta, overlapEval_north]
      simp only [mul_sub, mul_assoc]

end ProjectiveTwistorEinsteinGerms.SourceCechDifferential
