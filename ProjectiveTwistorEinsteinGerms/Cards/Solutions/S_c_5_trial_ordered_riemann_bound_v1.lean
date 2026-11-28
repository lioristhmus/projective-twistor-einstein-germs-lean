module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_ordered_riemann_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualMetricCovariantSlotCommutator ActualFullRiemannJets Metric
open scoped Nat

theorem S_c_5_trial_ordered_riemann_bound_v1.factorial (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h1 := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n ! : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h1
  exact h1

theorem S_c_5_trial_ordered_riemann_bound_v1.main (C_holo_fderiv_cauchy_bound : T_holo_fderiv_cauchy_bound) (C_4_coord_partial_fderiv : T_4_coord_partial_fderiv) (g : MetricField) (R M G : ℝ) (hr : 0 < R)
    (hm : 0 ≤ M) (hg : 0 ≤ G)
    (hol : ∀ x ∈ ball (0 : Point) R, ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (det : ∀ x ∈ ball (0 : Point) R, (g x).det ≠ 0)
    (base : ∀ x ∈ ball (0 : Point) R, ∀ v, ‖riemannJet g 0 x v‖ ≤ M)
    (conn : ∀ x ∈ ball (0 : Point) R, ∀ a b c, ‖connection g (ordinaryMetricInverse g) x a b c‖ ≤ G)
    (n : ℕ) (v : Slots n → Index) :
    ‖riemannJet g n 0 v‖ ≤ (n.factorial:ℝ)*(M*Real.exp 1)*(Real.exp 1*(R⁻¹+16*G))^n := by
  let N := (n:ℝ)+1
  let s := R/N
  let L := N*(R⁻¹+16*G)
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < s := div_pos hr hN
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have sn : s*N = R := by dsimp [s]; field_simp
  have cap (k : ℕ) (hk : k ≤ n) (x : Point) (hx : ‖x‖ < R - (k:ℝ)*s) (w : Slots k → Index) :
      ‖riemannJet g k x w‖ ≤ M*L^k := by
    induction k generalizing x with
    | zero =>
      exact (base x (mem_ball_zero_iff.mpr (by simpa using hx)) w).trans_eq (by ring)
    | succ k ih =>
      have kn : k ≤ n := Nat.le_of_succ_le hk
      let U := M*L^k
      have hU : 0 ≤ U := by dsimp [U]; positivity
      have room (y : Point) (hy : y ∈ ball x s) : ‖y‖ < R-(k:ℝ)*s := by
        have yy : dist y x < s := hy
        rw [dist_eq_norm] at yy
        push_cast at hx
        have tri : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
        linarith
      have small {y : Point} (hy : ‖y‖ < R-(k:ℝ)*s) : y ∈ ball (0:Point) R :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hy (sub_le_self _ (by positivity)))
      have self := room x (mem_ball_self hs)
      let f := fun y : Point => riemannJet g k y (tail w)
      have analytic {y : Point} (hy : ‖y‖ < R-(k:ℝ)*s) : AnalyticAt ℂ f y :=
        analyticAt_riemannJet g y (hol y (small hy)) (det y (small hy)) k _
      have der := C_holo_fderiv_cauchy_bound Point f x s U hs
        (fun y hy => (analytic (room y hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ih kn y (room y hy) (tail w))
      have partialBound : ‖coordPartial (w (.inl 0)) f x‖ ≤ U/s := by
        rw [(C_4_coord_partial_fderiv f x (analytic self).differentiableAt).1]
        apply (ContinuousLinearMap.le_opNorm _ _).trans
        exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖(Pi.single (w (.inl 0)) (1:ℂ) : Point)‖ ≤ 1 by
          apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
          intro b; rw [Pi.single_apply]; split <;> simp)).trans der
      let term := fun (j : Slots k) (m : Index) => connection g (ordinaryMetricInverse g) x (w (.inl 0)) (tail w j) m *
        riemannJet g k x (Function.update (tail w) j m)
      have each (j : Slots k) (m : Index) : ‖term j m‖ ≤ G*U := by
        dsimp only [term]; rw [norm_mul]
        exact mul_le_mul (conn x (small self) _ _ _) (ih kn x self _) (norm_nonneg _) hg
      have sum : ‖∑ j, ∑ m, term j m‖ ≤ ((k:ℝ)+4)*4*(G*U) := by
        calc
          _ ≤ ∑ j, ∑ m, ‖term j m‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ _j : Slots k, ∑ _m : Index, G*U := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => each j m
          _ = _ := by simp [Slots,Index,SpinIndex]; ring
      change ‖coordPartial (w (.inl 0)) f x - ∑ j, ∑ m, term j m‖ ≤ _
      apply (norm_sub_le _ _).trans
      have size : (k:ℝ)+4 ≤ 4*N := by dsimp [N]; exact_mod_cast (show k+4 ≤ 4*(n+1) by omega)
      have ss : s⁻¹ = N*R⁻¹ := by simp [s,div_eq_mul_inv]
      apply (add_le_add partialBound (sum.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right size (by norm_num)) (mul_nonneg hg hU)))).trans_eq
      rw [div_eq_mul_inv,ss,pow_succ]
      dsimp [U,L]; ring
  have at0 := cap n le_rfl 0 (by rw [norm_zero]; dsimp [N] at sn; nlinarith) v
  have nf := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (S_c_5_trial_ordered_riemann_bound_v1.factorial n)
  push_cast at nf
  apply at0.trans
  dsimp only [L]; rw [mul_pow]
  calc
    _ = M*(R⁻¹+16*G)^n*N^n := by ring
    _ ≤ M*(R⁻¹+16*G)^n*(Real.exp 1^(n+1)*(n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left nf (by positivity)
    _ = _ := by rw [pow_succ,mul_pow]; ring

theorem S_c_5_trial_ordered_riemann_bound_v1 (h1 : T_holo_fderiv_cauchy_bound) (h2 : T_4_coord_partial_fderiv) : T_c_5_trial_ordered_riemann_bound :=
  @S_c_5_trial_ordered_riemann_bound_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
