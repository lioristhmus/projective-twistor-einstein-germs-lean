module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_4_1_christoffel_cauchy_bound_v1.shift_eq (x : Point) (i : Index) :
    shift x i = fun t : ℂ => x + t • (Pi.single i (1 : ℂ) : Point) := by
  funext t j
  by_cases h : j = i
  · subst h
    simp [shift]
  · simp [shift, h]

theorem S_4_1_christoffel_cauchy_bound_v1.single_le_one (i : Index) :
    ‖(Pi.single i (1 : ℂ) : Point)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

/-- One-variable Cauchy estimate along a coordinate line. -/
theorem S_4_1_christoffel_cauchy_bound_v1.partial_bound (ρ₀ K : ℝ) (hρ₀ : 0 < ρ₀)
    (f : Point → ℂ) (hf : ∀ y ∈ Metric.ball (0 : Point) ρ₀, AnalyticAt ℂ f y)
    (hK : ∀ y ∈ Metric.ball (0 : Point) ρ₀, ‖f y‖ ≤ K)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) (ρ₀ / 2)) (i : Index) :
    ‖coordPartial i f x‖ ≤ K / (ρ₀ / 2) := by
  have hr : 0 < ρ₀ / 2 := half_pos hρ₀
  have hxn : ‖x‖ < ρ₀ / 2 := mem_ball_zero_iff.mp hx
  have hmem : ∀ t : ℂ, ‖t‖ ≤ ρ₀ / 2 → shift x i t ∈ Metric.ball (0 : Point) ρ₀ := by
    intro t ht
    rw [S_4_1_christoffel_cauchy_bound_v1.shift_eq, mem_ball_zero_iff]
    have hs : ‖t • (Pi.single i (1 : ℂ) : Point)‖ ≤ ‖t‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (S_4_1_christoffel_cauchy_bound_v1.single_le_one i)
    calc ‖x + t • (Pi.single i (1 : ℂ) : Point)‖
        ≤ ‖x‖ + ‖t • (Pi.single i (1 : ℂ) : Point)‖ := norm_add_le _ _
      _ < ρ₀ := by linarith
  have hsh : ∀ t : ℂ, DifferentiableAt ℂ (shift x i) t := by
    intro t
    rw [S_4_1_christoffel_cauchy_bound_v1.shift_eq]
    exact (differentiableAt_const x).add (differentiableAt_id.smul_const _)
  have hd : DiffContOnCl ℂ (fun t : ℂ => f (shift x i t)) (Metric.ball (0 : ℂ) (ρ₀ / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hr.ne']
    intro t ht
    have ht' : ‖t‖ ≤ ρ₀ / 2 := mem_closedBall_zero_iff.mp ht
    exact ((hf _ (hmem t ht')).differentiableAt.comp t (hsh t)).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun t ht => hK _ (hmem t (le_of_eq (mem_sphere_zero_iff_norm.mp ht))))

theorem S_4_1_christoffel_cauchy_bound_v1.lower_bound (D : ℝ) (first : CoordinateCurvature.First)
    (hP : ∀ i c d, ‖first i c d‖ ≤ D) (a b n : Index) :
    ‖CoordinateCurvature.lowerConnection first a b n‖ ≤ 3 * D / 2 := by
  unfold CoordinateCurvature.lowerConnection
  rw [norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have h3 : ‖first a b n + first b a n - first n a b‖ ≤ 3 * D :=
    calc ‖first a b n + first b a n - first n a b‖
        ≤ ‖first a b n + first b a n‖ + ‖first n a b‖ := norm_sub_le _ _
      _ ≤ ‖first a b n‖ + ‖first b a n‖ + ‖first n a b‖ := by
          linarith [norm_add_le (first a b n) (first b a n)]
      _ ≤ 3 * D := by linarith [hP a b n, hP b a n, hP n a b]
  linarith

theorem S_4_1_christoffel_cauchy_bound_v1 : T_4_1_christoffel_cauchy_bound := by
  unfold T_4_1_christoffel_cauchy_bound
  intro ρ₀ K g hρ₀ hA hB x hx a b m
  have hx' : x ∈ Metric.ball (0 : Point) ρ₀ :=
    Metric.ball_subset_ball (half_le_self hρ₀.le) hx
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hB x hx' a b).1
  have hP : ∀ i c d, ‖metricFirst g x i c d‖ ≤ K / (ρ₀ / 2) := fun i c d =>
    S_4_1_christoffel_cauchy_bound_v1.partial_bound ρ₀ K hρ₀ (fun y => g y c d)
      (fun y hy => hA y hy c d) (fun y hy => (hB y hy c d).1) x hx i
  have hL : ∀ n, ‖CoordinateCurvature.lowerConnection (metricFirst g x) a b n‖ ≤
      3 * (K / (ρ₀ / 2)) / 2 :=
    fun n => S_4_1_christoffel_cauchy_bound_v1.lower_bound _ _ hP a b n
  have hE : 3 * (K / (ρ₀ / 2)) / 2 = 3 * K / ρ₀ := by
    rw [div_div_eq_mul_div]
    ring
  have hcard : Fintype.card Index = 4 := by simp
  unfold connection
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ n : Index, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x m n *
        CoordinateCurvature.lowerConnection (metricFirst g x) a b n‖
      ≤ ∑ n : Index, ‖ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x m n *
        CoordinateCurvature.lowerConnection (metricFirst g x) a b n‖ := norm_sum_le _ _
    _ ≤ ∑ _n : Index, K * (3 * K / ρ₀) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, ← hE]
        exact mul_le_mul (hB x hx' m n).2 (hL n) (norm_nonneg _) hK0
    _ = 12 * K * K / ρ₀ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
        ring

end ProjectiveTwistorEinsteinGerms.Cards
