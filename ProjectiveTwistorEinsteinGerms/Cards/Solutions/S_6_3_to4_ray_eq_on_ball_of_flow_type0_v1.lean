module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to4_ray_eq_on_ball_of_flow_type0
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Matrix

open scoped Topology NNReal

/-- Local uniqueness for a holomorphic autonomous ODE on a disc around `0`. -/
private theorem to4_ray_eqOn_ball_of_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : ℂ → E} {V : E → E} {W : Set E} {K : ℝ≥0} {η : ℝ}
    (hV : LipschitzOnWith K V W)
    (hx : ∀ t ∈ Metric.ball (0 : ℂ) η, x t ∈ W ∧ HasDerivAt x (V (x t)) t)
    (hy : ∀ t ∈ Metric.ball (0 : ℂ) η, y t ∈ W ∧ HasDerivAt y (V (y t)) t)
    (h0 : x 0 = y 0) : Set.EqOn x y (Metric.ball (0 : ℂ) η) := by
  intro t ht
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((s : ℂ) * t) ∈ Metric.ball (0 : ℂ) η := by
    intro s hs
    have ht' : ‖t‖ < η := by simpa using ht
    have hle : s * ‖t‖ ≤ ‖t‖ := by
      simpa using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg t)
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt hle ht'
  have hder : ∀ f : ℂ → E, (∀ w ∈ Metric.ball (0 : ℂ) η, HasDerivAt f (V (f w)) w) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => f ((r : ℂ) * t)) (t • V (f ((s : ℂ) * t))) s := by
    intro f hf s hs
    have h1 : HasDerivAt (fun w : ℂ => w * t) t (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).mul_const t
    have h2 := (hf _ (hseg s hs)).scomp_of_eq (s : ℂ) h1 rfl
    have h3 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by
      simpa using (hasDerivAt_id' s).ofReal_comp
    have h4 := h2.scomp_of_eq s h3 rfl
    rw [one_smul] at h4
    exact h4
  have hL : LipschitzOnWith (‖t‖₊ * K) (fun u => t • V u) W := by
    rw [lipschitzOnWith_iff_norm_sub_le] at hV ⊢
    intro a ha b hb
    rw [← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hV ha hb) (norm_nonneg t)
  have hxd := hder x (fun w hw => (hx w hw).2)
  have hyd := hder y (fun w hw => (hy w hw).2)
  have key := dist_le_of_trajectories_ODE_of_mem (v := fun _ u => t • V u) (s := fun _ => W)
    (K := ‖t‖₊ * K) (f := fun r : ℝ => x ((r : ℂ) * t)) (g := fun r : ℝ => y ((r : ℂ) * t))
    (a := 0) (b := 1) (δ := 0)
    (fun _ _ => hL)
    (fun s hs => (hxd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hxd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => (hx _ (hseg s (Set.Ico_subset_Icc_self hs))).1)
    (fun s hs => (hyd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hyd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => (hy _ (hseg s (Set.Ico_subset_Icc_self hs))).1)
    (by simp [h0]) 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa using key

/-- The card `T_6_3_to4_ray_eq_on_ball_of_flow_type0`. -/
theorem S_6_3_to4_ray_eq_on_ball_of_flow_type0_v1 :
    T_6_3_to4_ray_eq_on_ball_of_flow_type0 := by
  unfold T_6_3_to4_ray_eq_on_ball_of_flow_type0
  intro E x_2 x_3 x y V W K η hV hx hy h0
  exact @to4_ray_eqOn_ball_of_flow E x_2 x_3 x y V W K η hV hx hy h0

end ProjectiveTwistorEinsteinGerms.Cards
