module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_schwarzian_ricci_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_initial_sky_null_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_joint_metric_jacobi_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_covariant_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cauchy_screen_jacobi_ode
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_pair_in_one_screen
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_jacobi_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_calibrated_screen_graph_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_7_d78_schwarzian_ricci_einstein_v1`

Proves the Master Schwarzian–Ricci identity along every regular `IsTangentSkyGraph`, existence of
tangent-sky graphs along every null direction near `0`, and independent Einstein recognition
`IsCalibratedAffineObject Λ C → IsMarkedEinsteinGerm Λ g` for all `Λ : ℂ` (including `Λ = 0`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualCoordinateCalculus AnalyticMatrixInverse
open scoped Topology BigOperators Matrix

/-! ### Part A: Elementary Complex Square Root, Null Frame Extension, and Hit Flow -/

private lemma d78b_pi_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    v = ∑ k : α, v k • Pi.single k (1 : ℂ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma d78b_exists_sq (w : ℂ) : ∃ a : ℂ, a ^ 2 = w := by
  let r : ℝ := ‖w‖
  let x : ℝ := w.re
  let y : ℝ := w.im
  let s : ℝ := if 0 ≤ y then 1 else -1
  let a : ℂ := ⟨Real.sqrt ((r + x) / 2), s * Real.sqrt ((r - x) / 2)⟩
  have hrx1 : 0 ≤ (r + x) / 2 := by
    have hx : -r ≤ x := by linarith [neg_abs_le x, Complex.abs_re_le_norm w]
    linarith
  have hrx2 : 0 ≤ (r - x) / 2 := by
    have hx : x ≤ r := le_trans (le_abs_self x) (Complex.abs_re_le_norm w)
    linarith
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    simpa [r, x, y, Complex.normSq_apply, sq] using Complex.sq_norm w
  have hs2 : s ^ 2 = 1 := by by_cases hy : 0 ≤ y <;> simp [s, hy]
  refine ⟨a, ?_⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re, a]
    rw [Real.mul_self_sqrt hrx1]
    have hmul : s * Real.sqrt ((r - x) / 2) * (s * Real.sqrt ((r - x) / 2)) =
        s ^ 2 * (Real.sqrt ((r - x) / 2) * Real.sqrt ((r - x) / 2)) := by ring
    rw [hmul, hs2, one_mul, Real.mul_self_sqrt hrx2]
    ring
  · simp only [sq, Complex.mul_im, a]
    have hprod : Real.sqrt ((r + x) / 2) * (s * Real.sqrt ((r - x) / 2)) +
        s * Real.sqrt ((r - x) / 2) * Real.sqrt ((r + x) / 2) =
        2 * s * Real.sqrt (((r + x) / 2) * ((r - x) / 2)) := by
      rw [Real.sqrt_mul hrx1]; ring
    rw [hprod]
    have hsq : ((r + x) / 2) * ((r - x) / 2) = (y / 2) ^ 2 := by
      have : r ^ 2 - x ^ 2 = y ^ 2 := by linarith
      nlinarith
    rw [hsq, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y
    · simp only [s, hy, ite_true, abs_of_nonneg (by linarith : 0 ≤ y / 2)]; ring
    · have hyn : y / 2 ≤ 0 := by linarith
      simp only [s, hy, ite_false, abs_of_nonpos hyn]; ring

private lemma d78b_metricPair_metric_expand (u : MPt) :
    metricPair FixedTangent.metric u u =
      2 * (u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0)) := by
  unfold metricPair
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    FixedTangent.metric, FixedTangent.epsilonLower, Fin.reduceEq, ite_true, ite_false]
  ring

private lemma d78b_null_vector_factor (u : MPt) (hne : u ≠ 0)
    (hnull : metricPair FixedTangent.metric u u = 0) :
    ∃ (c : Bool × Bool) (z : ℂ × ℂ) (sc : ℂ), sc ≠ 0 ∧ u = sc • nullDir c z := by
  rw [d78b_metricPair_metric_expand] at hnull
  have hdet : u (0, 0) * u (1, 1) = u (0, 1) * u (1, 0) := by linear_combination hnull / 2
  have hex : ∃ p : Index, u p ≠ 0 := by
    by_contra hall
    apply hne
    funext p
    by_contra hp
    exact hall ⟨p, hp⟩
  obtain ⟨⟨a, b⟩, hpne⟩ := hex
  let c : Bool × Bool := (a == 1, b == 1)
  let sc : ℂ := u (a, b)
  let z1 : ℂ := u (p1Other c.1, p1Hat c.2) / sc
  let z2 : ℂ := u (p1Hat c.1, p1Other c.2) / sc
  refine ⟨c, (z1, z2), sc, hpne, ?_⟩
  funext ⟨p1, p2⟩
  fin_cases a <;> fin_cases b <;> fin_cases p1 <;> fin_cases p2 <;>
    simp only [c, sc, z1, z2, Pi.smul_apply, smul_eq_mul, nullDir, p1Spinor, p1Hat, p1Other,
      beq_iff_eq, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at hpne hdet ⊢ <;>
    field_simp [hpne] <;>
    first | (ring; done) | linear_combination hdet | linear_combination -hdet

private lemma d78b_extend_null_frame (hNullFrame : T_5_3_initial_sky_null_frame)
    (M F : Matrix Index Index ℂ) (hF : F.transpose * M * F = FixedTangent.metric)
    (k : MPt) (hk_ne : k ≠ 0) (hk_null : metricPair M k k = 0) :
    ∃ B : Matrix Index Index ℂ,
      B.col (0, 0) = k ∧ B.det ≠ 0 ∧
      B.transpose * M * B =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
  have hFdet : F.det ≠ 0 := by
    intro h0
    have hMdet : FixedTangent.metric.det ≠ 0 := by
      have h := congrArg Matrix.det FixedTangent.metric_mul_self
      rw [Matrix.det_mul, Matrix.det_one] at h
      intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
    have := congrArg Matrix.det hF
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at this
    exact hMdet this.symm
  let u : MPt := F⁻¹.mulVec k
  have hu_eq : F.mulVec u = k := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet),
      Matrix.one_mulVec]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, Matrix.mulVec_zero] at hu_eq; exact hk_ne hu_eq.symm
  have hu_null : metricPair FixedTangent.metric u u = 0 := by
    unfold metricPair at hk_null ⊢
    rw [← hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hu_eq]
    exact hk_null
  obtain ⟨c, z, sc, hsc, hu_fac⟩ := d78b_null_vector_factor u hu_ne hu_null
  obtain ⟨B0, hB0col, hB0det, hB0gram⟩ := hNullFrame M F hF c z
  let D : Matrix Index Index ℂ := Matrix.diagonal fun idx =>
    if idx = (0, 0) then sc else if idx = (0, 1) then sc⁻¹ else 1
  let B : Matrix Index Index ℂ := B0 * D
  have hDdet : D.det = 1 := by
    rw [Matrix.det_diagonal]
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, Prod.mk.injEq, Fin.reduceEq,
      and_self, ite_true, and_false, ite_false, false_and, mul_one]
    exact mul_inv_cancel₀ hsc
  refine ⟨B, ?_, ?_, ?_⟩
  · funext p
    simp only [B, D, Matrix.col_apply, Matrix.mul_diagonal, ite_true]
    have h1 := congrFun hB0col p
    rw [Matrix.col_apply] at h1
    rw [h1]
    have h2 : F.mulVec (sc • nullDir c z) = k := by rw [← hu_fac, hu_eq]
    rw [Matrix.mulVec_smul] at h2
    have h3 := congrFun h2 p
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h3
  · rw [show B = B0 * D from rfl, Matrix.det_mul, hDdet, mul_one]
    exact hB0det
  · have hDgram : D.transpose *
        Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) * D =
        Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Equiv.swap_apply_def, mul_inv_cancel₀ hsc, inv_mul_cancel₀ hsc]
    calc B.transpose * M * B
        = D.transpose * (B0.transpose * M * B0) * D := by
          simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.transpose * Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) * D := by
          rw [hB0gram]
      _ = Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := hDgram

private lemma d78b_hit_flow_for_metric (hHitFam : T_4_2_family_hit_flow_data)
    (g : MetricField) (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun x => g x a b) 0)
    (hgSym : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, g x a b = g x b a)
    (hg0 : g 0 = FixedTangent.metric) :
    ∃ (ρ₀ R T : ℝ) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
      0 < ρ₀ ∧ 0 < R ∧ 3 * R ≤ T ∧ R < ρ₀ ∧
      IsHitFlowData g F γ ρ₀ R 5 T := by
  have hg0_det : (g 0).det ≠ 0 := by
    rw [hg0]
    have h := congrArg Matrix.det FixedTangent.metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  have hinvAn : ∀ a b : Index, AnalyticAt ℂ (fun x => (g x)⁻¹ a b) 0 :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component g hgAn hg0_det a b
  have hAllEv : ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x) ∧
      (∀ a b : Index, g x a b = g x b a) ∧
      (g x).det ≠ 0 ∧
      (∀ a b : Index, ‖g x a b‖ ≤ ‖g 0 a b‖ + 1 ∧ ‖(g x)⁻¹ a b‖ ≤ ‖(g 0)⁻¹ a b‖ + 1) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => (hgAn a b).eventually_analyticAt
    have h2 : ∀ᶠ x in 𝓝 (0 : MPt), (g x).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hgAn).continuousAt.eventually_ne hg0_det
    have h3 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
        ‖g x a b‖ ≤ ‖g 0 a b‖ + 1 ∧ ‖(g x)⁻¹ a b‖ ≤ ‖(g 0)⁻¹ a b‖ + 1 :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => by
        have ha1 : ∀ᶠ x in 𝓝 (0 : MPt), ‖g x a b‖ < ‖g 0 a b‖ + 1 :=
          (hgAn a b).continuousAt.norm.eventually (gt_mem_nhds (by linarith))
        have ha2 : ∀ᶠ x in 𝓝 (0 : MPt), ‖(g x)⁻¹ a b‖ < ‖(g 0)⁻¹ a b‖ + 1 :=
          (hinvAn a b).continuousAt.norm.eventually (gt_mem_nhds (by linarith))
        filter_upwards [ha1, ha2] with x hx1 hx2
        exact ⟨le_of_lt hx1, le_of_lt hx2⟩
    filter_upwards [h1, hgSym, h2, h3] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hAllEv
  let B : ℝ := 2 + ∑ a : Index, ∑ b : Index, (‖g 0 a b‖ + ‖(g 0)⁻¹ a b‖)
  obtain ⟨R, T, hRpos, h3RT, hRlt, hFam⟩ := hHitFam ρ₀ B hρ₀_pos
  have hBnd : ∀ x ∈ Metric.ball (0 : Point) ρ₀, ∀ a b : Index,
      ‖g x a b‖ ≤ B ∧ ‖(g x)⁻¹ a b‖ ≤ B := by
    intro x hx a b
    have hle := (hρ₀_sub hx).2.2.2 a b
    have hsum1 : ‖g 0 a b‖ ≤ ∑ a' : Index, ∑ b' : Index, (‖g 0 a' b'‖ + ‖(g 0)⁻¹ a' b'‖) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _))
        (le_trans (Finset.single_le_sum (fun b' _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b))
          (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)))
    have hsum2 : ‖(g 0)⁻¹ a b‖ ≤ ∑ a' : Index, ∑ b' : Index, (‖g 0 a' b'‖ + ‖(g 0)⁻¹ a' b'‖) :=
      le_trans (le_add_of_nonneg_left (norm_nonneg _))
        (le_trans (Finset.single_le_sum (fun b' _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b))
          (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)))
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  obtain ⟨Ffam, γfam, _, _, hHitU⟩ := hFam (Fin 1 → ℂ) Set.univ (fun p => g p.2) isOpen_univ
    (fun a b p hp => ((hρ₀_sub hp.2).1 a b).comp_of_eq analyticAt_snd rfl)
    (fun p hp => ⟨(hρ₀_sub hp.2).2.1, (hρ₀_sub hp.2).2.2.1, hBnd p.2 hp.2⟩)
    (fun _ _ => hg0)
  exact ⟨ρ₀, R, T, fun x => Ffam (0, x), fun x k t => γfam (0, x, k, t),
    hρ₀_pos, hRpos, h3RT, hRlt, hHitU 0 (Set.mem_univ 0)⟩

private lemma d78b_metricPair_geodesic_orthog_vel (g : MetricField)
    (x k J B : ℂ → MPt) (t0 : ℂ)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) (x t0))
    (hgSymEv : ∀ᶠ y in 𝓝 (x t0), ∀ a b : Index, g y a b = g y b a)
    (hdet : (g (x t0)).det ≠ 0)
    (hxD : HasDerivAt x (k t0) t0)
    (hkD : HasDerivAt k (-christoffelAction g (x t0) (k t0) (k t0)) t0)
    (hJD : HasDerivAt J (B t0 - christoffelAction g (x t0) (k t0) (J t0)) t0)
    (hOrthEv : ∀ᶠ t in 𝓝 t0, metricPair (g (x t)) (k t) (J t) = 0) :
    metricPair (g (x t0)) (k t0) (B t0) = 0 := by
  have hsym0 : ∀ a b : Index, g (x t0) a b = g (x t0) b a := hgSymEv.self_of_nhds
  have hmf_sym : ∀ c a b : Index, metricFirst g (x t0) c a b = metricFirst g (x t0) c b a :=
    fun c a b => coordPartial_congr (hgSymEv.mono fun y hy => hy a b) c
  have hterm : ∀ a b : Index, HasDerivAt (fun t => g (x t) a b * k t a * J t b)
      ((∑ c : Index, metricFirst g (x t0) c a b * k t0 c) * k t0 a * J t0 b +
        g (x t0) a b * (-christoffelAction g (x t0) (k t0) (k t0) a) * J t0 b +
        g (x t0) a b * k t0 a * (B t0 b - christoffelAction g (x t0) (k t0) (J t0) b)) t0 := by
    intro a b
    have hg_comp : HasDerivAt (fun t => g (x t) a b)
        (∑ c : Index, metricFirst g (x t0) c a b * k t0 c) t0 := by
      have h1 := (hgAn a b).differentiableAt.hasFDerivAt.comp_hasDerivAt t0 hxD
      refine h1.congr_deriv ?_
      conv_lhs => rw [d78b_pi_sum_single (k t0)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_eq_mul, ← ActualSpinTaylor.coordPartial_eq_fderiv (fun y => g y a b) (x t0) (hgAn a b).differentiableAt c, mul_comm]
      rfl
    have hka : HasDerivAt (fun t => k t a) (-christoffelAction g (x t0) (k t0) (k t0) a) t0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt t0 hkD
    have hJb : HasDerivAt (fun t => J t b) (B t0 b - christoffelAction g (x t0) (k t0) (J t0) b) t0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt t0 hJD
    exact ((hg_comp.mul hka).mul hJb).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hsumD := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b
  have hEq0 : (fun t => ∑ a : Index, ∑ b : Index, g (x t) a b * k t a * J t b) =ᶠ[𝓝 t0]
      fun _ => (0 : ℂ) := by
    filter_upwards [hOrthEv] with t ht
    unfold metricPair at ht
    simp only [dotProduct, Matrix.mulVec] at ht
    have hrew : (∑ a : Index, ∑ b : Index, g (x t) a b * k t a * J t b) =
        ∑ a : Index, k t a * ∑ b : Index, g (x t) a b * J t b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rwa [hrew]
  have hdz := hsumD.unique ((hasDerivAt_const t0 (0 : ℂ)).congr_of_eventuallyEq hEq0)
  have hchr : ∀ (v w u : MPt),
      (∑ a : Index, ∑ b : Index, g (x t0) a b * christoffelAction g (x t0) v w a * u b) =
        ∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * v c * w d * u b := by
    intro v w u
    unfold christoffelAction connection
    simp only [Matrix.mulVec, dotProduct, ordinaryMetricInverse]
    calc ∑ a : Index, ∑ b : Index, g (x t0) a b *
            (∑ c : Index, ∑ d : Index, (∑ m : Index, (g (x t0))⁻¹ a m * CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d m) * v c * w d) * u b
        = ∑ b : Index, ∑ a : Index, ∑ c : Index, ∑ d : Index, ∑ m : Index,
            g (x t0) b a * (g (x t0))⁻¹ a m * CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d m * v c * w d * u b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [hsym0 a b]; ring
      _ = ∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ m : Index, ∑ a : Index,
            g (x t0) b a * (g (x t0))⁻¹ a m * CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d m * v c * w d * u b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          exact Finset.sum_comm
      _ = ∑ b : Index, ∑ c : Index, ∑ d : Index,
            (∑ m : Index, (∑ a : Index, g (x t0) b a * (g (x t0))⁻¹ a m) * CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d m) * v c * w d * u b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * v c * w d * u b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          congr 3
          have hmul : ∀ m : Index, (∑ a : Index, g (x t0) b a * (g (x t0))⁻¹ a m) = if b = m then 1 else 0 := by
            intro m
            change (g (x t0) * (g (x t0))⁻¹) b m = _
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
          simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hchr2 : (∑ a : Index, ∑ b : Index, g (x t0) a b * k t0 a * christoffelAction g (x t0) (k t0) (J t0) b) =
      ∑ a : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d a * k t0 c * J t0 d * k t0 a := by
    have hswap : (∑ a : Index, ∑ b : Index, g (x t0) a b * k t0 a * christoffelAction g (x t0) (k t0) (J t0) b) =
        ∑ b : Index, ∑ a : Index, g (x t0) b a * christoffelAction g (x t0) (k t0) (J t0) b * k t0 a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hsym0 a b]; ring
    rw [hswap, hchr (k t0) (J t0) (k t0)]
  have hsplit_dz : (∑ a : Index, ∑ b : Index,
        ((∑ c : Index, metricFirst g (x t0) c a b * k t0 c) * k t0 a * J t0 b +
          g (x t0) a b * (-christoffelAction g (x t0) (k t0) (k t0) a) * J t0 b +
          g (x t0) a b * k t0 a * (B t0 b - christoffelAction g (x t0) (k t0) (J t0) b))) =
      metricPair (g (x t0)) (k t0) (B t0) +
      ((∑ a : Index, ∑ b : Index, ∑ c : Index, metricFirst g (x t0) c a b * k t0 c * k t0 a * J t0 b) -
       (∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b) -
       (∑ a : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d a * k t0 c * J t0 d * k t0 a)) := by
    have hterm_rw : ∀ a b : Index,
        ((∑ c : Index, metricFirst g (x t0) c a b * k t0 c) * k t0 a * J t0 b +
          g (x t0) a b * (-christoffelAction g (x t0) (k t0) (k t0) a) * J t0 b +
          g (x t0) a b * k t0 a * (B t0 b - christoffelAction g (x t0) (k t0) (J t0) b)) =
        (g (x t0) a b * k t0 a * B t0 b) +
        (∑ c : Index, metricFirst g (x t0) c a b * k t0 c * k t0 a * J t0 b) -
        (g (x t0) a b * christoffelAction g (x t0) (k t0) (k t0) a * J t0 b) -
        (g (x t0) a b * k t0 a * christoffelAction g (x t0) (k t0) (J t0) b) := by
      intro a b
      simp_rw [Finset.sum_mul]
      ring
    simp_rw [hterm_rw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hchr (k t0) (k t0) (J t0), hchr2]
    have hmp : (∑ a : Index, ∑ b : Index, g (x t0) a b * k t0 a * B t0 b) =
        metricPair (g (x t0)) (k t0) (B t0) := by
      unfold metricPair; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmp]; ring
  have hcancel : (∑ a : Index, ∑ b : Index, ∑ c : Index, metricFirst g (x t0) c a b * k t0 c * k t0 a * J t0 b) -
      (∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b) -
      (∑ a : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d a * k t0 c * J t0 d * k t0 a) = 0 := by
    have hL2 : (∑ a : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d a * k t0 c * J t0 d * k t0 a) =
        ∑ a : Index, ∑ b : Index, ∑ c : Index,
          ((metricFirst g (x t0) c b a + metricFirst g (x t0) b c a - metricFirst g (x t0) a c b) / 2) *
            k t0 c * k t0 a * J t0 b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        simp only [CoordinateCurvature.lowerConnection]; ring
    have hL1' : (∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b) =
        ∑ a : Index, ∑ b : Index, ∑ c : Index,
          ((metricFirst g (x t0) c a b + metricFirst g (x t0) a c b - metricFirst g (x t0) b c a) / 2) *
            k t0 c * k t0 a * J t0 b := by
      calc ∑ b : Index, ∑ c : Index, ∑ d : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b
          = ∑ b : Index, ∑ d : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ d : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (x t0)) c d b * k t0 c * k t0 d * J t0 b :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by simp only [CoordinateCurvature.lowerConnection]
    rw [hL1', hL2]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [hmf_sym c b a]
    ring
  rw [hsplit_dz, hcancel, add_zero] at hdz
  exact hdz

/-! ### Part B: Exterior Derivative–Jacobi Pairing Identity and Ricci Symmetry -/

private lemma d78b_analyticAt_pi {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype α] [DecidableEq α]
    {f : E → (α → F)} {x : E}
    (hf : ∀ k : α, AnalyticAt ℂ (fun y => f y k) x) :
    AnalyticAt ℂ f x := by
  let inc : α → (F →L[ℂ] (α → F)) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun v => Pi.single k v
        map_add' := fun u v => by funext j; by_cases hj : j = k <;> simp [hj]
        map_smul' := fun c v => by funext j; by_cases hj : j = k <;> simp [hj] }
      1 (fun v => by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
        intro j; by_cases hj : j = k
        · subst hj; simp
        · simp [hj])
  have hdec : f = fun y => ∑ k : α, inc k (f y k) := by
    funext y j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [inc]
    · intro k _ hkj; simp [inc, hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hdec]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => ((inc k).analyticAt _).comp_of_eq (hf k) rfl

private lemma d78b_analyticAt_proj {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype α]
    {f : E → (α → F)} {x : E} (hf : AnalyticAt ℂ f x) (k : α) :
    AnalyticAt ℂ (fun y => f y k) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => F) k).analyticAt (f x)).comp_of_eq hf rfl

private lemma d78b_analyticAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (fun y => fderiv ℂ f y v) x :=
  ((ContinuousLinearMap.apply ℂ F v).analyticAt _).comp_of_eq hf.fderiv rfl

/-- Core symplectic identity: if `lam • α(y)(w) = g(X(y))(K(y), dX_y(w))` near `zc`, then
`lam * dα_{zc}(u, v) = g(X zc)(B_u, J_v) - g(X zc)(B_v, J_u)` where `J_u = dX_{zc}(u)` and
`B_u = dK_{zc}(u) + Γ(X zc)(J_u, K zc)`. -/
private lemma d78b_exterior_alpha_jacobi (g : MetricField)
    (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (X K : (Fin 5 → ℂ) → MPt) (zc : Fin 5 → ℂ) (lam : ℂ)
    (hαD : DifferentiableAt ℂ α zc)
    (hXAn : AnalyticAt ℂ X zc) (hKD : DifferentiableAt ℂ K zc)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun x => g x a b) (X zc))
    (hgSymEv : ∀ᶠ x in 𝓝 (X zc), ∀ a b : Index, g x a b = g x b a)
    (hdet : (g (X zc)).det ≠ 0)
    (hPull : ∀ᶠ y in 𝓝 zc, ∀ w : Fin 5 → ℂ,
      lam * α y w = metricPair (g (X y)) (K y) (fderiv ℂ X y w))
    (u v : Fin 5 → ℂ) :
    let J := fun w => fderiv ℂ X zc w
    let B := fun w => fderiv ℂ K zc w + christoffelAction g (X zc) (J w) (K zc)
    lam * formDeriv α zc u v = metricPair (g (X zc)) (B u) (J v) - metricPair (g (X zc)) (B v) (J u) := by
  intro J B
  have hsym0 : ∀ a b : Index, g (X zc) a b = g (X zc) b a := hgSymEv.self_of_nhds
  have hmf_sym : ∀ c a b : Index, metricFirst g (X zc) c a b = metricFirst g (X zc) c b a :=
    fun c a b => coordPartial_congr (hgSymEv.mono fun x hx => hx a b) c
  let P : (Fin 5 → ℂ) → MPt := fun y => (g (X y)).mulVec (K y)
  have hPD : ∀ a : Index, HasFDerivAt (fun y => P y a)
      (∑ b : Index,
        (K zc b • ((fderiv ℂ (fun x => g x a b) (X zc)).comp (fderiv ℂ X zc)) +
         g (X zc) a b • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).comp (fderiv ℂ K zc)))) zc := by
    intro a
    have hEq : (fun y => P y a) = fun y => ∑ b : Index, g (X y) a b * K y b := by
      funext y; simp [P, Matrix.mulVec, dotProduct]
    rw [hEq]
    refine HasFDerivAt.fun_sum fun b _ => ?_
    have hgD := (hgAn a b).differentiableAt.hasFDerivAt.comp zc hXAn.differentiableAt.hasFDerivAt
    have hKbD := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp zc hKD.hasFDerivAt
    have hmul : HasFDerivAt (fun y => g (X y) a b * K y b) _ zc := hgD.mul hKbD
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro w
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hDerivPull : ∀ w1 w2 : Fin 5 → ℂ,
      lam * fderiv ℂ α zc w1 w2 =
        (∑ a : Index, fderiv ℂ (fun y => P y a) zc w1 * J w2 a) +
        (∑ a : Index, P zc a * fderiv ℂ (fderiv ℂ X) zc w1 w2 a) := by
    intro w1 w2
    have hev : (fun y => lam * α y w2) =ᶠ[𝓝 zc] fun y => ∑ a : Index, P y a * fderiv ℂ X y w2 a := by
      filter_upwards [hPull, hXAn.continuousAt.tendsto.eventually hgSymEv] with y hy hsy
      rw [hy w2]
      unfold metricPair
      simp only [P, dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsy b a]; ring
    have hLHS : HasFDerivAt (fun y => lam * α y w2)
        (lam • ((ContinuousLinearMap.apply ℂ ℂ w2).comp (fderiv ℂ α zc))) zc :=
      ((ContinuousLinearMap.apply ℂ ℂ w2).hasFDerivAt.comp zc hαD.hasFDerivAt).const_mul lam
    have hRHS : HasFDerivAt (fun y => ∑ a : Index, P y a * fderiv ℂ X y w2 a)
        (∑ a : Index,
          (J w2 a • fderiv ℂ (fun y => P y a) zc +
           P zc a • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
             ((ContinuousLinearMap.apply ℂ MPt w2).comp (fderiv ℂ (fderiv ℂ X) zc))))) zc := by
      refine HasFDerivAt.fun_sum fun a _ => ?_
      have hdP : HasFDerivAt (fun y => P y a) (fderiv ℂ (fun y => P y a) zc) zc := (hPD a).differentiableAt.hasFDerivAt
      have hdX : HasFDerivAt (fun y => fderiv ℂ X y w2 a)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
            ((ContinuousLinearMap.apply ℂ MPt w2).comp (fderiv ℂ (fderiv ℂ X) zc))) zc :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp zc
          ((ContinuousLinearMap.apply ℂ MPt w2).hasFDerivAt.comp zc hXAn.fderiv.differentiableAt.hasFDerivAt)
      have hmul : HasFDerivAt (fun y => P y a * fderiv ℂ X y w2 a) _ zc := hdP.mul hdX
      convert hmul using 1
      apply ContinuousLinearMap.ext; intro w
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, J]
      ring
    have heq := congrArg (fun f => f w1) (hLHS.unique (hRHS.congr_of_eventuallyEq hev))
    simpa only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.sum_add_distrib, mul_comm (J w2 _)] using heq
  have hSymmX : fderiv ℂ (fderiv ℂ X) zc u v = fderiv ℂ (fderiv ℂ X) zc v u :=
    ((hXAn.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq u v
  have hSub : lam * formDeriv α zc u v =
      (∑ a : Index, fderiv ℂ (fun y => P y a) zc u * J v a) -
      (∑ a : Index, fderiv ℂ (fun y => P y a) zc v * J u a) := by
    unfold formDeriv
    rw [mul_sub, hDerivPull u v, hDerivPull v u, hSymmX]
    ring
  have hPexp : ∀ w1 w2 : Fin 5 → ℂ,
      (∑ a : Index, fderiv ℂ (fun y => P y a) zc w1 * J w2 a) =
        metricPair (g (X zc)) (fderiv ℂ K zc w1) (J w2) +
        ∑ a : Index, ∑ b : Index, ∑ c : Index, metricFirst g (X zc) c a b * J w1 c * K zc b * J w2 a := by
    intro w1 w2
    have h1 : ∀ a : Index, fderiv ℂ (fun y => P y a) zc w1 =
        (∑ b : Index, ∑ c : Index, metricFirst g (X zc) c a b * J w1 c * K zc b) +
        ∑ b : Index, g (X zc) a b * fderiv ℂ K zc w1 b := by
      intro a
      rw [(hPD a).fderiv]
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have hexp : fderiv ℂ (fun x => g x a b) (X zc) (J w1) =
          ∑ c : Index, metricFirst g (X zc) c a b * J w1 c := by
        conv_lhs => rw [d78b_pi_sum_single (J w1)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_eq_mul, ← ActualSpinTaylor.coordPartial_eq_fderiv (fun x => g x a b) (X zc) (hgAn a b).differentiableAt c, mul_comm]
        rfl
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    congr 1
    unfold metricPair; simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [hsym0 a b]; ring
  have hChrExp : ∀ w1 w2 : Fin 5 → ℂ,
      metricPair (g (X zc)) (christoffelAction g (X zc) (J w1) (K zc)) (J w2) =
        ∑ a : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a * J w1 c * K zc b * J w2 a := by
    intro w1 w2
    unfold metricPair christoffelAction connection
    simp only [dotProduct, Matrix.mulVec, ordinaryMetricInverse]
    calc ∑ m : Index,
            (∑ c : Index, ∑ b : Index,
              (∑ d : Index, (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d) * J w1 c * K zc b) *
            (∑ a : Index, g (X zc) m a * J w2 a)
        = ∑ m : Index, ∑ c : Index, ∑ b : Index, ∑ d : Index, ∑ a : Index,
            g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
              J w1 c * K zc b * J w2 a := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [hsym0 m a]; ring
      _ = ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index, ∑ m : Index,
            g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
              J w1 c * K zc b * J w2 a := by
          have h1 : (∑ m : Index, ∑ c : Index, ∑ b : Index, ∑ d : Index, ∑ a : Index,
                g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                  J w1 c * K zc b * J w2 a) =
              ∑ c : Index, ∑ b : Index, ∑ d : Index, ∑ a : Index, ∑ m : Index,
                g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                  J w1 c * K zc b * J w2 a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
          rw [h1]
          have h2 : (∑ c : Index, ∑ b : Index, ∑ d : Index, ∑ a : Index, ∑ m : Index,
                g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                  J w1 c * K zc b * J w2 a) =
              ∑ a : Index, ∑ c : Index, ∑ b : Index, ∑ d : Index, ∑ m : Index,
                g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                  J w1 c * K zc b * J w2 a := by
            have h3 : ∀ c : Index, (∑ b : Index, ∑ d : Index, ∑ a : Index, ∑ m : Index,
                  g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                    J w1 c * K zc b * J w2 a) =
                ∑ a : Index, ∑ b : Index, ∑ d : Index, ∑ m : Index,
                  g (X zc) a m * (g (X zc))⁻¹ m d * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d *
                    J w1 c * K zc b * J w2 a := fun c => by
              calc _ = ∑ b : Index, ∑ a : Index, ∑ d : Index, ∑ m : Index, _ :=
                    Finset.sum_congr rfl fun b _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
            simp_rw [h3]
            exact Finset.sum_comm
          rw [h2]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Index, ∑ b : Index, ∑ c : Index,
            (∑ d : Index, (∑ m : Index, g (X zc) a m * (g (X zc))⁻¹ m d) * CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b d) *
              J w1 c * K zc b * J w2 a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a * J w1 c * K zc b * J w2 a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          congr 3
          have hmul : ∀ d : Index, (∑ m : Index, g (X zc) a m * (g (X zc))⁻¹ m d) = if a = d then 1 else 0 := by
            intro d; change (g (X zc) * (g (X zc))⁻¹) a d = _
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
          simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hBsplit : ∀ w1 w2 : Fin 5 → ℂ,
      metricPair (g (X zc)) (B w1) (J w2) =
        metricPair (g (X zc)) (fderiv ℂ K zc w1) (J w2) +
        ∑ a : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a * J w1 c * K zc b * J w2 a := by
    intro w1 w2
    rw [← hChrExp w1 w2]
    unfold metricPair B
    simp only [add_dotProduct]
  rw [hSub, hPexp u v, hPexp v u, hBsplit u v, hBsplit v u]
  have hDiffEq :
      (∑ a : Index, ∑ b : Index, ∑ c : Index, metricFirst g (X zc) c a b * J u c * K zc b * J v a) -
      (∑ a : Index, ∑ b : Index, ∑ c : Index, metricFirst g (X zc) c a b * J v c * K zc b * J u a) =
      (∑ a : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a * J u c * K zc b * J v a) -
      (∑ a : Index, ∑ b : Index, ∑ c : Index, CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a * J v c * K zc b * J u a) := by
    have hswap : ∀ (F : Index → Index → Index → ℂ),
        (∑ a : Index, ∑ b : Index, ∑ c : Index, F a b c * J v c * K zc b * J u a) =
          ∑ a : Index, ∑ b : Index, ∑ c : Index, F c b a * J u c * K zc b * J v a := by
      intro F
      calc _ = ∑ a : Index, ∑ c : Index, ∑ b : Index, F a b c * J v c * K zc b * J u a :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c : Index, ∑ a : Index, ∑ b : Index, F a b c * J v c * K zc b * J u a :=
              Finset.sum_comm
        _ = ∑ c : Index, ∑ b : Index, ∑ a : Index, F a b c * J v c * K zc b * J u a :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by ring
    rw [hswap (fun a b c => metricFirst g (X zc) c a b), hswap (fun a b c => CoordinateCurvature.lowerConnection (metricFirst g (X zc)) c b a)]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [CoordinateCurvature.lowerConnection]
    rw [hmf_sym b c a, hmf_sym c b a, hmf_sym a b c]
    ring
  linear_combination hDiffEq

/-! ### Part C: Ricci Symmetry and Null-Cone Characterization of Einstein Metrics -/

private lemma d78b_inv_symm {M : Matrix Index Index ℂ} (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have htr : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinv_tr : M⁻¹.transpose = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, htr]
  exact congrFun (congrFun hinv_tr b) a

private lemma d78b_coordPartial_matInv (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (p a n : Index) :
    coordPartial p (fun y => (g y)⁻¹ a n) x =
      -(∑ r : Index, ∑ s : Index, (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n) := by
  have hinvA : ∀ i j, AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hdetEv : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hprod0 : ∀ j : Index,
      coordPartial p (fun y => ∑ r : Index, (g y)⁻¹ a r * g y r j) x = 0 := by
    intro j
    have hev : (fun y => ∑ r : Index, (g y)⁻¹ a r * g y r j) =ᶠ[𝓝 x] fun _ => (1 : Matrix Index Index ℂ) a j := by
      filter_upwards [hdetEv] with y hy
      change ((g y)⁻¹ * g y) a j = _
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)]
    rw [coordPartial_congr hev p]
    unfold coordPartial
    simp
  have hlin : ∀ j : Index,
      (∑ r : Index, coordPartial p (fun y => (g y)⁻¹ a r) x * g x r j) +
      (∑ r : Index, (g x)⁻¹ a r * metricFirst g x p r j) = 0 := by
    intro j
    have h0 := hprod0 j
    rw [coordPartial_finset_sum Finset.univ (fun r y => (g y)⁻¹ a r * g y r j) x
      (fun r _ => (hinvA a r).differentiableAt.mul (hg r j).differentiableAt) p] at h0
    have hterm : ∀ r : Index, coordPartial p (fun y => (g y)⁻¹ a r * g y r j) x =
        coordPartial p (fun y => (g y)⁻¹ a r) x * g x r j + (g x)⁻¹ a r * metricFirst g x p r j := fun r =>
      coordPartial_mul (fun y => (g y)⁻¹ a r) (fun y => g y r j) x
        (hinvA a r).differentiableAt (hg r j).differentiableAt p
    simp_rw [hterm, Finset.sum_add_distrib] at h0
    exact h0
  have hsum : (∑ j : Index,
        ((∑ r : Index, coordPartial p (fun y => (g y)⁻¹ a r) x * g x r j) +
         (∑ r : Index, (g x)⁻¹ a r * metricFirst g x p r j)) * (g x)⁻¹ j n) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hlin j, zero_mul]
  simp_rw [add_mul, Finset.sum_add_distrib] at hsum
  have hA : (∑ j : Index, (∑ r : Index, coordPartial p (fun y => (g y)⁻¹ a r) x * g x r j) * (g x)⁻¹ j n) =
      coordPartial p (fun y => (g y)⁻¹ a n) x := by
    calc _ = ∑ r : Index, coordPartial p (fun y => (g y)⁻¹ a r) x * (∑ j : Index, g x r j * (g x)⁻¹ j n) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Index, coordPartial p (fun y => (g y)⁻¹ a r) x * (if r = n then 1 else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            change (g x * (g x)⁻¹) r n = _
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
      _ = coordPartial p (fun y => (g y)⁻¹ a n) x := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hB : (∑ j : Index, (∑ r : Index, (g x)⁻¹ a r * metricFirst g x p r j) * (g x)⁻¹ j n) =
      ∑ r : Index, ∑ s : Index, (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hA, hB] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma d78b_ricci_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x c b := by
  have hric_tr : ∀ p q : Index,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x p q =
        ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a p q a := by
    intro p q
    unfold WaveMetricGeometry.ricci curvature
    calc ∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
            ∑ m : Index, g x d m * raisedCurvature g (ordinaryMetricInverse g) x a p q m
        = ∑ a : Index, ∑ m : Index,
            (∑ d : Index, (g x)⁻¹ a d * g x d m) *
              raisedCurvature g (ordinaryMetricInverse g) x a p q m := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by
            change (g x)⁻¹ a d * (g x d m * raisedCurvature g (ordinaryMetricInverse g) x a p q m) = _; ring
      _ = ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a p q a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmul : ∀ m : Index, (∑ d : Index, (g x)⁻¹ a d * g x d m) = if a = m then 1 else 0 := by
            intro m; change ((g x)⁻¹ * g x) a m = _
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
          simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hric_tr b c, hric_tr c b]
  have hinvA : ∀ i j, AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hconnA : ∀ p q m, AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y p q m) x := by
    intro p q m
    unfold connection ordinaryMetricInverse
    simp only [Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection]
    exact Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (hinvA m d).mul ((((analytic_coordPartial_at _ x (hg q d) p).add
        (analytic_coordPartial_at _ x (hg p d) q)).sub
        (analytic_coordPartial_at _ x (hg p q) d)).div analyticAt_const (by norm_num))
  have hsym_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i := hsym.eventually_nhds
  have hconn_sym_ev : ∀ᶠ y in 𝓝 x, ∀ p q m,
      connection g (ordinaryMetricInverse g) y p q m =
        connection g (ordinaryMetricInverse g) y q p m := by
    filter_upwards [hsym_ev] with y hy p q m
    unfold connection CoordinateCurvature.lowerConnection
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have hmf : metricFirst g y d p q = metricFirst g y d q p :=
      coordPartial_congr (hy.mono fun z hz => hz p q) d
    rw [hmf]; ring
  have hconn_sym := hconn_sym_ev.self_of_nhds
  have htr_ev : ∀ d : Index, (fun y => ∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℂ) * ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n := by
    intro d
    filter_upwards [hsym_ev] with y hy
    have hisy : ∀ i j, (g y)⁻¹ i j = (g y)⁻¹ j i := d78b_inv_symm hy.self_of_nhds
    have hmf : ∀ i p q, metricFirst g y i p q = metricFirst g y i q p := fun i p q =>
      coordPartial_congr (hy.mono fun z hz => hz p q) i
    have hswap : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y n a d) =
        ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y a d n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hisy a n, hmf n a d]
    have hzero : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
        (metricFirst g y a d n - metricFirst g y n a d)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    have hexp : (∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n) +
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
          (metricFirst g y a d n - metricFirst g y n a d)) := by
      simp only [connection, Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection, ordinaryMetricInverse]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by
        change (g y)⁻¹ a n * ((metricFirst g y a d n + metricFirst g y d a n - metricFirst g y n a d) / 2) = _; ring
    rw [hexp, hzero, mul_zero, add_zero]
  have hterm2_sym : (∑ a : Index, coordPartial b (fun y => connection g (ordinaryMetricInverse g) y a c a) x) =
      ∑ a : Index, coordPartial c (fun y => connection g (ordinaryMetricInverse g) y a b a) x := by
    have hcalc : ∀ p q : Index,
        (∑ a : Index, coordPartial p (fun y => connection g (ordinaryMetricInverse g) y a q a) x) =
        (1 / 2 : ℂ) * ((∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
            coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n)) := by
      intro p q
      rw [← coordPartial_finset_sum Finset.univ _ x (fun a _ => (hconnA a q a).differentiableAt) p,
        coordPartial_congr (htr_ev q) p]
      have htermA : ∀ a n : Index, AnalyticAt ℂ (fun y => (g y)⁻¹ a n * metricFirst g y q a n) x :=
        fun a n => (hinvA a n).mul (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q)
      have hcmul : coordPartial p (fun y => (1 / 2 : ℂ) * ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x =
          (1 / 2 : ℂ) * coordPartial p (fun y => ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x := by
        have h1 := coordPartial_mul (fun _ => (1 / 2 : ℂ))
          (fun y => ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x
          (differentiableAt_const _)
          (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt p
        rw [h1]; unfold coordPartial; simp
      rw [hcmul]
      congr 1
      rw [coordPartial_finset_sum Finset.univ _ x
        (fun a _ => (Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt) p]
      have hinner : ∀ a : Index,
          coordPartial p (fun y => ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x =
          (∑ n : Index, (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
        intro a
        rw [coordPartial_finset_sum Finset.univ _ x (fun n _ => (htermA a n).differentiableAt) p,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [coordPartial_mul (fun y => (g y)⁻¹ a n) (fun y => metricFirst g y q a n) x
          (hinvA a n).differentiableAt
          (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q).differentiableAt p,
          d78b_coordPartial_matInv g x hg hdet p a n]
        have hsum_neg : -(∑ r : Index, ∑ s : Index, (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n) *
              metricFirst g x q a n =
            -(∑ r : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
        rw [hsum_neg]
        change -(∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) +
          (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x = _; ring
      simp_rw [hinner, Finset.sum_sub_distrib]
    rw [hcalc b c, hcalc c b]
    congr 1
    have h1 : (∑ a : Index, ∑ n : Index, (g x)⁻¹ a n * coordPartial b (coordPartial c (fun y => g y a n)) x) =
        ∑ a : Index, ∑ n : Index, (g x)⁻¹ a n * coordPartial c (coordPartial b (fun y => g y a n)) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by
        rw [coordPartial_commute (fun y => g y a n) x (hg a n) b c]
    have h2 : (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n) =
        ∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x c r s * (g x)⁻¹ s n * metricFirst g x b a n := by
      have hisx : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := d78b_inv_symm hsym.self_of_nhds
      calc _ = ∑ a : Index, ∑ r : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ s : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ r a * metricFirst g x c a n * (g x)⁻¹ n s * metricFirst g x b r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hisx a r, hisx s n]; ring
    rw [h1, h2]
  unfold raisedCurvature
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y b c a) x) =
      ∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y c b a) x :=
    Finset.sum_congr rfl fun a _ => coordPartial_congr (hconn_sym_ev.mono fun y hy => hy b c a) a
  have ht3 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a * connection g (ordinaryMetricInverse g) x b c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a * connection g (ordinaryMetricInverse g) x c b n :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by rw [hconn_sym b c n]
  have ht4 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x b n a * connection g (ordinaryMetricInverse g) x a c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x c n a * connection g (ordinaryMetricInverse g) x a b n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hconn_sym a c n, hconn_sym b n a]; ring
  rw [ht1, hterm2_sym, ht3, ht4]

private lemma d78b_null_cone_scalar_metric (M : Matrix Index Index ℂ)
    (hsym : ∀ a b : Index, M a b = M b a)
    (hnull : ∀ u : MPt, metricPair FixedTangent.metric u u = 0 → metricPair M u u = 0) :
    M = M (0, 0) (1, 1) • FixedTangent.metric := by
  have hdiag : ∀ p : Index, M p p = 0 := by
    intro p
    have hnu : metricPair FixedTangent.metric (Pi.single p 1) (Pi.single p 1) = 0 := by
      rcases p with ⟨a, b⟩
      rw [d78b_metricPair_metric_expand]
      fin_cases a <;> fin_cases b <;> simp
    have hM := hnull (Pi.single p 1) hnu
    unfold metricPair at hM
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hM
  have hpair_add : ∀ p q : Index, metricPair M (Pi.single p 1 + Pi.single q 1) (Pi.single p 1 + Pi.single q 1) =
      2 * M p q := by
    intro p q
    unfold metricPair
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hsingle : ∀ a b : Index, dotProduct (Pi.single a (1 : ℂ)) (M.mulVec (Pi.single b 1)) = M a b := by
      intro a b
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsingle p p, hsingle p q, hsingle q p, hsingle q q, hdiag p, hdiag q, hsym q p]
    ring
  have hzero_off : ∀ p q : Index, p ≠ q →
      metricPair FixedTangent.metric (Pi.single p 1 + Pi.single q 1) (Pi.single p 1 + Pi.single q 1) = 0 →
      M p q = 0 := by
    intro p q _ hnu
    have h := hnull (Pi.single p 1 + Pi.single q 1) hnu
    rw [hpair_add] at h
    linear_combination h / 2
  have h00_01 : M (0, 0) (0, 1) = 0 := hzero_off (0, 0) (0, 1) (by decide) (by
    rw [d78b_metricPair_metric_expand]; simp)
  have h00_10 : M (0, 0) (1, 0) = 0 := hzero_off (0, 0) (1, 0) (by decide) (by
    rw [d78b_metricPair_metric_expand]; simp)
  have h11_01 : M (1, 1) (0, 1) = 0 := hzero_off (1, 1) (0, 1) (by decide) (by
    rw [d78b_metricPair_metric_expand]; simp)
  have h11_10 : M (1, 1) (1, 0) = 0 := hzero_off (1, 1) (1, 0) (by decide) (by
    rw [d78b_metricPair_metric_expand]; simp)
  have hall_one : M (0, 1) (1, 0) = -M (0, 0) (1, 1) := by
    let u : MPt := fun _ => 1
    have hnu : metricPair FixedTangent.metric u u = 0 := by
      rw [d78b_metricPair_metric_expand]; simp [u]
    have hM := hnull u hnu
    unfold metricPair at hM
    simp only [u, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      one_mul, mul_one, hdiag (0, 0), hdiag (0, 1), hdiag (1, 0), hdiag (1, 1),
      h00_01, h00_10, h11_01, h11_10, hsym (0, 1) (0, 0), hsym (1, 0) (0, 0),
      hsym (0, 1) (1, 1), hsym (1, 0) (1, 1), hsym (1, 1) (0, 0), hsym (1, 0) (0, 1)] at hM
    linear_combination hM / 2
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp only [Matrix.smul_apply, smul_eq_mul, FixedTangent.metric, FixedTangent.epsilonLower,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false, hdiag, h00_01, h00_10, h11_01, h11_10, hall_one,
      hsym (0, 1) (0, 0), hsym (1, 0) (0, 0), hsym (0, 1) (1, 1), hsym (1, 0) (1, 1),
      hsym (1, 1) (0, 0), hsym (1, 0) (0, 1)] <;>
    ring

private lemma d78b_einstein_of_null_ricci
    (hHitFam : T_4_2_family_hit_flow_data)
    (hProl : T_5_4_normal_tractor_prolongation_v1)
    (Λ : ℂ) (g : MetricField)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun x => g x a b) 0)
    (hgSym : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, g x a b = g x b a)
    (hg0 : g 0 = FixedTangent.metric)
    (hLam0 : normalProlongationLambda g (fun _ => 1) 0 = Λ)
    (hNullRic : ∀ᶠ x in 𝓝 (0 : MPt), ∀ k : MPt, metricPair (g x) k k = 0 →
      metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x)) k k = 0) :
    IsMarkedEinsteinGerm Λ g := by
  obtain ⟨ρ₀, R, T, F, γ, _, hRpos, _, hRlt, hHit⟩ := d78b_hit_flow_for_metric hHitFam g hgAn hgSym hg0
  have hgAnEv : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (hgAn a b).eventually_analyticAt
  have hScalarEv : ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x) ∧
      (∀ᶠ y in 𝓝 x, ∀ a b : Index, g y a b = g y b a) ∧
      (g x).det ≠ 0 ∧
      ∃ lamx : ℂ, ∀ a b : Index,
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x a b = lamx * g x a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hRpos, hgAnEv, hgSym.eventually_nhds, hNullRic]
      with x hxR hxgAn hxgSym hxNull
    have hdet : (g x).det ≠ 0 := (hHit.2.2.2.2.1 x (lt_trans (mem_ball_zero_iff.mp hxR) hRlt)).2.2
    have hForth : (F x).transpose * g x * F x = FixedTangent.metric :=
      (hHit.2.2.2.2.2.1.2 x hxR).2.1
    have hFdet : (F x).det ≠ 0 := by
      intro h0
      have hMdet : FixedTangent.metric.det ≠ 0 := by
        have h := congrArg Matrix.det FixedTangent.metric_mul_self
        rw [Matrix.det_mul, Matrix.det_one] at h
        intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
      have := congrArg Matrix.det hForth
      rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at this
      exact hMdet this.symm
    let RicMat : Matrix Index Index ℂ := Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x)
    let M : Matrix Index Index ℂ := (F x).transpose * RicMat * F x
    have hMsym : ∀ a b : Index, M a b = M b a := by
      have hRtr : RicMat.transpose = RicMat := Matrix.ext fun a b =>
        d78b_ricci_symm g x hxgAn hdet hxgSym b a
      have hMtr : M.transpose = M := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hRtr, Matrix.mul_assoc]
      intro a b; exact congrFun (congrFun hMtr b) a
    have hMnull : ∀ u : MPt, metricPair FixedTangent.metric u u = 0 → metricPair M u u = 0 := by
      intro u hu
      have hku : metricPair (g x) ((F x).mulVec u) ((F x).mulVec u) = 0 := by
        unfold metricPair at hu ⊢
        rw [← hForth, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hu
        exact hu
      have hR := hxNull ((F x).mulVec u) hku
      unfold metricPair M
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact hR
    have hMeq := d78b_null_cone_scalar_metric M hMsym hMnull
    let lamx : ℂ := M (0, 0) (1, 1)
    have hReq : RicMat = lamx • g x := by
      have h1 : (F x).transpose * RicMat * F x = (F x).transpose * (lamx • g x) * F x := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hForth]; exact hMeq
      have hFtr : ((F x).transpose).det ≠ 0 := by rw [Matrix.det_transpose]; exact hFdet
      have h2 := congrArg (fun A => ((F x).transpose)⁻¹ * A * (F x)⁻¹) h1
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet), Matrix.mul_one] at h2
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hFtr), Matrix.one_mul] at h2
      exact h2
    exact ⟨hxgAn, hxgSym, hdet, lamx, fun a b => by
      have := congrFun (congrFun hReq a) b
      simpa [RicMat] using this⟩
  -- For every `x` where `Ric_g x = lamx • g x`, compute `normalTraceFreeHessianSchouten g 1 x = 0`
  -- and `normalProlongationLambda g 1 x = lamx`!
  have hProlCalc : ∀ x : MPt, (g x).det ≠ 0 → (∀ a b : Index, g x a b = g x b a) →
      ∀ lamx : ℂ, (∀ a b : Index, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x a b = lamx * g x a b) →
      (∀ a b : Index, normalTraceFreeHessianSchouten g (fun _ => 1) x a b = 0) ∧
      normalProlongationLambda g (fun _ => 1) x = lamx := by
    intro x hdet hsym lamx hRic
    have hGrad0 : normalGradient g (fun _ => (1 : ℂ)) x = 0 := by
      unfold normalGradient
      have h0 : (fun i : Index => fderiv ℂ (fun _ : MPt => (1 : ℂ)) x (Pi.single i 1)) = 0 := by
        funext i; simp
      rw [h0, Matrix.mulVec_zero]
    have hGrad0_all : normalGradient g (fun _ => (1 : ℂ)) = fun _ => (0 : MPt) := by
      funext y; unfold normalGradient
      have h0 : (fun i : Index => fderiv ℂ (fun _ : MPt => (1 : ℂ)) y (Pi.single i 1)) = 0 := by
        funext i; simp
      rw [h0, Matrix.mulVec_zero]
    have hLap0 : normalLaplacian g (fun _ => (1 : ℂ)) x = 0 := by
      unfold normalLaplacian normalCovariantDerivative
      rw [hGrad0_all]
      simp [christoffelAction]
    have hHess0 : ∀ a b : Index, normalHessian g (fun _ => (1 : ℂ)) x a b = 0 := by
      intro a b
      unfold normalHessian coordPartial
      simp
    have hScal : WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = 4 * lamx := by
      unfold WaveMetricGeometry.scalarCurvature
      change ∑ b : Index, ∑ c : Index, (g x)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = 4 * lamx
      have hsum : (∑ b : Index, ∑ c : Index, (g x)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c) =
          lamx * ∑ b : Index, ∑ c : Index, (g x)⁻¹ b c * g x c b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [hRic b c, hsym b c]; ring
      rw [hsum]
      have htr : (∑ b : Index, ∑ c : Index, (g x)⁻¹ b c * g x c b) = (4 : ℂ) := by
        have hdiag : ∀ b : Index, (∑ c : Index, (g x)⁻¹ b c * g x c b) = 1 := by
          intro b; change ((g x)⁻¹ * g x) b b = 1
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply_eq]
        simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num
      rw [htr]; ring
    have hSch : ∀ a b : Index, normalSchouten g x a b = (lamx / 6) * g x a b := by
      intro a b
      simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten, hRic a b, hScal]
      ring
    have hSchTr : normalSchoutenTrace g x = 2 * lamx / 3 := by
      unfold normalSchoutenTrace normalSchoutenSharp
      simp only [Matrix.mul_apply, hSch]
      have hsum : (∑ i : Index, ∑ j : Index, (g x)⁻¹ i j * ((lamx / 6) * g x j i)) =
          (lamx / 6) * ∑ i : Index, ∑ j : Index, (g x)⁻¹ i j * g x j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have htr : (∑ i : Index, ∑ j : Index, (g x)⁻¹ i j * g x j i) = (4 : ℂ) := by
        have hdiag : ∀ i : Index, (∑ j : Index, (g x)⁻¹ i j * g x j i) = 1 := by
          intro i; change ((g x)⁻¹ * g x) i i = 1
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply_eq]
        simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num
      rw [htr]; ring
    refine ⟨fun a b => ?_, ?_⟩
    · unfold normalTraceFreeHessianSchouten
      rw [hHess0 a b, hSch a b, hLap0, hSchTr]
      ring
    · unfold normalProlongationLambda normalProlongationRho
      rw [hLap0, hSchTr, hGrad0]
      simp [metricPair]
      ring
  -- Shrink to an open ball `ball 0 r` where `fderiv (normalProlongationLambda g 1) = 0`, hence constant `= Λ`
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hScalarEv.eventually_nhds
  have hLamDiff : DifferentiableOn ℂ (normalProlongationLambda g (fun _ => 1)) (Metric.ball (0 : MPt) r) := by
    intro x hx
    have hxs := (hr_sub hx).self_of_nhds
    -- On `ball 0 r`, `normalProlongationLambda g 1 = (1/4) * scalarCurvature g (ordinaryMetricInverse g)` is analytic
    have hEqEv : normalProlongationLambda g (fun _ => 1) =ᶠ[𝓝 x]
        fun y => (1 / 4 : ℂ) * WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y := by
      filter_upwards [hr_sub hx] with y ⟨_, hySym, hydet, lam_y, hyRic⟩
      have h1 := (hProlCalc y hydet hySym.self_of_nhds lam_y hyRic).2
      have hScal : WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y = 4 * lam_y := by
        unfold WaveMetricGeometry.scalarCurvature
        change ∑ b : Index, ∑ c : Index, (g y)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = 4 * lam_y
        have hsum : (∑ b : Index, ∑ c : Index, (g y)⁻¹ b c * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c) =
            lam_y * ∑ b : Index, ∑ c : Index, (g y)⁻¹ b c * g y c b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hyRic b c, hySym.self_of_nhds b c]; ring
        rw [hsum]
        have htr : (∑ b : Index, ∑ c : Index, (g y)⁻¹ b c * g y c b) = (4 : ℂ) := by
          have hdiag : ∀ b : Index, (∑ c : Index, (g y)⁻¹ b c * g y c b) = 1 := by
            intro b; change ((g y)⁻¹ * g y) b b = 1
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hydet), Matrix.one_apply_eq]
          simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          norm_num
        rw [htr]; ring
      rw [h1, hScal]; ring
    have hinvA : ∀ a b : Index, AnalyticAt ℂ (fun y => (g y)⁻¹ a b) x :=
      fun a b => AnalyticMatrixInverse.analyticAt_inverse_component g hxs.1 hxs.2.2.1 a b
    have hconnA : ∀ p q m : Index, AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y p q m) x := by
      intro p q m; unfold connection ordinaryMetricInverse; simp only [Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection]
      exact Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hinvA m d).mul ((((analytic_coordPartial_at _ x (hxs.1 q d) p).add
          (analytic_coordPartial_at _ x (hxs.1 p d) q)).sub
          (analytic_coordPartial_at _ x (hxs.1 p q) d)).div analyticAt_const (by norm_num))
    have hcurvA : ∀ a b c m : Index, AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y a b c m) x := by
      intro a b c m; unfold raisedCurvature
      exact ((analytic_coordPartial_at _ x (hconnA b c m) a).sub
        (analytic_coordPartial_at _ x (hconnA a c m) b)).add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((hconnA a n m).mul (hconnA b c n)).sub ((hconnA b n m).mul (hconnA a c n)))
    have hricA : ∀ b c : Index, AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c) x := by
      intro b c; unfold WaveMetricGeometry.ricci curvature ordinaryMetricInverse
      exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          (hinvA a d).mul (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hxs.1 d m).mul (hcurvA a b c m))
    have hscA : AnalyticAt ℂ (fun y => (1 / 4 : ℂ) * WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x := by
      unfold WaveMetricGeometry.scalarCurvature ordinaryMetricInverse
      exact analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ => (hinvA b c).mul (hricA b c))
    exact (hscA.congr hEqEv.symm).differentiableAt.differentiableWithinAt
  have hDeriv0 : ∀ x ∈ Metric.ball (0 : MPt) r,
      fderivWithin ℂ (normalProlongationLambda g (fun _ => 1)) (Metric.ball (0 : MPt) r) x = 0 := by
    intro x hx
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    have hxs := (hr_sub hx).self_of_nhds
    have hTFev : ∀ᶠ y in 𝓝 x, ∀ a b : Index, normalTraceFreeHessianSchouten g (fun _ => 1) y a b = 0 := by
      filter_upwards [hr_sub hx] with y ⟨_, hySym, hydet, lam_y, hyRic⟩
      exact (hProlCalc y hydet hySym.self_of_nhds lam_y hyRic).1
    have hconst := (hProl.1 g (fun _ => 1) x hxs.1 hxs.2.2.1 hxs.2.1 analyticAt_const hTFev).2
    apply ContinuousLinearMap.ext; intro v; exact hconst v
  have hConstLam : ∀ x ∈ Metric.ball (0 : MPt) r, normalProlongationLambda g (fun _ => 1) x = Λ := by
    intro x hx
    have hDiffR : DifferentiableOn ℝ (normalProlongationLambda g (fun _ => 1)) (Metric.ball (0 : MPt) r) :=
      fun y hy => ((hLamDiff y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)).restrictScalars ℝ
        |>.differentiableWithinAt
    have hDeriv0R : ∀ y ∈ Metric.ball (0 : MPt) r,
        fderivWithin ℝ (normalProlongationLambda g (fun _ => 1)) (Metric.ball (0 : MPt) r) y = 0 := by
      intro y hy
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      have hC := hDeriv0 y hy
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy] at hC
      have hdC : HasFDerivAt (normalProlongationLambda g (fun _ => 1)) (0 : MPt →L[ℂ] ℂ) y := by
        rw [← hC]
        exact ((hLamDiff y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt
      exact (hdC.restrictScalars ℝ).fderiv
    have h := (convex_ball (0 : MPt) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hDiffR hDeriv0R hx
      (Metric.mem_ball_self hr_pos)
    rw [h, hLam0]
  refine ⟨hgAn, hgSym, hg0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr_pos] with x hx
  have hxs := (hr_sub hx).self_of_nhds
  obtain ⟨lamx, hRicx⟩ := hxs.2.2.2
  have hlam_eq : lamx = Λ := by
    rw [← (hProlCalc x hxs.2.2.1 hxs.2.1.self_of_nhds lamx hRicx).2, hConstLam x hx]
  intro b c
  rw [hRicx b c, hlam_eq]

/-! ### Part D: Shared Geodesic-Variation Setup, Master Schwarzian–Ricci, and Graph Existence -/

private lemma d78b_cauchyScreen_col00 (H : Matrix Index Index ℂ) (hdet : H.det ≠ 0) :
    cauchyScreenCoordinate H (H.col (0, 0)) = 0 := by
  funext l
  unfold cauchyScreenCoordinate
  have h1 : H⁻¹.mulVec (H.col (0, 0)) = Pi.single (0, 0) 1 := by
    have heq : H.col (0, 0) = H.mulVec (Pi.single (0, 0) 1) := by
      funext p; simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [h1]
  change Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ) ((1 : Fin 2), l) = 0
  have hne : ((1 : Fin 2), l) ≠ ((0 : Fin 2), (0 : Fin 2)) :=
    fun h => Fin.zero_ne_one (congrArg Prod.fst h).symm
  exact Pi.single_eq_of_ne (M := fun _ : Index => ℂ) hne (1 : ℂ)

private lemma d78b_matDeriv_one_eq (S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) (a b : Fin 2)
    (hD : DifferentiableAt ℂ S u) :
    matDeriv 1 S u a b = deriv (fun t => S t a b) u := by
  unfold matDeriv
  rw [Matrix.of_apply, iteratedDeriv_one]
  have h1 : HasDerivAt (fun t => S t a b) (deriv S u a b) u := by
    have hproj : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℂ => M a b)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a)) (S u) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).hasFDerivAt.comp (S u)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).hasFDerivAt
    exact hproj.comp_hasDerivAt u hD.hasDerivAt
  exact h1.deriv.symm

private lemma d78b_matDeriv_two_eq (S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) (a b : Fin 2)
    (hAn : AnalyticAt ℂ S u) :
    matDeriv 2 S u a b = deriv (fun t => deriv (fun s => S s a b) t) u := by
  unfold matDeriv
  rw [Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_one]
  have hEv : (fun t => deriv S t a b) =ᶠ[𝓝 u] fun t => deriv (fun s => S s a b) t := by
    filter_upwards [hAn.eventually_analyticAt] with t ht
    have h1 := d78b_matDeriv_one_eq S t a b ht.differentiableAt
    unfold matDeriv at h1
    rw [Matrix.of_apply, iteratedDeriv_one] at h1
    exact h1
  have hproj : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℂ => M a b)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a)) (deriv S u) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).hasFDerivAt.comp (deriv S u)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).hasFDerivAt
  have h2 := hproj.comp_hasDerivAt u hAn.deriv.differentiableAt.hasDerivAt
  have h2d : deriv (fun t => deriv S t a b) u = deriv (deriv S) u a b := h2.deriv
  rw [← h2d]
  exact hEv.deriv_eq

private lemma d78b_schwarzian_affine_scale (f : ℂ → ℂ) (u0 c0 lam : ℂ) (hlam : lam ≠ 0)
    (hf : AnalyticAt ℂ f u0) :
    scalarSchwarzian (fun u => lam⁻¹ * (f u - c0)) u0 = scalarSchwarzian f u0 := by
  have hd1 : deriv (fun u => lam⁻¹ * (f u - c0)) u0 = lam⁻¹ * deriv f u0 := by
    have h := ((hf.differentiableAt.hasDerivAt.sub_const c0).const_mul lam⁻¹)
    exact h.deriv
  have hd1_ev : deriv (fun u => lam⁻¹ * (f u - c0)) =ᶠ[𝓝 u0] fun u => lam⁻¹ * deriv f u := by
    filter_upwards [hf.eventually_analyticAt] with u hu
    exact ((hu.differentiableAt.hasDerivAt.sub_const c0).const_mul lam⁻¹).deriv
  have hd2_ev : iteratedDeriv 2 (fun u => lam⁻¹ * (f u - c0)) =ᶠ[𝓝 u0] fun u => lam⁻¹ * iteratedDeriv 2 f u := by
    filter_upwards [hd1_ev.eventually_nhds, hf.eventually_analyticAt] with u hu hfu
    have hu' : deriv (fun u => lam⁻¹ * (f u - c0)) =ᶠ[𝓝 u] fun u => lam⁻¹ * deriv f u := hu
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hu'.deriv_eq]
    exact (hfu.deriv.differentiableAt.hasDerivAt.const_mul lam⁻¹).deriv
  have hd2 : iteratedDeriv 2 (fun u => lam⁻¹ * (f u - c0)) u0 = lam⁻¹ * iteratedDeriv 2 f u0 :=
    hd2_ev.self_of_nhds
  have hd3 : iteratedDeriv 3 (fun u => lam⁻¹ * (f u - c0)) u0 = lam⁻¹ * iteratedDeriv 3 f u0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 2), hd2_ev.deriv_eq]
    have h2an : AnalyticAt ℂ (iteratedDeriv 2 f) u0 := by
      have heq : iteratedDeriv 2 f = deriv (deriv f) := by funext u; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact hf.deriv.deriv
    exact (h2an.differentiableAt.hasDerivAt.const_mul lam⁻¹).deriv
  unfold scalarSchwarzian
  rw [hd1, hd2, hd3]
  have hli : lam⁻¹ ≠ 0 := inv_ne_zero hlam
  rw [mul_div_mul_left _ _ hli, mul_div_mul_left _ _ hli]

private lemma d78b_linear_det_ne_zero_of_wronskian
    (X X' Z Z' S : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (_hSym : S.transpose = S) (hXZ : X * S = Z)
    (hW1 : X.transpose * Z' - X'.transpose * Z = c • 1)
    (hW2 : X.transpose * X' = X'.transpose * X) :
    X.det ≠ 0 ∧ S = X⁻¹ * Z := by
  have hdet : X.det ≠ 0 := by
    by_contra h0
    have hnotinj : ¬ Function.Injective X.mulVec := by
      intro hinj
      have hker : LinearMap.ker X.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hsur : Function.Surjective X.mulVecLin :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
      let e := LinearEquiv.ofBijective X.mulVecLin ⟨hinj, hsur⟩
      have hmul : X * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        ext i j
        have h1 : X.mulVec (e.symm (Pi.single (M := fun _ : Fin 2 => ℂ) j (1 : ℂ))) i =
            (Pi.single (M := fun _ : Fin 2 => ℂ) j (1 : ℂ)) i :=
          congrFun (e.apply_symm_apply (Pi.single (M := fun _ : Fin 2 => ℂ) j (1 : ℂ))) i
        simp only [Matrix.mul_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap, Matrix.one_apply]
        simpa only [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd
    have hker_ne : LinearMap.ker X.mulVecLin ≠ ⊥ := by
      intro hbot; exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hXa : X.mulVec a = 0 := ha_ker
    have haX : Matrix.vecMul a X.transpose = 0 := by
      rw [Matrix.vecMul_transpose]; exact hXa
    -- Multiply `Xᵀ Z' - X'ᵀ Z = c • 1` on left by `aᵀ`: `- aᵀ X'ᵀ Z = c • aᵀ`,
    -- and `aᵀ X'ᵀ Z = aᵀ X'ᵀ X S = aᵀ Xᵀ X' S = 0`, contradiction!
    have hvec : Matrix.vecMul a (X.transpose * Z' - X'.transpose * Z) = c • a := by
      rw [hW1, Matrix.vecMul_smul, Matrix.vecMul_one]
    have hLHS : Matrix.vecMul a (X.transpose * Z' - X'.transpose * Z) = 0 := by
      rw [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, haX, Matrix.zero_vecMul, zero_sub,
        ← hXZ, ← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, ← Matrix.vecMul_vecMul,
        ← Matrix.vecMul_vecMul, haX, Matrix.zero_vecMul, Matrix.zero_vecMul, neg_zero]
    rw [hLHS] at hvec
    have ha0 : a = 0 := (smul_eq_zero.mp hvec.symm).resolve_left hc
    exact ha_ne ha0
  refine ⟨hdet, ?_⟩
  have h1 := congrArg (X⁻¹ * ·) hXZ
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul] at h1
  exact h1

private lemma d78b_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.prodMk hg using 1
  apply ContinuousLinearMap.ext; intro c; simp

private lemma d78b_atlasCoord_overlap {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma d78b_atlasInChart_of_trans {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {j i : ι} (hj : AtlasInChart O p j) (hji : atlasCoord phi p j ∈ O j i) :
    AtlasInChart O p i ∧ phi j i (atlasCoord phi p j) = atlasCoord phi p i :=
  hAt.2.2.2.2.2.2.1 p.1 j i p.2 hj hji

private lemma d78b_atlasCoord_mem_U {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i : ι} (hi : AtlasInChart O p i) :
    atlasCoord phi p i ∈ U i :=
  (hAt.2.1 i p.1).2 (hAt.2.2.2.2.1 p.1 i hi)

/-- Shared geodesic-variation setup along a `τ`-scaled `q`-fiber at `(x0, z0)` in chart `i`. -/
private lemma d78b_local_jacobi_variation
    (hGeoUniq : T_4_2_geodesic_unique)
    (hNullFrame : T_5_3_initial_sky_null_frame)
    (hJointJac : T_5_3_joint_metric_jacobi_realization)
    (hCovJac : T_5_3_geodesic_covariant_jacobi)
    (hScrOde : T_5_3_cauchy_screen_jacobi_ode)
    (hScrPair : T_5_3_metric_pair_in_one_screen)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (g : MetricField)
    (ρ₀ R T : ℝ) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (hHit : IsHitFlowData g F γ ρ₀ R 5 T)
    (Wgeo : Set MPt) (hWgeoOpen : IsOpen Wgeo) (hWgeoSub : Wgeo ⊆ Metric.ball (0 : MPt) R)
    (hWgeoGeo : ∀ x0 ∈ Wgeo, ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
      (D : Set ℂ) (u0 : ℂ), IsOpen D → u0 ∈ D → gamma u0 = x0 →
      DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
      (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
        atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
      ∀ lam : ℂ, lam ≠ 0 →
        (∀ u ∈ D, C.tau (gamma u) ab1 ab2 (z u) i = C.tau (gamma u0) ab1 ab2 (z u0) i + lam * (u - u0)) →
        metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
        HasDerivAt (deriv gamma) (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0)
    (hWgeoRec : ∀ x0 ∈ Wgeo, (∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x0) ∧
      (∀ a b : Index, g x0 a b = g x0 b a) ∧ (g x0).det ≠ 0 ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x0, z) (v, w) = 0 →
          ∀ u : MPt, metricPair (g x0) v u = affineVerticalPairing C x0 ab1 ab2 z i v w u) ∧
      IsSkyAt C.O C.phi C.alpha C.c C.Q x0)
    (Wloc : Set MPt) (hWlocSub : Wloc ⊆ Wgeo)
    (hWlocInv : ∀ x ∈ Wloc, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
      let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
      let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
      (∀ k : Fin 5, AnalyticAt ℂ (fun y => q y k) (x, z)) ∧
      AnalyticAt ℂ tauF (x, z) ∧
      ∃ e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ),
        (x, z) ∈ e.source ∧ (∀ y, e y = jA y) ∧
        ContDiffAt ℂ 2 e (x, z) ∧ ContDiffAt ℂ 2 e.symm (jA (x, z)) ∧
        (∀ p : Index, AnalyticAt ℂ (fun u => (e.symm u).1 p) (jA (x, z))) ∧
        AnalyticAt ℂ (fun u => (e.symm u).2.1) (jA (x, z)) ∧
        AnalyticAt ℂ (fun u => (e.symm u).2.2) (jA (x, z)))
    (W_inc : Set MPt) (hW_incSub : Wloc ⊆ W_inc)
    (hWhol : ∀ a b, IsAtlasHolOn C.O C.phi (W_inc ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => C.Q y.1 a b y.2))
    (x0 : MPt) (hx0 : x0 ∈ Wloc) (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι)
    (hi0 : AtlasInChart C.O (C.Q x0 ab1 ab2 z0) i) :
    let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
    let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
    let zc : Fin 5 → ℂ := q (x0, z0)
    let tau0 : ℂ := tauF (x0, z0)
    ∃ (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)) (lam : ℂ) (δ : ℝ)
      (H : ℂ → Matrix Index Index ℂ),
      (x0, z0) ∈ e.source ∧ (∀ y, e y = (q y, tauF y)) ∧
      lam ≠ 0 ∧ 0 < δ ∧ δ ≤ T ∧
      let xVar : (Fin 5 → ℂ) → ℂ → MPt := fun y t => (e.symm (y, tau0 + lam * t)).1
      let zVar : (Fin 5 → ℂ) → ℂ → ℂ × ℂ := fun y t => (e.symm (y, tau0 + lam * t)).2
      let γ_t : ℂ → MPt := fun t => xVar zc t
      let k0 : MPt := deriv γ_t 0
      k0 ≠ 0 ∧ ‖k0‖ < 5 ∧ metricPair (g x0) k0 k0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) δ,
        (γ_t t, zVar zc t) ∈ e.source ∧ γ_t t ∈ Wgeo ∧
        AtlasInChart C.O (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i ∧
        q (γ_t t, zVar zc t) = zc ∧ tauF (γ_t t, zVar zc t) = tau0 + lam * t ∧
        γ_t t = γ x0 k0 t ∧
        (H t).col (0, 0) = deriv γ_t t ∧ (H t).det ≠ 0 ∧
        (H t).transpose * g (γ_t t) * H t =
          Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0)) ∧
      (∀ a b : Index, AnalyticOnNhd ℂ (fun t => H t a b) (Metric.ball (0 : ℂ) δ)) ∧
      DifferentiableOn ℂ (zVar zc) (Metric.ball (0 : ℂ) δ) ∧
      (∀ v : Fin 5 → ℂ,
        let J : ℂ → MPt := fun t => fderiv ℂ (fun y => xVar y t) zc v
        let B : ℂ → MPt := fun t => fderiv ℂ (fun y => deriv (xVar y) t) zc v +
          christoffelAction g (γ_t t) (J t) (deriv γ_t t)
        let pos : ℂ → Fin 2 → ℂ := fun t => cauchyScreenCoordinate (H t) (J t)
        let vel : ℂ → Fin 2 → ℂ := fun t => cauchyScreenCoordinate (H t) (B t)
        AnalyticOnNhd ℂ pos (Metric.ball (0 : ℂ) δ) ∧
        AnalyticOnNhd ℂ vel (Metric.ball (0 : ℂ) δ) ∧
        (C.alpha i zc v = 0 → ∀ t ∈ Metric.ball (0 : ℂ) δ,
          let R_t := opticalScreenCurvature g (γ_t t) (deriv γ_t t) ((H t).col ∘ fun l => (1, l))
          HasDerivAt pos (vel t) t ∧ HasDerivAt vel (-(R_t.mulVec (pos t))) t) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ w : ℂ × ℂ,
          v = fderiv ℂ (fun z' => q (γ_t t, z')) (zVar zc t) w → pos t = 0)) ∧
      (∀ u v : Fin 5 → ℂ, C.alpha i zc u = 0 → C.alpha i zc v = 0 → ∀ t ∈ Metric.ball (0 : ℂ) δ,
        let Ju := fderiv ℂ (fun y => xVar y t) zc u
        let Jv := fderiv ℂ (fun y => xVar y t) zc v
        let Bu := fderiv ℂ (fun y => deriv (xVar y) t) zc u + christoffelAction g (γ_t t) Ju (deriv γ_t t)
        let Bv := fderiv ℂ (fun y => deriv (xVar y) t) zc v + christoffelAction g (γ_t t) Jv (deriv γ_t t)
        lam * formDeriv (C.alpha i) zc u v =
          dotProduct (cauchyScreenCoordinate (H t) Bu) (cauchyScreenCoordinate (H t) Jv) -
          dotProduct (cauchyScreenCoordinate (H t) Bv) (cauchyScreenCoordinate (H t) Ju)) := by
  intro q tauF zc tau0
  obtain ⟨hqAn, htauAn, e, hsrc, heq, hcd, hsymm_cd, hsymm1An, hsymm21An, hsymm22An⟩ :=
    hWlocInv x0 hx0 ab1 ab2 z0 i hi0
  let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
  have heq' : ∀ y, e y = jA y := heq
  have hqAnV : AnalyticAt ℂ q (x0, z0) := d78b_analyticAt_pi hqAn
  have hjAAn : AnalyticAt ℂ jA (x0, z0) := hqAnV.prod htauAn
  have hsymmAn : AnalyticAt ℂ e.symm (zc, tau0) :=
    (d78b_analyticAt_pi hsymm1An).prod (hsymm21An.prod hsymm22An)
  have hsymm1AnV : AnalyticAt ℂ (fun u => (e.symm u).1) (zc, tau0) := d78b_analyticAt_pi hsymm1An
  have htgt0 : (zc, tau0) ∈ e.target := by
    have h0 : (zc, tau0) = e (x0, z0) := (heq' (x0, z0)).symm
    rw [h0]; exact e.map_source hsrc
  have hleft0 : e.symm (zc, tau0) = (x0, z0) := by
    have h0 : (zc, tau0) = e (x0, z0) := (heq' (x0, z0)).symm
    rw [h0]; exact e.left_inv hsrc
  -- Show `vUnit := d(e.symm.1)_{(zc,tau0)}(0, 1) ≠ 0`
  let vwUnit : MPt × (ℂ × ℂ) := fderiv ℂ e.symm (zc, tau0) (0, 1)
  have hfd_unit : fderiv ℂ jA (x0, z0) vwUnit = (0, 1) := by
    have hcomp_id : (jA ∘ e.symm) =ᶠ[𝓝 (zc, tau0)] id := by
      filter_upwards [e.open_target.mem_nhds htgt0] with u hu
      show jA (e.symm u) = u
      rw [← heq' (e.symm u)]; exact e.right_inv hu
    have h1 : fderiv ℂ (jA ∘ e.symm) (zc, tau0) (0, 1) = (0, 1) := by
      rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
    have h2 := fderiv_comp (zc, tau0) (by rw [hleft0]; exact hjAAn.differentiableAt) hsymmAn.differentiableAt
    rw [hleft0] at h2; rw [h2] at h1; exact h1
  have hvUnit_ne : vwUnit.1 ≠ 0 := by
    intro hv0
    have hjA_fd : fderiv ℂ jA (x0, z0) = (fderiv ℂ q (x0, z0)).prod (fderiv ℂ tauF (x0, z0)) :=
      (hqAnV.differentiableAt.hasFDerivAt.prodMk htauAn.differentiableAt.hasFDerivAt).fderiv
    rw [hjA_fd] at hfd_unit
    have hq0 : fderiv ℂ q (x0, z0) vwUnit = 0 := congrArg Prod.fst hfd_unit
    have ht1 : fderiv ℂ tauF (x0, z0) vwUnit = 1 := congrArg Prod.snd hfd_unit
    have hw0 : vwUnit.2 = 0 := by
      have h1 : HasFDerivAt (fun z' : ℂ × ℂ => (x0, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) z0 :=
        (hasFDerivAt_const x0 z0).prodMk (hasFDerivAt_id z0)
      have h3 : fderiv ℂ (fun z' => q (x0, z')) z0 vwUnit.2 = fderiv ℂ q (x0, z0) (0, vwUnit.2) :=
        congrArg (fun f => f vwUnit.2) (hqAnV.differentiableAt.hasFDerivAt.comp z0 h1).fderiv
      have hvw_eq : ((0 : MPt), vwUnit.2) = vwUnit := Prod.ext hv0.symm rfl
      rw [hvw_eq] at h3
      have hq0' : fderiv ℂ (fun z' => q (x0, z')) z0 vwUnit.2 = 0 := h3.trans hq0
      have hinj := (hWgeoRec x0 (hWlocSub hx0)).2.2.2.2.2.1.2 ab1 ab2 z0 i hi0
      exact hinj (hq0'.trans (map_zero _).symm)
    have hvw0 : vwUnit = 0 := Prod.ext hv0 hw0
    rw [hvw0, map_zero] at ht1
    exact zero_ne_one ht1
  -- Pick `lam` so that `k0 = lam • vwUnit.1` has `0 < ‖k0‖ < 1 < 5`
  let lam : ℂ := ((‖vwUnit.1‖ + 1 : ℝ) : ℂ)⁻¹
  have hden_pos : (0 : ℝ) < ‖vwUnit.1‖ + 1 := by linarith [norm_nonneg vwUnit.1]
  have hlam_ne : lam ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos))
  let xVar : (Fin 5 → ℂ) → ℂ → MPt := fun y t => (e.symm (y, tau0 + lam * t)).1
  let zVar : (Fin 5 → ℂ) → ℂ → ℂ × ℂ := fun y t => (e.symm (y, tau0 + lam * t)).2
  let γ_t : ℂ → MPt := fun t => xVar zc t
  let k0 : MPt := deriv γ_t 0
  have hPairAn : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => e.symm (p.1, tau0 + lam * p.2)) (zc, 0) := by
    have hmap : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => (p.1, tau0 + lam * p.2)) (zc, 0) :=
      analyticAt_fst.prod (analyticAt_const.add (analyticAt_const.mul analyticAt_snd))
    have h0 : (zc, tau0 + lam * (0 : ℂ)) = (zc, tau0) := by simp
    exact hsymmAn.comp_of_eq hmap h0
  have hk0_eq : k0 = lam • vwUnit.1 := by
    have hlin : HasDerivAt (fun t : ℂ => (zc, tau0 + lam * t)) ((0 : Fin 5 → ℂ), lam) 0 :=
      d78b_hasDerivAt_prodMk (hasDerivAt_const 0 zc)
        (((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0 |>.congr_deriv (mul_one lam))
    have h0 : (zc, tau0 + lam * (0 : ℂ)) = (zc, tau0) := by simp
    have hfd1 : HasFDerivAt (fun u => (e.symm u).1)
        ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).comp (fderiv ℂ e.symm (zc, tau0))) (zc, tau0 + lam * 0) := by
      rw [h0]; exact (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (zc, tau0) hsymmAn.differentiableAt.hasFDerivAt
    have hd := hfd1.comp_hasDerivAt (0 : ℂ) hlin
    have hsm : ((0 : Fin 5 → ℂ), lam) = lam • ((0 : Fin 5 → ℂ), (1 : ℂ)) := Prod.ext (by simp) (by simp)
    have hval : ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).comp (fderiv ℂ e.symm (zc, tau0))) (0, lam) = lam • vwUnit.1 := by
      rw [hsm, map_smul]; rfl
    rw [hval] at hd
    exact hd.deriv
  have hk0_ne : k0 ≠ 0 := by rw [hk0_eq]; exact smul_ne_zero hlam_ne hvUnit_ne
  have hk0_norm : ‖k0‖ < 5 := by
    rw [hk0_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hden_pos)]
    have hlt1 : (‖vwUnit.1‖ + 1)⁻¹ * ‖vwUnit.1‖ < 1 := by
      rw [inv_mul_lt_iff₀ hden_pos]; linarith
    linarith
  -- Find a small polydisc `ball zc r_y × ball 0 δ` where `e.symm(y, tau0 + lam * t)` stays in `e.source`,
  -- `Wgeo`, chart `i`, `AnalyticAt e.symm`, and `‖deriv (xVar y) 0‖ < 5`
  have hChartEv : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (zc, (0 : ℂ)),
      AtlasInChart C.O (C.Q (xVar p.1 p.2) ab1 ab2 (zVar p.1 p.2)) i := by
    obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x0, z0) ⟨hW_incSub hx0, Set.mem_univ z0⟩
    have hmemJI : atlasCoord C.phi (C.Q x0 ab1 ab2 z0) j ∈ C.O j i :=
      (d78b_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi0).1
    have hcont : ContinuousAt (fun p : (Fin 5 → ℂ) × ℂ => e.symm (p.1, tau0 + lam * p.2)) (zc, 0) :=
      hPairAn.continuousAt
    have htend : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => e.symm (p.1, tau0 + lam * p.2)) (𝓝 (zc, 0)) (𝓝 (x0, z0)) := by
      have h0 : e.symm (zc, tau0 + lam * 0) = (x0, z0) := by simp [hleft0]
      rw [← h0]; exact hcont.tendsto
    filter_upwards [htend.eventually hNearJ,
      htend.eventually (hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI))]
      with p hp1 hp2
    exact (d78b_atlasInChart_of_trans hInc.1 hp1 hp2).1
  have hMapCont : ContinuousAt (fun p : (Fin 5 → ℂ) × ℂ => (p.1, tau0 + lam * p.2)) (zc, 0) :=
    continuousAt_fst.prodMk (continuousAt_const.add (continuousAt_const.mul continuousAt_snd))
  have hMapTend : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => (p.1, tau0 + lam * p.2)) (𝓝 (zc, 0)) (𝓝 (zc, tau0)) := by
    have h0 : (zc, tau0 + lam * (0 : ℂ)) = (zc, tau0) := by simp
    rw [← h0]; exact hMapCont.tendsto
  have hXVarCont : ContinuousAt (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (zc, 0) :=
    continuousAt_fst.comp hPairAn.continuousAt
  have hXVarTend : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (𝓝 (zc, 0)) (𝓝 x0) := by
    have h0 : xVar zc 0 = x0 := by
      change (e.symm (zc, tau0 + lam * 0)).1 = x0
      simp [hleft0]
    rw [← h0]; exact hXVarCont.tendsto
  have hDerivAn_all : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => fderiv ℂ (fun p' : (Fin 5 → ℂ) × ℂ => xVar p'.1 p'.2) p (0, 1)) (zc, 0) :=
    d78b_analyticAt_fderiv_apply (analyticAt_fst.comp_of_eq hPairAn rfl) (0, 1)
  have hDeriv0_eq : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (zc, (0 : ℂ)),
      deriv (xVar p.1) p.2 = fderiv ℂ (fun p' : (Fin 5 → ℂ) × ℂ => xVar p'.1 p'.2) p (0, 1) := by
    filter_upwards [(analyticAt_fst.comp_of_eq hPairAn rfl).eventually_analyticAt] with p hp
    have h1 : HasDerivAt (fun t : ℂ => (p.1, t)) ((0 : Fin 5 → ℂ), (1 : ℂ)) p.2 :=
      d78b_hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
  have hAllEv : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (zc, (0 : ℂ)),
      (p.1, tau0 + lam * p.2) ∈ e.target ∧
      xVar p.1 p.2 ∈ Wgeo ∧
      AtlasInChart C.O (C.Q (xVar p.1 p.2) ab1 ab2 (zVar p.1 p.2)) i ∧
      AnalyticAt ℂ (fun p' : (Fin 5 → ℂ) × ℂ => e.symm (p'.1, tau0 + lam * p'.2)) p ∧
      AnalyticAt ℂ (fun u => e.symm u) (p.1, tau0 + lam * p.2) ∧
      ‖deriv (xVar p.1) p.2‖ < 5 ∧
      AnalyticAt ℂ q (xVar p.1 p.2, zVar p.1 p.2) ∧
      AnalyticAt ℂ tauF (xVar p.1 p.2, zVar p.1 p.2) := by
    have hNormEv : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (zc, (0 : ℂ)), ‖deriv (xVar p.1) p.2‖ < 5 := by
      have h0 : fderiv ℂ (fun p' : (Fin 5 → ℂ) × ℂ => xVar p'.1 p'.2) (zc, 0) (0, 1) = k0 :=
        hDeriv0_eq.self_of_nhds.symm
      have hlt : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (zc, (0 : ℂ)),
          ‖fderiv ℂ (fun p' : (Fin 5 → ℂ) × ℂ => xVar p'.1 p'.2) p (0, 1)‖ < 5 := by
        have hlt0 : ‖fderiv ℂ (fun p' : (Fin 5 → ℂ) × ℂ => xVar p'.1 p'.2) (zc, 0) (0, 1)‖ < 5 := by
          rw [h0]; exact hk0_norm
        exact hDerivAn_all.continuousAt.norm.eventually (gt_mem_nhds hlt0)
      filter_upwards [hlt, hDeriv0_eq] with p hp heqP
      rwa [heqP]
    have htend0 : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => e.symm (p.1, tau0 + lam * p.2)) (𝓝 (zc, 0)) (𝓝 (x0, z0)) := by
      have h0 : e.symm (zc, tau0 + lam * 0) = (x0, z0) := by simp [hleft0]
      rw [← h0]; exact hPairAn.continuousAt.tendsto
    filter_upwards [hMapTend.eventually (e.open_target.mem_nhds htgt0),
      hXVarTend.eventually (hWgeoOpen.mem_nhds (hWlocSub hx0)),
      hChartEv, hPairAn.eventually_analyticAt, hMapTend.eventually hsymmAn.eventually_analyticAt, hNormEv,
      htend0.eventually hqAnV.eventually_analyticAt, htend0.eventually htauAn.eventually_analyticAt]
      with p h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp hAllEv
  have hTpos : 0 < T := by linarith [hHit.1, hHit.2.1]
  let δ : ℝ := min (r0 / 2) T
  have hδ_pos : 0 < δ := lt_min (by linarith) hTpos
  have hδ_le_T : δ ≤ T := min_le_right _ _
  have hPoly : ∀ y ∈ Metric.ball zc (r0 / 2), ∀ t ∈ Metric.ball (0 : ℂ) δ,
      (y, t) ∈ Metric.ball (zc, (0 : ℂ)) r0 := by
    intro y hy t ht
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans (Metric.mem_ball.mp hy) (by linarith),
      lt_of_lt_of_le (Metric.mem_ball.mp ht) (le_trans (min_le_left _ _) (by linarith))⟩
  -- For EVERY `y ∈ ball zc (r0/2)` and `t ∈ ball 0 δ`, `xVar y t = γ (xVar y 0) (deriv (xVar y) 0) t`!
  have hVar_geodesic : ∀ y ∈ Metric.ball zc (r0 / 2), ∀ t ∈ Metric.ball (0 : ℂ) δ,
      xVar y t = γ (xVar y 0) (deriv (xVar y) 0) t := by
    intro y hy
    have h0mem := hr0_sub (hPoly y hy 0 (Metric.mem_ball_self hδ_pos))
    have hx_norm : ‖xVar y 0‖ < R := mem_ball_zero_iff.mp (hWgeoSub h0mem.2.1)
    have hk_norm : ‖deriv (xVar y) 0‖ < 5 := h0mem.2.2.2.2.2.1
    have hgam1_diff : DifferentiableOn ℂ (xVar y) (Metric.ball (0 : ℂ) δ) := fun t ht =>
      ((analyticAt_fst.comp_of_eq (hr0_sub (hPoly y hy t ht)).2.2.2.1 rfl).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hz1_diff : DifferentiableOn ℂ (zVar y) (Metric.ball (0 : ℂ) δ) := fun t ht =>
      ((analyticAt_snd.comp_of_eq (hr0_sub (hPoly y hy t ht)).2.2.2.1 rfl).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hgam2_diff : DifferentiableOn ℂ (γ (xVar y 0) (deriv (xVar y) 0)) (Metric.ball (0 : ℂ) δ) := by
      intro t ht
      have hdom : (xVar y 0, deriv (xVar y) 0, t) ∈ flowDom R 5 T :=
        ⟨hx_norm, hk_norm, lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T⟩
      have hAn := (hHit.2.2.2.2.2.2.2.2.2.1 (xVar y 0, deriv (xVar y) 0, t) hdom).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
      exact hAn.differentiableAt.differentiableWithinAt
    have hInD : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        AtlasInChart C.O (C.Q (xVar y t) ab1 ab2 (zVar y t)) i ∧
        atlasCoord C.phi (C.Q (xVar y t) ab1 ab2 (zVar y t)) i = y := by
      intro t ht
      have hp := hr0_sub (hPoly y hy t ht)
      have hright := e.right_inv hp.1
      rw [heq' (e.symm (y, tau0 + lam * t))] at hright
      exact ⟨hp.2.2.1, congrArg Prod.fst hright⟩
    have htauD : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        C.tau (xVar y t) ab1 ab2 (zVar y t) i = tau0 + lam * t := by
      intro t ht
      have hp := hr0_sub (hPoly y hy t ht)
      have hright := e.right_inv hp.1
      rw [heq' (e.symm (y, tau0 + lam * t))] at hright
      exact congrArg Prod.snd hright
    have hOde1 : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        ‖xVar y t‖ < ρ₀ ∧ HasDerivAt (deriv (xVar y)) (-christoffelAction g (xVar y t) (deriv (xVar y) t) (deriv (xVar y) t)) t := by
      intro t ht
      have hp := hr0_sub (hPoly y hy t ht)
      have hnorm : ‖xVar y t‖ < ρ₀ := lt_trans (mem_ball_zero_iff.mp (hWgeoSub hp.2.1)) hHit.2.2.1
      have hgeo := hWgeoGeo (xVar y t) hp.2.1 i y ab1 ab2 (xVar y) (zVar y) (Metric.ball 0 δ) t
        Metric.isOpen_ball ht rfl hgam1_diff hz1_diff hInD lam hlam_ne
        (fun s hs => by rw [htauD s hs, htauD t ht]; ring)
      exact ⟨hnorm, hgeo.2⟩
    have hOde2 : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        ‖γ (xVar y 0) (deriv (xVar y) 0) t‖ < ρ₀ ∧
        HasDerivAt (deriv (γ (xVar y 0) (deriv (xVar y) 0)))
          (-christoffelAction g (γ (xVar y 0) (deriv (xVar y) 0) t)
            (deriv (γ (xVar y 0) (deriv (xVar y) 0)) t)
            (deriv (γ (xVar y 0) (deriv (xVar y) 0)) t)) t := by
      intro t ht
      have hltT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T
      exact ⟨hHit.2.2.2.2.2.2.2.2.1 (xVar y 0) (deriv (xVar y) 0) t hx_norm hk_norm hltT,
        (hHit.2.2.2.2.2.2.1.2 (xVar y 0) (deriv (xVar y) 0) hx_norm hk_norm).2.2 t hltT⟩
    have hflow := hHit.2.2.2.2.2.2.1.2 (xVar y 0) (deriv (xVar y) 0) hx_norm hk_norm
    exact hGeoUniq g ρ₀ (Metric.ball 0 δ) (xVar y) (γ (xVar y 0) (deriv (xVar y) 0)) 0
      (fun w hw => ⟨(hHit.2.2.2.2.1 w hw).1, (hHit.2.2.2.2.1 w hw).2.2⟩)
      Metric.isOpen_ball (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ_pos)
      hgam1_diff hgam2_diff hOde1 hOde2 hflow.1.symm hflow.2.1.symm
  -- Nullity of `k0`
  have hNull0 : metricPair (g x0) k0 k0 = 0 := by
    have h0mem := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) 0 (Metric.mem_ball_self hδ_pos))
    have hgam1_diff : DifferentiableOn ℂ γ_t (Metric.ball (0 : ℂ) δ) := fun t ht =>
      ((analyticAt_fst.comp_of_eq (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.2.2.1 rfl).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hz1_diff : DifferentiableOn ℂ (zVar zc) (Metric.ball (0 : ℂ) δ) := fun t ht =>
      ((analyticAt_snd.comp_of_eq (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.2.2.1 rfl).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hInD : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        AtlasInChart C.O (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i ∧
        atlasCoord C.phi (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i = zc := by
      intro t ht
      have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
      have hright := e.right_inv hp.1
      rw [heq' (e.symm (zc, tau0 + lam * t))] at hright
      exact ⟨hp.2.2.1, congrArg Prod.fst hright⟩
    have htauD : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        C.tau (γ_t t) ab1 ab2 (zVar zc t) i = tau0 + lam * t := by
      intro t ht
      have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
      have hright := e.right_inv hp.1
      rw [heq' (e.symm (zc, tau0 + lam * t))] at hright
      exact congrArg Prod.snd hright
    have hx0eq : γ_t 0 = x0 := by
      change (e.symm (zc, tau0 + lam * 0)).1 = x0; simp [hleft0]
    have hgeo := hWgeoGeo x0 (hWlocSub hx0) i zc ab1 ab2 γ_t (zVar zc) (Metric.ball 0 δ) 0
      Metric.isOpen_ball (Metric.mem_ball_self hδ_pos) hx0eq hgam1_diff hz1_diff hInD lam hlam_ne
      (fun s hs => by rw [htauD s hs, htauD 0 (Metric.mem_ball_self hδ_pos)]; ring)
    simpa [hx0eq, k0] using hgeo.1
  -- Build parallel null frame `H` along `γ x0 k0` via `d78b_extend_null_frame` + `hJointJac`
  have hx0_ltR : ‖x0‖ < R := mem_ball_zero_iff.mp (hWgeoSub (hWlocSub hx0))
  obtain ⟨B0, hB0col, hB0det, hB0gram⟩ := d78b_extend_null_frame hNullFrame (g x0) (F x0)
    (hHit.2.2.2.2.2.1.2 x0 (mem_ball_zero_iff.mpr hx0_ltR)).2.1 k0 hk0_ne hNull0
  obtain ⟨Hfam, hHAn, hHprop, _⟩ := hJointJac (Q := Fin 1 → ℂ) (Ω := Set.univ) isOpen_univ
    (G := fun p => g p.2) (F := fun p => F p.2) (γ := fun p => γ p.2.1 p.2.2.1 p.2.2.2)
    hTpos
    (fun a b p hp => (hHit.2.2.2.2.1 p.2 (mem_ball_zero_iff.mp hp.2)).1 a b |>.comp_of_eq analyticAt_snd rfl)
    (fun p hp => (hHit.2.2.2.2.2.2.2.2.2.1 p.2 hp.2).comp_of_eq analyticAt_snd rfl)
    (fun _ _ => hHit)
    (fun _ => x0) (fun _ => B0)
    (fun _ _ => analyticAt_const) (fun _ _ _ _ => analyticAt_const)
    (fun _ _ => ⟨hx0_ltR, by rw [hB0col]; exact hk0_norm, hB0det, hB0gram⟩)
  let H : ℂ → Matrix Index Index ℂ := fun t => Hfam (0, t)
  have hγt_eq : ∀ t ∈ Metric.ball (0 : ℂ) δ, γ_t t = γ x0 k0 t := by
    intro t ht
    have h0eq : xVar zc 0 = x0 := by change (e.symm (zc, tau0 + lam * 0)).1 = x0; simp [hleft0]
    have h1 := hVar_geodesic zc (Metric.mem_ball_self (by linarith)) t ht
    simpa [γ_t, k0, h0eq] using h1
  have hH_props : ∀ t ∈ Metric.ball (0 : ℂ) δ,
      (H t).col (0, 0) = deriv γ_t t ∧ (H t).det ≠ 0 ∧
      (H t).transpose * g (γ_t t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) ∧
      ∀ idx : Index, HasDerivAt (fun s => (H s).col idx)
        (-christoffelAction g (γ_t t) (deriv γ_t t) ((H t).col idx)) t := by
    intro t ht
    have hltT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T
    have hp := (hHprop 0 (Set.mem_univ 0)).2 t hltT
    have hev_g : γ_t =ᶠ[𝓝 t] γ x0 k0 :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hγt_eq
    have hdeq : deriv γ_t t = deriv (γ x0 k0) t := hev_g.deriv_eq
    have hcol0 : (H t).col (0, 0) = deriv γ_t t := by
      simpa [H, hB0col, hdeq] using hp.1
    have hgram : (H t).transpose * g (γ_t t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) := by
      rw [hγt_eq t ht, ← hB0gram]
      simpa [H, hB0col] using hp.2.2.1
    refine ⟨hcol0, hp.2.1, hgram, fun idx => ?_⟩
    have hpt := hp.2.2.2 idx
    simpa only [H, hB0col, ← hγt_eq t ht, ← hdeq] using hpt
  -- Pullback identity: for all `y ∈ ball zc (r0/2)`, `t ∈ ball 0 δ`, `w : Fin 5 → ℂ`,
  -- `lam * C.alpha i y w = metricPair (g (xVar y t)) (deriv (xVar y) t) (fderiv (xVar · t) y w)`
  have hPullAll : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ y ∈ Metric.ball zc (r0 / 2), ∀ w : Fin 5 → ℂ,
      lam * C.alpha i y w = metricPair (g (xVar y t)) (deriv (xVar y) t)
        (fderiv ℂ (fun y' => xVar y' t) y w) := by
    intro t ht y hy w
    have hp := hr0_sub (hPoly y hy t ht)
    have hqD : DifferentiableAt ℂ q (xVar y t, zVar y t) := hp.2.2.2.2.2.2.1.differentiableAt
    have htD : DifferentiableAt ℂ tauF (xVar y t, zVar y t) := hp.2.2.2.2.2.2.2.differentiableAt
    have hxD_t : DifferentiableAt ℂ (xVar y) t :=
      ((analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hzD_t : DifferentiableAt ℂ (zVar y) t :=
      ((analyticAt_snd.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hxD_y : DifferentiableAt ℂ (fun y' => xVar y' t) y :=
      ((analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    have hzD_y : DifferentiableAt ℂ (fun y' => zVar y' t) y :=
      ((analyticAt_snd.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    have hpath_t : HasDerivAt (fun s => (xVar y s, zVar y s)) (deriv (xVar y) t, deriv (zVar y) t) t :=
      d78b_hasDerivAt_prodMk hxD_t.hasDerivAt hzD_t.hasDerivAt
    have hright_t : ∀ᶠ s in 𝓝 t, q (xVar y s, zVar y s) = y ∧ tauF (xVar y s, zVar y s) = tau0 + lam * s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      have hps := hr0_sub (hPoly y hy s hs)
      have hr := e.right_inv hps.1
      rw [heq' (e.symm (y, tau0 + lam * s))] at hr
      exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
    have hq0_t : fderiv ℂ q (xVar y t, zVar y t) (deriv (xVar y) t, deriv (zVar y) t) = 0 := by
      have h1 := hqD.hasFDerivAt.comp_hasDerivAt t hpath_t
      have h2 : HasDerivAt (fun s => q (xVar y s, zVar y s)) 0 t :=
        (hasDerivAt_const t y).congr_of_eventuallyEq (hright_t.mono fun s hs => hs.1)
      exact h1.unique h2
    have htau_t : fderiv ℂ tauF (xVar y t, zVar y t) (deriv (xVar y) t, deriv (zVar y) t) = lam := by
      have h1 := htD.hasFDerivAt.comp_hasDerivAt t hpath_t
      have h2 : HasDerivAt (fun s => tauF (xVar y s, zVar y s)) lam t :=
        ((((hasDerivAt_id t).const_mul lam).const_add tau0).congr_deriv (mul_one lam)).congr_of_eventuallyEq
          (hright_t.mono fun s hs => hs.2)
      exact h1.unique h2
    have hq_yt : q (xVar y t, zVar y t) = y := hright_t.self_of_nhds.1
    have hpair := (hWgeoRec (xVar y t) hp.2.1).2.2.2.1 ab1 ab2 (zVar y t) i hp.2.2.1
      (deriv (xVar y) t) (deriv (zVar y) t) hq0_t (fderiv ℂ (fun y' => xVar y' t) y w)
    rw [hpair]
    unfold affineVerticalPairing skyKod
    have htau_t' : fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C.tau p.1 ab1 ab2 p.2 i) (xVar y t, zVar y t)
        (deriv (xVar y) t, deriv (zVar y) t) = lam := htau_t
    have hq_yt' : atlasCoord C.phi (C.Q (xVar y t) ab1 ab2 (zVar y t)) i = y := hq_yt
    rw [htau_t', hq_yt']
    congr 1
    -- Differentiate `y' ↦ q (xVar y' t, zVar y' t) = y'` at `y` in direction `w`
    have hright_y : (fun y' => q (xVar y' t, zVar y' t)) =ᶠ[𝓝 y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
      have hpy := hr0_sub (hPoly y' hy' t ht)
      have hr := e.right_inv hpy.1
      rw [heq' (e.symm (y', tau0 + lam * t))] at hr
      exact congrArg Prod.fst hr
    have hcomp_y : fderiv ℂ q (xVar y t, zVar y t)
        (fderiv ℂ (fun y' => xVar y' t) y w, fderiv ℂ (fun y' => zVar y' t) y w) = w := by
      have h1 := hqD.hasFDerivAt.comp y (hxD_y.hasFDerivAt.prodMk hzD_y.hasFDerivAt)
      have h2 : HasFDerivAt (fun y' => q (xVar y' t, zVar y' t)) (ContinuousLinearMap.id ℂ (Fin 5 → ℂ)) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq hright_y
      exact congrArg (fun L => L w) (h1.unique h2)
    have h1_in : HasFDerivAt (fun x' : MPt => (x', zVar y t)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) (xVar y t) :=
      (hasFDerivAt_id (xVar y t)).prodMk (hasFDerivAt_const (zVar y t) (xVar y t))
    have h2_in : HasFDerivAt (fun z' : ℂ × ℂ => (xVar y t, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) (zVar y t) :=
      (hasFDerivAt_const (xVar y t) (zVar y t)).prodMk (hasFDerivAt_id (zVar y t))
    have h1' : fderiv ℂ (fun x' => q (x', zVar y t)) (xVar y t) (fderiv ℂ (fun y' => xVar y' t) y w) =
        fderiv ℂ q (xVar y t, zVar y t) (fderiv ℂ (fun y' => xVar y' t) y w, 0) :=
      congrArg (fun f => f (fderiv ℂ (fun y' => xVar y' t) y w)) (hqD.hasFDerivAt.comp (xVar y t) h1_in).fderiv
    have h2' : fderiv ℂ (fun z' => q (xVar y t, z')) (zVar y t) (fderiv ℂ (fun y' => zVar y' t) y w) =
        fderiv ℂ q (xVar y t, zVar y t) (0, fderiv ℂ (fun y' => zVar y' t) y w) :=
      congrArg (fun f => f (fderiv ℂ (fun y' => zVar y' t) y w)) (hqD.hasFDerivAt.comp (zVar y t) h2_in).fderiv
    have hsplit : fderiv ℂ (fun x' => q (x', zVar y t)) (xVar y t) (fderiv ℂ (fun y' => xVar y' t) y w) +
        fderiv ℂ (fun z' => q (xVar y t, z')) (zVar y t) (fderiv ℂ (fun y' => zVar y' t) y w) = w := by
      rw [h1', h2', ← map_add]
      simpa using hcomp_y
    have hleg : C.alpha i y (fderiv ℂ (fun z' => q (xVar y t, z')) (zVar y t) (fderiv ℂ (fun y' => zVar y' t) y w)) = 0 := by
      have hl := (hWgeoRec (xVar y t) hp.2.1).2.2.2.2.2.2.1 ab1 ab2 (zVar y t) i hp.2.2.1
        (fderiv ℂ (fun y' => zVar y' t) y w)
      rwa [show atlasCoord C.phi (C.Q (xVar y t) ab1 ab2 (zVar y t)) i = y from hq_yt] at hl
    have hadd := congrArg (C.alpha i y) hsplit
    rw [map_add, hleg, add_zero] at hadd
    exact hadd.symm
  -- Covariant Jacobi equations for EVERY `v : Fin 5 → ℂ` on `ball 0 δ` via `hCovJac`
  have hCovAll : ∀ v : Fin 5 → ℂ,
      let J : ℂ → MPt := fun t => fderiv ℂ (fun y => xVar y t) zc v
      let B : ℂ → MPt := fun t => fderiv ℂ (fun y => deriv (xVar y) t) zc v +
        christoffelAction g (γ_t t) (J t) (deriv γ_t t)
      ∀ t ∈ Metric.ball (0 : ℂ) δ,
        HasDerivAt J (B t - christoffelAction g (γ_t t) (deriv γ_t t) (J t)) t ∧
        HasDerivAt B (-(christoffelAction g (γ_t t) (deriv γ_t t) (B t)) -
          fun m => ∑ a : Index, ∑ b : Index, ∑ c : Index, J t a * deriv γ_t t b * deriv γ_t t c *
            raisedCurvature g (ordinaryMetricInverse g) (γ_t t) a b c m) t := by
    intro v J B
    let dx : MPt := fderiv ℂ (fun y => xVar y 0) zc v
    let dk : MPt := fderiv ℂ (fun y => deriv (xVar y) 0) zc v
    have hCJ := hCovJac g F γ ρ₀ R 5 T hHit x0 k0 dx dk hx0_ltR hk0_norm
    let Xflow : Point × Point × ℂ → Point := fun p => γ p.1 p.2.1 p.2.2
    let Vflow : Point × Point × ℂ → Point := fun p => deriv (γ p.1 p.2.1) p.2.2
    have hXflowAn : ∀ p ∈ flowDom R 5 T, AnalyticAt ℂ Xflow p := hHit.2.2.2.2.2.2.2.2.2.1
    have hVflowAn : ∀ p ∈ flowDom R 5 T, AnalyticAt ℂ Vflow p := by
      intro p hp
      have hfdAn : AnalyticAt ℂ (fun q' : Point × Point × ℂ => fderiv ℂ Xflow q' (0, 0, 1)) p :=
        d78b_analyticAt_fderiv_apply (hXflowAn p hp) (0, 0, 1)
      have hev : (fun q' : Point × Point × ℂ => fderiv ℂ Xflow q' (0, 0, 1)) =ᶠ[𝓝 p] Vflow := by
        filter_upwards [(hXflowAn p hp).eventually_analyticAt] with q' hq'
        have hpath : HasDerivAt (fun s : ℂ => (q'.1, q'.2.1, s)) ((0 : MPt), (0 : MPt), (1 : ℂ)) q'.2.2 :=
          d78b_hasDerivAt_prodMk (hasDerivAt_const q'.2.2 q'.1)
            (d78b_hasDerivAt_prodMk (hasDerivAt_const q'.2.2 q'.2.1) (hasDerivAt_id q'.2.2))
        exact (hq'.differentiableAt.hasFDerivAt.comp_hasDerivAt q'.2.2 hpath).deriv.symm
      exact hfdAn.congr hev
    have hx0D : DifferentiableAt ℂ (fun y => xVar y 0) zc :=
      ((analyticAt_fst.comp_of_eq hPairAn rfl).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    have hk0D : DifferentiableAt ℂ (fun y => deriv (xVar y) 0) zc := by
      have h1 : AnalyticAt ℂ (fun y => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (y, 0) (0, 1)) zc :=
        hDerivAn_all.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hev : (fun y => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (y, 0) (0, 1)) =ᶠ[𝓝 zc]
          fun y => deriv (xVar y) 0 := by
        have hcont : ContinuousAt (fun y : Fin 5 → ℂ => (y, (0 : ℂ))) zc := continuousAt_id.prodMk continuousAt_const
        filter_upwards [hcont.tendsto.eventually hDeriv0_eq] with y hy
        exact hy.symm
      exact (h1.congr hev).differentiableAt
    have h0eq : xVar zc 0 = x0 := by change (e.symm (zc, tau0 + lam * 0)).1 = x0; simp [hleft0]
    have hJeq : ∀ t ∈ Metric.ball (0 : ℂ) δ, J t = fderiv ℂ Xflow (x0, k0, t) (dx, dk, 0) := by
      intro t ht
      have hdom : (x0, k0, t) ∈ flowDom R 5 T :=
        ⟨hx0_ltR, hk0_norm, lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T⟩
      have hev : (fun y => xVar y t) =ᶠ[𝓝 zc] fun y => Xflow (xVar y 0, deriv (xVar y) 0, t) :=
        Filter.Eventually.mono (Metric.ball_mem_nhds zc (by linarith : (0 : ℝ) < r0 / 2)) fun y hy =>
          hVar_geodesic y hy t ht
      have hmapD : HasFDerivAt (fun y : Fin 5 → ℂ => (xVar y 0, deriv (xVar y) 0, t))
          (fderiv ℂ (fun y => xVar y 0) zc |>.prod (fderiv ℂ (fun y => deriv (xVar y) 0) zc |>.prod 0)) zc :=
        hx0D.hasFDerivAt.prodMk (hk0D.hasFDerivAt.prodMk (hasFDerivAt_const t zc))
      have hXD : HasFDerivAt Xflow (fderiv ℂ Xflow (x0, k0, t)) (xVar zc 0, deriv (xVar zc) 0, t) := by
        have hpt : (xVar zc 0, deriv (xVar zc) 0, t) = (x0, k0, t) := Prod.ext h0eq rfl
        rw [hpt]; exact (hXflowAn (x0, k0, t) hdom).differentiableAt.hasFDerivAt
      have hc := (hXD.comp zc hmapD).congr_of_eventuallyEq hev
      have hval := congrArg (fun L => L v) hc.fderiv
      simpa [J, dx, dk] using hval
    have hBeq : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        B t = fderiv ℂ Vflow (x0, k0, t) (dx, dk, 0) +
          christoffelAction g (γ x0 k0 t) (fderiv ℂ Xflow (x0, k0, t) (dx, dk, 0)) (deriv (γ x0 k0) t) := by
      intro t ht
      have hdom : (x0, k0, t) ∈ flowDom R 5 T :=
        ⟨hx0_ltR, hk0_norm, lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T⟩
      have hev : (fun y => deriv (xVar y) t) =ᶠ[𝓝 zc] fun y => Vflow (xVar y 0, deriv (xVar y) 0, t) := by
        filter_upwards [Metric.ball_mem_nhds zc (by linarith : (0 : ℝ) < r0 / 2)] with y hy
        have hEqY : xVar y =ᶠ[𝓝 t] γ (xVar y 0) (deriv (xVar y) 0) :=
          Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) (hVar_geodesic y hy)
        exact hEqY.deriv_eq
      have hmapD : HasFDerivAt (fun y : Fin 5 → ℂ => (xVar y 0, deriv (xVar y) 0, t))
          (fderiv ℂ (fun y => xVar y 0) zc |>.prod (fderiv ℂ (fun y => deriv (xVar y) 0) zc |>.prod 0)) zc :=
        hx0D.hasFDerivAt.prodMk (hk0D.hasFDerivAt.prodMk (hasFDerivAt_const t zc))
      have hVD : HasFDerivAt Vflow (fderiv ℂ Vflow (x0, k0, t)) (xVar zc 0, deriv (xVar zc) 0, t) := by
        have hpt : (xVar zc 0, deriv (xVar zc) 0, t) = (x0, k0, t) := Prod.ext h0eq rfl
        rw [hpt]; exact (hVflowAn (x0, k0, t) hdom).differentiableAt.hasFDerivAt
      have hc := (hVD.comp zc hmapD).congr_of_eventuallyEq hev
      have hLval : fderiv ℂ (fun y => deriv (xVar y) t) zc v = fderiv ℂ Vflow (x0, k0, t) (dx, dk, 0) := by
        simpa [dx, dk] using congrArg (fun L => L v) hc.fderiv
      have hγt_ev : γ_t =ᶠ[𝓝 t] γ x0 k0 := Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hγt_eq
      have hdeq : deriv γ_t t = deriv (γ x0 k0) t := hγt_ev.deriv_eq
      simp only [B, hLval, hγt_eq t ht, hdeq, hJeq t ht]
    intro t ht
    have hltT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T
    have hct := hCJ.2.2 t hltT
    have hγt_ev : γ_t =ᶠ[𝓝 t] γ x0 k0 := Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hγt_eq
    have hdeq : deriv γ_t t = deriv (γ x0 k0) t := hγt_ev.deriv_eq
    have hJev : J =ᶠ[𝓝 t] fun s => fderiv ℂ Xflow (x0, k0, s) (dx, dk, 0) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hJeq
    have hBev : B =ᶠ[𝓝 t] fun s => fderiv ℂ Vflow (x0, k0, s) (dx, dk, 0) +
        christoffelAction g (γ x0 k0 s) (fderiv ℂ Xflow (x0, k0, s) (dx, dk, 0)) (deriv (γ x0 k0) s) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hBeq
    refine ⟨?_, ?_⟩
    · have h1 := hct.2.1.congr_of_eventuallyEq hJev
      dsimp only at h1
      have hJeq' : J t = fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x0, k0, t) (dx, dk, 0) := hJeq t ht
      have hBeq' : B t = fderiv ℂ (fun q : Point × Point × ℂ => deriv (γ q.1 q.2.1) q.2.2) (x0, k0, t) (dx, dk, 0) +
          christoffelAction g (γ x0 k0 t) (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x0, k0, t) (dx, dk, 0)) (deriv (γ x0 k0) t) := hBeq t ht
      rwa [← hBeq', ← hJeq', ← hγt_eq t ht, ← hdeq] at h1
    · have h2 := hct.2.2.congr_of_eventuallyEq hBev
      dsimp only at h2
      have hJeq' : J t = fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x0, k0, t) (dx, dk, 0) := hJeq t ht
      have hBeq' : B t = fderiv ℂ (fun q : Point × Point × ℂ => deriv (γ q.1 q.2.1) q.2.2) (x0, k0, t) (dx, dk, 0) +
          christoffelAction g (γ x0 k0 t) (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x0, k0, t) (dx, dk, 0)) (deriv (γ x0 k0) t) := hBeq t ht
      rwa [← hBeq', ← hJeq', ← hγt_eq t ht, ← hdeq] at h2
  -- Package all outputs!
  refine ⟨e, lam, δ, H, hsrc, heq', hlam_ne, hδ_pos, hδ_le_T, hk0_ne, hk0_norm, hNull0, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
    have hright := e.right_inv hp.1
    rw [heq' (e.symm (zc, tau0 + lam * t))] at hright
    have hH := hH_props t ht
    exact ⟨e.map_target hp.1, hp.2.1, hp.2.2.1, congrArg Prod.fst hright, congrArg Prod.snd hright,
      hγt_eq t ht, hH.1, hH.2.1, hH.2.2.1⟩
  · intro a b t ht
    have hltT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T
    exact (hHAn a b (0, t) ⟨Set.mem_univ 0, mem_ball_zero_iff.mpr hltT⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  · exact fun t ht =>
      ((analyticAt_snd.comp_of_eq (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.2.2.1 rfl).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
  · intro v J B pos vel
    have hHinvAn : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ a b : Index, AnalyticAt ℂ (fun s => (H s)⁻¹ a b) t := by
      intro t ht a b
      have hHan : ∀ p q : Index, AnalyticAt ℂ (fun s => H s p q) t := fun p q =>
        (hHAn p q (0, t) ⟨Set.mem_univ 0, mem_ball_zero_iff.mpr
          (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T)⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl
      exact AnalyticMatrixInverse.analyticAt_inverse_component H hHan (hH_props t ht).2.1 a b
    have hJAn : ∀ t ∈ Metric.ball (0 : ℂ) δ, AnalyticAt ℂ J t := by
      intro t ht
      have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
      have hXAn : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (zc, t) :=
        analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl
      have hfdAn : AnalyticAt ℂ (fun s => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (zc, s) (v, 0)) t :=
        (d78b_analyticAt_fderiv_apply hXAn (v, 0)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hev : (fun s => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (zc, s) (v, 0)) =ᶠ[𝓝 t] J := by
        have hcontS : ContinuousAt (fun s : ℂ => (zc, s)) t := continuousAt_const.prodMk continuousAt_id
        filter_upwards [hcontS.tendsto.eventually hXAn.eventually_analyticAt] with s hs
        have h1 : HasFDerivAt (fun y : Fin 5 → ℂ => (y, s)) (ContinuousLinearMap.inl ℂ (Fin 5 → ℂ) ℂ) zc :=
          (hasFDerivAt_id zc).prodMk (hasFDerivAt_const s zc)
        exact (congrArg (fun L => L v) (hs.differentiableAt.hasFDerivAt.comp zc h1).fderiv).symm
      exact hfdAn.congr hev
    have hBAn : ∀ t ∈ Metric.ball (0 : ℂ) δ, AnalyticAt ℂ B t := by
      intro t ht
      have hCA := hCovAll v
      have hderivJ : AnalyticAt ℂ (deriv J) t := (hJAn t ht).deriv
      have hγAn : AnalyticAt ℂ γ_t t :=
        (analyticAt_fst.comp_of_eq (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.2.2.1 rfl).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl
      have hW := hWgeoRec (γ_t t) (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.1
      have hinvA : ∀ a b : Index, AnalyticAt ℂ (fun y => (g y)⁻¹ a b) (γ_t t) :=
        fun a b => AnalyticMatrixInverse.analyticAt_inverse_component g hW.1 hW.2.2.1 a b
      have hconnA : ∀ p q m : Index, AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y p q m) (γ_t t) := by
        intro p q m; unfold connection ordinaryMetricInverse; simp only [Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection]
        exact Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          (hinvA m d).mul ((((analytic_coordPartial_at _ _ (hW.1 q d) p).add
            (analytic_coordPartial_at _ _ (hW.1 p d) q)).sub
            (analytic_coordPartial_at _ _ (hW.1 p q) d)).div analyticAt_const (by norm_num))
      have hchrAn : AnalyticAt ℂ (fun s => christoffelAction g (γ_t s) (deriv γ_t s) (J s)) t :=
        d78b_analyticAt_pi fun m => Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (((hconnA a b m).comp_of_eq hγAn rfl).mul (d78b_analyticAt_proj hγAn.deriv a)).mul
              (d78b_analyticAt_proj (hJAn t ht) b)
      have hev : (fun s => deriv J s + christoffelAction g (γ_t s) (deriv γ_t s) (J s)) =ᶠ[𝓝 t] B := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
        rw [(hCA s hs).1.deriv]; abel
      exact (hderivJ.add hchrAn).congr hev
    have hPosAn : AnalyticOnNhd ℂ pos (Metric.ball (0 : ℂ) δ) := fun t ht =>
      d78b_analyticAt_pi fun l => Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        (hHinvAn t ht (1, l) p).mul (d78b_analyticAt_proj (hJAn t ht) p)
    have hVelAn : AnalyticOnNhd ℂ vel (Metric.ball (0 : ℂ) δ) := fun t ht =>
      d78b_analyticAt_pi fun l => Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        (hHinvAn t ht (1, l) p).mul (d78b_analyticAt_proj (hBAn t ht) p)
    refine ⟨hPosAn, hVelAn, ?_, ?_⟩
    · intro hα0 t ht
      have hW := hWgeoRec (γ_t t) (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.1
      have hSymEv : ∀ᶠ y in 𝓝 (γ_t t), ∀ a b : Index, g y a b = g y b a :=
        Filter.Eventually.mono (hWgeoOpen.mem_nhds (hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)).2.1)
          fun y hy => (hWgeoRec y hy).2.1
      have hOrth : metricPair (g (γ_t t)) (deriv γ_t t) (J t) = 0 := by
        have hp := hPullAll t ht zc (Metric.mem_ball_self (by linarith)) v
        rw [hα0, mul_zero] at hp; exact hp.symm
      have hCA := hCovAll v t ht
      exact hScrOde g γ_t (deriv γ_t) J B H δ
        (fun s hs => hH_props s (mem_ball_zero_iff.mpr hs))
        t (mem_ball_zero_iff.mp ht) hW.1 hW.2.2.1 hSymEv hOrth hCA.1 hCA.2
    · intro t ht w hv_eq
      have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
      have hqD := hp.2.2.2.2.2.2.1.differentiableAt
      have htD := hp.2.2.2.2.2.2.2.differentiableAt
      have hsymmD := hp.2.2.2.2.1.differentiableAt
      have hsrc_t : (γ_t t, zVar zc t) ∈ e.source := e.map_target hp.1
      have hright_t : jA (γ_t t, zVar zc t) = (zc, tau0 + lam * t) := by
        have hr := e.right_inv hp.1
        rwa [heq' (e.symm (zc, tau0 + lam * t))] at hr
      let dtau : ℂ := fderiv ℂ (fun z' => tauF (γ_t t, z')) (zVar zc t) w
      have hInr : HasFDerivAt (fun z' : ℂ × ℂ => (γ_t t, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) (zVar zc t) :=
        (hasFDerivAt_const (γ_t t) (zVar zc t)).prodMk (hasFDerivAt_id (zVar zc t))
      have hq_0w : fderiv ℂ q (γ_t t, zVar zc t) (0, w) = v := by
        rw [hv_eq]
        exact (congrArg (fun f => f w) (hqD.hasFDerivAt.comp (zVar zc t) hInr).fderiv).symm
      have ht_0w : fderiv ℂ tauF (γ_t t, zVar zc t) (0, w) = dtau :=
        (congrArg (fun f => f w) (htD.hasFDerivAt.comp (zVar zc t) hInr).fderiv).symm
      have hjA_0w : fderiv ℂ jA (γ_t t, zVar zc t) (0, w) = (v, dtau) := by
        have hjfd : fderiv ℂ jA (γ_t t, zVar zc t) = (fderiv ℂ q (γ_t t, zVar zc t)).prod (fderiv ℂ tauF (γ_t t, zVar zc t)) :=
          (hqD.hasFDerivAt.prodMk htD.hasFDerivAt).fderiv
        rw [hjfd]; exact Prod.ext hq_0w ht_0w
      have hcomp_id : (e.symm ∘ jA) =ᶠ[𝓝 (γ_t t, zVar zc t)] id := by
        filter_upwards [e.open_source.mem_nhds hsrc_t] with p hpS
        show e.symm (jA p) = p
        rw [← heq' p]; exact e.left_inv hpS
      have hsymm_vdtau : fderiv ℂ e.symm (zc, tau0 + lam * t) (v, dtau) = (0, w) := by
        have h1 : fderiv ℂ (e.symm ∘ jA) (γ_t t, zVar zc t) (0, w) = (0, w) := by
          rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
        have hright_t' : (q (γ_t t, zVar zc t), tauF (γ_t t, zVar zc t)) = (zc, tau0 + lam * t) := hright_t
        have h2 := fderiv_comp (γ_t t, zVar zc t) (by rw [hright_t']; exact hsymmD) (hqD.prodMk htD)
        rw [hright_t'] at h2
        rw [h2] at h1
        change fderiv ℂ e.symm (zc, tau0 + lam * t) (fderiv ℂ jA (γ_t t, zVar zc t) (0, w)) = (0, w) at h1
        rwa [hjA_0w] at h1
      have hJ_eq : J t = (fderiv ℂ e.symm (zc, tau0 + lam * t) (v, 0)).1 := by
        have h1 : HasFDerivAt (fun y : Fin 5 → ℂ => (y, tau0 + lam * t)) (ContinuousLinearMap.inl ℂ (Fin 5 → ℂ) ℂ) zc :=
          (hasFDerivAt_id zc).prodMk (hasFDerivAt_const (tau0 + lam * t) zc)
        have h2 := ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (zc, tau0 + lam * t) hsymmD.hasFDerivAt).comp zc h1
        exact congrArg (fun L => L v) h2.fderiv
      have hk_eq : deriv γ_t t = (fderiv ℂ e.symm (zc, tau0 + lam * t) (0, lam)).1 := by
        have hlin : HasDerivAt (fun s : ℂ => (zc, tau0 + lam * s)) ((0 : Fin 5 → ℂ), lam) t :=
          d78b_hasDerivAt_prodMk (hasDerivAt_const t zc)
            ((((hasDerivAt_id t).const_mul lam).const_add tau0).congr_deriv (mul_one lam))
        have h2 := ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp (zc, tau0 + lam * t) hsymmD.hasFDerivAt).comp_hasDerivAt t hlin
        exact h2.deriv
      have hsplit_vd : (v, dtau) = (v, (0 : ℂ)) + (dtau / lam) • ((0 : Fin 5 → ℂ), lam) := by
        apply Prod.ext
        · simp
        · simp [div_mul_cancel₀ _ hlam_ne]
      have hsum0 : J t + (dtau / lam) • deriv γ_t t = 0 := by
        have h1 := congrArg Prod.fst hsymm_vdtau
        simp only [hsplit_vd, map_add, map_smul, Prod.fst_add, Prod.smul_fst, ← hJ_eq, ← hk_eq] at h1
        exact h1
      have hJ_mult : J t = (-(dtau / lam)) • (H t).col (0, 0) := by
        rw [(hH_props t ht).1, neg_smul]
        exact eq_neg_of_add_eq_zero_left hsum0
      show cauchyScreenCoordinate (H t) (J t) = 0
      rw [hJ_mult]
      unfold cauchyScreenCoordinate
      rw [Matrix.mulVec_smul]
      funext l
      have hc0 := congrFun (d78b_cauchyScreen_col00 (H t) (hH_props t ht).2.1) l
      unfold cauchyScreenCoordinate at hc0
      rw [Pi.smul_apply, hc0, Pi.zero_apply, smul_zero]
  · intro u v hu0 hv0 t ht Ju Jv Bu Bv
    have hp := hr0_sub (hPoly zc (Metric.mem_ball_self (by linarith)) t ht)
    have hW := hWgeoRec (γ_t t) hp.2.1
    have hSymEv : ∀ᶠ x in 𝓝 (γ_t t), ∀ a b : Index, g x a b = g x b a :=
      Filter.Eventually.mono (hWgeoOpen.mem_nhds hp.2.1) fun x hx => (hWgeoRec x hx).2.1
    have hzcU : zc ∈ C.U i := d78b_atlasCoord_mem_U hInc.1 hi0
    have hαD : DifferentiableAt ℂ (C.alpha i) zc :=
      (hInc.2.1.2.1 i).differentiableAt ((hInc.1.1 i).mem_nhds hzcU)
    have hXAn : AnalyticAt ℂ (fun y => xVar y t) zc :=
      (analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hKD : DifferentiableAt ℂ (fun y => deriv (xVar y) t) zc := by
      have hfdAn : AnalyticAt ℂ (fun y => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (y, t) (0, 1)) zc :=
        (d78b_analyticAt_fderiv_apply (analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl) (0, 1)).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl
      have hev : (fun y => fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => xVar p.1 p.2) (y, t) (0, 1)) =ᶠ[𝓝 zc]
          fun y => deriv (xVar y) t := by
        filter_upwards [Metric.ball_mem_nhds zc (by linarith : (0 : ℝ) < r0 / 2)] with y hy
        have hpy := hr0_sub (hPoly y hy t ht)
        have h1 : HasDerivAt (fun s : ℂ => (y, s)) ((0 : Fin 5 → ℂ), (1 : ℂ)) t :=
          d78b_hasDerivAt_prodMk (hasDerivAt_const t y) (hasDerivAt_id t)
        exact ((analyticAt_fst.comp_of_eq hpy.2.2.2.1 rfl).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm
      exact (hfdAn.congr hev).differentiableAt
    have hPullEv : ∀ᶠ y in 𝓝 zc, ∀ w : Fin 5 → ℂ,
        lam * C.alpha i y w = metricPair (g (xVar y t)) (deriv (xVar y) t) (fderiv ℂ (fun y' => xVar y' t) y w) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds zc (by linarith : (0 : ℝ) < r0 / 2)) (hPullAll t ht)
    have hExt := d78b_exterior_alpha_jacobi g (C.alpha i) (fun y => xVar y t) (fun y => deriv (xVar y) t)
      zc lam hαD hXAn hKD hW.1 hSymEv hW.2.2.1 hPullEv u v
    -- Orthogonality of `Ju, Jv, Bu, Bv` to `deriv γ_t t = (H t).col (0, 0)`
    have hOrthU : ∀ s ∈ Metric.ball (0 : ℂ) δ,
        metricPair (g (γ_t s)) (deriv γ_t s) (fderiv ℂ (fun y => xVar y s) zc u) = 0 := by
      intro s hs; have h1 := hPullAll s hs zc (Metric.mem_ball_self (by linarith)) u
      rw [hu0, mul_zero] at h1; exact h1.symm
    have hOrthV : ∀ s ∈ Metric.ball (0 : ℂ) δ,
        metricPair (g (γ_t s)) (deriv γ_t s) (fderiv ℂ (fun y => xVar y s) zc v) = 0 := by
      intro s hs; have h1 := hPullAll s hs zc (Metric.mem_ball_self (by linarith)) v
      rw [hv0, mul_zero] at h1; exact h1.symm
    have hγD : HasDerivAt γ_t (deriv γ_t t) t :=
      ((analyticAt_fst.comp_of_eq hp.2.2.2.1 rfl).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
    have hltT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ_le_T
    have hkD : HasDerivAt (deriv γ_t) (-christoffelAction g (γ_t t) (deriv γ_t t) (deriv γ_t t)) t := by
      have h1 := (hHit.2.2.2.2.2.2.1.2 x0 k0 hx0_ltR hk0_norm).2.2 t hltT
      have hev_d : deriv γ_t =ᶠ[𝓝 t] deriv (γ x0 k0) :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) fun s hs =>
          let hEqS : γ_t =ᶠ[𝓝 s] γ x0 k0 := Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hs) hγt_eq
          hEqS.deriv_eq
      have h2 := h1.congr_of_eventuallyEq hev_d
      rwa [← hγt_eq t ht, ← hev_d.self_of_nhds] at h2
    have hOrthBu : metricPair (g (γ_t t)) (deriv γ_t t) Bu = 0 :=
      d78b_metricPair_geodesic_orthog_vel g γ_t (deriv γ_t)
        (fun s => fderiv ℂ (fun y => xVar y s) zc u)
        (fun s => fderiv ℂ (fun y => deriv (xVar y) s) zc u +
          christoffelAction g (γ_t s) (fderiv ℂ (fun y => xVar y s) zc u) (deriv γ_t s))
        t hW.1 hSymEv hW.2.2.1 hγD hkD (hCovAll u t ht).1
        (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hOrthU)
    have hOrthBv : metricPair (g (γ_t t)) (deriv γ_t t) Bv = 0 :=
      d78b_metricPair_geodesic_orthog_vel g γ_t (deriv γ_t)
        (fun s => fderiv ℂ (fun y => xVar y s) zc v)
        (fun s => fderiv ℂ (fun y => deriv (xVar y) s) zc v +
          christoffelAction g (γ_t s) (fderiv ℂ (fun y => xVar y s) zc v) (deriv γ_t s))
        t hW.1 hSymEv hW.2.2.1 hγD hkD (hCovAll v t ht).1
        (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) hOrthV)
    have hH := hH_props t ht
    have hPair1 := hScrPair g (γ_t t) (H t) hH.2.1 hH.2.2.1 Bu Jv
      (by rw [hH.1]; exact hOrthBu) (by rw [hH.1]; exact hOrthV t ht)
    have hPair2 := hScrPair g (γ_t t) (H t) hH.2.1 hH.2.2.1 Bv Ju
      (by rw [hH.1]; exact hOrthBv) (by rw [hH.1]; exact hOrthU t ht)
    rw [hExt, hPair1, hPair2]
    rfl

private lemma d78b_master_schwarzian_ricci
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hHitFam : T_4_2_family_hit_flow_data)
    (hGeoUniq : T_4_2_geodesic_unique)
    (hSegre : T_4_3_sky_segre_frame)
    (hNullFrame : T_5_3_initial_sky_null_frame)
    (hJointJac : T_5_3_joint_metric_jacobi_realization)
    (hCovJac : T_5_3_geodesic_covariant_jacobi)
    (hScrOde : T_5_3_cauchy_screen_jacobi_ode)
    (hScrPair : T_5_3_metric_pair_in_one_screen)
    (hMetPot : T_5_3_metric_jacobi_potential)
    (hCalPot : T_5_3_calibrated_screen_graph_potential)
    (hNormGraph : T_5_3_normalized_jacobi_graph)
    (hTidalSym : T_5_3_screen_tidal_symmetric)
    (hProjCov : T_5_3_projective_covariance)
    (hOsg : T_holo_osgood)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau)
    (g : MetricField) (hRec : CalibratedAffineRecovers C g) (hg0 : g 0 = FixedTangent.metric) :
    ∃ W ∈ 𝓝 (0 : MPt),
      (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
          (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
        IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
        let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
        ∀ u0 ∈ D, gamma u0 ∈ W →
          AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
          scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 =
            -metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
              (gamma u0))) (deriv gamma u0) (deriv gamma u0)) ∧
      (∀ x ∈ W, ∀ k : MPt, k ≠ 0 → metricPair (g x) k k = 0 →
        ∃ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
          (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ) (lam : ℂ),
          lam ≠ 0 ∧ (0 : ℂ) ∈ D ∧ gamma 0 = x ∧ deriv gamma 0 = lam • k ∧
          IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr) := by
  have hgSym : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, g x a b = g x b a :=
    hRec.2.mono fun x hx => hx.1
  obtain ⟨ρ₀, R, T, F, γ, _, hRpos, _, _, hHit⟩ := d78b_hit_flow_for_metric hHitFam g hRec.1 hgSym hg0
  have hGeoAll := hBridge.2.2.2 ι C hInc hLift g hRec
  have hLocAll := hBridge.2.1 ι C hInc hLift
  obtain ⟨W_inc, hW_inc, hWhol⟩ := hInc.2.2.1
  have hgAnEv : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (hRec.1 a b).eventually_analyticAt
  have hWgeoEv : ∀ᶠ x in 𝓝 (0 : MPt),
      x ∈ Metric.ball (0 : MPt) R ∧
      (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
        (D : Set ℂ) (u0 : ℂ), IsOpen D → u0 ∈ D → gamma u0 = x →
        DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
        (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
          atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
        ∀ lam : ℂ, lam ≠ 0 →
          (∀ u ∈ D, C.tau (gamma u) ab1 ab2 (z u) i = C.tau (gamma u0) ab1 ab2 (z u0) i + lam * (u - u0)) →
          metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
          HasDerivAt (deriv gamma) (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0) ∧
      ((∀ a b : Index, AnalyticAt ℂ (fun y => g y a b) x) ∧
        (∀ a b : Index, g x a b = g x b a) ∧ (g x).det ≠ 0 ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            ∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u) ∧
        IsSkyAt C.O C.phi C.alpha C.c C.Q x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hRpos, hGeoAll, hgAnEv, hRec.2, hInc.2.2.2]
      with x hxR hxGeo hxAn hxRec hxSky
    exact ⟨hxR, hxGeo, hxAn, hxRec.1, hxRec.2.1, hxRec.2.2, hxSky⟩
  obtain ⟨Wgeo, hWgeoSubAll, hWgeoOpen, h0Wgeo⟩ := _root_.mem_nhds_iff.mp hWgeoEv
  have hWlocEv : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ Wgeo ∧ x ∈ W_inc ∧
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
        let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
        let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
        (∀ k : Fin 5, AnalyticAt ℂ (fun y => q y k) (x, z)) ∧
        AnalyticAt ℂ tauF (x, z) ∧
        ∃ e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ),
          (x, z) ∈ e.source ∧ (∀ y, e y = jA y) ∧
          ContDiffAt ℂ 2 e (x, z) ∧ ContDiffAt ℂ 2 e.symm (jA (x, z)) ∧
          (∀ p : Index, AnalyticAt ℂ (fun u => (e.symm u).1 p) (jA (x, z))) ∧
          AnalyticAt ℂ (fun u => (e.symm u).2.1) (jA (x, z)) ∧
          AnalyticAt ℂ (fun u => (e.symm u).2.2) (jA (x, z)) := by
    filter_upwards [hWgeoOpen.mem_nhds h0Wgeo, hW_inc, hLocAll] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨Wloc, hWlocSubAll, hWlocOpen, h0Wloc⟩ := _root_.mem_nhds_iff.mp hWlocEv
  refine ⟨Wloc, hWlocOpen.mem_nhds h0Wloc, ?_, ?_⟩
  · -- Part 1: Master Schwarzian–Ricci along EVERY `IsTangentSkyGraph`
    intro i zc ab1 ab2 gamma z eVec fVec D Sgr hTSG tauRay u0 hu0 hgu0
    have hIn0 := hTSG.2.2.2.2.2.2 u0 hu0
    have hzcEq : atlasCoord C.phi (C.Q (gamma u0) ab1 ab2 (z u0)) i = zc := hIn0.2.1
    obtain ⟨eh, lam, δ, H, hsrc, heq, hlam_ne, hδ_pos, _, _, hk0_norm, _, hRayProps, _, _, hVarProps, hSymp⟩ :=
      d78b_local_jacobi_variation hGeoUniq hNullFrame hJointJac hCovJac hScrOde hScrPair C hInc g
        ρ₀ R T F γ hHit Wgeo hWgeoOpen (fun x hx => (hWgeoSubAll hx).1)
        (fun x hx => (hWgeoSubAll hx).2.1) (fun x hx => (hWgeoSubAll hx).2.2)
        Wloc (fun x hx => (hWlocSubAll hx).1) (fun x hx => (hWlocSubAll hx).2.2)
        W_inc (fun x hx => (hWlocSubAll hx).2.1) hWhol (gamma u0) hgu0 ab1 ab2 (z u0) i hIn0.1
    -- Rewrite `zc` in `d78b_local_jacobi_variation` using `hzcEq`
    let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
    let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
    let tau0 : ℂ := tauF (gamma u0, z u0)
    let xVar : (Fin 5 → ℂ) → ℂ → MPt := fun y t => (eh.symm (y, tau0 + lam * t)).1
    let zVar : (Fin 5 → ℂ) → ℂ → ℂ × ℂ := fun y t => (eh.symm (y, tau0 + lam * t)).2
    let γ_t : ℂ → MPt := fun t => xVar zc t
    let k0 : MPt := deriv γ_t 0
    have hRayProps' : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        (γ_t t, zVar zc t) ∈ eh.source ∧ γ_t t ∈ Wgeo ∧
        AtlasInChart C.O (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i ∧
        q (γ_t t, zVar zc t) = zc ∧ tauF (γ_t t, zVar zc t) = tau0 + lam * t ∧
        γ_t t = γ (gamma u0) k0 t ∧
        (H t).col (0, 0) = deriv γ_t t ∧ (H t).det ≠ 0 ∧
        (H t).transpose * g (γ_t t) * H t =
          Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) := by
      simpa only [q, tauF, tau0, xVar, zVar, γ_t, k0, hzcEq] using hRayProps
    have hVarProps' : ∀ v : Fin 5 → ℂ,
        let J : ℂ → MPt := fun t => fderiv ℂ (fun y => xVar y t) zc v
        let B : ℂ → MPt := fun t => fderiv ℂ (fun y => deriv (xVar y) t) zc v +
          christoffelAction g (γ_t t) (J t) (deriv γ_t t)
        let pos : ℂ → Fin 2 → ℂ := fun t => cauchyScreenCoordinate (H t) (J t)
        let vel : ℂ → Fin 2 → ℂ := fun t => cauchyScreenCoordinate (H t) (B t)
        AnalyticOnNhd ℂ pos (Metric.ball (0 : ℂ) δ) ∧
        AnalyticOnNhd ℂ vel (Metric.ball (0 : ℂ) δ) ∧
        (C.alpha i zc v = 0 → ∀ t ∈ Metric.ball (0 : ℂ) δ,
          let R_t := opticalScreenCurvature g (γ_t t) (deriv γ_t t) ((H t).col ∘ fun l => (1, l))
          HasDerivAt pos (vel t) t ∧ HasDerivAt vel (-(R_t.mulVec (pos t))) t) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ w : ℂ × ℂ,
          v = fderiv ℂ (fun z' => q (γ_t t, z')) (zVar zc t) w → pos t = 0) := by
      simpa only [q, tauF, tau0, xVar, zVar, γ_t, hzcEq] using hVarProps
    have hSymp' : ∀ u v : Fin 5 → ℂ, C.alpha i zc u = 0 → C.alpha i zc v = 0 → ∀ t ∈ Metric.ball (0 : ℂ) δ,
        let Ju := fderiv ℂ (fun y => xVar y t) zc u
        let Jv := fderiv ℂ (fun y => xVar y t) zc v
        let Bu := fderiv ℂ (fun y => deriv (xVar y) t) zc u + christoffelAction g (γ_t t) Ju (deriv γ_t t)
        let Bv := fderiv ℂ (fun y => deriv (xVar y) t) zc v + christoffelAction g (γ_t t) Jv (deriv γ_t t)
        lam * formDeriv (C.alpha i) zc u v =
          dotProduct (cauchyScreenCoordinate (H t) Bu) (cauchyScreenCoordinate (H t) Jv) -
          dotProduct (cauchyScreenCoordinate (H t) Bv) (cauchyScreenCoordinate (H t) Ju) := by
      simpa only [q, tauF, tau0, xVar, zVar, γ_t, hzcEq] using hSymp
    -- Build the 2×2 Jacobi matrices `X t m l := pos (fVec l) t m`, `Z t m k := -pos (eVec k) t m`
    let posOf : (Fin 5 → ℂ) → ℂ → Fin 2 → ℂ :=
      fun v t => cauchyScreenCoordinate (H t) (fderiv ℂ (fun y => xVar y t) zc v)
    let velOf : (Fin 5 → ℂ) → ℂ → Fin 2 → ℂ :=
      fun v t => cauchyScreenCoordinate (H t) (fderiv ℂ (fun y => deriv (xVar y) t) zc v +
        christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t))
    let X : ℂ → Fin 2 → Fin 2 → ℂ := fun t m l => posOf (fVec l) t m
    let Z : ℂ → Fin 2 → Fin 2 → ℂ := fun t m k => -posOf (eVec k) t m
    have hXAn : AnalyticOnNhd ℂ X (Metric.ball (0 : ℂ) δ) := fun t ht =>
      d78b_analyticAt_pi fun m => d78b_analyticAt_pi fun l =>
        d78b_analyticAt_proj ((hVarProps' (fVec l)).1 t ht) m
    have hZAn : AnalyticOnNhd ℂ Z (Metric.ball (0 : ℂ) δ) := fun t ht =>
      d78b_analyticAt_pi fun m => d78b_analyticAt_pi fun k =>
        (d78b_analyticAt_proj ((hVarProps' (eVec k)).1 t ht) m).neg
    have hXd1 : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m l : Fin 2, matDeriv 1 X t m l = velOf (fVec l) t m := by
      intro t ht m l
      rw [d78b_matDeriv_one_eq X t m l (hXAn t ht).differentiableAt]
      have h1 := ((hVarProps' (fVec l)).2.2.1 (hTSG.1 l).2 t ht).1
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t h1).deriv
    have hZd1 : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ m k : Fin 2, matDeriv 1 Z t m k = -velOf (eVec k) t m := by
      intro t ht m k
      rw [d78b_matDeriv_one_eq Z t m k (hZAn t ht).differentiableAt]
      have h1 := ((hVarProps' (eVec k)).2.2.1 (hTSG.1 k).1 t ht).1
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t h1).neg).deriv
    -- Extract symplectic constant `μ ≠ 0` from `hTSG`
    obtain ⟨μ, hμ_ne, hμ_form⟩ := hTSG.2.1
    let cW : ℂ := -(lam * μ)
    have hcW_ne : cW ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam_ne hμ_ne)
    have hWron : ∀ t ∈ Metric.ball (0 : ℂ) δ,
        let A := Matrix.of (X t)
        let B := matDeriv 1 X t
        let Cmat := Matrix.of (Z t)
        let Dmat := matDeriv 1 Z t
        A.transpose * Dmat - B.transpose * Cmat = cW • 1 ∧
        A.transpose * B = B.transpose * A ∧ Cmat.transpose * Dmat = Dmat.transpose * Cmat := by
      intro t ht A B Cmat Dmat
      refine ⟨?_, ?_, ?_⟩
      · ext l k
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, A, B, Cmat, Dmat, Matrix.of_apply, hXd1 t ht, hZd1 t ht, X, Z]
        have hs := hSymp' (eVec k) (fVec l) (hTSG.1 k).1 (hTSG.1 l).2 t ht
        rw [(hμ_form k l).2.2] at hs
        have hLHS : (∑ m : Fin 2, posOf (fVec l) t m * -velOf (eVec k) t m) -
            (∑ m : Fin 2, velOf (fVec l) t m * -posOf (eVec k) t m) =
            -(dotProduct (velOf (eVec k) t) (posOf (fVec l) t) - dotProduct (velOf (fVec l) t) (posOf (eVec k) t)) := by
          simp only [dotProduct, Fin.sum_univ_two]; ring
        rw [hLHS, ← hs]
        by_cases hkl : l = k
        · subst hkl; simp [cW]
        · have hkl' : k ≠ l := Ne.symm hkl
          simp [hkl, hkl']
      · ext l k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, A, B, Matrix.of_apply, hXd1 t ht, X]
        have hs := hSymp' (fVec l) (fVec k) (hTSG.1 l).2 (hTSG.1 k).2 t ht
        rw [(hμ_form l k).2.1, mul_zero] at hs
        simp only [dotProduct, Fin.sum_univ_two] at hs
        simp only [Fin.sum_univ_two]; linear_combination hs
      · ext l k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Cmat, Dmat, Matrix.of_apply, hZd1 t ht, Z]
        have hs := hSymp' (eVec l) (eVec k) (hTSG.1 l).1 (hTSG.1 k).1 t ht
        rw [(hμ_form l k).1, mul_zero] at hs
        simp only [dotProduct, Fin.sum_univ_two] at hs
        simp only [Fin.sum_univ_two]; linear_combination hs
    -- Show `tauRay` is analytic at `u0` and `Sgr` matches `S_t ∘ f_u` near `u0`!
    have hgamAn : AnalyticAt ℂ gamma u0 :=
      d78b_analyticAt_pi fun p => hOsg ℂ D (fun u => gamma u p) hTSG.2.2.1
        (fun u hu => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).differentiableAt.comp_differentiableWithinAt u
          (hTSG.2.2.2.1 u hu)) u0 hu0
    have hzAn : AnalyticAt ℂ z u0 := by
      have hz1 : AnalyticAt ℂ (fun u => (z u).1) u0 :=
        hOsg ℂ D (fun u => (z u).1) hTSG.2.2.1
          (fun u hu => (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.comp_differentiableWithinAt u
            (hTSG.2.2.2.2.1 u hu)) u0 hu0
      have hz2 : AnalyticAt ℂ (fun u => (z u).2) u0 :=
        hOsg ℂ D (fun u => (z u).2) hTSG.2.2.1
          (fun u hu => (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp_differentiableWithinAt u
            (hTSG.2.2.2.2.1 u hu)) u0 hu0
      exact hz1.prod hz2
    have htauFAn0 : AnalyticAt ℂ tauF (gamma u0, z u0) :=
      ((hWlocSubAll hgu0).2.2 ab1 ab2 (z u0) i hIn0.1).2.1
    have htauRayAn : AnalyticAt ℂ tauRay u0 :=
      htauFAn0.comp_of_eq (hgamAn.prod hzAn) rfl
    let f_u : ℂ → ℂ := fun u => lam⁻¹ * (tauRay u - tau0)
    have hf_uAn : AnalyticAt ℂ f_u u0 :=
      analyticAt_const.mul (htauRayAn.sub analyticAt_const)
    have hf_u0 : f_u u0 = 0 := by simp [f_u, tauRay, tau0, tauF]
    have hPathMatch : ∀ᶠ u in 𝓝 u0, u ∈ D ∧ f_u u ∈ Metric.ball (0 : ℂ) δ ∧
        gamma u = γ_t (f_u u) ∧ z u = zVar zc (f_u u) := by
      have hcontGZ : ContinuousAt (fun u => (gamma u, z u)) u0 := (hgamAn.prod hzAn).continuousAt
      have hcontF : Tendsto f_u (𝓝 u0) (𝓝 0) := by
        rw [← hf_u0]; exact hf_uAn.continuousAt.tendsto
      filter_upwards [hTSG.2.2.1.mem_nhds hu0, hcontF.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ_pos),
        hcontGZ.tendsto.eventually (eh.open_source.mem_nhds hsrc)] with u huD hfu hmemSrc
      have hleft := eh.left_inv hmemSrc
      rw [heq (gamma u, z u)] at hleft
      have hq_u : q (gamma u, z u) = zc := (hTSG.2.2.2.2.2.2 u huD).2.1
      have htau_u : tauF (gamma u, z u) = tau0 + lam * f_u u := by
        simp only [f_u, tauRay, tauF, mul_inv_cancel_left₀ hlam_ne]; ring
      change eh.symm (q (gamma u, z u), tauF (gamma u, z u)) = (gamma u, z u) at hleft
      rw [hq_u, htau_u] at hleft
      exact ⟨huD, hfu, congrArg Prod.fst hleft.symm, congrArg Prod.snd hleft.symm⟩
    -- At every `u` in this neighborhood, `X (f_u u) * Sgr u = Z (f_u u)`!
    have hGraphEq : ∀ᶠ u in 𝓝 u0,
        Matrix.of (X (f_u u)) * Matrix.of (Sgr u) = Matrix.of (Z (f_u u)) ∧
        (Matrix.of (Sgr u)).transpose = Matrix.of (Sgr u) := by
      filter_upwards [hPathMatch] with u ⟨huD, hfu, hgu, hzu⟩
      have hInU := hTSG.2.2.2.2.2.2 u huD
      refine ⟨?_, Matrix.ext fun k l => hInU.2.2.1 l k⟩
      ext m k
      obtain ⟨w, hw⟩ := hInU.2.2.2.2.1 k
      have hw' : eVec k + ∑ l : Fin 2, Sgr u k l • fVec l =
          fderiv ℂ (fun z' => q (γ_t (f_u u), z')) (zVar zc (f_u u)) w := by
        rw [← hgu, ← hzu]; exact hw.symm
      have hpos0 := (hVarProps' (eVec k + ∑ l : Fin 2, Sgr u k l • fVec l)).2.2.2 (f_u u) hfu w hw'
      have hlin : posOf (eVec k + ∑ l : Fin 2, Sgr u k l • fVec l) (f_u u) =
          posOf (eVec k) (f_u u) + ∑ l : Fin 2, Sgr u k l • posOf (fVec l) (f_u u) := by
        unfold posOf cauchyScreenCoordinate
        simp only [map_add, map_sum, map_smul, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
        funext j; simp
      have hm0 := congrFun (hlin.symm.trans hpos0) m
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm0
      simp only [Matrix.mul_apply, Matrix.of_apply, X, Z]
      have hsum_sym : (∑ l : Fin 2, posOf (fVec l) (f_u u) m * Sgr u l k) =
          ∑ l : Fin 2, Sgr u k l * posOf (fVec l) (f_u u) m :=
        Finset.sum_congr rfl fun l _ => by rw [hInU.2.2.1 l k, mul_comm]
      rw [hsum_sym]
      exact eq_neg_of_add_eq_zero_right hm0
    -- At `t = 0`, `X 0 * Sgr u0 = Z 0`, so `(X 0).det ≠ 0` by `d78b_linear_det_ne_zero_of_wronskian`!
    have hX0_det_and_S : (Matrix.of (X 0)).det ≠ 0 ∧ Matrix.of (Sgr u0) = (Matrix.of (X 0))⁻¹ * Matrix.of (Z 0) := by
      have h0 := hGraphEq.self_of_nhds
      rw [hf_u0] at h0
      have hW0 := hWron 0 (Metric.mem_ball_self hδ_pos)
      exact d78b_linear_det_ne_zero_of_wronskian (Matrix.of (X 0)) (matDeriv 1 X 0)
        (Matrix.of (Z 0)) (matDeriv 1 Z 0) (Matrix.of (Sgr u0)) cW hcW_ne h0.2 h0.1 hW0.1 hW0.2.1
    let S_t : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (X t))⁻¹ * Matrix.of (Z t)
    have hXdetEv : ∀ᶠ t in 𝓝 (0 : ℂ), (Matrix.of (X t)).det ≠ 0 := by
      have hXan0 : ∀ a b : Fin 2, AnalyticAt ℂ (fun t => Matrix.of (X t) a b) 0 := fun a b =>
        d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn 0 (Metric.mem_ball_self hδ_pos)) a) b
      have hdetAn : AnalyticAt ℂ (fun t => (Matrix.of (X t)).det) 0 := by
        have heq : (fun t => (Matrix.of (X t)).det) = fun t => X t 0 0 * X t 1 1 - X t 0 1 * X t 1 0 := by
          funext t; simp [Matrix.det_fin_two]
        rw [heq]; exact ((hXan0 0 0).mul (hXan0 1 1)).sub ((hXan0 0 1).mul (hXan0 1 0))
      exact hdetAn.continuousAt.eventually_ne hX0_det_and_S.1
    have hStAn : AnalyticAt ℂ S_t 0 := by
      have hXan0 : ∀ a b : Fin 2, AnalyticAt ℂ (fun t => Matrix.of (X t) a b) 0 := fun a b =>
        d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn 0 (Metric.mem_ball_self hδ_pos)) a) b
      have hZan0 : ∀ a b : Fin 2, AnalyticAt ℂ (fun t => Matrix.of (Z t) a b) 0 := fun a b =>
        d78b_analyticAt_proj (d78b_analyticAt_proj (hZAn 0 (Metric.mem_ball_self hδ_pos)) a) b
      have hXinvAn : ∀ a b : Fin 2, AnalyticAt ℂ (fun t => (Matrix.of (X t))⁻¹ a b) 0 :=
        AnalyticMatrixInverse.analyticAt_inverse_component (fun t => Matrix.of (X t)) hXan0 hX0_det_and_S.1
      exact d78b_analyticAt_pi fun a => d78b_analyticAt_pi fun b =>
        Finset.analyticAt_fun_sum Finset.univ fun r _ => (hXinvAn a r).mul (hZan0 r b)
    have hSgrEq : Sgr =ᶠ[𝓝 u0] S_t ∘ f_u := by
      have hcontF : Tendsto f_u (𝓝 u0) (𝓝 0) := by rw [← hf_u0]; exact hf_uAn.continuousAt.tendsto
      filter_upwards [hGraphEq, hcontF.eventually hXdetEv] with u hu hdetU
      have h1 := congrArg ((Matrix.of (X (f_u u)))⁻¹ * ·) hu.1
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetU), Matrix.one_mul] at h1
      exact h1
    -- Differentiate `Sgr = S_t ∘ f_u` at `u0` to get `deriv f_u u0 ≠ 0` and `deriv tauRay u0 ≠ 0`!
    have hSgrD1 : matDeriv 1 Sgr u0 = (deriv f_u u0) • matDeriv 1 S_t 0 := by
      ext a b
      have h1 : deriv Sgr u0 = deriv (S_t ∘ f_u) u0 := hSgrEq.deriv_eq
      have hSt0 : HasDerivAt S_t (deriv S_t 0) (f_u u0) := by
        rw [hf_u0]; exact hStAn.differentiableAt.hasDerivAt
      have hcomp := (hSt0.scomp u0 hf_uAn.differentiableAt.hasDerivAt).deriv
      have heq_d : deriv Sgr u0 = deriv f_u u0 • deriv S_t 0 := by
        rw [h1, hcomp]
      unfold matDeriv
      rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, iteratedDeriv_one, iteratedDeriv_one, heq_d]
      rfl
    have hfu_deriv_ne : deriv f_u u0 ≠ 0 := by
      intro h0
      have hdet0 : (matDeriv 1 Sgr u0).det = 0 := by
        rw [hSgrD1, h0, zero_smul, Matrix.det_zero]
      exact hIn0.2.2.2.1 hdet0
    have htau_deriv_ne : deriv tauRay u0 ≠ 0 := by
      have hdf : deriv f_u u0 = lam⁻¹ * deriv tauRay u0 :=
        ((htauRayAn.differentiableAt.hasDerivAt.sub_const tau0).const_mul lam⁻¹).deriv
      rw [hdf] at hfu_deriv_ne
      exact (mul_ne_zero_iff.mp hfu_deriv_ne).2
    -- Prove `matDeriv 2 X 0 + R_0 * X 0 = 0`
    let R0 : Matrix (Fin 2) (Fin 2) ℂ :=
      opticalScreenCurvature g (gamma u0) k0 (fun l => (H 0).col (1, l))
    have hγ0_eq : γ_t 0 = gamma u0 := by
      have h0 : (zc, tau0 + lam * (0 : ℂ)) = eh (gamma u0, z u0) := by
        simp [tau0, heq, hzcEq]; rfl
      change (eh.symm (zc, tau0 + lam * 0)).1 = gamma u0
      rw [h0, eh.left_inv hsrc]
    have hXode0 : matDeriv 2 X 0 + R0 * Matrix.of (X 0) = 0 := by
      ext m l
      rw [Matrix.add_apply, Matrix.zero_apply, d78b_matDeriv_two_eq X 0 m l (hXAn 0 (Metric.mem_ball_self hδ_pos))]
      have hEv1 : (fun t => deriv (fun s => X s m l) t) =ᶠ[𝓝 (0 : ℂ)] fun t => velOf (fVec l) t m := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with t ht
        have h1 := hXd1 t ht m l
        rw [d78b_matDeriv_one_eq X t m l (hXAn t ht).differentiableAt] at h1
        exact h1
      rw [hEv1.deriv_eq]
      have h2 := ((hVarProps' (fVec l)).2.2.1 (hTSG.1 l).2 0 (Metric.mem_ball_self hδ_pos)).2
      have h2m : deriv (fun t => velOf (fVec l) t m) 0 =
          -((opticalScreenCurvature g (γ_t 0) (deriv γ_t 0) (fun a => (H 0).col (1, a))).mulVec (posOf (fVec l) 0)) m :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt 0 h2).deriv
      rw [h2m, hγ0_eq]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, X, R0, k0]
      ring
    -- Calibrate `(X, Z)` by `a_cal^2 = cW⁻¹`, apply `hCalPot` + `hMetPot` + `hProjCov`!
    obtain ⟨a_cal, ha_sq⟩ := d78b_exists_sq cW⁻¹
    have ha_mul : a_cal ^ 2 * cW = 1 := by rw [ha_sq, inv_mul_cancel₀ hcW_ne]
    have ha_ne : a_cal ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide), zero_mul] at ha_mul; exact zero_ne_one ha_mul
    have hSt_det1 : (matDeriv 1 S_t 0).det ≠ 0 :=
      (hCalPot X Z R0 0 cW a_cal ha_mul (hXAn 0 (Metric.mem_ball_self hδ_pos))
        (hZAn 0 (Metric.mem_ball_self hδ_pos)) hXdetEv
        (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) hWron) hXode0).1
    let Xc : ℂ → Fin 2 → Fin 2 → ℂ := fun t m l => a_cal * X t m l
    let Zc : ℂ → Fin 2 → Fin 2 → ℂ := fun t m l => a_cal * Z t m l
    have hXcAn : AnalyticAt ℂ Xc 0 :=
      d78b_analyticAt_pi fun m => d78b_analyticAt_pi fun l =>
        analyticAt_const.mul (d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn 0 (Metric.mem_ball_self hδ_pos)) m) l)
    have hZcAn : AnalyticAt ℂ Zc 0 :=
      d78b_analyticAt_pi fun m => d78b_analyticAt_pi fun l =>
        analyticAt_const.mul (d78b_analyticAt_proj (d78b_analyticAt_proj (hZAn 0 (Metric.mem_ball_self hδ_pos)) m) l)
    have hXcMat : ∀ t, Matrix.of (Xc t) = a_cal • Matrix.of (X t) := fun t => by ext m l; rfl
    have hZcMat : ∀ t, Matrix.of (Zc t) = a_cal • Matrix.of (Z t) := fun t => by ext m l; rfl
    have hXcDet0 : (Matrix.of (Xc 0)).det ≠ 0 := by
      rw [hXcMat 0, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero 2 ha_ne) hX0_det_and_S.1
    have hXcD1 : ∀ᶠ t in 𝓝 (0 : ℂ), matDeriv 1 Xc t = a_cal • matDeriv 1 X t ∧ matDeriv 1 Zc t = a_cal • matDeriv 1 Z t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with t ht
      constructor <;> (ext m l; rw [d78b_matDeriv_one_eq _ t m l, Matrix.smul_apply,
        d78b_matDeriv_one_eq _ t m l, smul_eq_mul])
      · exact ((d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn t ht) m) l).differentiableAt.hasDerivAt.const_mul a_cal).deriv
      · exact (hXAn t ht).differentiableAt
      · exact (d78b_analyticAt_pi fun a => d78b_analyticAt_pi fun b =>
          analyticAt_const.mul (d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn t ht) a) b)).differentiableAt
      · exact ((d78b_analyticAt_proj (d78b_analyticAt_proj (hZAn t ht) m) l).differentiableAt.hasDerivAt.const_mul a_cal).deriv
      · exact (hZAn t ht).differentiableAt
      · exact (d78b_analyticAt_pi fun a => d78b_analyticAt_pi fun b =>
          analyticAt_const.mul (d78b_analyticAt_proj (d78b_analyticAt_proj (hZAn t ht) a) b)).differentiableAt
    have hWronCal : ∀ᶠ t in 𝓝 (0 : ℂ),
        let U := Matrix.of (Xc t)
        let V := matDeriv 1 Xc t
        let Jm := Matrix.of (Zc t)
        let Km := matDeriv 1 Zc t
        U.transpose * Km - V.transpose * Jm = 1 ∧
        U.transpose * V = V.transpose * U ∧ Jm.transpose * Km = Km.transpose * Jm := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos, hXcD1] with t ht ⟨hXd, hZd⟩
      have hW := hWron t ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [hXcMat, hZcMat, hXd, hZd, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, ← smul_sub, hW.1, ← sq, ha_mul, one_smul]
      · simp only [hXcMat, hXd, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW.2.1]
      · simp only [hZcMat, hZd, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW.2.2]
    have hXcOde0 : matDeriv 2 Xc 0 + R0 * Matrix.of (Xc 0) = 0 := by
      have h2 : matDeriv 2 Xc 0 = a_cal • matDeriv 2 X 0 := by
        ext m l
        rw [d78b_matDeriv_two_eq Xc 0 m l hXcAn, Matrix.smul_apply,
          d78b_matDeriv_two_eq X 0 m l (hXAn 0 (Metric.mem_ball_self hδ_pos)), smul_eq_mul]
        have hev1 : (fun t => deriv (fun s => Xc s m l) t) =ᶠ[𝓝 (0 : ℂ)] fun t => a_cal * deriv (fun s => X s m l) t := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with t ht
          exact ((d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn t ht) m) l).differentiableAt.hasDerivAt.const_mul a_cal).deriv
        rw [hev1.deriv_eq]
        exact ((d78b_analyticAt_proj (d78b_analyticAt_proj (hXAn 0 (Metric.mem_ball_self hδ_pos)) m) l).deriv.differentiableAt.hasDerivAt.const_mul a_cal).deriv
      rw [h2, hXcMat 0, Matrix.mul_smul, ← smul_add, hXode0, smul_zero]
    let S_cal : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (Xc t))⁻¹ * Matrix.of (Zc t)
    have hSt_eq_cal : S_cal =ᶠ[𝓝 (0 : ℂ)] S_t := by
      filter_upwards [hXdetEv] with t hdetT
      show (a_cal • Matrix.of (X t))⁻¹ * (a_cal • Matrix.of (Z t)) = (Matrix.of (X t))⁻¹ * Matrix.of (Z t)
      have hinv : (a_cal • Matrix.of (X t))⁻¹ = a_cal⁻¹ • (Matrix.of (X t))⁻¹ := by
        have hmul : (a_cal⁻¹ • (Matrix.of (X t))⁻¹) * (a_cal • Matrix.of (X t)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT)]
        have hdetS : (a_cal • Matrix.of (X t)).det ≠ 0 := by
          rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero 2 ha_ne) hdetT
        have h2 := congrArg (· * (a_cal • Matrix.of (X t))⁻¹) hmul
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetS), Matrix.mul_one,
          Matrix.one_mul] at h2
        exact h2.symm
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
    have hW0 := (hWgeoSubAll (hWlocSubAll hgu0).1).2.2
    have hSymEv0 : ∀ᶠ y in 𝓝 (gamma u0), ∀ a b : Index, g y a b = g y b a :=
      Filter.Eventually.mono (hWgeoOpen.mem_nhds (hWlocSubAll hgu0).1) fun y hy => (hWgeoSubAll hy).2.2.2.1
    have hH0 := hRayProps' 0 (Metric.mem_ball_self hδ_pos)
    have hH0col : (H 0).col (0, 0) = k0 := hH0.2.2.2.2.2.2.1
    have hH0gram : (H 0).transpose * g (gamma u0) * H 0 =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) := by
      rw [← hγ0_eq]; exact hH0.2.2.2.2.2.2.2.2
    have hPot0_cal := hMetPot g (gamma u0) (H 0) Xc Zc 0 hW0.1 hW0.2.2.1 hSymEv0
      hH0.2.2.2.2.2.2.2.1 hH0gram hXcAn hZcAn hXcDet0 hWronCal
      (by simpa only [R0, hH0col] using hXcOde0)
    have hPot0 : opticalPotential S_t 0 = (1 / 2 : ℂ) *
        metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u0))) k0 k0 := by
      have hOpEq : opticalPotential S_cal 0 = opticalPotential S_t 0 := by
        unfold opticalPotential matrixSchwarzian matDeriv
        have hd1 : iteratedDeriv 1 S_cal 0 = iteratedDeriv 1 S_t 0 := hSt_eq_cal.iteratedDeriv_eq 1
        have hd2 : iteratedDeriv 2 S_cal 0 = iteratedDeriv 2 S_t 0 := hSt_eq_cal.iteratedDeriv_eq 2
        have hd3 : iteratedDeriv 3 S_cal 0 = iteratedDeriv 3 S_t 0 := hSt_eq_cal.iteratedDeriv_eq 3
        rw [hd1, hd2, hd3]
      rw [← hOpEq]
      simpa only [S_cal, hH0col] using hPot0_cal
    -- Apply `hProjCov` (`T_5_3_projective_covariance`) to `S_t`, `f_u`, `u0`
    have hCov := (hProjCov S_t f_u u0 (by rw [hf_u0]; exact hStAn) hf_uAn hfu_deriv_ne
      (by rw [hf_u0]; exact hSt_det1)).2
    rw [hf_u0] at hCov
    have hOpSgr : opticalPotential (S_t ∘ f_u) u0 = opticalPotential Sgr u0 := by
      unfold opticalPotential matrixSchwarzian matDeriv
      rw [hSgrEq.symm.iteratedDeriv_eq 1, hSgrEq.symm.iteratedDeriv_eq 2, hSgrEq.symm.iteratedDeriv_eq 3]
    rw [hOpSgr] at hCov
    have hSchwF : iteratedDeriv 3 f_u u0 / deriv f_u u0 - (3 / 2 : ℂ) * (iteratedDeriv 2 f_u u0 / deriv f_u u0) ^ 2 =
        scalarSchwarzian tauRay u0 := d78b_schwarzian_affine_scale tauRay u0 tau0 lam hlam_ne htauRayAn
    have hgam_deriv : deriv gamma u0 = deriv f_u u0 • k0 := by
      have hge : gamma =ᶠ[𝓝 u0] γ_t ∘ f_u := hPathMatch.mono fun u hu => hu.2.2.1
      rw [hge.deriv_eq]
      have hTpos : 0 < T := by linarith [hHit.1, hHit.2.1]
      have hγD : HasDerivAt γ_t k0 (f_u u0) := by
        rw [hf_u0]
        have hdom : (gamma u0, k0, (0 : ℂ)) ∈ flowDom R 5 T :=
          ⟨mem_ball_zero_iff.mp (hWgeoSubAll (hWlocSubAll hgu0).1).1,
            by simpa only [k0, γ_t, xVar, hzcEq] using hk0_norm, by simpa using hTpos⟩
        have hAn := (hHit.2.2.2.2.2.2.2.2.2.1 (gamma u0, k0, 0) hdom).comp_of_eq
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
        have hev : γ_t =ᶠ[𝓝 (0 : ℂ)] γ (gamma u0) k0 :=
          Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht => (hRayProps' t ht).2.2.2.2.2.1
        have hD := (hAn.congr hev.symm).differentiableAt.hasDerivAt
        simpa [k0] using hD
      exact (hγD.scomp u0 hf_uAn.differentiableAt.hasDerivAt).deriv
    refine ⟨htauRayAn, htau_deriv_ne, ?_⟩
    have hRicScale : metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u0)))
        (deriv gamma u0) (deriv gamma u0) =
        (deriv f_u u0) ^ 2 * metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u0))) k0 k0 := by
      rw [hgam_deriv]; unfold metricPair
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hRicScale]
    have h2p : (deriv f_u u0) ^ 2 * opticalPotential S_t 0 = opticalPotential Sgr u0 - (1 / 2 : ℂ) * scalarSchwarzian tauRay u0 := by
      rw [hCov, ← hSchwF]
      have hp2 : (deriv f_u u0) ^ 2 ≠ 0 := pow_ne_zero 2 hfu_deriv_ne
      field_simp [hp2]
    rw [hPot0] at h2p
    linear_combination 2 * h2p
  · -- Part 2: Existence of regular `IsTangentSkyGraph` along EVERY null direction `k` at `x ∈ Wloc`
    intro x hxWloc k hk_ne hk_null
    have hxWgeo : x ∈ Wgeo := (hWlocSubAll hxWloc).1
    have hWx := (hWgeoSubAll hxWgeo).2.2
    obtain ⟨L, s, _, hsNz, hsKod⟩ := hSegre ι C.O C.phi C.alpha C.c C.Q x hWx.2.2.2.2
    -- Step 2.1: Prove `N := Lmat⁻¹ * (g x)⁻¹ * Lmat⁻¹ᵀ = cN • FixedTangent.metric` via `d78b_null_cone_scalar_metric`
    let Lmat : Matrix Index Index ℂ := LinearMap.toMatrix' L.toLinearMap
    let Linv : Matrix Index Index ℂ := LinearMap.toMatrix' L.symm.toLinearMap
    have hLmul : Linv * Lmat = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hLmul' : Lmat * Linv = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hLdet : Lmat.det ≠ 0 := by
      intro h0; have := congrArg Matrix.det hLmul; rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hLinvDet : Linv.det ≠ 0 := by
      intro h0; have := congrArg Matrix.det hLmul; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    let N : Matrix Index Index ℂ := Linv * (g x)⁻¹ * Linv.transpose
    have hNsym : ∀ a b : Index, N a b = N b a := by
      have hgInvSym : ((g x)⁻¹).transpose = (g x)⁻¹ := Matrix.ext fun a b => d78b_inv_symm hWx.2.1 b a
      have hNtr : N.transpose = N := by
        simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hgInvSym, Matrix.mul_assoc]
      intro a b; exact congrFun (congrFun hNtr b) a
    have hNnullDir : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (i : ι) (eh : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)) (lam : ℂ) (δ : ℝ)
          (H : ℂ → Matrix Index Index ℂ),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i ∧
          lam ≠ 0 ∧ 0 < δ ∧
          let k0 := deriv (fun t => (eh.symm (atlasCoord C.phi (C.Q x ab1 ab2 z) i,
            C.tau x ab1 ab2 z i + lam * t)).1) 0
          (g x).mulVec k0 = (lam * s ab1 ab2 z i) • Linv.transpose.mulVec (nullDir (ab1, ab2) z) ∧
          metricPair N (nullDir (ab1, ab2) z) (nullDir (ab1, ab2) z) = 0 := by
      intro ab1 ab2 z
      obtain ⟨i, hNearI, _⟩ := hWhol ab1 ab2 (x, z) ⟨(hWlocSubAll hxWloc).2.1, Set.mem_univ z⟩
      have hi : AtlasInChart C.O (C.Q x ab1 ab2 z) i := hNearI.self_of_nhds
      obtain ⟨eh, lam, δ, H, hsrc, heq, hlam_ne, hδ_pos, _, _, _, hNull0, hRayP, _, _, _, _⟩ :=
        d78b_local_jacobi_variation hGeoUniq hNullFrame hJointJac hCovJac hScrOde hScrPair C hInc g
          ρ₀ R T F γ hHit Wgeo hWgeoOpen (fun y hy => (hWgeoSubAll hy).1)
          (fun y hy => (hWgeoSubAll hy).2.1) (fun y hy => (hWgeoSubAll hy).2.2)
          Wloc (fun y hy => (hWlocSubAll hy).1) (fun y hy => (hWlocSubAll hy).2.2)
          W_inc (fun y hy => (hWlocSubAll hy).2.1) hWhol x hxWloc ab1 ab2 z i hi
      let zc := atlasCoord C.phi (C.Q x ab1 ab2 z) i
      let tau0 := C.tau x ab1 ab2 z i
      let xVar : ℂ → MPt := fun t => (eh.symm (zc, tau0 + lam * t)).1
      let zVar : ℂ → ℂ × ℂ := fun t => (eh.symm (zc, tau0 + lam * t)).2
      let k0 := deriv xVar 0
      -- Show `fderiv q (x, z) (k0, deriv zVar 0) = 0` and `fderiv tau (x, z) (k0, deriv zVar 0) = lam`
      have h0eq : (xVar 0, zVar 0) = (x, z) := by
        have h0 : (zc, tau0 + lam * 0) = eh (x, z) := by simp [zc, tau0, heq]
        change eh.symm (zc, tau0 + lam * 0) = (x, z); rw [h0]; exact eh.left_inv hsrc
      have hLocX := (hWlocSubAll hxWloc).2.2 ab1 ab2 z i hi
      have hqD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) :=
        (d78b_analyticAt_pi hLocX.1).differentiableAt
      have htD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) :=
        hLocX.2.1.differentiableAt
      have hsymmD : DifferentiableAt ℂ eh.symm (zc, tau0) := by
        have hloc := hLocX.2.2
        have hlin : HasDerivAt (fun t : ℂ => (zc, tau0 + lam * t)) ((0 : Fin 5 → ℂ), lam) 0 :=
          d78b_hasDerivAt_prodMk (hasDerivAt_const 0 zc)
            ((((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0).congr_deriv (mul_one lam))
        -- Obtain `DifferentiableAt` of `xVar` and `zVar` directly from `eh.symm` via `hRayP`?
        -- Simpler: `(xVar t, zVar t) = eh.symm (zc, tau0 + lam * t)` and `eh` is `e` with `ContDiffAt 2 eh.symm`!
        -- Wait: we only need `DifferentiableAt xVar 0` and `DifferentiableAt zVar 0`, which follow from `hLocX`
        -- since `eh` matches `jA` everywhere! Let's get `eh.symm` = `e2.symm` near `(zc, tau0)`!
        obtain ⟨e2, hsrc2, heq2, _, hsymm2, _, _, _⟩ := hloc
        have heq_symm : eh.symm =ᶠ[𝓝 (zc, tau0)] e2.symm := by
          have htgt : (zc, tau0) ∈ eh.target := by rw [← heq (x, z)]; exact eh.map_source hsrc
          have htgt2 : (zc, tau0) ∈ e2.target := by
            have h0' : (zc, tau0) = e2 (x, z) := (heq2 (x, z)).symm
            rw [h0']; exact e2.map_source hsrc2
          have hcont : ContinuousAt eh.symm (zc, tau0) := eh.symm.continuousAt htgt
          have h0s : eh.symm (zc, tau0) = (x, z) := by rw [← heq (x, z)]; exact eh.left_inv hsrc
          filter_upwards [eh.open_target.mem_nhds htgt,
            (by rw [← h0s]; exact hcont.tendsto : Tendsto eh.symm (𝓝 (zc, tau0)) (𝓝 (x, z))).eventually
              (e2.open_source.mem_nhds hsrc2)] with u hu1 hu2
          have hr := eh.right_inv hu1
          rw [heq (eh.symm u)] at hr
          have h2 : e2 (eh.symm u) = u := (heq2 (eh.symm u)).trans hr
          calc eh.symm u = e2.symm (e2 (eh.symm u)) := (e2.left_inv hu2).symm
            _ = e2.symm u := by rw [h2]
        exact (hsymm2.differentiableAt (by simp)).congr_of_eventuallyEq heq_symm
      have hlin : HasDerivAt (fun t : ℂ => (zc, tau0 + lam * t)) ((0 : Fin 5 → ℂ), lam) 0 :=
        d78b_hasDerivAt_prodMk (hasDerivAt_const 0 zc)
          ((((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0).congr_deriv (mul_one lam))
      have hpath0 : HasDerivAt (fun t => (xVar t, zVar t)) (k0, deriv zVar 0) 0 := by
        have h0' : (zc, tau0 + lam * (0 : ℂ)) = (zc, tau0) := by simp
        have hsd : HasFDerivAt eh.symm (fderiv ℂ eh.symm (zc, tau0)) (zc, tau0 + lam * 0) := by
          rw [h0']; exact hsymmD.hasFDerivAt
        have hc := hsd.comp_hasDerivAt (0 : ℂ) hlin
        have hxD : DifferentiableAt ℂ xVar 0 :=
          ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc).differentiableAt
        have hzD : DifferentiableAt ℂ zVar 0 :=
          ((ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc).differentiableAt
        exact d78b_hasDerivAt_prodMk hxD.hasDerivAt hzD.hasDerivAt
      have hq0_ker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z)
          (k0, deriv zVar 0) = 0 := by
        have h1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
            (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z)) (xVar 0, zVar 0) := by
          rw [h0eq]; exact hqD.hasFDerivAt
        have h2 := h1.comp_hasDerivAt (0 : ℂ) hpath0
        have h3 : HasDerivAt (fun t => atlasCoord C.phi (C.Q (xVar t) ab1 ab2 (zVar t)) i) 0 0 :=
          (hasDerivAt_const 0 zc).congr_of_eventuallyEq
            (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht => (hRayP t ht).2.2.2.1)
        exact h2.unique h3
      have htau_lam : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z)
          (k0, deriv zVar 0) = lam := by
        have h1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i)
            (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z)) (xVar 0, zVar 0) := by
          rw [h0eq]; exact htD.hasFDerivAt
        have h2 := h1.comp_hasDerivAt (0 : ℂ) hpath0
        have h3 : HasDerivAt (fun t => C.tau (xVar t) ab1 ab2 (zVar t) i) lam 0 :=
          ((((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0).congr_deriv (mul_one lam)).congr_of_eventuallyEq
            (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht => (hRayP t ht).2.2.2.2.1)
        exact h2.unique h3
      have hmul_k0 : (g x).mulVec k0 = (lam * s ab1 ab2 z i) • Linv.transpose.mulVec (nullDir (ab1, ab2) z) := by
        funext p
        have hpair := hWx.2.2.2.1 ab1 ab2 z i hi k0 (deriv zVar 0) hq0_ker (Pi.single p 1)
        unfold affineVerticalPairing at hpair
        rw [htau_lam] at hpair
        have hsk := hsKod (L.symm (Pi.single p 1)) ab1 ab2 z i hi
        rw [LinearEquiv.apply_symm_apply] at hsk
        rw [hsk] at hpair
        have hLHS : ((g x).mulVec k0) p = metricPair (g x) k0 (Pi.single p 1) := by
          unfold metricPair; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single p]
          · rw [hWx.2.1 p r]; simp [mul_comm]
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hpair, Pi.smul_apply, smul_eq_mul, mul_assoc]
        congr 1; congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hLq : L.symm (Pi.single p 1) q = Linv q p :=
          (LinearMap.toMatrix'_apply L.symm.toLinearMap q p).symm
        rw [hLq, mul_comm]
      have hNnull : metricPair N (nullDir (ab1, ab2) z) (nullDir (ab1, ab2) z) = 0 := by
        have hsc_ne : lam * s ab1 ab2 z i ≠ 0 := mul_ne_zero hlam_ne (hsNz ab1 ab2 z i hi)
        have h0' : (lam * s ab1 ab2 z i) ^ 2 * metricPair N (nullDir (ab1, ab2) z) (nullDir (ab1, ab2) z) = 0 := by
          have hk0_eq : k0 = (lam * s ab1 ab2 z i) • ((g x)⁻¹ * Linv.transpose).mulVec (nullDir (ab1, ab2) z) := by
            have h1 := congrArg (g x)⁻¹.mulVec hmul_k0
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWx.2.2.1),
              Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
            exact h1
          have hmp : metricPair (g x) k0 k0 =
              (lam * s ab1 ab2 z i) ^ 2 * metricPair N (nullDir (ab1, ab2) z) (nullDir (ab1, ab2) z) := by
            unfold metricPair N
            rw [hmul_k0, hk0_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have hdot : dotProduct (((g x)⁻¹ * Linv.transpose).mulVec (nullDir (ab1, ab2) z))
                (Linv.transpose.mulVec (nullDir (ab1, ab2) z)) =
                dotProduct (nullDir (ab1, ab2) z) ((Linv * (g x)⁻¹ * Linv.transpose).mulVec (nullDir (ab1, ab2) z)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
                ← Matrix.mul_assoc, dotProduct_comm]
            rw [hdot]; ring
          rw [← hmp]; exact hNull0
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero 2 hsc_ne)
      exact ⟨i, eh, lam, δ, H, hi, hlam_ne, hδ_pos, hmul_k0, hNnull⟩
    have hNnull : ∀ u : MPt, metricPair FixedTangent.metric u u = 0 → metricPair N u u = 0 := by
      intro u hu
      by_cases hu0 : u = 0
      · simp [hu0, metricPair]
      · obtain ⟨⟨ab1, ab2⟩, z, sc, _, hu_fac⟩ := d78b_null_vector_factor u hu0 hu
        obtain ⟨_, _, _, _, _, _, _, _, _, hnd⟩ := hNnullDir ab1 ab2 z
        rw [hu_fac]; unfold metricPair at hnd ⊢
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnd, mul_zero, mul_zero]
    have hNeq : N = N (0, 0) (1, 1) • FixedTangent.metric := d78b_null_cone_scalar_metric N hNsym hNnull
    have hNdet : N.det ≠ 0 := by
      have hgInvDet : ((g x)⁻¹).det ≠ 0 := by
        intro h0; have := congrArg Matrix.det (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWx.2.2.1))
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
      simp only [N, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hLinvDet hgInvDet) hLinvDet
    have hcN_ne : N (0, 0) (1, 1) ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hNeq
      rw [hNeq, Matrix.det_zero] at hNdet; exact hNdet rfl
    -- Factor `u_k := Lmatᵀ * g(x) * k` as `sc • nullDir (ab1, ab2) z0`!
    let u_k : MPt := Lmat.transpose.mulVec ((g x).mulVec k)
    have hu_k_ne : u_k ≠ 0 := by
      intro h0
      have h1 : k = 0 := by
        have h2 := congrArg (fun v => (g x)⁻¹.mulVec (Linv.transpose.mulVec v)) h0
        have htr : Linv.transpose * Lmat.transpose = 1 := by
          rw [← Matrix.transpose_mul, hLmul', Matrix.transpose_one]
        dsimp only [u_k] at h2
        rw [Matrix.mulVec_mulVec ((g x).mulVec k) Linv.transpose Lmat.transpose, htr, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWx.2.2.1),
          Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero] at h2
        exact h2
      exact hk_ne h1
    have hu_k_null : metricPair FixedTangent.metric u_k u_k = 0 := by
      have hN_uk : metricPair N u_k u_k = 0 := by
        have hN_mul : N.mulVec u_k = Linv.mulVec k := by
          have htr : Linv.transpose * Lmat.transpose = 1 := by
            rw [← Matrix.transpose_mul, hLmul', Matrix.transpose_one]
          simp only [N, u_k, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          have hassoc : Linv * ((g x)⁻¹ * (Linv.transpose * (Lmat.transpose * g x))) = Linv := by
            rw [← Matrix.mul_assoc Linv.transpose, htr, Matrix.one_mul,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWx.2.2.1), Matrix.mul_one]
          rw [hassoc]
        unfold metricPair
        rw [hN_mul]
        simp only [u_k]
        have hdot : dotProduct (Lmat.transpose.mulVec ((g x).mulVec k)) (Linv.mulVec k) =
            metricPair (g x) k k := by
          unfold metricPair
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.mulVec_mulVec, hLmul', Matrix.one_mulVec]
        rw [hdot, hk_null]
      rw [hNeq] at hN_uk
      unfold metricPair at hN_uk ⊢
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hN_uk
      exact (mul_eq_zero.mp hN_uk).resolve_left hcN_ne
    obtain ⟨⟨ab1, ab2⟩, z0, sc, hsc_ne, huk_fac⟩ := d78b_null_vector_factor u_k hu_k_ne hu_k_null
    -- Step 2.2: Run `d78b_local_jacobi_variation` at `(x, ab1, ab2, z0, i)` and construct `IsTangentSkyGraph`!
    obtain ⟨i, hNearI, _⟩ := hWhol ab1 ab2 (x, z0) ⟨(hWlocSubAll hxWloc).2.1, Set.mem_univ z0⟩
    have hi0 : AtlasInChart C.O (C.Q x ab1 ab2 z0) i := hNearI.self_of_nhds
    obtain ⟨eh, lam, δ, H, hsrc, heq, hlam_ne, hδ_pos, hδ_le_T, _, hk0_norm, _, hRayP, _, hZDiff, hVarP, hSymp⟩ :=
      d78b_local_jacobi_variation hGeoUniq hNullFrame hJointJac hCovJac hScrOde hScrPair C hInc g
        ρ₀ R T F γ hHit Wgeo hWgeoOpen (fun y hy => (hWgeoSubAll hy).1)
        (fun y hy => (hWgeoSubAll hy).2.1) (fun y hy => (hWgeoSubAll hy).2.2)
        Wloc (fun y hy => (hWlocSubAll hy).1) (fun y hy => (hWlocSubAll hy).2.2)
        W_inc (fun y hy => (hWlocSubAll hy).2.1) hWhol x hxWloc ab1 ab2 z0 i hi0
    let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
    let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
    let zc : Fin 5 → ℂ := q (x, z0)
    let tau0 : ℂ := tauF (x, z0)
    let xVar : (Fin 5 → ℂ) → ℂ → MPt := fun y t => (eh.symm (y, tau0 + lam * t)).1
    let zVar : (Fin 5 → ℂ) → ℂ → ℂ × ℂ := fun y t => (eh.symm (y, tau0 + lam * t)).2
    let γ_t : ℂ → MPt := fun t => xVar zc t
    let k0 : MPt := deriv γ_t 0
    -- Verify `γ_t 0 = x` and `k0 = lam_k • k` with `lam_k ≠ 0`!
    have hγ0 : γ_t 0 = x := by
      have h0 : (zc, tau0 + lam * (0 : ℂ)) = eh (x, z0) := by simp [zc, tau0, q, tauF, heq]
      change (eh.symm (zc, tau0 + lam * 0)).1 = x; rw [h0, eh.left_inv hsrc]
    have hlam_k_ex : ∃ lam_k : ℂ, lam_k ≠ 0 ∧ k0 = lam_k • k := by
      -- Compute `(g x).mulVec k0` just as in `hNnullDir`
      have h0eq : (xVar zc 0, zVar zc 0) = (x, z0) := by
        have h0 : (zc, tau0 + lam * (0 : ℂ)) = eh (x, z0) := by simp [zc, tau0, q, tauF, heq]
        change eh.symm (zc, tau0 + lam * 0) = (x, z0); rw [h0]; exact eh.left_inv hsrc
      have hLocX := (hWlocSubAll hxWloc).2.2 ab1 ab2 z0 i hi0
      have hqD : DifferentiableAt ℂ q (x, z0) := (d78b_analyticAt_pi hLocX.1).differentiableAt
      have htD : DifferentiableAt ℂ tauF (x, z0) := hLocX.2.1.differentiableAt
      have hsymmD : DifferentiableAt ℂ eh.symm (zc, tau0) := by
        obtain ⟨e2, hsrc2, heq2, _, hsymm2, _, _, _⟩ := hLocX.2.2
        have htgt : (zc, tau0) ∈ eh.target := by rw [← heq (x, z0)]; exact eh.map_source hsrc
        have hcont : ContinuousAt eh.symm (zc, tau0) := eh.symm.continuousAt htgt
        have h0s : eh.symm (zc, tau0) = (x, z0) := by rw [← heq (x, z0)]; exact eh.left_inv hsrc
        have heq_symm : eh.symm =ᶠ[𝓝 (zc, tau0)] e2.symm := by
          filter_upwards [eh.open_target.mem_nhds htgt,
            (by rw [← h0s]; exact hcont.tendsto : Tendsto eh.symm (𝓝 (zc, tau0)) (𝓝 (x, z0))).eventually
              (e2.open_source.mem_nhds hsrc2)] with u hu1 hu2
          have hr := eh.right_inv hu1
          rw [heq (eh.symm u)] at hr
          have h2 : e2 (eh.symm u) = u := (heq2 (eh.symm u)).trans hr
          calc eh.symm u = e2.symm (e2 (eh.symm u)) := (e2.left_inv hu2).symm
            _ = e2.symm u := by rw [h2]
        exact (hsymm2.differentiableAt (by simp)).congr_of_eventuallyEq heq_symm
      have hlin : HasDerivAt (fun t : ℂ => (zc, tau0 + lam * t)) ((0 : Fin 5 → ℂ), lam) 0 :=
        d78b_hasDerivAt_prodMk (hasDerivAt_const 0 zc)
          ((((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0).congr_deriv (mul_one lam))
      have hpath0 : HasDerivAt (fun t => (γ_t t, zVar zc t)) (k0, deriv (zVar zc) 0) 0 := by
        have h0' : (zc, tau0 + lam * (0 : ℂ)) = (zc, tau0) := by simp
        have hsd : HasFDerivAt eh.symm (fderiv ℂ eh.symm (zc, tau0)) (zc, tau0 + lam * 0) := by
          rw [h0']; exact hsymmD.hasFDerivAt
        have hc := hsd.comp_hasDerivAt (0 : ℂ) hlin
        exact d78b_hasDerivAt_prodMk
          ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc).differentiableAt.hasDerivAt
          ((ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc).differentiableAt.hasDerivAt
      have hq0_ker : fderiv ℂ q (x, z0) (k0, deriv (zVar zc) 0) = 0 := by
        have h1 : HasFDerivAt q (fderiv ℂ q (x, z0)) (γ_t 0, zVar zc 0) := by rw [h0eq]; exact hqD.hasFDerivAt
        have hq_ev : (q ∘ fun t => (γ_t t, zVar zc t)) =ᶠ[𝓝 (0 : ℂ)] fun _ => zc :=
          Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht => (hRayP t ht).2.2.2.1
        exact (h1.comp_hasDerivAt (0 : ℂ) hpath0).unique ((hasDerivAt_const 0 zc).congr_of_eventuallyEq hq_ev)
      have htau_lam : fderiv ℂ tauF (x, z0) (k0, deriv (zVar zc) 0) = lam := by
        have h1 : HasFDerivAt tauF (fderiv ℂ tauF (x, z0)) (γ_t 0, zVar zc 0) := by rw [h0eq]; exact htD.hasFDerivAt
        have ht_ev : (tauF ∘ fun t => (γ_t t, zVar zc t)) =ᶠ[𝓝 (0 : ℂ)] fun t => tau0 + lam * id t :=
          Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht => (hRayP t ht).2.2.2.2.1
        exact (h1.comp_hasDerivAt (0 : ℂ) hpath0).unique
          (((((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add tau0).congr_deriv (mul_one lam)).congr_of_eventuallyEq ht_ev)
      have hmul_k0 : (g x).mulVec k0 = (lam * s ab1 ab2 z0 i) • Linv.transpose.mulVec (nullDir (ab1, ab2) z0) := by
        funext p
        have hpair := hWx.2.2.2.1 ab1 ab2 z0 i hi0 k0 (deriv (zVar zc) 0) hq0_ker (Pi.single p 1)
        unfold affineVerticalPairing at hpair
        rw [htau_lam] at hpair
        have hsk := hsKod (L.symm (Pi.single p 1)) ab1 ab2 z0 i hi0
        rw [LinearEquiv.apply_symm_apply] at hsk
        rw [hsk] at hpair
        have hLHS : ((g x).mulVec k0) p = metricPair (g x) k0 (Pi.single p 1) := by
          unfold metricPair; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single p]
          · rw [hWx.2.1 p r]; simp [mul_comm]
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hpair, Pi.smul_apply, smul_eq_mul, mul_assoc]
        congr 1; congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hLq : L.symm (Pi.single p 1) q' = Linv q' p :=
          (LinearMap.toMatrix'_apply L.symm.toLinearMap q' p).symm
        rw [hLq, mul_comm]
      have hmul_k : (g x).mulVec k = sc • Linv.transpose.mulVec (nullDir (ab1, ab2) z0) := by
        have htr : Linv.transpose * Lmat.transpose = 1 := by
          rw [← Matrix.transpose_mul, hLmul', Matrix.transpose_one]
        have h1 := congrArg Linv.transpose.mulVec huk_fac
        dsimp only [u_k] at h1
        rw [Matrix.mulVec_mulVec ((g x).mulVec k) Linv.transpose Lmat.transpose, htr, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        exact h1
      let lam_k : ℂ := lam * s ab1 ab2 z0 i / sc
      refine ⟨lam_k, div_ne_zero (mul_ne_zero hlam_ne (hsNz ab1 ab2 z0 i hi0)) hsc_ne, ?_⟩
      have hgm : (g x).mulVec k0 = (g x).mulVec (lam_k • k) := by
        rw [hmul_k0, Matrix.mulVec_smul, hmul_k, smul_smul]
        congr 1; exact (div_mul_cancel₀ _ hsc_ne).symm
      have h1 := congrArg (g x)⁻¹.mulVec hgm
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWx.2.2.1), Matrix.one_mulVec, Matrix.one_mulVec] at h1
    obtain ⟨lam_k, hlam_k_ne, hk0_lam⟩ := hlam_k_ex
    -- Step 2.3: Invert `Ψ : ker(C.alpha i zc) → (Fin 2 → ℂ) × (Fin 2 → ℂ)` to build symplectic frame `(eVec, fVec)`
    let posOf : (Fin 5 → ℂ) → ℂ → Fin 2 → ℂ :=
      fun v t => cauchyScreenCoordinate (H t) (fderiv ℂ (fun y => xVar y t) zc v)
    let velOf : (Fin 5 → ℂ) → ℂ → Fin 2 → ℂ :=
      fun v t => cauchyScreenCoordinate (H t) (fderiv ℂ (fun y => deriv (xVar y) t) zc v +
        christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t))
    have hpos_lin : ∀ (t : ℂ), ∃ Lpos : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), ∀ v, Lpos v = posOf v t := by
      intro t
      refine ⟨{ toFun := fun v => posOf v t
                map_add' := fun u v => by
                  unfold posOf cauchyScreenCoordinate
                  rw [map_add, Matrix.mulVec_add]; rfl
                map_smul' := fun c v => by
                  unfold posOf cauchyScreenCoordinate
                  rw [map_smul, Matrix.mulVec_smul]; rfl }, fun _ => rfl⟩
    have hvel_lin : ∀ (t : ℂ), ∃ Lvel : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), ∀ v, Lvel v = velOf v t := by
      intro t
      refine ⟨{ toFun := fun v => velOf v t
                map_add' := fun u v => by
                  unfold velOf cauchyScreenCoordinate
                  have hchr_add : christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc (u + v)) (deriv γ_t t) =
                      christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc u) (deriv γ_t t) +
                      christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t) := by
                    funext m; unfold christoffelAction
                    simp only [map_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
                  rw [map_add, hchr_add]
                  have hre : (fderiv ℂ (fun y => deriv (xVar y) t) zc u + fderiv ℂ (fun y => deriv (xVar y) t) zc v) +
                      (christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc u) (deriv γ_t t) +
                       christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t)) =
                      (fderiv ℂ (fun y => deriv (xVar y) t) zc u +
                       christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc u) (deriv γ_t t)) +
                      (fderiv ℂ (fun y => deriv (xVar y) t) zc v +
                       christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t)) := by abel
                  rw [hre, Matrix.mulVec_add]; rfl
                map_smul' := fun c v => by
                  unfold velOf cauchyScreenCoordinate
                  have hchr_smul : christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc (c • v)) (deriv γ_t t) =
                      c • christoffelAction g (γ_t t) (fderiv ℂ (fun y => xVar y t) zc v) (deriv γ_t t) := by
                    funext m; unfold christoffelAction
                    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
                  rw [map_smul, hchr_smul, ← smul_add, Matrix.mulVec_smul]; rfl }, fun _ => rfl⟩
    let Kα : Submodule ℂ (Fin 5 → ℂ) := LinearMap.ker (C.alpha i zc).toLinearMap
    let Ψ : Kα →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
      { toFun := fun v => (posOf v.1 0, velOf v.1 0)
        map_add' := fun u v => Prod.ext
          (by obtain ⟨Lp, hLp⟩ := hpos_lin 0; change posOf (u.1 + v.1) 0 = posOf u.1 0 + posOf v.1 0; rw [← hLp, ← hLp, ← hLp, map_add])
          (by obtain ⟨Lv, hLv⟩ := hvel_lin 0; change velOf (u.1 + v.1) 0 = velOf u.1 0 + velOf v.1 0; rw [← hLv, ← hLv, ← hLv, map_add])
        map_smul' := fun c v => Prod.ext
          (by obtain ⟨Lp, hLp⟩ := hpos_lin 0; change posOf (c • v.1) 0 = c • posOf v.1 0; rw [← hLp, ← hLp, map_smul])
          (by obtain ⟨Lv, hLv⟩ := hvel_lin 0; change velOf (c • v.1) 0 = c • velOf v.1 0; rw [← hLv, ← hLv, map_smul]) }
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hp0 : posOf v.1 0 = 0 := congrArg Prod.fst hv
      have hv0 : velOf v.1 0 = 0 := congrArg Prod.snd hv
      have hzcU : zc ∈ C.U i := d78b_atlasCoord_mem_U hInc.1 hi0
      have hndeg := hInc.2.1.2.2.2.1 i zc hzcU v.1 v.2
      have hzero : v.1 = 0 := hndeg fun u hu => by
        have hs := hSymp v.1 u v.2 hu 0 (Metric.mem_ball_self hδ_pos)
        change lam * formDeriv (C.alpha i) zc v.1 u = dotProduct (velOf v.1 0) (posOf u 0) -
          dotProduct (velOf u 0) (posOf v.1 0) at hs
        rw [hp0, hv0, dotProduct_zero, zero_dotProduct, sub_self] at hs
        exact (mul_eq_zero.mp hs).resolve_left hlam_ne
      exact Subtype.ext hzero
    have hfinK : Module.finrank ℂ Kα = 4 := by
      have hzcU : zc ∈ C.U i := d78b_atlasCoord_mem_U hInc.1 hi0
      have hne : C.alpha i zc ≠ 0 := hInc.2.1.2.2.1 i zc hzcU
      have hrng : LinearMap.range (C.alpha i zc).toLinearMap = ⊤ := by
        rw [Submodule.eq_top_iff']
        obtain ⟨u0, hu0⟩ : ∃ u0 : Fin 5 → ℂ, C.alpha i zc u0 ≠ 0 := by
          by_contra hall
          apply hne; apply ContinuousLinearMap.ext; intro u; by_contra hu; exact hall ⟨u, hu⟩
        intro c
        exact ⟨(c / C.alpha i zc u0) • u0, by simp [div_mul_cancel₀ _ hu0]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (C.alpha i zc).toLinearMap
      rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
      change 1 + Module.finrank ℂ Kα = 5 at hrn
      omega
    have hfinCod : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) = 4 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
    have hΨ_surj : Function.Surjective Ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinK.trans hfinCod.symm)).mp hΨ_inj
    choose fSub hfSub using fun k : Fin 2 => hΨ_surj (Pi.single k 1, 0)
    choose eSub heSub using fun k : Fin 2 => hΨ_surj (0, -(Pi.single k 1))
    let fVec : Fin 2 → (Fin 5 → ℂ) := fun k => (fSub k).1
    let eVec : Fin 2 → (Fin 5 → ℂ) := fun k => (eSub k).1
    -- Step 2.4: Build `IsNormalizedScreenJacobiPair δ R_t Y V Z W` and apply `hNormGraph`
    let R_t : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      opticalScreenCurvature g (γ_t t) (deriv γ_t t) ((H t).col ∘ fun l => (1, l))
    let Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => Matrix.of fun m l => posOf (fVec l) t m
    let V : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => Matrix.of fun m l => velOf (fVec l) t m
    let Z : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => Matrix.of fun m l => -posOf (eVec l) t m
    let W : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => Matrix.of fun m l => -velOf (eVec l) t m
    have hNormPair : IsNormalizedScreenJacobiPair δ R_t Y V Z W := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext m l
        have h1 := congrFun (congrArg Prod.fst (hfSub l)) m
        simpa [Y, Ψ, fVec, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
      · ext m l
        have h1 := congrFun (congrArg Prod.snd (hfSub l)) m
        simpa [V, Ψ, fVec] using h1
      · ext m l
        have h1 := congrFun (congrArg Prod.fst (heSub l)) m
        simpa [Z, Ψ, eVec] using h1
      · ext m l
        have h1 := congrFun (congrArg Prod.snd (heSub l)) m
        simp only [W, Matrix.of_apply, Matrix.one_apply]
        have h1' : velOf (eVec l) 0 m = -(Pi.single (M := fun _ : Fin 2 => ℂ) l (1 : ℂ) m) := by simpa [Ψ, eVec] using h1
        rw [h1', neg_neg, Pi.single_apply]
      · intro t ht m l
        have htB : t ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr ht
        have hfODE := (hVarP (fVec l)).2.2.1 (fSub l).2 t htB
        have heODE := (hVarP (eVec l)).2.2.1 (eSub l).2 t htB
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t hfODE.1
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t hfODE.2
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t heODE.1).neg
        · have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) m).hasFDerivAt.comp_hasDerivAt t heODE.2).neg
          refine h1.congr_deriv ?_
          show -((-(R_t t).mulVec (posOf (eVec l) t)) m) = (-(R_t t * Z t)) m l
          simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.neg_apply, Z, Matrix.of_apply]
          simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hRsym : ∀ t : ℂ, ‖t‖ < δ → (R_t t).transpose = R_t t := by
      intro t ht
      have htB : t ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr ht
      have hWt := (hWgeoSubAll (hRayP t htB).2.1).2.2
      have hSymEv : ∀ᶠ y in 𝓝 (γ_t t), ∀ a b : Index, g y a b = g y b a :=
        Filter.Eventually.mono (hWgeoOpen.mem_nhds (hRayP t htB).2.1) fun y hy => (hWgeoSubAll hy).2.2.2.1
      exact hTidalSym g (γ_t t) (deriv γ_t t) ((H t).col ∘ fun l => (1, l)) hWt.1 hWt.2.2.1 hSymEv
    obtain ⟨δ', hδ'_pos, hδ'_le, hGraphP⟩ := hNormGraph δ R_t Y V Z W hδ_pos hRsym hNormPair
    let Sgr : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Y t)⁻¹ * Z t
    refine ⟨i, zc, ab1, ab2, γ_t, zVar zc, eVec, fVec, Metric.ball (0 : ℂ) δ', Sgr, lam_k,
      hlam_k_ne, Metric.mem_ball_self hδ'_pos, hγ0, hk0_lam, ?_⟩
    -- Verify EVERY clause of `IsTangentSkyGraph` on `ball 0 δ'`!
    refine ⟨fun k => ⟨(eSub k).2, (fSub k).2⟩, ?_, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
    · refine ⟨-lam⁻¹, neg_ne_zero.mpr (inv_ne_zero hlam_ne), fun k l => ⟨?_, ?_, ?_⟩⟩
      · have hs := hSymp (eVec k) (eVec l) (eSub k).2 (eSub l).2 0 (Metric.mem_ball_self hδ_pos)
        change lam * formDeriv (C.alpha i) zc (eVec k) (eVec l) =
          dotProduct (velOf (eVec k) 0) (posOf (eVec l) 0) - dotProduct (velOf (eVec l) 0) (posOf (eVec k) 0) at hs
        have hp1 : posOf (eVec l) 0 = 0 := congrArg Prod.fst (heSub l)
        have hp2 : posOf (eVec k) 0 = 0 := congrArg Prod.fst (heSub k)
        rw [hp1, hp2, dotProduct_zero, dotProduct_zero, sub_self] at hs
        exact (mul_eq_zero.mp hs).resolve_left hlam_ne
      · have hs := hSymp (fVec k) (fVec l) (fSub k).2 (fSub l).2 0 (Metric.mem_ball_self hδ_pos)
        change lam * formDeriv (C.alpha i) zc (fVec k) (fVec l) =
          dotProduct (velOf (fVec k) 0) (posOf (fVec l) 0) - dotProduct (velOf (fVec l) 0) (posOf (fVec k) 0) at hs
        have hv1 : velOf (fVec k) 0 = 0 := congrArg Prod.snd (hfSub k)
        have hv2 : velOf (fVec l) 0 = 0 := congrArg Prod.snd (hfSub l)
        rw [hv1, hv2, zero_dotProduct, zero_dotProduct, sub_self] at hs
        exact (mul_eq_zero.mp hs).resolve_left hlam_ne
      · have hs := hSymp (eVec k) (fVec l) (eSub k).2 (fSub l).2 0 (Metric.mem_ball_self hδ_pos)
        change lam * formDeriv (C.alpha i) zc (eVec k) (fVec l) =
          dotProduct (velOf (eVec k) 0) (posOf (fVec l) 0) - dotProduct (velOf (fVec l) 0) (posOf (eVec k) 0) at hs
        have h1 : velOf (eVec k) 0 = -(Pi.single k 1) := congrArg Prod.snd (heSub k)
        have h2 : posOf (fVec l) 0 = Pi.single l 1 := congrArg Prod.fst (hfSub l)
        have h3 : velOf (fVec l) 0 = 0 := congrArg Prod.snd (hfSub l)
        rw [h1, h2, h3, zero_dotProduct, sub_zero] at hs
        have hdp : dotProduct (-(Pi.single k (1 : ℂ))) (Pi.single l 1) = if k = l then -1 else 0 := by
          fin_cases k <;> fin_cases l <;> simp [dotProduct, Pi.single_apply]
        rw [hdp] at hs
        by_cases hkl : k = l
        · subst hkl; simp only [ite_true] at hs ⊢
          have h2' := congrArg (lam⁻¹ * ·) hs
          rwa [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul, mul_neg_one] at h2'
        · simp only [hkl, ite_false] at hs ⊢
          exact (mul_eq_zero.mp hs).resolve_left hlam_ne
    · intro t ht
      have htB : t ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ'_le)
      have hev : γ_t =ᶠ[𝓝 t] γ x k0 :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds htB) fun s hs => (hRayP s hs).2.2.2.2.2.1
      have hdom : (x, k0, t) ∈ flowDom R 5 T := by
        have hR : ‖x‖ < R := mem_ball_zero_iff.mp (hWgeoSubAll hxWgeo).1
        have hK : ‖k0‖ < 5 := hk0_norm
        have hT : ‖t‖ < T := lt_of_lt_of_le (mem_ball_zero_iff.mp htB) hδ_le_T
        exact ⟨hR, hK, hT⟩
      have hAn := (hHit.2.2.2.2.2.2.2.2.2.1 (x, k0, t) hdom).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
      exact (hAn.congr hev.symm).differentiableAt.differentiableWithinAt
    · exact hZDiff.mono fun t ht =>
        mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ'_le)
    · intro t ht
      have htB : t ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ'_le)
      have hYan : ∀ a b : Fin 2, AnalyticAt ℂ (fun s => Y s a b) t := fun a b =>
        d78b_analyticAt_proj ((hVarP (fVec b)).1 t htB) a
      have hZan : ∀ a b : Fin 2, AnalyticAt ℂ (fun s => Z s a b) t := fun a b =>
        (d78b_analyticAt_proj ((hVarP (eVec b)).1 t htB) a).neg
      have hYdet : (Y t).det ≠ 0 := (hGraphP t (mem_ball_zero_iff.mp ht)).1
      have hYinv : ∀ a b : Fin 2, AnalyticAt ℂ (fun s => (Y s)⁻¹ a b) t :=
        AnalyticMatrixInverse.analyticAt_inverse_component Y hYan hYdet
      have hSAn : AnalyticAt ℂ Sgr t :=
        d78b_analyticAt_pi fun a => d78b_analyticAt_pi fun b =>
          Finset.analyticAt_fun_sum Finset.univ fun r _ => (hYinv a r).mul (hZan r b)
      exact hSAn.differentiableAt.differentiableWithinAt
    · intro t ht
      have htB : t ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hδ'_le)
      have hGP := hGraphP t (mem_ball_zero_iff.mp ht)
      have hRP := hRayP t htB
      refine ⟨hRP.2.2.1, hRP.2.2.2.1, fun k l => congrFun (congrFun hGP.2.1 l) k, hGP.2.2.1, ?_, ?_⟩
      · -- Show every `eVec k + ∑ l, Sgr t k l • fVec l` is in the image of `fderiv (Q (γ_t t))`
        obtain ⟨Lpos, hLpos⟩ := hpos_lin t
        let LposK : Kα →ₗ[ℂ] (Fin 2 → ℂ) := Lpos.comp Kα.subtype
        let dq : (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ) := (fderiv ℂ (fun w' => q (γ_t t, w')) (zVar zc t)).toLinearMap
        have hdq_ker : ∀ w : ℂ × ℂ, C.alpha i zc (dq w) = 0 := fun w => by
          have hl := (hWgeoSubAll hRP.2.1).2.2.2.2.2.2.2.2.1 ab1 ab2 (zVar zc t) i hRP.2.2.1 w
          rwa [show atlasCoord C.phi (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i = zc from hRP.2.2.2.1] at hl
        let dqK : (ℂ × ℂ) →ₗ[ℂ] Kα := LinearMap.codRestrict Kα dq hdq_ker
        have hdq_inj : Function.Injective dqK := fun w1 w2 h =>
          (hWgeoSubAll hRP.2.1).2.2.2.2.2.2.2.1.2 ab1 ab2 (zVar zc t) i hRP.2.2.1 (congrArg Subtype.val h)
        have hRangeSub : LinearMap.range dqK ≤ LinearMap.ker LposK := by
          rintro _ ⟨w, rfl⟩
          change Lpos (dq w) = 0
          rw [hLpos]
          exact (hVarP (dq w)).2.2.2 t htB w rfl
        have hLposK_surj : Function.Surjective LposK := by
          intro b
          let c : Fin 2 → ℂ := (Y t)⁻¹.mulVec b
          refine ⟨∑ l : Fin 2, c l • fSub l, ?_⟩
          have heval : LposK (∑ l : Fin 2, c l • fSub l) = (Y t).mulVec c := by
            funext m
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              LposK, LinearMap.comp_apply, Submodule.coe_subtype, hLpos, Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
            refine Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [heval, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGP.1), Matrix.one_mulVec]
        have hfinKer : Module.finrank ℂ (LinearMap.ker LposK) = 2 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker LposK
          rw [LinearMap.range_eq_top.mpr hLposK_surj, finrank_top, Module.finrank_fin_fun, hfinK] at hrn
          omega
        have hfinRng : Module.finrank ℂ (LinearMap.range dqK) = 2 := by
          rw [LinearMap.finrank_range_of_inj hdq_inj, Module.finrank_prod, Module.finrank_self]
        have hRangeEq : LinearMap.range dqK = LinearMap.ker LposK :=
          Submodule.eq_of_le_of_finrank_eq hRangeSub (hfinRng.trans hfinKer.symm)
        intro k
        let gSub : Kα := eSub k + ∑ l : Fin 2, Sgr t k l • fSub l
        have hgKer : gSub ∈ LinearMap.ker LposK := by
          change Lpos gSub.1 = 0
          rw [hLpos]
          have hlin : posOf gSub.1 t = posOf (eVec k) t + ∑ l : Fin 2, Sgr t k l • posOf (fVec l) t := by
            have h1 : gSub.1 = eVec k + ∑ l : Fin 2, Sgr t k l • fVec l := by
              simp [gSub, eVec, fVec]
            rw [h1, ← hLpos, map_add, map_sum]
            rw [hLpos]
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, hLpos]
          rw [hlin]
          funext m
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hYZ : (Y t * Matrix.of (Sgr t)) m k = Z t m k := by
            show (Y t * ((Y t)⁻¹ * Z t)) m k = Z t m k
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGP.1), Matrix.one_mul]
          have hSymS : ∀ l, Sgr t k l = Sgr t l k := fun l => congrFun (congrFun hGP.2.1 l) k
          have hsum : (∑ l : Fin 2, Sgr t k l * posOf (fVec l) t m) = (Y t * Matrix.of (Sgr t)) m k := by
            simp only [Matrix.mul_apply, Y, Matrix.of_apply]
            refine Finset.sum_congr rfl fun l _ => by rw [hSymS l, mul_comm]
          rw [hsum, hYZ]
          simp only [Z, Matrix.of_apply]; ring
        rw [← hRangeEq] at hgKer
        obtain ⟨w, hw⟩ := hgKer
        refine ⟨w, ?_⟩
        have hval : fderiv ℂ (fun w' => atlasCoord C.phi (C.Q (γ_t t) ab1 ab2 w') i) (zVar zc t) w = gSub.1 :=
          congrArg Subtype.val hw
        rw [hval]; simp [gSub, eVec, fVec]
      · -- Conversely, expand any `fderiv (Q (γ_t t)) w` in the basis `(eVec, fVec)` of `Kα`!
        intro w
        have hmemK : fderiv ℂ (fun w' => q (γ_t t, w')) (zVar zc t) w ∈ Kα := by
          have hl := (hWgeoSubAll hRP.2.1).2.2.2.2.2.2.2.2.1 ab1 ab2 (zVar zc t) i hRP.2.2.1 w
          rwa [show atlasCoord C.phi (C.Q (γ_t t) ab1 ab2 (zVar zc t)) i = zc from hRP.2.2.2.1] at hl
        let vSub : Kα := ⟨fderiv ℂ (fun w' => q (γ_t t, w')) (zVar zc t) w, hmemK⟩
        -- Expand `vSub = ∑ k, c k • eSub k + ∑ l, d l • fSub l` using `Ψ`!
        let c : Fin 2 → ℂ := fun k => -(Ψ vSub).2 k
        let d : Fin 2 → ℂ := fun l => (Ψ vSub).1 l
        have hvExp : vSub = ∑ k : Fin 2, c k • eSub k + ∑ l : Fin 2, d l • fSub l := by
          apply hΨ_inj
          simp only [map_add, map_sum, map_smul, heSub, hfSub]
          apply Prod.ext <;> (funext m; fin_cases m <;> simp [c, d])
        have hvVal : vSub.1 = ∑ k : Fin 2, c k • eVec k + ∑ l : Fin 2, d l • fVec l := by
          have h1 := congrArg Subtype.val hvExp
          simpa [eVec, fVec] using h1
        have hpos0 : posOf vSub.1 t = 0 := (hVarP vSub.1).2.2.2 t htB w rfl
        obtain ⟨Lpos, hLpos⟩ := hpos_lin t
        have hYZ0 : (Y t).mulVec d + (Z t).mulVec (-c) = 0 := by
          rw [← hLpos, hvVal, map_add, map_sum, map_sum] at hpos0
          have hmap : ∀ (s : ℂ) (v : Fin 5 → ℂ), Lpos (s • v) = s • posOf v t := fun s v => by rw [map_smul, hLpos]
          simp only [hmap] at hpos0
          funext m
          have hm := congrFun hpos0 m
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Y, Z, Matrix.of_apply, Pi.neg_apply, Pi.zero_apply]
          have h1 : (∑ l : Fin 2, posOf (fVec l) t m * d l) = ∑ l : Fin 2, d l * posOf (fVec l) t m :=
            Finset.sum_congr rfl fun l _ => mul_comm _ _
          have h2 : (∑ k : Fin 2, -posOf (eVec k) t m * -c k) = ∑ k : Fin 2, c k * posOf (eVec k) t m :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [h1, h2, add_comm]; exact hm
        have hd_eq : d = (Matrix.of (Sgr t)).mulVec c := by
          have h1 := (hGP.2.2.2.1 d (-c)).mp hYZ0
          rw [Matrix.mulVec_neg, neg_neg] at h1
          exact h1
        refine ⟨c, ?_⟩
        change vSub.1 = ∑ k : Fin 2, c k • (eVec k + ∑ l : Fin 2, Sgr t k l • fVec l)
        rw [hvVal, hd_eq]
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hSymS : Sgr t l k = Sgr t k l := (congrFun (congrFun hGP.2.1 l) k).symm
        rw [hSymS, mul_comm]

theorem S_5_7_d78_schwarzian_ricci_einstein_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hHitFam : T_4_2_family_hit_flow_data)
    (hGeoUniq : T_4_2_geodesic_unique)
    (hSegre : T_4_3_sky_segre_frame)
    (hNullFrame : T_5_3_initial_sky_null_frame)
    (hJointJac : T_5_3_joint_metric_jacobi_realization)
    (hCovJac : T_5_3_geodesic_covariant_jacobi)
    (hScrOde : T_5_3_cauchy_screen_jacobi_ode)
    (hScrPair : T_5_3_metric_pair_in_one_screen)
    (hMetPot : T_5_3_metric_jacobi_potential)
    (hCalPot : T_5_3_calibrated_screen_graph_potential)
    (hNormGraph : T_5_3_normalized_jacobi_graph)
    (hTidalSym : T_5_3_screen_tidal_symmetric)
    (hProjCov : T_5_3_projective_covariance)
    (hProl : T_5_4_normal_tractor_prolongation_v1)
    (hOsg : T_holo_osgood) :
    T_5_7_d78_schwarzian_ricci_einstein_v1 := by
  have hMain : ∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      ∀ g : MetricField, CalibratedAffineRecovers C g → g 0 = FixedTangent.metric →
        ∃ W ∈ 𝓝 (0 : MPt),
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            ∀ u0 ∈ D, gamma u0 ∈ W →
              AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
              scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 =
                -metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
                  (gamma u0))) (deriv gamma u0) (deriv gamma u0)) ∧
          (∀ x ∈ W, ∀ k : MPt, k ≠ 0 → metricPair (g x) k k = 0 →
            ∃ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ) (lam : ℂ),
              lam ≠ 0 ∧ (0 : ℂ) ∈ D ∧ gamma 0 = x ∧ deriv gamma 0 = lam • k ∧
              IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr) :=
    fun ι C hInc hLift g hRec hg0 =>
      d78b_master_schwarzian_ricci hBridge hHitFam hGeoUniq hSegre hNullFrame hJointJac
        hCovJac hScrOde hScrPair hMetPot hCalPot hNormGraph hTidalSym hProjCov hOsg
        C hInc hLift g hRec hg0
  refine ⟨hMain, ?_⟩
  intro Λ ι C hObj
  have hInc := hObj.1
  have hTor := hObj.2.2.2.1
  have hLift := hObj.2.2.2.2.1
  have hMark0 := hObj.2.2.2.2.2.2.2.2.1
  have hProjExt := hObj.2.2.2.2.2.2.2.2.2.1
  have hLamEq := hObj.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨g0, hg0Rec, hg0At0⟩, hUniq⟩ := hBridge.2.2.1 ι C hInc hTor hLift hMark0
  have hRecEin : ∀ g : MetricField, CalibratedAffineRecovers C g → IsMarkedEinsteinGerm Λ g := by
    intro g hRec
    have hgAt0 : g 0 = FixedTangent.metric := (hUniq g g0 hRec hg0Rec).self_of_nhds.trans hg0At0
    obtain ⟨W1, hW1, hSchwRic, hExTSG⟩ := hMain ι C hInc hLift g hRec hgAt0
    obtain ⟨W2, hW2⟩ := hProjExt
    have hNullRic : ∀ᶠ x in 𝓝 (0 : MPt), ∀ k : MPt, metricPair (g x) k k = 0 →
        metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x)) k k = 0 := by
      filter_upwards [hW1, hW2.1] with x hx1 hx2 k hkNull
      by_cases hk0 : k = 0
      · simp [hk0, metricPair]
      · obtain ⟨i, zc, ab1, ab2, gamma, z, eVec, fVec, D, Sgr, lam, hlam_ne, h0D, hgam0, hder0, hTSG⟩ :=
          hExTSG x hx1 k hk0 hkNull
        have hSR := (hSchwRic i zc ab1 ab2 gamma z eVec fVec D Sgr hTSG 0 h0D (by rwa [hgam0])).2.2
        have hPE := (hW2.2 i zc ab1 ab2 gamma z eVec fVec D Sgr hTSG 0 h0D (by rwa [hgam0])).2.2.1
        rw [hPE, sub_self, hgam0, hder0] at hSR
        have hsc : metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x))
            (lam • k) (lam • k) =
            lam ^ 2 * metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x)) k k := by
          unfold metricPair
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hsc] at hSR
        have h0' : lam ^ 2 * metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x)) k k = 0 := by
          linear_combination hSR
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero 2 hlam_ne)
    exact d78b_einstein_of_null_ricci hHitFam hProl Λ g hRec.1 (hRec.2.mono fun x hx => hx.1)
      hgAt0 (hLamEq g hRec) hNullRic
  exact ⟨⟨g0, hg0Rec, hRecEin g0 hg0Rec⟩, hRecEin⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
