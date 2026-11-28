module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_ten_coframe_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_quotient_submersion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_normal_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_tractor_transport_inverse_bound_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_canonical_tractor_affine_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_joint_iterated_fderiv_cauchy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_contact_bundle_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_iff_record
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_canonical_conj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Proof of `T_6_1_cartan_family_uniform_geometry_v1` (Card 15, Block F — Proposition 6.1 Plan B)

Assembles Blocks A, A2, B, C-1, C-2, D, and E together with the packed contour record family
and §4.2 canonical ray compatibility to prove all 6 conjuncts of Proposition 6.1 Plan B.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields FiniteCurvature Filter Set Topology WithLp
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open NormalizedQGroupedInput FullTensorHermitianNorm
open OriginalCartanTransport OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalCartanStandardExtension OriginalCartanNativePrimitives
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalLeviCivita OriginalHorizontalCurvature OriginalHorizontalEinstein
open OriginalHorizontalFreeRecord
open UniformNativeCartanFamily UniformOriginalEinsteinMetric DirectionalDerivatives SpinConnectionAlgebra
open scoped BigOperators NNReal ENNReal

/-! ### Pure-Mathlib normal-series analyticity helpers (no unverified project module imports) -/

private theorem p61_vectorCauchyFDerivBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {r C : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ f (Metric.closedBall x r))
    (hb : ∀ y ∈ Metric.closedBall x r, ‖f y‖ ≤ C) : ‖fderiv ℂ f x‖ ≤ C / r := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x (Metric.mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC hr.le) fun v hv => ?_
  have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let L : ℂ → E := fun z => x + z • v
  have hL (z : ℂ) : HasDerivAt L v z := by
    simpa only [L, one_smul] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hmaps : MapsTo L (Metric.closedBall 0 (r / ‖v‖)) (Metric.closedBall x r) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x + z • v - x‖ ≤ r
    rw [add_sub_cancel_left, norm_smul]
    exact (le_div_iff₀ hv0).mp hz
  have hdiff : DifferentiableOn ℂ (f ∘ L) (Metric.closedBall 0 (r / ‖v‖)) :=
    hd.comp (fun z _ => (hL z).differentiableAt.differentiableWithinAt) hmaps
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hv0)
    (hdiff.diffContOnCl_ball subset_rfl) (fun z hz => hb _ (hmaps (Metric.sphere_subset_closedBall hz)))
  have hf := hd.differentiableAt (Metric.closedBall_mem_nhds x hr)
  have hderiv := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hL 0) (by simp [L])).deriv
  rw [hderiv, div_div_eq_mul_div] at hbound
  calc
    ‖fderiv ℂ f x v‖ ≤ C * ‖v‖ / r := hbound
    _ = (C / r) * ‖v‖ := by ring

private theorem p61_orderedCauchyBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M s : ℝ) (hs : 0 < s)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) :
    ∀ k : ℕ, ∀ y : E, dist y x ≤ R - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
  intro k
  induction k with
  | zero =>
    intro y hy v
    rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
    exact hM y (Metric.mem_closedBall.mpr (by simpa only [Nat.cast_zero, zero_mul, sub_zero] using hy))
  | succ k ih =>
    intro y hy v
    have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
    rw [Nat.cast_succ] at hy
    have hyΩ : y ∈ Ω := hR (Metric.mem_closedBall.mpr (by nlinarith))
    have hdk : ∀ z ∈ Ω, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
      ((hf.iteratedFDeriv k) z hz).differentiableAt
    have hdist : ∀ z ∈ Metric.closedBall y s, dist z x ≤ R - k * s := by
      intro z hz
      nlinarith [dist_triangle z y x, Metric.mem_closedBall.mp hz]
    have hsub : Metric.closedBall y s ⊆ Ω := fun z hz =>
      hR (Metric.mem_closedBall.mpr (by linarith [hdist z hz]))
    have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
        (Metric.closedBall y s) := fun z hz =>
      ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    have hgb : ∀ z ∈ Metric.closedBall y s, ‖iteratedFDeriv ℂ k f z (Fin.tail v)‖ ≤
        M * (s⁻¹) ^ k * ∏ i, ‖Fin.tail v i‖ := fun z hz => ih z (hdist z hz) (Fin.tail v)
    have hnorm := p61_vectorCauchyFDerivBound hs hgd hgb
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyΩ)]
    calc
      _ ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.tail]
        rw [div_eq_mul_inv]
        ring

private def p61_normalizedTaylor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

private theorem p61_factorialEstimate (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rwa [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n.factorial : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h

private theorem p61_normalizedTaylorBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M : ℝ) (hR₀ : 0 < R)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) (n : ℕ) :
    ‖p61_normalizedTaylor f x n‖ * (R / Real.exp 1) ^ n ≤ M * Real.exp 1 := by
  let s : ℝ := R / ((n + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR₀.le))
  have hd : ‖iteratedFDeriv ℂ n f x‖ ≤ M * (s⁻¹) ^ n := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
      p61_orderedCauchyBound hf x R M s hs hR hM n x ?_ v
    rw [dist_self, sub_nonneg]
    dsimp [s]
    rw [mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]
    nlinarith
  have hcancel : s⁻¹ * (R / Real.exp 1) = ((n + 1 : ℕ) : ℝ) / Real.exp 1 := by
    dsimp [s]
    rw [inv_div, div_mul_div_comm, mul_comm (((n + 1 : ℕ) : ℝ)) R,
      mul_div_mul_left _ _ hR₀.ne']
  have hfactor : (n.factorial : ℝ)⁻¹ * (s⁻¹ * (R / Real.exp 1)) ^ n ≤ Real.exp 1 := by
    rw [hcancel, div_pow, ← mul_div_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
    exact p61_factorialEstimate n
  calc
    _ = (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * (R / Real.exp 1) ^ n := by
      rw [p61_normalizedTaylor, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (n.factorial : ℝ)⁻¹ * (M * (s⁻¹) ^ n) * (R / Real.exp 1) ^ n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = M * ((n.factorial : ℝ)⁻¹ * (s⁻¹ * (R / Real.exp 1)) ^ n) := by rw [mul_pow]; ring
    _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hfactor hM₀

private theorem p61_normalizedTaylorOnBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F} {x : E} (hx : x ∈ Ω)
    (hf : AnalyticOnNhd ℂ f Ω) (r : ℝ≥0) (hr : 0 < r)
    (hsub : Metric.ball x (r : ℝ) ⊆ Ω) (C : ℝ)
    (hc : ∀ n, ‖p61_normalizedTaylor f x n‖ * (r : ℝ) ^ n ≤ C) :
    HasFPowerSeriesOnBall f (p61_normalizedTaylor f x) x (r : ℝ≥0∞) := by
  let J := p61_normalizedTaylor f x
  have hR : (r : ℝ≥0∞) ≤ J.radius := J.le_radius_of_bound C hc
  have hne : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrE : 0 < (r : ℝ≥0∞) := by exact_mod_cast hr
  have hJ : AnalyticOnNhd ℂ J.sum (Metric.ball (0 : E) (r : ℝ)) := by
    rw [← Metric.eball_coe]
    exact J.analyticOnNhd.mono (Metric.eball_subset_eball hR)
  have hshift : AnalyticOnNhd ℂ (fun y => f (x + y)) (Metric.ball (0 : E) (r : ℝ)) := by
    intro y hy
    have hy' : x + y ∈ Ω := hsub (by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hy)
    exact (hf (x + y) hy').comp (analyticAt_const.add analyticAt_id)
  obtain ⟨j, t, hj⟩ := hf x hx
  have he : J.sum =ᶠ[𝓝 (0 : E)] fun y => f (x + y) := by
    filter_upwards [Metric.eball_mem_nhds (0 : E) hj.r_pos, Metric.eball_mem_nhds (0 : E) hrE] with y hy hy'
    have h := J.hasSum (Metric.eball_subset_eball hR hy')
    exact h.unique (hj.hasSum_iteratedFDeriv hy)
  have heq := hJ.eqOn_of_preconnected_of_eventuallyEq hshift (convex_ball (0 : E) (r : ℝ)).isPreconnected
    (Metric.mem_ball_self hne) he
  refine ⟨hR, hrE, fun {y} hy => ?_⟩
  have eq := heq (by simpa only [Metric.eball_coe] using hy : y ∈ Metric.ball (0 : E) (r : ℝ))
  simpa only [eq] using J.hasSum (Metric.eball_subset_eball hR hy)

private theorem p61_summableGeometricProduct {ι : Type*} (b : ι → ℝ) (hb₀ : ∀ j, 0 ≤ b j)
    (hsum : Summable b) : Summable (fun u : ι × ℕ => b u.1 * ((1 : ℝ) / 2) ^ u.2) := by
  let product : ι × ℕ → ℝ := fun u => b u.1 * ((1 : ℝ) / 2) ^ u.2
  have hnonneg (u : ι × ℕ) : 0 ≤ product u := mul_nonneg (hb₀ u.1) (by positivity)
  refine (summable_prod_of_nonneg (f := product) hnonneg).2 ⟨?_, ?_⟩
  · intro j
    exact summable_geometric_two.mul_left (b j)
  · change Summable (fun j : ι => ∑' n : ℕ, b j * ((1 : ℝ) / 2) ^ n)
    simp_rw [tsum_mul_left]
    exact hsum.mul_right _

private def p61_evaluate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) (y : E) :
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) →L[ℂ] F :=
  ({ toFun := fun P => P (fun _ => y)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) →ₗ[ℂ] F).mkContinuous (‖y‖ ^ n)
    (fun P => by simpa [mul_comm] using P.le_opNorm (fun _ : Fin n => y))

private theorem p61_diagonal_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ)
    (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) (y : E) (d : ℝ≥0) (hy : ‖y‖ ≤ (d : ℝ)) :
    ‖P (fun _ => y)‖ ≤ ‖P‖ * (d : ℝ) ^ n := by
  calc ‖P (fun _ => y)‖ ≤ ‖P‖ * ‖y‖ ^ n := by simpa using P.le_opNorm (fun _ : Fin n => y)
    _ ≤ ‖P‖ * (d : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy n) (norm_nonneg P)

private theorem p61_analyticAt_tsum {I E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : I → E → F) (J : I → FormalMultilinearSeries ℂ E F) (x : E) (d : ℝ≥0) (hd : 0 < d)
    (hf : ∀ i, HasFPowerSeriesOnBall (f i) (J i) x (d : ℝ≥0∞))
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖ * (d : ℝ) ^ u.2)) :
    AnalyticAt ℂ (fun q => ∑' i, f i q) x := by
  let S : FormalMultilinearSeries ℂ E F := fun n => ∑' i, J i n
  have hrows := (summable_prod_of_nonneg (fun u : ℕ × I =>
    mul_nonneg (norm_nonneg (J u.2 u.1)) (pow_nonneg d.coe_nonneg u.1))).mp hJ.prod_symm
  have hcoeffNorm (n : ℕ) : Summable (fun i => ‖J i n‖) := by
    have hh := (hrows.1 n).div_const ((d : ℝ) ^ n)
    apply hh.congr
    intro i
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    field_simp [pow_ne_zero n hdR.ne']
  have hnorm : Summable (fun n => ‖S n‖ * (d : ℝ) ^ n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg d.coe_nonneg n)) _ hrows.2
    intro n
    calc ‖S n‖ * (d : ℝ) ^ n ≤ (∑' i, ‖J i n‖) * (d : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hcoeffNorm n)) (pow_nonneg d.coe_nonneg n)
      _ = ∑' i, ‖J i n‖ * (d : ℝ) ^ n := (tsum_mul_right (f := fun i : I => ‖J i n‖) (a := (d : ℝ) ^ n)).symm
  have hSeries : HasFPowerSeriesOnBall (fun q => ∑' i, f i q) S x (d : ℝ≥0∞) := by
    refine ⟨S.le_radius_of_summable_norm hnorm, by exact_mod_cast hd, fun {y} hy => ?_⟩
    have hyn : ‖y‖ ≤ (d : ℝ) :=
      (show ‖y‖ < (d : ℝ) by simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy).le
    have hdiag : Summable (fun u : I × ℕ => J u.1 u.2 (fun _ => y)) :=
      Summable.of_norm_bounded hJ (fun u => p61_diagonal_norm_le u.2 (J u.1 u.2) y d hyn)
    have heval (n : ℕ) : S n (fun _ => y) = ∑' i, J i n (fun _ => y) :=
      (p61_evaluate n y).map_tsum (hcoeffNorm n).of_norm
    have hcomm : (∑' n, ∑' i, J i n (fun _ => y)) = ∑' i, ∑' n, J i n (fun _ => y) :=
      Summable.tsum_comm (f := fun i n => J i n (fun _ => y)) hdiag
    have heq : (∑' n, S n (fun _ => y)) = ∑' i, f i (x + y) :=
      (tsum_congr heval).trans (hcomm.trans (tsum_congr fun i => ((hf i).hasSum hy).tsum_eq))
    have hs : Summable (fun n => S n (fun _ => y)) :=
      Summable.of_norm_bounded hnorm (fun n => p61_diagonal_norm_le n (S n) y d hyn)
    rw [← heq]
    exact hs.hasSum
  exact hSeries.analyticAt

private theorem p61_complexAnalyticOnTsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {ι : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    (f : ι → E → F) (b : ι → ℝ) (hb₀ : ∀ j, 0 ≤ b j) (hsum : Summable b)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω) (hb : ∀ j y, y ∈ Ω → ‖f j y‖ ≤ b j) :
    AnalyticOnNhd ℂ (fun p => ∑' j, f j p) Ω := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  let R : ℝ := ε / 2
  have hR₀ : 0 < R := half_pos hε
  have hR : Metric.closedBall x R ⊆ Ω := (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hεΩ
  let r : ℝ≥0 := (R / Real.exp 1).toNNReal
  have hr₀ : 0 < R / Real.exp 1 := by positivity
  have hrReal : (r : ℝ) = R / Real.exp 1 := Real.coe_toNNReal _ hr₀.le
  have hr : 0 < r := by
    exact_mod_cast (show 0 < (r : ℝ) by rwa [hrReal])
  have hrR : (r : ℝ) ≤ R := by
    rw [hrReal]
    exact div_le_self hR₀.le (Real.one_lt_exp_iff.mpr one_pos).le
  let J := fun j => p61_normalizedTaylor (f j) x
  have hbound (j : ι) (n : ℕ) : ‖J j n‖ * (r : ℝ) ^ n ≤ b j * Real.exp 1 := by
    rw [hrReal]
    exact p61_normalizedTaylorBound (hf j) x R (b j) hR₀ hR (fun y hy => hb j y (hR hy)) n
  have hseries (j : ι) : HasFPowerSeriesOnBall (f j) (J j) x (r : ℝ≥0∞) :=
    p61_normalizedTaylorOnBall hx (hf j) r hr ((Metric.ball_subset_closedBall).trans
      ((Metric.closedBall_subset_closedBall hrR).trans hR)) _ (hbound j)
  let d := r / 2
  have hd : 0 < d := div_pos hr (by norm_num)
  have hdr : d ≤ r := div_le_self hr.le (by norm_num)
  have hdE : 0 < (d : ℝ≥0∞) := by exact_mod_cast hd
  have hdrE : (d : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hdr
  have hsum' : Summable (fun u : ι × ℕ => (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2) :=
    p61_summableGeometricProduct (fun j => b j * Real.exp 1)
      (fun j => mul_nonneg (hb₀ j) (Real.exp_pos 1).le) (hsum.mul_right _)
  have hdReal : (d : ℝ) = (r : ℝ) * ((1 : ℝ) / 2) := by simp [d, div_eq_mul_inv]
  have hle (u : ι × ℕ) : ‖J u.1 u.2‖ * (d : ℝ) ^ u.2 ≤
      (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2 := by
    rw [hdReal, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound u.1 u.2) (by positivity)
  have hsumJ : Summable (fun u : ι × ℕ => ‖J u.1 u.2‖ * (d : ℝ) ^ u.2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum'
  exact p61_analyticAt_tsum f J x d hd (fun j => (hseries j).mono hdE hdrE) hsumJ

/-! ### Packed contour family helpers -/

private abbrev p61_ComponentData (j : ℕ) :=
  (((Fin (j + 4 + 1) × Fin (j + 1)) → ℂ) × ((Fin (j + 1) × Fin (j + 4 + 1)) → ℂ)) × ℂ

private def p61_fiberFromComponents (j : ℕ) : p61_ComponentData j →L[ℂ] Fiber j :=
  let liftP := (Spinor.mixedRecordLinearEquiv ℂ (j + 4) j).symm.toLinearMap
  let liftM := (Spinor.mixedRecordLinearEquiv ℂ j (j + 4)).symm.toLinearMap
  let both : (p61_ComponentData j) →ₗ[ℂ] (Spinor.FreePlus ℂ j × Spinor.FreeMinus ℂ j) :=
    (liftP.prodMap liftM).comp (LinearMap.fst _ _ _)
  let label : (p61_ComponentData j) →ₗ[ℂ] (ScalarIndex j → ℂ) :=
    LinearMap.pi (fun _ => LinearMap.snd _ _ _)
  ((fiberEquiv j).toLinearMap.comp (both.prod label)).toContinuousLinearMap

private def p61_groupFamily {k : ℕ} (U : (Fin k → ℂ) → (j : ℕ) → Spinor.FreePlus ℂ j)
    (V : (Fin k → ℂ) → (j : ℕ) → Spinor.FreeMinus ℂ j) (Λ : (Fin k → ℂ) → ℂ)
    (p : Fin k → ℂ) : Family := fun j => ((U p j, V p j), fun _ => Λ p)

private theorem p61_groupFamily_fiber_analytic (osgood : T_holo_osgood) {k : ℕ}
    {Ω : Set (Fin k → ℂ)}
    {U : (Fin k → ℂ) → (j : ℕ) → Spinor.FreePlus ℂ j}
    {V : (Fin k → ℂ) → (j : ℕ) → Spinor.FreeMinus ℂ j} {Λ : (Fin k → ℂ) → ℂ}
    (hU : IsResidueHoloPlusFamily k Ω U) (hV : IsResidueHoloMinusFamily k Ω V)
    (hΛ : DifferentiableOn ℂ Λ Ω) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p => fiberEquiv j (p61_groupFamily U V Λ p j)) Ω := by
  let plus := fun p : Fin k → ℂ => Spinor.mixedRecordLinearEquiv ℂ (j + 4) j (U p j)
  let minus := fun p : Fin k → ℂ => Spinor.mixedRecordLinearEquiv ℂ j (j + 4) (V p j)
  have hp : AnalyticOnNhd ℂ plus Ω := by
    intro p hp
    apply analyticAt_pi_iff.mpr
    rintro ⟨a, b⟩
    have ha : a.val ≤ j + 4 := Nat.le_of_lt_succ a.isLt
    have hb : b.val ≤ j := Nat.le_of_lt_succ b.isLt
    simpa only [plus, Spinor.mixedRecordLinearEquiv_apply, residuePlusComp, dite_eq_left (And.intro ha hb)]
      using osgood _ Ω _ hU.1 (hU.2.2 j a.val b.val) p hp
  have hm : AnalyticOnNhd ℂ minus Ω := by
    intro p hp
    apply analyticAt_pi_iff.mpr
    rintro ⟨a, b⟩
    have ha : a.val ≤ j := Nat.le_of_lt_succ a.isLt
    have hb : b.val ≤ j + 4 := Nat.le_of_lt_succ b.isLt
    simpa only [minus, Spinor.mixedRecordLinearEquiv_apply, residueMinusComp, dite_eq_left (And.intro ha hb)]
      using osgood _ Ω _ hV.1 (hV.2.2 j a.val b.val) p hp
  have hc : AnalyticOnNhd ℂ (fun p => ((plus p, minus p), Λ p)) Ω :=
    fun p hp' => ((hp p hp').prod (hm p hp')).prod (osgood _ Ω Λ hU.1 hΛ p hp')
  have he : (fun p => p61_fiberFromComponents j ((plus p, minus p), Λ p)) =
      fun p => fiberEquiv j (p61_groupFamily U V Λ p j) := by
    funext p
    change fiberEquiv j (((Spinor.mixedRecordLinearEquiv ℂ (j + 4) j).symm (plus p),
      (Spinor.mixedRecordLinearEquiv ℂ j (j + 4)).symm (minus p)), fun _ => Λ p) = _
    simp [plus, minus, p61_groupFamily]
  rw [← he]
  exact (p61_fiberFromComponents j).comp_analyticOnNhd hc

private theorem p61_contour_full_le (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (K : ℝ)
    (hc : ∀ (a : Fin (n + 1)) (b : Fin (m + 1)), ‖Spinor.mixedComponent ℂ n m a b U‖ ≤ K) :
    fullNorm n m U ≤ 2 ^ (n + m) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0 0)
  have hsq : fullNorm n m U ^ 2 ≤ (2 ^ (n + m) * K) ^ 2 := by
    rw [fullNorm_sq_eq]
    have h1 : (∑ s : FullIndex n m,
        ‖Spinor.mixedComponent ℂ n m (Spinor.onesCount s.1) (Spinor.onesCount s.2) U‖ ^ 2) ≤
        ∑ _s : FullIndex n m, K ^ 2 :=
      Finset.sum_le_sum (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hc _ _) 2)
    have hcard : (∑ _s : FullIndex n m, K ^ 2) = (2 : ℝ) ^ (n + m) * K ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      simp [pow_add]
    have h2 : (1 : ℝ) ≤ 2 ^ (n + m) := one_le_pow₀ (by norm_num)
    have h3 : (2 : ℝ) ^ (n + m) * K ^ 2 ≤ (2 ^ (n + m) * K) ^ 2 := by
      rw [mul_pow]
      have h4 : (2 : ℝ) ^ (n + m) ≤ (2 ^ (n + m)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg K)
    linarith
  exact (pow_le_pow_iff_left₀ (fullNorm_nonneg n m U) (mul_nonneg (by positivity) hK)
    two_ne_zero).mp hsq

private theorem p61_contour_grouped_le (j : ℕ) (X : GroupedInput j) (L : ℝ)
    (hL : 0 ≤ L) (hX : ∀ k, ‖X.2 k‖ ≤ L) :
    groupedNorm j X ≤ fullNorm (j + 4) j X.1.1 + fullNorm j (j + 4) X.1.2 + L := by
  have he := groupedNorm_sq j X
  have hs : (∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2) ≤ L ^ 2 := by
    have h1 : (∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2) ≤ ∑ _k : ScalarIndex j, L ^ 2 :=
      Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hX k) 2)
    have hc : Fintype.card (ScalarIndex j) ≤ 1 := by
      rw [Fintype.card_fin]
      split_ifs <;> norm_num
    have h2 : (∑ _k : ScalarIndex j, L ^ 2) ≤ L ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc' : (Fintype.card (ScalarIndex j) : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith [sq_nonneg L]
    exact h1.trans h2
  have ha := fullNorm_nonneg (j + 4) j X.1.1
  have hb := fullNorm_nonneg j (j + 4) X.1.2
  have hsq : groupedNorm j X ^ 2 ≤
      (fullNorm (j + 4) j X.1.1 + fullNorm j (j + 4) X.1.2 + L) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hL, mul_nonneg hb hL]
  exact (pow_le_pow_iff_left₀ (groupedNorm_nonneg j X) (by linarith) two_ne_zero).mp hsq

private theorem p61_contour_plus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreePlus ℂ r) :
    fullNorm (r + 4) r U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormPlus r U) := by
  apply p61_contour_full_le
  intro a b
  have hT' : T_3_1_residue_component_ev_bounds := hT
  unfold T_3_1_residue_component_ev_bounds at hT'
  have h := (hT'.1 r U).1 a.val b.val
  have ha := a.isLt
  have hb := b.isLt
  unfold residuePlusComp at h
  split_ifs at h with hab
  · exact h
  · exact (hab ⟨by omega, by omega⟩).elim

private theorem p61_contour_minus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreeMinus ℂ r) :
    fullNorm r (r + 4) U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormMinus r U) := by
  rw [show (r + 4) + r = r + (r + 4) by omega]
  apply p61_contour_full_le
  intro a b
  have hT' : T_3_1_residue_component_ev_bounds := hT
  unfold T_3_1_residue_component_ev_bounds at hT'
  have h := (hT'.2 r U).1 a.val b.val
  have ha := a.isLt
  have hb := b.isLt
  unfold residueMinusComp at h
  split_ifs at h with hab
  · exact h
  · exact (hab ⟨by omega, by omega⟩).elim

private theorem p61_contour_weighted (R x C : ℝ) (hR : 0 < R) (hx : 0 < x)
    (hC : 0 ≤ C) (hRx : 16 * R ≤ x) (j : ℕ) (f : ℝ)
    (hf : f ≤ 2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) :
    weight R j * f ≤ 64 * C * ((1 : ℝ) / 2) ^ j := by
  have hw := weight_nonneg R hR.le j
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hq : 0 ≤ R / x := div_nonneg hR.le hx.le
  have hq16 : R / x ≤ 1 / 16 := by
    rw [div_le_iff₀ hx]
    linarith
  have hq8 : 2 * 2 * 2 * (R / x) ≤ 1 / 2 := by linarith
  have e1 : (2 * 2 * 2 * (R / x)) ^ j = 2 ^ j * 2 ^ j * 2 ^ j * (R ^ j * (x ^ j)⁻¹) := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, div_eq_mul_inv]
  have e2 : weight R j = R ^ j * (j.factorial : ℝ)⁻¹ := by
    unfold weight
    rw [div_eq_mul_inv]
  have heq : weight R j * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (C * (j.factorial : ℝ) *
      (x ^ j)⁻¹))) = 64 * C * (2 * 2 * 2 * (R / x)) ^ j := by
    rw [e1, e2]
    have e3 : R ^ j * (j.factorial : ℝ)⁻¹ * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) *
        (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) =
        64 * C * (2 ^ j * 2 ^ j * 2 ^ j * (R ^ j * (x ^ j)⁻¹)) *
          ((j.factorial : ℝ) * (j.factorial : ℝ)⁻¹) := by ring
    rw [e3, mul_inv_cancel₀ hfac, mul_one]
  calc
    weight R j * f ≤ weight R j * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) *
        (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) := mul_le_mul_of_nonneg_left hf hw
    _ = 64 * C * (2 * 2 * 2 * (R / x)) ^ j := heq
    _ ≤ 64 * C * ((1 : ℝ) / 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) hq) hq8 j)
        (mul_nonneg (by norm_num) hC)

private theorem p61_groupedWeightMajorant (component : T_3_1_residue_component_ev_bounds)
    (R Rp Rm Cp Cm M : ℝ) (hR : 0 < R) (hRp : 0 < Rp) (hRm : 0 < Rm)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hRp' : 16 * R ≤ Rp) (hRm' : 16 * R ≤ Rm)
    (hR1 : R ≤ 1 / 16) (j : ℕ) (U : Spinor.FreePlus ℂ j) (V : Spinor.FreeMinus ℂ j) (Λ : ℂ)
    (hbp : residueEvNormPlus j U ≤ Cp * (j.factorial : ℝ) * (Rp ^ j)⁻¹)
    (hbm : residueEvNormMinus j V ≤ Cm * (j.factorial : ℝ) * (Rm ^ j)⁻¹) (hΛ : ‖Λ‖ ≤ M) :
    weight R j * groupedNorm j ((U, V), fun _ => Λ) ≤ (64 * Cp + 64 * Cm + M) * ((1 : ℝ) / 2) ^ j := by
  have hw := weight_nonneg R hR.le j
  have hg := p61_contour_grouped_le j ((U, V), fun _ => Λ) ‖Λ‖
    (norm_nonneg _) (fun _ => le_rfl)
  have hfp := (p61_contour_plus_full component j U).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbp (by positivity)) (by positivity))
  have hfm := (p61_contour_minus_full component j V).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm (by positivity)) (by positivity))
  have a1 := p61_contour_weighted R Rp Cp hR hRp hCp hRp' j _ hfp
  have a2 := p61_contour_weighted R Rm Cm hR hRm hCm hRm' j _ hfm
  have hwle : weight R j ≤ ((1 : ℝ) / 2) ^ j := by
    have h1 : weight R j ≤ R ^ j :=
      div_le_self (pow_nonneg hR.le j) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j))
    exact h1.trans (pow_le_pow_left₀ hR.le (by linarith) j)
  have a3 : weight R j * ‖Λ‖ ≤ M * ((1 : ℝ) / 2) ^ j := by
    rw [mul_comm M]
    exact mul_le_mul hwle hΛ (norm_nonneg _) (by positivity)
  have h := mul_le_mul_of_nonneg_left hg hw
  rw [mul_add, mul_add] at h
  rw [add_mul, add_mul]
  exact h.trans (add_le_add (add_le_add a1 a2) a3)

private theorem p61_packedHolomorphicLists (osgood : T_holo_osgood)
    (component : T_3_1_residue_component_ev_bounds)
    {k : ℕ} {Ω : Set (Fin k → ℂ)}
    {U : (Fin k → ℂ) → (j : ℕ) → Spinor.FreePlus ℂ j}
    {V : (Fin k → ℂ) → (j : ℕ) → Spinor.FreeMinus ℂ j} {Λ : (Fin k → ℂ) → ℂ}
    (hU : IsResidueHoloPlusFamily k Ω U) (hV : IsResidueHoloMinusFamily k Ω V)
    (M : ℝ) (hM : 0 ≤ M) (hΛ : DifferentiableOn ℂ Λ Ω) (hbΛ : ∀ p ∈ Ω, ‖Λ p‖ ≤ M) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∃ X : (Fin k → ℂ) → Record R,
      AnalyticOnNhd ℂ X Ω ∧ (∀ p ∈ Ω, ‖X p‖ ≤ B) ∧
      ∀ p ∈ Ω, scalarField (toFamily R (X p)) = Λ p ∧
        ∀ r, freeFields (toFamily R (X p)) r = (U p r, V p r) := by
  obtain ⟨Cp, Rp, hCp, hRp, hp⟩ := hU.2.1
  obtain ⟨Cm, Rm, hCm, hRm, hm⟩ := hV.2.1
  obtain ⟨R, hR, hRp', hRm', hR1⟩ : ∃ R : ℝ, 0 < R ∧ 16 * R ≤ Rp ∧ 16 * R ≤ Rm ∧ R ≤ 1 / 16 :=
    ⟨min (min Rp Rm) 1 / 16, div_pos (lt_min (lt_min hRp hRm) one_pos) (by norm_num),
      by linarith [min_le_left (min Rp Rm) 1, min_le_left Rp Rm],
      by linarith [min_le_left (min Rp Rm) 1, min_le_right Rp Rm],
      by linarith [min_le_right (min Rp Rm) 1]⟩
  let b := fun j : ℕ => (64 * Cp + 64 * Cm + M) * ((1 : ℝ) / 2) ^ j
  have hb : Summable b := summable_geometric_two.mul_left _
  have hb0 : ∀ j, 0 ≤ b j := fun j => by dsimp [b]; positivity
  let Y := p61_groupFamily U V Λ
  let term := fun j p => lp.single 1 j (weightedFamily R (Y p) j)
  let X : (Fin k → ℂ) → Record R := fun p => ∑' j, term j p
  have hmajor (j : ℕ) (p : Fin k → ℂ) (hp' : p ∈ Ω) :
      weight R j * groupedNorm j (Y p j) ≤ b j :=
    p61_groupedWeightMajorant component R Rp Rm Cp Cm M hR hRp hRm hCp.le hCm.le hRp' hRm' hR1
      j (U p j) (V p j) (Λ p) (hp p hp' j) (hm p hp' j) (hbΛ p hp')
  have hterm (j : ℕ) (p : Fin k → ℂ) (hp' : p ∈ Ω) : ‖term j p‖ ≤ b j := by
    dsimp [term]
    rw [lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)), norm_weightedFamily R hR.le]
    exact hmajor j p hp'
  have han : ∀ j, AnalyticOnNhd ℂ (term j) Ω := by
    intro j p hp'
    have hj := (p61_groupFamily_fiber_analytic osgood hU hV hΛ j p hp').const_smul (c := (weight R j : ℂ))
    exact (lp.singleContinuousLinearMap ℂ Fiber 1 j).analyticAt _ |>.comp hj
  refine ⟨R, ∑' j, b j, hR, tsum_nonneg hb0, X,
    p61_complexAnalyticOnTsum hU.1 term b hb0 hb han hterm, ?_, ?_⟩
  · intro p hp'
    have hs : Summable (fun j => ‖term j p‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hterm j p hp') hb
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun j => hterm j p hp') hb)
  · intro p hp'
    have hY : SummableFamily R (Y p) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg R hR.le j) (groupedNorm_nonneg _ _))
        (fun j => hmajor j p hp') hb
    have hX : X p = ofFamily R hR.le (Y p) hY :=
      (lp.hasSum_single (p := 1) (by norm_num) (ofFamily R hR.le (Y p) hY)).tsum_eq
    rw [hX, toFamily_ofFamily R hR]
    exact ⟨rfl, fun _ => rfl⟩

private theorem p61_packedBoundedOriginalContours (osgood : T_holo_osgood)
    (contours : T_3_1_residue_contour_family_radius)
    (component : T_3_1_residue_component_ev_bounds) {k : ℕ} (a : GenerationInput k)
    (ha : IsGenerationInput a) (hb : IsBoundedGenerationInput a) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∃ X : GenerationParam k → Record R,
      AnalyticOnNhd ℂ X a.base ∧ (∀ p ∈ a.base, ‖X p‖ ≤ B) ∧
      ∀ p ∈ a.base, scalarField (toFamily R (X p)) = a.label p ∧
        ∀ r, freeFields (toFamily R (X p)) r = (generationPlus (a.input p) r, generationMinus (a.input p) r) := by
  obtain ⟨δ, ρ, M, _, hp, hm, hΛ, _, hbΛ⟩ := hb
  obtain ⟨U, hU, hUp⟩ := (contours.1 k a.base δ ρ (fun p => (a.input p).1.2.2) hp).1
  obtain ⟨V, hV, hVm⟩ := (contours.1 k a.base δ ρ (fun p => (a.input p).2.2.2) hm).2
  obtain ⟨q, hq⟩ := ha.2.2.1
  have hM : 0 ≤ M := (norm_nonneg (a.label q)).trans ((hbΛ q (ha.2.2.2.1 hq)).1)
  obtain ⟨R, B, hR, hB, X, hX, hBX, hrecords⟩ :=
    p61_packedHolomorphicLists osgood component hU hV M hM hΛ (fun p hp' => (hbΛ p hp').1)
  refine ⟨R, B, hR, hB, X, hX, hBX, fun p hp' => ⟨(hrecords p hp').1, fun j => ?_⟩⟩
  exact ((hrecords p hp').2 j).trans (Prod.ext ((hUp p hp').2 j).symm ((hVm p hp').2 j).symm)

private theorem p61_packedIndividualOriginalContours (correspond : T_3_1_residue_correspondence)
    (inv : T_3_1_residue_contour_rep_independent) (pack : T_4_1_factorial_iff_record)
    (a : OriginalInputRep) (ha : IsOriginalInput a) (Λ : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∃ X : Record R, scalarField (toFamily R X) = Λ ∧
      ∀ r, freeFields (toFamily R X) r = (generationPlus a r, generationMinus a r) := by
  obtain ⟨U, hU, δp, ρp, hδp, hρp, hδp', hρp', Np, Sp, hNp, hSp, hSump⟩ :=
    correspond.1.1 _ _ _ ha.1
  obtain ⟨V, hV, δm, ρm, hδm, hρm, hδm', hρm', Nm, Sm, hNm, hSm, hSumm⟩ :=
    correspond.2.1 _ _ _ ha.2
  have ep : CechCohomologous 2 a.1.1 a.1.2.1 a.1.2.2 δp ρp (residueEncoderPlus U) := by
    refine ⟨δp, ρp, hδp, hρp, hδp', le_rfl, hρp', le_rfl, Np, Sp, hNp, hSp, ?_⟩
    intro x hx
    have h := (hSump x hx).tsum_eq
    change residueEncoderPlus U x = _ at h
    change a.1.2.2 x - residueEncoderPlus U x = cechDiff 2 Np Sp x
    rw [h, sub_sub_cancel]
  have em : CechCohomologous (-6) a.2.1 a.2.2.1 a.2.2.2 δm ρm (residueEncoderMinus V) := by
    refine ⟨δm, ρm, hδm, hρm, hδm', le_rfl, hρm', le_rfl, Nm, Sm, hNm, hSm, ?_⟩
    intro x hx
    have h := (hSumm x hx).tsum_eq
    change residueEncoderMinus V x = _ at h
    change a.2.2.2 x - residueEncoderMinus V x = cechDiff (-6) Nm Sm x
    rw [h, sub_sub_cancel]
  obtain ⟨_, _, _, rp⟩ := inv.1.2 U hU _ _ _ δp ρp ha.1 ep
  obtain ⟨_, _, _, rm⟩ := inv.2.2 V hV _ _ _ δm ρm ha.2 em
  obtain ⟨R, hR, X, hX, hΛ⟩ := pack.1 U V Λ hU hV
  exact ⟨R, hR, X, hΛ, fun r => (hX r).trans (Prod.ext (rp r).symm (rm r).symm)⟩

private theorem p61_packedOriginalContours (osgood : T_holo_osgood)
    (contours : T_3_1_residue_contour_family_radius) (component : T_3_1_residue_component_ev_bounds)
    (correspond : T_3_1_residue_correspondence) (inv : T_3_1_residue_contour_rep_independent)
    (pack : T_4_1_factorial_iff_record) {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∃ X : GenerationParam k → Record R,
      AnalyticOnNhd ℂ X a.base ∧ (∀ p ∈ a.base, ‖X p‖ ≤ B) ∧
      ∀ p ∈ a.base, scalarField (toFamily R (X p)) = a.label p ∧
        ∀ r, freeFields (toFamily R (X p)) r = (generationPlus (a.input p) r, generationMinus (a.input p) r) := by
  rcases ha.2.2.2.2.2 with hk | hb
  · subst k
    obtain ⟨q, hq⟩ := ha.2.2.1
    have hqBase := ha.2.2.2.1 hq
    obtain ⟨R, hR, X, hΛ, hX⟩ := p61_packedIndividualOriginalContours correspond inv pack
      (a.input q) (ha.2.2.2.2.1 q hqBase) (a.label q)
    refine ⟨R, ‖X‖, hR, norm_nonneg _, fun _ => X, fun _ _ => analyticAt_const,
      fun _ _ => le_rfl, ?_⟩
    intro p _
    rw [Subsingleton.elim p q]
    exact ⟨hΛ, hX⟩
  · exact p61_packedBoundedOriginalContours osgood contours component a ha hb

private theorem p61_generationLabelAnalyticBound (osgood : T_holo_osgood) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a) :
    AnalyticOnNhd ℂ a.label a.base ∧ ∃ MΛ₀ : ℝ, 0 ≤ MΛ₀ ∧ ∀ p ∈ a.base, ‖a.label p‖ ≤ MΛ₀ := by
  rcases ha.2.2.2.2.2 with hk | ⟨_, _, M', _, _, _, hLabel, _, hbΛ⟩
  · subst k
    obtain ⟨q, _⟩ := ha.2.2.1
    have hconstant : a.label = fun _ => a.label q :=
      funext (fun p => congrArg a.label (Subsingleton.elim p q))
    refine ⟨by rw [hconstant]; exact fun _ _ => analyticAt_const, ‖a.label q‖, norm_nonneg _, ?_⟩
    intro p _
    rw [Subsingleton.elim p q]
  · refine ⟨osgood _ a.base a.label ha.1 hLabel, max M' 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (hbΛ p hp).1.trans (le_max_left _ _)

/-! ### Frame-ball shrink (`R / 40` for `< R / 2` stay) and canonical ray helpers -/

private theorem p61_hitFlowOnFrameBall40 (estimate : T_4_2_hit_estimates)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R T : ℝ} (hD : IsHitFlowData g F γ ρ R 5 T) :
    IsHitFlowData g F γ R (R / 40) 5 (3 * (R / 40)) ∧
    ∀ u ∈ flowDom (R / 40) 5 (3 * (R / 40)), ‖γ u.1 u.2.1 u.2.2‖ < R / 2 := by
  have hE := (estimate g F γ ρ R 5 T hD).2.1
  obtain ⟨hR, hRT, hRρ, hK, hball, hFr, hflow, hKDir, _, hγan, hId, hvel, hInj⟩ := hD
  have hr : 0 < R / 40 := by positivity
  have hrR : R / 40 < R := by linarith
  have htime : 3 * (R / 40) ≤ T := by linarith
  have hsub : flowDom (R / 40) 5 (3 * (R / 40)) ⊆ flowDom R 5 T := fun p hp =>
    ⟨hp.1.trans hrR, hp.2.1, hp.2.2.trans_le htime⟩
  have hHalf : ∀ x k t, ‖x‖ < R / 40 → ‖k‖ < 5 → ‖t‖ < 3 * (R / 40) → ‖γ x k t‖ < R / 2 := by
    intro x k t hx hk ht
    have herr := hE x k t (hx.trans hrR) hk (ht.trans_le htime)
    have hdecomp : γ x k t = (γ x k t - x - t • k) + x + t • k := by abel
    calc
      ‖γ x k t‖ ≤ ‖γ x k t - x - t • k‖ + ‖x‖ + ‖t • k‖ := by
        exact (congrArg norm hdecomp).le.trans
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      _ ≤ ‖t‖ / 100 + ‖x‖ + ‖t‖ * 5 := by
        rw [norm_smul]
        exact add_le_add (add_le_add herr le_rfl) (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _))
      _ < R / 2 := by linarith
  refine ⟨⟨hr, le_rfl, hrR, hK, (fun y hy => hball y (hy.trans hRρ)),
    ⟨hFr.1, fun y hy => hFr.2 y (Metric.ball_subset_ball hrR.le hy)⟩, ?_,
    (fun c y z hy hz₁ hz₂ => hKDir c y z (hy.trans hrR) hz₁ hz₂),
    (fun x k t hx hk ht => (hHalf x k t hx hk ht).trans (by linarith)), hγan.mono hsub,
    (fun y hy i j => hId y (hy.trans hrR) i j),
    (fun x k t hx hk ht => hvel x k t (hx.trans hrR) hk (ht.trans_le htime)),
    fun p x k hx hk hc t t' ht ht' heq =>
      hInj p x k (hx.trans hrR) hk hc t t' (ht.trans_le htime) (ht'.trans_le htime) heq⟩,
    fun u hu => hHalf u.1 u.2.1 u.2.2 hu.1 hu.2.1 hu.2.2⟩
  refine ⟨hflow.1.mono hsub, ?_⟩
  intro x k hx hk
  obtain ⟨h0, hv0, hODE⟩ := hflow.2 x k (hx.trans hrR) hk
  exact ⟨h0, hv0, fun t ht => hODE t (ht.trans_le htime)⟩

private theorem p61_transitionFromHitFlow (unique : T_4_2_hit_unique)
    (e : K5Chart ≃ Bool × Bool) {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ R K T : ℝ} (hD : IsHitFlowData g F γ ρ R K T) :
    IsHitTransition F γ T R e (hitTransition F γ T R e) := by
  intro i j w hw
  have hex : ∃ v ∈ canonChart R (e j), ∃ s τ : ℂ,
      canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) v s τ := hw.2
  have hhit : hitTransition F γ T R e i j w ∈ canonChart R (e j) ∧ ∃ s τ : ℂ,
      canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j)
        (hitTransition F γ T R e i j w) s τ := Classical.epsilon_spec hex
  obtain ⟨hv, s, τ, hh⟩ := hhit
  refine ⟨hv, s, τ, hh, fun v s' τ' hv' hh' => ?_⟩
  obtain ⟨hv_eq, -, hτ_eq⟩ := unique g F γ ρ R K T R T hD le_rfl le_rfl
    (e i) (e j) w v (hitTransition F γ T R e i j w) s' s τ' τ hw.1 hv' hv hh' hh
  exact ⟨hv_eq, hτ_eq⟩

private theorem p61_originalRayFromHitFlow (unique : T_4_2_hit_unique)
    (sky : T_4_2_sky_canonical_conj)
    (contact : T_4_2_hilbert_contact_core) (bundle : T_4_2_tractor_bundle_core)
    (incidence : T_4_2_sky_incidence_core) (normal : T_4_2_tractor_normal_core)
    (frame : T_4_2_ray_frame_core) (twist : T_4_2_ray_twist_section) (rulings : T_4_2_ray_rulings)
    (P : GenerationPresentation) {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {ρ R K T : ℝ} (hg : IsMarkedEinsteinGerm Λ g) (hD : IsHitFlowData g F γ ρ R K T)
    (hA : IsTractorTransportOn Λ g R K T γ A) :
    IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart) ∧
    IsCanonicalRayOf Λ g (generationRayTupleWithFrame P Λ g F γ A R T) ∧
    IsRayObjectT Λ (generationRayTupleWithFrame P Λ g F γ A R T) ∧
    RayRecoversT (generationRayTupleWithFrame P Λ g F γ A R T) g := by
  let e := P.physicalChart
  let φ := hitTransition F γ T R e
  have hφ : IsHitTransition F γ T R e φ := p61_transitionFromHitFlow unique e hD
  obtain ⟨hR, hRT, hRρ, hK, hball, hFr, hflow, hKDir, hcontained, _⟩ := id hD
  have hcontact := contact g F γ ρ R K T R T K5Chart e φ hD hR le_rfl hRT le_rfl hφ
  obtain ⟨hB, hQF, hI, hAff, hH, hconst, hAτ⟩ :=
    bundle Λ g F γ A ρ R K T R T K5Chart e φ hD hA hR le_rfl hRT le_rfl hφ
  have hframe := frame Λ g F γ A ρ R K T R T K5Chart e φ hD hA hR le_rfl hRT le_rfl hφ
  have htwist := twist Λ g F γ A ρ R K T R T K5Chart e φ hD hA hR le_rfl hRT le_rfl hφ
  have hg0 : g 0 = metric := hg.2.2.1
  have hrule := rulings g F γ ρ R K T R T K5Chart e φ hD hR le_rfl hRT le_rfl hφ hg0
  have hnormal := normal Λ g hg
  have h0 : ‖(0 : MPt)‖ < R / 5 := by rw [norm_zero]; linarith
  have hn : {x : MPt | ‖x‖ < R / 5} ∈ 𝓝 (0 : MPt) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds h0
  refine ⟨hφ, ?_, ?_, ?_⟩
  · dsimp only [generationRayTupleWithFrame, IsCanonicalRayOf]
    refine ⟨e, F, γ, A, ρ, R, R / 5, K, T, by linarith, by linarith, hRT, hRρ, hK,
      hball, hFr, hflow, hA, hKDir, hcontained, fun _ => rfl, fun _ _ => rfl, ?_,
      fun i w _ δ => hcontact.2.1 i w δ, hH, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun x hx a b z => sky g F γ ρ R K T R T K5Chart e hD hR le_rfl hRT le_rfl x hx a b z⟩
    intro i j w hw
    obtain ⟨hφU, -, τ, -, huniq⟩ := hφ i j w hw
    obtain ⟨τ', hhit', hGτ⟩ := hAτ i j w hw
    refine ⟨hφU, τ', hhit', fun v s' τ'' hv hh => ?_, hGτ⟩
    obtain ⟨h1, h2⟩ := huniq v s' τ'' hv hh
    obtain ⟨-, h3⟩ := huniq _ _ τ' hφU hhit'
    exact ⟨h1, h2.trans h3.symm⟩
  · dsimp only [generationRayTupleWithFrame, IsRayObjectT]
    refine ⟨⟨incidence g F γ ρ R K T R T K5Chart e φ hD hR le_rfl hRT le_rfl hφ,
      hB, hQF, hI, hAff, fun i y _ => (hconst i y).1, fun i y _ => (hconst i y).2,
      ⟨fun k => skyFrame F γ A T R e φ 0 k, fun k => (hframe 0 h0).1 k,
        fun a b z i hi => ((hframe 0 h0).2.2.2 a b z i hi).1⟩, ?_⟩,
      ⟨skyFrame F γ A T R e φ, trConnCLM Λ g, fun _ => trI Λ, fun _ => trX,
        fun y => trFormMatAt (g y), ?_, ?_⟩, hrule.1, hrule.2⟩
    · filter_upwards [hn] with x hx
      obtain ⟨hsec, hnz, hmul⟩ := htwist x hx
      exact ⟨_, hsec, hnz, hmul⟩
    · filter_upwards [hn, hnormal] with x hx hnx
      exact ⟨hframe x hx, hnx.1⟩
    · exact hnormal.self_of_nhds.2.trans hg0
  · dsimp only [generationRayTupleWithFrame, RayRecoversT]
    refine ⟨skyFrame F γ A T R e φ, trConnCLM Λ g, fun _ => trI Λ, fun _ => trX,
      fun y => trFormMatAt (g y), ?_, ?_⟩
    · filter_upwards [hn] with x hx
      exact hframe x hx
    · filter_upwards [hnormal] with x hx
      exact hx.2.symm

private theorem p61_normalMetricGerm {Λ : ℂ} {g : MetricField} {R : ℝ}
    (h : IsMarkedNormalEinsteinOn Λ g R) : IsMarkedEinsteinGerm Λ g := by
  obtain ⟨hR, h0, hball⟩ := h
  have hn : Metric.ball (0 : Point) R ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hR
  refine ⟨(hball 0 (Metric.mem_ball_self hR)).1, ?_, h0, ?_⟩
  · filter_upwards [hn] with y hy using (hball y hy).2.2.1
  · filter_upwards [hn] with y hy using (hball y hy).2.2.2.1

private theorem p61_ball_half_margin {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (r / 2)) :
    Metric.closedBall x (r / 4) ⊆ Metric.ball (0 : E) r := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖y - x‖ ≤ r / 4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have h2 : ‖x‖ < r / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have htri := norm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  linarith

private theorem p61_flowDom_half_margin {r K T : ℝ} (hr : 0 < r) (hK : 0 < K) (hT : 0 < T)
    {u : Point × Point × ℂ} (hu : u ∈ flowDom (r / 2) (K / 2) (T / 2)) :
    Metric.closedBall u (min (r / 4) (min (K / 4) (T / 4))) ⊆ flowDom r K T := by
  intro v hv
  have hd : ‖v - u‖ ≤ min (r / 4) (min (K / 4) (T / 4)) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
  have h1 : ‖v.1 - u.1‖ ≤ r / 4 := (norm_fst_le (v - u)).trans (hd.trans (min_le_left _ _))
  have h23 : ‖v.2 - u.2‖ ≤ min (K / 4) (T / 4) := (norm_snd_le (v - u)).trans (hd.trans (min_le_right _ _))
  have h2 : ‖v.2.1 - u.2.1‖ ≤ K / 4 := (norm_fst_le (v.2 - u.2)).trans (h23.trans (min_le_left _ _))
  have h3 : ‖v.2.2 - u.2.2‖ ≤ T / 4 := (norm_snd_le (v.2 - u.2)).trans (h23.trans (min_le_right _ _))
  have t1 := norm_add_le (v.1 - u.1) u.1; rw [sub_add_cancel] at t1
  have t2 := norm_add_le (v.2.1 - u.2.1) u.2.1; rw [sub_add_cancel] at t2
  have t3 := norm_add_le (v.2.2 - u.2.2) u.2.2; rw [sub_add_cancel] at t3
  exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩

private theorem p61_finset_max_cauchy {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ → Prop}
    (hMono : ∀ i C₁ C₂, C₁ ≤ C₂ → P i C₁ → P i C₂)
    (hEx : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ P i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i C := by
  classical
  choose f hf0 hfP using hEx
  let C := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC0 : 0 ≤ C := (hf0 i₀).trans (Finset.le_sup' f (Finset.mem_univ i₀))
  exact ⟨C, hC0, fun i => hMono i (f i) C (Finset.le_sup' f (Finset.mem_univ i)) (hfP i)⟩

private theorem p61_deriv_bounds_part1
    (hBlockD : T_6_1_joint_iterated_fderiv_cauchy_v1) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a)
    (Tb Tin : ℝ) (hTin : Tb < Tin)
    {r₀ BM : ℝ} (S : UniformNativeTenSystem r₀ BM)
    (Z : GenerationParam k × ℂ → Record r₀)
    (ρSlice rChart rSubm rNorm rInv R : ℝ)
    (hρSlicePos : 0 < ρSlice) (hrChartPos : 0 < rChart) (hrSubmPos : 0 < rSubm)
    (hrNormPos : 0 < rNorm) (hrInvPos : 0 < rInv) (hR : 0 < R)
    (eQuot eQuotInv : (GenerationParam k × ℂ) × Column → Column)
    (qQuot : (GenerationParam k × ℂ) × Column → Point)
    (χ ψ : (GenerationParam k × ℂ) × Point → Point)
    (hαAn : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × Column => jointCoframe S.columns (Z v.1, v.2))
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Column) S.invRadius))
    (hαInvAn : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × Column => jointInverseCoframe S.columns (Z v.1, v.2))
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Column) S.invRadius))
    (hαBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ x ∈ Metric.ball (0 : Column) S.invRadius,
      ‖jointCoframe S.columns (Z q, x)‖ ≤ (3 / 2 : ℝ) ∧ ‖jointInverseCoframe S.columns (Z q, x)‖ ≤ 2)
    (heQuotAn : AnalyticOnNhd ℂ eQuot ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Column) rChart))
    (heQuotBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ x ∈ Metric.ball (0 : Column) rChart,
      ‖eQuot (q, x)‖ ≤ 13 * rChart)
    (heQuotInvAn : AnalyticOnNhd ℂ eQuotInv ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Column) rSubm))
    (hqQuotAn : AnalyticOnNhd ℂ qQuot ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Column) rSubm))
    (heQuotInvBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ y ∈ Metric.ball (0 : Column) rSubm,
      ‖eQuotInv (q, y)‖ ≤ rChart ∧ ‖qQuot (q, y)‖ ≤ ρSlice)
    (hχAn : AnalyticOnNhd ℂ χ ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) rNorm))
    (hχBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ x ∈ Metric.ball (0 : Point) rNorm,
      ‖χ (q, x)‖ ≤ ρSlice)
    (hψAn : AnalyticOnNhd ℂ ψ ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) rInv))
    (hψBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ y ∈ Metric.ball (0 : Point) rInv,
      ‖ψ (q, y)‖ ≤ R)
    (d : ℕ) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
        (∀ x ∈ Metric.ball (0 : Column) (S.invRadius / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => jointCoframe S.columns (Z (p, v.1), v.2)) (ε, x)‖ ≤ C1 ∧
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => jointInverseCoframe S.columns (Z (p, v.1), v.2)) (ε, x)‖ ≤ C1) ∧
        (∀ x ∈ Metric.ball (0 : Column) (rChart / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => eQuot ((p, v.1), v.2)) (ε, x)‖ ≤ C1) ∧
        (∀ y ∈ Metric.ball (0 : Column) (rSubm / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => eQuotInv ((p, v.1), v.2)) (ε, y)‖ ≤ C1 ∧
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => qQuot ((p, v.1), v.2)) (ε, y)‖ ≤ C1) ∧
        (∀ x ∈ Metric.ball (0 : Point) (rNorm / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => χ ((p, v.1), v.2)) (ε, x)‖ ≤ C1) ∧
        (∀ y ∈ Metric.ball (0 : Point) (rInv / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => ψ ((p, v.1), v.2)) (ε, y)‖ ≤ C1)) ∧
      (∀ q ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb,
        (∀ x ∈ Metric.ball (0 : Column) (S.invRadius / 2),
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Column => jointCoframe S.columns (Z v.1, v.2)) (q, x)‖ ≤ C1 ∧
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Column => jointInverseCoframe S.columns (Z v.1, v.2)) (q, x)‖ ≤ C1) ∧
        (∀ x ∈ Metric.ball (0 : Column) (rChart / 2),
          ‖iteratedFDeriv ℂ d eQuot (q, x)‖ ≤ C1) ∧
        (∀ y ∈ Metric.ball (0 : Column) (rSubm / 2),
          ‖iteratedFDeriv ℂ d eQuotInv (q, y)‖ ≤ C1 ∧
          ‖iteratedFDeriv ℂ d qQuot (q, y)‖ ≤ C1) ∧
        (∀ x ∈ Metric.ball (0 : Point) (rNorm / 2),
          ‖iteratedFDeriv ℂ d χ (q, x)‖ ≤ C1) ∧
        (∀ y ∈ Metric.ball (0 : Point) (rInv / 2),
          ‖iteratedFDeriv ℂ d ψ (q, y)‖ ≤ C1)) := by
  obtain ⟨c1, hc1, h1s, h1j⟩ := hBlockD (GenerationParam k) Column End a.base a.retained Tb Tin
    (Metric.ball (0 : Column) S.invRadius) (Metric.ball (0 : Column) (S.invRadius / 2))
    (S.invRadius / 4) (3 / 2) (fun v => jointCoframe S.columns (Z v.1, v.2))
    ha.1 ha.2.1 ha.2.2.2.1 hTin (div_pos S.invRadius_pos (by norm_num)) (by norm_num)
    (fun y hy => p61_ball_half_margin S.invRadius_pos hy) hαAn
    (fun p hp ε hε y hy => (hαBnd (p, ε) ⟨hp, hε⟩ y hy).1) d
  obtain ⟨c2, _, h2s, h2j⟩ := hBlockD (GenerationParam k) Column End a.base a.retained Tb Tin
    (Metric.ball (0 : Column) S.invRadius) (Metric.ball (0 : Column) (S.invRadius / 2))
    (S.invRadius / 4) 2 (fun v => jointInverseCoframe S.columns (Z v.1, v.2))
    ha.1 ha.2.1 ha.2.2.2.1 hTin (div_pos S.invRadius_pos (by norm_num)) (by norm_num)
    (fun y hy => p61_ball_half_margin S.invRadius_pos hy) hαInvAn
    (fun p hp ε hε y hy => (hαBnd (p, ε) ⟨hp, hε⟩ y hy).2) d
  obtain ⟨c3, _, h3s, h3j⟩ := hBlockD (GenerationParam k) Column Column a.base a.retained Tb Tin
    (Metric.ball (0 : Column) rChart) (Metric.ball (0 : Column) (rChart / 2))
    (rChart / 4) (13 * rChart) eQuot
    ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) (by positivity)
    (fun y hy => p61_ball_half_margin hrChartPos hy) heQuotAn
    (fun p hp ε hε y hy => heQuotBnd (p, ε) ⟨hp, hε⟩ y hy) d
  obtain ⟨c4, _, h4s, h4j⟩ := hBlockD (GenerationParam k) Column Column a.base a.retained Tb Tin
    (Metric.ball (0 : Column) rSubm) (Metric.ball (0 : Column) (rSubm / 2))
    (rSubm / 4) rChart eQuotInv
    ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hrChartPos.le
    (fun y hy => p61_ball_half_margin hrSubmPos hy) heQuotInvAn
    (fun p hp ε hε y hy => (heQuotInvBnd (p, ε) ⟨hp, hε⟩ y hy).1) d
  obtain ⟨c5, _, h5s, h5j⟩ := hBlockD (GenerationParam k) Column Point a.base a.retained Tb Tin
    (Metric.ball (0 : Column) rSubm) (Metric.ball (0 : Column) (rSubm / 2))
    (rSubm / 4) ρSlice qQuot
    ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hρSlicePos.le
    (fun y hy => p61_ball_half_margin hrSubmPos hy) hqQuotAn
    (fun p hp ε hε y hy => (heQuotInvBnd (p, ε) ⟨hp, hε⟩ y hy).2) d
  obtain ⟨c6, _, h6s, h6j⟩ := hBlockD (GenerationParam k) Point Point a.base a.retained Tb Tin
    (Metric.ball (0 : Point) rNorm) (Metric.ball (0 : Point) (rNorm / 2))
    (rNorm / 4) ρSlice χ
    ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hρSlicePos.le
    (fun y hy => p61_ball_half_margin hrNormPos hy) hχAn
    (fun p hp ε hε y hy => hχBnd (p, ε) ⟨hp, hε⟩ y hy) d
  obtain ⟨c7, _, h7s, h7j⟩ := hBlockD (GenerationParam k) Point Point a.base a.retained Tb Tin
    (Metric.ball (0 : Point) rInv) (Metric.ball (0 : Point) (rInv / 2))
    (rInv / 4) R ψ
    ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hR.le
    (fun y hy => p61_ball_half_margin hrInvPos hy) hψAn
    (fun p hp ε hε y hy => hψBnd (p, ε) ⟨hp, hε⟩ y hy) d
  let C1 : ℝ := max (max (max c1 c2) (max c3 c4)) (max (max c5 c6) c7)
  have h1 : c1 ≤ C1 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h2 : c2 ≤ C1 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h3 : c3 ≤ C1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h4 : c4 ≤ C1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h5 : c5 ≤ C1 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h6 : c6 ≤ C1 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h7 : c7 ≤ C1 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C1, hc1.trans h1, ?_, ?_⟩
  · intro p hp ε hε
    exact ⟨fun x hx => ⟨(h1s p hp ε hε x hx).trans h1, (h2s p hp ε hε x hx).trans h2⟩,
      fun x hx => (h3s p hp ε hε x hx).trans h3,
      fun y hy => ⟨(h4s p hp ε hε y hy).trans h4, (h5s p hp ε hε y hy).trans h5⟩,
      fun x hx => (h6s p hp ε hε x hx).trans h6,
      fun y hy => (h7s p hp ε hε y hy).trans h7⟩
  · intro q hq
    exact ⟨fun x hx => ⟨(h1j q hq x hx).trans h1, (h2j q hq x hx).trans h2⟩,
      fun x hx => (h3j q hq x hx).trans h3,
      fun y hy => ⟨(h4j q hq y hy).trans h4, (h5j q hq y hy).trans h5⟩,
      fun x hx => (h6j q hq x hx).trans h6,
      fun y hy => (h7j q hq y hy).trans h7⟩

private theorem p61_deriv_bounds_part2
    (hBlockD : T_6_1_joint_iterated_fderiv_cauchy_v1) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a)
    (Tb Tin R r time B CP : ℝ) (hTin : Tb < Tin)
    (hR : 0 < R) (hr : 0 < r) (htime : 0 < time) (hB0 : 0 ≤ B) (hCP0 : 0 ≤ CP)
    (G F : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (PTr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (hGAnR : ∀ i j, AnalyticOnNhd ℂ (fun v => G v i j) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hGInvAnR : ∀ i j, AnalyticOnNhd ℂ (fun v => (G v)⁻¹ i j) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hGBndR : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ x ∈ Metric.ball (0 : Point) R, ∀ i j,
      ‖G (q, x) i j‖ ≤ B ∧ ‖(G (q, x))⁻¹ i j‖ ≤ B)
    (hFAn : ∀ i j, AnalyticOnNhd ℂ (fun v => F v i j) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hFInvAn : ∀ i j, AnalyticOnNhd ℂ (fun v => (F v)⁻¹ i j) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hFBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ x ∈ Metric.ball (0 : Point) R, ∀ i j,
      ‖F (q, x) i j‖ ≤ 2 ∧ ‖(F (q, x))⁻¹ i j‖ ≤ 2)
    (hγAnR : AnalyticOnNhd ℂ γ ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom r 5 time))
    (hStayHalf : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ u ∈ flowDom r 5 time, ‖γ (q, u)‖ < R / 2)
    (hPTrAn : ∀ l m, AnalyticOnNhd ℂ (fun v => PTr v l m) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom r 5 time))
    (hPTrInvAn : ∀ l m, AnalyticOnNhd ℂ (fun v => (PTr v)⁻¹ l m) ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom r 5 time))
    (hPTrBnd : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ u ∈ flowDom r 5 time,
      (PTr (q, u)).det ≠ 0 ∧ ∀ l m, ‖PTr (q, u) l m‖ ≤ CP ∧ ‖(PTr (q, u))⁻¹ l m‖ ≤ CP)
    (d : ℕ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
        (∀ x ∈ Metric.ball (0 : Point) (R / 2), ∀ i j : Index,
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => G ((p, v.1), v.2) i j) (ε, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (G ((p, v.1), v.2))⁻¹ i j) (ε, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => F ((p, v.1), v.2) i j) (ε, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (F ((p, v.1), v.2))⁻¹ i j) (ε, x)‖ ≤ C2) ∧
        (∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
          ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
            γ ((p, v.1), v.2.1, v.2.2.1, v.2.2.2)) (ε, u)‖ ≤ C2 ∧
          ∀ l m : Fin 6,
            ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
              PTr ((p, v.1), v.2.1, v.2.2.1, v.2.2.2) l m) (ε, u)‖ ≤ C2 ∧
            ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
              (PTr ((p, v.1), v.2.1, v.2.2.1, v.2.2.2))⁻¹ l m) (ε, u)‖ ≤ C2)) ∧
      (∀ q ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb,
        (∀ x ∈ Metric.ball (0 : Point) (R / 2), ∀ i j : Index,
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => G ((v.1.1, v.1.2), v.2) i j) (q, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => (G ((v.1.1, v.1.2), v.2))⁻¹ i j) (q, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => F ((v.1.1, v.1.2), v.2) i j) (q, x)‖ ≤ C2 ∧
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => (F ((v.1.1, v.1.2), v.2))⁻¹ i j) (q, x)‖ ≤ C2) ∧
        (∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
          ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
            γ ((v.1.1, v.1.2), v.2.1, v.2.2.1, v.2.2.2)) (q, u)‖ ≤ C2 ∧
          ∀ l m : Fin 6,
            ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              PTr ((v.1.1, v.1.2), v.2.1, v.2.2.1, v.2.2.2) l m) (q, u)‖ ≤ C2 ∧
            ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              (PTr ((v.1.1, v.1.2), v.2.1, v.2.2.1, v.2.2.2))⁻¹ l m) (q, u)‖ ≤ C2)) := by
  let Kbase := a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb
  have hGD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ij : Index × Index),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => G ((p, v.1), v.2) ij.1 ij.2) (ε, x)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => G v ij.1 ij.2) (q, x)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε x hx => (h.1 p hp ε hε x hx).trans hle,
        fun q hq x hx => (h.2 q hq x hx).trans hle⟩) fun ij =>
      hBlockD (GenerationParam k) Point ℂ a.base a.retained Tb Tin
        (Metric.ball (0 : Point) R) (Metric.ball (0 : Point) (R / 2))
        (R / 4) B (fun v => G v ij.1 ij.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hB0
        (fun y hy => p61_ball_half_margin hR hy) (hGAnR ij.1 ij.2)
        (fun p hp ε hε y hy => (hGBndR (p, ε) ⟨hp, hε⟩ y hy ij.1 ij.2).1) d
  have hGInvD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ij : Index × Index),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (G ((p, v.1), v.2))⁻¹ ij.1 ij.2) (ε, x)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => (G v)⁻¹ ij.1 ij.2) (q, x)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε x hx => (h.1 p hp ε hε x hx).trans hle,
        fun q hq x hx => (h.2 q hq x hx).trans hle⟩) fun ij =>
      hBlockD (GenerationParam k) Point ℂ a.base a.retained Tb Tin
        (Metric.ball (0 : Point) R) (Metric.ball (0 : Point) (R / 2))
        (R / 4) B (fun v => (G v)⁻¹ ij.1 ij.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) hB0
        (fun y hy => p61_ball_half_margin hR hy) (hGInvAnR ij.1 ij.2)
        (fun p hp ε hε y hy => (hGBndR (p, ε) ⟨hp, hε⟩ y hy ij.1 ij.2).2) d
  have hFD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ij : Index × Index),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => F ((p, v.1), v.2) ij.1 ij.2) (ε, x)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => F v ij.1 ij.2) (q, x)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε x hx => (h.1 p hp ε hε x hx).trans hle,
        fun q hq x hx => (h.2 q hq x hx).trans hle⟩) fun ij =>
      hBlockD (GenerationParam k) Point ℂ a.base a.retained Tb Tin
        (Metric.ball (0 : Point) R) (Metric.ball (0 : Point) (R / 2))
        (R / 4) 2 (fun v => F v ij.1 ij.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) (by norm_num)
        (fun y hy => p61_ball_half_margin hR hy) (hFAn ij.1 ij.2)
        (fun p hp ε hε y hy => (hFBnd (p, ε) ⟨hp, hε⟩ y hy ij.1 ij.2).1) d
  have hFInvD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ij : Index × Index),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (F ((p, v.1), v.2))⁻¹ ij.1 ij.2) (ε, x)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ x ∈ Metric.ball (0 : Point) (R / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point => (F v)⁻¹ ij.1 ij.2) (q, x)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε x hx => (h.1 p hp ε hε x hx).trans hle,
        fun q hq x hx => (h.2 q hq x hx).trans hle⟩) fun ij =>
      hBlockD (GenerationParam k) Point ℂ a.base a.retained Tb Tin
        (Metric.ball (0 : Point) R) (Metric.ball (0 : Point) (R / 2))
        (R / 4) 2 (fun v => (F v)⁻¹ ij.1 ij.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin (by positivity) (by norm_num)
        (fun y hy => p61_ball_half_margin hR hy) (hFInvAn ij.1 ij.2)
        (fun p hp ε hε y hy => (hFBnd (p, ε) ⟨hp, hε⟩ y hy ij.1 ij.2).2) d
  let δFlow : ℝ := min (r / 4) (min (5 / 4) (time / 4))
  have hδFlow : 0 < δFlow := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hγD := hBlockD (GenerationParam k) (Point × Point × ℂ) Point a.base a.retained Tb Tin
    (flowDom r 5 time) (flowDom (r / 2) (5 / 2) (time / 2)) δFlow R γ
    ha.1 ha.2.1 ha.2.2.2.1 hTin hδFlow hR.le
    (fun u hu => p61_flowDom_half_margin hr (by norm_num) htime hu) hγAnR
    (fun p hp ε hε u hu => (hStayHalf (p, ε) ⟨hp, hε⟩ u hu).le.trans (by linarith)) d
  have hPD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (lm : Fin 6 × Fin 6),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
        ∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) => PTr ((p, v.1), v.2) lm.1 lm.2) (ε, u)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) => PTr v lm.1 lm.2) (q, u)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε u hu => (h.1 p hp ε hε u hu).trans hle,
        fun q hq u hu => (h.2 q hq u hu).trans hle⟩) fun lm =>
      hBlockD (GenerationParam k) (Point × Point × ℂ) ℂ a.base a.retained Tb Tin
        (flowDom r 5 time) (flowDom (r / 2) (5 / 2) (time / 2)) δFlow CP (fun v => PTr v lm.1 lm.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin hδFlow hCP0
        (fun u hu => p61_flowDom_half_margin hr (by norm_num) htime hu) (hPTrAn lm.1 lm.2)
        (fun p hp ε hε u hu => ((hPTrBnd (p, ε) ⟨hp, hε⟩ u hu).2 lm.1 lm.2).1) d
  have hPInvD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (lm : Fin 6 × Fin 6),
      (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
        ∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
        ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) => (PTr ((p, v.1), v.2))⁻¹ lm.1 lm.2) (ε, u)‖ ≤ C) ∧
      (∀ q ∈ Kbase, ∀ u ∈ flowDom (r / 2) (5 / 2) (time / 2),
        ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) => (PTr v)⁻¹ lm.1 lm.2) (q, u)‖ ≤ C) :=
    p61_finset_max_cauchy (fun _ _ _ hle h => ⟨fun p hp ε hε u hu => (h.1 p hp ε hε u hu).trans hle,
        fun q hq u hu => (h.2 q hq u hu).trans hle⟩) fun lm =>
      hBlockD (GenerationParam k) (Point × Point × ℂ) ℂ a.base a.retained Tb Tin
        (flowDom r 5 time) (flowDom (r / 2) (5 / 2) (time / 2)) δFlow CP (fun v => (PTr v)⁻¹ lm.1 lm.2)
        ha.1 ha.2.1 ha.2.2.2.1 hTin hδFlow hCP0
        (fun u hu => p61_flowDom_half_margin hr (by norm_num) htime hu) (hPTrInvAn lm.1 lm.2)
        (fun p hp ε hε u hu => ((hPTrBnd (p, ε) ⟨hp, hε⟩ u hu).2 lm.1 lm.2).2) d
  obtain ⟨c8, hc8, h8⟩ := hGD
  obtain ⟨c9, _, h9⟩ := hGInvD
  obtain ⟨c10, _, h10⟩ := hFD
  obtain ⟨c11, _, h11⟩ := hFInvD
  obtain ⟨c12, _, h12s, h12j⟩ := hγD
  obtain ⟨c13, _, h13⟩ := hPD
  obtain ⟨c14, _, h14⟩ := hPInvD
  let C2 : ℝ := max (max (max c8 c9) (max c10 c11)) (max (max c12 c13) c14)
  have h8le : c8 ≤ C2 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h9le : c9 ≤ C2 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h10le : c10 ≤ C2 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h11le : c11 ≤ C2 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h12le : c12 ≤ C2 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h13le : c13 ≤ C2 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h14le : c14 ≤ C2 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C2, hc8.trans h8le, ?_, ?_⟩
  · intro p hp ε hε
    exact ⟨fun x hx i j => ⟨((h8 (i, j)).1 p hp ε hε x hx).trans h8le,
        ((h9 (i, j)).1 p hp ε hε x hx).trans h9le,
        ((h10 (i, j)).1 p hp ε hε x hx).trans h10le,
        ((h11 (i, j)).1 p hp ε hε x hx).trans h11le⟩,
      fun u hu => ⟨(h12s p hp ε hε u hu).trans h12le,
        fun l m => ⟨((h13 (l, m)).1 p hp ε hε u hu).trans h13le,
          ((h14 (l, m)).1 p hp ε hε u hu).trans h14le⟩⟩⟩
  · intro q hq
    exact ⟨fun x hx i j => ⟨((h8 (i, j)).2 q hq x hx).trans h8le,
        ((h9 (i, j)).2 q hq x hx).trans h9le,
        ((h10 (i, j)).2 q hq x hx).trans h10le,
        ((h11 (i, j)).2 q hq x hx).trans h11le⟩,
      fun u hu => ⟨(h12j q hq u hu).trans h12le,
        fun l m => ⟨((h13 (l, m)).2 q hq u hu).trans h13le,
          ((h14 (l, m)).2 q hq u hu).trans h14le⟩⟩⟩

private theorem p61_build_witness
    (unique : T_4_2_hit_unique) (sky : T_4_2_sky_canonical_conj)
    (contact : T_4_2_hilbert_contact_core) (bundle : T_4_2_tractor_bundle_core)
    (incidence : T_4_2_sky_incidence_core) (normal : T_4_2_tractor_normal_core)
    (frame : T_4_2_ray_frame_core) (twist : T_4_2_ray_twist_section) (rulings : T_4_2_ray_rulings)
    (P : GenerationPresentation) {k : ℕ} (a : GenerationInput k)
    (Tb Tin r₀ BM ρ₀ R r time : ℝ) (hR : 0 < R) (hRρ : R < ρ₀)
    (Z : GenerationParam k × ℂ → Record r₀)
    (G F : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (PTr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (hZB : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ‖Z q‖ ≤ BM)
    (hScalar : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      scalarField (toFamily r₀ (Z q)) = q.2 * a.label q.1)
    (hFree : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ∀ j : ℕ,
      freeFields (toFamily r₀ (Z q)) j =
        q.2 • (generationPlus (a.input q.1) j, generationMinus (a.input q.1) j))
    (hGAnR : ∀ i j, AnalyticOnNhd ℂ (fun v => G v i j)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hFAn : ∀ i j, AnalyticOnNhd ℂ (fun v => F v i j)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ Metric.ball (0 : Point) R))
    (hFlow : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x)) (fun x k' t => γ (q, x, k', t)) R r 5 time)
    (hTr : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      IsTractorTransportOn (q.2 * a.label q.1) (fun x => G (q, x)) r 5 time
        (fun x k' t => γ (q, x, k', t)) (fun x k' t => PTr (q, x, k', t)))
    (hBExtra : ∀ q ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, ‖Z q‖ ≤ BM →
      IsMarkedNormalEinsteinOn (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) ρ₀ ∧
      IsRadialFrameOn (fun x => G (q, x)) R (fun x => F (q, x)) ∧
      ∀ j : ℕ,
        germPlusRecord (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) j =
          (freeFields (toFamily r₀ (Z q)) j).1 ∧
        germMinusRecord (scalarField (toFamily r₀ (Z q))) (fun x => G (q, x)) j =
          (freeFields (toFamily r₀ (Z q)) j).2)
    (b : ℝ) (hb : 1 < b) (hbTin : b < Tin) :
    let W : CartanGenerationWitness k :=
      { Tb := Tb
        Tin := Tin
        radius := R
        chartRadius := r
        velocityBound := 5
        timeRadius := time
        metric := fun p ε x => G ((p, ε), x)
        frame := fun p ε x => F ((p, ε), x)
        geodesic := fun p ε x k' t => γ ((p, ε), x, k', t)
        parallelTractor := fun p ε x k' t => PTr ((p, ε), x, k', t)
        ray := fun p ε => generationRayTupleWithFrame P (ε * a.label p)
          (fun x => G ((p, ε), x)) (fun x => F ((p, ε), x))
          (fun x k' t => γ ((p, ε), x, k', t)) (fun x k' t => PTr ((p, ε), x, k', t)) r time }
    IsCartanGenerationWitness P a {W with Tb := b} := by
  let rebracket : GenerationParam k × ℂ × Point → (GenerationParam k × ℂ) × Point :=
    fun v => ((v.1, v.2.1), v.2.2)
  have hrebracket (v : GenerationParam k × ℂ × Point) : AnalyticAt ℂ rebracket v :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  refine ⟨hb, hbTin, hR, ?_, ?_, ?_⟩
  · exact fun i j v hv => (hGAnR i j (rebracket v) ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩).comp (hrebracket v)
  · exact fun i j v hv => (hFAn i j (rebracket v) ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩).comp (hrebracket v)
  · intro p hp ε hε
    have hq : (p, ε) ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin := ⟨hp, Metric.closedBall_subset_ball hbTin hε⟩
    obtain ⟨hNorm0, hRadial, hRec⟩ := hBExtra (p, ε) hq (hZB (p, ε) hq)
    rw [hScalar (p, ε) hq] at hNorm0 hRec
    have hMetricR : IsMarkedNormalEinsteinOn (ε * a.label p) (fun x => G ((p, ε), x)) R :=
      ⟨hR, hNorm0.2.1, fun x hx => hNorm0.2.2 x (Metric.ball_subset_ball hRρ.le hx)⟩
    have hGerm := p61_normalMetricGerm hMetricR
    have hf := hFlow (p, ε) hq
    have htr := hTr (p, ε) hq
    obtain ⟨htrans, hcan, hObj, hRecover⟩ :=
      p61_originalRayFromHitFlow unique sky contact bundle incidence normal frame twist rulings P hGerm hf htr
    refine ⟨hGerm, hMetricR, hRadial, hf, htr, htrans, rfl, hcan, hObj, hRecover, ?_, ?_⟩
    · funext j
      simpa only [hFree (p, ε) hq j, Prod.smul_fst] using (hRec j).1
    · funext j
      simpa only [hFree (p, ε) hq j, Prod.smul_snd] using (hRec j).2

/-! ### Main milestone theorem -/

theorem S_6_1_cartan_family_uniform_geometry_v1_v1
    (hBlockA : T_6_1_cartan_ten_coframe_family_v1)
    (hBlockA2 : T_6_1_uniform_quotient_submersion_v1)
    (hBlockB : T_6_1_uniform_normal_inverse_v1)
    (hBlockC1 : T_6_1_tractor_transport_inverse_bound_v1)
    (hBlockC2 : T_6_1_canonical_tractor_affine_line_v1)
    (hBlockD : T_6_1_joint_iterated_fderiv_cauchy_v1)
    (hBlockE : T_6_1_family_short_contact_bundle_atlas_v1)
    (osgood : T_holo_osgood)
    (contours : T_3_1_residue_contour_family_radius)
    (components : T_3_1_residue_component_ev_bounds)
    (correspond : T_3_1_residue_correspondence)
    (invariant : T_3_1_residue_contour_rep_independent)
    (pack : T_4_1_factorial_iff_record)
    (estimate : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique)
    (sky : T_4_2_sky_canonical_conj)
    (contact : T_4_2_hilbert_contact_core)
    (bundle : T_4_2_tractor_bundle_core)
    (incidence : T_4_2_sky_incidence_core)
    (normal : T_4_2_tractor_normal_core)
    (frame : T_4_2_ray_frame_core)
    (twist : T_4_2_ray_twist_section)
    (rulings : T_4_2_ray_rulings) :
    T_6_1_cartan_family_uniform_geometry_v1 := by
  intro Tb Tin hTb hTin P k a ha Ω _Kbase
  have hΩ : IsOpen Ω := ha.1.prod Metric.isOpen_ball
  have hTin₀ : 0 < Tin := by linarith
  -- Step 1: Pack original contour family into bounded holomorphic records X and Z = ε • X
  rcases p61_packedOriginalContours osgood contours components correspond invariant pack a ha with
    ⟨r₀, M, hPack0⟩
  have hr₀ := hPack0.1
  have hM := hPack0.2.1
  rcases hPack0.2.2 with ⟨X, hPack1⟩
  have hX := hPack1.1
  have hXbound := hPack1.2.1
  have hXread := hPack1.2.2
  let Z : GenerationParam k × ℂ → Record r₀ := fun q => q.2 • X q.1
  have hZ : AnalyticOnNhd ℂ Z Ω := fun q hq =>
    analyticAt_snd.smul ((hX q.1 hq.1).comp analyticAt_fst)
  have hZB : ∀ q ∈ Ω, ‖Z q‖ ≤ Tin * M := by
    intro q hq
    change ‖q.2 • X q.1‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (mem_ball_zero_iff.mp hq.2).le (hXbound q.1 hq.1) (norm_nonneg _) hTin₀.le
  have hTinM : 0 ≤ Tin * M := mul_nonneg hTin₀.le hM
  have hLabelPair := p61_generationLabelAnalyticBound osgood a ha
  have hLabelAn := hLabelPair.1
  rcases hLabelPair.2 with ⟨MΛ₀, hLabelPair2⟩
  have hMΛ₀ := hLabelPair2.1
  have hLabelBnd := hLabelPair2.2
  let Λ : GenerationParam k × ℂ → ℂ := fun q => q.2 * a.label q.1
  have hΛAn : AnalyticOnNhd ℂ Λ Ω := fun q hq =>
    analyticAt_snd.mul (AnalyticAt.comp (f := Prod.fst) (x := q) (hLabelAn q.1 hq.1) analyticAt_fst)
  let MΛ : ℝ := Tin * MΛ₀
  have hMΛ : 0 ≤ MΛ := mul_nonneg hTin₀.le hMΛ₀
  have hΛBnd : ∀ q ∈ Ω, ‖Λ q‖ ≤ MΛ := by
    intro q hq
    dsimp [Λ, MΛ]
    rw [norm_mul]
    exact mul_le_mul (mem_ball_zero_iff.mp hq.2).le (hLabelBnd q.1 hq.1) (norm_nonneg _) hTin₀.le
  have hScalar (q : GenerationParam k × ℂ) (hq : q ∈ Ω) :
      scalarField (toFamily r₀ (Z q)) = Λ q := by
    change scalarField (toFamily r₀ (q.2 • X q.1)) = _
    rw [toFamily_smul]
    change q.2 * scalarField (toFamily r₀ (X q.1)) = _
    rw [(hXread q.1 hq.1).1]
  have hFree (q : GenerationParam k × ℂ) (hq : q ∈ Ω) (j : ℕ) :
      freeFields (toFamily r₀ (Z q)) j =
        q.2 • (generationPlus (a.input q.1) j, generationMinus (a.input q.1) j) := by
    change freeFields (toFamily r₀ (q.2 • X q.1)) j = _
    rw [toFamily_smul]
    change q.2 • freeFields (toFamily r₀ (X q.1)) j = _
    rw [(hXread q.1 hq.1).2 j]
  -- Step 2: Block A and Block B with opaque Gsys and no dsimp zeta-expansion
  have hA0 := hBlockA r₀ (Tin * M) hr₀ hTinM
  have hB0raw := hBlockB r₀ (Tin * M) hr₀ hTinM
  generalize buildUniformOriginalMetricSystem r₀ (Tin * M) hr₀ hTinM = Gsys at hA0 hB0raw
  let S := Gsys.tenSystem
  let ρSlice := Gsys.rho
  have hρSlicePos := hA0.1
  have hρSliceInv := hA0.2.1
  have hInvRad := hA0.2.2.1
  have hA := hA0.2.2.2 (GenerationParam k × ℂ) Ω Z hZ hZB
  have hUAn := hA.1
  have hColAn := hA.2.1
  have hαAn := hA.2.2.1
  have hαInvAn := hA.2.2.2.1
  have hαBnd := hA.2.2.2.2.1
  have hAPt := hA.2.2.2.2.2
  -- Step 3: Block A2 (family-uniform 10D → 4D vertical-flow quotient submersion)
  have hSliceSmall : ∀ (X' : Record r₀) (hX' : ‖X'‖ ≤ Tin * M),
      ∀ z ∈ Metric.ball (0 : Point) ρSlice, ‖1 - sliceTheta (S.chart X' hX') z‖ < (1 / 2 : ℝ) := by
    intro X' hX' z hz
    rw [← jointSliceTheta_eq S X' hX' z]
    exact (Gsys.joint_sliceTheta_bounds X' hX' (X', z) ⟨Metric.mem_ball_self S.radius_pos, hz⟩).1
  rcases hBlockA2 r₀ (Tin * M) S ρSlice hρSlicePos hρSliceInv hSliceSmall
      (GenerationParam k × ℂ) Ω Z hΩ hZ hZB with
    ⟨rVertFlow, rChart, rSubm, rSliceSubm, ΦVert, eQuot, eQuotInv, qQuot, hA2⟩
  have hrVPos := hA2.1
  have hrVInv := hA2.2.1
  have hrChartPos := hA2.2.2.1
  have hrChartV := hA2.2.2.2.1
  have hrSubmPos := hA2.2.2.2.2.1
  have hrSubmInv := hA2.2.2.2.2.2.1
  have hrSlicePos := hA2.2.2.2.2.2.2.1
  have hrSliceRho := hA2.2.2.2.2.2.2.2.1
  have hrSliceChart := hA2.2.2.2.2.2.2.2.2.1
  have hrSliceSubm := hA2.2.2.2.2.2.2.2.2.2.1
  have hΦVertAn := hA2.2.2.2.2.2.2.2.2.2.2.1
  have heQuotAn := hA2.2.2.2.2.2.2.2.2.2.2.2.1
  have heQuotInvAn := hA2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqQuotAn := hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heQuotBnd := hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heQuotInvBnd := hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQuotPt := hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Step 4: Block B (uniform normal coordinates χ, ψ, metric G, frame F, flow γ)
  rcases hB0raw with ⟨ρ₀, B, R, T, rNorm, rInv, hB1⟩
  have hB0 := hB1.2.1
  have hR := hB1.2.2.1
  have hRρ := hB1.2.2.2.1
  have hRT := hB1.2.2.2.2.1
  have hrNormPos := hB1.2.2.2.2.2.1
  have hrNormR := hB1.2.2.2.2.2.2.1
  have hrInvPos := hB1.2.2.2.2.2.2.2.1
  have hrInvRho := hB1.2.2.2.2.2.2.2.2.1
  rcases hB1.2.2.2.2.2.2.2.2.2 (GenerationParam k × ℂ) Ω Z hΩ hZ hZB with
    ⟨χ, ψ, G, F, γ, hB2⟩
  have hχAn0 := hB2.1
  have hψAn := hB2.2.1
  have hGAn0 := hB2.2.2.1
  have hGInvAn0 := hB2.2.2.2.1
  have hFAn := hB2.2.2.2.2.1
  have hFInvAn := hB2.2.2.2.2.2.1
  have hγAn0 := hB2.2.2.2.2.2.2.1
  have hχBnd0 := hB2.2.2.2.2.2.2.2.1
  have hψBnd := hB2.2.2.2.2.2.2.2.2.1
  have hGBnd0 := hB2.2.2.2.2.2.2.2.2.2.1
  have hFBnd := hB2.2.2.2.2.2.2.2.2.2.2.1
  have hBPt := hB2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Shrink hit-flow data from (ρ₀, R, 5, T) to (R, r, 5, time) with r = R / 40 so ‖γ‖ < R / 2
  let r : ℝ := R / 40
  let time : ℝ := 3 * r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have htime : 0 < time := by dsimp [time]; positivity
  have htimeT : time ≤ T := by dsimp [time, r]; linarith
  have hχAn : AnalyticOnNhd ℂ χ (Ω ×ˢ Metric.ball (0 : Point) R) :=
    hχAn0.mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hRρ.le hp.2⟩)
  have hGAnR (a' b' : Index) : AnalyticOnNhd ℂ (fun p => G p a' b') (Ω ×ˢ Metric.ball (0 : Point) R) :=
    (hGAn0 a' b').mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hRρ.le hp.2⟩)
  have hGInvAnR (a' b' : Index) : AnalyticOnNhd ℂ (fun p => (G p)⁻¹ a' b') (Ω ×ˢ Metric.ball (0 : Point) R) :=
    (hGInvAn0 a' b').mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hRρ.le hp.2⟩)
  have hγAnR : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom r 5 time) :=
    hγAn0.mono (fun _ hp => ⟨hp.1, hp.2.1.trans hrR, hp.2.2.1, hp.2.2.2.trans_le htimeT⟩)
  have hFlowAndHalf (q : GenerationParam k × ℂ) (hq : q ∈ Ω) :
      IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
        (fun x k' t => γ (q, x, k', t)) R r 5 time ∧
      ∀ u ∈ flowDom r 5 time, ‖γ (q, u)‖ < R / 2 :=
    p61_hitFlowOnFrameBall40 estimate (hBPt q hq (hZB q hq)).2.2.2.2.2.2.2.2.2.1
  have hFlow (q : GenerationParam k × ℂ) (hq : q ∈ Ω) := (hFlowAndHalf q hq).1
  have hStayHalf (q : GenerationParam k × ℂ) (hq : q ∈ Ω) := (hFlowAndHalf q hq).2
  -- Step 5: Block C-1 (joint tractor transport PTr, PTr⁻¹, det ≠ 0, uniform bound CP)
  rcases hBlockC1 (GenerationParam k × ℂ) Ω Λ G F γ R r 5 time B MΛ
      hΩ hR hr (by norm_num) htime hB0 hMΛ hΛAn hΛBnd hGAnR hGInvAnR
      (fun q hq x hx => hGBnd0 q hq x (Metric.ball_subset_ball hRρ.le hx))
      hγAnR hFlow hStayHalf with
    ⟨PTr, CP, hC1⟩
  have hCP0 := hC1.1
  have hPTrAn := hC1.2.1
  have hPTrInvAn := hC1.2.2.1
  have hPTrBnd := hC1.2.2.2.1
  have hTr := hC1.2.2.2.2
  -- Assemble CartanGenerationWitness W
  let W : CartanGenerationWitness k :=
    { Tb := Tb
      Tin := Tin
      radius := R
      chartRadius := r
      velocityBound := 5
      timeRadius := time
      metric := fun p ε x => G ((p, ε), x)
      frame := fun p ε x => F ((p, ε), x)
      geodesic := fun p ε x k' t => γ ((p, ε), x, k', t)
      parallelTractor := fun p ε x k' t => PTr ((p, ε), x, k', t)
      ray := fun p ε => generationRayTupleWithFrame P (ε * a.label p)
        (fun x => G ((p, ε), x)) (fun x => F ((p, ε), x))
        (fun x k' t => γ ((p, ε), x, k', t)) (fun x k' t => PTr ((p, ε), x, k', t)) r time }
  have hWitness (b : ℝ) (hb : 1 < b) (hbTin : b < Tin) :
      IsCartanGenerationWitness P a {W with Tb := b} :=
    p61_build_witness unique sky contact bundle incidence normal frame twist rulings
      P a Tb Tin r₀ (Tin * M) ρ₀ R r time hR hRρ Z G F γ PTr hZB hScalar hFree
      hGAnR hFAn hFlow hTr
      (fun q hq hZq =>
        ⟨(hBPt q hq hZq).2.2.2.2.2.2.2.1,
         (hBPt q hq hZq).2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,
         (hBPt q hq hZq).2.2.2.2.2.2.2.2.2.2⟩)
      b hb hbTin
  have hW_eq : {W with Tb := Tb} = W := rfl
  have hWitnessTb : IsCartanGenerationWitness P a W := hW_eq ▸ hWitness Tb hTb hTin
  have hFlowW (p : GenerationParam k) (ε : ℂ) (hq : (p, ε) ∈ Ω) :
      IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
        W.radius W.chartRadius W.velocityBound W.timeRadius := hFlow (p, ε) hq
  have hTrW (p : GenerationParam k) (ε : ℂ) (hq : (p, ε) ∈ Ω) :
      IsTractorTransportOn (ε * a.label p) (W.metric p ε)
        W.chartRadius W.velocityBound W.timeRadius
        (W.geodesic p ε) (W.parallelTractor p ε) := hTr (p, ε) hq
  -- Step 6: Block E (uniform convex parent disc + uniform Hausdorff short-flow quotient & atlas)
  rcases hBlockE W.radius W.chartRadius W.velocityBound W.timeRadius hr le_rfl hrR with
    ⟨δGraph, CGraph, rQuot, hE⟩
  -- Provide all 21 existential witnesses first, then prove Conjuncts (1)–(6) stepwise
  refine ⟨r₀, M, X, S, ρSlice, rVertFlow, rChart, rSubm, rSliceSubm,
    ΦVert, eQuot, eQuotInv, qQuot, W, χ, ψ, rNorm, rInv, δGraph, CGraph, rQuot, ?_⟩
  -- Conjunct (1)
  refine ⟨hr₀, hM, hX, fun p hp => ⟨hXbound p hp, (hXread p hp).1, (hXread p hp).2⟩, hZB, ?_⟩
  -- Conjunct (2)
  refine ⟨hρSlicePos, hρSliceInv, hInvRad,
    hrVPos, hrVInv, hrChartPos, hrChartV, hrSubmPos, hrSubmInv,
    hrSlicePos, hrSliceRho, hrSliceChart, hrSliceSubm,
    hUAn, hColAn, hαAn, hαInvAn, hΦVertAn, heQuotAn, heQuotInvAn, hqQuotAn, ?_, ?_⟩
  · intro q hq hZq
    have ha' := hAPt q hq hZq
    have hq' := hQuotPt q hq hZq
    exact ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1, ha'.2.2.2.2.2.1,
      ha'.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.1,
      ha'.2.2.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.2.2.1,
      hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2.1, hq'.2.2.2.2.2.1,
      hq'.2.2.2.2.2.2.1, hq'.2.2.2.2.2.2.2.1, hq'.2.2.2.2.2.2.2.2.1,
      hq'.2.2.2.2.2.2.2.2.2.1, hq'.2.2.2.2.2.2.2.2.2.2.1,
      hq'.2.2.2.2.2.2.2.2.2.2.2.1, hq'.2.2.2.2.2.2.2.2.2.2.2.2,
      ha'.2.2.2.2.2.2.2.2.2.2.2⟩
  -- Conjunct (3)
  refine ⟨hrNormPos, hrNormR, hrInvPos, hrInvRho, rfl, rfl,
    hWitnessTb, hWitness,
    hχAn, hψAn, hγAnR, hPTrAn, hPTrInvAn, ?_, ?_⟩
  · rintro ⟨p, ε⟩ hq hZq
    have hb' := hBPt (p, ε) hq hZq
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1,
      fun x hx => hb'.2.2.2.2.2.2.1 x (Metric.ball_subset_ball hRρ.le hx),
      hb'.2.2.2.2.2.2.2.1.2.1, hb'.2.2.2.2.2.2.2.2.1,
      hFlowW p ε hq, hTrW p ε hq, fun u hu => (hPTrBnd (p, ε) hq u hu).1⟩
  -- Conjunct (4)
  refine ⟨?_, ?_⟩
  · intro d
    rcases p61_deriv_bounds_part1 hBlockD a ha Tb Tin hTin S Z
      ρSlice rChart rSubm rNorm rInv R hρSlicePos hrChartPos hrSubmPos hrNormPos hrInvPos hR
      eQuot eQuotInv qQuot χ ψ
      (hαAn.mono fun _ hp => ⟨hp.1, Metric.ball_subset_ball hInvRad hp.2⟩)
      hαInvAn hαBnd heQuotAn heQuotBnd heQuotInvAn hqQuotAn heQuotInvBnd
      (hχAn.mono fun _ hp => ⟨hp.1, Metric.ball_subset_ball hrNormR hp.2⟩)
      (fun q hq y hy => hχBnd0 q hq y (Metric.ball_subset_ball (hrNormR.trans hRρ.le) hy))
      hψAn hψBnd d with ⟨C1, hD1⟩
    rcases p61_deriv_bounds_part2 hBlockD a ha Tb Tin R r time B CP
      hTin hR hr htime hB0 hCP0 G F γ PTr hGAnR hGInvAnR
      (fun q hq y hy i j => hGBnd0 q hq y (Metric.ball_subset_ball hRρ.le hy) i j)
      hFAn hFInvAn hFBnd hγAnR hStayHalf hPTrAn hPTrInvAn hPTrBnd d with ⟨C2, hD2⟩
    let Cd : ℝ := max C1 C2
    have hle1 : C1 ≤ Cd := le_max_left _ _
    have hle2 : C2 ≤ Cd := le_max_right _ _
    refine ⟨Cd, hD1.1.trans hle1, ?_, ?_⟩
    · intro p hp ε hε
      have h1 := hD1.2.1 p hp ε hε
      have h2 := hD2.2.1 p hp ε hε
      exact ⟨fun x hx => ⟨(h1.1 x hx).1.trans hle1, (h1.1 x hx).2.trans hle1⟩,
        fun x hx => (h1.2.1 x hx).trans hle1,
        fun y hy => ⟨(h1.2.2.1 y hy).1.trans hle1, (h1.2.2.1 y hy).2.trans hle1⟩,
        fun x hx => (h1.2.2.2.1 x hx).trans hle1,
        fun y hy => (h1.2.2.2.2 y hy).trans hle1,
        fun x hx i j => ⟨(h2.1 x hx i j).1.trans hle2, (h2.1 x hx i j).2.1.trans hle2,
          (h2.1 x hx i j).2.2.1.trans hle2, (h2.1 x hx i j).2.2.2.trans hle2⟩,
        fun u hu => ⟨(h2.2 u hu).1.trans hle2, fun l m =>
          ⟨((h2.2 u hu).2 l m).1.trans hle2, ((h2.2 u hu).2 l m).2.trans hle2⟩⟩⟩
    · intro q hq
      have h1 := hD1.2.2 q hq
      have h2 := hD2.2.2 q hq
      exact ⟨fun x hx => ⟨(h1.1 x hx).1.trans hle1, (h1.1 x hx).2.trans hle1⟩,
        fun x hx => (h1.2.1 x hx).trans hle1,
        fun y hy => ⟨(h1.2.2.1 y hy).1.trans hle1, (h1.2.2.1 y hy).2.trans hle1⟩,
        fun x hx => (h1.2.2.2.1 x hx).trans hle1,
        fun y hy => (h1.2.2.2.2 y hy).trans hle1,
        fun x hx i j => ⟨(h2.1 x hx i j).1.trans hle2, (h2.1 x hx i j).2.1.trans hle2,
          (h2.1 x hx i j).2.2.1.trans hle2, (h2.1 x hx i j).2.2.2.trans hle2⟩,
        fun u hu => ⟨(h2.2 u hu).1.trans hle2, fun l m =>
          ⟨((h2.2 u hu).2 l m).1.trans hle2, ((h2.2 u hu).2 l m).2.trans hle2⟩⟩⟩
  -- Conjunct (5) and (6)
  refine ⟨?_, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, ?_, ?_⟩
  · rintro ⟨p, ε⟩ hq
    exact hBlockC2 (ε * a.label p) (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
      (W.parallelTractor p ε) W.radius W.chartRadius W.velocityBound W.timeRadius
      (hFlowW p ε hq) (hTrW p ε hq)
  · rintro ⟨p, ε⟩ hq
    exact hE.2.2.2.2.2.2.2.1 (W.metric p ε) (W.frame p ε) (W.geodesic p ε) (hFlowW p ε hq)
  · rintro ⟨p, ε⟩ hq r' hr' hr'q
    exact hE.2.2.2.2.2.2.2.2 (ε * a.label p) (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
      (W.parallelTractor p ε) (hFlowW p ε hq) (hTrW p ε hq) r' hr' hr'q

end ProjectiveTwistorEinsteinGerms.Cards
