module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_original_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_iff_record
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_original_family_hit_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_canonical_conj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import ProjectiveTwistorEinsteinGerms.Analysis.NormalFamilyPowerSeriesSum
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Proof of `T_6_2_an9_original_family_v2` (Section 6.2, block AN9)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Filter Set
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open NormalizedQGroupedInput FullTensorHermitianNorm
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators NNReal ENNReal Topology

/-! ### Private normal-series helpers -/

private theorem ofam_vectorCauchyFDerivBound {E F : Type*}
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

private theorem ofam_orderedCauchyBound {E F : Type*}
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
    have hnorm := ofam_vectorCauchyFDerivBound hs hgd hgb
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

private def ofam_normalizedTaylor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

private theorem ofam_factorialEstimate (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rwa [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n.factorial : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h

private theorem ofam_normalizedTaylorBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M : ℝ) (hR₀ : 0 < R)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) (n : ℕ) :
    ‖ofam_normalizedTaylor f x n‖ * (R / Real.exp 1) ^ n ≤ M * Real.exp 1 := by
  let s : ℝ := R / ((n + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR₀.le))
  have hd : ‖iteratedFDeriv ℂ n f x‖ ≤ M * (s⁻¹) ^ n := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
      ofam_orderedCauchyBound hf x R M s hs hR hM n x ?_ v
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
    exact ofam_factorialEstimate n
  calc
    _ = (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * (R / Real.exp 1) ^ n := by
      rw [ofam_normalizedTaylor, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (n.factorial : ℝ)⁻¹ * (M * (s⁻¹) ^ n) * (R / Real.exp 1) ^ n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = M * ((n.factorial : ℝ)⁻¹ * (s⁻¹ * (R / Real.exp 1)) ^ n) := by rw [mul_pow]; ring
    _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hfactor hM₀

private theorem ofam_normalizedTaylorOnBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F} {x : E} (hx : x ∈ Ω)
    (hf : AnalyticOnNhd ℂ f Ω) (r : ℝ≥0) (hr : 0 < r)
    (hsub : Metric.ball x (r : ℝ) ⊆ Ω) (C : ℝ)
    (hc : ∀ n, ‖ofam_normalizedTaylor f x n‖ * (r : ℝ) ^ n ≤ C) :
    HasFPowerSeriesOnBall f (ofam_normalizedTaylor f x) x (r : ℝ≥0∞) := by
  let J := ofam_normalizedTaylor f x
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

private theorem ofam_summableGeometricProduct {ι : Type*} (b : ι → ℝ) (hb₀ : ∀ j, 0 ≤ b j)
    (hsum : Summable b) : Summable (fun u : ι × ℕ => b u.1 * ((1 : ℝ) / 2) ^ u.2) := by
  let product : ι × ℕ → ℝ := fun u => b u.1 * ((1 : ℝ) / 2) ^ u.2
  have hnonneg (u : ι × ℕ) : 0 ≤ product u := mul_nonneg (hb₀ u.1) (by positivity)
  refine (summable_prod_of_nonneg (f := product) hnonneg).2 ⟨?_, ?_⟩
  · intro j
    exact summable_geometric_two.mul_left (b j)
  · change Summable (fun j : ι => ∑' n : ℕ, b j * ((1 : ℝ) / 2) ^ n)
    simp_rw [tsum_mul_left]
    exact hsum.mul_right _

private theorem ofam_complexAnalyticOnTsum {E F : Type*}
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
  let J := fun j => ofam_normalizedTaylor (f j) x
  have hbound (j : ι) (n : ℕ) : ‖J j n‖ * (r : ℝ) ^ n ≤ b j * Real.exp 1 := by
    rw [hrReal]
    exact ofam_normalizedTaylorBound (hf j) x R (b j) hR₀ hR (fun y hy => hb j y (hR hy)) n
  have hseries (j : ι) : HasFPowerSeriesOnBall (f j) (J j) x (r : ℝ≥0∞) :=
    ofam_normalizedTaylorOnBall hx (hf j) r hr ((Metric.ball_subset_closedBall).trans
      ((Metric.closedBall_subset_closedBall hrR).trans hR)) _ (hbound j)
  let d := r / 2
  have hd : 0 < d := div_pos hr (by norm_num)
  have hdr : d ≤ r := div_le_self hr.le (by norm_num)
  have hdE : 0 < (d : ℝ≥0∞) := by exact_mod_cast hd
  have hdrE : (d : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hdr
  have hsum' : Summable (fun u : ι × ℕ => (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2) :=
    ofam_summableGeometricProduct (fun j => b j * Real.exp 1)
      (fun j => mul_nonneg (hb₀ j) (Real.exp_pos 1).le) (hsum.mul_right _)
  have hdReal : (d : ℝ) = (r : ℝ) * ((1 : ℝ) / 2) := by simp [d, div_eq_mul_inv]
  have hle (u : ι × ℕ) : ‖J u.1 u.2‖ * (d : ℝ) ^ u.2 ≤
      (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2 := by
    rw [hdReal, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound u.1 u.2) (by positivity)
  have hsumJ : Summable (fun u : ι × ℕ => ‖J u.1 u.2‖ * (d : ℝ) ^ u.2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum'
  exact NormalFamilyPowerSeriesSum.analyticAt_tsum f J x d hd
    (fun j => (hseries j).mono hdE hdrE) hsumJ

/-! ### Private packed contour family helpers -/

private abbrev ofam_ComponentData (j : ℕ) :=
  (((Fin (j + 4 + 1) × Fin (j + 1)) → ℂ) × ((Fin (j + 1) × Fin (j + 4 + 1)) → ℂ)) × ℂ

private def ofam_fiberFromComponents (j : ℕ) : ofam_ComponentData j →L[ℂ] Fiber j :=
  let liftP := (Spinor.mixedRecordLinearEquiv ℂ (j + 4) j).symm.toLinearMap
  let liftM := (Spinor.mixedRecordLinearEquiv ℂ j (j + 4)).symm.toLinearMap
  let both : (ofam_ComponentData j) →ₗ[ℂ] (Spinor.FreePlus ℂ j × Spinor.FreeMinus ℂ j) :=
    (liftP.prodMap liftM).comp (LinearMap.fst _ _ _)
  let label : (ofam_ComponentData j) →ₗ[ℂ] (ScalarIndex j → ℂ) :=
    LinearMap.pi (fun _ => LinearMap.snd _ _ _)
  ((fiberEquiv j).toLinearMap.comp (both.prod label)).toContinuousLinearMap

private def ofam_groupFamily {k : ℕ} (U : (Fin k → ℂ) → (j : ℕ) → Spinor.FreePlus ℂ j)
    (V : (Fin k → ℂ) → (j : ℕ) → Spinor.FreeMinus ℂ j) (Λ : (Fin k → ℂ) → ℂ)
    (p : Fin k → ℂ) : Family := fun j => ((U p j, V p j), fun _ => Λ p)

private theorem ofam_groupFamily_fiber_analytic (osgood : T_holo_osgood) {k : ℕ}
    {Ω : Set (Fin k → ℂ)}
    {U : (Fin k → ℂ) → (j : ℕ) → Spinor.FreePlus ℂ j}
    {V : (Fin k → ℂ) → (j : ℕ) → Spinor.FreeMinus ℂ j} {Λ : (Fin k → ℂ) → ℂ}
    (hU : IsResidueHoloPlusFamily k Ω U) (hV : IsResidueHoloMinusFamily k Ω V)
    (hΛ : DifferentiableOn ℂ Λ Ω) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p => fiberEquiv j (ofam_groupFamily U V Λ p j)) Ω := by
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
  have he : (fun p => ofam_fiberFromComponents j ((plus p, minus p), Λ p)) =
      fun p => fiberEquiv j (ofam_groupFamily U V Λ p j) := by
    funext p
    change fiberEquiv j (((Spinor.mixedRecordLinearEquiv ℂ (j + 4) j).symm (plus p),
      (Spinor.mixedRecordLinearEquiv ℂ j (j + 4)).symm (minus p)), fun _ => Λ p) = _
    simp [plus, minus, ofam_groupFamily]
  rw [← he]
  exact (ofam_fiberFromComponents j).comp_analyticOnNhd hc

private theorem ofam_contour_full_le (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (K : ℝ)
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

private theorem ofam_contour_grouped_le (j : ℕ) (X : GroupedInput j) (L : ℝ)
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

private theorem ofam_contour_plus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreePlus ℂ r) :
    fullNorm (r + 4) r U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormPlus r U) := by
  apply ofam_contour_full_le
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

private theorem ofam_contour_minus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreeMinus ℂ r) :
    fullNorm r (r + 4) U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormMinus r U) := by
  rw [show (r + 4) + r = r + (r + 4) by omega]
  apply ofam_contour_full_le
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

private theorem ofam_contour_weighted (R x C : ℝ) (hR : 0 < R) (hx : 0 < x)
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

private theorem ofam_groupedWeightMajorant (component : T_3_1_residue_component_ev_bounds)
    (R Rp Rm Cp Cm M : ℝ) (hR : 0 < R) (hRp : 0 < Rp) (hRm : 0 < Rm)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hRp' : 16 * R ≤ Rp) (hRm' : 16 * R ≤ Rm)
    (hR1 : R ≤ 1 / 16) (j : ℕ) (U : Spinor.FreePlus ℂ j) (V : Spinor.FreeMinus ℂ j) (Λ : ℂ)
    (hbp : residueEvNormPlus j U ≤ Cp * (j.factorial : ℝ) * (Rp ^ j)⁻¹)
    (hbm : residueEvNormMinus j V ≤ Cm * (j.factorial : ℝ) * (Rm ^ j)⁻¹) (hΛ : ‖Λ‖ ≤ M) :
    weight R j * groupedNorm j ((U, V), fun _ => Λ) ≤ (64 * Cp + 64 * Cm + M) * ((1 : ℝ) / 2) ^ j := by
  have hw := weight_nonneg R hR.le j
  have hg := ofam_contour_grouped_le j ((U, V), fun _ => Λ) ‖Λ‖
    (norm_nonneg _) (fun _ => le_rfl)
  have hfp := (ofam_contour_plus_full component j U).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbp (by positivity)) (by positivity))
  have hfm := (ofam_contour_minus_full component j V).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm (by positivity)) (by positivity))
  have a1 := ofam_contour_weighted R Rp Cp hR hRp hCp hRp' j _ hfp
  have a2 := ofam_contour_weighted R Rm Cm hR hRm hCm hRm' j _ hfm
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

private theorem ofam_packedHolomorphicLists (osgood : T_holo_osgood)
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
  let Y := ofam_groupFamily U V Λ
  let term := fun j p => lp.single 1 j (weightedFamily R (Y p) j)
  let X : (Fin k → ℂ) → Record R := fun p => ∑' j, term j p
  have hmajor (j : ℕ) (p : Fin k → ℂ) (hp' : p ∈ Ω) :
      weight R j * groupedNorm j (Y p j) ≤ b j :=
    ofam_groupedWeightMajorant component R Rp Rm Cp Cm M hR hRp hRm hCp.le hCm.le hRp' hRm' hR1
      j (U p j) (V p j) (Λ p) (hp p hp' j) (hm p hp' j) (hbΛ p hp')
  have hterm (j : ℕ) (p : Fin k → ℂ) (hp' : p ∈ Ω) : ‖term j p‖ ≤ b j := by
    dsimp [term]
    rw [lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)), norm_weightedFamily R hR.le]
    exact hmajor j p hp'
  have han : ∀ j, AnalyticOnNhd ℂ (term j) Ω := by
    intro j p hp'
    have hj := (ofam_groupFamily_fiber_analytic osgood hU hV hΛ j p hp').const_smul (c := (weight R j : ℂ))
    exact (lp.singleContinuousLinearMap ℂ Fiber 1 j).analyticAt _ |>.comp hj
  refine ⟨R, ∑' j, b j, hR, tsum_nonneg hb0, X,
    ofam_complexAnalyticOnTsum hU.1 term b hb0 hb han hterm, ?_, ?_⟩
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

private theorem ofam_packedBoundedOriginalContours (osgood : T_holo_osgood)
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
    ofam_packedHolomorphicLists osgood component hU hV M hM hΛ (fun p hp' => (hbΛ p hp').1)
  refine ⟨R, B, hR, hB, X, hX, hBX, fun p hp' => ⟨(hrecords p hp').1, fun j => ?_⟩⟩
  exact ((hrecords p hp').2 j).trans (Prod.ext ((hUp p hp').2 j).symm ((hVm p hp').2 j).symm)

private theorem ofam_packedIndividualOriginalContours (correspond : T_3_1_residue_correspondence)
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

private theorem ofam_packedOriginalContours (osgood : T_holo_osgood)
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
    obtain ⟨R, hR, X, hΛ, hX⟩ := ofam_packedIndividualOriginalContours correspond inv pack
      (a.input q) (ha.2.2.2.2.1 q hqBase) (a.label q)
    refine ⟨R, ‖X‖, hR, norm_nonneg _, fun _ => X, fun _ _ => analyticAt_const,
      fun _ _ => le_rfl, ?_⟩
    intro p _
    rw [Subsingleton.elim p q]
    exact ⟨hΛ, hX⟩
  · exact ofam_packedBoundedOriginalContours osgood contours component a ha hb

/-! ### Private hit-flow, ray, and tractor helpers -/

private theorem ofam_hitFlowOnFrameBall (estimate : T_4_2_hit_estimates)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R T : ℝ} (hD : IsHitFlowData g F γ ρ R 5 T) :
    IsHitFlowData g F γ R (R / 20) 5 (3 * (R / 20)) := by
  have hE := (estimate g F γ ρ R 5 T hD).2.1
  obtain ⟨hR, hRT, hRρ, hK, hball, hFr, hflow, hKDir, _, hγan, hId, hvel, hInj⟩ := hD
  have hr : 0 < R / 20 := by positivity
  have hrR : R / 20 < R := by linarith
  have htime : 3 * (R / 20) ≤ T := by linarith
  have hsub : flowDom (R / 20) 5 (3 * (R / 20)) ⊆ flowDom R 5 T := fun p hp =>
    ⟨hp.1.trans hrR, hp.2.1, hp.2.2.trans_le htime⟩
  refine ⟨hr, le_rfl, hrR, hK, (fun y hy => hball y (hy.trans hRρ)),
    ⟨hFr.1, fun y hy => hFr.2 y (Metric.ball_subset_ball hrR.le hy)⟩, ?_,
    (fun c y z hy hz₁ hz₂ => hKDir c y z (hy.trans hrR) hz₁ hz₂), ?_, hγan.mono hsub,
    (fun y hy i j => hId y (hy.trans hrR) i j),
    (fun x k t hx hk ht => hvel x k t (hx.trans hrR) hk (ht.trans_le htime)),
    fun p x k hx hk hc t t' ht ht' heq =>
      hInj p x k (hx.trans hrR) hk hc t t' (ht.trans_le htime) (ht'.trans_le htime) heq⟩
  · refine ⟨hflow.1.mono hsub, ?_⟩
    intro x k hx hk
    obtain ⟨h0, hv0, hODE⟩ := hflow.2 x k (hx.trans hrR) hk
    exact ⟨h0, hv0, fun t ht => hODE t (ht.trans_le htime)⟩
  · intro x k t hx hk ht
    have herr := hE x k t (hx.trans hrR) hk (ht.trans_le htime)
    have hdecomp : γ x k t = (γ x k t - x - t • k) + x + t • k := by abel
    calc
      ‖γ x k t‖ ≤ ‖γ x k t - x - t • k‖ + ‖x‖ + ‖t • k‖ := by
        exact (congrArg norm hdecomp).le.trans
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      _ ≤ ‖t‖ / 100 + ‖x‖ + ‖t‖ * 5 := by
        rw [norm_smul]
        exact add_le_add (add_le_add herr le_rfl) (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _))
      _ < R := by linarith

private theorem ofam_transitionFromHitFlow (unique : T_4_2_hit_unique)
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

private theorem ofam_originalRayFromHitFlow (unique : T_4_2_hit_unique)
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
  have hφ : IsHitTransition F γ T R e φ := ofam_transitionFromHitFlow unique e hD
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

private theorem ofam_tractorVectorDifferentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {σ ρ : E → ℂ} {μ : E → Point} {x : E} (hσ : DifferentiableAt ℂ σ x)
    (hμ : ∀ m, DifferentiableAt ℂ (fun y => μ y m) x) (hρ : DifferentiableAt ℂ ρ x)
    (l : Fin 6) : DifferentiableAt ℂ (fun y => trVec (σ y) (μ y) (ρ y) l) x := by
  by_cases h0 : l = 0
  · simpa only [trVec, ite_eq_left h0] using hσ
  · by_cases h5 : l = 5
    · simpa only [trVec, ite_eq_right h0, ite_eq_left h5] using hρ
    · simpa only [trVec, ite_eq_right h0, ite_eq_right h5] using hμ (trUnIdx l)

private abbrev ofam_TractorParameter (Q : Type) := (Q × (Point × Point)) × ℂ

private theorem ofam_jointInitializedTractorTransport (linear : T_4_2_tractor_linear)
    (solve : T_holo_linear_ode_star) (osgood : T_holo_osgood)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {Ω : Set Q} (hΩ : IsOpen Ω) {Λ : Q → ℂ} (hΛ : AnalyticOnNhd ℂ Λ Ω)
    {G F : Q × Point → Matrix Index Index ℂ} {γ : Q × (Point × Point × ℂ) → Point}
    {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ))
    (hγ : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T))
    (hD : ∀ q ∈ Ω, IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
      (fun x k t => γ (q, x, k, t)) ρ R K T) :
    ∃ A : Q × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ l m, AnalyticOnNhd ℂ (fun p => A p l m) (Ω ×ˢ flowDom R K T)) ∧
      ∀ q ∈ Ω, IsTractorTransportOn (Λ q) (fun x => G (q, x)) R K T
        (fun x k t => γ (q, x, k, t)) (fun x k t => A (q, x, k, t)) := by
  obtain ⟨-, -, -, -, expand, -⟩ := linear
  let W : Set (ofam_TractorParameter Q) := {p | p.1.1 ∈ Ω ∧ ‖p.1.2.1‖ < R ∧ ‖p.1.2.2‖ < K ∧ ‖p.2‖ < T}
  have hW : IsOpen W :=
    (hΩ.preimage (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
        continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
          continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  have hstar : ∀ p ∈ W, ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1, (s : ℂ) * p.2) ∈ W := by
    intro p hp s hs
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    show ‖(s : ℂ) * p.2‖ < T
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc
      s * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < T := by rw [one_mul]; exact hp.2.2.2
  let Γ : ofam_TractorParameter Q → Point := fun p => γ (p.1.1, p.1.2.1, p.1.2.2, p.2)
  have hΓ : AnalyticOnNhd ℂ Γ W := by
    intro p hp
    have hsource : AnalyticAt ℂ (fun w : ofam_TractorParameter Q => (w.1.1, w.1.2.1, w.1.2.2, w.2)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
          ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))
    exact (hγ _ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩).comp hsource
  let V : ofam_TractorParameter Q → Point := fun p => deriv (fun t => γ (p.1.1, p.1.2.1, p.1.2.2, t)) p.2
  have hV (p : ofam_TractorParameter Q) (hp : p ∈ W) : V p = fderiv ℂ Γ p (0, 1) := by
    let L : ℂ →L[ℂ] ofam_TractorParameter Q := ContinuousLinearMap.inr ℂ _ _
    have hline : HasDerivAt (fun t : ℂ => (p.1, t)) ((0 : Q × (Point × Point)), (1 : ℂ)) p.2 := by
      have h := ((L.hasFDerivAt (x := p.2)).const_add (p.1, (0 : ℂ))).hasDerivAt
      simpa [L, ContinuousLinearMap.inr_apply] using h
    exact ((hΓ p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline rfl).deriv
  have hVd (p : ofam_TractorParameter Q) (hp : p ∈ W) : DifferentiableAt ℂ V p := by
    have h : DifferentiableAt ℂ (fun p => fderiv ℂ Γ p (0, 1)) p :=
      ((hΓ.fderiv p hp).differentiableAt).clm_apply (differentiableAt_const _)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hp] with y hy
    exact hV y hy
  have hdata (p : ofam_TractorParameter Q) (hp : p ∈ W) :
      (p.1.1, Γ p) ∈ Ω ×ˢ Metric.ball (0 : Point) ρ ∧ (G (p.1.1, Γ p)).det ≠ 0 := by
    obtain ⟨-, -, -, -, hball, -, -, -, hcontained, -⟩ := hD p.1.1 hp.1
    have hr := hcontained _ _ _ hp.2.1 hp.2.2.1 hp.2.2.2
    exact ⟨⟨hp.1, mem_ball_zero_iff.mpr hr⟩, (hball _ hr).2.2⟩
  have hx (p : ofam_TractorParameter Q) (hp : p ∈ W) :
      AnalyticAt ℂ (fun y : ofam_TractorParameter Q => (y.1.1, Γ y)) p :=
    (analyticAt_fst.comp analyticAt_fst).prod (hΓ p hp)
  have hmetric (p : ofam_TractorParameter Q) (hp : p ∈ W) (a b : Index) :
      DifferentiableAt ℂ (fun y => G (y.1.1, Γ y) a b) p :=
    (AnalyticAt.comp (f := fun y : ofam_TractorParameter Q => (y.1.1, Γ y))
      (hG a b _ (hdata p hp).1) (hx p hp)).differentiableAt
  have hconn (p : ofam_TractorParameter Q) (hp : p ∈ W) (a b m : Index) :
      DifferentiableAt ℂ (fun y => connection (fun x => G (y.1.1, x))
        (ordinaryMetricInverse (fun x => G (y.1.1, x))) (Γ y) a b m) p := by
    have h := GenericAnalyticGeodesic.analyticAt_connection_joint (fun q x => G (q, x))
      (fun i j => hG i j _ (hdata p hp).1) (hdata p hp).2 a b m
    exact (AnalyticAt.comp (f := fun y : ofam_TractorParameter Q => (y.1.1, Γ y)) h (hx p hp)).differentiableAt
  let coeff : ofam_TractorParameter Q → Matrix (Fin 6) (Fin 6) ℂ := fun p =>
    Matrix.of fun l m => trConn (Λ p.1.1) (fun x => G (p.1.1, x)) (Γ p) (V p) (Pi.single m 1) l
  have hcoef (l m : Fin 6) : DifferentiableOn ℂ (fun p => coeff p l m) W := by
    intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have hspeed (i : Index) : DifferentiableAt ℂ (fun y => V y i) p :=
      (differentiableAt_pi.mp (hVd p hp)) i
    let u : Fin 6 → ℂ := Pi.single m 1
    have hpair : DifferentiableAt ℂ (fun y => metricPair (G (y.1.1, Γ y)) (V y) (trMu u)) p := by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      exact DifferentiableAt.fun_sum fun a _ => (hspeed a).mul
        (DifferentiableAt.fun_sum fun b _ => (hmetric p hp a b).mul_const _)
    have hproj : AnalyticAt ℂ (fun y : ofam_TractorParameter Q => y.1.1) p := analyticAt_fst.comp analyticAt_fst
    have hlabel : AnalyticAt ℂ (fun y : ofam_TractorParameter Q => Λ y.1.1) p :=
      AnalyticAt.comp (f := fun y : ofam_TractorParameter Q => y.1.1) (hΛ p.1.1 hp.1) hproj
    have hl : DifferentiableAt ℂ (fun y : ofam_TractorParameter Q => Λ y.1.1 / 6) p :=
      (hlabel.div_const (c := (6 : ℂ))).differentiableAt
    have hmid (i : Index) : DifferentiableAt ℂ (fun y =>
        (christoffelAction (fun x => G (y.1.1, x)) (Γ y) (V y) (trMu u) +
          ((Λ y.1.1 / 6) * u 0 + u 5) • V y) i) p := by
      simp only [christoffelAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hconn p hp a b i).mul (hspeed a)).mul_const _).add
          (((hl.mul_const (u 0)).add_const (u 5)).mul (hspeed i))
    exact ofam_tractorVectorDifferentiable hpair.fun_neg hmid (hl.fun_neg.mul hpair) l
  obtain ⟨A, hA, hInit, hODE⟩ := solve (Q × (Point × Point)) W coeff hW hstar hcoef
  let extract : Q × (Point × Point × ℂ) → ofam_TractorParameter Q :=
    fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  have hExtract (p : Q × (Point × Point × ℂ)) : AnalyticAt ℂ extract p :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))).prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  have hOut (l m : Fin 6) : AnalyticOnNhd ℂ (fun p => A (extract p) l m) (Ω ×ˢ flowDom R K T) := by
    intro p hp
    exact (osgood _ W (fun p => A p l m) hW (hA l m) _ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩).comp
      (hExtract p)
  refine ⟨A ∘ extract, hOut, ?_⟩
  intro q hq
  refine ⟨fun l m p hp => ?_, fun x k hx hk => ⟨?_, ?_⟩⟩
  · exact ((hOut l m (q, p) ⟨hq, hp⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  · have hmem : (((q, x, k), (0 : ℂ)) : ofam_TractorParameter Q) ∈ W :=
      ⟨hq, hx, hk, by rw [norm_zero]; exact hT⟩
    exact hInit _ hmem
  · intro t ht u
    have hmem : (((q, x, k), t) : ofam_TractorParameter Q) ∈ W := ⟨hq, hx, hk, ht⟩
    have h := hODE _ hmem u
    refine h.congr_deriv ?_
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext l
    rw [expand]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, coeff, Γ, V, extract, Function.comp_apply]

private theorem ofam_generationLabelAnalytic (osgood : T_holo_osgood) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a) : AnalyticOnNhd ℂ a.label a.base := by
  rcases ha.2.2.2.2.2 with hk | ⟨_, _, _, _, _, _, hLabel, _, _⟩
  · subst k
    have hconstant : a.label = fun _ => a.label 0 :=
      funext (fun p => congrArg a.label (Subsingleton.elim p 0))
    rw [hconstant]
    exact fun _ _ => analyticAt_const
  · exact osgood _ a.base a.label ha.1 hLabel

private theorem ofam_normalMetricGerm {Λ : ℂ} {g : MetricField} {R : ℝ}
    (h : IsMarkedNormalEinsteinOn Λ g R) : IsMarkedEinsteinGerm Λ g := by
  obtain ⟨hR, h0, hball⟩ := h
  have hn : Metric.ball (0 : Point) R ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hR
  refine ⟨(hball 0 (Metric.mem_ball_self hR)).1, ?_, h0, ?_⟩
  · filter_upwards [hn] with y hy using (hball y hy).2.2.1
  · filter_upwards [hn] with y hy using (hball y hy).2.2.2.1

private theorem ofam_originalAmplitudeCartanGenerationWitness (osgood : T_holo_osgood)
    (contours : T_3_1_residue_contour_family_radius) (components : T_3_1_residue_component_ev_bounds)
    (correspond : T_3_1_residue_correspondence) (invariant : T_3_1_residue_contour_rep_independent)
    (pack : T_4_1_factorial_iff_record) (hitFamily : T_4_2_original_family_hit_flow)
    (estimate : T_4_2_hit_estimates) (tractorLinear : T_4_2_tractor_linear)
    (tractorODE : T_holo_linear_ode_star) (unique : T_4_2_hit_unique) (sky : T_4_2_sky_canonical_conj)
    (contact : T_4_2_hilbert_contact_core) (bundle : T_4_2_tractor_bundle_core)
    (incidence : T_4_2_sky_incidence_core) (normal : T_4_2_tractor_normal_core)
    (frame : T_4_2_ray_frame_core) (twist : T_4_2_ray_twist_section) (rulings : T_4_2_ray_rulings)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (ha : IsGenerationInput a)
    (Tb Tin : ℝ) (hTb : 1 < Tb) (hTin : Tb < Tin) :
    ∃ W : CartanGenerationWitness k, W.Tb = Tb ∧ W.Tin = Tin ∧ IsCartanGenerationWitness P a W ∧
      (∀ t : ℝ, 1 < t → t < Tin → IsCartanGenerationWitness P a {W with Tb := t}) ∧
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) ∧
      ∀ l m, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.parallelTractor q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 l m)
        ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) := by
  have hTin₀ : 0 < Tin := by linarith
  obtain ⟨r₀, M, hr₀, hM, X, hX, hbound, hread⟩ :=
    ofam_packedOriginalContours osgood contours components correspond invariant pack a ha
  let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  have hΩ : IsOpen Ω := ha.1.prod Metric.isOpen_ball
  let Z := fun q : GenerationParam k × ℂ => q.2 • X q.1
  have hZ : AnalyticOnNhd ℂ Z Ω := fun q hq =>
    analyticAt_snd.smul ((hX q.1 hq.1).comp analyticAt_fst)
  have hB : ∀ q ∈ Ω, ‖Z q‖ ≤ Tin * M := by
    intro q hq
    change ‖q.2 • X q.1‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (mem_ball_zero_iff.mp hq.2).le (hbound q.1 hq.1) (norm_nonneg _) hTin₀.le
  let Λ := fun q : GenerationParam k × ℂ => q.2 * a.label q.1
  have hΛ : AnalyticOnNhd ℂ Λ Ω := fun q hq =>
    analyticAt_snd.mul (AnalyticAt.comp (f := Prod.fst) (x := q)
      (ofam_generationLabelAnalytic osgood a ha q.1 hq.1) analyticAt_fst)
  have hScalar (q : GenerationParam k × ℂ) (hq : q ∈ Ω) :
      scalarField (toFamily r₀ (Z q)) = Λ q := by
    change scalarField (toFamily r₀ (q.2 • X q.1)) = _
    rw [toFamily_smul]
    change q.2 * scalarField (toFamily r₀ (X q.1)) = _
    rw [(hread q.1 hq.1).1]
  have hFree (q : GenerationParam k × ℂ) (hq : q ∈ Ω) (j : ℕ) :
      freeFields (toFamily r₀ (Z q)) j =
        q.2 • (generationPlus (a.input q.1) j, generationMinus (a.input q.1) j) := by
    change freeFields (toFamily r₀ (q.2 • X q.1)) j = _
    rw [toFamily_smul]
    change q.2 • freeFields (toFamily r₀ (X q.1)) j = _
    rw [(hread q.1 hq.1).2 j]
  obtain ⟨ρ₀, R, T, hρ₀, hR, hRρ, hRT, produce⟩ :=
    hitFamily r₀ (Tin * M) hr₀ (mul_nonneg hTin₀.le hM)
  obtain ⟨G, F, γ, hG, hF, hγ, hData⟩ := produce _ Ω Z hZ hB
  let r := R / 20
  let time := 3 * r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have htime : 0 < time := by dsimp [time]; positivity
  have htimeT : time ≤ T := by dsimp [time, r]; linarith
  have hGR (i j : Index) : AnalyticOnNhd ℂ (fun p => G p i j) (Ω ×ˢ Metric.ball (0 : Point) R) :=
    (hG i j).mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hRρ.le hp.2⟩)
  have hγr : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom r 5 time) :=
    hγ.mono (fun _ hp => ⟨hp.1, hp.2.1.trans hrR, hp.2.2.1, hp.2.2.2.trans_le htimeT⟩)
  have hFlow : ∀ q ∈ Ω, IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
      (fun x k t => γ (q, x, k, t)) R r 5 time :=
    fun q hq => ofam_hitFlowOnFrameBall estimate (hData q hq).2.1
  obtain ⟨A, hAan, hA⟩ := ofam_jointInitializedTractorTransport tractorLinear tractorODE osgood
    hΩ hΛ (F := F) htime hGR hγr hFlow
  let W : CartanGenerationWitness k :=
    { Tb := Tb
      Tin := Tin
      radius := R
      chartRadius := r
      velocityBound := 5
      timeRadius := time
      metric := fun p ε x => G ((p, ε), x)
      frame := fun p ε x => F ((p, ε), x)
      geodesic := fun p ε x k t => γ ((p, ε), x, k, t)
      parallelTractor := fun p ε x k t => A ((p, ε), x, k, t)
      ray := fun p ε => generationRayTupleWithFrame P (ε * a.label p)
        (fun x => G ((p, ε), x)) (fun x => F ((p, ε), x))
        (fun x k t => γ ((p, ε), x, k, t)) (fun x k t => A ((p, ε), x, k, t)) r time }
  let rebracket : GenerationParam k × ℂ × Point → (GenerationParam k × ℂ) × Point :=
    fun v => ((v.1, v.2.1), v.2.2)
  have hrebracket (v : GenerationParam k × ℂ × Point) : AnalyticAt ℂ rebracket v :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  have extended (b : ℝ) (hb : 1 < b) (hbTin : b < Tin) :
      IsCartanGenerationWitness P a {W with Tb := b} := by
    refine ⟨hb, hbTin, hR, ?_, ?_, ?_⟩
    · exact fun i j v hv => (hGR i j (rebracket v) ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩).comp (hrebracket v)
    · exact fun i j v hv => (hF i j (rebracket v) ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩).comp (hrebracket v)
    · intro p hp ε hε
      have hq : (p, ε) ∈ Ω := ⟨hp, Metric.closedBall_subset_ball hbTin hε⟩
      have h := hData (p, ε) hq
      rw [hScalar (p, ε) hq] at h
      obtain ⟨hMetric, hOld, hRecords⟩ := h
      have hMetricR : IsMarkedNormalEinsteinOn (Λ (p, ε)) (fun x => G ((p, ε), x)) R :=
        ⟨hR, hMetric.2.1, fun x hx => hMetric.2.2 x (Metric.ball_subset_ball hRρ.le hx)⟩
      have hGerm := ofam_normalMetricGerm hMetricR
      obtain ⟨_, _, _, _, _, hRadial, -⟩ := hOld
      have hf := hFlow (p, ε) hq
      have htr := hA (p, ε) hq
      obtain ⟨htrans, hcan, hObj, hRecover⟩ :=
        ofam_originalRayFromHitFlow unique sky contact bundle incidence normal frame twist rulings P hGerm hf htr
      refine ⟨hGerm, hMetricR, hRadial, hf, htr, htrans, rfl, hcan, hObj, hRecover, ?_, ?_⟩
      · funext j
        simpa only [hFree (p, ε) hq j, Prod.smul_fst] using (hRecords j).1
      · funext j
        simpa only [hFree (p, ε) hq j, Prod.smul_snd] using (hRecords j).2
  exact ⟨W, rfl, rfl, extended Tb hTb hTin, extended, hγr, hAan⟩

theorem S_6_2_an9_original_family_v2_v1
    (osgood : T_holo_osgood)
    (contours : T_3_1_residue_contour_family_radius)
    (components : T_3_1_residue_component_ev_bounds)
    (correspond : T_3_1_residue_correspondence)
    (invariant : T_3_1_residue_contour_rep_independent)
    (pack : T_4_1_factorial_iff_record)
    (hitFamily : T_4_2_original_family_hit_flow)
    (estimate : T_4_2_hit_estimates)
    (tractorLinear : T_4_2_tractor_linear)
    (tractorODE : T_holo_linear_ode_star)
    (unique : T_4_2_hit_unique)
    (sky : T_4_2_sky_canonical_conj)
    (contact : T_4_2_hilbert_contact_core)
    (bundle : T_4_2_tractor_bundle_core)
    (incidence : T_4_2_sky_incidence_core)
    (normal : T_4_2_tractor_normal_core)
    (frame : T_4_2_ray_frame_core)
    (twist : T_4_2_ray_twist_section)
    (rulings : T_4_2_ray_rulings) :
    T_6_2_an9_original_family_v2 :=
  ⟨fun P _ a ha => Classical.choose (ofam_originalAmplitudeCartanGenerationWitness osgood contours
      components correspond invariant pack hitFamily estimate tractorLinear tractorODE unique sky
      contact bundle incidence normal frame twist rulings P a ha 2 3 one_lt_two (by norm_num)),
    fun P _ a ha => Classical.choose_spec (ofam_originalAmplitudeCartanGenerationWitness osgood
      contours components correspond invariant pack hitFamily estimate tractorLinear tractorODE
      unique sky contact bundle incidence normal frame twist rulings P a ha 2 3 one_lt_two
      (by norm_num))⟩

end ProjectiveTwistorEinsteinGerms.Cards
