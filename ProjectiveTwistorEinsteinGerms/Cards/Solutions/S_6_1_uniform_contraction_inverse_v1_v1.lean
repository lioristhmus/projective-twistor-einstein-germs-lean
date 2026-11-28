module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_contraction_inverse_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### Private Cauchy & analytic-tsum helpers -/

private theorem uci_vectorCauchyFDerivBound {E F : Type*}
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

private theorem uci_orderedCauchyBound {E F : Type*}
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
    have hnorm := uci_vectorCauchyFDerivBound hs hgd hgb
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

private def uci_normalizedTaylor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

private theorem uci_factorialEstimate (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rwa [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n.factorial : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h

private theorem uci_normalizedTaylorBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M : ℝ) (hR₀ : 0 < R)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) (n : ℕ) :
    ‖uci_normalizedTaylor f x n‖ * (R / Real.exp 1) ^ n ≤ M * Real.exp 1 := by
  let s : ℝ := R / ((n + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR₀.le))
  have hd : ‖iteratedFDeriv ℂ n f x‖ ≤ M * (s⁻¹) ^ n := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
      uci_orderedCauchyBound hf x R M s hs hR hM n x ?_ v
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
    exact uci_factorialEstimate n
  calc
    _ = (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * (R / Real.exp 1) ^ n := by
      rw [uci_normalizedTaylor, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (n.factorial : ℝ)⁻¹ * (M * (s⁻¹) ^ n) * (R / Real.exp 1) ^ n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = M * ((n.factorial : ℝ)⁻¹ * (s⁻¹ * (R / Real.exp 1)) ^ n) := by rw [mul_pow]; ring
    _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hfactor hM₀

private theorem uci_normalizedTaylorOnBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F} {x : E} (hx : x ∈ Ω)
    (hf : AnalyticOnNhd ℂ f Ω) (r : ℝ≥0) (hr : 0 < r)
    (hsub : Metric.ball x (r : ℝ) ⊆ Ω) (C : ℝ)
    (hc : ∀ n, ‖uci_normalizedTaylor f x n‖ * (r : ℝ) ^ n ≤ C) :
    HasFPowerSeriesOnBall f (uci_normalizedTaylor f x) x (r : ℝ≥0∞) := by
  let J := uci_normalizedTaylor f x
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

private theorem uci_summableGeometricProduct {ι : Type*} (b : ι → ℝ) (hb₀ : ∀ j, 0 ≤ b j)
    (hsum : Summable b) : Summable (fun u : ι × ℕ => b u.1 * ((1 : ℝ) / 2) ^ u.2) := by
  let product : ι × ℕ → ℝ := fun u => b u.1 * ((1 : ℝ) / 2) ^ u.2
  have hnonneg (u : ι × ℕ) : 0 ≤ product u := mul_nonneg (hb₀ u.1) (by positivity)
  refine (summable_prod_of_nonneg (f := product) hnonneg).2 ⟨?_, ?_⟩
  · intro j
    exact summable_geometric_two.mul_left (b j)
  · change Summable (fun j : ι => ∑' n : ℕ, b j * ((1 : ℝ) / 2) ^ n)
    simp_rw [tsum_mul_left]
    exact hsum.mul_right _

private def uci_evaluate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) (y : E) :
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) →L[ℂ] F :=
  ({ toFun := fun P => P (fun _ => y)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) →ₗ[ℂ] F).mkContinuous (‖y‖ ^ n)
    (fun P => by simpa [mul_comm] using P.le_opNorm (fun _ : Fin n => y))

private theorem uci_diagonal_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ)
    (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) (y : E) (d : ℝ≥0) (hy : ‖y‖ ≤ (d : ℝ)) :
    ‖P (fun _ => y)‖ ≤ ‖P‖ * (d : ℝ) ^ n := by
  calc ‖P (fun _ => y)‖ ≤ ‖P‖ * ‖y‖ ^ n := by simpa using P.le_opNorm (fun _ : Fin n => y)
    _ ≤ ‖P‖ * (d : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy n) (norm_nonneg P)

private theorem uci_analyticAt_tsum {I E F : Type*}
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
      Summable.of_norm_bounded hJ (fun u => uci_diagonal_norm_le u.2 (J u.1 u.2) y d hyn)
    have heval (n : ℕ) : S n (fun _ => y) = ∑' i, J i n (fun _ => y) :=
      (uci_evaluate n y).map_tsum (hcoeffNorm n).of_norm
    have hcomm : (∑' n, ∑' i, J i n (fun _ => y)) = ∑' i, ∑' n, J i n (fun _ => y) :=
      Summable.tsum_comm (f := fun i n => J i n (fun _ => y)) hdiag
    have heq : (∑' n, S n (fun _ => y)) = ∑' i, f i (x + y) :=
      (tsum_congr heval).trans (hcomm.trans (tsum_congr fun i => ((hf i).hasSum hy).tsum_eq))
    have hs : Summable (fun n => S n (fun _ => y)) :=
      Summable.of_norm_bounded hnorm (fun n => uci_diagonal_norm_le n (S n) y d hyn)
    rw [← heq]
    exact hs.hasSum
  exact hSeries.analyticAt

private theorem uci_complexAnalyticOnTsum {E F : Type*}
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
  let J := fun j => uci_normalizedTaylor (f j) x
  have hbound (j : ι) (n : ℕ) : ‖J j n‖ * (r : ℝ) ^ n ≤ b j * Real.exp 1 := by
    rw [hrReal]
    exact uci_normalizedTaylorBound (hf j) x R (b j) hR₀ hR (fun y hy => hb j y (hR hy)) n
  have hseries (j : ι) : HasFPowerSeriesOnBall (f j) (J j) x (r : ℝ≥0∞) :=
    uci_normalizedTaylorOnBall hx (hf j) r hr ((Metric.ball_subset_closedBall).trans
      ((Metric.closedBall_subset_closedBall hrR).trans hR)) _ (hbound j)
  let d := r / 2
  have hd : 0 < d := div_pos hr (by norm_num)
  have hdr : d ≤ r := div_le_self hr.le (by norm_num)
  have hdE : 0 < (d : ℝ≥0∞) := by exact_mod_cast hd
  have hdrE : (d : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hdr
  have hsum' : Summable (fun u : ι × ℕ => (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2) :=
    uci_summableGeometricProduct (fun j => b j * Real.exp 1)
      (fun j => mul_nonneg (hb₀ j) (Real.exp_pos 1).le) (hsum.mul_right _)
  have hdReal : (d : ℝ) = (r : ℝ) * ((1 : ℝ) / 2) := by simp [d, div_eq_mul_inv]
  have hle (u : ι × ℕ) : ‖J u.1 u.2‖ * (d : ℝ) ^ u.2 ≤
      (b u.1 * Real.exp 1) * ((1 : ℝ) / 2) ^ u.2 := by
    rw [hdReal, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound u.1 u.2) (by positivity)
  have hsumJ : Summable (fun u : ι × ℕ => ‖J u.1 u.2‖ * (d : ℝ) ^ u.2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum'
  exact uci_analyticAt_tsum f J x d hd (fun j => (hseries j).mono hdE hdrE) hsumJ

/-! ### Part 1 and Part 2 proofs -/

private theorem uci_segment_lip {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {s : Set X} {f : X → Y} {C : ℝ}
    (hs : Convex ℝ s) (_hC : 0 ≤ C)
    (hf : ∀ x ∈ s, DifferentiableAt ℂ f x)
    (hb : ∀ x ∈ s, ‖fderiv ℂ f x‖ ≤ C)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  let g : ℝ → Y := fun t => f (x + (t : ℂ) • (y - x))
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + (t : ℂ) • (y - x) ∈ s := by
    have hconv := hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
    have heq : (1 - t) • x + t • y = x + (t : ℂ) • (y - x) := by
      rw [Complex.coe_smul, sub_smul, one_smul, smul_sub]
      abel
    rwa [← heq]
  have hpath (t : ℝ) : HasDerivAt (fun u : ℝ => x + (u : ℂ) • (y - x)) (y - x) t := by
    have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simp only [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp only [id]; rw [Complex.coe_smul])
  have hg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (fderiv ℂ f (x + (t : ℂ) • (y - x)) (y - x)) (Set.Icc (0 : ℝ) 1) t := by
    have hd := ((hf _ (hseg t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hpath t)
    exact hd.hasDerivWithinAt
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℂ f (x + (t : ℂ) • (y - x)) (y - x)‖ ≤ C * ‖y - x‖ :=
    ((fderiv ℂ f _).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hb _ (hseg t ht)) (norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hg t ht) hnorm (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = f x := by simp [g]
  have hg1 : g 1 = f y := by simp [g]
  rw [hg1, hg0] at hmvt
  simpa only [sub_zero, norm_one, mul_one] using hmvt

private theorem uci_part1
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (r B : ℝ) (φ : X → X)
    (hr : 0 < r)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : X) r))
    (hB : ∀ y ∈ Metric.ball (0 : X) r, ‖φ y‖ ≤ B)
    (h0 : fderiv ℂ φ 0 = 0)
    (x : X) (hx : x ∈ Metric.ball (0 : X) (min (r / 4) (r ^ 2 / (64 * (max B 0 + 1))))) :
    ‖fderiv ℂ φ x‖ ≤ 1 / 2 := by
  let B' : ℝ := max B 0
  have hB'0 : 0 ≤ B' := le_max_right B 0
  have hB' : ∀ y ∈ Metric.ball (0 : X) r, ‖φ y‖ ≤ B' := fun y hy =>
    (hB y hy).trans (le_max_left B 0)
  have hD1 : ∀ z ∈ Metric.closedBall (0 : X) (r / 2), ‖fderiv ℂ φ z‖ ≤ 4 * B' / r := by
    intro z hz
    have hsub : Metric.closedBall z (r / 4) ⊆ Metric.ball (0 : X) r := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖w - z‖ ≤ r / 4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖z‖ ≤ r / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      have h3 := norm_add_le (w - z) z
      rw [sub_add_cancel] at h3
      linarith
    have hdiff : DifferentiableOn ℂ φ (Metric.closedBall z (r / 4)) := fun w hw =>
      (hφ w (hsub hw)).differentiableAt.differentiableWithinAt
    have hb := uci_vectorCauchyFDerivBound (by positivity : (0 : ℝ) < r / 4) hdiff
      (fun w hw => hB' w (hsub hw))
    have heq : B' / (r / 4) = 4 * B' / r := by ring
    rwa [heq] at hb
  have hD2 : ∀ y ∈ Metric.closedBall (0 : X) (r / 4),
      ‖fderiv ℂ (fderiv ℂ φ) y‖ ≤ 16 * B' / r ^ 2 := by
    intro y hy
    have hsub : Metric.closedBall y (r / 4) ⊆ Metric.closedBall (0 : X) (r / 2) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖z - y‖ ≤ r / 4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖y‖ ≤ r / 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      have h3 := norm_add_le (z - y) y
      rw [sub_add_cancel] at h3
      linarith
    have hdiff : DifferentiableOn ℂ (fderiv ℂ φ) (Metric.closedBall y (r / 4)) := fun z hz =>
      ((hφ.fderiv z (Metric.closedBall_subset_ball (by linarith) (hsub hz))).differentiableAt).differentiableWithinAt
    have hb := uci_vectorCauchyFDerivBound (by positivity : (0 : ℝ) < r / 4) hdiff
      (fun z hz => hD1 z (hsub hz))
    have heq : 4 * B' / r / (r / 4) = 16 * B' / r ^ 2 := by field_simp; ring
    rwa [heq] at hb
  have hxNorm : ‖x‖ < min (r / 4) (r ^ 2 / (64 * (B' + 1))) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : x ∈ Metric.closedBall (0 : X) (r / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hxNorm.trans_le (min_le_left _ _)).le
  have hx2 : ‖x‖ < r ^ 2 / (64 * (B' + 1)) := hxNorm.trans_le (min_le_right _ _)
  have hmvt := uci_segment_lip (convex_closedBall (0 : X) (r / 4)) (by positivity : 0 ≤ 16 * B' / r ^ 2)
    (fun y hy => (hφ.fderiv y (Metric.closedBall_subset_ball (by linarith) hy)).differentiableAt)
    hD2 (Metric.mem_closedBall_self (by positivity)) hx1
  rw [h0, sub_zero, sub_zero] at hmvt
  have h64 : 0 < 64 * (B' + 1) := by positivity
  have hprod : ‖x‖ * (64 * (B' + 1)) < r ^ 2 := (lt_div_iff₀ h64).mp hx2
  have hstep : (16 * B' / r ^ 2) * ‖x‖ ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < r ^ 2)]
    nlinarith [norm_nonneg x]
  linarith

private theorem uci_part2
    (Q X : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (U : Set Q) (r : ℝ) (F : Q × X → X)
    (hU : IsOpen U) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : X) r))
    (hF0 : ∀ q ∈ U, F (q, 0) = 0)
    (hLip : ∀ q ∈ U, ∀ x ∈ Metric.ball (0 : X) r,
      ‖fderiv ℂ (fun z => F (q, z)) x - ContinuousLinearMap.id ℂ X‖ ≤ 1 / 2) :
    ∃ G : Q × X → X,
      AnalyticOnNhd ℂ G (U ×ˢ Metric.ball (0 : X) (r / 4)) ∧
      ∀ q ∈ U,
        G (q, 0) = 0 ∧
        (HasFDerivAt (fun z => F (q, z)) (ContinuousLinearMap.id ℂ X) 0 →
          HasFDerivAt (fun z => G (q, z)) (ContinuousLinearMap.id ℂ X) 0) ∧
        (∀ y ∈ Metric.ball (0 : X) (r / 4),
          ‖G (q, y)‖ ≤ 2 * ‖y‖ ∧
          G (q, y) ∈ Metric.ball (0 : X) (r / 2) ∧
          F (q, G (q, y)) = y) ∧
        (∀ x ∈ Metric.ball (0 : X) (r / 8),
          F (q, x) ∈ Metric.ball (0 : X) (r / 4) ∧
          G (q, F (q, x)) = x) := by
  -- Contraction inequality for h_q(z) = z - F(q, z) on ball 0 r
  have hContr (q : Q) (hq : q ∈ U) (x₁ x₂ : X)
      (hx₁ : x₁ ∈ Metric.ball (0 : X) r) (hx₂ : x₂ ∈ Metric.ball (0 : X) r) :
      ‖(x₂ - F (q, x₂)) - (x₁ - F (q, x₁))‖ ≤ (1 / 2 : ℝ) * ‖x₂ - x₁‖ := by
    have hSlice (z : X) (hz : z ∈ Metric.ball (0 : X) r) :
        DifferentiableAt ℂ (fun w => F (q, w)) z :=
      ((hF (q, z) ⟨hq, hz⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDiff (z : X) (hz : z ∈ Metric.ball (0 : X) r) :
        DifferentiableAt ℂ (fun w => w - F (q, w)) z :=
      differentiableAt_id.sub (hSlice z hz)
    have hBound (z : X) (hz : z ∈ Metric.ball (0 : X) r) :
        ‖fderiv ℂ (fun w => w - F (q, w)) z‖ ≤ 1 / 2 := by
      have hfd : fderiv ℂ (fun w => w - F (q, w)) z =
          ContinuousLinearMap.id ℂ X - fderiv ℂ (fun w => F (q, w)) z :=
        ((hasFDerivAt_id z).sub (hSlice z hz).hasFDerivAt).fderiv
      rw [hfd, norm_sub_rev]
      exact hLip q hq z hz
    exact uci_segment_lip (convex_ball (0 : X) r) (by norm_num) hDiff hBound hx₁ hx₂
  -- Picard iterates g n : Q × X → X
  let Ω : Set (Q × X) := U ×ˢ Metric.ball (0 : X) (r / 4)
  have hΩ : IsOpen Ω := hU.prod Metric.isOpen_ball
  let g : ℕ → Q × X → X := Nat.rec (fun _ => 0) (fun _ gn p => gn p + p.2 - F (p.1, gn p))
  have hg_zero : g 0 = fun _ => 0 := rfl
  have hg_succ (n : ℕ) (p : Q × X) : g (n + 1) p = g n p + p.2 - F (p.1, g n p) := rfl
  have hg_props : ∀ n : ℕ,
      AnalyticOnNhd ℂ (g n) Ω ∧
      (∀ p ∈ Ω, ‖g n p‖ < r / 2) ∧
      (∀ p ∈ Ω, ‖g (n + 1) p - g n p‖ ≤ (1 / 2 : ℝ) ^ n * ‖p.2‖) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ => analyticAt_const, fun p _ => by simp [hg_zero]; positivity, fun p hp => ?_⟩
      rw [hg_succ, hg_zero]
      simp only [zero_add, sub_zero, hF0 p.1 hp.1, pow_zero, one_mul, le_refl]
    | succ n ih =>
      obtain ⟨hAn, hNorm, hStep⟩ := ih
      have hAn' : AnalyticOnNhd ℂ (g (n + 1)) Ω := by
        intro p hp
        have hgn : g n p ∈ Metric.ball (0 : X) r := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith [hNorm p hp]
        have hComp : AnalyticAt ℂ (fun w : Q × X => F (w.1, g n w)) p :=
          AnalyticAt.comp (g := F) (f := fun w : Q × X => (w.1, g n w))
            (hF (p.1, g n p) ⟨hp.1, hgn⟩) (analyticAt_fst.prod (hAn p hp))
        exact ((hAn p hp).add analyticAt_snd).sub hComp
      have hNorm' : ∀ p ∈ Ω, ‖g (n + 1) p‖ < r / 2 := by
        intro p hp
        have hgn : g n p ∈ Metric.ball (0 : X) r := by
          rw [Metric.mem_ball, dist_zero_right]; linarith [hNorm p hp]
        have h0r : (0 : X) ∈ Metric.ball (0 : X) r := Metric.mem_ball_self hr
        have hc := hContr p.1 hp.1 0 (g n p) h0r hgn
        rw [hF0 p.1 hp.1, sub_zero, sub_zero, sub_zero] at hc
        have heq : g (n + 1) p = (g n p - F (p.1, g n p)) + p.2 := by
          rw [hg_succ]; abel
        have hy : ‖p.2‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
        calc ‖g (n + 1) p‖ ≤ ‖g n p - F (p.1, g n p)‖ + ‖p.2‖ := by
              rw [heq]; exact norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) * ‖g n p‖ + ‖p.2‖ := add_le_add hc le_rfl
          _ < (1 / 2 : ℝ) * (r / 2) + r / 4 := by linarith [hNorm p hp]
          _ = r / 2 := by ring
      have hStep' : ∀ p ∈ Ω, ‖g (n + 2) p - g (n + 1) p‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖p.2‖ := by
        intro p hp
        have hgn : g n p ∈ Metric.ball (0 : X) r := by
          rw [Metric.mem_ball, dist_zero_right]; linarith [hNorm p hp]
        have hgn1 : g (n + 1) p ∈ Metric.ball (0 : X) r := by
          rw [Metric.mem_ball, dist_zero_right]; linarith [hNorm' p hp]
        have heq : g (n + 2) p - g (n + 1) p =
            (g (n + 1) p - F (p.1, g (n + 1) p)) - (g n p - F (p.1, g n p)) := by
          rw [hg_succ (n + 1) p, hg_succ n p]; abel
        rw [heq]
        calc ‖(g (n + 1) p - F (p.1, g (n + 1) p)) - (g n p - F (p.1, g n p))‖
            ≤ (1 / 2 : ℝ) * ‖g (n + 1) p - g n p‖ := hContr p.1 hp.1 (g n p) (g (n + 1) p) hgn hgn1
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖p.2‖) :=
              mul_le_mul_of_nonneg_left (hStep p hp) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖p.2‖ := by rw [pow_succ']; ring
      exact ⟨hAn', hNorm', hStep'⟩
  -- Telescoping series G p = ∑' n, (g (n + 1) p - g n p)
  let d : ℕ → Q × X → X := fun n p => g (n + 1) p - g n p
  let b : ℕ → ℝ := fun n => (r / 4) * (1 / 2 : ℝ) ^ n
  have hb0 : ∀ n, 0 ≤ b n := fun n => by dsimp [b]; positivity
  have hbsum : Summable b := summable_geometric_two.mul_left (r / 4)
  have hdAn : ∀ n, AnalyticOnNhd ℂ (d n) Ω := fun n p hp =>
    ((hg_props (n + 1)).1 p hp).sub ((hg_props n).1 p hp)
  have hdBound : ∀ n p, p ∈ Ω → ‖d n p‖ ≤ b n := fun n p hp => by
    have hy : ‖p.2‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
    calc ‖d n p‖ ≤ (1 / 2 : ℝ) ^ n * ‖p.2‖ := (hg_props n).2.2 p hp
      _ ≤ (1 / 2 : ℝ) ^ n * (r / 4) := mul_le_mul_of_nonneg_left hy.le (by positivity)
      _ = b n := by dsimp [b]; ring
  let G : Q × X → X := fun p => ∑' n, d n p
  have hGAn : AnalyticOnNhd ℂ G Ω :=
    uci_complexAnalyticOnTsum hΩ d b hb0 hbsum hdAn hdBound
  have hTele : ∀ (n : ℕ) (p : Q × X), ∑ k ∈ Finset.range n, d k p = g n p := by
    intro n p
    induction n with
    | zero => simp [hg_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [d]
      abel
  refine ⟨G, hGAn, ?_⟩
  intro q hq
  have hMain : ∀ y ∈ Metric.ball (0 : X) (r / 4),
      ‖G (q, y)‖ ≤ 2 * ‖y‖ ∧ G (q, y) ∈ Metric.ball (0 : X) (r / 2) ∧ F (q, G (q, y)) = y := by
    intro y hy
    have hp : (q, y) ∈ Ω := ⟨hq, hy⟩
    have hSumm : Summable (fun n => ‖d n (q, y)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (hg_props n).2.2 (q, y) hp)
        (summable_geometric_two.mul_right ‖y‖)
    have hNormG : ‖G (q, y)‖ ≤ 2 * ‖y‖ := by
      calc ‖G (q, y)‖ ≤ ∑' n, ‖d n (q, y)‖ := norm_tsum_le_tsum_norm hSumm
        _ ≤ ∑' n, (1 / 2 : ℝ) ^ n * ‖y‖ :=
            hSumm.tsum_le_tsum (fun n => (hg_props n).2.2 (q, y) hp)
              (summable_geometric_two.mul_right ‖y‖)
        _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * ‖y‖ := tsum_mul_right
        _ = 2 * ‖y‖ := by rw [tsum_geometric_two]
    have hGball : G (q, y) ∈ Metric.ball (0 : X) (r / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hy' : ‖y‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hLim : Tendsto (fun n => g n (q, y)) atTop (𝓝 (G (q, y))) := by
      have hHasSum : HasSum (fun n => d n (q, y)) (G (q, y)) :=
        (Summable.of_norm hSumm).hasSum
      simpa only [hTele] using hHasSum.tendsto_sum_nat
    have hLim1 : Tendsto (fun n => g (n + 1) (q, y)) atTop (𝓝 (G (q, y))) :=
      (tendsto_add_atTop_iff_nat 1).mpr hLim
    have hFCont : ContinuousAt (fun z => F (q, z)) (G (q, y)) :=
      ((hF (q, G (q, y)) ⟨hq, Metric.ball_subset_ball (by linarith) hGball⟩).comp
        (analyticAt_const.prod analyticAt_id)).continuousAt
    have hLimRHS : Tendsto (fun n => g n (q, y) + y - F (q, g n (q, y))) atTop
        (𝓝 (G (q, y) + y - F (q, G (q, y)))) :=
      (hLim.add tendsto_const_nhds).sub (hFCont.tendsto.comp hLim)
    have hEq : G (q, y) = G (q, y) + y - F (q, G (q, y)) :=
      tendsto_nhds_unique hLim1 hLimRHS
    have hFG : F (q, G (q, y)) = y := by
      have h1 := congrArg (fun z => z - G (q, y)) hEq
      simp only [sub_self] at h1
      -- 0 = G + y - F - G = y - F
      have h2 : y - F (q, G (q, y)) = 0 := by
        calc y - F (q, G (q, y)) = G (q, y) + y - F (q, G (q, y)) - G (q, y) := by abel
          _ = 0 := h1.symm
      exact (sub_eq_zero.mp h2).symm
    exact ⟨hNormG, hGball, hFG⟩
  have hG0 : G (q, 0) = 0 := by
    have h := (hMain 0 (Metric.mem_ball_self (by positivity))).1
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  refine ⟨hG0, ?_, hMain, ?_⟩
  · intro hDF0
    have hGdiff : DifferentiableAt ℂ (fun z => G (q, z)) 0 :=
      ((hGAn (q, 0) ⟨hq, Metric.mem_ball_self (by positivity)⟩).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hFG_ev : (fun z => F (q, G (q, z))) =ᶠ[𝓝 (0 : X)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : X) (by positivity : (0 : ℝ) < r / 4)] with z hz
      exact (hMain z hz).2.2
    have hComp : HasFDerivAt (fun z => F (q, G (q, z)))
        ((ContinuousLinearMap.id ℂ X).comp (fderiv ℂ (fun z => G (q, z)) 0)) 0 := by
      have hDFG : HasFDerivAt (fun z => F (q, z)) (ContinuousLinearMap.id ℂ X) (G (q, 0)) := by
        rwa [hG0]
      exact hDFG.comp 0 hGdiff.hasFDerivAt
    have hId : HasFDerivAt (fun z => F (q, G (q, z))) (ContinuousLinearMap.id ℂ X) 0 :=
      (hasFDerivAt_id (0 : X)).congr_of_eventuallyEq hFG_ev
    have hEq := hComp.unique hId
    rw [ContinuousLinearMap.id_comp] at hEq
    rw [← hEq]
    exact hGdiff.hasFDerivAt
  · intro x hx
    have hxNorm : ‖x‖ < r / 8 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hxr : x ∈ Metric.ball (0 : X) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hc0 := hContr q hq 0 x (Metric.mem_ball_self hr) hxr
    rw [hF0 q hq, sub_zero, sub_zero, sub_zero] at hc0
    have hFxNorm : ‖F (q, x)‖ < r / 4 := by
      have h1 : ‖F (q, x)‖ ≤ ‖x‖ + ‖x - F (q, x)‖ := by
        have heq : F (q, x) = x - (x - F (q, x)) := by abel
        calc ‖F (q, x)‖ = ‖x - (x - F (q, x))‖ := congrArg norm heq
          _ ≤ ‖x‖ + ‖x - F (q, x)‖ := norm_sub_le _ _
      linarith
    have hFxMem : F (q, x) ∈ Metric.ball (0 : X) (r / 4) := by
      rwa [Metric.mem_ball, dist_zero_right]
    obtain ⟨_, hx'ball, hFx'⟩ := hMain (F (q, x)) hFxMem
    have hx'r : G (q, F (q, x)) ∈ Metric.ball (0 : X) r :=
      Metric.ball_subset_ball (by linarith) hx'ball
    have hc := hContr q hq x (G (q, F (q, x))) hxr hx'r
    rw [hFx'] at hc
    have heq : (G (q, F (q, x)) - F (q, x)) - (x - F (q, x)) = G (q, F (q, x)) - x := by abel
    rw [heq] at hc
    have hzero : ‖G (q, F (q, x)) - x‖ ≤ 0 := by linarith
    exact ⟨hFxMem, sub_eq_zero.mp (norm_le_zero_iff.mp hzero)⟩

theorem S_6_1_uniform_contraction_inverse_v1_v1 : T_6_1_uniform_contraction_inverse_v1 :=
  ⟨uci_part1, uci_part2⟩

end ProjectiveTwistorEinsteinGerms.Cards
