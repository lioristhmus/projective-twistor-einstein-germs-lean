module

public import ProjectiveTwistorEinsteinGerms.Analysis.BanachSeriesDerivative
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalFamilyPowerSeriesSum

open scoped BigOperators NNReal ENNReal Topology

variable {𝕜 I E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def evaluate (n : ℕ) (y : E) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) F) →L[𝕜] F :=
  ({ toFun := fun P => P (fun _ => y)
     map_add' := by intro P Q; simp only [add_apply]
     map_smul' := by intro c P; simp only [smul_apply,RingHom.id_apply] } :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) F) →ₗ[𝕜] F).mkContinuous (‖y‖^n)
    (fun P => by simpa [mul_comm] using! P.le_opNorm (fun _ : Fin n => y))

theorem diagonal_norm_le (n : ℕ) (P : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) F)
    (y : E) (d : ℝ≥0) (hy : ‖y‖ ≤ (d : ℝ)) :
    ‖P (fun _ => y)‖ ≤ ‖P‖*(d : ℝ)^n := by
  calc
    _ ≤ ‖P‖*‖y‖^n := by simpa using! P.le_opNorm (fun _ : Fin n => y)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy n) (norm_nonneg P)

def sumSeries (J : I → FormalMultilinearSeries 𝕜 E F) : FormalMultilinearSeries 𝕜 E F :=
  fun n => ∑' i, J i n

theorem coefficient_norm_summable (J : I → FormalMultilinearSeries 𝕜 E F) (d : ℝ≥0)
    (hd : 0 < d)
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2)) (n : ℕ) :
    Summable (fun i => ‖J i n‖) := by
  have hrows := (summable_prod_of_nonneg (fun u : ℕ × I =>
    mul_nonneg (norm_nonneg (J u.2 u.1)) (pow_nonneg d.coe_nonneg u.1))).mp hJ.prod_symm
  have hh := (hrows.1 n).div_const ((d : ℝ)^n)
  apply hh.congr
  intro i
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp [pow_ne_zero n hdR.ne']

variable [CompleteSpace F]

theorem coefficient_summable (J : I → FormalMultilinearSeries 𝕜 E F) (d : ℝ≥0)
    (hd : 0 < d)
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2)) (n : ℕ) :
    Summable (fun i => J i n) := (coefficient_norm_summable J d hd hJ n).of_norm

omit [CompleteSpace F] in
theorem sumSeries_norm_summable (J : I → FormalMultilinearSeries 𝕜 E F) (d : ℝ≥0)
    (hd : 0 < d)
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2)) :
    Summable (fun n => ‖sumSeries J n‖*(d : ℝ)^n) := by
  have hrows := (summable_prod_of_nonneg (fun u : ℕ × I =>
    mul_nonneg (norm_nonneg (J u.2 u.1)) (pow_nonneg d.coe_nonneg u.1))).mp hJ.prod_symm
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg d.coe_nonneg n)) _ hrows.2
  intro n
  calc
    _ ≤ (∑' i, ‖J i n‖)*(d : ℝ)^n :=
      mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (coefficient_norm_summable J d hd hJ n))
        (pow_nonneg d.coe_nonneg n)
    _ = _ := by
      simpa only using! (tsum_mul_right (f := fun i : I => ‖J i n‖) (a := (d : ℝ)^n)).symm

theorem diagonal_summable (J : I → FormalMultilinearSeries 𝕜 E F) (d : ℝ≥0)
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2))
    (y : E) (hy : ‖y‖ ≤ (d : ℝ)) :
    Summable (fun u : I × ℕ => J u.1 u.2 (fun _ => y)) := by
  exact Summable.of_norm_bounded hJ (fun u => diagonal_norm_le u.2 (J u.1 u.2) y d hy)

/-- A theorem on GENERAL normed input;actual CML norm summability is required. -/
theorem hasFPowerSeriesOnBall_tsum (f : I → E → F)
    (J : I → FormalMultilinearSeries 𝕜 E F) (x : E) (d : ℝ≥0) (hd : 0 < d)
    (hf : ∀ i, HasFPowerSeriesOnBall (f i) (J i) x (d : ℝ≥0∞))
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2)) :
    HasFPowerSeriesOnBall (fun q => ∑' i, f i q) (sumSeries J) x (d : ℝ≥0∞) := by
  have hnorm := sumSeries_norm_summable J d hd hJ
  refine { r_le := (sumSeries J).le_radius_of_summable_norm hnorm
           r_pos := by exact_mod_cast hd
           hasSum := ?_ }
  intro y hy
  have hyn : ‖y‖ ≤ (d : ℝ) :=
    (show ‖y‖ < (d : ℝ) by simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hy).le
  have hdiag := diagonal_summable J d hJ y hyn
  have heval : ∀ n, sumSeries J n (fun _ => y) = ∑' i, J i n (fun _ => y) := by
    intro n
    exact (evaluate n y).map_tsum (coefficient_summable J d hd hJ n)
  have hcomm : (∑' n, ∑' i, J i n (fun _ => y)) = ∑' i, ∑' n, J i n (fun _ => y) :=
    Summable.tsum_comm (f := fun i n => J i n (fun _ => y)) hdiag
  have heq : (∑' n, sumSeries J n (fun _ => y)) = ∑' i, f i (x+y) := by
    calc
      _ = ∑' n, ∑' i, J i n (fun _ => y) := tsum_congr heval
      _ = ∑' i, ∑' n, J i n (fun _ => y) := hcomm
      _ = _ := tsum_congr (fun i => ((hf i).hasSum hy).tsum_eq)
  have hs : Summable (fun n => sumSeries J n (fun _ => y)) :=
    Summable.of_norm_bounded hnorm (fun n => diagonal_norm_le n (sumSeries J n) y d hyn)
  rw [← heq]
  exact hs.hasSum

theorem analyticAt_tsum (f : I → E → F) (J : I → FormalMultilinearSeries 𝕜 E F)
    (x : E) (d : ℝ≥0) (hd : 0 < d)
    (hf : ∀ i, HasFPowerSeriesOnBall (f i) (J i) x (d : ℝ≥0∞))
    (hJ : Summable (fun u : I × ℕ => ‖J u.1 u.2‖*(d : ℝ)^u.2)) :
    AnalyticAt 𝕜 (fun q => ∑' i, f i q) x :=
  (hasFPowerSeriesOnBall_tsum f J x d hd hf hJ).analyticAt

end ProjectiveTwistorEinsteinGerms.NormalFamilyPowerSeriesSum
