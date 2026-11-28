module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# A joint analytic coefficient field lifted to continuous radial paths

The power-series coefficients are pulled back along the contractions
(hq,hz) ↦ (hq,s*hz), uniformly for s in [0,1]. The resulting series converges
in the existing sup norm of continuous paths. Its values agree with the
actual coefficient field on one common neighborhood. No global continuity
of the original total field outside that neighborhood is required.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticRadialLift

open scoped BigOperators Topology ENNReal
open Filter

abbrev Segment := Set.Icc (0 : ℝ) 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def scale (s : Segment) : E × ℂ →L[ℂ] E × ℂ :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod
    (((s : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ E ℂ)

theorem scale_apply (s : Segment) (h : E × ℂ) :
    scale s h = (h.1, ((s : ℝ) : ℂ) * h.2) := rfl

theorem scale_norm_le (s : Segment) (h : E × ℂ) : ‖scale s h‖ ≤ ‖h‖ := by
  change max ‖h.1‖ ‖((s : ℝ) : ℂ) * h.2‖ ≤ max ‖h.1‖ ‖h.2‖
  apply max_le_max le_rfl
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) s.property.2

def coefficientMap {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) F) :
    MultilinearMap ℂ (fun _ : Fin n => E × ℂ) C(Segment, F) where
  toFun v :=
    ⟨fun s => p (fun i => scale s (v i)),
      p.cont.comp (continuous_pi (fun i => continuous_const.prodMk
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)))⟩
  map_update_add' v i x y := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => scale s)).map_update_add v i x y
  map_update_smul' v i c x := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => scale s)).map_update_smul v i c x

theorem coefficientMap_bound {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) F) (v : Fin n → E × ℂ) :
    ‖coefficientMap p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
    (fun _ _ => norm_nonneg _)))).mpr
  intro s
  change ‖p (fun i => scale s (v i))‖ ≤ ‖p‖ * ∏ i, ‖v i‖
  have hprod : (∏ i, ‖scale s (v i)‖) ≤ ∏ i, ‖v i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => scale_norm_le s (v i))
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

def coefficient {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) C(Segment, F) :=
  (coefficientMap p).mkContinuous ‖p‖ (coefficientMap_bound p)

theorem coefficient_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) F)
    (v : Fin n → E × ℂ) (s : Segment) : coefficient p v s = p (fun i => scale s (v i)) := rfl

theorem coefficient_norm_le {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × ℂ) F) : ‖coefficient p‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) (coefficientMap_bound p)

def liftSeries (p : FormalMultilinearSeries ℂ (E × ℂ) F) :
    FormalMultilinearSeries ℂ (E × ℂ) C(Segment, F) := fun n => coefficient (p n)

theorem radius_le_liftSeries (p : FormalMultilinearSeries ℂ (E × ℂ) F) :
    p.radius ≤ (liftSeries p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => coefficient_norm_le (p n))

variable [CompleteSpace F]

theorem analyticAt_liftedSum (p : FormalMultilinearSeries ℂ (E × ℂ) F)
    (hp : 0 < p.radius) (q₀ : E) :
    AnalyticAt ℂ (fun y => (liftSeries p).sum (y - (q₀, 0))) (q₀, 0) := by
  have hpos : 0 < (liftSeries p).radius := hp.trans_le (radius_le_liftSeries p)
  simpa only [zero_add] using
    ((liftSeries p).hasFPowerSeriesOnBall hpos).analyticAt.comp_sub (q₀, 0)

theorem liftedSum_apply (A : E × ℂ → F) (p : FormalMultilinearSeries ℂ (E × ℂ) F)
    (q₀ : E) {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall A p (q₀, 0) r)
    (y : E × ℂ) (hy : y - (q₀, 0) ∈ Metric.eball (0 : E × ℂ) r) (s : Segment) :
    (liftSeries p).sum (y - (q₀, 0)) s = A (y.1, ((s : ℝ) : ℂ) * y.2) := by
  have hyP : y - (q₀, 0) ∈ Metric.eball (0 : E × ℂ) (liftSeries p).radius :=
    lt_of_lt_of_le hy (hp.r_le.trans (radius_le_liftSeries p))
  have hsDist : edist (scale s (y - (q₀, 0))) 0 ≤ edist (y - (q₀, 0)) 0 := by
    simpa only [edist_dist, dist_zero_right] using
      ENNReal.ofReal_le_ofReal (scale_norm_le s (y - (q₀, 0)))
  have hyS : scale s (y - (q₀, 0)) ∈ Metric.eball (0 : E × ℂ) r :=
    lt_of_le_of_lt hsDist hy
  have hleft : HasSum (fun n => p n (fun _ => scale s (y - (q₀, 0))))
      ((liftSeries p).sum (y - (q₀, 0)) s) := by
    have hraw := (ContinuousMap.evalCLM ℂ s).hasSum ((liftSeries p).hasSum hyP)
    change HasSum (fun n => coefficient (p n) (fun _ => y - (q₀, 0)) s)
      ((liftSeries p).sum (y - (q₀, 0)) s) at hraw
    simpa only [coefficient_apply] using hraw
  have heq := hleft.unique (hp.hasSum hyS)
  have hpoint : (q₀, 0) + scale s (y - (q₀, 0)) =
      (y.1, ((s : ℝ) : ℂ) * y.2) := by
    apply Prod.ext
    · change q₀ + (y.1 - q₀) = y.1
      abel
    · change 0 + ((s : ℝ) : ℂ) * (y.2 - 0) = ((s : ℝ) : ℂ) * y.2
      simp
  simpa only [hpoint] using heq

theorem exists_radial_lift (A : E × ℂ → F) (q₀ : E) (hA : AnalyticAt ℂ A (q₀, 0)) :
    ∃ radial : E × ℂ → C(Segment, F), AnalyticAt ℂ radial (q₀, 0) ∧
      ∀ᶠ y in 𝓝 (q₀, 0), ∀ s : Segment, radial y s = A (y.1, ((s : ℝ) : ℂ) * y.2) := by
  rcases hA with ⟨p, r, hp⟩
  refine ⟨fun y => (liftSeries p).sum (y - (q₀, 0)),
    analyticAt_liftedSum p hp.radius_pos q₀, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (q₀, 0) hp.r_pos] with y hy
  intro s
  exact liftedSum_apply A p q₀ hp y (by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hy) s

theorem exists_radial_lift_common_ball (A : E × ℂ → F) (q₀ : E)
    (hA : AnalyticAt ℂ A (q₀, 0)) :
    ∃ (radial : E × ℂ → C(Segment, F)) (r : ℝ), 0 < r ∧
      AnalyticAt ℂ radial (q₀, 0) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
        radial y s = A (y.1, ((s : ℝ) : ℂ) * y.2) := by
  obtain ⟨radial, ha, he⟩ := exists_radial_lift A q₀ hA
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨radial, r, hr, ha, fun y hy => he hy⟩

end ProjectiveTwistorEinsteinGerms.AnalyticRadialLift
