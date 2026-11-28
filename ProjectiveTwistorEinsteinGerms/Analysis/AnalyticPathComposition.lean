module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift

/-!
# Actual pointwise analytic composition on the original continuous-path space

Evaluation (hq,hf) -> (hq,hf(s)) is contractive for the existing product
and continuous-path sup norms. Pulling the actual power-series coefficients
back along these evaluations gives a convergent continuous-path-valued
series. Its sum agrees with A(q,f(s)) for every s on one common ball.

No global continuity of the original total A, no replacement norm, and no
existence field for a pointwise-composition operator is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticPathComposition

open AnalyticRadialLift
open scoped BigOperators Topology ENNReal
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def evaluation (s : Segment) : (E × C(Segment, F)) →L[ℂ] E × F :=
  (ContinuousLinearMap.fst ℂ E C(Segment, F)).prod
    ((ContinuousMap.evalCLM ℂ s).comp
      (ContinuousLinearMap.snd ℂ E C(Segment, F)))

theorem evaluation_apply (s : Segment) (h : E × C(Segment, F)) :
    evaluation s h = (h.1, h.2 s) := rfl

theorem evaluation_norm_le (s : Segment) (h : E × C(Segment, F)) :
    ‖evaluation s h‖ ≤ ‖h‖ := by
  change max ‖h.1‖ ‖h.2 s‖ ≤ max ‖h.1‖ ‖h.2‖
  exact max_le_max le_rfl (h.2.norm_coe_le_norm s)

def coefficientMap {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × F) F) :
    MultilinearMap ℂ (fun _ : Fin n => E × C(Segment, F)) C(Segment, F) where
  toFun v :=
    ⟨fun s => p (fun i => evaluation s (v i)),
      p.cont.comp (continuous_pi (fun i =>
        continuous_const.prodMk (v i).2.continuous))⟩
  map_update_add' v i x y := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => evaluation s)).map_update_add v i x y
  map_update_smul' v i c x := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => evaluation s)).map_update_smul v i c x

theorem coefficientMap_bound {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × F) F)
    (v : Fin n → E × C(Segment, F)) :
    ‖coefficientMap p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).mpr
  intro s
  change ‖p (fun i => evaluation s (v i))‖ ≤ ‖p‖ * ∏ i, ‖v i‖
  have hprod : (∏ i, ‖evaluation s (v i)‖) ≤ ∏ i, ‖v i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => evaluation_norm_le s (v i))
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

def coefficient {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × F) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E × C(Segment, F)) C(Segment, F) :=
  (coefficientMap p).mkContinuous ‖p‖ (coefficientMap_bound p)

theorem coefficient_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × F) F)
    (v : Fin n → E × C(Segment, F)) (s : Segment) :
    coefficient p v s = p (fun i => evaluation s (v i)) := rfl

theorem coefficient_norm_le {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E × F) F) :
    ‖coefficient p‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) (coefficientMap_bound p)

def liftSeries (p : FormalMultilinearSeries ℂ (E × F) F) :
    FormalMultilinearSeries ℂ (E × C(Segment, F)) C(Segment, F) :=
  fun n => coefficient (p n)

theorem radius_le_liftSeries (p : FormalMultilinearSeries ℂ (E × F) F) :
    p.radius ≤ (liftSeries p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => coefficient_norm_le (p n))

variable [CompleteSpace F]

theorem analyticAt_liftedSum (p : FormalMultilinearSeries ℂ (E × F) F)
    (hp : 0 < p.radius) (q₀ : E) (x₀ : F) :
    AnalyticAt ℂ (fun y : E × C(Segment, F) =>
      (liftSeries p).sum (y - (q₀, ContinuousMap.const Segment x₀)))
      (q₀, ContinuousMap.const Segment x₀) := by
  have hpos : 0 < (liftSeries p).radius := hp.trans_le (radius_le_liftSeries p)
  simpa only [zero_add] using
    ((liftSeries p).hasFPowerSeriesOnBall hpos).analyticAt.comp_sub
      (q₀, ContinuousMap.const Segment x₀)

theorem liftedSum_apply (A : E × F → F) (p : FormalMultilinearSeries ℂ (E × F) F)
    (q₀ : E) (x₀ : F) {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall A p (q₀, x₀) r)
    (y : E × C(Segment, F))
    (hy : y - (q₀, ContinuousMap.const Segment x₀) ∈
      Metric.eball (0 : E × C(Segment, F)) r) (s : Segment) :
    (liftSeries p).sum (y - (q₀, ContinuousMap.const Segment x₀)) s = A (y.1, y.2 s) := by
  have hyP : y - (q₀, ContinuousMap.const Segment x₀) ∈
      Metric.eball (0 : E × C(Segment, F)) (liftSeries p).radius :=
    lt_of_lt_of_le hy (hp.r_le.trans (radius_le_liftSeries p))
  have hsDist : edist (evaluation s (y - (q₀, ContinuousMap.const Segment x₀))) 0 ≤
      edist (y - (q₀, ContinuousMap.const Segment x₀)) 0 := by
    simpa only [edist_dist, dist_zero_right] using
      ENNReal.ofReal_le_ofReal
        (evaluation_norm_le s (y - (q₀, ContinuousMap.const Segment x₀)))
  have hyS : evaluation s (y - (q₀, ContinuousMap.const Segment x₀)) ∈
      Metric.eball (0 : E × F) r := lt_of_le_of_lt hsDist hy
  have hleft : HasSum
      (fun n => p n (fun _ => evaluation s (y - (q₀, ContinuousMap.const Segment x₀))))
      ((liftSeries p).sum (y - (q₀, ContinuousMap.const Segment x₀)) s) := by
    have hraw := (ContinuousMap.evalCLM ℂ s).hasSum ((liftSeries p).hasSum hyP)
    change HasSum (fun n => coefficient (p n)
      (fun _ => y - (q₀, ContinuousMap.const Segment x₀)) s)
      ((liftSeries p).sum (y - (q₀, ContinuousMap.const Segment x₀)) s) at hraw
    simpa only [coefficient_apply] using hraw
  have heq := hleft.unique (hp.hasSum hyS)
  have hpoint : (q₀, x₀) + evaluation s (y - (q₀, ContinuousMap.const Segment x₀)) =
      (y.1, y.2 s) := by
    apply Prod.ext
    · change q₀ + (y.1 - q₀) = y.1
      abel
    · change x₀ + (y.2 s - x₀) = y.2 s
      abel
  simpa only [hpoint] using heq

/-- The constructed Banach-valued sum is actual pointwise composition on
one common ball, without any assumption on A outside its analytic germ. -/
theorem exists_path_composition_common_ball (A : E × F → F) (q₀ : E) (x₀ : F)
    (hA : AnalyticAt ℂ A (q₀, x₀)) :
    ∃ (N : E × C(Segment, F) → C(Segment, F)) (r : ℝ),
      0 < r ∧ AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀) ∧
      ∀ y ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) r, ∀ s : Segment,
        N y s = A (y.1, y.2 s) := by
  rcases hA with ⟨p, r, hp⟩
  let N : E × C(Segment, F) → C(Segment, F) := fun y =>
    (liftSeries p).sum (y - (q₀, ContinuousMap.const Segment x₀))
  have hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀) :=
    analyticAt_liftedSum p hp.radius_pos q₀ x₀
  have hactual : ∀ᶠ y in 𝓝 (q₀, ContinuousMap.const Segment x₀),
      ∀ s : Segment, N y s = A (y.1, y.2 s) := by
    filter_upwards [Metric.eball_mem_nhds
      (q₀, ContinuousMap.const Segment x₀) hp.r_pos] with y hy
    intro s
    exact liftedSum_apply A p q₀ x₀ hp y (by
      simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hy) s
  obtain ⟨rho, hrho, he⟩ := Metric.eventually_nhds_iff.mp hactual
  exact ⟨N, rho, hrho, hN, fun y hy => he hy⟩

end ProjectiveTwistorEinsteinGerms.AnalyticPathComposition
