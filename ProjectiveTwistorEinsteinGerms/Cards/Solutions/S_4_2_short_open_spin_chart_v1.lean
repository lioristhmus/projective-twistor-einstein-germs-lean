module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_spin_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp Metric Filter Topology

theorem S_4_2_short_open_spin_chart_v1 (nr : T_4_2_null_readout) :
    T_4_2_short_open_spin_chart := by
  classical
  intro g F R r hF hr q
  let W := fun v : ShortNullCone g r => ((F v.val.1)⁻¹).mulVec v.val.2
  have hball (v : ShortNullCone g r) : v.val.1 ∈ ball (0:Point) R := by
    have hb : ‖v.val.1‖ ≤ ‖(toLp 2 v.val.1 : EuclideanSpace ℂ Index)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i => PiLp.norm_apply_le (toLp 2 v.val.1 : EuclideanSpace ℂ Index) i)
    exact mem_ball_zero_iff.mpr ((hb.trans_lt v.property.1).trans_le hr)
  have hdet (v : ShortNullCone g r) : (F v.val.1).det ≠ 0 := by
    intro hzero
    have h := congrArg Matrix.det (hF.2 v.val.1 (hball v)).2.1
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hzero,zero_mul,zero_mul] at h
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm
  have hvel (v : ShortNullCone g r) : (F v.val.1).mulVec (W v) = v.val.2 := by
    simp only [W,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet v)),Matrix.one_mulVec]
  have hnull (v : ShortNullCone g r) : metricPair metric (W v) (W v) = 0 := by
    rw [← (hF.2 v.val.1 (hball v)).2.1]
    unfold metricPair
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,hvel]
    exact v.property.2.2
  have hW (i : Index) : ContinuousAt (fun v => W v i) q := by
    change ContinuousAt (fun v : ShortNullCone g r => ∑ j, (F v.val.1)⁻¹ i j * v.val.2 j) q
    apply tendsto_finsetSum Finset.univ
    intro j _
    have hbase : ContinuousAt (fun u : ShortNullCone g r => u.val.1) q :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hentry : ContinuousAt (fun x => (F x)⁻¹ i j) q.val.1 :=
      (AnalyticMatrixInverse.analyticAt_inverse_component F (hF.2 _ (hball q)).1 (hdet q) i j).continuousAt
    have hcoord : ContinuousAt (fun u : ShortNullCone g r => u.val.2 j) q :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    have hcomp : ContinuousAt (fun u : ShortNullCone g r => (F u.val.1)⁻¹ i j) q :=
      Filter.Tendsto.comp hentry.tendsto hbase.tendsto
    exact hcomp.mul hcoord
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖W q i‖) Finset.univ_nonempty
  have hp : W q p ≠ 0 := by
    intro h
    have hz : W q = 0 := by
      ext i
      simpa [h] using hmax i (Finset.mem_univ i)
    exact q.property.2.1 (by simpa [hz] using (hvel q).symm)
  let c : Bool × Bool := (decide (p.1 = 1),decide (p.2 = 1))
  have hc : (p1Hat c.1,p1Hat c.2) = p := by
    obtain ⟨a,b⟩ := p
    fin_cases a <;> fin_cases b <;> decide
  let Z := fun v : ShortNullCone g r =>
    (W v (p1Other c.1,p1Hat c.2)/W v p,W v (p1Hat c.1,p1Other c.2)/W v p)
  have hz : ContinuousAt Z q := ((hW _).div (hW p) hp).prodMk ((hW _).div (hW p) hp)
  have bound (i : Index) : ‖W q i / W q p‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hp)]
    exact hmax i (Finset.mem_univ i)
  have hnorm : ‖Z q‖ ≤ 1 := norm_prod_le_iff.mpr ⟨bound _,bound _⟩
  refine ⟨c,Z,hnorm,hz,?_⟩
  filter_upwards [(hW p).eventually_ne hp,hz.norm.eventually_lt continuousAt_const
    (show ‖Z q‖ < 5/4 by linarith)] with v hv hb
  refine ⟨hb,Units.mk0 (W v p) hv,?_⟩
  have hdir := nr.2 c (W v) (hnull v) (hc ▸ hv)
  rw [hc] at hdir
  calc v.val.2 = (F v.val.1).mulVec (W v) := (hvel v).symm
    _ = _ := by
      conv_lhs => rw [hdir]
      rw [Matrix.mulVec_smul]
      rfl
end ProjectiveTwistorEinsteinGerms.Cards
