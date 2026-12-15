module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_chart_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology Matrix

theorem S_4_3_fixed_chart_null_readout_v1 (hN : T_4_2_null_readout) :
    T_4_3_fixed_chart_null_readout := by
  intro g r F hr hF X V y₀ c hX hp hdata
  classical
  let p := (p1Hat c.1,p1Hat c.2)
  let W := fun y => ((F (X y))⁻¹).mulVec (V y)
  let s := fun y => W y p
  let z := fun y => (W y (p1Other c.1,p1Hat c.2) / s y, W y (p1Hat c.1,p1Other c.2) / s y)
  have hxball : ∀ᶠ y in 𝓝 y₀, X y ∈ ball 0 r :=
    hdata.self_of_nhds.1.continuousAt.tendsto.eventually (hX ▸ ball_mem_nhds _ hr)
  have hW : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ W y ∧ (F (X y)).mulVec (W y) = V y ∧
      metricPair metric (W y) (W y) = 0 := by
    filter_upwards [hdata,hxball] with y h hy
    obtain ⟨ha,hpair,_⟩ := hF.2 _ hy
    have hdet : (F (X y)).det ≠ 0 := by
      intro h0
      have hd := congrArg Matrix.det hpair
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
      exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm
    have hv : (F (X y)).mulVec (W y) = V y := by
      simp only [W, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    refine ⟨?_, hv, ?_⟩
    · rw [differentiableAt_pi]
      intro m
      simp only [W, Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      exact ((AnalyticMatrixInverse.analyticAt_inverse_component F ha hdet m b).differentiableAt.comp y h.1).mul
        (differentiableAt_pi.mp h.2.1 b)
    · rw [← hpair]
      unfold metricPair
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hv]
      exact h.2.2
  have hW₀ : W y₀ = V y₀ := by simp [W,hX,hF.1]
  have hs₀ : s y₀ = V y₀ p := congrFun hW₀ p
  have hn₀ : s y₀ ≠ 0 := hs₀.symm ▸ hp
  have hs : ∀ᶠ y in 𝓝 y₀, s y ≠ 0 :=
    (differentiableAt_pi.mp hW.self_of_nhds.1 p).continuousAt.eventually_ne hn₀
  refine ⟨z,s,hs₀,?_,?_⟩
  · simp only [z,hW₀]
  filter_upwards [hW,hs] with y h hn
  have hd := differentiableAt_pi.mp h.1
  have hdir := hN.2 c (W y) h.2.2 hn
  have hdiv (q : Index) : DifferentiableAt ℂ (fun w => W w q / s w) y := by
    have heq : (fun w => W w q / s w) = (fun w => W w q) * (fun w => W w p)⁻¹ := by
      ext w
      simp [s,div_eq_mul_inv]
    rw [heq]
    exact (hd q).mul ((hd p).inv hn)
  refine ⟨(hdiv _).prodMk (hdiv _),hd p,hn,?_⟩
  calc V y = (F (X y)).mulVec (W y) := h.2.1.symm
    _ = s y • (F (X y)).mulVec (nullDir c (z y)) := by
      conv_lhs => rw [hdir]
      rw [Matrix.mulVec_smul]

end ProjectiveTwistorEinsteinGerms.Cards
