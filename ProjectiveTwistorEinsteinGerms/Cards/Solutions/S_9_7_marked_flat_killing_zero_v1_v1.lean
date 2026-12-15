module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_marked_flat_killing_zero_v1
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Topology

theorem S_9_7_marked_flat_killing_zero_v1_v1 : T_9_7_marked_flat_killing_zero_v1 := by
  intro E _ _ B V r hr hSym hNondeg hDiff hK hV₀ hDV₀
  let U := Metric.ball (0 : E) r
  have hZero : (0 : E) ∈ U := Metric.mem_ball_self hr
  have hAlong (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
      B (V x - V y) (x - y) = 0 := by
    let d := x - y
    let path := fun t : ℝ => y + t • d
    let f := fun t : ℝ => B (V (path t)) d
    have hIn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ U := by
      have hseg : (1 - t) • y + t • x ∈ U :=
        (convex_ball (0 : E) r) hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
      have heq : path t = (1 - t) • y + t • x := by
        change y + t • (x - y) = _
        rw [smul_sub, sub_smul, one_smul]
        abel
      exact heq.symm ▸ hseg
    have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
      have hPath : HasDerivAt path d t := by
        simpa [path] using (((hasDerivAt_id' t).smul_const d).const_add y)
      have hVP := ((hDiff (path t) (hIn t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hPath
      have hB := ((B.flip d).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hVP
      change HasDerivAt f (B (fderiv ℂ V (path t) d) d) t at hB
      have hVal := hK (path t) (hIn t ht) d d
      rw [hSym d (fderiv ℂ V (path t) d)] at hVal
      have hzero : B (fderiv ℂ V (path t) d) d = 0 := by
        linear_combination (1 / 2 : ℂ) * hVal
      rwa [hzero] at hB
    have hConst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hF t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (by norm_num) t ht)]
        ext
        simp)
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    have hf₀ : f 0 = B (V y) d := by simp [f, path]
    have hf₁ : f 1 = B (V x) d := by simp [f, path, d]
    have hxy : B (V y) d = B (V x) d := hf₀.symm.trans (hConst.trans hf₁)
    change B (V x - V y) d = 0
    simp only [map_sub, sub_apply]
    exact sub_eq_zero.mpr hxy.symm
  intro x hx
  apply hNondeg (V x)
  intro v
  let f := fun t : ℂ => B (V x - V (t • v)) (x - t • v)
  have hv : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have hZeroLine : f =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    have hn : U ∈ 𝓝 ((fun t : ℂ => t • v) 0) := by
      change U ∈ 𝓝 ((0 : ℂ) • v)
      rw [zero_smul]
      exact ball_mem_nhds 0 hr
    have hMem : ∀ᶠ t in 𝓝 (0 : ℂ), t • v ∈ U :=
      hv.continuousAt.tendsto.eventually hn
    exact hMem.mono fun t ht => hAlong x (t • v) hx ht
  have hVD : HasDerivAt (fun t : ℂ => V (t • v)) 0 0 := by
    have hAt : HasFDerivAt V (0 : E →L[ℂ] E) ((fun t : ℂ => t • v) 0) := by
      simpa only [zero_smul, hDV₀] using (hDiff 0 hZero).hasFDerivAt
    have h := hAt.comp_hasDerivAt (0 : ℂ) hv
    rw [zero_apply] at h
    exact h
  have hL := B.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℂ) (V x)).sub hVD)
  have hR := (hasDerivAt_const (0 : ℂ) x).sub hv
  have hf : HasDerivAt f (-B (V x) v) 0 := by
    simpa [f, hV₀] using hL.clm_apply hR
  have hDeriv0 : HasDerivAt f 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hZeroLine
  exact (neg_eq_zero.mp (hf.unique hDeriv0))

end ProjectiveTwistorEinsteinGerms.Cards

end
