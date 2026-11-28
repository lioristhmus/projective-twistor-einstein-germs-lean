module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_frame_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ActualNonlinearMetricPullback

/-- The alternating curvature cancels the second derivative of the reparametrization. -/
theorem S_4_3_ray_frame_pullback_v1 (hPair : T_4_3_metric_pair_theta) : T_4_3_ray_frame_pullback := by
  classical
  intro F A ξ Hm x hF hA hξ
  have hAcomp (l k : Fin 6) : DifferentiableAt ℂ (fun y => A (F y) l k) x :=
    (hA l k).comp x hF.differentiableAt
  have hθ (v : MPt) :
      rayTheta (rayPullbackConnection F A) (ξ ∘ F) x v =
        rayTheta A ξ (F x) (fderiv ℂ F x v) := by
    funext l
    rw [rayTheta, rayTheta, (hξ.hasFDerivAt.comp x hF.differentiableAt.hasFDerivAt).fderiv]
    rfl
  refine ⟨fun l k => (hAcomp l k).clm_comp hF.fderiv.differentiableAt, hθ, ?_, ?_⟩
  · intro v w
    have hAderiv (l k : Fin 6) (v w : MPt) :
        fderiv ℂ (fun y => rayPullbackConnection F A y l k) x v w =
          A (F x) l k (fderiv ℂ (fderiv ℂ F) x v w) +
            fderiv ℂ (fun y => A y l k) (F x) (fderiv ℂ F x v) (fderiv ℂ F x w) := by
      change fderiv ℂ (fun y => (A (F y) l k).comp (fderiv ℂ F y)) x v w = _
      have hd := (hA l k).hasFDerivAt.comp x hF.differentiableAt.hasFDerivAt
      have hd' : fderiv ℂ (fun y => A (F y) l k) x =
          (fderiv ℂ (fun y => A y l k) (F x)).comp (fderiv ℂ F x) := hd.fderiv
      rw [fderiv_clm_comp (hAcomp l k) hF.fderiv.differentiableAt, hd']
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply]
    have hs : IsSymmSndFDerivAt ℂ F x := hF.contDiffAt.isSymmSndFDerivAt_of_omega
    ext l k
    simp only [rayCurv, Matrix.of_apply]
    rw [hAderiv l k v w, hAderiv l k w v, hs v w]
    simp only [rayPullbackConnection, ContinuousLinearMap.comp_apply]
    ring
  · have hpair (m : Matrix FixedTangent.Index FixedTangent.Index ℂ) (v w : MPt) :
        metricPair ((jacobian F x).transpose * m * jacobian F x) v w =
          metricPair m ((jacobian F x).mulVec v) ((jacobian F x).mulVec w) := by
      unfold metricPair
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hJac (i : FixedTangent.Index) :
        (jacobian F x).mulVec (Pi.single i 1) = fderiv ℂ F x (Pi.single i 1) :=
      LinearMap.toMatrix'_mulVec _ _
    ext i j
    let m := rayMetric A ξ Hm (F x)
    have hm := hpair m (Pi.single i 1) (Pi.single j 1)
    rw [hJac, hJac, hPair] at hm
    simpa only [metricPair, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
      pullback, rayMetric, Matrix.of_apply, hθ, Function.comp_apply, m] using hm

end ProjectiveTwistorEinsteinGerms.Cards
