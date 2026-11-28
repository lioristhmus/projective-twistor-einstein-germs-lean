module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Complex.Basic

/-!
# Actual analytic directional derivatives and ordered interchange

Derivatives are genuine Frechet derivatives in the existing norm. The line
derivative is identified explicitly. Completeness is only used in the scalar
codomain, and no differentiability or interchange witness is stored as data.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.DirectionalDerivatives

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def directional (v : E) (f : E → ℂ) (u : E) : ℂ := fderiv ℂ f u v

theorem analyticAt_directional {f : E → ℂ} {u : E} (h : AnalyticAt ℂ f u) (v : E) :
    AnalyticAt ℂ (directional v f) u :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f u)).comp
    (f := fderiv ℂ f) h.fderiv

theorem fderiv_directional {f : E → ℂ} {u : E} (h : AnalyticAt ℂ f u) (v w : E) :
    fderiv ℂ (directional v f) u w = fderiv ℂ (fderiv ℂ f) u w v := by
  change fderiv ℂ (fun x => fderiv ℂ f x v) u w = _
  rw [fderiv_clm_apply h.fderiv.differentiableAt (differentiableAt_const v)]
  simp

theorem directional_commute {f : E → ℂ} {u : E} (h : AnalyticAt ℂ f u) (v w : E) :
    directional v (directional w f) u = directional w (directional v f) u := by
  change fderiv ℂ (directional w f) u v = fderiv ℂ (directional v f) u w
  rw [fderiv_directional h, fderiv_directional h]
  have hf : ContDiffAt ℂ ω f u := h.contDiffAt
  exact hf.isSymmSndFDerivAt (by simp) v w

def iterDirectional : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v :: w, f => directional v (iterDirectional w f)

theorem directional_congr {f g : E → ℂ} {u : E} (v : E)
    (h : f =ᶠ[𝓝 u] g) : directional v f =ᶠ[𝓝 u] directional v g :=
  (h.fderiv (𝕜 := ℂ)).mono (fun _ he => congrArg (fun L : E →L[ℂ] ℂ => L v) he)

theorem iterDirectional_congr (w : List E) {f g : E → ℂ} {u : E}
    (h : f =ᶠ[𝓝 u] g) : iterDirectional w f =ᶠ[𝓝 u] iterDirectional w g := by
  induction w with
  | nil => exact h
  | cons v w ih => exact directional_congr v ih

theorem analyticAt_iterDirectional (w : List E) {f : E → ℂ} {u : E}
    (h : AnalyticAt ℂ f u) : AnalyticAt ℂ (iterDirectional w f) u := by
  induction w with
  | nil => exact h
  | cons v w ih => exact analyticAt_directional ih v

theorem directional_iterDirectional (w : List E) (v : E) {f : E → ℂ} {u : E}
    (h : AnalyticAt ℂ f u) :
    directional v (iterDirectional w f) u = iterDirectional w (directional v f) u := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
      change directional v (directional a (iterDirectional w f)) u =
        directional a (iterDirectional w (directional v f)) u
      rw [directional_commute (analyticAt_iterDirectional w h) v a]
      have he : directional v (iterDirectional w f) =ᶠ[𝓝 u] iterDirectional w (directional v f) :=
        h.eventually_analyticAt.mono (fun y hy => ih hy)
      exact congrArg (fun L : E →L[ℂ] ℂ => L a) (he.fderiv_eq (𝕜 := ℂ))

theorem hasDerivAt_affine_line (u v : E) :
    HasDerivAt (fun t : ℂ => u + t • v) v 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add u

theorem line_deriv_eq_directional {f : E → ℂ} {u : E} (h : AnalyticAt ℂ f u) (v : E) :
    deriv (fun t : ℂ => f (u + t • v)) 0 = directional v f u := by
  have hd := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_affine_line u v) (by simp)
  exact hd.deriv

end ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
