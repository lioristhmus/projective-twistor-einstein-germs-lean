module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_analytic_at
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric

open scoped Topology

private theorem to7Clm_apply_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k (v k) : ι → ℂ) = v k • (Pi.single k 1 : ι → ℂ) := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  rw [h, map_smul, smul_eq_mul]

private theorem to7SlopeOuter_eq {ι : Type} [Fintype ι] [DecidableEq ι] (σ f : ℂ × (ι → ℂ) → ℂ)
    (A : ℂ × (ι → ℂ) → Matrix ι ι ℂ) (p : ℂ × (ι → ℂ)) :
    to7SlopeOuter σ f A p = ∑ k, (∑ l, (Matrix.transpose (A p))⁻¹ k l *
      fderiv ℂ (fun y => f (p.1, y)) p.2 (Pi.single l 1)) *
        fderiv ℂ (fun y => σ (p.1, y)) p.2 (Pi.single k 1) := by
  unfold to7SlopeOuter
  rw [to7Clm_apply_sum]
  rfl

private theorem to7PartialAnalytic {ι : Type} [Fintype ι] {F : ℂ × (ι → ℂ) → ℂ}
    {p₀ : ℂ × (ι → ℂ)} (hF : AnalyticAt ℂ F p₀) (v : ι → ℂ) :
    AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => fderiv ℂ (fun y => F (p.1, y)) p.2 v) p₀ := by
  have heq : (fun p : ℂ × (ι → ℂ) => fderiv ℂ F p ((0 : ℂ), v)) =ᶠ[𝓝 p₀]
      fun p => fderiv ℂ (fun y => F (p.1, y)) p.2 v := by
    filter_upwards [hF.eventually_analyticAt] with p hp
    have hd : DifferentiableAt ℂ F (p.1, p.2) := hp.differentiableAt
    have hc : HasFDerivAt (fun y => F (p.1, y))
        ((fderiv ℂ F (p.1, p.2)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))) p.2 :=
      hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [hc.fderiv]
    rfl
  refine AnalyticAt.congr ?_ heq
  have hl := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt (fderiv ℂ F p₀)
  exact AnalyticAt.comp (g := ⇑(ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)))
    (f := fderiv ℂ F) hl hF.fderiv

private theorem to7SlopeOuter_analyticAt {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ f : ℂ × (ι → ℂ) → ℂ} {A : ℂ × (ι → ℂ) → Matrix ι ι ℂ} {p₀ : ℂ × (ι → ℂ)}
    (hσ : AnalyticAt ℂ σ p₀) (hf : AnalyticAt ℂ f p₀)
    (hA : ∀ a b, AnalyticAt ℂ (fun p => A p a b) p₀) (hd : (A p₀).det ≠ 0) :
    AnalyticAt ℂ (to7SlopeOuter σ f A) p₀ := by
  have hT : ∀ a b, AnalyticAt ℂ (fun p => Matrix.transpose (A p) a b) p₀ := fun a b => hA b a
  have hTd : (Matrix.transpose (A p₀)).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hd
  have hInv := AnalyticMatrixInverse.analyticAt_inverse_component
    (fun p => Matrix.transpose (A p)) hT hTd
  have hfun : to7SlopeOuter σ f A = fun p => ∑ k, (∑ l, (Matrix.transpose (A p))⁻¹ k l *
      fderiv ℂ (fun y => f (p.1, y)) p.2 (Pi.single l 1)) *
        fderiv ℂ (fun y => σ (p.1, y)) p.2 (Pi.single k 1) :=
    funext fun p => to7SlopeOuter_eq σ f A p
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (Finset.analyticAt_fun_sum _ fun l _ =>
      (hInv k l).fun_mul (to7PartialAnalytic hf _)).fun_mul (to7PartialAnalytic hσ _)

/-- The card `T_6_3_to7_slope_outer_analytic_at`. -/
theorem S_6_3_to7_slope_outer_analytic_at_v1 :
    T_6_3_to7_slope_outer_analytic_at := by
  unfold T_6_3_to7_slope_outer_analytic_at
  intro ι x_2 x_3 σ f A p₀ hσ hf hA hd
  exact @to7SlopeOuter_analyticAt ι x_2 x_3 σ f A p₀ hσ hf hA hd

end ProjectiveTwistorEinsteinGerms.Cards
