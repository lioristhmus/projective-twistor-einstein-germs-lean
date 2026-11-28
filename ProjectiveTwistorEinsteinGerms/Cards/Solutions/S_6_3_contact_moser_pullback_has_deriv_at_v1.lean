module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_contact_moser_pullback_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter

open scoped Topology Interval BigOperators

local notation "Covector" => (P9Pt →L[ℂ] ℂ)

private theorem contactMoserRate_apply
    (γ : P9Pt → Covector) (θ ν : ℂ) (field : P9Pt → P9Pt) (x : P9Pt)
    (unit : generationMoserPathForm γ θ x (PrescribedMoserField.basis 0) ≠ 0)
    (equation : ∀ w, generationMoserPathForm γ θ x w = 0 →
      formDeriv (generationMoserPathForm γ θ) x (field x) w = -(ν * γ x w))
    (v : P9Pt) :
    ν * γ x v + formDeriv (generationMoserPathForm γ θ) x (field x) v =
      contactMoserRate γ θ ν field x * generationMoserPathForm γ θ x v := by
  let α := generationMoserPathForm γ θ
  let e := PrescribedMoserField.basis 0
  let y := field x
  let L : Covector := ν • γ x + fderiv ℂ α x y -
    (ContinuousLinearMap.apply ℂ ℂ y).comp (fderiv ℂ α x)
  have hL (w : P9Pt) : L w = ν * γ x w + formDeriv α x y w := by
    simp only [L, formDeriv, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  let w := α x e • v - α x v • e
  have hw : α x w = 0 := by simp [w, mul_comm]
  have h0 : L w = 0 := by
    rw [hL, equation w hw, add_neg_cancel]
  have hcross : α x e * L v = α x v * L e := by
    apply sub_eq_zero.mp
    simpa only [w, map_sub, map_smul, smul_eq_mul] using h0
  change ν * γ x v + formDeriv α x y v =
    ((ν * γ x e + formDeriv α x y e) / α x e) * α x v
  rw [← hL v, ← hL e]
  field_simp [show α x e ≠ 0 from unit]
  linear_combination hcross

private theorem realTime_complexCovector_apply
    {f : ℝ → Covector} {g : ℝ → P9Pt} {df : Covector} {dg : P9Pt} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s (g s)) (df (g t) + f t dg) t := by
  have hp : HasDerivAt (fun s => (f s, g s)) (df,dg) t := by
    simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
  have h := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := P9Pt) (F := ℂ)).hasFDerivAt (f t,g t))
  have hd := (h.restrictScalars ℝ).comp_hasDerivAt t hp
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    IsBoundedBilinearMap.deriv_apply, add_comm] using hd

private theorem hasDerivAt_pathForm_alongCurve (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form)
    (γ : P9Pt → Covector) (θ : ℝ → ℂ) (ν : ℂ) (x : ℝ → P9Pt) (t : ℝ) (u : P9Pt)
    (hγ : DifferentiableAt ℂ γ (x t)) (hθ : HasDerivAt θ ν t) (hx : HasDerivAt x u t) :
    HasDerivAt (fun s => generationMoserPathForm γ (θ s) (x s))
      (fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) u + ν • γ (x t)) t := by
  have hFlat := (analyticAt_generationFlatModelForm (x t)).differentiableAt.hasFDerivAt
  have hF := (hFlat.restrictScalars ℝ).comp_hasDerivAt t hx
  have hG := (hγ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hx
  have hGroup := hF.fun_add (hθ.fun_smul hG)
  have hSpatial :
      fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) =
        fderiv ℂ k5AlphaCLM (x t) + θ t • fderiv ℂ γ (x t) :=
    (hFlat.fun_add (hγ.hasFDerivAt.fun_const_smul (c := θ t))).fderiv
  have hSlope : fderiv ℂ k5AlphaCLM (x t) u + (θ t • fderiv ℂ γ (x t) u + ν • γ (x t)) =
      fderiv ℂ (generationMoserPathForm γ (θ t)) (x t) u + ν • γ (x t) := by
    rw [hSpatial, _root_.add_apply, _root_.smul_apply]
    abel
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', generationMoserPathForm, hSlope] using hGroup

/-- The actual Moser pullback has the scalar derivative given by the
contact-line equation. The variation is the spatial derivative of the
initialized trajectory and satisfies its linearized ODE. -/
private theorem contactMoserPullback_hasDerivAt (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form)
    (γ : P9Pt → Covector) (θ : ℝ → ℂ) (ν : ℂ) (field : ℝ → P9Pt → P9Pt)
    (x : ℝ → P9Pt) (J : ℝ → P9Pt →L[ℂ] P9Pt)
    (t : ℝ) (v : P9Pt)
    (hγ : DifferentiableAt ℂ γ (x t)) (hθ : HasDerivAt θ ν t)
    (hx : HasDerivAt x (field t (x t)) t)
    (hY : DifferentiableAt ℂ (field t) (x t))
    (hJ : HasDerivAt (fun s => J s v) (fderiv ℂ (field t) (x t) (J t v)) t)
    (hHorizontal : ∀ᶠ u in 𝓝 (x t), generationMoserPathForm γ (θ t) u (field t u) = 0)
    (hUnit : generationMoserPathForm γ (θ t) (x t) (PrescribedMoserField.basis 0) ≠ 0)
    (hKernel : ∀ w, generationMoserPathForm γ (θ t) (x t) w = 0 →
      formDeriv (generationMoserPathForm γ (θ t)) (x t) (field t (x t)) w = -(ν * γ (x t) w)) :
    let β := fun s => generationMoserPathForm γ (θ s) (x s) (J s v)
    HasDerivAt β (contactMoserRate γ (θ t) ν (field t) (x t) * β t) t := by
  let α := generationMoserPathForm γ (θ t)
  have hαDiff : DifferentiableAt ℂ α (x t) :=
    (analyticAt_generationFlatModelForm (x t)).differentiableAt.fun_add
      (hγ.fun_const_smul (c := θ t))
  have hHorizD :
      (α (x t)) (fderiv ℂ (field t) (x t) (J t v)) +
        fderiv ℂ α (x t) (J t v) (field t (x t)) = 0 := by
    have h := hαDiff.hasFDerivAt.clm_apply hY.hasFDerivAt
    have he : (fun u => α u (field t u)) =ᶠ[𝓝 (x t)] fun _ => (0 : ℂ) := hHorizontal
    have ez := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0 : ℂ) (x t))
    have hv := congrArg (fun D : P9Pt →L[ℂ] ℂ => D (J t v)) ez
    simpa only [_root_.add_apply, _root_.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hv
  have hTime := (hasDerivAt_pathForm_alongCurve analyticAt_generationFlatModelForm) γ θ ν x t _ hγ hθ hx
  have hPull := realTime_complexCovector_apply hTime hJ
  refine hPull.congr_deriv ?_
  rw [← contactMoserRate_apply γ (θ t) ν (field t) (x t) hUnit hKernel (J t v)]
  change (fderiv ℂ α (x t) (field t (x t)) + ν • γ (x t)) (J t v) +
    α (x t) (fderiv ℂ (field t) (x t) (J t v)) =
      ν * γ (x t) (J t v) + formDeriv α (x t) (field t (x t)) (J t v)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, formDeriv]
  linear_combination hHorizD

/-- The card `T_6_3_contact_moser_pullback_has_deriv_at`. -/
theorem S_6_3_contact_moser_pullback_has_deriv_at_v1
    (card_h1 : T_6_3_analytic_at_generation_flat_model_form) :
    T_6_3_contact_moser_pullback_has_deriv_at := by
  unfold T_6_3_contact_moser_pullback_has_deriv_at
  intro γ θ ν field x J t v hγ hθ hx hY hJ hHorizontal hUnit hKernel
  exact @contactMoserPullback_hasDerivAt card_h1 γ θ ν field x J t v hγ hθ hx hY hJ hHorizontal hUnit hKernel

end ProjectiveTwistorEinsteinGerms.Cards
