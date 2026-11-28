module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_label_local_inverse_param
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

open scoped Topology

private theorem to7Implicit
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E₁ × E₂ → F} {f' : E₁ × E₂ →L[ℂ] F} {u : E₁ × E₂}
    (hf : HasStrictFDerivAt f f' u)
    (hinv : (f' ∘L ContinuousLinearMap.inr ℂ E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ DifferentiableAt ℂ ψ u.1 ∧
      ∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u := by
  obtain ⟨e, he⟩ := hinv
  let Ψ : (E₁ × E₂) ≃L[ℂ] (E₁ × F) :=
    (ContinuousLinearEquiv.refl ℂ E₁).skewProd e (f' ∘L ContinuousLinearMap.inl ℂ E₁ E₂)
  have hsplit : ∀ p : E₁ × E₂, f' p = e p.2 + f' (p.1, 0) := by
    intro p
    have h2 : e p.2 = f' (0, p.2) := by
      rw [← ContinuousLinearEquiv.coe_coe, he]
      rfl
    rw [h2, ← map_add f']
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hΨ : ((ContinuousLinearMap.fst ℂ E₁ E₂).prod f' : E₁ × E₂ →L[ℂ] E₁ × F) =
      (Ψ : E₁ × E₂ →L[ℂ] E₁ × F) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    exact hsplit p
  have hΦ : HasStrictFDerivAt (fun y : E₁ × E₂ => (y.1, f y)) (Ψ : E₁ × E₂ →L[ℂ] E₁ × F) u := by
    rw [← hΨ]
    exact hasStrictFDerivAt_fst.prodMk hf
  let g := hΦ.localInverse (fun y : E₁ × E₂ => (y.1, f y)) Ψ u
  have hg0 : g (u.1, f u) = u := hΦ.localInverse_apply_image
  have hgd : DifferentiableAt ℂ g (u.1, f u) := hΦ.to_localInverse.differentiableAt
  have hpair : Tendsto (fun x : E₁ => (x, f u)) (𝓝 u.1) (𝓝 (u.1, f u)) :=
    (continuous_id.prodMk continuous_const).tendsto u.1
  have hright : ∀ᶠ x in 𝓝 u.1, ((g (x, f u)).1, f (g (x, f u))) = (x, f u) :=
    hpair.eventually hΦ.eventually_right_inverse
  refine ⟨fun x => (g (x, f u)).2, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd hg0
  · exact (hgd.comp (f := fun x : E₁ => (x, f u)) u.1
      (differentiableAt_id.prodMk (differentiableAt_const _))).snd
  · filter_upwards [hright] with x hx
    have h1 : (g (x, f u)).1 = x := congrArg Prod.fst hx
    have h2 : f (g (x, f u)) = f u := congrArg Prod.snd hx
    calc f (x, (g (x, f u)).2) = f ((g (x, f u)).1, (g (x, f u)).2) := by rw [h1]
      _ = f u := h2

/-- K2 with parameters: the local inverse of the launch label, uniform in the amplitude. -/
private theorem to7_launchLabelLocalInverse_param {Y : ℂ → StoredRayTuple ℂ} (i : K5Chart) {r : ℝ}
    {q₀ : K5Dir} (hq₀ : ‖q₀‖ < r)
    (hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), q₀)))
    (atMark : ∀ q : K5Dir, ‖q‖ < r → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) :
    ∀ᶠ y : (ℂ × MPt) × K5Dir in 𝓝 (((0 : ℂ), (0 : MPt)), q₀),
      ∃ ψ : MPt → K5Dir, ψ y.1.2 = y.2 ∧ DifferentiableAt ℂ ψ y.1.2 ∧
        ∀ᶠ x in 𝓝 y.1.2, generationLaunchLabel (Y y.1.1) i x (ψ x) =
          generationLaunchLabel (Y y.1.1) i y.1.2 y.2 := by
  obtain ⟨f, hfdef⟩ : ∃ f : (ℂ × MPt) × K5Dir → ℂ × ℂ,
      f = fun y => generationLaunchLabel (Y y.1.1) i y.1.2 y.2 := ⟨_, rfl⟩
  have hρ : AnalyticAt ℂ (fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2)))
      (((0 : ℂ), (0 : MPt)), q₀) :=
    (AnalyticAt.comp (g := fun p : ℂ × MPt => p.1)
        (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_fst analyticAt_fst).prod
      ((AnalyticAt.comp (g := fun p : ℂ × MPt => p.2)
        (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_snd analyticAt_fst).prod
        analyticAt_snd)
  have hW' : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : (ℂ × MPt) × K5Dir => Y v.1.1 (.graphDirectionInverse i s) (v.1.2, v.2))
      (((0 : ℂ), (0 : MPt)), q₀) := fun s =>
    AnalyticAt.comp
      (g := fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      (f := fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2))) (hW s) hρ
  have hf : AnalyticAt ℂ f (((0 : ℂ), (0 : MPt)), q₀) := by
    rw [hfdef]
    exact ((hW' 0).neg).prod ((hW' 1).neg)
  have hδ : 0 < r - ‖q₀‖ := by linarith
  have hball : ∀ q ∈ Metric.ball q₀ (r - ‖q₀‖), ‖q‖ < r := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h2 : ‖q‖ - ‖q₀‖ ≤ ‖q - q₀‖ := norm_sub_norm_le q q₀
    linarith
  have hmark : (fun q : K5Dir => f (((0 : ℂ), (0 : MPt)), q)) =ᶠ[𝓝 q₀]
      ⇑(ContinuousLinearEquiv.finTwoArrow ℂ ℂ) := by
    filter_upwards [Metric.ball_mem_nhds q₀ hδ] with q hq
    simp only [hfdef, ContinuousLinearEquiv.finTwoArrow_apply]
    exact atMark q (hball q hq)
  have hd1 : HasFDerivAt (fun q : K5Dir => f (((0 : ℂ), (0 : MPt)), q))
      (ContinuousLinearEquiv.finTwoArrow ℂ ℂ : K5Dir →L[ℂ] ℂ × ℂ) q₀ :=
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).hasFDerivAt.congr_of_eventuallyEq hmark
  have hd2 : HasFDerivAt (fun q : K5Dir => f (((0 : ℂ), (0 : MPt)), q))
      (fderiv ℂ f (((0 : ℂ), (0 : MPt)), q₀) ∘L ContinuousLinearMap.inr ℂ (ℂ × MPt) K5Dir) q₀ :=
    hf.differentiableAt.hasFDerivAt.comp q₀
      (hasFDerivAt_prodMk_right ((0 : ℂ), (0 : MPt)) q₀)
  have hinv0 : (fderiv ℂ f (((0 : ℂ), (0 : MPt)), q₀) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × MPt) K5Dir).IsInvertible :=
    ⟨ContinuousLinearEquiv.finTwoArrow ℂ ℂ, hd1.unique hd2⟩
  have hcont : ContinuousAt
      (fun y : (ℂ × MPt) × K5Dir => fderiv ℂ f y ∘L ContinuousLinearMap.inr ℂ (ℂ × MPt) K5Dir)
      (((0 : ℂ), (0 : MPt)), q₀) :=
    hf.fderiv.continuousAt.clm_comp continuousAt_const
  filter_upwards [hf.eventually_analyticAt, hcont.eventually hinv0.eventually_nhds]
    with y hy hyinv
  obtain ⟨Ψ, hΨ0, hΨd, hΨ⟩ := to7Implicit hy.hasStrictFDerivAt hyinv
  have hΨd' : DifferentiableAt ℂ Ψ (y.1.1, y.1.2) := hΨd
  have hΨ' : ∀ᶠ e in 𝓝 (y.1.1, y.1.2), f (e, Ψ e) = f y := hΨ
  have hsl : Tendsto (fun x : MPt => (y.1.1, x)) (𝓝 y.1.2) (𝓝 (y.1.1, y.1.2)) :=
    (continuous_const.prodMk continuous_id).tendsto y.1.2
  refine ⟨fun x => Ψ (y.1.1, x), hΨ0, ?_, ?_⟩
  · exact hΨd'.comp (f := fun x : MPt => (y.1.1, x)) y.1.2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  · filter_upwards [hsl.eventually hΨ'] with x hx
    rw [hfdef] at hx
    exact hx

/-- The card `T_6_3_to7_launch_label_local_inverse_param`. -/
theorem S_6_3_to7_launch_label_local_inverse_param_v1 :
    T_6_3_to7_launch_label_local_inverse_param := by
  unfold T_6_3_to7_launch_label_local_inverse_param
  intro Y i r q₀ hq₀ hW atMark
  exact @to7_launchLabelLocalInverse_param Y i r q₀ hq₀ hW atMark

end ProjectiveTwistorEinsteinGerms.Cards
