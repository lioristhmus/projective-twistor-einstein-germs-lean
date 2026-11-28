module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On an open neighborhood `V` of the mark where the hypotheses hold, the scalar components of
`ξ`, of `θ(u)` (using that `y ↦ ∂_u ξ_l(y)` is holomorphic, `T_holo_partial_differentiable`) and of
`rayMetric` are holomorphic on `V`; holomorphic scalar functions on an open set are `C^n`
(`T_holo_contDiffOn`) and analytic (`T_holo_osgood`). -/
theorem S_4_3_frame_regularity_v1 (hC : T_holo_contDiffOn) (hO : T_holo_osgood)
    (hP : T_holo_partial_differentiable) : T_4_3_frame_regularity := by
  intro A ξ Hm h
  obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 h
  have hξl : ∀ l, DifferentiableOn ℂ (fun y => ξ y l) V := fun l y hy =>
    (differentiableAt_pi.1 (hV y hy).1 l).differentiableWithinAt
  have hAu : ∀ l k (u : MPt), DifferentiableOn ℂ (fun y => A y l k u) V := fun l k u y hy =>
    (((hV y hy).2.1 l k).clm_apply (differentiableAt_const u)).differentiableWithinAt
  have hHm : ∀ k l, DifferentiableOn ℂ (fun y => Hm y k l) V := fun k l y hy =>
    ((hV y hy).2.2 k l).differentiableWithinAt
  have hθ : ∀ (u : MPt) (l : Fin 6), DifferentiableOn ℂ (fun y => rayTheta A ξ y u l) V := by
    intro u l
    have hg : DifferentiableOn ℂ
        (fun y => fderiv ℂ (fun y' => ξ y' l) y u + ∑ k, A y l k u * ξ y k) V :=
      (hP MPt V (fun y => ξ y l) u hVo (hξl l)).fun_add
        (DifferentiableOn.fun_sum fun k _ => (hAu l k u).fun_mul (hξl k))
    refine hg.congr fun y hy => ?_
    show fderiv ℂ ξ y u l + ∑ k, A y l k u * ξ y k =
      fderiv ℂ (fun y' => ξ y' l) y u + ∑ k, A y l k u * ξ y k
    rw [fderiv_apply (hV y hy).1 l]
    rfl
  have hcd : ∀ f : MPt → ℂ, DifferentiableOn ℂ f V → ∀ x ∈ V, ContDiffAt ℂ 2 f x := by
    intro f hf x hx
    have h2 : ContDiffOn ℂ ((2 : ℕ) : WithTop ℕ∞) f V := hC MPt V f hVo hf 2
    exact_mod_cast h2.contDiffAt (hVo.mem_nhds hx)
  have hmet : ∀ a b, DifferentiableOn ℂ (fun y => rayMetric A ξ Hm y a b) V := by
    intro a b
    simp only [rayMetric, Matrix.of_apply, bundleForm, dotProduct, Matrix.mulVec]
    exact DifferentiableOn.fun_sum fun r _ => (hθ _ r).fun_mul
      (DifferentiableOn.fun_sum fun s _ => (hHm r s).fun_mul (hθ _ s))
  refine ⟨?_, fun a b => hO MPt V _ hVo (hmet a b) 0 h0V⟩
  filter_upwards [hVo.mem_nhds h0V] with x hx
  have hθx : ∀ u, ContDiffAt ℂ 2 (fun y => rayTheta A ξ y u) x := fun u =>
    contDiffAt_pi.2 fun l => hcd _ (hθ u l) x hx
  exact ⟨contDiffAt_pi.2 fun l => hcd _ (hξl l) x hx, hθx,
    fun a b => (hmet a b).differentiableAt (hVo.mem_nhds hx),
    fun w => (hθx w).differentiableAt two_ne_zero⟩

end ProjectiveTwistorEinsteinGerms.Cards
