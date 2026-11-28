module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_trajectory_variation
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

private theorem moserPrimitivePath_hasDerivAt (initial : Segment) (A B : MoserPath) (u : P9Pt)
    (h : A = ContinuousMap.const Segment u + moserPrimitiveFrom initial B)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => A (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      (B (Set.projIcc (0 : ℝ) 1 zero_le_one t)) t := by
  let b := fun s => B (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hb : Continuous b := B.continuous.comp continuous_projIcc
  have hd := (((hb.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt).sub_const
    (∫ s in (0 : ℝ)..(initial : ℝ), b s)).const_add u
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [Set.projIcc_of_mem zero_le_one hs]
  exact congrArg (fun X : MoserPath => X (⟨s,hs⟩ : Segment)) h

private theorem moserEvaluatedPath_hasFDerivAt
    {A : P9Pt → MoserPath} {D : P9Pt →L[ℂ] MoserPath} {x : P9Pt}
    (h : HasFDerivAt A D x) (s : Segment) :
    HasFDerivAt (fun w => A w s) ((ContinuousMap.evalCLM ℂ s).comp D) x := by
  let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s
  have he (v : MoserPath) : ev v = v s := rfl
  simpa only [he, Function.comp_def] using (ev.hasFDerivAt.comp x h)

set_option maxHeartbeats 900000 in
/-- Differentiate the actual primitive equation of the analytic trajectory
with respect to its initial condition. The same time evaluation of the
spatial Fréchet derivative solves the variational ODE. -/
private theorem analyticMoserTrajectory_variation
    (Φ V : P9Pt → MoserPath) (Y : ℝ → P9Pt → P9Pt) (initial : Segment) (x : P9Pt)
    (hΦ : DifferentiableAt ℂ Φ x) (hV : DifferentiableAt ℂ V x)
    (hEq : ∀ᶠ w in 𝓝 x, Φ w = ContinuousMap.const Segment w + moserPrimitiveFrom initial (V w) ∧
      ∀ t : Segment, V w t = Y (t : ℝ) (Φ w t))
    (hY : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ (Y t) (Φ x (Set.projIcc (0 : ℝ) 1 zero_le_one t))) :
    let flow := fun t w => Φ w (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    let J := fun t => fderiv ℂ (flow t) x
    flow (initial : ℝ) x = x ∧ J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => flow s x) (Y t (flow t x)) t ∧
        ∀ v : P9Pt, HasDerivAt (fun s => J s v) (fderiv ℂ (Y t) (flow t x) (J t v)) t := by
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let flow := fun t w => Φ w (clip t)
  let J := fun t => fderiv ℂ (flow t) x
  let DΦ := fderiv ℂ Φ x
  let DV := fderiv ℂ V x
  let prim := moserPrimitiveFrom initial
  have hInit : flow (initial : ℝ) =ᶠ[𝓝 x] fun w => w := by
    filter_upwards [hEq] with w hw
    have he : clip (initial : ℝ) = initial := Set.projIcc_of_mem zero_le_one initial.2
    change Φ w (clip (initial : ℝ)) = w
    rw [he, hw.1]
    change w + (VolterraPrimitive.primitiveCLM (V w) initial -
      VolterraPrimitive.primitiveCLM (V w) initial) = w
    rw [sub_self, add_zero]
  have hInitD : J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt := by
    have he := (hInit.fderiv (𝕜 := ℂ)).self_of_nhds
    change fderiv ℂ (flow (initial : ℝ)) x = fderiv ℂ id x at he
    rw [(hasFDerivAt_id (𝕜 := ℂ) x).fderiv] at he
    exact he
  refine ⟨hInit.self_of_nhds,hInitD,?_⟩
  have hDerivative : DΦ = constantMoserPath + prim.comp DV := by
    have h := constantMoserPath.hasFDerivAt.fun_add (prim.hasFDerivAt.comp x hV.hasFDerivAt)
    have eq : Φ =ᶠ[𝓝 x] (fun w => constantMoserPath w + prim (V w)) := hEq.mono fun _ h => h.1
    exact (h.congr_of_eventuallyEq eq).fderiv
  have hPath (v : P9Pt) : DΦ v = ContinuousMap.const Segment v + prim (DV v) := by
    rw [hDerivative, _root_.add_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hEval (s : ℝ) (v : P9Pt) : J s v = (DΦ v) (clip s) :=
    congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v)
      (moserEvaluatedPath_hasFDerivAt hΦ.hasFDerivAt (clip s)).fderiv
  intro t ht
  have hCurrent := hEq.self_of_nhds
  have hclip : (clip t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht))
  refine ⟨?_,?_⟩
  · have h := moserPrimitivePath_hasDerivAt initial (Φ x) (V x) x hCurrent.1 t ht
    rwa [hCurrent.2 (clip t), hclip] at h
  · intro v
    have he : (fun w => V w (clip t)) =ᶠ[𝓝 x] fun w => Y t ((flow t) w) := by
      filter_upwards [hEq] with w hw
      rw [hw.2 (clip t), hclip]
    have hd := (hY t ht).hasFDerivAt.comp x
      (moserEvaluatedPath_hasFDerivAt hΦ.hasFDerivAt (clip t))
    have hd' := (moserEvaluatedPath_hasFDerivAt hV.hasFDerivAt (clip t)).unique
      (hd.congr_of_eventuallyEq he)
    have hDv : DV v (clip t) = fderiv ℂ (Y t) ((flow t) x) (J t v) := by
      have he := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hd'
      change DV v (clip t) = fderiv ℂ (Y t) (flow t x) (DΦ v (clip t)) at he
      rwa [← hEval t v] at he
    have h := (moserPrimitivePath_hasDerivAt initial (DΦ v) (DV v) v (hPath v) t ht).congr_deriv hDv
    exact h.congr_of_eventuallyEq (Eventually.of_forall (fun s => hEval s v))

/-- The card `T_6_3_analytic_moser_trajectory_variation`. -/
theorem S_6_3_analytic_moser_trajectory_variation_v1 :
    T_6_3_analytic_moser_trajectory_variation := by
  unfold T_6_3_analytic_moser_trajectory_variation
  intro Φ V Y initial x hΦ hV hEq hY
  exact @analyticMoserTrajectory_variation Φ V Y initial x hΦ hV hEq hY

end ProjectiveTwistorEinsteinGerms.Cards
