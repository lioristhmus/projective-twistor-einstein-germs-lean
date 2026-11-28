module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicLocalInverse
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicInitializedFlow

open Set Filter Metric CharacteristicPhasePushforward CharacteristicLocalInverse
open scoped Topology

def initialCurve (M R : ℝ) (zeta : ℂ) : PhaseSpace :=
  (zeta,ActualScalarCharacteristicBounds.initialValue M R zeta)

def shiftedInitial (A a b M R : ℝ) (u : PhaseSpace) : PhaseSpace :=
  ((psi a b (initialCurve M R u.2)).1-(A : ℂ)*u.1,(psi a b (initialCurve M R u.2)).2)

def flow (A a b M R : ℝ) (u : PhaseSpace) : PhaseSpace :=
  xi a b (M : ℂ) (shiftedInitial A a b M R u)

theorem initialCurve_zero (M R : ℝ) : initialCurve M R 0 = (0,(M : ℂ)) := by
  simp [initialCurve,ActualScalarCharacteristicBounds.initialValue]

theorem initialCurve_analyticAt_zero (M R : ℝ) : AnalyticAt ℂ (initialCurve M R) 0 := by
  unfold initialCurve ActualScalarCharacteristicBounds.initialValue
  exact analyticAt_id.prod (analyticAt_const.div
    (analyticAt_const.sub (analyticAt_id.div_const (c := (R : ℂ)))) (by simp))

theorem shiftedInitial_zero (A a b M R : ℝ) : shiftedInitial A a b M R (0,0) = (0,(M : ℂ)) := by
  simp [shiftedInitial,initialCurve_zero,psi_zero_M]

theorem shiftedInitial_analyticAt_zero (A a b M R : ℝ) :
    AnalyticAt ℂ (shiftedInitial A a b M R) ((0,0) : PhaseSpace) := by
  have hp : AnalyticAt ℂ (psi a b) (initialCurve M R 0) := by
    rw [initialCurve_zero]
    exact psi_analyticAt_zero_M a b (M : ℂ)
  have hi : AnalyticAt ℂ (fun u : PhaseSpace => initialCurve M R u.2) (0,0) :=
    (initialCurve_analyticAt_zero M R).comp (f := fun u : PhaseSpace => u.2)
      (x := ((0,0) : PhaseSpace)) analyticAt_snd
  have hc : AnalyticAt ℂ (fun u : PhaseSpace => psi a b (initialCurve M R u.2)) (0,0) :=
    hp.comp (f := fun u : PhaseSpace => initialCurve M R u.2) (x := ((0,0) : PhaseSpace)) hi
  exact ((analyticAt_fst.comp hc).sub (analyticAt_const.mul analyticAt_fst)).prod (analyticAt_snd.comp hc)

theorem flow_analyticAt_zero (A a b M R : ℝ) : AnalyticAt ℂ (flow A a b M R) ((0,0) : PhaseSpace) := by
  have hx : AnalyticAt ℂ (xi a b (M : ℂ)) (shiftedInitial A a b M R (0,0)) := by
    rw [shiftedInitial_zero]
    exact xi_analyticAt_zero_M a b (M : ℂ)
  exact hx.comp (shiftedInitial_analyticAt_zero A a b M R)

/-- Differentiate the actual left inverse on its actual open source,then apply the proved pushforward. -/
theorem inverse_sends_constant_to_field (A a b : ℝ) (M : ℂ) (q : PhaseSpace)
    (ht : q ∈ (chart a b M).target) (hx : AnalyticAt ℂ (xi a b M) q)
    (hp : AnalyticAt ℂ (psi a b) (xi a b M q))
    (hpush : fderiv ℂ (psi a b) (xi a b M q)
      (ActualScalarCharacteristicField.vectorField A a b (xi a b M q)) = (-(A : ℂ),0)) :
    fderiv ℂ (xi a b M) q (-(A : ℂ),0) = ActualScalarCharacteristicField.vectorField A a b (xi a b M q) := by
  let x := xi a b M q
  have hs : x ∈ (chart a b M).source := (chart a b M).map_target ht
  have heq : (xi a b M ∘ psi a b) =ᶠ[𝓝 x] id := by
    filter_upwards [(chart a b M).open_source.mem_nhds hs] with y hy
    exact xi_psi a b M y hy
  have hid := (hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq heq
  have hxi : HasFDerivAt (xi a b M) (fderiv ℂ (xi a b M) q) (psi a b x) := by
    rw [psi_xi a b M q ht]
    exact hx.differentiableAt.hasFDerivAt
  have hc := hxi.comp x hp.differentiableAt.hasFDerivAt
  have hleft := hc.unique hid
  have hv := congrArg (fun L : PhaseSpace →L[ℂ] PhaseSpace =>
    L (ActualScalarCharacteristicField.vectorField A a b x)) hleft
  change fderiv ℂ (xi a b M) q
    (fderiv ℂ (psi a b) x (ActualScalarCharacteristicField.vectorField A a b x)) =
      ActualScalarCharacteristicField.vectorField A a b x at hv
  rw [hpush] at hv
  exact hv

theorem shiftedInitial_hasDerivAt_time (A a b M R : ℝ) (tau zeta : ℂ) :
    HasDerivAt (fun t => shiftedInitial A a b M R (t,zeta)) (-(A : ℂ),0) tau := by
  have h1 := ((hasDerivAt_id' tau).const_mul (A : ℂ)).const_sub
    (psi a b (initialCurve M R zeta)).1
  have h2 := hasDerivAt_const tau (psi a b (initialCurve M R zeta)).2
  simpa [shiftedInitial] using! (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt

theorem flow_hasDerivAt_time (A a b M R : ℝ) (tau zeta : ℂ)
    (ht : shiftedInitial A a b M R (tau,zeta) ∈ (chart a b (M : ℂ)).target)
    (hx : AnalyticAt ℂ (xi a b (M : ℂ)) (shiftedInitial A a b M R (tau,zeta)))
    (hp : AnalyticAt ℂ (psi a b) (flow A a b M R (tau,zeta)))
    (hpush : fderiv ℂ (psi a b) (flow A a b M R (tau,zeta))
      (ActualScalarCharacteristicField.vectorField A a b (flow A a b M R (tau,zeta))) = (-(A : ℂ),0)) :
    HasDerivAt (fun t => flow A a b M R (t,zeta))
      (ActualScalarCharacteristicField.vectorField A a b (flow A a b M R (tau,zeta))) tau := by
  have hphase := hx.differentiableAt.hasFDerivAt.comp_hasDerivAt tau
    (shiftedInitial_hasDerivAt_time A a b M R tau zeta)
  exact hphase.congr_deriv (inverse_sends_constant_to_field A a b (M : ℂ) _ ht hx hp hpush)

theorem flow_zero_time (A a b M R : ℝ) (zeta : ℂ)
    (hs : initialCurve M R zeta ∈ (chart a b (M : ℂ)).source) :
    flow A a b M R (0,zeta) = initialCurve M R zeta := by
  simpa only [flow,shiftedInitial,mul_zero,sub_zero,Prod.mk.eta] using
    xi_psi a b (M : ℂ) (initialCurve M R zeta) hs

/-- A common complex time/initial-point disk for the actually constructed initialized solution. -/
theorem actual_common_complex_time_flow (A a b M R : ℝ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ tau zeta : ℂ, ‖tau‖ < delta → ‖zeta‖ < delta →
      AnalyticAt ℂ (flow A a b M R) (tau,zeta) ∧
      HasDerivAt (fun t => flow A a b M R (t,zeta))
        (ActualScalarCharacteristicField.vectorField A a b (flow A a b M R (tau,zeta))) tau ∧
      flow A a b M R (0,zeta) = initialCurve M R zeta := by
  obtain ⟨epsilon,hepsilon,hdata⟩ := actual_inverse_target_neighborhood a b (M : ℂ)
  have hshift := shiftedInitial_analyticAt_zero A a b M R
  have hb : ∀ᶠ u in 𝓝 ((0,0) : PhaseSpace), shiftedInitial A a b M R u ∈ ball ((0,(M : ℂ)) : PhaseSpace) epsilon :=
    hshift.continuousAt (by simpa only [shiftedInitial_zero] using ball_mem_nhds ((0,(M : ℂ)) : PhaseSpace) hepsilon)
  have hc : ContinuousAt (fun u : PhaseSpace => initialCurve M R u.2) (0,0) :=
    ((initialCurve_analyticAt_zero M R).comp (f := fun u : PhaseSpace => u.2)
      (x := ((0,0) : PhaseSpace)) analyticAt_snd).continuousAt
  have hs : ∀ᶠ u in 𝓝 ((0,0) : PhaseSpace), initialCurve M R u.2 ∈ (chart a b (M : ℂ)).source :=
    hc (by simpa only [initialCurve_zero] using
      (chart a b (M : ℂ)).open_source.mem_nhds (chart_zero_mem_source a b (M : ℂ)))
  have hn : ∀ᶠ u in 𝓝 ((0,0) : PhaseSpace), shiftedInitial A a b M R u ∈
      ball ((0,(M : ℂ)) : PhaseSpace) epsilon ∧ AnalyticAt ℂ (shiftedInitial A a b M R) u ∧
      initialCurve M R u.2 ∈ (chart a b (M : ℂ)).source := by
    filter_upwards [hb,hshift.eventually_analyticAt,hs] with u hu ha hi
    exact ⟨hu,ha,hi⟩
  obtain ⟨delta,hdelta,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨delta,hdelta,?_⟩
  intro tau zeta htau hzeta
  have hu : ((tau,zeta) : PhaseSpace) ∈ ball ((0,0) : PhaseSpace) delta := by
    rw [mem_ball,dist_eq_norm]
    simpa [Prod.norm_def] using (max_lt_iff.mpr ⟨htau,hzeta⟩)
  rcases hsub hu with ⟨hball,hsa,hsource⟩
  rcases hdata _ hball with ⟨htarget,hxa,hpa,_hidentity,hfield⟩
  exact ⟨hxa.comp hsa,flow_hasDerivAt_time A a b M R tau zeta htarget hxa hpa (hfield A),
    flow_zero_time A a b M R zeta hsource⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicInitializedFlow
