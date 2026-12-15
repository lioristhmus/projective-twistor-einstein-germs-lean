module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_rehit_moser_inverse_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

theorem S_9_7_stored_rehit_moser_inverse_window_v1_v1
    (hInverse : T_6_2_compact_parameter_inverse) : T_9_7_stored_rehit_moser_inverse_window_v1 := by
  intro P D Y α H i z M I Z hOpen hz hH0 hH hM hI hPres
  have hPresMem : (0 : ℂ) ∈ {ε | IsPrescribedMoser P (α ε) D (Y ε)} :=
    mem_of_mem_nhds hPres
  have hLeft : ∀ᶠ w in 𝓝 z, I 0 (M 0 w) = w := by
    obtain ⟨_, _, hm⟩ := (show IsPrescribedMoser P (α 0) D (Y 0) from hPresMem)
    have hn : ∀ᶠ w in 𝓝 z, w ∈ D.chart i := hOpen.mem_nhds hz
    exact hn.mono fun w hw => (hm i w hw).2.2.1
  have hzInv : z ∈ {w | I 0 (M 0 w) = w} := mem_of_mem_nhds hLeft
  have hZ0 : Z 0 z = z := by
    change I 0 (H 0 i z) = z
    rw [hH0]
    exact hzInv
  have hM0 : AnalyticAt ℂ (M 0) z := hM.comp_of_eq
    (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : P9Pt => ((0 : ℂ), w)) z) rfl
  have hI0 : AnalyticAt ℂ (I 0) (M 0 z) := hI.comp_of_eq
    (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : P9Pt => ((0 : ℂ), w)) (M 0 z)) rfl
  let L := fderiv ℂ (M 0) z
  have hComp := hI0.differentiableAt.hasFDerivAt.comp z hM0.differentiableAt.hasFDerivAt
  have hLoc : I 0 ∘ M 0 =ᶠ[𝓝 z] id := hLeft
  have hId := (hComp.congr_of_eventuallyEq hLoc.symm).unique (hasFDerivAt_id z)
  have hAct (v : P9Pt) : fderiv ℂ (I 0) (M 0 z) (L v) = v :=
    congrArg (fun B : P9Pt →L[ℂ] P9Pt => B v) hId
  have hInj : Function.Injective L := fun u v h =>
    (hAct u).symm.trans ((congrArg (fderiv ℂ (I 0) (M 0 z)) h).trans (hAct v))
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hInj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  have hDeriv : HasFDerivAt (M 0) (e : P9Pt →L[ℂ] P9Pt) z := by
    rw [show (e : P9Pt →L[ℂ] P9Pt) = L from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hM0.differentiableAt.hasFDerivAt
  let C : Set (ℂ × P9Pt) := {(0, z)}
  have hC : IsCompact C := isCompact_singleton
  have hCI : InjOn (fun p : ℂ × P9Pt => (p.1, M p.1 p.2)) C := by
    intro p hp q hq _
    have hp0 : p = (0, z) := hp
    have hq0 : q = (0, z) := hq
    exact hp0.trans hq0.symm
  have hCA : ∀ p ∈ C, AnalyticAt ℂ (fun p : ℂ × P9Pt => M p.1 p.2) p := by
    intro p hp
    have hp0 : p = (0, z) := hp
    rwa [hp0]
  have hCD : ∀ p ∈ C, ∃ l : P9Pt ≃L[ℂ] P9Pt,
      HasFDerivAt (fun w => M p.1 w) (l : P9Pt →L[ℂ] P9Pt) p.2 := by
    intro p hp
    have hp0 : p = (0, z) := hp
    rw [hp0]
    exact ⟨e, hDeriv⟩
  obtain ⟨U, V, J, _, hCU, hVo, hCV, _, hJLeft, hJRight, hJA⟩ :=
    hInverse (fun p : ℂ × P9Pt => M p.1 p.2) C hC hCI hCA hCD
  have hV0 : (0, M 0 z) ∈ V := hCV (Set.mem_image_of_mem _ (show (0, z) ∈ C from rfl))
  have hJ0 : J (0, M 0 z) = z := hJLeft (0, z) (hCU rfl)
  let F := fun p : ℂ × P9Pt => (p.1, H p.1 i p.2)
  have hF : AnalyticAt ℂ F (0, z) := analyticAt_fst.prod hH
  have hF0 : F (0, z) = (0, M 0 z) := by simp [F, hH0]
  have hZ : AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) :=
    hI.comp_of_eq hF hF0
  have hJF : AnalyticAt ℂ (fun p : ℂ × P9Pt => J (F p)) (0, z) :=
    (hJA (0, M 0 z) hV0).comp_of_eq hF hF0
  have hOpenNear : ∀ᶠ p in 𝓝 ((0 : ℂ), z), J (F p) ∈ D.chart i := by
    have hD : ∀ᶠ w in 𝓝 (J (F (0, z))), w ∈ D.chart i := by
      rw [hF0, hJ0]
      exact hOpen.mem_nhds hz
    exact hJF.continuousAt.eventually hD
  have hVNode : ∀ᶠ p in 𝓝 ((0 : ℂ), z), F p ∈ V := by
    have hN : ∀ᶠ w in 𝓝 (F (0, z)), w ∈ V := by rw [hF0]; exact hVo.mem_nhds hV0
    exact hF.continuousAt.eventually hN
  have hFirst : ContinuousAt (fun p : ℂ × P9Pt => p.1) (0, z) := continuous_fst.continuousAt
  have hJoint : ∀ᶠ p in 𝓝 ((0 : ℂ), z), Z p.1 p.2 ∈ D.chart i ∧
      H p.1 i p.2 = M p.1 (Z p.1 p.2) := by
    filter_upwards [hOpenNear, hVNode, hFirst.eventually hPres] with p hO hV hPr
    have he : M p.1 (J (F p)) = H p.1 i p.2 := hJRight (F p) hV
    obtain ⟨_, _, hp⟩ := hPr
    have hp' : I p.1 (M p.1 (J (F p))) = J (F p) := (hp i (J (F p)) hO).2.2.1
    rw [he] at hp'
    change Z p.1 p.2 = J (F p) at hp'
    rw [hp']
    exact ⟨hO, he.symm⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
  obtain ⟨E₀, hE, W₀, hW, hEW⟩ := hJoint
  have hzW := mem_of_mem_nhds hW
  refine ⟨hZ0, hZ, ?_⟩
  exact hE.mono fun ε hε => ⟨(hEW hε hzW).1, hW.mono fun w hw => (hEW hε hw).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
