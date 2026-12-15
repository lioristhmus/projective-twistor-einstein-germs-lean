module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_moving_rehit_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter Matrix
open scoped Topology

private theorem rehitGraphAngularAnalytic (f : ℂ → MPt → K5Dir → ℂ)
    (p₀ : ℂ × MPt × K5Dir)
    (hf : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => f p.1 p.2.1 p.2.2) p₀) (s : Fin 2) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (f p.1 p.2.1) p.2.2 (Pi.single s 1)) p₀ := by
  refine (((ContinuousLinearMap.apply ℂ ℂ
    ((0 : ℂ), (0 : MPt), (Pi.single s 1 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hline : HasFDerivAt (fun q : K5Dir => (p.1, p.2.1, q))
      ((0 : K5Dir →L[ℂ] ℂ).prod
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir))) p.2.2 :=
    (hasFDerivAt_const p.1 p.2.2).prodMk
      ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
  exact (congrArg (fun D : K5Dir →L[ℂ] ℂ => D (Pi.single s 1))
    (hp.differentiableAt.hasFDerivAt.comp p.2.2 hline).fderiv).symm

private theorem rehitGraphPositionAnalytic (f : ℂ → MPt → K5Dir → ℂ)
    (p₀ : ℂ × MPt × K5Dir)
    (hf : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => f p.1 p.2.1 p.2.2) p₀) (v : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun y => f p.1 y p.2.2) p.2.1 v) p₀ := by
  refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v, (0 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hline : HasFDerivAt (fun y : MPt => (p.1, y, p.2.2))
      ((0 : MPt →L[ℂ] ℂ).prod
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir))) p.2.1 :=
    (hasFDerivAt_const p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
  exact (congrArg (fun D : MPt →L[ℂ] ℂ => D v)
    (hp.differentiableAt.hasFDerivAt.comp p.2.1 hline).fderiv).symm

private theorem rehitJetAlong (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    {G H : ℂ × ℂ → ℂ} {τ : ℂ → ℂ}
    (hG : AnalyticAt ℂ G (0, τ 0)) (hH : AnalyticAt ℂ H (0, τ 0))
    (hτ : AnalyticAt ℂ τ 0)
    (hEq : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => G (ε, t)) = jetTrunc N (fun ε => H (ε, t))) :
    jetTrunc N (fun ε => G (ε, τ ε)) = jetTrunc N (fun ε => H (ε, τ ε)) := by
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hZero : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => G (ε, t) - H (ε, t)) = 0 := by
    have hLine : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hEq, hLine.eventually hG.eventually_analyticAt,
      hLine.eventually hH.eventually_analyticAt] with t ht hGt hHt
    have hAt : AnalyticAt ℂ (fun ε : ℂ => (ε, t)) 0 := analyticAt_id.prod analyticAt_const
    have hg : AnalyticAt ℂ (fun ε => G (ε, t)) 0 := hGt.comp_of_eq hAt rfl
    have hh : AnalyticAt ℂ (fun ε => H (ε, t)) 0 := hHt.comp_of_eq hAt rfl
    rw [hSub N hg hh, ht, sub_self]
  have hRes := hCal.2.1.2.2.2.2.2.2.2.2.1 N (fun p => G p - H p) τ (hG.fun_sub hH) hτ hZero
  have hCur : AnalyticAt ℂ (fun ε => (ε, τ ε)) 0 := analyticAt_id.prod hτ
  have hg : AnalyticAt ℂ (fun ε => G (ε, τ ε)) 0 := hG.comp_of_eq hCur rfl
  have hh : AnalyticAt ℂ (fun ε => H (ε, τ ε)) 0 := hH.comp_of_eq hCur rfl
  rw [hSub N hg hh] at hRes
  exact sub_eq_zero.mp hRes

set_option maxHeartbeats 800000 in
theorem S_9_7_stored_moving_rehit_incidence_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_stored_moving_rehit_incidence_v1 := by
  intro N C R L hC hRead hAn i z hz τ hDomain hτ0 hτ X Q
  let x := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2
  let q := fun p : ℂ × ℂ => ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2]
  let g := fun ε => R.lift.graph ε i
  let p₀ := ((0 : ℂ), (0 : ℂ))
  have hDom : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ R.rayDomain i z := hDomain
  have h0 : (0 : ℂ) ∈ R.rayDomain i z := mem_of_mem_nhds hDom
  obtain ⟨hX, hQ, _, hGraph, hM⟩ := hAn.2.2.2.1 i z (Or.inl hz) 0 h0
  have hx : AnalyticAt ℂ x p₀ := AnalyticAt.pi hX
  have hq : AnalyticAt ℂ q p₀ := by
    apply analyticAt_pi_iff.mpr
    intro s
    fin_cases s
    · exact analyticAt_fst.comp hQ
    · exact analyticAt_snd.comp hQ
  let J := fun p : ℂ × ℂ => (p.1, x p, q p)
  have hJ : AnalyticAt ℂ J p₀ := analyticAt_fst.prod (hx.prod hq)
  have hAtJ := hGraph.comp_of_eq hJ rfl
  have hAng (s : Fin 2) := (rehitGraphAngularAnalytic g (J p₀) hGraph s).comp_of_eq hJ rfl
  have hJet (s : Fin 5) : AnalyticAt ℂ (fun p => k5Jet1 (g p.1 (x p)) (q p) s) p₀ := by
    have hq0 := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt (q p₀) |>.comp hq
    have hq1 := (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt (q p₀) |>.comp hq
    fin_cases s
    · exact hAtJ.fun_sub (hq0.fun_mul (hAng 0))
    · exact hAng 0
    · exact hq0
    · exact (hAng 1).neg
    · exact hq1
  have hzOverlap : z ∈ C.overlap i i := by rwa [(hC.2.2.1 i).1]
  have hRay := hRead.2.2.1.2.2.2.2.2 i i z hzOverlap
  constructor
  · intro s
    let G := fun p : ℂ × ℂ => k5Jet1 (g p.1 (x p)) (q p) s
    have hG : AnalyticAt ℂ G (0, τ 0) := by rw [hτ0]; exact hJet s
    have hEq : ∀ᶠ t in 𝓝 (τ 0),
        jetTrunc N (fun ε => G (ε, t)) = jetTrunc N (fun _ => z s) := by
      rw [hτ0]
      exact hDom.mono fun t ht => hRay.2.2.1 t ht s
    have he := rehitJetAlong hCal N hG (H := fun _ => z s) analyticAt_const hτ hEq
    exact he.trans (hCal.1.2.2.1 N (z s))
  · intro v
    let G := fun p : ℂ × ℂ => metricPair (R.lift.auxMetric p.1 (x p))
      (deriv (R.lift.rayPoint p.1 i z) p.2) v
    let H := fun p : ℂ × ℂ => fderiv ℂ (fun y => g p.1 y (q p)) (x p) v
    have hH : AnalyticAt ℂ H p₀ :=
      (rehitGraphPositionAnalytic g (J p₀) hGraph v).comp_of_eq hJ rfl
    have hVel (a : Index) :
        AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 a) p₀ := by
      refine (hCal.2.1.2.1 (hX a)).congr ?_
      filter_upwards [hx.eventually_analyticAt] with p hp
      have hLine : AnalyticAt ℂ (fun t : ℂ => (p.1, t)) p.2 := analyticAt_const.prod analyticAt_id
      have hA := (hp.comp_of_eq hLine rfl).differentiableAt.hasDerivAt
      exact ((ContinuousLinearMap.proj (R := ℂ) a).hasFDerivAt.comp_hasDerivAt p.2 hA).deriv
    have hMX (a b : Index) :
        AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.auxMetric p.1 (x p) a b) p₀ :=
      (hM a b).comp_of_eq (analyticAt_fst.prod hx) rfl
    have hG : AnalyticAt ℂ G p₀ := by
      unfold G metricPair dotProduct Matrix.mulVec
      exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hVel a).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hMX a b).fun_mul analyticAt_const)
    have hGτ : AnalyticAt ℂ G (0, τ 0) := by rw [hτ0]; exact hG
    have hHτ : AnalyticAt ℂ H (0, τ 0) := by rw [hτ0]; exact hH
    have hEq : ∀ᶠ t in 𝓝 (τ 0),
        jetTrunc N (fun ε => G (ε, t)) = jetTrunc N (fun ε => H (ε, t)) := by
      rw [hτ0]
      exact hDom.mono fun t ht => hRay.2.2.2.1 t ht v
    change jetTrunc N (fun ε => G (ε, τ ε)) = jetTrunc N (fun ε => H (ε, τ ε))
    exact rehitJetAlong hCal N (G := G) (H := H) (τ := τ) hGτ hHτ hτ hEq

end ProjectiveTwistorEinsteinGerms.Cards

end
