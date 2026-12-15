module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_rehit_incidence_observations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem incidence_partial_snd_analytic {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {f : E × F → G} {p₀ : E × F} (hf : AnalyticAt ℂ f p₀) (v : F) :
    AnalyticAt ℂ (fun p : E × F => fderiv ℂ (fun y => f (p.1, y)) p.2 v) p₀ := by
  have h1 : AnalyticAt ℂ (fun p : E × F => fderiv ℂ f p ((0 : E), v)) p₀ :=
    ((ContinuousLinearMap.apply ℂ G ((0 : E), v)).analyticAt _).comp hf.fderiv
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hd : HasFDerivAt (fun y => f (p.1, y))
      ((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ E F)) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [hd.fderiv]; rfl

private theorem incidence_jet1_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E × K5Dir → ℂ} {p₀ : E × K5Dir} (hG : AnalyticAt ℂ G p₀) (m : Fin 5) :
    AnalyticAt ℂ (fun p : E × K5Dir => k5Jet1 (fun q => G (p.1, q)) p.2 m) p₀ := by
  have hd0 := incidence_partial_snd_analytic hG (Pi.single 0 1)
  have hd1 := incidence_partial_snd_analytic hG (Pi.single 1 1)
  have hq0 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 0) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp analyticAt_snd
  have hq1 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 1) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp analyticAt_snd
  fin_cases m
  · exact hG.fun_sub (hq0.fun_mul hd0)
  · exact hd0
  · exact hq0
  · exact hd1.neg
  · exact hq1

theorem S_9_7_actual_rehit_incidence_observations_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1)
    (hComp : T_6_jet_multivariate_comp_congruent) :
    T_9_7_actual_rehit_incidence_observations_v1 := by
  intro N P Λ C D L A R i z τ X q a hContact hRead hAnalytic hSelected hLift hTransport hz hτ hτ₀
  have hRaySet := hSelected i z hz
  have hTimeNear : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ R.rayDomain i z :=
    hRaySet.1.mem_nhds hRaySet.2.2.1
  let Xᵣ := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2
  let Qᵣ := fun p : ℂ × ℂ => ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2]
  let g := fun p : (ℂ × MPt) × K5Dir => R.lift.graph p.1.1 i p.1.2 p.2
  let Obs := fun m (p : ℂ × ℂ) => k5Jet1 (R.lift.graph p.1 i (Xᵣ p)) (Qᵣ p) m
  have hEval : z ∈ readoutRayEvalBase C i := Or.inl hz
  obtain ⟨hRX, hRQ, _, hG, _⟩ := hAnalytic.2.2.2.1 i z hEval 0 hRaySet.2.2.1
  have hXᵣ : AnalyticAt ℂ Xᵣ (0, 0) := AnalyticAt.pi hRX
  have hQᵣ : AnalyticAt ℂ Qᵣ (0, 0) := by
    apply AnalyticAt.pi
    intro m
    fin_cases m
    · exact analyticAt_fst.comp hRQ
    · exact analyticAt_snd.comp hRQ
  let embed := fun p : (ℂ × MPt) × K5Dir => (p.1.1, p.1.2, p.2)
  have hEmbed : AnalyticAt ℂ embed ((0, Xᵣ (0, 0)), Qᵣ (0, 0)) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hgAt : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => R.lift.graph u.1 i u.2.1 u.2.2)
      (embed ((0, Xᵣ (0, 0)), Qᵣ (0, 0))) := hG
  have hGᵣ : AnalyticAt ℂ g ((0, Xᵣ (0, 0)), Qᵣ (0, 0)) := hgAt.comp hEmbed
  have hτLine : AnalyticAt ℂ (fun ε : ℂ => (ε, τ ε)) 0 := analyticAt_id.prod hτ
  have hXcurve : AnalyticAt ℂ (fun ε => Xᵣ (ε, τ ε)) 0 := by
    have h : AnalyticAt ℂ Xᵣ (0, τ 0) := by rwa [hτ₀]
    exact h.comp (f := fun ε : ℂ => (ε, τ ε)) hτLine
  have hQcurve : AnalyticAt ℂ (fun ε => Qᵣ (ε, τ ε)) 0 := by
    have h : AnalyticAt ℂ Qᵣ (0, τ 0) := by rwa [hτ₀]
    exact h.comp (f := fun ε : ℂ => (ε, τ ε)) hτLine
  have hXeq : (fun ε => Xᵣ (ε, τ ε)) = X := by
    funext ε
    have h := congrArg (fun L' : RawSourceOpticalLift => L'.rayPoint ε i z (τ ε)) hLift.symm
    exact h
  have hX : AnalyticAt ℂ X 0 := hXeq ▸ hXcurve
  have hDiag : z ∈ C.overlap i i := by
    rw [(hContact.2.2.1 i).1]
    exact hz
  have hFixed := (hRead.2.2.1.2.2.2.2.2 i i z hDiag).2.2.1
  have hMove (m : Fin 5) :
      jetTrunc N (fun ε => Obs m (ε, τ ε)) = algebraMap ℂ (JetAlgebra N) (z m) := by
    let path := fun p : ℂ × ℂ => ((p.1, Xᵣ p), Qᵣ p)
    have hPath : AnalyticAt ℂ path (0, 0) := (analyticAt_fst.prod hXᵣ).prod hQᵣ
    have hIncAnalytic : AnalyticAt ℂ
        (fun p : (ℂ × MPt) × K5Dir => k5Jet1 (fun q => g (p.1,q)) p.2 m) (path (0,0)) :=
      incidence_jet1_analytic hGᵣ m
    have hAO : AnalyticAt ℂ (Obs m) (0, 0) := hIncAnalytic.comp hPath
    have hTime : ∀ᶠ t in 𝓝 (τ 0), t ∈ R.rayDomain i z := by rwa [hτ₀]
    have hZero : ∀ᶠ t in 𝓝 (τ 0), jetTrunc N (fun ε => Obs m (ε, t) - z m) = 0 := by
      have embed : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0) := continuousAt_const.prodMk continuousAt_id
      have hAt : AnalyticAt ℂ (Obs m) (0, τ 0) := by rwa [hτ₀]
      filter_upwards [hTime, embed.tendsto.eventually hAt.eventually_analyticAt] with t ht hAtT
      have ha : AnalyticAt ℂ (fun ε => Obs m (ε, t)) 0 :=
        hAtT.comp (f := fun ε : ℂ => (ε, t)) (analyticAt_id.prod analyticAt_const)
      have hconst : AnalyticAt ℂ (fun _ : ℂ => z m) 0 := analyticAt_const
      exact (hCal.1.2.2.2.2.2.2.2.2.1 N ha hconst).trans (sub_eq_zero.mpr (hFixed t ht m))
    have hAt : AnalyticAt ℂ (fun p => Obs m p - z m) (0, τ 0) := by
      rw [hτ₀]
      exact hAO.fun_sub analyticAt_const
    have hSub := hCal.2.1.2.2.2.2.2.2.2.2.1 N _ τ hAt hτ hZero
    have hAnMove : AnalyticAt ℂ (fun ε => Obs m (ε, τ ε)) 0 := by
      have h : AnalyticAt ℂ (Obs m) (0, τ 0) := by rwa [hτ₀]
      exact h.comp (f := fun ε : ℂ => (ε, τ ε)) hτLine
    have hconst : AnalyticAt ℂ (fun _ : ℂ => z m) 0 := analyticAt_const
    exact (sub_eq_zero.mp ((hCal.1.2.2.2.2.2.2.2.2.1 N hAnMove hconst).symm.trans hSub)).trans
      (hCal.1.2.2.1 N (z m))
  have hAngle :
      jetTruncVec N (fun ε => Qᵣ (ε, τ ε)) = jetTruncVec N (fun _ => q) := by
    funext m
    fin_cases m
    · exact (hMove 2).trans (hCal.1.2.2.1 N (z 2)).symm
    · exact (hMove 4).trans (hCal.1.2.2.1 N (z 4)).symm
  have hGraphObs (m : Fin 5) :
      AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (R.lift.graph u.1 i (Xᵣ (u.1, τ u.1))) u.2 m)
        (0, Qᵣ (0, τ 0)) := by
    rw [hτ₀]
    let proj : ℂ × K5Dir → ℂ := Prod.fst
    have hProj : AnalyticAt ℂ proj (0, Qᵣ (0, 0)) := analyticAt_fst
    have hCurve : AnalyticAt ℂ (fun ε => Xᵣ (ε, τ ε)) (proj (0, Qᵣ (0, 0))) := hXcurve
    have hXOnPhase : AnalyticAt ℂ (fun u : ℂ × K5Dir => Xᵣ (u.1, τ u.1)) (0, Qᵣ (0, 0)) :=
      hCurve.comp hProj
    have hA : AnalyticAt ℂ (fun u : ℂ × K5Dir => ((u.1, Xᵣ (u.1, τ u.1)), u.2)) (0, Qᵣ (0, 0)) :=
      (analyticAt_fst.prod hXOnPhase).prod analyticAt_snd
    have hB : ((fun u : ℂ × K5Dir => ((u.1, Xᵣ (u.1, τ u.1)), u.2)) (0, Qᵣ (0, 0))) =
        ((0, Xᵣ (0, 0)), Qᵣ (0, 0)) := by
      change ((0, Xᵣ (0, τ 0)), Qᵣ (0, 0)) = _
      rw [hτ₀]
    exact (incidence_jet1_analytic hGᵣ m).comp_of_eq hA hB
  refine ⟨hX, ?_, ?_⟩
  · intro m
    let ObsQ := fun u : ℂ × K5Dir => k5Jet1 (R.lift.graph u.1 i (Xᵣ (u.1, τ u.1))) u.2 m
    have hd := hComp (Fin 2) N ObsQ ObsQ _ _ hQcurve analyticAt_const (hGraphObs m) (hGraphObs m)
      (Filter.Eventually.of_forall fun _ => rfl) hAngle
    rw [← hXeq]
    exact hd.symm.trans (hMove m)
  · obtain ⟨_, _, _, _, _, _, _, _, hHit, _⟩ := hTransport.2.2.2.2.2 i z hz
    have h0 : (fun ε => hitBase (P.physicalChart i) (L.chartToPhysical ε i z) a) = fun _ => 0 := by
      funext ε
      simp [a, hitBase]
    exact (hHit a).trans (by rw [h0]; exact hCal.1.2.2.2.1 N)

end ProjectiveTwistorEinsteinGerms.Cards

end
