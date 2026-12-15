module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_normalized_phase_agrees_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology

private theorem h5PhaseToContact_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem rawEdgeLift_analytic (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  have hf (i : Fin 5) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 i) p :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt p.1).comp analyticAt_fst
  have hg : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p := analyticAt_snd
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi (f := fun i (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) fun j => ?_
    fin_cases j
    · exact hf 0
    · exact hf 1
    · exact hf 4
  · refine AnalyticAt.pi (f := fun i (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i) fun j => ?_
    fin_cases j
    · exact hg
    · exact hg.fun_mul (hf 2)
    · exact hg.fun_mul (hf 3)

private theorem localFramePhase_analytic {P : ℂ → P9Pt → P9Pt} {c : ℂ → P9Pt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hP : AnalyticAt ℂ (fun x : ℂ × P9Pt => P x.1 x.2) (0,f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun x : ℂ × P9Pt => c x.1 x.2) (0,f1PhaseToContact q))
    (hn : c 0 (f1PhaseToContact q) ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × F1PhasePt => f1ContactSymplect (P v.1) (c v.1) v.2) (0,q) := by
  let pr := fun v : ℂ × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hSnd : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,q) := analyticAt_snd
  have hProj : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => f1PhaseToContact x.2) (0,q) :=
    (h5PhaseToContact_analytic q hq).comp (g := f1PhaseToContact) (f := fun x : ℂ × F1PhasePt => x.2) hSnd
  have hpr : AnalyticAt ℂ pr (0,q) := analyticAt_fst.prod hProj
  let f := fun v : ℂ × F1PhasePt => P v.1 (f1PhaseToContact v.2)
  let g := fun v : ℂ × F1PhasePt => (c v.1 (f1PhaseToContact v.2))⁻¹ * v.2.2 0
  have hf : AnalyticAt ℂ f (0,q) := hP.comp (g := fun x : ℂ × P9Pt => P x.1 x.2) (f := pr) hpr
  have hc' : AnalyticAt ℂ (fun v : ℂ × F1PhasePt => c v.1 (f1PhaseToContact v.2)) (0,q) :=
    hc.comp (g := fun x : ℂ × P9Pt => c x.1 x.2) (f := pr) hpr
  have hq' : AnalyticAt ℂ (fun v : ℂ × F1PhasePt => v.2.2 0) (0,q) :=
    (((ContinuousLinearMap.proj (R := ℂ) 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ ℂ F1PhasePt)).analyticAt (0,q)
  have hg : AnalyticAt ℂ g (0,q) := (hc'.inv hn).fun_mul hq'
  exact (rawEdgeLift_analytic (f (0,q),g (0,q))).comp
    (g := fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) (f := fun v => (f v,g v)) (hf.prod hg)

set_option maxHeartbeats 950000 in
theorem S_9_7_selected_normalized_phase_agrees_analytic_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) (hRes : T_6_jet_trunc_residue) :
    T_9_7_selected_normalized_phase_agrees_analytic_v1 := by
  intro k P a E F W B N p L A S Y hFull hB hSame hp hWit i j z hz
  obtain ⟨X,_,_,hExt,_⟩ := hSame
  have hFD := (hFull.2.2 N p hp.1).1
  have hDir := hFD.2.1
  have hBD := hB.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,parentsF⟩ := hFD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,parentsB⟩ := hBD
  obtain ⟨_,_,_,_,_,_,hCentral,hFReg,hNorm,_,hRead,_,_⟩ := hWit
  have hBReg := hB.2.2.2.2.2.1
  have hTc : 0 ≤ B.Tc := (zero_lt_one.trans hB.2.2.1).le
  let D := F.domain N p
  have hModel : ModelSkyOverlap D i j z :=
    ⟨⟨hz.1.1,hz.1.2.1.trans_lt hDir,hz.1.2.2.trans_lt hDir⟩, hz.2.1,
      ⟨hz.2.2.1,hz.2.2.2.1.trans_lt hDir,hz.2.2.2.2.trans_lt hDir⟩⟩
  have hInside : z ∈ (S 0).2.1 i j := (hCentral.2.2.2.2.2.2 i j z hModel).1
  have hOpt := hNorm.self_of_nhds.2.2.2.1
  have hPair : Y 0 (.multiplier i j false) z * Y 0 (.multiplier i j true) z = 1 :=
    (hOpt.2.2.2.2.2.2.2.2.2 i j z hInside).2.2.1
  have hNonzero : Y 0 (.multiplier i j false) z ≠ 0 := by
    intro hZero
    rw [hZero,zero_mul] at hPair
    exact zero_ne_one hPair
  let cF := fun ε y => Y ε (.multiplier i j false) y
  let cB := fun ε y => B.Y p ε (.multiplier i j false) y
  let fF := fun ε => storedPoint (Y ε) i j
  let fB := fun ε => storedPoint (B.Y p ε) i j
  have centered (s : Option (Fin 5)) :
      let slot := (match s with
        | none => fun ε y => cF ε y
        | some l => fun ε y => fF ε y l)
      let slotB := (match s with
        | none => fun ε y => cB ε y
        | some l => fun ε y => fB ε y l)
      AnalyticAt ℂ (fun v : ℂ × P9Pt => slot v.1 v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => slotB v.1 v.2) (0,z) ∧
      (∀ᶠ y in 𝓝 z, jetTrunc N (fun ε => slot ε y) = jetTrunc N (fun ε => slotB ε y)) := by
    cases s with
    | none =>
      let slot := StoredRayComponent.multiplier i j false
      have hCoreS : z ∈ StoredSkyCore slot := hz
      obtain ⟨V, hV, hCore, hContain, hMatch⟩ := hExt.1 N slot
      have hCenter : (p,z) ∈ V := hCore ⟨hp,hCoreS⟩
      have hFD₀ := ((hFull.2.1 N slot).2.2 (p,z) (hContain hCenter).1).2
      have hBD₀ := (hContain hCenter).2.2
      have hf : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y u.1 slot u.2) (0,z) :=
        ((hFReg slot) ((0 : GenerationParam 0),(0 : ℂ),z)
          ⟨mem_univ _, mem_closedBall_self le_rfl, (parentsF slot).2.2.1 hFD₀⟩).comp
          (f := fun u : ℂ × P9Pt => ((0 : GenerationParam 0),u))
          (analyticAt_const.prod analyticAt_id)
      have hb : AnalyticAt ℂ (fun u : ℂ × P9Pt => B.Y p u.1 slot u.2) (0,z) :=
        ((hBReg slot) (p,(0 : ℂ),z)
          ⟨hp.2, mem_closedBall_self hTc, (parentsB slot).2.2.1 hBD₀⟩).comp
          (f := fun u : ℂ × P9Pt => (p,u)) (analyticAt_const.prod analyticAt_id)
      have hSlice : ∀ᶠ w in 𝓝 z, (p,w) ∈ V :=
        (show ContinuousAt (fun w : P9Pt => (p,w)) z from
          continuousAt_const.prodMk continuousAt_id).eventually (hV.mem_nhds hCenter)
      refine ⟨hf,hb,hSlice.mono fun w hw => ?_⟩
      have hmem := hContain hw
      exact (hRead slot w (((hFull.2.1 N slot).2.2 (p,w) hmem.1).2)).symm.trans
        ((hMatch hw).symm.trans (hExt.2 N p hp slot w hmem.2.2))
    | some l =>
      let slot := StoredRayComponent.contact i j l
      have hCoreS : z ∈ StoredSkyCore slot := hz
      obtain ⟨V, hV, hCore, hContain, hMatch⟩ := hExt.1 N slot
      have hCenter : (p,z) ∈ V := hCore ⟨hp,hCoreS⟩
      have hFD₀ := ((hFull.2.1 N slot).2.2 (p,z) (hContain hCenter).1).2
      have hBD₀ := (hContain hCenter).2.2
      have hf : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y u.1 slot u.2) (0,z) :=
        ((hFReg slot) ((0 : GenerationParam 0),(0 : ℂ),z)
          ⟨mem_univ _, mem_closedBall_self le_rfl, (parentsF slot).2.2.1 hFD₀⟩).comp
          (f := fun u : ℂ × P9Pt => ((0 : GenerationParam 0),u))
          (analyticAt_const.prod analyticAt_id)
      have hb : AnalyticAt ℂ (fun u : ℂ × P9Pt => B.Y p u.1 slot u.2) (0,z) :=
        ((hBReg slot) (p,(0 : ℂ),z)
          ⟨hp.2, mem_closedBall_self hTc, (parentsB slot).2.2.1 hBD₀⟩).comp
          (f := fun u : ℂ × P9Pt => (p,u)) (analyticAt_const.prod analyticAt_id)
      have hSlice : ∀ᶠ w in 𝓝 z, (p,w) ∈ V :=
        (show ContinuousAt (fun w : P9Pt => (p,w)) z from
          continuousAt_const.prodMk continuousAt_id).eventually (hV.mem_nhds hCenter)
      refine ⟨hf,hb,hSlice.mono fun w hw => ?_⟩
      have hmem := hContain hw
      exact (hRead slot w (((hFull.2.1 N slot).2.2 (p,w) hmem.1).2)).symm.trans
        ((hMatch hw).symm.trans (hExt.2 N p hp slot w hmem.2.2))
  have hFC : AnalyticAt ℂ (fun v : ℂ × P9Pt => cF v.1 v.2) (0,z) := (centered none).1
  have hBC : AnalyticAt ℂ (fun v : ℂ × P9Pt => cB v.1 v.2) (0,z) := (centered none).2.1
  have hFPoint : AnalyticAt ℂ (fun v : ℂ × P9Pt => fF v.1 v.2) (0,z) :=
    AnalyticAt.pi fun l => (centered (some l)).1
  have hBPoint : AnalyticAt ℂ (fun v : ℂ × P9Pt => fB v.1 v.2) (0,z) :=
    AnalyticAt.pi fun l => (centered (some l)).2.1
  have hEmbed : ContinuousAt (fun y : P9Pt => ((0 : ℂ),y)) z := continuousAt_const.prodMk continuousAt_id
  have hQne : ∀ᶠ y in 𝓝 z, cF 0 y ≠ 0 :=
    ((hFC.comp (f := fun y : P9Pt => ((0 : ℂ),y))
      (analyticAt_const.prod analyticAt_id)).continuousAt.eventually_ne hNonzero)
  have hPoint : ∀ᶠ y in 𝓝 z, ∀ l : Fin 5,
      jetTrunc N (fun ε => fF ε y l) = jetTrunc N (fun ε => fB ε y l) :=
    eventually_all.mpr fun l => (centered (some l)).2.2
  filter_upwards [(centered none).2.2,hPoint,hQne,
    hEmbed.eventually hFC.eventually_analyticAt,hEmbed.eventually hBC.eventually_analyticAt,
    hEmbed.eventually hFPoint.eventually_analyticAt,hEmbed.eventually hBPoint.eventually_analyticAt]
    with y hC hP hn hFC' hBC' hFPoint' hBPoint'
  intro q hq hqz finite analytic
  have hNb : cB 0 y ≠ 0 := by
    have he := congrArg (residue N) hC
    rw [hRes N,hRes N] at he
    exact he ▸ hn
  have hAFC : AnalyticAt ℂ (fun ε => cF ε y) 0 :=
    hFC'.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  have hABC : AnalyticAt ℂ (fun ε => cB ε y) 0 :=
    hBC'.comp (f := fun ε : ℂ => (ε,y)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨_,_,_,_,_,_,hMul,_,_,_,_,hInv,_⟩ := hCal.1
  have hInverse := hInv N hAFC hABC hn hC
  let tF := fun ε => (cF ε y)⁻¹ * q.2 0
  let tB := fun ε => (cB ε y)⁻¹ * q.2 0
  have htA : AnalyticAt ℂ tF 0 := (hAFC.inv hn).fun_mul analyticAt_const
  have htB : AnalyticAt ℂ tB 0 := (hABC.inv hNb).fun_mul analyticAt_const
  have ht : jetTrunc N tF = jetTrunc N tB := by
    dsimp only [tF,tB]
    have hFa : AnalyticAt ℂ (fun ε => (cF ε y)⁻¹) 0 := hAFC.inv hn
    have hBa : AnalyticAt ℂ (fun ε => (cB ε y)⁻¹) 0 := hABC.inv hNb
    have hConst : AnalyticAt ℂ (fun _ : ℂ => q.2 0) 0 := analyticAt_const
    rw [hMul N hFa hConst,hMul N hBa hConst,hInverse]
  have hComp (l : Fin 5) :
      jetTrunc N (fun ε => tF ε * fF ε y l) = jetTrunc N (fun ε => tB ε * fB ε y l) := by
    let ev : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj l
    have hFa' : AnalyticAt ℂ (fun v : ℂ × P9Pt => ev (fF v.1 v.2)) (0,y) :=
      (ev.analyticAt (fF 0 y)).comp (f := fun v : ℂ × P9Pt => fF v.1 v.2) hFPoint'
    have hFa : AnalyticAt ℂ (fun ε => fF ε y l) 0 :=
      hFa'.comp (g := fun v : ℂ × P9Pt => ev (fF v.1 v.2)) (f := fun ε : ℂ => (ε,y))
        (analyticAt_id.prod analyticAt_const)
    have hBa' : AnalyticAt ℂ (fun v : ℂ × P9Pt => ev (fB v.1 v.2)) (0,y) :=
      (ev.analyticAt (fB 0 y)).comp (f := fun v : ℂ × P9Pt => fB v.1 v.2) hBPoint'
    have hBa : AnalyticAt ℂ (fun ε => fB ε y l) 0 :=
      hBa'.comp (g := fun v : ℂ × P9Pt => ev (fB v.1 v.2)) (f := fun ε : ℂ => (ε,y))
        (analyticAt_id.prod analyticAt_const)
    rw [hMul N htA hFa,hMul N htB hBa,ht,hP l]
  refine ⟨?_,?_,?_,?_⟩
  · apply localFramePhase_analytic (P := fF) (c := cF) hq
    · rwa [hqz]
    · rwa [hqz]
    · rwa [hqz]
  · apply localFramePhase_analytic (P := fB) (c := cB) hq
    · rwa [hqz]
    · rwa [hqz]
    · rwa [hqz]
  · intro l
    fin_cases l <;> simp only [finite,analytic,f1ContactSymplect,f1ContactToPhase,hqz] <;> exact hP _
  · intro l
    fin_cases l <;> simp only [finite,analytic,f1ContactSymplect,f1ContactToPhase,hqz]
    · exact ht
    · exact hComp 2
    · exact hComp 3

end ProjectiveTwistorEinsteinGerms.Cards

end
