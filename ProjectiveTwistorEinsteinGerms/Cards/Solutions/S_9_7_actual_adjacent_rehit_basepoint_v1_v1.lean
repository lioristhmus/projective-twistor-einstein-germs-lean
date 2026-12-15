module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_rehit_basepoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_rehit_incidence_observations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_graph_incidence_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_rehit_basepoint_from_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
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

theorem S_9_7_actual_adjacent_rehit_basepoint_v1_v1
    (hObs : T_9_7_actual_rehit_incidence_observations_v1)
    (hInc : T_9_7_adjacent_source_graph_incidence_jets_v1)
    (hBase : T_9_7_adjacent_rehit_basepoint_from_incidence_v1)
    (hRes : T_6_jet_trunc_residue)
    (hTrunc : T_6_jet_trunc_truncate)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_actual_adjacent_rehit_basepoint_v1 := by
  intro k P a E F N p L L' A A' S S' Y Y' i z R R' U r x₀ q τ τ' hP hFR hp
    hWit hWit' hRestr hz hz' hx hq hτ hτ' hτ₀ hτ₀' hχ hχ' hχ₀ hχEq
  let a₀ := (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
  let C := E.stage N p
  let C' := E.stage (N + 1) p
  let g := fun ε => R.lift.graph ε i
  let g' := fun ε => R'.lift.graph ε i
  let χ := L.toNormal
  let χ' := L'.toNormal
  let X := fun ε => L.rayPoint ε i z (τ ε)
  let X' := fun ε => L'.rayPoint ε i z (τ' ε)
  have hRd (m : ℕ) : IsSourceStageReadout (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp m).1.1.1
  have hAn (m : ℕ) : IsAnalyticSourceReadout (E.stage m p) (E.readout m p) := (hFR.2.1 p hp m).1
  have hStageC (m : ℕ) : IsFiniteContactStage (E.stage m p) :=
    ((hFR.1.1.1.2.2.2 p hp).1 m)
  have hStageSelect (m : ℕ) : IsSourceSelectedTractor (a.label p) (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp m).1.1.2.2.1
  obtain ⟨hLift, _, _, hTrans, _⟩ := hWit
  obtain ⟨hLift', _, _, hTrans', _⟩ := hWit'
  obtain ⟨hX, hXG, hXT⟩ := hObs N P (a.label p) C (F.domain N p) L A R i z
    (hStageC N) (hRd N) (hAn N) (hStageSelect N) hLift hTrans hz hτ hτ₀
  obtain ⟨hX', hXG', hXT'⟩ := hObs (N + 1) P (a.label p) C' (F.domain (N + 1) p) L' A' R' i z
    (hStageC (N + 1)) (hRd (N + 1)) (hAn (N + 1)) (hStageSelect (N + 1)) hLift' hTrans' hz' hτ' hτ₀'
  have hX₀ : X 0 = x₀ := by
    change L.rayPoint 0 i z (τ 0) = _
    rw [hτ₀]
    exact (congrArg (fun M : RawSourceOpticalLift => M.rayPoint 0 i z 0) hLift).trans
      ((((hFR.2.2.2.2 p hp).2 N).2.2.2 i z hz).1)
  have hX₀' : X' 0 = x₀ := by
    change L'.rayPoint 0 i z (τ' 0) = _
    rw [hτ₀']
    exact (congrArg (fun M : RawSourceOpticalLift => M.rayPoint 0 i z 0) hLift').trans
      ((((hFR.2.2.2.2 p hp).2 (N + 1)).2.2.2 i z hz').1)
  let obs := fun (f : ℂ → MPt → K5Dir → ℂ) (h : ℂ → MPt → MPt) (v : ℂ × MPt) =>
    let y := k5Jet1 (f v.1 v.2) q
    ![y 0, y 1, y 3, h v.1 v.2 a₀]
  have hAnObs (m : ℕ) (h : ℂ → MPt → MPt)
      (hxₘ : x₀ ∈ ball (0 : MPt) (E.readout m p).pointRadius)
      (hqₘ : ‖q‖ < (E.readout m p).directionRadius)
      (hh : AnalyticAt ℂ (fun v : ℂ × MPt => h v.1 v.2) (0, x₀)) :
      AnalyticAt ℂ (obs (fun ε => (E.readout m p).lift.graph ε i) h) (0, x₀) := by
    let embed := fun w : (ℂ × MPt) × K5Dir => (w.1.1, w.1.2, w.2)
    let graph := fun w : (ℂ × MPt) × K5Dir => (E.readout m p).lift.graph w.1.1 i w.1.2 w.2
    have hEmb : AnalyticAt ℂ embed ((0, x₀), q) :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    have hA : AnalyticAt ℂ (fun w : ℂ × MPt × K5Dir => (E.readout m p).lift.graph w.1 i w.2.1 w.2.2)
        (embed ((0, x₀), q)) := (hAn m).1 i x₀ hxₘ q hqₘ
    have hG : AnalyticAt ℂ graph ((0, x₀), q) := hA.comp hEmb
    let phase := fun w : ℂ × MPt => (w, q)
    have hPhase : AnalyticAt ℂ phase (0,x₀) := analyticAt_id.prod analyticAt_const
    have hY (c : Fin 5) : AnalyticAt ℂ (fun w : ℂ × MPt =>
        k5Jet1 (fun u => graph (w, u)) q c) (0, x₀) :=
      (incidence_jet1_analytic hG c).comp (f := phase) hPhase
    have hLast : AnalyticAt ℂ (fun w : ℂ × MPt => h w.1 w.2 a₀) (0,x₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a₀).analyticAt _).comp hh
    apply AnalyticAt.pi
    intro c
    fin_cases c
    · exact hY 0
    · exact hY 1
    · exact hY 3
    · exact hLast
  have hq₀ : ‖q‖ < R.directionRadius := hq.trans_le (min_le_left _ _)
  have hq₀' : ‖q‖ < R'.directionRadius := hq.trans_le (min_le_right _ _)
  have hNear : ∀ᶠ x in 𝓝 x₀, x ∈ U := (isOpen_ball.inter isOpen_ball).mem_nhds hx
  have hFlat : ∀ᶠ x in 𝓝 x₀, k5Jet1 (g 0 x) q = k5Jet1 (ft2FlatScalar i x) q ∧ χ 0 x = x := by
    filter_upwards [hNear, hχ₀] with x hmem hnorm
    have hAngle : g 0 x =ᶠ[𝓝 q] ft2FlatScalar i x := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq₀)] with u hu
      have hDir := mem_ball_zero_iff.mp hu
      have h := congrArg (residue N) ((hRd N).2.2.1.1 i x hmem.1 u hDir)
      rw [hRes N] at h
      exact h.symm.trans (((((hFR.2.2.2.2 p hp).2 N).1 x hmem.1).2.1 i u hDir))
    have hd := hAngle.fderiv_eq (𝕜 := ℂ)
    have hval := hAngle.self_of_nhds
    exact ⟨by simp only [k5Jet1, hd, hval], hnorm⟩
  have hEqual : ∀ᶠ x in 𝓝 x₀,
      jetTruncVec N (fun ε => obs g χ (ε,x)) = jetTruncVec N (fun ε => obs g' χ' (ε,x)) := by
    filter_upwards [hNear, hχEq] with x hmem hnorm
    have hj := hInc N C C' R R' (hRd N) (hRd (N + 1)) (hAn N) (hAn (N + 1)) hRestr x hmem i q hq
    funext c
    fin_cases c
    · exact (hj 0).symm
    · exact (hj 1).symm
    · exact (hj 3).symm
    · exact congrFun hnorm a₀
  have hMoved : jetTruncVec N (fun ε => obs g χ (ε,X ε)) =
      jetTruncVec N (fun ε => obs g' χ' (ε,X' ε)) := by
    have hG (c : Fin 5) :
        jetTrunc N (fun ε => k5Jet1 (g ε (X ε)) q c) =
          jetTrunc N (fun ε => k5Jet1 (g' ε (X' ε)) q c) := by
      rw [hXG c, ← hTrunc N (N + 1) (Nat.le_succ N), hXG' c,
        ← hCal.1.2.2.1 (N + 1), hTrunc N (N + 1) (Nat.le_succ N), hCal.1.2.2.1 N]
    funext c
    fin_cases c
    · exact hG 0
    · exact hG 1
    · exact hG 3
    · change jetTrunc N (fun ε => χ ε (X ε) a₀) = jetTrunc N (fun ε => χ' ε (X' ε) a₀)
      rw [hXT, ← hTrunc N (N + 1) (Nat.le_succ N), hXT', map_zero]
  exact hBase P hP i z N g g' χ χ' X X' (hAnObs N χ hx.1 hq₀ hχ)
    (hAnObs (N + 1) χ' hx.2 hq₀' hχ') hFlat hX hX' hX₀ hX₀' hEqual hMoved

end ProjectiveTwistorEinsteinGerms.Cards

end
