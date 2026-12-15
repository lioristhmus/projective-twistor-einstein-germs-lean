module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_rehit_germs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_metric_sqrt_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_metrics_from_restricted_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_normal_coordinate_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_rehit_basepoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_rehit_incidence_observations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

private theorem sourceFlatBaseContinuous (i : K5Chart) : Continuous (ft2RayBase i) := by
  apply continuous_pi
  intro b
  unfold ft2RayBase ft2Coord
  split_ifs <;> fun_prop

theorem S_9_7_selected_actual_adjacent_rehit_germs_v1_v1
    (hRaw : T_5_9_offshell_metric_sqrt_v1)
    (hJoint : T_6_3_launch_joint_finite_metric_from_storage)
    (hCartan : T_6_3_finite_cartan_metric_frame_jets_on_common_box)
    (hCartan₀ : T_9_7_cartan_zero_flat_metric_v1)
    (hSource : T_9_7_adjacent_source_metrics_from_restricted_graph_v1)
    (hNormal : T_9_7_adjacent_normal_coordinate_jets_v1)
    (hBase : T_9_7_actual_adjacent_rehit_basepoint_v1)
    (hObs : T_9_7_actual_rehit_incidence_observations_v1)
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hTrunc : T_6_jet_trunc_truncate)
    (hRes : T_6_jet_trunc_residue) :
    T_9_7_selected_actual_adjacent_rehit_germs_v1 := by
  intro k P a E₀ E U δ R F W J N p L L' A A' S S' Y Y' hP hRepair hA hCan hFR₀ hFR hE hNear
    hFull hp hW hJ hWit hWit' hRestr hDensity hχ hχ' hHit hHit'
  let Rₙ := E.readout N p
  let Rₛ := E.readout (N+1) p
  let D := F.domain N p
  let D' := F.domain (N+1) p
  let χ := fun w : ℂ × MPt => L.toNormal w.1 w.2
  let χ' := fun w : ℂ × MPt => L'.toNormal w.1 w.2
  let Q := ball (0 : MPt) Rₙ.pointRadius ∩ ball (0 : MPt) Rₛ.pointRadius
  let rDir := min Rₙ.directionRadius Rₛ.directionRadius
  have hp₀ := hFull.1.2.2 hp
  have hBuf := (hFull.2.2 N p hp).1
  have hBuf' := (hFull.2.2 (N + 1) p hp).1
  have hRec (m : ℕ) : E.readout m p = E₀.readout m p := by
    calc
      E.readout m p = (p59ShrinkTranscriptTubes E₀ δ R).readout m p :=
        congrArg (fun E' : Sec5ExecutionTranscript k => E'.readout m p) hE
      _ = E₀.readout m p := rfl
  have hRawFields (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ (E.readout m p).pointRadius ∧
      ∀ x ∈ ball (0 : MPt) r, (E.readout m p).lift.rawMetric 0 x = FixedTangent.metric := by
    obtain ⟨δ₁, R₁, rPt, rDir₁, η, _, _, hData, _⟩ := hCan.2.2.2.2.2.2 m
    have hm := hData.2.2.2.2.2.1
    have hRad := (hData.2.2.2.2.2.2.2.2.2.1 p (hNear hp)).1
    have hOpen : IsOpen (∅ : Set (GenerationParam k)) := isOpen_empty
    obtain ⟨_, _, _, _, _, hOut⟩ :=
      hRaw hRepair hA hFR₀.1.1 hFR₀.2.2.1 hOpen (by simp) (by simp) hData
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hf, _⟩ := hOut
    have hpu := hNear hp
    rw [hRec]
    exact ⟨rPt, hm, hRad, hf p hpu⟩
  have hNormalFields {m : ℕ} {Lₘ : FiniteSourceMetricLift} {Aₘ : FinitePhysicalRayFlow}
      {Sₘ : ℂ → RayTuple K5Chart} {Yₘ : ℂ → StoredRayTuple ℂ}
      (h : IsFiniteSixComponentProlongationWitness P a E F m p Lₘ Aₘ Sₘ Yₘ) :
      ∃ r : ℝ, 0 < r ∧
        (∀ c d : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => Lₘ.metric w.1 w.2 c d)
          (ball (0 : ℂ) r ×ˢ ball (0 : MPt) r)) ∧
        (∀ x ∈ ball (0 : MPt) r, Lₘ.metric 0 x = FixedTangent.metric ∧
          ∀ c d : Index, jetTrunc m (fun ε => Lₘ.metric ε x c d) = jetTrunc m (fun ε => W.metric p ε x c d)) := by
    obtain ⟨_, _, _, hTransport, _, _, hCenter, hReg, hNorm, hFormal, _⟩ := h
    have hLaunch : IsLaunchFiniteMetricTransport m P (a.label p) (F.domain m p) Lₘ Aₘ :=
      ⟨hTransport.1, hTransport.2.1, hTransport.2.2.1⟩
    have hMetric := hJoint P hP Yₘ Sₘ (hFull.2.2 m p hp).1 hLaunch hCenter hReg
      (hNorm.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
        hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩)
    obtain ⟨r, hr, hReg', he⟩ := hCartan p hp₀ hW hJ hLaunch (F.formalMetric m p)
      (hFull.2.2 m p hp).2.1 hFormal hMetric
    let r₀ := min r W.radius
    refine ⟨r₀, lt_min hr hW.2.2.1, ?_, ?_⟩
    · intro c d
      exact (hReg' c d).1.mono (Set.prod_mono (ball_subset_ball (min_le_left _ _))
        (ball_subset_ball (min_le_left _ _)))
    · intro x hx
      have hw := (hCartan₀ P a W hW p hp₀ x (ball_subset_ball (min_le_right _ _) hx)).1
      have hm (c d : Index) := (he x (ball_subset_ball (min_le_left _ _) hx) c d).1
      refine ⟨?_, hm⟩
      ext c d
      have h₀ := congrArg (residue m) (hm c d)
      rw [hRes m, hRes m] at h₀
      simpa only [hw] using h₀
  obtain ⟨b, hb, hRb, hRaw₁⟩ := hRawFields N
  obtain ⟨b', hb', hRb', hRaw₂⟩ := hRawFields (N + 1)
  obtain ⟨d, hd, hNor₁, hMet₁⟩ := hNormalFields hWit
  obtain ⟨d', hd', hNor₂, hMet₂⟩ := hNormalFields hWit'
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hχ.eventually_analyticAt.and hχ'.eventually_analyticAt)
  let rr := min r (min (min b b') (min (min d d') (min D.pointRadius D'.pointRadius)))
  have hrr : 0 < rr := lt_min hr (lt_min (lt_min hb hb')
    (lt_min (lt_min hd hd') (lt_min hBuf.1 hBuf'.1)))
  have hrrr : rr ≤ r := min_le_left _ _
  have hrrbb : rr ≤ min b b' := (min_le_right _ _).trans (min_le_left _ _)
  have hrrdd : rr ≤ min d d' := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrrDD : rr ≤ min D.pointRadius D'.pointRadius :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let V := ball (0 : ℂ) rr ×ˢ ball (0 : MPt) rr
  have hNor : ∀ w ∈ V, AnalyticAt ℂ χ w ∧ AnalyticAt ℂ χ' w := by
    intro w hw
    apply hBall w
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball hrrr hw.1, ball_subset_ball hrrr hw.2⟩
  have hRestr' (x : MPt) (hx : x ∈ Q) (i : K5Chart) (q : K5Dir)
      (hq : ‖q‖ < rDir) :
      restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q :=
    hRestr x hx.2 i q (mem_ball_zero_iff.mpr (hq.trans_le (min_le_right _ _)))
  have hLift := hWit.1
  have hLift' := hWit'.1
  have hT := hWit.2.2.2.1
  have hT' := hWit'.2.2.2.1
  have hL : L.rawMetric = Rₙ.lift.rawMetric := congrArg RawSourceOpticalLift.rawMetric hLift
  have hL' : L'.rawMetric = Rₛ.lift.rawMetric := congrArg RawSourceOpticalLift.rawMetric hLift'
  have hQ (x : MPt) (hx : x ∈ ball (0 : MPt) rr) : x ∈ Q :=
    ⟨ball_subset_ball ((hrrbb.trans (min_le_left _ _)).trans hRb) hx,
      ball_subset_ball ((hrrbb.trans (min_le_right _ _)).trans hRb') hx⟩
  have hZeroMetrics (x : MPt) (hx : x ∈ ball (0 : MPt) rr) :
      L.rawMetric 0 x = FixedTangent.metric ∧ L'.rawMetric 0 x = FixedTangent.metric ∧
        L.metric 0 x = FixedTangent.metric ∧ L'.metric 0 x = FixedTangent.metric := by
    rw [hL, hL']
    exact ⟨hRaw₁ x (ball_subset_ball (hrrbb.trans (min_le_left _ _)) hx),
      hRaw₂ x (ball_subset_ball (hrrbb.trans (min_le_right _ _)) hx),
      (hMet₁ x (ball_subset_ball (hrrdd.trans (min_le_left _ _)) hx)).1,
      (hMet₂ x (ball_subset_ball (hrrdd.trans (min_le_right _ _)) hx)).1⟩
  have hAdjMetrics (x : MPt) (hx : x ∈ ball (0 : MPt) rr) (c d₁ : Index) :
      jetTrunc N (fun ε => L.rawMetric ε x c d₁) = jetTrunc N (fun ε => L'.rawMetric ε x c d₁) ∧
      jetTrunc N (fun ε => L.metric ε x c d₁) = jetTrunc N (fun ε => L'.metric ε x c d₁) := by
    have hRawEq := (hSource P a E N p hFR hp₀ hRestr' hDensity x (hQ x hx) c d₁).2
    have h₁ := (hMet₁ x (ball_subset_ball (hrrdd.trans (min_le_left _ _)) hx)).2 c d₁
    have h₂ := (hMet₂ x (ball_subset_ball (hrrdd.trans (min_le_right _ _)) hx)).2 c d₁
    have hcut (f : ℂ → ℂ) := hTrunc N (N + 1) (Nat.le_succ N) f
    refine ⟨by simpa only [hL, hL'] using hRawEq.symm, h₁.trans ?_⟩
    exact ((hcut _).symm.trans (congrArg (restriction N) h₂.symm)).trans (hcut _)
  obtain ⟨ρ, hρ, hρr, hMaps⟩ := hNormal N P (a.label p) (E.stage N p) (E.stage (N + 1) p)
    D D' Rₙ Rₛ L L' A A' rr hrr (hrrDD.trans (min_le_left _ _)) (hrrDD.trans (min_le_right _ _))
    hT hT' (fun w hw => (hNor w hw).1) (fun w hw => (hNor w hw).2)
    (fun c d₁ => ⟨(hNor₁ c d₁).mono (Set.prod_mono
        (ball_subset_ball (hrrdd.trans (min_le_left _ _))) (ball_subset_ball (hrrdd.trans (min_le_left _ _)))),
      (hNor₂ c d₁).mono (Set.prod_mono
        (ball_subset_ball (hrrdd.trans (min_le_right _ _))) (ball_subset_ball (hrrdd.trans (min_le_right _ _))))⟩)
    hZeroMetrics hAdjMetrics
  refine ⟨⟨ρ, hρ, hMaps⟩, ?_⟩
  intro i z hz
  have hC (m : ℕ) : IsFiniteContactStage (E.stage m p) := (hFR.1.1.1.2.2.2 p hp₀).1 m
  have hCore (m : ℕ) : z ∈ (E.stage m p).chart i := by
    obtain ⟨dₘ, rₘ, hdₘ, hrₘ, hTube⟩ := (hC m).1
    exact hTube i ⟨by simpa [hz.1.1] using hdₘ, by simpa [hz.1.2.1] using hdₘ,
      by simpa [hz.1.2.2] using hdₘ, hz.2.1.trans_lt hrₘ, hz.2.2.trans_lt hrₘ⟩
  have hInOpen (m : ℕ) : IsOpen ((E.stage m p).chart i) := by
    rw [← ((hC m).2.2.1 i).1]
    exact ((hC m).2.1 i i).1
  have hFlatBase : ft2RayBase i z = 0 := by
    ext c
    simp [ft2RayBase, ft2Coord, hz.1.1, hz.1.2.1, hz.1.2.2]
  have hPre : ∀ᶠ y in 𝓝 z, ft2RayBase i y ∈ ball (0 : MPt) ρ :=
    (sourceFlatBaseContinuous i).continuousAt.tendsto.eventually (by
      rw [hFlatBase]
      exact ball_mem_nhds (0 : MPt) hρ)
  let q := fun y : P9Pt => (![y 2,y 4] : K5Dir)
  have hqCont : Continuous q := by
    apply continuous_pi
    intro c
    fin_cases c
    · exact continuous_apply (2 : Fin 5)
    · exact continuous_apply (4 : Fin 5)
  have hrD : 1 < rDir := lt_min
    (hFR.1.2 p hp₀ N).1.1.1.2.1 (hFR.1.2 p hp₀ (N + 1)).1.1.1.2.1
  have hqz : ‖q z‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro c
    fin_cases c
    · exact hz.2.1
    · exact hz.2.2
  have hNearQ : ∀ᶠ y in 𝓝 z, ‖q y‖ < rDir :=
    hqCont.norm.continuousAt.eventually_lt continuousAt_const (hqz.trans_lt hrD)
  filter_upwards [(hInOpen N).mem_nhds (hCore N), (hInOpen (N + 1)).mem_nhds (hCore (N + 1)),
    hPre, hNearQ] with y hy hy' hpy hqy
  have hIn : ∀ᶠ x in 𝓝 (ft2RayBase i y), x ∈ ball (0 : MPt) ρ :=
    isOpen_ball.mem_nhds hpy
  have hpt := hNor (0, ft2RayBase i y) ⟨mem_ball_self hrr, ball_subset_ball hρr hpy⟩
  have hSame := hBase P a E F N p L L' A A' S S' Y Y' i y hP hFR hp₀ hWit hWit' hRestr'
    hy hy' (hQ _ (ball_subset_ball hρr hpy)) hqy (hHit i y hy).1 (hHit' i y hy').1
    (hHit i y hy).2 (hHit' i y hy').2 hpt.1 hpt.2
    (hIn.mono fun _ hx => (hMaps _ hx).1) (hIn.mono fun _ hx => (hMaps _ hx).2.2)
  let τ := fun ε => L.physicalHitTime ε i y
  let τ' := fun ε => L'.physicalHitTime ε i y
  let X := fun ε => L.rayPoint ε i y (τ ε)
  let X' := fun ε => L'.rayPoint ε i y (τ' ε)
  have hRead (m : ℕ) : IsSourceStageReadout (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp₀ m).1.1.1
  have hAn (m : ℕ) : IsAnalyticSourceReadout (E.stage m p) (E.readout m p) :=
    (hFR.2.1 p hp₀ m).1
  have hSel (m : ℕ) : IsSourceSelectedTractor (a.label p) (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp₀ m).1.1.2.2.1
  have hX : AnalyticAt ℂ X 0 :=
    (hObs N P (a.label p) (E.stage N p) D L A Rₙ i y (hC N) (hRead N) (hAn N) (hSel N)
      hLift hT hy (hHit i y hy).1 (hHit i y hy).2).1
  have hX' : AnalyticAt ℂ X' 0 :=
    (hObs (N+1) P (a.label p) (E.stage (N+1) p) D' L' A' Rₛ i y (hC (N+1)) (hRead (N+1))
      (hAn (N+1)) (hSel (N+1)) hLift' hT' hy' (hHit' i y hy').1 (hHit' i y hy').2).1
  have hx₀ : X 0 = ft2RayBase i y := by
    change L.rayPoint 0 i y (τ 0) = _
    rw [show τ 0 = 0 from (hHit i y hy).2]
    exact (congrArg (fun M : RawSourceOpticalLift => M.rayPoint 0 i y 0) hLift).trans
      ((((hFR.2.2.2.2 p hp₀).2 N).2.2.2 i y hy).1)
  obtain ⟨_, _, _, _, _, _, _, _, hY, _⟩ := hT.2.2.2.2.2 i y hy
  obtain ⟨_, _, _, _, _, _, _, _, hY', _⟩ := hT'.2.2.2.2.2 i y hy'
  refine ⟨hSame, ?_⟩
  funext c
  have hAlong := hComp Index N (fun w => χ w c) (fun w => χ' w c) X X' hX hX'
    (by rw [hx₀]; exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _).comp hpt.1)
    (by rw [hx₀]; exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _).comp hpt.2)
    (by rw [hx₀]; exact hIn.mono fun _ hw => congrFun (hMaps _ hw).2.2 c) hSame
  have hTr (f : ℂ → ℂ) := hTrunc N (N + 1) (Nat.le_succ N) f
  exact (hY c).symm.trans (hAlong.trans
    (((hTr _).symm.trans (congrArg (restriction N) (hY' c))).trans (hTr _)))

end ProjectiveTwistorEinsteinGerms.Cards

end
