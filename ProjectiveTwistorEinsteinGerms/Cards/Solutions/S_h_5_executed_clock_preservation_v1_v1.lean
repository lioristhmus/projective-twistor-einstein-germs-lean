module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_operator_optical_replacement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_adjacent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem h5_fderiv_ft2FlatScalar (c : K5Chart) (x : MPt) (q : K5Dir) :
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 0 1) =
      x (p1Other c.2, p1Hat c.1) + q 1 * x (p1Other c.2, p1Other c.1) ∧
    fderiv ℂ (ft2FlatScalar c x) q (Pi.single 1 1) =
      x (p1Hat c.2, p1Other c.1) + q 0 * x (p1Other c.2, p1Other c.1) := by
  let x00 := x (p1Hat c.2, p1Hat c.1)
  let x10 := x (p1Other c.2, p1Hat c.1)
  let x01 := x (p1Hat c.2, p1Other c.1)
  let x11 := x (p1Other c.2, p1Other c.1)
  let p0 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  let p1 : K5Dir →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
  have hp0 : HasFDerivAt (fun v : K5Dir => v 0) p0 q := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : K5Dir => v 1) p1 q := p1.hasFDerivAt
  have h1 : HasFDerivAt (fun v : K5Dir => x00 + v 0 * x10) (x10 • p0) q := by
    have h := (hp0.mul_const x10).const_add x00
    simpa only [smul_eq_mul, mul_comm] using h
  have h2 : HasFDerivAt (fun v : K5Dir => v 1 * x01) (x01 • p1) q := by
    have h := hp1.mul_const x01
    simpa only [smul_eq_mul, mul_comm] using h
  have h3 : HasFDerivAt (fun v : K5Dir => v 0 * v 1 * x11)
      (x11 • (q 0 • p1 + q 1 • p0)) q :=
    (hp0.mul hp1).mul_const x11
  have htot : HasFDerivAt (ft2FlatScalar c x)
      ((x10 • p0 + x01 • p1) + x11 • (q 0 • p1 + q 1 • p0)) q := by
    show HasFDerivAt (fun v : K5Dir => (x00 + v 0 * x10 + v 1 * x01) + v 0 * v 1 * x11) _ q
    exact (h1.add h2).add h3
  rw [htot.fderiv]
  constructor
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
    ring
  · simp only [p0, p1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul]
    ring

private theorem h5_trialFlatSkyPoint_explicit (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) :
    let j := trialK5Chart s
    trialFlatSkyPoint s p x =
      ![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
        x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
        -p.1,
        -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
        -p.2] := by
  intro j
  obtain ⟨hf0, hf1⟩ := h5_fderiv_ft2FlatScalar j x ![-p.1, -p.2]
  funext k
  fin_cases k
  · simp [trialFlatSkyPoint, k5Jet1, ft2FlatScalar, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1, j, hf0]; ring
  · simp [trialFlatSkyPoint, k5Jet1]
  · simp [trialFlatSkyPoint, k5Jet1, j, hf1]; ring
  · simp [trialFlatSkyPoint, k5Jet1]

private theorem h5_trialFlatSkyPoint_zero (s : P1P1Chart) (p : ℂ × ℂ) :
    trialFlatSkyPoint s p 0 = ![0, 0, -p.1, 0, -p.2] := by
  rw [h5_trialFlatSkyPoint_explicit]
  funext k; fin_cases k <;> simp

private theorem h5_trialFlatSkyPoint_continuous (s : P1P1Chart) (p : ℂ × ℂ) :
    Continuous (trialFlatSkyPoint s p) := by
  rw [continuous_pi_iff]
  intro k
  let j := trialK5Chart s
  have heq : (fun x : MPt => trialFlatSkyPoint s p x k) =
      fun x : MPt =>
        (![x (p1Hat j.2, p1Hat j.1) - p.2 * x (p1Hat j.2, p1Other j.1),
          x (p1Other j.2, p1Hat j.1) - p.2 * x (p1Other j.2, p1Other j.1),
          -p.1,
          -(x (p1Hat j.2, p1Other j.1) - p.1 * x (p1Other j.2, p1Other j.1)),
          -p.2] : P9Pt) k := funext fun x => congrFun (h5_trialFlatSkyPoint_explicit s p x) k
  rw [heq]
  fin_cases k
  · exact (continuous_apply (p1Hat j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Hat j.2, p1Other j.1)))
  · exact (continuous_apply (p1Other j.2, p1Hat j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))
  · exact continuous_const
  · exact ((continuous_apply (p1Hat j.2, p1Other j.1)).sub
      (continuous_const.mul (continuous_apply (p1Other j.2, p1Other j.1)))).neg
  · exact continuous_const

private theorem h5ZeroSky_in_overlap (hOv : T_5_weighted_overlap)
    {N : ℕ} {trial : GenerationStage (N + 1)} {R δ : ℝ}
    (hFin : IsFiniteContactStage trial) (hR : 1 < R) (hδ : 0 < δ)
    (htube : ∀ c : K5Chart, k5Tube δ R ⊆ trial.chart c)
    (s t : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R s t) :
    trialFlatSkyPoint t (p1p1Coord s t p) 0 ∈ trial.overlap (trialK5Chart t) (trialK5Chart s) := by
  obtain ⟨hp_dom, hpt_dom, h1, h2, -⟩ := hOv R s t p hR hp
  let pt := p1p1Coord s t p
  let z := trialFlatSkyPoint t pt 0
  have hz : z = ![0, 0, -pt.1, 0, -pt.2] := h5_trialFlatSkyPoint_zero t pt
  have h_tube (q : ℂ × ℂ) (hq : q ∈ p1p1ChartDomain R) :
      (![0, 0, -q.1, 0, -q.2] : P9Pt) ∈ k5Tube δ R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hδ
    · simpa using hδ
    · simpa using hδ
    · simpa [norm_neg] using hq.1.1
    · simpa [norm_neg] using hq.2.1
  have hz_ov : z ∈ k5Overlap (trialK5Chart t) (trialK5Chart s) := by
    rw [hz]
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hs2 : s.2 ≠ t.2 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs2, h2 hs2]
    · have hs1 : s.1 ≠ t.1 := fun h => hne (by simp [trialK5Chart, h])
      simp [pt, p1p1Coord, p1FactorCoord, hs1, h1 hs1]
  have htarget : k5Transition (trialK5Chart t) (trialK5Chart s) z =
      (![0, 0, -p.1, 0, -p.2] : P9Pt) := by
    rw [hz]
    rcases s with ⟨s₁, s₂⟩
    rcases t with ⟨t₁, t₂⟩
    cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
      funext k <;> fin_cases k <;>
      simp [pt, p1p1Coord, p1FactorCoord, trialK5Chart, k5Transition, k5FlipPi, k5FlipKappa]
  exact hFin.2.2.2.1 _ _ z (htube _ (hz ▸ h_tube pt hpt_dom))
    (by rw [hz]; exact ⟨rfl, rfl, rfl⟩) hz_ov (htube _ (htarget ▸ h_tube p hp_dom))

private theorem h5SpatialHomogeneous_congr (m : ℕ) {f g : MPt → ℂ}
    (h : f =ᶠ[𝓝 (0 : MPt)] g) :
    trialSpatialHomogeneous m f = trialSpatialHomogeneous m g := by
  unfold trialSpatialHomogeneous
  by_cases hf : AnalyticAt ℂ f 0
  · have hg : AnalyticAt ℂ g 0 := hf.congr h
    rw [dite_eq_left hf, dite_eq_left hg, ActualSpinTaylor.taylor_germ_eq f g hf hg h]
  · have hg : ¬AnalyticAt ℂ g 0 := fun hg => hf (hg.congr h.symm)
    rw [dite_eq_right hf, dite_eq_right hg]

private theorem same_cover_clock (hOv : T_5_weighted_overlap)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage (N+1)}
    {R : SourceStageReadout} {rpt rdir ρ r : ℝ} {d : ℂ → MPt → ℂ}
    (hTrial : HasSec5StageTrialTheorem55Hyp P C R rpt rdir ρ r d)
    (hEdge : ∀ i j, ∀ z ∈ C.overlap i j, ∀ b : Fin 2,
      (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
        trialActualDefectAtOrder N (strictTrialRebundle C R) i j z b) :
    h5TrialClockCochain C R r =
      trialActualDefectCochain N (strictTrialRebundle C R) := by
  have hFin := hTrial.2.1.1
  have hr := hTrial.2.2.2.2.2.2.2.1
  obtain ⟨δ,hδ,hTube⟩ := hTrial.2.2.2.2.2.2.2.2
  funext m s t q
  by_cases hq : q ∈ p1p1Overlap r s t
  · simp only [h5TrialClockCochain,ite_eq_left hq]
    apply h5SpatialHomogeneous_congr
    have hz := h5ZeroSky_in_overlap hOv hFin hr hδ hTube s t hq
    have hNear := (h5_trialFlatSkyPoint_continuous t (p1p1Coord s t q)).continuousAt.eventually_mem
      ((hFin.2.1 (trialK5Chart t) (trialK5Chart s)).1.mem_nhds hz)
    filter_upwards [hNear] with x hx
    let i := trialK5Chart t
    let j := trialK5Chart s
    let z := trialFlatSkyPoint t (p1p1Coord s t q) x
    change (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z 0) (N+1) +
        (ft2Sign j * x (wPivot s)) *
          ((-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z 1) (N+1)) =
      trialActualDefectAtOrder N (strictTrialRebundle C R) i j z 0 +
        (ft2Sign j * x (wPivot s)) *
          trialActualDefectAtOrder N (strictTrialRebundle C R) i j z 1
    rw [hEdge i j z hx 0,hEdge i j z hx 1]
  · simp only [h5TrialClockCochain,ite_eq_right hq]

private theorem executed_clock_step
    (hClock : T_h_5_trial_clock_correction_v1)
    (hOperator : T_h_5_trial_operator_optical_replacement_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1)
    (h55 : T_5_5_actual_defect_to_schouten_class_v1)
    (hOv : T_5_weighted_overlap)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k)
    (hp : p ∈ a.base) (hFixed : HasFixedRuleSec5Transcript P a E)
    (hTrial : HasNonCircularSec5TrialStageAt P a E N p) :
    HasH5ExecutedClockPreservationAt P a E N p := by
  let C := E.trial N p
  let R := E.trialReadout N p
  let next := E.stage (N+1) p
  let R' := strictTrialRebundle C R
  have hEdges := (hClock P a E N p hTrial).1
  have hEdge (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) (b : Fin 2) :
      jetTrunc N (fun ε => h5TrialClockMismatch C R ε i j z b) = 0 ∧
      (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
        trialActualDefectAtOrder N R' i j z b :=
    (hEdges i j z hz).2.2.2.2 b
  have hOp (i j : K5Chart) (hij : P.independent i j) (z : P9Pt)
      (hz : z ∈ C.overlap i j) := hOperator hTrial i j hij z hz
  have hOpCoeff (i j : K5Chart) (hij : P.independent i j) (z : P9Pt)
      (hz : z ∈ C.overlap i j) (b : Fin 2) :
      (-1/2 : ℂ) * ampTaylorCoeff (fun ε => h5TrialClockMismatch C R ε i j z b) (N+1) =
        ampTaylorCoeff (fun ε => h5OperatorOpticalColumn E N p ε i j z b) (N+1) := by
    have heq : (fun ε => h5OperatorOpticalColumn E N p ε i j z b) =
        (fun ε => finiteSourceOpticalDefect R'.lift ε i j z b) :=
      funext fun ε => congrFun ((hOp i j hij z hz).2 ε).2 b
    rw [heq]
    exact (hEdge i j z hz b).2
  obtain ⟨rpt,rdir,ρ,r,d,hApp,_,hClass,hSum⟩ := hTrial
  have hSame := same_cover_clock hOv hApp (fun i j z hz b => (hEdge i j z hz b).2)
  have hD9eq (m : ℕ) : h5TrialClockCochain C R r m = h5D9Cochain C R r m :=
    (congrFun hSame m).trans ((hD9.2.2.1 hApp m).symm)
  obtain ⟨hP,hGraph,hGauge,hDensity,hFlat,hCanonical,hSch,hr,hTube⟩ := hApp
  have h55Out := (h55.1 C d R hP hGraph hGauge hDensity hFlat hCanonical hSch hr hTube).2
  have hFixedV2 := hFixed.1
  have hExec := hFixedV2.1
  have hStage := hExec.1.2.2.2 p hp
  have hStep := hStage.2.2.2.2.2.2.2 N
  have hAtlasLog := hStage.2.2.2.2.2.1 (N+1)
  obtain ⟨_, hNext, _, _, _, _, _, _, _, _, _, _, _, hRec, _, hK,
    hPoint, hGraphEq, hVan, hDen, hValue, hGrad, hScalar⟩ := hExec.2 p hp N
  obtain ⟨_,_,hChart,hOver⟩ := hFixedV2.2 p hp N
  have hStrict := (hFixedV2.2 p hp (N+1)).1
  have hMark := hFixed.2.2.1 p hp (N+1)
  have hConst := hStep.2.2.2.2.2.2
  refine ⟨hEdge,fun i j h z hz => ⟨(hOp i j h z hz).1,hOpCoeff i j h z hz⟩,?_,hAtlasLog,hChart,hOver,⟨hK,hPoint,hGraphEq,hVan,hDen,hValue,hGrad⟩,
    ⟨hScalar,hNext,hConst,hMark⟩,hStrict⟩
  refine ⟨rpt,rdir,ρ,r,d,⟨hP,hGraph,hGauge,hDensity,hFlat,hCanonical,hSch,hr,hTube⟩,hD9eq,?_⟩
  have hJoint (n : ℕ) :
      ∃ (hc : WKernelZ1 r (n+2) (h5TrialClockCochain C R r (n+2)))
        (J : WWeightedH1 r (n+2) ≃ₗ[ℂ] D5Q (n+2)),
        let aₙ := J (Submodule.Quotient.mk
          (⟨h5TrialClockCochain C R r (n+2), hc⟩ : wKernelCocycles r (n+2)))
        (∀ (q : wKernelCocycles r (n+2)) (A : d5SymTF n) (u : WChart0),
          WConnects r (n+2) q A.1 u → J (Submodule.Quotient.mk q) = Submodule.Quotient.mk A) ∧
        let A := ft3TrialSchoutenOf N R.lift.rawMetric (n+2)
        WConnects r (n+2) (⟨h5TrialClockCochain C R r (n+2), hc⟩ : wKernelCocycles r (n+2))
          A.1 (wTrialPrimitive A.1) ∧
        aₙ = Submodule.Quotient.mk A ∧ aₙ = next.opticalClass (n+2) ∧
        d5SymbolD (n+2) aₙ = 0 ∧
        ∀ Z : D5W (n+2),
          d5Obstruction (n+2) (-d5L (n+2) aₙ + d5Iota (n+2) Z) = -aₙ ∧
          d5Record (n+2) (-d5L (n+2) aₙ + d5Iota (n+2) Z) = Z ∧
          ∀ v : D5C (n+2), d5Obstruction (n+2) v = -aₙ → d5Record (n+2) v = Z →
            v = -d5L (n+2) aₙ + d5Iota (n+2) Z := by
    rw [hSame]
    obtain ⟨_,hc,J,hChar,hConn,hSchClass,hCompat,hProtect,_⟩ := h55Out n
    obtain ⟨_,hStored⟩ := hClass n
    exact ⟨hc,J,hChar,hConn,hSchClass,(hStored J hChar).1,hCompat,
      fun Z => ⟨(hProtect Z).1,(hProtect Z).2.1,(hProtect Z).2.2.1⟩⟩
  choose hc J hProps using hJoint
  have hClockSum : H5D9CorrectionAt P a E N p r (h5TrialClockCochain C R r) := by
    rw [hSame]
    exact hSum
  have hConnect (n : ℕ) := (hProps n).1
  refine ⟨J,hc,hConnect,?_,hRec,hClockSum J hConnect hc⟩
  intro n
  obtain ⟨_,hConn,hSchClass,hStored,hCompat,hProtect⟩ := hProps n
  exact ⟨hConn,hSchClass,hStored,hCompat,(hProtect _).1,
    (hProtect _).2.1,(hProtect _).2.2⟩

theorem S_h_5_executed_clock_preservation_v1_v1
    (hClock : T_h_5_trial_clock_correction_v1)
    (hOperator : T_h_5_trial_operator_optical_replacement_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1)
    (h55 : T_5_5_actual_defect_to_schouten_class_v1)
    (hOv : T_5_weighted_overlap)
    (hSupply : T_5_9_fixed_rule_canonical_transcript_adjacent_v1) :
    T_h_5_executed_clock_preservation_v1 := by
  have hLocal := @executed_clock_step hClock hOperator hD9 h55 hOv
  refine ⟨hLocal,?_⟩
  obtain ⟨P,hP,hInput⟩ := hSupply.1
  refine ⟨P,hP,?_⟩
  intro k a ha
  obtain ⟨E,U,hOpen,hRet,hSub,hCompact,_,_,hV3,hFixed,hTrial,_,_⟩ := hInput a ha
  exact ⟨E,U,hOpen,hRet,hSub,hCompact,hFixed,hV3,
    fun p hp N => hLocal P a E N p hp hFixed (hTrial p hp N)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
