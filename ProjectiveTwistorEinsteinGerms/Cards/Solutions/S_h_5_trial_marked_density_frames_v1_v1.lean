module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_marked_density_frames_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_provisional_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_segre_embedding_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private theorem slice_state
    (hJC : T_5_ft14_step_jet_calculus_v1) {k : ℕ} {C : GenerationStage k}
    {R : SourceStageReadout} {i : K5Chart} {w : ℂ → P9Pt}
    (hAn : IsAnalyticSourceReadout C R) (hw : AnalyticAt ℂ w 0)
    (hb : w 0 ∈ readoutRayBase C R i)
    (hbase : R.lift.rayPoint 0 i (w 0) 0 ∈ ball (0 : MPt) R.pointRadius)
    (hflat : ∀ y ∈ ball (0 : MPt) R.pointRadius, R.lift.density 0 y = 1) :
    (∀ b : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState R.lift ε i (w ε) b) 0) ∧
    finiteSourceState R.lift 0 i (w 0) = ![1,0] := by
  let X := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i (w v.1) v.2
  let D := fun v : ℂ × ℂ => R.lift.density v.1 (X v)
  obtain ⟨hXA,hDA⟩ := hAn.2.2.2.2.1 i (w 0) hb
  have hwFst : AnalyticAt ℂ (fun v : ℂ × ℂ => w v.1) (0,0) :=
    AnalyticAt.comp (g := w) (f := fun v : ℂ × ℂ => v.1) (x := (0,0)) hw analyticAt_fst
  have hEmb : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1,w v.1,v.2)) (0,0) :=
    analyticAt_fst.prod (hwFst.prod analyticAt_snd)
  have hX : AnalyticAt ℂ X (0,0) := analyticAt_pi_iff.mpr fun b =>
    AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b)
      (f := fun v : ℂ × ℂ => (v.1,w v.1,v.2)) (x := (0,0)) (hXA b) hEmb
  have hD : AnalyticAt ℂ D (0,0) :=
    AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.density u.1 u.2)
      (f := fun v : ℂ × ℂ => (v.1,X v)) (x := (0,0)) hDA (analyticAt_fst.prod hX)
  have hDt := hJC.2.1.2.1 hD
  let incl := fun v : ℂ => (v,(0 : ℂ))
  have hincl : AnalyticAt ℂ incl 0 := analyticAt_id.prod analyticAt_const
  constructor
  · intro b
    fin_cases b
    · exact AnalyticAt.comp (g := D) (f := incl) (x := 0) hD hincl
    · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun t => D (v.1,t)) v.2)
        (f := incl) (x := 0) hDt hincl
  · have hPart : AnalyticAt ℂ (fun t => X (0,t)) 0 :=
      AnalyticAt.comp (g := X) (f := fun t : ℂ => ((0 : ℂ),t)) (x := 0) hX
        (analyticAt_const.prod analyticAt_id)
    have hDconst : (fun t : ℂ => D (0,t)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      (hPart.continuousAt.eventually_mem (isOpen_ball.mem_nhds hbase)).mono fun _ ht => hflat _ ht
    funext b
    fin_cases b
    · exact hflat _ hbase
    · change deriv (fun t => D (0,t)) 0 = 0
      rw [hDconst.deriv_eq,deriv_const]

private theorem raw_defect (L : RawSourceOpticalLift) (ε : ℂ) (i j : K5Chart) (z : P9Pt) :
    finiteSourceOpticalDefect L ε i j z =
      finiteSourceState L ε j (h5TrialPointMap L ε i j z) -
        (finiteSourceOpticalMatrix L ε i j z).mulVec (finiteSourceState L ε i z) := by
  unfold finiteSourceOpticalDefect h5TrialPointMap
  rcases L.raw ε with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rfl

private theorem first_column (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ)
    (hn : finiteSourceState L ε i z 0 ≠ 0) (b : Fin 2) :
    h5TrialClockColumns L ε i z t b 0 =
      (L.fundamental ε i t z).mulVec (finiteSourceState L ε i z) b := by
  simp [h5TrialClockColumns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    p57Frame, h5TrialState, dite_eq_left hn, Units.val_mk0]

private theorem markedRoot (hJC : T_5_ft14_step_jet_calculus_v1)
    (hRes : T_6_jet_trunc_residue)
    (hUnit : ∀ {K : ℕ} (u : JetAlgebra K), residue K u ≠ 0 → IsUnit u)
    (K : ℕ) (d rate : ℂ → ℂ) (hd : AnalyticAt ℂ d 0) (hd0 : d 0 = 1)
    (hRate : rate =ᶠ[𝓝 (0 : ℂ)] fun ε => (d ε)⁻¹ ^ 2)
    (β e : ℂ) (he : β * e ^ 2 = 1) (x : JetAlgebra K) :
    (residue K x = e ∧ algebraMap ℂ _ β * x ^ 2 * jetTrunc K rate = 1) ↔
      x = algebraMap ℂ _ e * jetTrunc K d := by
  let y := algebraMap ℂ (JetAlgebra K) e * jetTrunc K d
  let b := algebraMap ℂ (JetAlgebra K) β
  let v := jetTrunc K rate
  have hn : d 0 ≠ 0 := by rw [hd0]; exact one_ne_zero
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at he
  have hy0 : residue K y = e := by
    rw [show y = algebraMap ℂ (JetAlgebra K) e * jetTrunc K d from rfl,
      map_mul, (residue K).commutes, hRes, hd0, mul_one]
    rfl
  have hi := (hJC.1.2.2.2.2.2.2.2.2.2.2.1 K hd hn).2
  have hInv : AnalyticAt ℂ (fun ε => (d ε)⁻¹) 0 := hd.inv hn
  have hVr : v = jetTrunc K (fun ε => (d ε)⁻¹) ^ 2 := by
    rw [show v = jetTrunc K rate from rfl, hJC.1.2.1 K hRate]
    simpa only [pow_two] using hJC.1.2.2.2.2.2.2.1 K hInv hInv
  have hCoeff : b * algebraMap ℂ (JetAlgebra K) e ^ 2 = 1 := by
    rw [show b = algebraMap ℂ (JetAlgebra K) β from rfl, ← map_pow, ← map_mul, he, map_one]
  have hy : b * y ^ 2 * v = 1 := by
    rw [hVr]
    calc
      b * y ^ 2 * jetTrunc K (fun ε => (d ε)⁻¹) ^ 2 =
          (b * algebraMap ℂ (JetAlgebra K) e ^ 2) *
            (jetTrunc K d * jetTrunc K (fun ε => (d ε)⁻¹)) ^ 2 := by dsimp [y]; ring
      _ = 1 := by rw [hCoeff, hi, one_pow, mul_one]
  constructor
  · rintro ⟨hx0,hx⟩
    have hCancel : IsUnit (b * v) := by
      apply IsUnit.of_mul_eq_one_right (y^2)
      calc
        y^2 * (b * v) = b * y^2 * v := by ring
        _ = 1 := hy
    have hSq : x ^ 2 = y ^ 2 := hCancel.mul_left_cancel (by
      calc
        (b * v) * x ^ 2 = b * x ^ 2 * v := by ring
        _ = 1 := hx
        _ = b * y ^ 2 * v := hy.symm
        _ = (b * v) * y ^ 2 := by ring)
    have hSum : IsUnit (x+y) := hUnit _ (by
      rw [map_add, hx0, hy0, ← two_mul]
      exact mul_ne_zero two_ne_zero he0)
    apply sub_eq_zero.mp
    apply hSum.mul_right_cancel
    calc
      (x-y)*(x+y) = x^2-y^2 := by ring
      _ = 0*(x+y) := by rw [hSq, sub_self, zero_mul]
  · intro hx
    rw [hx]
    exact ⟨hy0, hy⟩

private theorem actualTrialRoots
    (hClock : T_h_5_trial_clock_correction_v1) (hProv : T_h_5_trial_provisional_clock_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1) (hJC : T_5_ft14_step_jet_calculus_v1)
    (hRes : T_6_jet_trunc_residue) (hUnit : T_5_2_segre_embedding_v1)
    (hJBasic : T_5_jet_coeff_basic) (hJLift : T_5_jet_lift) :
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
    p ∈ a.base → HasFixedRuleSec5Transcript P a E →
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let R := E.trialReadout N p
    let L := (strictTrialRebundle C R).lift
    let K := N + 1
    (jetTrunc K (fun ε => L.density ε 0) = 1) ∧
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ C.overlap i j →
      let w := fun ε => ft4PolyTransition C.point ε i j z
      let h := fun ε => L.hitTime ε i j z
      let d₁ := fun ε => h5TrialClockColumns L ε i z (h ε) 0 0
      let d₂ := fun ε => finiteSourceState L ε j (w ε) 0
      let v₁ := jetTrunc K (fun ε => deriv (h5TrialClockAtHit C R ε i j z) 0)
      let v₂ := jetTrunc K (fun ε => deriv (h5TrialTargetClock C R ε i j z) 0)
      AnalyticAt ℂ d₁ 0 ∧ AnalyticAt ℂ d₂ 0 ∧ d₁ 0 = 1 ∧ d₂ 0 = 1 ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        deriv (h5TrialClockAtHit C R ε i j z) 0 = (d₁ ε)⁻¹ ^ 2 ∧
        deriv (h5TrialTargetClock C R ε i j z) 0 = (d₂ ε)⁻¹ ^ 2) ∧
      -- The coefficients in a central scalar frame with square map beta and mark e.
      -- The physical representatives of the rays and the two clocks stay fixed.
      ∀ (β e : ℂ), β * e ^ 2 = 1 →
        (∀ x : JetAlgebra K,
          (residue K x = e ∧ algebraMap ℂ _ β * x ^ 2 * v₁ = 1) ↔
            x = algebraMap ℂ _ e * jetTrunc K d₁) ∧
        (∀ x : JetAlgebra K,
          (residue K x = e ∧ algebraMap ℂ _ β * x ^ 2 * v₂ = 1) ↔
            x = algebraMap ℂ _ e * jetTrunc K d₂)) := by
  intro k P a E N p hp hFixed hTrial C R L K
  have hTrialData := hTrial
  obtain ⟨rpt,rdir,ρ,r,d,hHyp,hClass,_,_⟩ := hTrialData
  obtain ⟨_,hGraph,_,hDensity,hd0,hCan,_,_,_⟩ := hHyp
  have hExec := hFixed.1.1.2 p hp N
  have hRho := hGraph.2.2.2.2.2.2.2.2.2.1
  have hPointRadius : 0 < rpt := hGraph.2.2.1
  have hlift : jetCoeffLift N (1 : JetAlgebra N) = 1 := by
    apply (hJBasic (N + 1)).2.2.2.2.2
    intro k _
    rw [(hJLift N).2.1]
    have h1N : (1 : JetAlgebra N) = algebraMap ℂ (JetAlgebra N) 1 := (map_one _).symm
    have h1S : (1 : JetAlgebra (N + 1)) = algebraMap ℂ (JetAlgebra (N + 1)) 1 := (map_one _).symm
    rw [h1N, h1S, (hJBasic N).2.2.2.1, (hJBasic (N + 1)).2.2.2.1]
  constructor
  · change jetTrunc (N+1) (fun ε => R.lift.density ε 0) = 1
    rw [hCan.2.2.2.2.1, ← (hDensity 0 (mem_ball_self hPointRadius)).2.2]
    have hExt := hExec.2.2.2.2.2.2.2.2.2.2.2.1 (0 : MPt) (by rw [hCan.1]; exact mem_ball_self hPointRadius)
    rw [hExt, hExec.1.2.2.2.2.1, hlift]
  intro i j z hz w h d₁ d₂ v₁ v₂
  let c := fun ε => strictContactMultiplier C ε i j z
  have hOverlap := (hClock P a E N p hTrial).1 i j z hz
  have hStage := hCan.2.2.2.2.2.2.2.2.2.1
  have hInc := hStage.2.2.1.2.2.2.2.2 i j z hz
  have hRaw := hCan.2.2.2.2.2.2.2.1
  have hAn := hCan.2.2.2.2.2.2.2.2.2.2.1
  have hDom := hCan.2.2.1
  have hzChart := (hGraph.1.2.1 i j).2 hz
  have hτ0 : h 0 ∈ R.rayDomain i z := hInc.1
  have hτA : AnalyticAt ℂ h 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hwA : AnalyticAt ℂ w 0 := by
    apply analyticAt_pi_iff.mpr
    intro q
    have hAnp := (hStage.2.2.2.2 i j z hz q).1
    rw [hRaw] at hAnp
    exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => ft4PolyTransition C.point v.1 i j v.2 q)
      (f := fun ε : ℂ => (ε,z)) (x := 0) hAnp (analyticAt_id.prod analyticAt_const)
  have hwChart : w 0 ∈ C.chart j := by
    have hw0 : w 0 = fun q => residue (N+1) (C.point i j z q) :=
      funext fun q => hJC.1.1 _ _
    rw [hw0]
    exact (hGraph.1.2.1 j i).2 (hGraph.1.2.2.2.2.2.1 i j z hz).1
  have hzIn : R.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) R.pointRadius := by
    rw [hCan.1]
    exact (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan
      hzChart (mem_ball_self hRho)).2
  have hwIn : R.lift.rayPoint 0 j (w 0) 0 ∈ ball (0 : MPt) R.pointRadius := by
    rw [hCan.1]
    exact (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan
      hwChart (mem_ball_self hRho)).2
  have hd0' : ∀ x ∈ ball (0 : MPt) R.pointRadius, R.lift.density 0 x = 1 := by
    rw [hCan.1,hCan.2.2.2.2.1]
    exact hd0
  obtain ⟨hSi,hSi0⟩ := slice_state hJC hAn (i := i) (w := fun _ => z)
    analyticAt_const (Or.inl (Or.inl hzChart)) hzIn hd0'
  obtain ⟨hSj,hSj0⟩ := slice_state hJC hAn (i := j) (w := w)
    hwA (Or.inl (Or.inl hwChart)) hwIn hd0'
  have hzFlat : ft2RayBase i z ∈ ball (0 : MPt) R.pointRadius := by
    rw [← hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i z hzChart]
    exact hzIn
  have hEvClock := (hProv P a E N p hTrial i z hzChart hzFlat).2.2.1
  let A := fun ε => h5TrialClockColumns L ε i z (h ε)
  let S := d₂
  let J := fun ε => finiteSourceState L ε j (w ε) 1
  let B₀ := d₁
  let V := fun ε => c ε * A ε 1 0
  let r := fun ε => (![S ε - B₀ ε,J ε - V ε] : Fin 2 → ℂ)
  have hS0 : S 0 = 1 := congrFun hSj0 0
  have hSi00 : finiteSourceState L 0 i z 0 = 1 := congrFun hSi0 0
  have hSi0n : finiteSourceState L 0 i z 0 ≠ 0 := by rw [hSi00]; exact one_ne_zero
  have hSi0A : AnalyticAt ℂ (fun ε => finiteSourceState L ε i z 0) 0 := hSi 0
  have hEvS := hSi0A.continuousAt.eventually_ne hSi0n
  have hFAn := (hAn.2.2.2.1 i z (Or.inl hzChart) (h 0) hτ0).2.2.1
  have hFhit (b q : Fin 2) : AnalyticAt ℂ (fun ε => L.fundamental ε i (h ε) z b q) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 z b q)
      (f := fun ε => (ε,h ε)) (x := 0) (hFAn b q) (analyticAt_id.prod hτA)
  have hAcol (b : Fin 2) : AnalyticAt ℂ (fun ε => A ε b 0) 0 := by
    apply AnalyticAt.congr (f := fun ε => (L.fundamental ε i (h ε) z).mulVec (finiteSourceState L ε i z) b)
    · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      exact ((hFhit b 0).fun_mul (hSi 0)).fun_add ((hFhit b 1).fun_mul (hSi 1))
    · exact hEvS.mono fun ε hn => (first_column L ε i z (h ε) hn b).symm
  have hB0A : AnalyticAt ℂ B₀ 0 := hAcol 0
  have hcheck := hClass.2.1 i j z hz
  have hRawRel : (fun ε => finiteSourceOpticalDefect L ε i j z) =ᶠ[𝓝 (0 : ℂ)] r := by
    filter_upwards [hEvS] with ε hn
    rw [raw_defect, (hD9.1 C R ε i j z).1, (hD9.1 C R ε i j z).2]
    rw [← Matrix.mulVec_mulVec]
    have he : (R.lift.fundamental ε i (R.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState L ε i z) = fun b => A ε b 0 :=
      funext fun b => (first_column L ε i z (h ε) hn b).symm
    rw [he]
    have hdiag : (!![1,0;0,c ε] : P57Matrix ℂ).mulVec (fun b => A ε b 0) =
        ![B₀ ε,V ε] := by
      funext b
      fin_cases b <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,B₀,V,A,d₁]
    change finiteSourceState L ε j (w ε) - (!![1,0;0,c ε] : P57Matrix ℂ).mulVec
      (fun b => A ε b 0) = r ε
    rw [hdiag]
    funext b
    fin_cases b <;> rfl
  have hRawSlot (b : Fin 2) : (fun ε => finiteSourceOpticalDefect L ε i j z b) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => r ε b) := hRawRel.mono fun ε hε => congrFun hε b
  have hLo (b : Fin 2) : jetTrunc N (fun ε => r ε b) = 0 :=
    (hJC.1.2.1 N (hRawSlot b)).symm.trans (hcheck b)
  have hB00 : B₀ 0 = 1 := by
    have he := congrArg (residue N) (hLo 0)
    rw [hRes] at he
    have hEq : S 0 - B₀ 0 = 0 := by simpa [r] using he
    exact (sub_eq_zero.mp hEq).symm.trans hS0
  have hRates : ∀ᶠ ε in 𝓝 (0 : ℂ),
      deriv (h5TrialClockAtHit C R ε i j z) 0 = (d₁ ε)⁻¹ ^ 2 ∧
      deriv (h5TrialTargetClock C R ε i j z) 0 = (d₂ ε)⁻¹ ^ 2 := by
    filter_upwards [hOverlap.2.1, hEvClock, hOverlap.2.2.2.1] with ε hv he htar
    obtain ⟨hcn,ht,_,hb⟩ := hv
    have hτ := he.2.2.2.2 (h ε) ht hb
    have hLin : HasDerivAt (fun s : ℂ => h ε + c ε * s) (c ε) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (c ε)).const_add (h ε)
    have hτ' : HasDerivAt (h5TrialProvisionalClock L ε i z) ((d₁ ε)⁻¹ ^ 2)
        ((fun s : ℂ => h ε + c ε * s) 0) := by simpa using hτ
    have hDer := (((hτ'.comp 0 hLin).sub_const
      (h5TrialProvisionalClock L ε i z (h ε))).const_mul ((c ε)⁻¹))
    change HasDerivAt (h5TrialClockAtHit C R ε i j z) ((c ε)⁻¹ * ((d₁ ε)⁻¹ ^ 2 * c ε)) 0 at hDer
    rw [mul_left_comm, inv_mul_cancel₀ hcn, mul_one] at hDer
    exact ⟨hDer.deriv, htar.1⟩
  refine ⟨hB0A, hSj 0, hB00, hS0, hRates, ?_⟩
  intro β e he
  exact ⟨fun x => markedRoot hJC hRes hUnit.1 K d₁ _ hB0A hB00
      (hRates.mono fun _ hv => hv.1) β e he x,
    fun x => markedRoot hJC hRes hUnit.1 K d₂ _ (hSj 0) hS0
      (hRates.mono fun _ hv => hv.2) β e he x⟩


theorem S_h_5_trial_marked_density_frames_v1_v1
    (hClock : T_h_5_trial_clock_correction_v1) (hProv : T_h_5_trial_provisional_clock_v1)
    (hD9 : T_h_5_d9_executed_finite_trial_v1) (hJC : T_5_ft14_step_jet_calculus_v1)
    (hRes : T_6_jet_trunc_residue) (hUnit : T_5_2_segre_embedding_v1)
    (hJBasic : T_5_jet_coeff_basic) (hJLift : T_5_jet_lift)
    (hRoot : T_d_1_marked_density_frame_comparison) :
    T_h_5_trial_marked_density_frames_v1 := by
  refine ⟨actualTrialRoots hClock hProv hD9 hJC hRes hUnit hJBasic hJLift, ?_⟩
  intro ι κ Λ C D h hC hD hMatched i j y s₀ x a b A B q Q hy hj hx hx₀ hpts u τ₁ τ₂
    r₁ r₂ hRate₁ hr₁ B₁ B₂ m
  obtain ⟨hu,_,hDer,hInv,_⟩ := hMatched i j y s₀ x a b A B q Q hy hj hx hx₀ hpts
  have hr₂ : r₂ = u⁻¹ * r₁ := hDer.eq_of_nhds
  have hr₂nz : r₂ ≠ 0 := by rw [hr₂]; exact mul_ne_zero (inv_ne_zero hu) hr₁
  have hRate₂ : AnalyticAt ℂ (deriv τ₂) s₀ := by
    have hScaled : AnalyticAt ℂ (fun s => u⁻¹ * deriv τ₁ s) s₀ := analyticAt_const.fun_mul hRate₁
    exact hScaled.congr hDer.symm
  have he₁ : C.e0 ≠ 0 := hC.2.2.2.2.2.1
  have hβ₁ : C.beta0 ≠ 0 := hC.2.2.2.2.2.2.1
  have hs₁ : C.beta0 * C.e0 ^ 2 = 1 := hC.2.2.2.2.2.2.2.1
  have he₂ : D.e0 ≠ 0 := hD.2.2.2.2.2.1
  have hβ₂ : D.beta0 ≠ 0 := hD.2.2.2.2.2.2.1
  have hs₂ : D.beta0 * D.e0 ^ 2 = 1 := hD.2.2.2.2.2.2.2.1
  have hβm : D.beta0 * m ^ 2 = C.beta0 := by
    change D.beta0 * (D.e0 / C.e0)^2 = C.beta0
    rw [div_pow, ← mul_div_assoc, hs₂]
    exact (div_eq_iff (pow_ne_zero _ he₁)).2 hs₁.symm
  have hm : m * C.e0 = D.e0 := div_mul_cancel₀ _ he₁
  have hmn : m ≠ 0 := div_ne_zero he₂ he₁
  have hCross : B₂ * m ^ 2 = u * B₁ := by
    dsimp [B₁, B₂]
    rw [div_mul_eq_mul_div, hβm, hr₂]
    field_simp [hu, hr₁]
  have hSq₁ : C.e0 ^ 2 * B₁ = r₁⁻¹ := by
    dsimp [B₁]
    rw [← mul_div_assoc, mul_comm (C.e0 ^ 2), hs₁, one_div]
  have hSq₂ : D.e0 ^ 2 * B₂ = r₂⁻¹ := by
    dsimp [B₂]
    rw [← mul_div_assoc, mul_comm (D.e0 ^ 2), hs₂, one_div]
  have hB₁ : B₁ ≠ 0 := div_ne_zero hβ₁ hr₁
  have hB₂ : B₂ ≠ 0 := div_ne_zero hβ₂ hr₂nz
  obtain ⟨σ₁,hσ₁,hσ₁₀,hId₁,hUni₁⟩ := hRoot s₀ (fun s => (deriv τ₁ s)⁻¹)
    (fun _ => B₁) C.e0 (hRate₁.inv hr₁) analyticAt_const hB₁ he₁ hSq₁
  obtain ⟨_,_,_,_,hUni₂⟩ := hRoot s₀ (fun s => (deriv τ₂ s)⁻¹)
    (fun _ => B₂) D.e0 (hRate₂.inv hr₂nz) analyticAt_const hB₂ he₂ hSq₂
  let σ₂ := fun s => m * σ₁ s
  have hσ₂ : AnalyticAt ℂ σ₂ s₀ := analyticAt_const.fun_mul hσ₁
  have hσ₂₀ : σ₂ s₀ = D.e0 := by change m * σ₁ s₀ = D.e0; rw [hσ₁₀,hm]
  have hBoth : ∀ᶠ s in 𝓝 s₀, σ₁ s ≠ 0 ∧ σ₂ s ≠ 0 ∧
      B₁ * σ₁ s ^ 2 = (deriv τ₁ s)⁻¹ ∧ B₂ * σ₂ s ^ 2 = (deriv τ₂ s)⁻¹ ∧
      σ₂ s = m * σ₁ s := by
    filter_upwards [hId₁,hInv] with s hs hi
    have hOne : B₁ * σ₁ s ^ 2 = (deriv τ₁ s)⁻¹ := by rw [mul_comm]; exact hs.2
    have hTwo : B₂ * σ₂ s ^ 2 = (deriv τ₂ s)⁻¹ := by
      change B₂ * (m * σ₁ s) ^ 2 = (deriv τ₂ s)⁻¹
      rw [mul_pow, ← mul_assoc, hCross, mul_assoc, hOne, hi]
    exact ⟨hs.1,mul_ne_zero hmn hs.1,hOne,hTwo,rfl⟩
  refine ⟨hr₂,hCross,σ₁,σ₂,hσ₁,hσ₂,hσ₁₀,hσ₂₀,hBoth,?_,?_⟩
  · intro σ hσ hσ₀ hsq
    exact hUni₁ σ hσ hσ₀ (hsq.mono fun s hs => (mul_comm (σ s ^ 2) B₁).trans hs)
  · intro σ hσ hσ₀ hsq
    have hs := hUni₂ σ hσ hσ₀ (hsq.mono fun s hs => (mul_comm (σ s ^ 2) B₂).trans hs)
    have h₂ := hUni₂ σ₂ hσ₂.continuousAt hσ₂₀
      (hBoth.mono fun s hs => (mul_comm (σ₂ s ^ 2) B₂).trans hs.2.2.2.1)
    exact hs.trans h₂.symm

end ProjectiveTwistorEinsteinGerms.Cards
end
