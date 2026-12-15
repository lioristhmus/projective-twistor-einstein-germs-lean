module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_torsor_parent_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology

private theorem rtContact (x : P9Pt) : AnalyticAt ℂ k5AlphaCLM x := by
  let e (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let D : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ) := (e 2).smulRight (e 1) + (e 3).smulRight (e 4)
  have heq : k5AlphaCLM = fun y => e 0 + D y := by
    funext y
    ext v
    simp [k5AlphaCLM,D,e,add_assoc]
  rw [heq]
  exact analyticAt_const.add (D.analyticAt x)

private theorem rtContactRead (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM,p81ContactForm]

private theorem rtScaleOne (x : P9Pt) : AnalyticAt ℂ (fun y => f1ContactToPhase y 1) x := by
  have h (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) x :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt x
  unfold f1ContactToPhase
  refine (AnalyticAt.pi (fun i => ?_)).prod (AnalyticAt.pi (fun i => ?_))
  · fin_cases i
    · exact h 0
    · exact h 1
    · exact h 4
  · fin_cases i
    · exact analyticAt_const
    · change AnalyticAt ℂ (fun y : P9Pt => 1 * y 2) x
      simpa only [one_mul] using h 2
    · change AnalyticAt ℂ (fun y : P9Pt => 1 * y 3) x
      simpa only [one_mul] using h 3

private theorem rtPhaseContact (y : P9Pt) : f1PhaseToContact (f1ContactToPhase y 1) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact,f1ContactToPhase]

private theorem rtDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × P9Pt → P9Pt) (p : E × P9Pt) (h : DifferentiableAt ℂ f p) (v : P9Pt) :
    fderiv ℂ (fun y : P9Pt => f (p.1,y)) p.2 v = fderiv ℂ f p (0,v) := by
  let L : P9Pt →L[ℂ] E × P9Pt := (0 : P9Pt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ P9Pt)
  have hL : HasFDerivAt (fun y : P9Pt => (p.1,y)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact congrArg (fun D : P9Pt →L[ℂ] P9Pt => D v) (h.hasFDerivAt.comp p.2 hL).fderiv

theorem S_h_1_relative_torsor_parent_v1_v1 : T_h_1_relative_torsor_parent_v1 := by
  intro E ι _ _ B P Λ O Qh C hP hPar hInd hSky hΦ L hOpenL hL hConic hLiftSome hLog hRead hSame
  have hMap (i j : ι) : MapsTo (fun y : E × P9Pt => (y.1,f1ContactToPhase y.2 1))
      (h1RelativeContactOverlapV1 B C i j) (L i j) := by
    intro y hy
    obtain ⟨t,ht,htL⟩ := hLiftSome i j y hy
    have hMem := hConic i j y.1 (f1ContactToPhase y.2 t) htL t⁻¹ (inv_ne_zero ht)
    have hEq : ((f1ContactToPhase y.2 t).1,t⁻¹ • (f1ContactToPhase y.2 t).2) =
        f1ContactToPhase y.2 1 := by
      apply Prod.ext
      · rfl
      · funext k
        fin_cases k <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, ht]
    change (y.1, ((f1ContactToPhase y.2 t).1,t⁻¹ • (f1ContactToPhase y.2 t).2)) ∈ L i j at hMem
    rw [hEq] at hMem
    exact hMem
  have hFoot (i j : ι) : (fun y : E × P9Pt => (y.1,f1ContactToPhase y.2 1)) ⁻¹' L i j =
      h1RelativeContactOverlapV1 B C i j := by
    ext y
    change (y.1,f1ContactToPhase y.2 1) ∈ L i j ↔ y.1 ∈ B ∧ y.2 ∈ (O y.1).OY i j
    refine ⟨?_,fun hy => hMap i j (show y ∈ h1RelativeContactOverlapV1 B C i j from hy)⟩
    intro hy
    obtain ⟨hyB,hyOp⟩ := hL i j _ hy
    have hproj : f1PhaseToContact (f1ContactToPhase y.2 1) ∈ (O y.1).OY i j :=
      ((hInd y.1 hyB).2.2.2.2.2.1 i j).1 hyOp
    exact ⟨hyB,by simpa only [rtPhaseContact] using hproj⟩
  have hOpen (i j : ι) : IsOpen (h1RelativeContactOverlapV1 B C i j) := by
    rw [← hFoot i j]
    refine (hOpenL i j).preimage (continuous_iff_continuousAt.2 fun y => ?_)
    exact (analyticAt_fst.prod ((rtScaleOne y.2).comp analyticAt_snd)).continuousAt
  have hDarboux s (hs : s ∈ B) := (hInd s hs).2.2.2.1
  have hCal s (hs : s ∈ B) := (hInd s hs).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtlas s (hs : s ∈ B) := (hCal s hs).1.1
  have hCh i : h1RelativeContactChartV1 B C i = h1RelativeContactOverlapV1 B C i i := by
    ext p
    change (p.1 ∈ B ∧ p.2 ∈ (O p.1).UY i) ↔ (p.1 ∈ B ∧ p.2 ∈ (O p.1).OY i i)
    apply and_congr_right
    intro hs
    have hEq : (O p.1).OY i i = (O p.1).UY i := ((hAtlas p.1 hs).2.2.1 i).1
    rw [hEq]
  have hαEq i (p : E × P9Pt) (hp : p ∈ h1RelativeContactChartV1 B C i) :
      (O p.1).alphaY i p.2 = k5AlphaCLM p.2 := by
    ext v
    rw [rtContactRead]
    exact hDarboux _ hp.1 i p.2 hp.2 v
  have hα i : AnalyticOnNhd ℂ (fun p : E × P9Pt => (C p.1).alpha i p.2)
      (h1RelativeContactChartV1 B C i) := by
    intro p hp
    have hChartO : IsOpen (h1RelativeContactChartV1 B C i) := hCh i ▸ hOpen i i
    refine ((rtContact p.2).comp analyticAt_snd).congr ?_
    filter_upwards [hChartO.mem_nhds hp] with y hy
    exact (hαEq i y hy).symm
  refine ⟨hP,hPar,fun p hp => hAtlas _ (hPar hp).1,hSky,
    fun p hp => (hCal _ (hPar hp).1).2.2.2.1,
    hOpen,hΦ,hα,?_,hRead,hSame⟩
  intro i j p hp
  let f : E × P9Pt → P9Pt := fun y => (O y.1).phiY i j y.2
  let e : P9Pt := Pi.single 0 1
  let g (y : E × P9Pt) : P9Pt := fderiv ℂ f y (0,e)
  have hMult (y : E × P9Pt) (hy : y ∈ h1RelativeContactOverlapV1 B C i j) :
      (O y.1).cY i j y.2 = p81ContactForm (f y) (g y) := by
    have hA := hAtlas _ hy.1
    have hi := (hA.2.1 i j).2 hy.2
    have hji := hA.2.2.2.2.1 i j hy.2
    have hj := (hA.2.1 j i).2 hji
    have hC := (hCal _ hy.1).1.2.1.2.2.2.2 i j y.2 hy.2 e
    change (O y.1).alphaY j (f y) (fderiv ℂ ((O y.1).phiY i j) y.2 e) =
      (O y.1).cY i j y.2 * (O y.1).alphaY i y.2 e at hC
    rw [hDarboux _ hy.1 j (f y) hj, hDarboux _ hy.1 i y.2 hi] at hC
    rw [rtDerivative f y (hΦ i j y hy).differentiableAt e] at hC
    simpa [g,e,p81ContactForm] using hC.symm
  have hG : AnalyticAt ℂ g p :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0,e) : E × P9Pt)).analyticAt _).comp ((hΦ i j).fderiv p hp)
  have hCAn : AnalyticAt ℂ (fun y : E × P9Pt => (O y.1).cY i j y.2) p := by
    have hf : AnalyticAt ℂ f p := hΦ i j p hp
    have af (k : Fin 5) := ((ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ).analyticAt _).comp hf
    have ag (k : Fin 5) := ((ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ).analyticAt _).comp hG
    have hExpr : AnalyticAt ℂ (fun y => p81ContactForm (f y) (g y)) p :=
      ((ag 0).add ((af 2).mul (ag 1))).add ((af 3).mul (ag 4))
    refine hExpr.congr ?_
    filter_upwards [(hOpen i j).mem_nhds hp] with y hy
    exact (hMult y hy).symm
  have hCne : (O p.1).cY i j p.2 ≠ 0 := by
    have hA := hAtlas _ hp.1
    have hji := hA.2.2.2.2.1 i j hp.2
    have hb := (hCal _ hp.1).1.2.1.1
    have hprod := hb.2.2 i j i p.2 hp.2 hji
    rw [hb.2.1 i p.2 ((hA.2.1 i j).2 hp.2)] at hprod
    intro h0
    change (O p.1).cY j i ((O p.1).phiY i j p.2) * (O p.1).cY i j p.2 = 1 at hprod
    rw [h0,mul_zero] at hprod
    exact zero_ne_one hprod
  let lift (y : E × P9Pt) := (y.1,f1ContactToPhase y.2 1)
  have hLift : AnalyticAt ℂ lift p :=
    analyticAt_fst.prod ((rtScaleOne p.2).comp analyticAt_snd)
  have hReadLog : AnalyticAt ℂ (fun y => f1UnitLog ((O y.1).u1Torsor i j) (lift y).2) p :=
    (hLog i j (lift p) (hMap i j hp)).comp_of_eq hLift rfl
  have hShift (y : E × P9Pt) (hy : y ∈ h1RelativeContactOverlapV1 B C i j) :
      f1UnitLog ((O y.1).u1Torsor i j) (lift y).2 =
        (O y.1).cY i j y.2 * (O y.1).u1Shift i j y.2 := by
    have hAt := hL i j (lift y) (hMap i j hy)
    have h := ((hInd _ hy.1).2.2.2.2.2.2.2.2.2.1 i j).2.2 (lift y).2 hAt.2
    change f1UnitLog ((O y.1).u1Torsor i j) (lift y).2 =
      (O y.1).cY i j (f1PhaseToContact (f1ContactToPhase y.2 1)) *
        ((f1ContactToPhase y.2 1).2 0)⁻¹ *
        (O y.1).u1Shift i j (f1PhaseToContact (f1ContactToPhase y.2 1)) at h
    simpa only [rtPhaseContact, show (f1ContactToPhase y.2 1).2 0 = 1 from rfl, inv_one, mul_one] using h
  refine (hReadLog.div hCAn hCne).congr ?_
  filter_upwards [(hOpen i j).mem_nhds hp,
    hCAn.continuousAt.eventually_ne hCne] with y hy hn
  change f1UnitLog ((O y.1).u1Torsor i j) (lift y).2 / (O y.1).cY i j y.2 =
    (O y.1).u1Shift i j y.2
  rw [hShift y hy]
  exact mul_div_cancel_left₀ _ hn

end ProjectiveTwistorEinsteinGerms.Cards
end
