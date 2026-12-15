module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_local_finite_phase_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_phase_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

private theorem slice_small_amplitude {z : P9Pt} {P : ℂ × P9Pt → Prop}
    (h : ∀ᶠ a in 𝓝 ((0 : ℂ), z), P a) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ ε in 𝓝 (0 : ℂ), P (ε, y) := by
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp h
  have hSmall : ∀ᶠ y in 𝓝 z, y ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  filter_upwards [hSmall] with y hy
  have hTime : ∀ᶠ a : ℂ in 𝓝 0, a ∈ Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
  filter_upwards [hTime] with ε he
  exact hBall (y := (ε, y)) (by rw [Prod.dist_eq]; exact max_lt he hy)

theorem S_9_7_actual_local_finite_phase_square_v1_v1
    (hPhaseSquare : T_9_7_finite_contact_phase_square_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hFlatCharts : T_5_flat_charts_cocycle) :
    T_9_7_actual_local_finite_phase_square_v1 := by
  intro N C Q L Y S i j z Z c raw rawC P d hC hRead hStrict hLift hOverlap hz' hZ hP hd hNorm hSquare q hq hProj left right
  let z' := k5Transition i j z
  have hModel := hStrict.2.1 i j hOverlap
  have hFlatMul : k5Multiplier i j z ≠ 0 := by
    have hReverse := (hFlatCharts.2.1 i j z hModel).1
    have hProd := (hFlatCharts.2.2.1 i j i z hModel hReverse).2.2
    intro hzero
    rw [hzero, mul_zero, (hFlatCharts.1 i z).2.2] at hProd
    exact zero_ne_one hProd
  have hz := (hC.2.1 i j).2 hOverlap
  have hraw0 : raw 0 z = z' := by
    have h := hStrict.2.2 i j z hOverlap
    simpa only [← hLift] using h
  have hrawA : AnalyticAt ℂ (fun u : ℂ × P9Pt => raw u.1 u.2) (0, z) := by
    apply AnalyticAt.pi
    intro a
    have h := (hRead.2.2.2.2 i j z hOverlap a).1
    simpa only [← hLift] using h
  have hrawCA : AnalyticAt ℂ (fun u : ℂ × P9Pt => rawC u.1 u.2) (0, z) := by
    have h := (hStrict.1.1 i j z hOverlap).1
    simpa only [← hLift] using h
  have hrawC0 : rawC 0 z ≠ 0 := by
    have h := (hStrict.1.1 i j z hOverlap).2
    have h' : rawC 0 z = k5Multiplier i j z := by simpa only [← hLift] using h
    rwa [h']
  have hZ0 : Z i 0 z = z := (hZ i z hz).2.1.self_of_nhds
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hCong := hCal.1.2.1
  have hConstant := hCal.1.2.2.1
  have hExpr (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (a : ℂ) :
      jetTrunc N (fun ε => f ε * a) = jetTrunc N f * algebraMap ℂ (JetAlgebra N) a := by
    have ha : AnalyticAt ℂ (fun _ : ℂ => a) 0 := analyticAt_const
    exact (hMul N hf ha).trans (congrArg (jetTrunc N f * ·) (hConstant N a))
  have hLine (y : P9Pt) : AnalyticAt ℂ (fun ε : ℂ => (ε, y)) 0 := analyticAt_id.prod analyticAt_const
  have hRawContact (v : P9Pt) :
      jetTrunc N (fun ε => k5Alpha (raw ε z) (fderiv ℂ (raw ε) z v)) =
        jetTrunc N (fun ε => rawC ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v) := by
    have h := hStrict.1.2.1 i j z hOverlap v
    have hEq : jetTrunc N (fun ε => k5Alpha (raw ε z) (fderiv ℂ (raw ε) z v)) =
        jetTrunc N (fun ε => rawC ε z * k5Alpha z v) := by
      simpa only [← hLift] using h
    exact hEq.trans (hExpr _ (hrawCA.comp (f := fun ε : ℂ => (ε, z)) (hLine z)) _)
  have hTarget : ∀ᶠ y in 𝓝 z', ∀ v : P9Pt,
      jetTrunc N (fun ε => k5Alpha (Z j ε y) (fderiv ℂ (Z j ε) y v)) =
        jetTrunc N (fun ε => c j ε y) * algebraMap ℂ (JetAlgebra N) (k5Alpha y v) := by
    have hOpen : IsOpen (C.chart j) := (hC.2.2.1 j).1 ▸ (hC.2.1 j j).1
    exact (show ∀ᶠ y in 𝓝 z', y ∈ C.chart j from hOpen.mem_nhds hz').mono
      (fun y hy => (hZ j y hy).2.2.2.2)
  have hNormContact : ∀ᶠ y in 𝓝 z, ∀ v : P9Pt,
      jetTrunc N (fun ε => k5Alpha (P ε y) (fderiv ℂ (P ε) y v)) =
        jetTrunc N (fun ε => d ε y) * algebraMap ℂ (JetAlgebra N) (k5Alpha y v) := by
    have ins : ContinuousAt (fun y : P9Pt => ((0 : ℂ), y)) z :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [slice_small_amplitude hNorm, ins.tendsto.eventually hd.eventually_analyticAt] with y hy ha
    intro v
    have hEq : (fun ε => k5Alpha (P ε y) (fderiv ℂ (P ε) y v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => d ε y * k5Alpha y v) := by
      filter_upwards [hy] with ε he
      exact he.2.2 v
    exact (hCong N hEq).trans (hExpr _ (ha.comp (f := fun ε : ℂ => (ε, y)) (hLine y)) _)
  have hMove : ContinuousAt (fun a : ℂ × P9Pt => (a.1, Z i a.1 a.2)) (0, z) :=
    continuousAt_fst.prodMk (hZ i z hz).1.continuousAt
  have hMove' := hMove.tendsto
  simp only [hZ0] at hMove'
  have hPoint : ∀ᶠ y in 𝓝 z, jetTruncVec N (fun ε => Z j ε (raw ε y)) =
      jetTruncVec N (fun ε => P ε (Z i ε y)) := by
    filter_upwards [hSquare, slice_small_amplitude (hMove'.eventually hNorm)] with y hs hm
    refine hs.trans ?_
    funext a
    exact hCong N (hm.mono fun ε he => congrArg (fun v : P9Pt => v a) he.1)
  let A : Bool → ℂ → P9Pt → P9Pt := fun b => Bool.rec raw (Z i) b
  let B : Bool → ℂ → P9Pt → P9Pt := fun b => Bool.rec (Z j) P b
  let cA : Bool → ℂ → P9Pt → ℂ := fun b => Bool.rec rawC (c i) b
  let cB : Bool → ℂ → P9Pt → ℂ := fun b => Bool.rec (c j) d b
  apply hPhaseSquare N A B cA cB q hq
  · rw [hProj]
    intro b
    cases b
    · simpa only [A, B, cA, cB, hraw0] using And.intro hrawA
        (And.intro hrawCA (And.intro (hZ j z' hz').1
          (And.intro (hZ j z' hz').2.2.1 (And.intro hrawC0
            (And.intro (by rw [(hZ j z' hz').2.2.2.1]; exact one_ne_zero : c j 0 z' ≠ 0)
              (And.intro hRawContact hTarget))))))
    · simpa only [A, B, cA, cB, hZ0] using And.intro (hZ i z hz).1
        (And.intro (hZ i z hz).2.2.1 (And.intro hP
          (And.intro hd (And.intro (by rw [(hZ i z hz).2.2.2.1]; exact one_ne_zero : c i 0 z ≠ 0)
            (And.intro hNorm.self_of_nhds.2.1
              (And.intro (hZ i z hz).2.2.2.2 hNormContact))))))
  · rw [hProj]
    exact hPoint

end ProjectiveTwistorEinsteinGerms.Cards

end
