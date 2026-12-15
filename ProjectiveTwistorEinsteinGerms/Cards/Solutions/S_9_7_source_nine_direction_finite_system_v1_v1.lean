module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_source_nine_direction_finite_system_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private def sourceNineIndex : Fin 4 ≃ Index where
  toFun := ![(0,0), (1,0), (0,1), (1,1)]
  invFun a := ![![0, 2], ![1, 3]] a.1 a.2
  left_inv k := by fin_cases k <;> rfl
  right_inv a := by obtain ⟨a₁,a₂⟩ := a; fin_cases a₁ <;> fin_cases a₂ <;> rfl

private theorem sourceNineSlotAnalytic (R : SourceStageReadout) (x : MPt) (q : K5Dir) (a : Index)
    (h : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => R.lift.graph p.1 (false,false) p.2.1 p.2.2)
      (0, x, q)) :
    AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => R.lift.graph ε (false,false) y q) x (Pi.single a 1)) 0 := by
  let E : ℂ × MPt → ℂ × MPt × K5Dir := fun w => (w.1, w.2, q)
  let f : ℂ × MPt → ℂ := fun w => R.lift.graph w.1 (false,false) w.2 q
  have hE : AnalyticAt ℂ E (0, x) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hSrc : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => R.lift.graph p.1 (false,false) p.2.1 p.2.2)
      (E (0, x)) := h
  have hf : AnalyticAt ℂ f (0, x) := hSrc.comp hE
  let w : MPt := Pi.single a 1
  have hD : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ f p ((0 : ℂ), w)) (0, x) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), w)).analyticAt _).comp hf.fderiv
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  refine ((hD.comp (f := fun ε : ℂ => (ε, x)) hLine).congr ?_)
  filter_upwards [hLine.continuousAt.eventually hf.eventually_analyticAt] with ε hε
  have hS : HasFDerivAt (fun y : MPt => (ε, y)) (ContinuousLinearMap.inr ℂ ℂ MPt) x :=
    (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
  have hDiff := (hε.differentiableAt.hasFDerivAt.comp x hS).fderiv
  exact (congrArg (fun K : MPt →L[ℂ] ℂ => K w) hDiff).symm

theorem S_9_7_source_nine_direction_finite_system_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_source_nine_direction_finite_system_v1 := by
  intro N C R x hRead hReg hx hRawSym idx v H g
  let e := sourceNineIndex
  let A := fun ε : ℂ => R.lift.auxMetric ε x
  let B := fun ε : ℂ => (A ε)⁻¹
  let jt := jetTrunc N
  obtain ⟨_, hCong, hConst, hZero, hOne, _, hMul, _, _, hSum, _⟩ := hCal.1
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  have hA (a b : Index) : AnalyticAt ℂ (fun ε => A ε a b) 0 :=
    (hReg.2.2.1 x hx a b).comp (f := fun ε : ℂ => (ε, x)) hLine
  have hA0 : (A 0).det ≠ 0 := (hRead.2.2.1.2.1 x hx).1
  have hB : ∀ a b : Index, AnalyticAt ℂ (fun ε => B ε a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component A hA hA0
  have hDet : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hA0
  have hGrid (j : Fin 9) :
      let q := nineDirectionGrid (K := ℂ) j
      q.1 ∈ ({-1,0,1} : Set ℂ) ∧ q.2 ∈ ({-1,0,1} : Set ℂ) ∧ ‖(![q.1,q.2] : K5Dir)‖ ≤ 1 := by
    intro q
    fin_cases j <;> simp [q, nineDirectionGrid, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
  have hCov (j : Fin 9) (a : Index) :
      AnalyticAt ℂ (fun ε => nineGraphCovectors (R.lift.graph ε (false,false)) x j a) 0 := by
    let q := nineDirectionGrid (K := ℂ) j
    exact sourceNineSlotAnalytic R x ![q.1,q.2] a
      (hReg.1 (false,false) x hx _ ((hGrid j).2.2.trans_lt hRead.2.1))
  have hv (j : Fin 9) (r : Fin 4) :
      v j r = jt (fun ε => nineGraphCovectors (R.lift.graph ε (false,false)) x j (e r)) := by
    fin_cases r <;> rfl
  let truncM : (ℂ → Matrix Index Index ℂ) → Matrix (Fin 4) (Fin 4) (JetAlgebra N) :=
    fun m r c => jt (fun ε => m ε (e r) (e c))
  have invLaw (m n : ℂ → Matrix Index Index ℂ)
      (hm : ∀ a b : Index, AnalyticAt ℂ (fun ε => m ε a b) 0)
      (hn : ∀ a b : Index, AnalyticAt ℂ (fun ε => n ε a b) 0)
      (hp : ∀ᶠ ε in 𝓝 (0 : ℂ), m ε * n ε = 1) : truncM m * truncM n = 1 := by
    ext r c
    change (∑ d : Fin 4, jt (fun ε => m ε (e r) (e d)) * jt (fun ε => n ε (e d) (e c))) = _
    have hTerms : jetTrunc N (fun ε => ∑ d : Fin 4, m ε (e r) (e d) * n ε (e d) (e c)) =
        ∑ d : Fin 4, jetTrunc N (fun ε => m ε (e r) (e d)) * jetTrunc N (fun ε => n ε (e d) (e c)) :=
      (hSum N Finset.univ (fun d ε => m ε (e r) (e d) * n ε (e d) (e c))
        (fun d _ => (hm _ _).fun_mul (hn _ _))).trans (Finset.sum_congr rfl fun d _ =>
          hMul N (hm (e r) (e d)) (hn (e d) (e c)))
    have hId : (fun ε => ∑ d : Fin 4, m ε (e r) (e d) * n ε (e d) (e c)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => if r = c then 1 else 0 := by
      filter_upwards [hp] with ε hε
      rw [Equiv.sum_comp e (fun a => m ε (e r) a * n ε a (e c))]
      change (m ε * n ε) (e r) (e c) = _
      rw [hε, Matrix.one_apply]
      simp only [e.injective.eq_iff]
    have hIndicator : jetTrunc N (fun _ => if r = c then 1 else 0) =
        if r = c then 1 else 0 := by
      by_cases he : r = c
      · simpa only [ite_eq_left he] using hOne N
      · simpa only [ite_eq_right he] using hZero N
    exact hTerms.symm.trans ((hCong N hId).trans (hIndicator.trans (by rw [Matrix.one_apply])))
  have hInvLeft : H * g = 1 :=
    invLaw B A hB hA (hDet.mono fun ε hε => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hε))
  have hInvRight : g * H = 1 :=
    invLaw A B hA hB (hDet.mono fun ε hε => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hε))
  have hgSym : g.IsSymm := by
    ext r c
    change jt (fun ε => A ε (e c) (e r)) = jt (fun ε => A ε (e r) (e c))
    have hLift := (hRead.2.2.1.2.2.2.1 x hx).2
    rw [show jt (fun ε => A ε (e c) (e r)) = _ from hLift (e c) (e r),
      show jt (fun ε => A ε (e r) (e c)) = _ from hLift (e r) (e c)]
    exact hCong N (hRawSym.mono fun ε hε => congrArg
      (R.lift.density ε x ^ 2 * ·) (hε (e c) (e r)))
  have hHSym : H.IsSymm := by
    calc
      H.transpose = H.transpose * 1 := (Matrix.mul_one _).symm
      _ = H.transpose * (g * H) := by rw [hInvRight]
      _ = (H.transpose * g.transpose) * H := by rw [hgSym.eq, Matrix.mul_assoc]
      _ = (g * H).transpose * H := by rw [Matrix.transpose_mul]
      _ = H := by rw [hInvRight, Matrix.transpose_one, Matrix.one_mul]
  have hTrace := (hRead.2.2.1.2.1 x hx).2.1
  change jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * B ε a b) =
    jetTrunc N (fun _ => (4 : ℂ)) at hTrace
  rw [hSum N Finset.univ (fun a ε => ∑ b : Index, FixedTangent.metric a b * B ε a b)
    (fun a _ => Finset.analyticAt_fun_sum _ (fun b _ => analyticAt_const.fun_mul (hB a b)))] at hTrace
  have hInner (a : Index) :
      jetTrunc N (fun ε => ∑ b : Index, FixedTangent.metric a b * B ε a b) =
        ∑ b : Index, algebraMap ℂ (JetAlgebra N) (FixedTangent.metric a b) * jetTrunc N (fun ε => B ε a b) := by
    rw [hSum N Finset.univ _ (fun b _ => analyticAt_const.fun_mul (hB a b))]
    exact Finset.sum_congr rfl fun b _ => by rw [hMul N analyticAt_const (hB a b), hConst N]
  simp_rw [hInner, hConst N, map_ofNat] at hTrace
  have hTraceFour :
      (∑ a : Index, ∑ b : Index, algebraMap ℂ (JetAlgebra N) (FixedTangent.metric a b) * jetTrunc N (fun ε => B ε a b)) =
        (H 0 3 + H 3 0) - (H 1 2 + H 2 1) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, H, idx, B, A]
    ring
  have hSym₁ : H 3 0 = H 0 3 := congrFun (congrFun hHSym.eq 0) 3
  have hSym₂ : H 2 1 = H 1 2 := congrFun (congrFun hHSym.eq 1) 2
  rw [hTraceFour, hSym₁, hSym₂] at hTrace
  refine ⟨hHSym, ?_, ?_, hInvLeft⟩
  · linear_combination hTrace
  · intro j
    let u := nineDirectionGrid (K := ℂ) j
    let U := fun ε => nineGraphCovectors (R.lift.graph ε (false,false)) x j
    have hNull := (hRead.2.2.1.2.1 x hx).2.2 u.1 u.2 (hGrid j).1 (hGrid j).2.1
    change jetTrunc N (fun ε => dotProduct (U ε) ((B ε).mulVec (U ε))) = 0 at hNull
    have hChange : (fun ε => dotProduct (U ε) ((B ε).mulVec (U ε))) =
        (fun ε => ∑ r : Fin 4, U ε (e r) *
          ∑ c : Fin 4, B ε (e r) (e c) * U ε (e c)) := by
      funext ε
      change (∑ a : Index, U ε a * ∑ b : Index, B ε a b * U ε b) = _
      rw [← Equiv.sum_comp e (fun a => U ε a * ∑ b : Index, B ε a b * U ε b)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Equiv.sum_comp e (fun b => B ε (e r) b * U ε b)]
    rw [hChange] at hNull
    unfold dotProduct Matrix.mulVec
    simp_rw [hv j]
    change (∑ r : Fin 4, jt (fun ε => U ε (e r)) *
      ∑ c : Fin 4, jt (fun ε => B ε (e r) (e c)) * jt (fun ε => U ε (e c))) = 0
    have hInnerA (r : Fin 4) : AnalyticAt ℂ (fun ε =>
        ∑ c : Fin 4, B ε (e r) (e c) * U ε (e c)) 0 :=
      Finset.analyticAt_fun_sum _ fun c _ => (hB _ _).fun_mul (hCov j _)
    rw [hSum N Finset.univ _ (fun r _ => (hCov j (e r)).fun_mul (hInnerA r))] at hNull
    convert hNull using 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hMul N (hCov j (e r)) (hInnerA r),
      hSum N Finset.univ _ (fun c _ => (hB _ _).fun_mul (hCov j (e c)))]
    congr 1
    exact Finset.sum_congr rfl fun c _ => (hMul N (hB _ _) (hCov j (e c))).symm

end ProjectiveTwistorEinsteinGerms.Cards

end
