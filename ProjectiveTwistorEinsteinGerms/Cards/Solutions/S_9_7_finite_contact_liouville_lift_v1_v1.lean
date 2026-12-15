module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_liouville_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_coordinate_formula_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped BigOperators Topology

private theorem phaseProjectionAnalytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.2 i) q :=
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

private theorem phaseProjectionScale (q : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
    f1PhaseToContact (q.1, a • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha]

private theorem spatialDerivativeAnalytic (Z : ℂ → P9Pt → P9Pt) (z w : P9Pt)
    (hZ : AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z)) :
    AnalyticAt ℂ (fun ε => fderiv ℂ (Z ε) z w) 0 := by
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hD : AnalyticAt ℂ
      (fun p : ℂ × P9Pt => fderiv ℂ (fun x : ℂ × P9Pt => Z x.1 x.2) p (0, w)) (0, z) :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : ℂ), w)).analyticAt _).comp hZ.fderiv
  refine (hD.comp_of_eq hLine rfl).congr ?_
  filter_upwards [hLine.continuousAt.eventually hZ.eventually_analyticAt] with ε hε
  have hl : HasFDerivAt (fun x : P9Pt => (ε, x))
      ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt)) z :=
    (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)
  exact (congrArg (fun d : P9Pt →L[ℂ] P9Pt => d w)
    (hε.differentiableAt.hasFDerivAt.comp z hl).fderiv).symm

theorem S_9_7_finite_contact_liouville_lift_v1_v1
    (hCoord : T_9_7_contact_lift_liouville_coordinate_formula_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_contact_liouville_lift_v1 := by
  intro N Z c q hq z F hZ hc hc0 hCont
  have hq0 : q.2 0 ≠ 0 := hq
  let J := fun p : ℂ × F1PhasePt => (p.1, f1PhaseToContact p.2)
  let Q := fun p : ℂ × F1PhasePt => Z p.1 (f1PhaseToContact p.2)
  let C := fun p : ℂ × F1PhasePt => c p.1 (f1PhaseToContact p.2)
  let t := fun p : ℂ × F1PhasePt => p.2.2 0
  have hπ := phaseProjectionAnalytic q hq0
  have hJ : AnalyticAt ℂ J (0, q) :=
    analyticAt_fst.prod (hπ.comp_of_eq analyticAt_snd rfl)
  have hQ : AnalyticAt ℂ Q (0, q) := hZ.comp_of_eq hJ rfl
  have hC : AnalyticAt ℂ C (0, q) := hc.comp_of_eq hJ rfl
  let p₀ : (ℂ × F1PhasePt) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp
      ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have ht : AnalyticAt ℂ t (0, q) := p₀.analyticAt (0, q)
  have hτ : AnalyticAt ℂ (fun p => (C p)⁻¹ * t p) (0, q) :=
    (hC.inv hc0).fun_mul ht
  let pr (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hQi (i : Fin 5) : AnalyticAt ℂ (fun p => Q p i) (0, q) :=
    ((pr i).analyticAt _).comp hQ
  have hF : AnalyticAt ℂ (fun p : ℂ × F1PhasePt => F p.1 p.2) (0, q) := by
    apply AnalyticAt.prod
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact hQi 0
      · exact hQi 1
      · exact hQi 4
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact hτ
      · exact hτ.fun_mul (hQi 2)
      · exact hτ.fun_mul (hQi 3)
  have hZline : AnalyticAt ℂ (fun ε => Z ε z) 0 :=
    hZ.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hcline : AnalyticAt ℂ (fun ε => c ε z) 0 :=
    hc.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  refine ⟨hF, ?_, ?_, ?_⟩
  · filter_upwards [hcline.continuousAt.eventually_ne hc0] with ε hne
    exact mul_ne_zero (inv_ne_zero hne) hq0
  · intro ε a ha
    change f1ContactSymplect (Z ε) (c ε) (q.1, a • q.2) =
      ((f1ContactSymplect (Z ε) (c ε) q).1, a • (f1ContactSymplect (Z ε) (c ε) q).2)
    unfold f1ContactSymplect
    rw [phaseProjectionScale q a ha]
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring
  · intro v
    let w := fderiv ℂ f1PhaseToContact q v
    let α := fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z w)
    have hZA (i : Fin 5) : AnalyticAt ℂ (fun ε => Z ε z i) 0 :=
      ((pr i).analyticAt _).comp hZline
    have hv (i : Fin 5) : AnalyticAt ℂ (fun ε => fderiv ℂ (Z ε) z w i) 0 :=
      ((pr i).analyticAt _).comp
        (spatialDerivativeAnalytic Z z w hZ)
    have hα : AnalyticAt ℂ α 0 :=
      ((hv 0).fun_add ((hZA 2).fun_mul (hv 1))).fun_add ((hZA 3).fun_mul (hv 4))
    have hLineZ : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
    have hLineQ : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
    have hEval : ∀ᶠ ε in 𝓝 (0 : ℂ),
        (∑ i : Fin 3, (F ε q).2 i * (fderiv ℂ (F ε) q v).1 i) =
          (c ε z)⁻¹ * q.2 0 * α ε ∧
        (∑ i : Fin 3, q.2 i * v.1 i) = q.2 0 * k5Alpha z w := by
      filter_upwards [hLineZ.continuousAt.eventually hZ.eventually_analyticAt,
        hLineQ.continuousAt.eventually hF.eventually_analyticAt] with ε hZe hFe
      have hzSlice : AnalyticAt ℂ (fun x : P9Pt => (ε, x)) z :=
        analyticAt_const.prod analyticAt_id
      have hqSlice : AnalyticAt ℂ (fun x : F1PhasePt => (ε, x)) q :=
        analyticAt_const.prod analyticAt_id
      exact hCoord (Z ε) (c ε) q hq
        (hZe.comp_of_eq hzSlice rfl).differentiableAt
        (hFe.comp_of_eq hqSlice rfl).differentiableAt v
    have hR := mem_of_mem_nhds hEval
    have hInv := hCal.1.2.2.2.2.2.2.2.2.2.2.1
    have hMul := hCal.1.2.2.2.2.2.2.1
    have hConst := hCal.1.2.2.1
    have hCong := hCal.1.2.1
    have hI : AnalyticAt ℂ (fun ε => (c ε z)⁻¹) 0 := hcline.inv hc0
    have hCI := (hInv N hcline hc0).1
    rw [hCong N (hEval.mono fun _ h => h.1), hMul N (hI.fun_mul analyticAt_const) hα,
      hMul N hI analyticAt_const, hConst, hCont w]
    change _ = algebraMap ℂ (JetAlgebra N) (∑ i : Fin 3, q.2 i * v.1 i)
    have hConstR : (∑ i : Fin 3, q.2 i * v.1 i) = q.2 0 * k5Alpha z w := hR.2
    rw [hConstR, map_mul]
    calc
      _ = (jetTrunc N (fun ε => (c ε z)⁻¹) * jetTrunc N (fun ε => c ε z)) *
          (algebraMap ℂ (JetAlgebra N) (q.2 0) * algebraMap ℂ (JetAlgebra N) (k5Alpha z w)) := by ac_rfl
      _ = _ := by rw [hCI, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards

end
