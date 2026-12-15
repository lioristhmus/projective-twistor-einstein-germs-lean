module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private def liftLiouville_baseIndex : Fin 3 → Fin 5 := ![0, 1, 4]

private def liftLiouville_coord (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def liftLiouville_mom (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem liftLiouville_projection_diff (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    DifferentiableAt ℂ f1PhaseToContact q := by
  have hMom (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.2 i) q :=
    (liftLiouville_mom i).analyticAt q
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (liftLiouville_coord 0).differentiableAt
  · exact (liftLiouville_coord 1).differentiableAt
  · change DifferentiableAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((hMom 1).fun_div (hMom 0) hq).differentiableAt
  · change DifferentiableAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((hMom 2).fun_div (hMom 0) hq).differentiableAt
  · exact (liftLiouville_coord 2).differentiableAt

private theorem liftLiouville_deriv_coords {G : F1PhasePt → F1PhasePt} {a : F1PhasePt → P9Pt}
    {q : F1PhasePt} (hG : DifferentiableAt ℂ G q) (ha : DifferentiableAt ℂ a q)
    (h : ∀ x i, (G x).1 i = a x (liftLiouville_baseIndex i)) (v : F1PhasePt) (i : Fin 3) :
    (fderiv ℂ G q v).1 i = fderiv ℂ a q v (liftLiouville_baseIndex i) := by
  let P : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (liftLiouville_baseIndex i)
  have hLeft := (liftLiouville_coord i).hasFDerivAt.comp q hG.hasFDerivAt
  have hRight := P.hasFDerivAt.comp q ha.hasFDerivAt
  change HasFDerivAt (fun x => (G x).1 i) _ q at hLeft
  change HasFDerivAt (fun x => a x (liftLiouville_baseIndex i)) _ q at hRight
  rw [show (fun x => (G x).1 i) = (fun x => a x (liftLiouville_baseIndex i)) from
    funext (fun x => h x i)] at hLeft
  exact DFunLike.congr_fun (hLeft.unique hRight) v

theorem S_9_7_contact_lift_liouville_v1_v1 : T_9_7_contact_lift_liouville_v1 := by
  intro A c q hq z F hA hF hc hContact v
  have hπ := liftLiouville_projection_diff q hq
  let dz := fderiv ℂ f1PhaseToContact q v
  let du := fderiv ℂ A z dz
  have hIn (i : Fin 3) : v.1 i = dz (liftLiouville_baseIndex i) := by
    have h := liftLiouville_deriv_coords (G := id) (a := f1PhaseToContact)
      (differentiableAt_id (x := q)) hπ (fun x j => by fin_cases j <;> rfl) v i
    rw [fderiv_id] at h
    exact h
  have ham := hA.comp q hπ
  have hOut (i : Fin 3) : (fderiv ℂ F q v).1 i = du (liftLiouville_baseIndex i) := by
    have h := liftLiouville_deriv_coords (G := F) (a := A ∘ f1PhaseToContact) hF ham
      (fun x j => by fin_cases j <;> rfl) v i
    rw [fderiv_comp q hA hπ] at h
    exact h
  have hK (y w : P9Pt) : k5AlphaCLM y w = w 0 + y 2 * w 1 + y 3 * w 4 := by
    simp [k5AlphaCLM]
  let τ := (c z)⁻¹ * q.2 0
  have hL : (∑ i : Fin 3, (F q).2 i * (fderiv ℂ F q v).1 i) =
      τ * k5AlphaCLM (A z) du := by
    rw [Fin.sum_univ_three, hOut 0, hOut 1, hOut 2, hK]
    change τ * du 0 + (τ * A z 2) * du 1 + (τ * A z 3) * du 4 = _
    ring
  have hR : (∑ i : Fin 3, q.2 i * v.1 i) = q.2 0 * k5AlphaCLM z dz := by
    rw [Fin.sum_univ_three, hIn 0, hIn 1, hIn 2, hK]
    change q.2 0 * dz 0 + q.2 1 * dz 1 + q.2 2 * dz 4 =
      q.2 0 * (dz 0 + (q.2 1 / q.2 0) * dz 1 + (q.2 2 / q.2 0) * dz 4)
    have ht : q.2 0 ≠ 0 := hq
    field_simp
  rw [hL, hR, show k5AlphaCLM (A z) du = c z * k5AlphaCLM z dz from hContact dz]
  dsimp [τ]
  field_simp

end ProjectiveTwistorEinsteinGerms.Cards

end
