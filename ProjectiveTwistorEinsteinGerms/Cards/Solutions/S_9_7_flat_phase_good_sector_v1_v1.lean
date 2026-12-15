module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private def flatPhase_base (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def flatPhase_momentum (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def flatPhase_tube (U : Set P9Pt) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}

private theorem flatPhase_projection_analytic {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) fun j => ?_
  fin_cases j
  · exact (flatPhase_base 0).analyticAt q
  · exact (flatPhase_base 1).analyticAt q
  · exact ((flatPhase_momentum 1).analyticAt q).fun_div ((flatPhase_momentum 0).analyticAt q) hq
  · exact ((flatPhase_momentum 2).analyticAt q).fun_div ((flatPhase_momentum 0).analyticAt q) hq
  · exact (flatPhase_base 2).analyticAt q

private theorem flatPhase_liftCoords_analytic (p : P9Pt × ℂ) :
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

private theorem flatPhase_proj_scale {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem flatPhase_lift_scale (A : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {r : ℂ} (hr : r ≠ 0) :
    f1ContactSymplect A c (q.1, r • q.2) =
      ((f1ContactSymplect A c q).1, r • (f1ContactSymplect A c q).2) := by
  apply Prod.ext
  · simp only [f1ContactSymplect, flatPhase_proj_scale hr]; rfl
  · funext i
    fin_cases i <;>
      simp [f1ContactSymplect, f1ContactToPhase, flatPhase_proj_scale hr, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem flatPhase_tubeOpen {U : Set P9Pt} (hU : IsOpen U) : IsOpen (flatPhase_tube U) := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn f1PhaseToContact f1ConicSector := fun _ hq =>
    (flatPhase_projection_analytic hq).continuousAt.continuousWithinAt
  exact hπ.isOpen_inter_preimage hs hU

private theorem flatPhase_tubeConic (U : Set P9Pt) : f1IsConic (flatPhase_tube U) := by
  intro q hq r hr
  refine ⟨mul_ne_zero hr hq.1, ?_⟩
  rw [flatPhase_proj_scale hr]
  exact hq.2


theorem S_9_7_flat_phase_good_sector_v1_v1 (hContact : T_5_flat_charts_contact) :
    T_9_7_flat_phase_good_sector_v1 := by
  let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
  change (∀ U : Set P9Pt, IsOpen U → IsOpen (tube U) ∧ f1IsConic (tube U)) ∧
    (∀ i j (q : F1PhasePt) (c : ℂ), c ≠ 0 →
      A₀ i j (q.1, c • q.2) = ((A₀ i j q).1, c • (A₀ i j q).2)) ∧
    ∀ i j q, q ∈ f1ConicSector → A₀ i j q ∈ f1ConicSector →
      f1PhaseToContact q ∈ k5Overlap i j ∧ ContinuousAt (A₀ i j) q
  refine ⟨fun U hU => ⟨flatPhase_tubeOpen hU, flatPhase_tubeConic U⟩, ?_, ?_⟩
  · intro i j q c hc
    exact flatPhase_lift_scale (k5Transition i j) (k5Multiplier i j) q hc
  intro i j q hq hImage
  let z := f1PhaseToContact q
  have hScale : k5Multiplier i j z ≠ 0 := by
    intro hm
    change (k5Multiplier i j z)⁻¹ * q.2 0 ≠ 0 at hImage
    simp [hm] at hImage
  have hOverlap : z ∈ k5Overlap i j := by
    constructor
    · intro hi h0
      exact hScale (by simp [k5Multiplier, hi, h0])
    · intro hj h0
      exact hScale (by simp [k5Multiplier, hj, h0])
  have hProj := (flatPhase_projection_analytic hq).continuousAt
  have hPoint := ((hContact.1 i j z hOverlap).1.continuousAt).comp hProj
  have hFactor (h : Prop) [Decidable h] (n : Fin 5) (hn : ¬ h → z n ≠ 0) :
      ContinuousAt (fun y : P9Pt => if h then (1 : ℂ) else (y n)⁻¹) z := by
    by_cases h' : h
    · simpa only [h', ite_true] using
        (show ContinuousAt (fun _ : P9Pt => (1 : ℂ)) z from continuousAt_const)
    · have hN : ContinuousAt (fun y : P9Pt => y n) z := (continuous_apply n).continuousAt
      have hI : ContinuousAt (fun y : P9Pt => (y n)⁻¹) z := hN.inv₀ (hn h')
      simpa only [h', ite_false] using hI
  have hMult : ContinuousAt (k5Multiplier i j) z := by
    exact (hFactor (i.1 = j.1) 4 hOverlap.1).mul (hFactor (i.2 = j.2) 2 hOverlap.2)
  have hMomentum := (flatPhase_momentum 0).continuous.continuousAt (x := q)
  have hMultComp : ContinuousAt (k5Multiplier i j ∘ f1PhaseToContact) q := hMult.comp hProj
  have hMultNe : (k5Multiplier i j ∘ f1PhaseToContact) q ≠ 0 := hScale
  have hInv := hMultComp.inv₀ hMultNe
  have hRadius := hInv.mul hMomentum
  exact ⟨hOverlap, (flatPhase_liftCoords_analytic _).continuousAt.comp (hPoint.prodMk hRadius)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
