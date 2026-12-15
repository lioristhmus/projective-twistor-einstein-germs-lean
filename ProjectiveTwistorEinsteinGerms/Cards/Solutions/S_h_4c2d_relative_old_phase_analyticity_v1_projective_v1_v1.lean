module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology Matrix

private theorem h4Rpa_fibreD_equal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × P9Pt → P9Pt) (u : E × P9Pt) (hf : DifferentiableAt ℂ f u) (e : P9Pt) :
    fderiv ℂ (fun y : P9Pt => f (u.1, y)) u.2 e = fderiv ℂ f u (0, e) := by
  let L : P9Pt →L[ℂ] E × P9Pt := (0 : P9Pt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ P9Pt)
  have hL : HasFDerivAt (fun y : P9Pt => (u.1, y)) L u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  exact congrArg (fun A : P9Pt →L[ℂ] P9Pt => A e) (hf.hasFDerivAt.comp u.2 hL).fderiv

private theorem h4Rpa_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem h4Rpa_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h4Rpa_project_unit (y : P9Pt) : f1PhaseToContact (f1ContactToPhase y 1) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase]

theorem S_h_4c2d_relative_old_phase_analyticity_v1_projective_v1_v1 :
    T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1 := by
  intro k ι V E U C α β fi fv fe fu fc fa fb a Tin R D L O sites F VY VOp Φ c Ψ
  have hFib (s : H1PassiveParameterV1 k) (hs : s ∈ F.param) :
      IsIndependentOperatorObjectV2 (L s.1 s.2) (O s.1 s.2) :=
    F.base.fibre s (F.param_subset hs)
  let Lift := fun u : H1PassiveParameterV1 k × P9Pt => (u.1, f1ContactToPhase u.2 1)
  have hOpen (i j : ι) : IsOpen (VY i j) := by
    have hFoot : Lift ⁻¹' (F.torsorParent i j) = VY i j := by
      ext u
      change (u.1, f1ContactToPhase u.2 1) ∈ F.torsorParent i j ↔
        u.1 ∈ F.param ∧ u.2 ∈ (O u.1.1 u.1.2).OY i j
      constructor
      · intro hu
        obtain ⟨hs, hq⟩ := F.torsorParent_actual i j (u.1, f1ContactToPhase u.2 1) hu
        have h := ((hFib u.1 hs).2.2.2.2.2.1 i j).1 hq
        exact ⟨hs, by simpa only [h4Rpa_project_unit] using h⟩
      · intro hu
        obtain ⟨t, ht, hL⟩ := F.torsorParent_covers i j u hu
        have h := F.torsorParent_conic i j u.1 (f1ContactToPhase u.2 t) hL t⁻¹ (inv_ne_zero ht)
        have heq : ((f1ContactToPhase u.2 t).1, t⁻¹ • (f1ContactToPhase u.2 t).2) =
            f1ContactToPhase u.2 1 := by
          apply Prod.ext
          · rfl
          · funext n
            fin_cases n <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, ht]
        change (u.1, ((f1ContactToPhase u.2 t).1, t⁻¹ • (f1ContactToPhase u.2 t).2)) ∈
          F.torsorParent i j at h
        rwa [heq] at h
    rw [← hFoot]
    refine (F.torsorParent_open i j).preimage (continuous_iff_continuousAt.2 fun u => ?_)
    have hPair : AnalyticAt ℂ
        (fun v : H1PassiveParameterV1 k × P9Pt => (v.2, (1 : ℂ))) u :=
      analyticAt_snd.prod analyticAt_const
    have hA : AnalyticAt ℂ Lift u :=
      analyticAt_fst.prod ((h4Rpa_lift_analytic (u.2, 1)).comp_of_eq hPair rfl)
    exact hA.continuousAt
  let e : P9Pt := Pi.single 0 1
  have hRead (i j : ι) (u : H1PassiveParameterV1 k × P9Pt) (hu : u ∈ VY i j) :
      c i j u = p81ContactForm (Φ i j u) (fderiv ℂ (Φ i j) u (0, e)) ∧ c i j u ≠ 0 := by
    have h := hFib u.1 hu.1
    have hAt : IsHoloAtlas 5 (O u.1.1 u.1.2).UY (O u.1.1 u.1.2).OY (O u.1.1 u.1.2).phiY :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hCt : IsHoloContact (O u.1.1 u.1.2).UY (O u.1.1 u.1.2).OY
        (O u.1.1 u.1.2).phiY (O u.1.1 u.1.2).alphaY (O u.1.1 u.1.2).cY :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hDom := (hAt.2.1 i j).2 hu.2
    have hRev := hAt.2.2.2.2.1 i j hu.2
    have hTgt := (hAt.2.1 j i).2 hRev
    have hLaw := hCt.2.2.2.2 i j u.2 hu.2 e
    rw [h.2.2.2.1 i u.2 hDom e, h.2.2.2.1 j _ hTgt] at hLaw
    have hD : fderiv ℂ ((O u.1.1 u.1.2).phiY i j) u.2 e =
        fderiv ℂ (Φ i j) u (0, e) :=
      h4Rpa_fibreD_equal (Φ i j) u ((F.transition_an i j) u hu).differentiableAt e
    rw [hD] at hLaw
    have he : p81ContactForm u.2 e = 1 := by simp [e, p81ContactForm]
    rw [he, mul_one] at hLaw
    have hMul := hCt.1.2.2 i j i u.2 hu.2 hRev
    rw [hCt.1.2.1 i u.2 hDom] at hMul
    exact ⟨hLaw.symm, right_ne_zero_of_mul_eq_one hMul⟩
  have hc (i j : ι) : AnalyticOnNhd ℂ (c i j) (VY i j) := by
    intro u hu
    let G (v : H1PassiveParameterV1 k × P9Pt) : P9Pt := fderiv ℂ (Φ i j) v (0, e)
    have hΦ : AnalyticAt ℂ (Φ i j) u := F.transition_an i j u hu
    have hG : AnalyticAt ℂ G u :=
      ((ContinuousLinearMap.apply ℂ P9Pt ((0 : H1PassiveParameterV1 k), e)).analyticAt _).comp hΦ.fderiv
    have hφ (l : Fin 5) := ((ContinuousLinearMap.proj l : P9Pt →L[ℂ] ℂ).analyticAt _).comp hΦ
    have hg (l : Fin 5) := ((ContinuousLinearMap.proj l : P9Pt →L[ℂ] ℂ).analyticAt _).comp hG
    have hPoly : AnalyticAt ℂ (fun v => p81ContactForm (Φ i j v) (G v)) u :=
      ((hg 0).add ((hφ 2).mul (hg 1))).add ((hφ 3).mul (hg 4))
    refine hPoly.congr ?_
    filter_upwards [(hOpen i j).mem_nhds hu] with v hv
    exact (hRead i j v hv).1.symm
  refine ⟨hRead, hc, ?_⟩
  intro i j u hu
  obtain ⟨hp, hq⟩ := hu
  have h := hFib u.1 hp
  have ht : u.2.2 0 ≠ 0 := (h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hq)
  let P := fun v : H1PassiveParameterV1 k × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hP : AnalyticAt ℂ P u :=
    analyticAt_fst.prod ((h4Rpa_project_analytic u.2 ht).comp analyticAt_snd)
  have huY : P u ∈ VY i j := ⟨hp, (h.2.2.2.2.2.1 i j).1 hq⟩
  have hY : AnalyticAt ℂ (fun v => Φ i j (P v)) u :=
    (F.transition_an i j (P u) huY).comp_of_eq hP rfl
  have hM : AnalyticAt ℂ (fun v => c i j (P v)) u := (hc i j (P u) huY).comp hP
  have hMomentum : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)).analyticAt u
  have hScale : AnalyticAt ℂ (fun v => (c i j (P v))⁻¹ * v.2.2 0) u :=
    (hM.inv (hRead i j (P u) huY).2).mul hMomentum
  exact analyticAt_fst.prod ((h4Rpa_lift_analytic _).comp (hY.prod hScale))

end ProjectiveTwistorEinsteinGerms.Cards

end
