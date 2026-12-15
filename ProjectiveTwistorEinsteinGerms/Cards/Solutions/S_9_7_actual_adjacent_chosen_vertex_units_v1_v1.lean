module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_chosen_vertex_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_actual_adjacent_vertex_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_finite_hamiltonian_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_vertex_clock_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1700000 in
theorem S_9_7_actual_adjacent_chosen_vertex_units_v1_v1 (hVertex : T_9_7_selected_actual_adjacent_vertex_contact_v1)
    (hClock : T_9_7_adjacent_finite_hamiltonian_clock_v1) (hUnit : T_9_7_f7_adjacent_vertex_clock_unit_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hGood : T_9_7_flat_phase_good_sector_v1) : T_9_7_actual_adjacent_chosen_vertex_units_v1 := by
  intro k P a E F B X N p L L' A A' S S' Y Y' C D C' D' Z Z' c c'
    hFR hFull hExt hp hWit hWit' hActual hActual' hPhysical i z hz q hq hqz Φ Φ'
    U₀ Ψ Ψ' r r' IsWindow ho₀ hc₀ hq₀ hWin hWin' H b V V' hVA
  have hOldJet := hVertex P a E F B X N p L L' A A' S S' Y Y' hFR hFull hExt hp
    hWit hWit' hActual hActual' hPhysical i z hz
  obtain ⟨G,hG,hoG,hzG⟩ := _root_.mem_nhds_iff.mp hOldJet
  let U := U₀ ∩ {w ∈ f1ConicSector | f1PhaseToContact w ∈ G}
  obtain ⟨hoTube,hcTube⟩ := hGood.1 G hoG
  have hoU : IsOpen U := ho₀.inter hoTube
  have hcU : f1IsConic U := fun w hw a ha => ⟨hc₀ w hw.1 a ha,hcTube w hw.2 a ha⟩
  have hqU : q ∈ U := ⟨hq₀,hq,hqz.symm ▸ hzG⟩
  have hJet (w : F1PhasePt) (hw : w ∈ U) :
      (∀ m : Fin 3, jetTrunc N (fun a => (Φ (a,w)).1 m) = jetTrunc N (fun a => (Φ' (a,w)).1 m)) ∧
      (∀ m : Fin 3, jetTrunc N (fun a => (Φ (a,w)).2 m) = jetTrunc N (fun a => (Φ' (a,w)).2 m)) :=
    (hG hw.2.2).2.2 w hw.2.1 rfl
  have contract (T K : ℂ × F1PhasePt → F1PhasePt) (t : ℝ) (hW : IsWindow T K t)
      (w : F1PhasePt) (hw : w ∈ U₀) : AnalyticAt ℂ (fun a => H T K a w) 0 := by
    let e := fun a : ℂ => (a,w)
    have he : AnalyticAt ℂ e 0 := analyticAt_id.prod analyticAt_const
    have h0 : (0 : ℂ) ∈ ball 0 t := mem_ball_self hW.1
    have hT := hW.2.1 (0,w) ⟨h0,hw⟩
    have hK := hW.2.2.1 (0,w) ⟨h0,hw⟩
    let path := fun a : ℂ => (a,K (a,w))
    have hp : AnalyticAt ℂ path 0 := analyticAt_id.prod (hK.comp_of_eq he rfl)
    have hp0 : path 0 = (0,w) := Prod.ext rfl (hW.2.2.2.2 w hw).2
    have hf := hT.comp_of_eq hp hp0
    have hd := hT.fderiv.comp_of_eq hp hp0
    let dv := fun a : ℂ => fderiv ℂ T (path a) ((1 : ℂ),(0 : F1PhasePt))
    have hdv : AnalyticAt ℂ dv 0 :=
      ((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp hd
    have hProj (m : Fin 3) := ((ContinuousLinearMap.proj m).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt (T (0,w))
    have hDir (m : Fin 3) := ((ContinuousLinearMap.proj m).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt (fderiv ℂ T (path 0) (1,0))
    unfold H
    apply AnalyticAt.fun_neg
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
    exact ((hProj m).comp_of_eq hf (congrArg T hp0)).fun_mul ((hDir m).comp (f := dv) hdv)
  have hH (w : F1PhasePt) (hw : w ∈ U) :
      AnalyticAt ℂ (fun a => H Φ Ψ a w) 0 ∧ AnalyticAt ℂ (fun a => H Φ' Ψ' a w) 0 :=
    ⟨contract Φ Ψ r hWin w hw.1,contract Φ' Ψ' r' hWin' w hw.1⟩
  have hWeighted (w : F1PhasePt) (hw : w ∈ U) :
      jetTrunc N (fun a => a * H Φ Ψ a w) = jetTrunc N (fun a => a * H Φ' Ψ' a w) := by
    have hpr : ball (0 : ℂ) r ×ˢ U₀ ∈ 𝓝 ((0 : ℂ),w) :=
      (isOpen_ball.prod ho₀).mem_nhds ⟨mem_ball_self hWin.1,hw.1⟩
    have hpr' : ball (0 : ℂ) r' ×ˢ U₀ ∈ 𝓝 ((0 : ℂ),w) :=
      (isOpen_ball.prod ho₀).mem_nhds ⟨mem_ball_self hWin'.1,hw.1⟩
    have hL : ∀ᶠ x in 𝓝 ((0 : ℂ),w), Ψ (x.1,Φ x) = x.2 :=
      Filter.Eventually.mono hpr fun x hx => hWin.2.2.2.1 x.1 hx.1 x.2 hx.2
    have hL' : ∀ᶠ x in 𝓝 ((0 : ℂ),w), Ψ' (x.1,Φ' x) = x.2 :=
      Filter.Eventually.mono hpr' fun x hx => hWin'.2.2.2.1 x.1 hx.1 x.2 hx.2
    have hHere : ∀ᶠ v in 𝓝 w, v ∈ U := hoU.mem_nhds hw
    have h := hClock N Φ Φ' Ψ Ψ' w (hWin.2.2.2.2 w hw.1).1 (hWin'.2.2.2.2 w hw.1).1
      (hWin.2.1 (0,w) ⟨mem_ball_self hWin.1,hw.1⟩) (hWin'.2.1 (0,w) ⟨mem_ball_self hWin'.1,hw.1⟩)
      (hWin.2.2.1 (0,w) ⟨mem_ball_self hWin.1,hw.1⟩) (hWin'.2.2.1 (0,w) ⟨mem_ball_self hWin'.1,hw.1⟩)
      hL hL' (hHere.mono hJet) 1
    let law := fun (T K : ℂ × F1PhasePt → F1PhasePt) (a : ℂ) =>
      ∑ m : Fin 3, (T (a,K (a,w))).2 m * (a * (fderiv ℂ T (a,K (a,w)) (1,0)).1 m)
    have hPos : jetTrunc N (law Φ Ψ) = jetTrunc N (law Φ' Ψ') := by simpa only [one_mul] using h
    have hNeg (T K : ℂ × F1PhasePt → F1PhasePt) : (fun a => a * H T K a w) = fun a => -law T K a := by
      funext a
      unfold H law
      rw [mul_neg,Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    have hLaw : AnalyticAt ℂ (law Φ Ψ) 0 := by
      have he : law Φ Ψ = fun a => -(a * H Φ Ψ a w) := by
        funext a; rw [congrFun (hNeg Φ Ψ) a, neg_neg]
      rw [he]
      exact (analyticAt_id.fun_mul (hH w hw).1).fun_neg
    have hLaw' : AnalyticAt ℂ (law Φ' Ψ') 0 := by
      have he : law Φ' Ψ' = fun a => -(a * H Φ' Ψ' a w) := by
        funext a; rw [congrFun (hNeg Φ' Ψ') a, neg_neg]
      rw [he]
      exact (analyticAt_id.fun_mul (hH w hw).2).fun_neg
    rw [hNeg Φ Ψ,hNeg Φ' Ψ',hCal.1.2.2.2.2.2.2.2.1 N hLaw,hCal.1.2.2.2.2.2.2.2.1 N hLaw',hPos]
  have hVA' (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic N U (f1JetCoeff N n V) :=
    ⟨fun d hd w hw => (hVA n hn).1 d hd w hw.1,hoU,hcU,
      fun d => ⟨((hVA n hn).2.2.2.1 d).1.mono (fun _ h => h.1),
        fun w hw a ha => ((hVA n hn).2.2.2.1 d).2 w hw.1 a ha⟩,
      fun K hK hKU => (hVA n hn).2.2.2.2 K hK (fun w hw => (hKU hw).1)⟩
  exact ⟨U,hoU,hcU,hqU,fun _ h => h.1,hUnit N U (H Φ Ψ) (H Φ' Ψ') hoU hcU hH hWeighted hVA'⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
