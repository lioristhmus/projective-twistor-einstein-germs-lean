module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/- Coordinate calculations from the proofs of relative old-phase analyticity
and the H.4 quantization primitives, used here for a new pair of phases. -/
private theorem q912_lift_analytic (u : P9Pt × ℂ) :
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

private theorem q912_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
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

private lemma q912_p9ToH2_cle :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt, (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt,
      left_inv := fun y => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) },
   fun _ => rfl, fun _ => rfl⟩

private lemma q912_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private lemma q912_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := q912_p9ToH2_cle
  rw [dist_eq_norm, ← q912_norm_p9ToH2, ← hL, map_sub, hL, hL]

private lemma q912_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma q912_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma q912_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem q912_analytic_phase {k : ℕ}
    (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (u : H1PassiveParameterV1 k × F1PhasePt) (hu : u.2.2 0 ≠ 0)
    (hΦ : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => Φ v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hc : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => c v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hne : (f1ContactSymplect (Φ u.1) (c u.1) u.2).2 0 ≠ 0) :
    AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt =>
      f1ContactSymplect (Φ v.1) (c v.1) v.2) u := by
  have hn : c u.1 (f1PhaseToContact u.2) ≠ 0 := by
    intro h
    change (c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0 ≠ 0 at hne
    simp [h] at hne
  let P := fun v : H1PassiveParameterV1 k × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hP : AnalyticAt ℂ P u :=
    analyticAt_fst.prod ((q912_project_analytic u.2 hu).comp analyticAt_snd)
  have hMomentum : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)).analyticAt u
  have hY : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => Φ v.1 (f1PhaseToContact v.2)) u := hΦ.comp_of_eq hP rfl
  have hM : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => c v.1 (f1PhaseToContact v.2)) u := hc.comp_of_eq hP rfl
  exact (q912_lift_analytic _).comp (hY.prod ((hM.inv hn).mul hMomentum))

private theorem q912_center {r : ℝ} (hr : 0 < r) (y : P9Pt) {d : ℂ} (hd : d ≠ 0) :
    f1ContactToPhase y d ∈ h2ConicTube (p9ToH2Pt y) r := by
  refine ⟨hd, ?_⟩
  rw [q912_phaseToContact_contactToPhase _ hd, sub_self, norm_zero]
  exact hr

/-- Use the four nested tubes of H.2 with hereditary family transport.
The reverse multiplier is read at the projected inverse phase. -/
theorem S_9_12_darboux_inverse_edge_v1_v1
    (h : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1) :
    T_9_12_darboux_inverse_edge_v1 := by
  intro k Ω p₀ y₀ r Φ Ψ c hΩ hp₀ hr hΦ hΨ hc hc₀ hcontact hL hR
  obtain ⟨B, a, b, S, U, V, W, A, R, hB, h0, hsub, ha, har, hb, hbr,
    hSo, hSc, hS, hUo, hUc, hU, hVo, hVc, hbV, hVS, hWo, hWc, haW, hWU,
    hUS, hVU, hWV, hl, hr', hA, hRev, hRA, hAR, hTA, hTR⟩ :=
    h.2.2.2.1 Ω p₀ y₀ r Φ Ψ c hΩ hp₀ hr hΦ hΨ hc hc₀ hcontact hL hR
  let F := fun p => f1ContactSymplect (Φ p) (c p)
  let c' := fun p z => (c p (Ψ p z))⁻¹
  let G := fun p => f1ContactSymplect (Ψ p) (c' p)
  have projU (q : F1PhasePt) (hq : q ∈ U) : f1PhaseToContact q ∈ Metric.ball y₀ r := by
    rw [Metric.mem_ball, q912_dist_eq_h2Norm]
    exact (hU hq).2
  have af : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => F u.1 u.2) (B ×ˢ U) := by
    intro u hu
    have ha' := hsub hu.1
    have hy := projU _ hu.2
    exact q912_analytic_phase Φ c u (hU hu.2).1 (hΦ _ ⟨ha',hy⟩) (hc _ ⟨ha',hy⟩)
      (hS (hUS _ hu.1 hu.2)).1
  have ag : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => G u.1 u.2) (B ×ˢ V) := by
    intro u hu
    let z := f1PhaseToContact u.2
    have hz : z ∈ Metric.ball (Φ p₀ y₀) r := by
      rw [Metric.mem_ball, q912_dist_eq_h2Norm]
      exact (hS (hVS hu.2)).2
    have hp := hsub hu.1
    have hψ := hΨ (u.1,z) ⟨hp,hz⟩
    have hq : G u.1 u.2 ∈ U := hVU _ hu.1 hu.2
    have ht : (c' u.1 z)⁻¹ * u.2.2 0 ≠ 0 := (hU hq).1
    have hn : c u.1 (Ψ u.1 z) ≠ 0 := by
      intro hz'
      simp [c',hz'] at ht
    have hy : Ψ u.1 z ∈ Metric.ball y₀ r := by
      have hy' := projU _ hq
      change f1PhaseToContact (f1ContactToPhase (Ψ u.1 z) ((c' u.1 z)⁻¹ * u.2.2 0))
        ∈ Metric.ball y₀ r at hy'
      rwa [q912_phaseToContact_contactToPhase _ ht] at hy'
    refine q912_analytic_phase Ψ c' u (hS (hVS hu.2)).1 hψ ?_ (hU hq).1
    have hpair : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => (v.1, Ψ v.1 v.2))
        (u.1,z) := analyticAt_fst.prod hψ
    exact ((hc (u.1,Ψ u.1 z) ⟨hp,hy⟩).comp_of_eq hpair rfl).inv hn
  refine ⟨B, a, b, S, U, V, W, A, R, hB, h0, hsub, ha, har, hb, hbr, hS, hU,
    hbV, haW, ?_, hr', af, ag, fun q hq =>
      ⟨(hU hq).1, projU q hq, q912_contactToPhase_phaseToContact (hU hq).1⟩, ?_⟩
  · refine ⟨⟨hB,hSo,hSc,hUo,hUc,af.continuousOn,?_,hUS,hA,?_⟩,
      ⟨hB,hUo,hUc,hVo,hVc,ag.continuousOn,?_,hVU,hRev,?_⟩,
      hVS,hWo,hWc,hWU,hWV,hl,hRA,hAR⟩
    · exact fun _ _ q _ _ ht => q912_f1ContactSymplect_homog _ _ q ht
    · exact fun B' X Y ho hs xo xc xs yo yc ys hm m P =>
        hTA B' X Y m P ho hs xo xc xs yo yc ys hm
    · exact fun _ _ q _ _ ht => q912_f1ContactSymplect_homog _ _ q ht
    · exact fun B' X Y ho hs xo xc xs yo yc ys hm m P =>
        hTR B' X Y m P ho hs xo xc xs yo yc ys hm
  · intro d hd
    have hw := haW (q912_center ha y₀ hd)
    refine ⟨hw, hbV (q912_center hb _ hd), ?_⟩
    intro p hp z
    have heq : F p (f1ContactToPhase y₀ d) = z := by
      unfold F f1ContactSymplect
      rw [q912_phaseToContact_contactToPhase _ hd]
      rfl
    exact ⟨heq, heq ▸ hWV p hp hw, by rw [← heq]; exact hl p hp _ (hWU hw)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
