module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_hamiltonian_on_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_liouville_time_poisson_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology BigOperators Matrix

private def relFlow_base (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def relFlow_momentum (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def relFlow_tube (U : Set P9Pt) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}

private theorem relFlow_projection_analytic {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) fun j => ?_
  fin_cases j
  · exact (relFlow_base 0).analyticAt q
  · exact (relFlow_base 1).analyticAt q
  · exact ((relFlow_momentum 1).analyticAt q).fun_div ((relFlow_momentum 0).analyticAt q) hq
  · exact ((relFlow_momentum 2).analyticAt q).fun_div ((relFlow_momentum 0).analyticAt q) hq
  · exact (relFlow_base 2).analyticAt q

private theorem relFlow_liftCoords_analytic (p : P9Pt × ℂ) :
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

private theorem relFlow_analytic_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E × P9Pt → P9Pt} {c : E × P9Pt → ℂ} {e : E} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector) (hc : c (e, f1PhaseToContact q) ≠ 0)
    (hA : AnalyticAt ℂ A (e, f1PhaseToContact q)) (hc' : AnalyticAt ℂ c (e, f1PhaseToContact q)) :
    AnalyticAt ℂ
      (fun x : E × F1PhasePt => f1ContactSymplect (fun y => A (x.1, y)) (fun y => c (x.1, y)) x.2)
      (e, q) := by
  let J : E × F1PhasePt → E × P9Pt := fun x => (x.1, f1PhaseToContact x.2)
  have hJπ : AnalyticAt ℂ (fun x : E × F1PhasePt => f1PhaseToContact x.2) (e, q) :=
    (relFlow_projection_analytic hq).comp_of_eq analyticAt_snd rfl
  have hJ : AnalyticAt ℂ J (e, q) := analyticAt_fst.prod hJπ
  have ha : AnalyticAt ℂ (fun x => A (J x)) (e, q) := hA.comp_of_eq hJ rfl
  have hb : AnalyticAt ℂ (fun x => c (J x)) (e, q) := hc'.comp_of_eq hJ rfl
  have ht : AnalyticAt ℂ (fun x : E × F1PhasePt => x.2.2 0) (e, q) :=
    ((relFlow_momentum 0).analyticAt q).comp_of_eq analyticAt_snd rfl
  have hmul : AnalyticAt ℂ (fun x => (c (J x))⁻¹ * x.2.2 0) (e, q) :=
    (hb.fun_inv hc).fun_mul ht
  exact (relFlow_liftCoords_analytic _).comp (ha.prod hmul)

private theorem relFlow_proj_scale {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem relFlow_lift_scale (A : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {r : ℂ} (hr : r ≠ 0) :
    f1ContactSymplect A c (q.1, r • q.2) =
      ((f1ContactSymplect A c q).1, r • (f1ContactSymplect A c q).2) := by
  apply Prod.ext
  · simp only [f1ContactSymplect, relFlow_proj_scale hr]; rfl
  · funext i
    fin_cases i <;>
      simp [f1ContactSymplect, f1ContactToPhase, relFlow_proj_scale hr, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem relFlow_tubeOpen {U : Set P9Pt} (hU : IsOpen U) : IsOpen (relFlow_tube U) := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn f1PhaseToContact f1ConicSector := fun _ hq =>
    (relFlow_projection_analytic hq).continuousAt.continuousWithinAt
  exact hπ.isOpen_inter_preimage hs hU

private theorem relFlow_tubeConic (U : Set P9Pt) : f1IsConic (relFlow_tube U) := by
  intro q hq r hr
  refine ⟨mul_ne_zero hr hq.1, ?_⟩
  rw [relFlow_proj_scale hr]
  exact hq.2

private theorem relFlow_project_lift (z : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase z t) = z := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem relFlow_lift_project {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by
    fin_cases i
    · rfl
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem relFlow_lift_inverse {A G : P9Pt → P9Pt} {c d : P9Pt → ℂ} (q : F1PhasePt)
    (hq : q ∈ f1ConicSector) (hpoint : G (A (f1PhaseToContact q)) = f1PhaseToContact q)
    (hmul : d (A (f1PhaseToContact q)) * c (f1PhaseToContact q) = 1) :
    f1ContactSymplect G d (f1ContactSymplect A c q) = q := by
  let y := f1PhaseToContact q
  have hc : c y ≠ 0 := right_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
  have hq' : (c y)⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  change f1ContactSymplect G d (f1ContactToPhase (A y) ((c y)⁻¹ * q.2 0)) = q
  change f1ContactToPhase (G (f1PhaseToContact (f1ContactToPhase (A y) ((c y)⁻¹ * q.2 0))))
      ((d (f1PhaseToContact (f1ContactToPhase (A y) ((c y)⁻¹ * q.2 0))))⁻¹ * ((c y)⁻¹ * q.2 0)) = q
  rw [relFlow_project_lift _ hq', hpoint, ← mul_assoc, ← mul_inv_rev, mul_comm (c y) (d (A y)), hmul,
    inv_one, one_mul]
  exact relFlow_lift_project hq

private theorem relFlow_contact_law {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hB : IsLaunchAnalyticNormalization P a W B) {p : GenerationParam k} (hp : p ∈ B.nearby)
    {t : ℂ} (ht : t ∈ closedBall 0 B.Tc) (i j : K5Chart) (y : P9Pt)
    (hy : y ∈ (B.ray p t).2.1 i j) (v : P9Pt) :
    k5AlphaCLM (storedPoint (B.Y p t) i j y) (fderiv ℂ (storedPoint (B.Y p t) i j) y v) =
      B.Y p t (.multiplier i j false) y * k5AlphaCLM y v := by
  let S := B.ray p t
  have h := hB.2.2.2.2.2.2.2.2 p hp t ht
  have hGeometry := h.2.2.2.2.1
  have hChart := h.2.2.1
  have hRay := h.2.2.2.2.2.2.2.2.1
  have hAtlas : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := hRay.1.1.1
  have hContact : IsHoloContact S.1 S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.1 := hRay.1.1.2.1
  have hRead := hGeometry.2.2.2.2.2.2.2.2.2
  have hEq : S.2.2.1 i j =ᶠ[𝓝 y] storedPoint (B.Y p t) i j :=
    Filter.eventually_of_mem ((hAtlas.2.1 i j).1.mem_nhds hy) fun w hw => (hRead i j w hw).1
  have hIn := (hAtlas.2.1 i j).2 hy
  have hOut := (hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hy)
  have hc := hContact.2.2.2.2 i j y hy v
  rw [hChart.1 i y hIn, hChart.1 j _ hOut, hEq.self_of_nhds, hEq.fderiv_eq, (hRead i j y hy).2.1] at hc
  exact hc

set_option maxHeartbeats 1000000 in
theorem S_9_7_stored_hamiltonian_on_parents_v1_v1
    (hLift : T_9_7_contact_lift_liouville_v1) (hTime : T_9_7_liouville_time_poisson_v1) :
    T_9_7_stored_hamiltonian_on_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc hB Ω p₀ hΩ hpΩ hΩB Rs Re hRs hRe hR i j U U' V V'
    hU hU' hV hV' hU'U hV'V R D X C hA hG hc hd hZero hRead A ref E Φ Ψ ψ H T
    tube U_big U_tgt V_src U_src
  have h1R : 1 < R := by dsimp [R]; nlinarith
  have h0R : (0 : ℂ) ∈ ball 0 R := mem_ball_self (zero_lt_one.trans h1R)
  have h0T : (0 : ℂ) ∈ T := mem_ball_self (zero_lt_one.trans hRs)
  let M : Set E := ball (0 : ℂ) Re ×ˢ Ω
  have hM : IsOpen M := isOpen_ball.prod hΩ
  have hT : IsOpen T := isOpen_ball
  have hAmp (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) : s * μ.1 ∈ ball 0 R := by
    have hs' : ‖s‖ < Rs := mem_ball_zero_iff.mp hs
    have hμ' : ‖μ.1‖ < Re := mem_ball_zero_iff.mp hμ.1
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact mul_lt_mul' hs'.le hμ' (norm_nonneg _) (zero_lt_one.trans hRs)
  let Q := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × F1PhasePt) => A u v x.1.1 x.1.2 x.2
  let ContactRead := fun (u v : K5Chart) (G : Set P9Pt) =>
    ∀ e ∈ D, ∀ y ∈ G, y ∈ (B.ray e.1 e.2).2.1 u v ∧
      X v u (e, X u v (e, y)) = y ∧ C v u (e, X u v (e, y)) * C u v (e, y) = 1
  have hFread : ContactRead i j U := fun e he y hy => by
    have h := (hRead e.1 he.1 e.2 (ball_subset_closedBall he.2)).2.1 y hy
    exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hGread : ContactRead j i V := fun e he y hy => by
    have h := (hRead e.1 he.1 e.2 (ball_subset_closedBall he.2)).2.2.1 y hy
    exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  let Liouville := fun (F : F1PhasePt → F1PhasePt) (q : F1PhasePt) => ∀ v : F1PhasePt,
    (∑ r : Fin 3, (F q).2 r * (fderiv ℂ F q v).1 r) = ∑ r : Fin 3, q.2 r * v.1 r
  have hPhase (u v : K5Chart) (G : Set P9Pt)
      (hX : AnalyticOnNhd ℂ (X u v) (D ×ˢ G)) (hC : AnalyticOnNhd ℂ (C u v) (D ×ˢ G))
      (hRead : ContactRead u v G) :
      AnalyticOnNhd ℂ (Q u v) (D ×ˢ relFlow_tube G) ∧
      ∀ e ∈ D, ∀ q ∈ relFlow_tube G,
        Q u v (e, q) ∈ f1ConicSector ∧ f1PhaseToContact (Q u v (e, q)) = X u v (e, f1PhaseToContact q) ∧
        Q v u (e, Q u v (e, q)) = q ∧ Liouville (fun q' => Q u v (e, q')) q := by
    have hCNe (e : GenerationParam k × ℂ) (he : e ∈ D) (y : P9Pt) (hy : y ∈ G) : C u v (e, y) ≠ 0 :=
      right_ne_zero_of_mul (by rw [(hRead e he y hy).2.2]; exact one_ne_zero)
    have hQ : AnalyticOnNhd ℂ (Q u v) (D ×ˢ relFlow_tube G) := by
      rintro ⟨e, q⟩ ⟨he, hq⟩
      exact relFlow_analytic_lift hq.1 (hCNe e he _ hq.2) (hX _ ⟨he, hq.2⟩) (hC _ ⟨he, hq.2⟩)
    refine ⟨hQ, ?_⟩
    intro e he q hq
    have hY := hRead e he (f1PhaseToContact q) hq.2
    have ht : (C u v (e, f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hCNe e he _ hq.2)) hq.1
    refine ⟨ht, relFlow_project_lift _ ht, relFlow_lift_inverse q hq.1 hY.2.1 hY.2.2, ?_⟩
    have hXd : DifferentiableAt ℂ (fun y => X u v (e, y)) (f1PhaseToContact q) :=
      ((hX _ ⟨he, hq.2⟩).comp (f := fun y : P9Pt => (e, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hFd : DifferentiableAt ℂ (fun x => Q u v (e, x)) q :=
      ((hQ _ ⟨he, hq⟩).comp (f := fun x : F1PhasePt => (e, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have heT : e.2 ∈ closedBall 0 B.Tc := closedBall_subset_closedBall hR.le (ball_subset_closedBall he.2)
    exact hLift (fun y => X u v (e, y)) (fun y => C u v (e, y)) q hq.1 hXd hFd (hCNe e he _ hq.2)
      (relFlow_contact_law hB.1 (hΩB he.1) heT u v _ hY.1)
  obtain ⟨hFana, hFreadPhase⟩ := hPhase i j U hA hc hFread
  obtain ⟨hGana, hGreadPhase⟩ := hPhase j i V hG hd hGread
  let V_big := relFlow_tube V
  have hBig : IsOpen U_big := relFlow_tubeOpen hU
  have hTgt : IsOpen U_tgt := relFlow_tubeOpen hU'
  have hVsrc : IsOpen V_src := relFlow_tubeOpen hV'
  have hTgtBig : U_tgt ⊆ U_big := fun _ h => ⟨h.1, hU'U h.2⟩
  have hVsrcBig : V_src ⊆ V_big := fun _ h => ⟨h.1, hV'V h.2⟩
  have hZf (p : GenerationParam k) (hp : p ∈ Ω) {q : F1PhasePt} (hq : q ∈ U_big) :
      A i j p 0 q = ref i j q := by
    have h := hZero p hp
    let y := f1PhaseToContact q
    have hx : X i j ((p, 0), y) = k5Transition i j y := h.1 hq.2
    have hm : C i j ((p, 0), y) = k5Multiplier i j y := h.2.1 hq.2
    change f1ContactToPhase (X i j ((p, 0), y)) ((C i j ((p, 0), y))⁻¹ * q.2 0) =
      f1ContactToPhase (k5Transition i j y) ((k5Multiplier i j y)⁻¹ * q.2 0)
    rw [hx, hm]
  have hZr (p : GenerationParam k) (hp : p ∈ Ω) {q : F1PhasePt} (hq : q ∈ V_big) :
      A j i p 0 q = ref j i q := by
    have h := hZero p hp
    let y := f1PhaseToContact q
    have hx : X j i ((p, 0), y) = k5Transition j i y := h.2.2.1 hq.2
    have hm : C j i ((p, 0), y) = k5Multiplier j i y := h.2.2.2 hq.2
    change f1ContactToPhase (X j i ((p, 0), y)) ((C j i ((p, 0), y))⁻¹ * q.2 0) =
      f1ContactToPhase (k5Transition j i y) ((k5Multiplier j i y)⁻¹ * q.2 0)
    rw [hx, hm]
  have hSrc : IsOpen U_src := by
    have h0 : ContinuousOn (A i j p₀ 0) U_big := fun q hq =>
      ((hFana ((p₀, 0), q) ⟨⟨hpΩ, h0R⟩, hq⟩).comp
        (f := fun x : F1PhasePt => ((p₀, 0), x))
        (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
    exact h0.isOpen_inter_preimage hBig hVsrc
  have hSrcMap (p : GenerationParam k) (hp : p ∈ Ω) {q : F1PhasePt} (hq : q ∈ U_src) :
      A i j p 0 q ∈ V_src := by
    rw [hZf p hp hq.1, ← hZf p₀ hpΩ hq.1]
    exact hq.2
  have hSrcConic : f1IsConic U_src := by
    intro q hq r hr
    refine ⟨relFlow_tubeConic U q hq.1 r hr, ?_⟩
    change A i j p₀ 0 (q.1, r • q.2) ∈ V_src
    rw [show A i j p₀ 0 (q.1, r • q.2) = ((A i j p₀ 0 q).1, r • (A i j p₀ 0 q).2) from
      relFlow_lift_scale _ _ q hr]
    exact relFlow_tubeConic V' _ hq.2 r hr
  have hMapF {p : GenerationParam k} (hp : p ∈ Ω) {t : ℂ} (ht : t ∈ ball 0 R) :
      MapsTo (A i j p t) U_big V_big := by
    intro q hq
    have h := hFreadPhase (p, t) ⟨hp, ht⟩ q hq
    refine ⟨h.1, ?_⟩
    rw [h.2.1]
    exact (hRead p hp t (ball_subset_closedBall ht)).2.2.2.1 hq.2
  have hMapFt {p : GenerationParam k} (hp : p ∈ Ω) {t : ℂ} (ht : t ∈ ball 0 R) :
      MapsTo (A i j p t) U_tgt V_src := by
    intro q hq
    have h := hFreadPhase (p, t) ⟨hp, ht⟩ q (hTgtBig hq)
    refine ⟨h.1, ?_⟩
    rw [h.2.1]
    exact (hRead p hp t (ball_subset_closedBall ht)).2.2.2.2.1 hq.2
  have hMapR {p : GenerationParam k} (hp : p ∈ Ω) {t : ℂ} (ht : t ∈ ball 0 R) :
      MapsTo (A j i p t) V_src U_big := by
    intro q hq
    have h := hGreadPhase (p, t) ⟨hp, ht⟩ q (hVsrcBig hq)
    refine ⟨h.1, ?_⟩
    rw [h.2.1]
    exact (hRead p hp t (ball_subset_closedBall ht)).2.2.2.2.2 hq.2
  have hMap0R {p : GenerationParam k} (hp : p ∈ Ω) : MapsTo (A j i p 0) V_src U_src := by
    intro y hy
    have hU := hMapR hp h0R hy
    refine ⟨hU, ?_⟩
    change A i j p₀ 0 (A j i p 0 y) ∈ V_src
    rw [hZf p₀ hpΩ hU, ← hZf p hp hU]
    have hinv : A i j p 0 (A j i p 0 y) = y :=
      (hGreadPhase (p, 0) ⟨hp, h0R⟩ y (hVsrcBig hy)).2.2.1
    rwa [hinv]
  have hForward (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_tgt) :
      Φ s μ q ∈ U_src ∧ Ψ s μ (Φ s μ q) = q := by
    let p := μ.2
    let t := s * μ.1
    have ht := hAmp s hs μ hμ
    have hy := hMapFt hμ.2 ht hq
    refine ⟨hMap0R hμ.2 hy, ?_⟩
    have h0inv : A i j p 0 (A j i p 0 (A i j p t q)) = A i j p t q :=
      (hGreadPhase (p, 0) ⟨hμ.2, h0R⟩ _ (hVsrcBig hy)).2.2.1
    change A j i p t (A i j p 0 (A j i p 0 (A i j p t q))) = q
    rw [h0inv]
    exact (hFreadPhase (p, t) ⟨hμ.2, ht⟩ q (hTgtBig hq)).2.2.1
  have hReverse (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_src) :
      Ψ s μ q ∈ U_big ∧ Φ s μ (Ψ s μ q) = q := by
    let p := μ.2
    let t := s * μ.1
    have ht := hAmp s hs μ hμ
    have hy := hSrcMap p hμ.2 hq
    refine ⟨hMapR hμ.2 ht hy, ?_⟩
    have hInv : A i j p t (A j i p t (A i j p 0 q)) = A i j p 0 q :=
      (hGreadPhase (p, t) ⟨hμ.2, ht⟩ _ (hVsrcBig hy)).2.2.1
    change A j i p 0 (A i j p t (A j i p t (A i j p 0 q))) = q
    rw [hInv]
    exact (hFreadPhase (p, 0) ⟨hμ.2, h0R⟩ q hq.1).2.2.1
  have hPhiZero (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_big) : Φ 0 μ q = q := by
    show A j i μ.2 0 (A i j μ.2 (0 * μ.1) q) = q
    rw [zero_mul]
    exact (hFreadPhase (μ.2, 0) ⟨hμ.2, h0R⟩ q hq).2.2.1
  have hPsiZero (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_src) : Ψ 0 μ q = q := by
    show A j i μ.2 (0 * μ.1) (A i j μ.2 0 q) = q
    rw [zero_mul]
    exact (hFreadPhase (μ.2, 0) ⟨hμ.2, h0R⟩ q hq.1).2.2.1
  have hScl (u v : K5Chart) (p : GenerationParam k) (t : ℂ) (q : F1PhasePt) (r : ℂ) (hr : r ≠ 0) :
      A u v p t (q.1, r • q.2) = ((A u v p t q).1, r • (A u v p t q).2) := relFlow_lift_scale _ _ q hr
  have hPhiScale (s : ℂ) (μ : E) (q : F1PhasePt) (r : ℂ) (hr : r ≠ 0) :
      Φ s μ (q.1, r • q.2) = ((Φ s μ q).1, r • (Φ s μ q).2) := by
    change A j i μ.2 0 (A i j μ.2 (s * μ.1) (q.1, r • q.2)) = _
    rw [hScl i j _ _ q r hr, hScl j i _ _ _ r hr]
  have hPsiScale (s : ℂ) (μ : E) (q : F1PhasePt) (r : ℂ) (hr : r ≠ 0) :
      Ψ s μ (q.1, r • q.2) = ((Ψ s μ q).1, r • (Ψ s μ q).2) := by
    change A j i μ.2 (s * μ.1) (A i j μ.2 0 (q.1, r • q.2)) = _
    rw [hScl i j _ _ q r hr, hScl j i _ _ _ r hr]
  let Z := ℂ × E × F1PhasePt
  have hParam (x : Z) : AnalyticAt ℂ (fun y : Z => y.2.1.2) x :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
  have hClock (x : Z) : AnalyticAt ℂ (fun y : Z => y.1 * y.2.1.1) x :=
    analyticAt_fst.fun_mul (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))
  have hFarg (x : Z) : AnalyticAt ℂ (fun y : Z => ((y.2.1.2, y.1 * y.2.1.1), y.2.2)) x :=
    ((hParam x).prod (hClock x)).prod (analyticAt_snd.comp analyticAt_snd)
  have hZarg (x : Z) : AnalyticAt ℂ (fun y : Z => ((y.2.1.2, (0 : ℂ)), y.2.2)) x :=
    ((hParam x).prod analyticAt_const).prod (analyticAt_snd.comp analyticAt_snd)
  have hPhiAn : AnalyticOnNhd ℂ ψ (T ×ˢ M ×ˢ U_big) := by
    rintro ⟨s, μ, q⟩ ⟨hs, hμ, hq⟩
    have ht := hAmp s hs μ hμ
    have hInner : AnalyticAt ℂ (fun x : Z => A i j x.2.1.2 (x.1 * x.2.1.1) x.2.2) (s, μ, q) :=
      (hFana ((μ.2, s * μ.1), q) ⟨⟨hμ.2, ht⟩, hq⟩).comp_of_eq (hFarg (s, μ, q)) rfl
    exact (hGana ((μ.2, 0), A i j μ.2 (s * μ.1) q) ⟨⟨hμ.2, h0R⟩, hMapF hμ.2 ht hq⟩).comp_of_eq
      (((hParam (s, μ, q)).prod (analyticAt_const (v := (0 : ℂ)))).prod hInner) rfl
  have hPsiAn : AnalyticOnNhd ℂ (fun x : Z => Ψ x.1 x.2.1 x.2.2) (T ×ˢ M ×ˢ U_src) := by
    rintro ⟨s, μ, q⟩ ⟨hs, hμ, hq⟩
    have ht := hAmp s hs μ hμ
    have hInner : AnalyticAt ℂ (fun x : Z => A i j x.2.1.2 0 x.2.2) (s, μ, q) :=
      (hFana ((μ.2, 0), q) ⟨⟨hμ.2, h0R⟩, hq.1⟩).comp_of_eq (hZarg (s, μ, q)) rfl
    exact (hGana ((μ.2, s * μ.1), A i j μ.2 0 q) ⟨⟨hμ.2, ht⟩, hVsrcBig (hSrcMap μ.2 hμ.2 hq)⟩).comp_of_eq
      (((hParam (s, μ, q)).prod (hClock (s, μ, q))).prod hInner) rfl
  have hLiouville (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_big) :
      Liouville (Φ s μ) q := by
    let F := A i j μ.2 (s * μ.1)
    let G := A j i μ.2 0
    have ht := hAmp s hs μ hμ
    have hy : F q ∈ V_big := hMapF hμ.2 ht hq
    have hFd : DifferentiableAt ℂ F q :=
      ((hFana ((μ.2, s * μ.1), q) ⟨⟨hμ.2, ht⟩, hq⟩).comp
        (f := fun x : F1PhasePt => ((μ.2, s * μ.1), x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hGd : DifferentiableAt ℂ G (F q) :=
      ((hGana ((μ.2, 0), F q) ⟨⟨hμ.2, h0R⟩, hy⟩).comp
        (f := fun x : F1PhasePt => ((μ.2, 0), x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hF : Liouville F q := (hFreadPhase (μ.2, s * μ.1) ⟨hμ.2, ht⟩ q hq).2.2.2
    have hG : Liouville G (F q) := (hGreadPhase (μ.2, 0) ⟨hμ.2, h0R⟩ (F q) hy).2.2.2
    intro v
    change (∑ r : Fin 3, (G (F q)).2 r * (fderiv ℂ (G ∘ F) q v).1 r) = _
    rw [fderiv_comp q hGd hFd]
    exact (hG (fderiv ℂ F q v)).trans (hF v)
  have hHAn : AnalyticOnNhd ℂ (fun x : Z => H x.1 x.2.1 x.2.2) (T ×ˢ M ×ˢ U_big) := by
    intro x hx
    have ha := hPhiAn x hx
    have hv : AnalyticAt ℂ (fun x : Z => fderiv ℂ ψ x (1, 0, 0)) x :=
      ((ContinuousLinearMap.apply ℂ F1PhasePt ((1, 0, 0) : Z)).analyticAt _).comp ha.fderiv
    exact Finset.analyticAt_fun_sum Finset.univ fun r _ =>
      (((relFlow_momentum r).analyticAt _).comp ha).fun_mul (((relFlow_base r).analyticAt _).comp hv)
  have hFormula (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_big) :
      H s μ q = ∑ r : Fin 3, (Φ s μ q).2 r * deriv (fun b => (Φ b μ q).1 r) s := by
    have hTlift : HasDerivAt (fun b : ℂ => (b, μ, q)) ((1, 0, 0) : Z) s :=
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (μ, q) s)).hasDerivAt
    have hLine := (hPhiAn (s, μ, q) ⟨hs, hμ, hq⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt s hTlift
    refine Finset.sum_congr rfl fun r _ => congrArg ((Φ s μ q).2 r * ·) ?_
    exact ((relFlow_base r).hasFDerivAt.comp_hasDerivAt s hLine).deriv.symm
  have hHom (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) : f1IsHomog 1 U_big (H s μ) := by
    intro q hq r hr
    rw [hFormula s hs μ hμ _ (relFlow_tubeConic U q hq r hr), hFormula s hs μ hμ q hq,
      zpow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun b => (Φ b μ (q.1, r • q.2)).1 i) = (fun b => (Φ b μ q).1 i) :=
      funext fun b => by rw [hPhiScale b μ q r hr]
    rw [heq, hPhiScale s μ q r hr]
    change (r * (Φ s μ q).2 i) * deriv (fun b => (Φ b μ q).1 i) s = _
    ring
  have hPoisson (s : ℂ) (hs : s ∈ T) (μ : E) (hμ : μ ∈ M) (q : F1PhasePt) (hq : q ∈ U_big) (r : Fin 3) :
      HasDerivAt (fun τ => (Φ τ μ q).1 r) (f1Poisson (H s μ) (fun w => (Φ s μ w).1 r) q) s ∧
      HasDerivAt (fun τ => (Φ τ μ q).2 r) (f1Poisson (H s μ) (fun w => (Φ s μ w).2 r) q) s := by
    let J : ℂ × F1PhasePt → Z := fun w => (w.1, μ, w.2)
    let J' : (ℂ × F1PhasePt) →L[ℂ] Z := (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
      ((0 : (ℂ × F1PhasePt) →L[ℂ] E).prod (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
    let Φ' : ℂ × F1PhasePt → F1PhasePt := fun w => Φ w.1 μ w.2
    have hJ (w : ℂ × F1PhasePt) : HasFDerivAt J J' w :=
      (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).hasFDerivAt.prodMk
        ((hasFDerivAt_const μ w).prodMk (ContinuousLinearMap.snd ℂ ℂ F1PhasePt).hasFDerivAt)
    have hAn : AnalyticOnNhd ℂ Φ' (T ×ˢ U_big) := by
      rintro ⟨b, y⟩ ⟨hb, hy⟩
      have hJAn : AnalyticAt ℂ J (b, y) := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
      exact (hPhiAn (J (b, y)) ⟨hb, hμ, hy⟩).comp hJAn
    have hD (b : ℂ) (hb : b ∈ T) (y : F1PhasePt) (hy : y ∈ U_big) :
        fderiv ℂ Φ' (b, y) = (fderiv ℂ ψ (b, μ, y)).comp J' :=
      ((hPhiAn (J (b, y)) ⟨hb, hμ, hy⟩).differentiableAt.hasFDerivAt.comp (b, y) (hJ (b, y))).fderiv
    have hDSpace (b : ℂ) (hb : b ∈ T) (y : F1PhasePt) (hy : y ∈ U_big) :
        fderiv ℂ (Φ b μ) y = (fderiv ℂ ψ (b, μ, y)).comp
          ((0 : F1PhasePt →L[ℂ] ℂ).prod ((0 : F1PhasePt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F1PhasePt))) := by
      let Jₛ : F1PhasePt → Z := fun w => (b, μ, w)
      let Jₛ' : F1PhasePt →L[ℂ] Z :=
        (0 : F1PhasePt →L[ℂ] ℂ).prod ((0 : F1PhasePt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ F1PhasePt))
      have hK : HasFDerivAt Jₛ Jₛ' y :=
        (hasFDerivAt_const b y).prodMk ((hasFDerivAt_const μ y).prodMk (hasFDerivAt_id y))
      exact ((hPhiAn (Jₛ y) ⟨hb, hμ, hy⟩).differentiableAt.hasFDerivAt.comp y hK).fderiv
    have heq (b : ℂ) (hb : b ∈ T) (y : F1PhasePt) (hy : y ∈ U_big) (v : F1PhasePt) :
        fderiv ℂ Φ' (b, y) (0, v) = fderiv ℂ (Φ b μ) y v := by
      rw [hD b hb y hy, hDSpace b hb y hy]
      rfl
    have hExact : ∀ x ∈ T ×ˢ U_big, ∀ v : F1PhasePt,
        (∑ i : Fin 3, (Φ' x).2 i * (fderiv ℂ Φ' x (0, v)).1 i) = ∑ i : Fin 3, x.2.2 i * v.1 i := by
      rintro ⟨b, y⟩ ⟨hb, hy⟩ v
      rw [heq b hb y hy v]
      exact hLiouville b hb μ hμ y hy v
    have hTimeRes := (hTime (T ×ˢ U_big) Φ' (hT.prod hBig) hAn hExact).2 s q ⟨hs, hq⟩ r
    let H' : F1PhasePt → ℂ := fun w => ∑ i : Fin 3, (Φ' (s, w)).2 i * (fderiv ℂ Φ' (s, w) (1, 0)).1 i
    have hEnergy : H' =ᶠ[𝓝 q] H s μ := by
      refine Filter.eventually_of_mem (hBig.mem_nhds hq) fun y hy => ?_
      change (∑ i : Fin 3, (Φ' (s, y)).2 i * (fderiv ℂ Φ' (s, y) (1, 0)).1 i) = H s μ y
      rw [hD s hs y hy]
      rfl
    change HasDerivAt (fun τ => (Φ τ μ q).1 r) (f1Poisson H' (fun w => (Φ s μ w).1 r) q) s ∧
      HasDerivAt (fun τ => (Φ τ μ q).2 r) (f1Poisson H' (fun w => (Φ s μ w).2 r) q) s at hTimeRes
    simpa only [f1Poisson, f1DP, f1DY, hEnergy.fderiv_eq] using hTimeRes
  have hStar : f4IsStarTimeDom T := by
    refine ⟨hT, h0T, ?_⟩
    intro s hs σ hσ
    apply mem_ball_zero_iff.mpr
    have hs' : ‖s‖ < Rs := mem_ball_zero_iff.mp hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans_lt hs'
  refine ⟨?_, hFormula, ?_⟩
  · exact ⟨hStar, hM, hSrc, hSrcConic, hTgt, relFlow_tubeConic U', hBig, relFlow_tubeConic U,
      hTgtBig, hHAn, hHom, hPhiAn, hPsiAn, hForward, hReverse, hPhiZero, hPsiZero,
      (fun s _ μ _ q _ r hr => hPhiScale s μ q r hr),
      (fun s _ μ _ q _ r hr => hPsiScale s μ q r hr), hPoisson⟩
  intro s hs μ hμ
  have ht := hAmp s hs μ hμ
  have hActual := hRead μ.2 hμ.2 (s * μ.1) (ball_subset_closedBall ht)
  refine ⟨hActual.1, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hy := hMapF hμ.2 ht hq
    exact ⟨(hActual.2.1 _ hq.2).1, hZr μ.2 hμ.2 hy⟩
  · intro q hq
    have hy := hMapFt hμ.2 ht hq
    have h0 := hMapR hμ.2 h0R hy
    exact (hZf μ.2 hμ.2 h0).symm.trans (hGreadPhase (μ.2, 0) ⟨hμ.2, h0R⟩ _ (hVsrcBig hy)).2.2.1
  · intro q hq
    have hMs := hMap0R hμ.2 hq
    have hEq := hZr μ.2 hμ.2 (hVsrcBig hq)
    refine ⟨(hActual.2.2.1 _ (hVsrcBig hq).2).1, hEq ▸ hMs, ?_⟩
    rw [← hEq]
    change A j i μ.2 (s * μ.1) (A i j μ.2 0 (A j i μ.2 0 q)) = _
    have h0 : A i j μ.2 0 (A j i μ.2 0 q) = q :=
      (hGreadPhase (μ.2, 0) ⟨hμ.2, h0R⟩ q (hVsrcBig hq)).2.2.1
    rw [h0]
  · intro U₀ hInside q hq
    have hy := hSrcMap μ.2 hμ.2 hq
    have h := hGreadPhase (μ.2, s * μ.1) ⟨hμ.2, ht⟩ _ (hVsrcBig hy)
    refine ⟨h.1, ?_⟩
    change f1PhaseToContact (A j i μ.2 (s * μ.1) (A i j μ.2 0 q)) ∈ U₀
    rw [h.2.1]
    exact hInside hy.2

end ProjectiveTwistorEinsteinGerms.Cards

end
