module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solution Card for S3 Helper S3.5c (`S_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1_v1`)

Proves `T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1` directly from `D_h_4c2d_lorentz_real_family_v1`
and Mathlib (zero upstream `T_*` dependencies):
1. Finite extrema, path-admissibility joint holomorphy, and compact `iteratedFDeriv ℂ/ℝ` bounds;
2. Real-slice linear embeddings, `realPathEval` / `pathEval` commutation, and `gR` real-analyticity;
3. Main theorem `S_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Finite Extrema, Path Analyticity, and Compact `iteratedFDeriv` Bounds -/

private lemma s35c_exists_pos_min {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ f i := by
  by_cases hne : Nonempty ι
  · have hU : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    exact ⟨Finset.univ.inf' hU f, (Finset.lt_inf'_iff hU).2 fun i _ => hf i,
      fun i => Finset.inf'_le f (Finset.mem_univ i)⟩
  · exact ⟨1, one_pos, fun i => False.elim (hne ⟨i⟩)⟩

private lemma s35c_exists_nonneg_max {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ M :=
  ⟨∑ i : ι, max (f i) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun i => (le_max_left (f i) 0).trans
      (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i))⟩

private def s35c_pathAdmissibleSet {k : ℕ} {V E U C : Type}
    (D : ConditionedDiagramData k V E U C) (Ω : Set (GenerationParam k × ℂ))
    {u w : V} (p : DiagramPath D.src D.tgt u w) :
    Set ((GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ)) :=
  {x | x.1 ∈ Ω ∧ PathAdmissibleOn D x.1.1 x.1.2 p x.2}

private lemma s35c_stepEval_analytic {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    (hD : IsConditionedFiniteDiagram a Tin D) {u v : V} (s : DiagramStep D.src D.tgt u v) :
    AnalyticOnNhd ℂ
      (fun x : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) => stepEval D x.1.1 x.1.2 s x.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ D.parent u) := by
  cases s with
  | fwd e => exact (hD.2.2.1 e).2.1
  | bwd e => exact (hD.2.2.1 e).2.2.1

private lemma s35c_pathEval_open_analytic {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    (hBase : IsOpen a.base) (hD : IsConditionedFiniteDiagram a Tin D) :
    ∀ {u w : V} (p : DiagramPath D.src D.tgt u w),
      IsOpen (s35c_pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) p) ∧
      AnalyticOnNhd ℂ
        (fun x : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) => pathEval D x.1.1 x.1.2 p x.2)
        (s35c_pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) p) := by
  have hΩ : IsOpen (a.base ×ˢ Metric.ball (0 : ℂ) Tin) := hBase.prod Metric.isOpen_ball
  intro u w p
  induction p with
  | nil v =>
    have hEq : s35c_pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) (.nil v) =
        (a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ D.parent v := by ext x; rfl
    rw [hEq]; exact ⟨hΩ.prod (hD.2.1 v).1, analyticOnNhd_snd⟩
  | @cons u v w s rest ih =>
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    let g : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) →
        (GenerationParam k × ℂ) × (Fin (D.dim v) → ℂ) :=
      fun x => (x.1, stepEval D x.1.1 x.1.2 s x.2)
    have hDom : IsOpen (Ω ×ˢ D.parent u) := hΩ.prod (hD.2.1 u).1
    have hg : AnalyticOnNhd ℂ g (Ω ×ˢ D.parent u) := analyticOnNhd_fst.prod (s35c_stepEval_analytic hD s)
    have hEq : s35c_pathAdmissibleSet D Ω (.cons s rest) =
        (Ω ×ˢ D.parent u) ∩ g ⁻¹' s35c_pathAdmissibleSet D Ω rest := by
      ext x; exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩, fun hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
    rw [hEq]
    exact ⟨hg.continuousOn.isOpen_inter_preimage hDom ih.1,
      ih.2.comp (hg.mono Set.inter_subset_left) Set.inter_subset_right⟩

private lemma s35c_iteratedFDeriv_bound_C {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U K : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f U) (hK : IsCompact K) (hKU : K ⊆ U) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ d, ∀ x ∈ K, ‖iteratedFDeriv ℂ m f x‖ ≤ C := by
  have hEach : ∀ m : Fin (d + 1), ∃ Cm : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℂ m.val f x‖ ≤ Cm :=
    fun m => hK.exists_bound_of_continuousOn ((hf.iteratedFDeriv m.val).continuousOn.mono hKU)
  choose Cm hCm using hEach
  obtain ⟨C, hC0, hCle⟩ := s35c_exists_nonneg_max Cm
  exact ⟨C, hC0, fun m hm x hx => (hCm ⟨m, Nat.lt_succ_of_le hm⟩ x hx).trans (hCle ⟨m, Nat.lt_succ_of_le hm⟩)⟩

private lemma s35c_iteratedFDeriv_bound_R {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U K : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℝ f U) (hK : IsCompact K) (hKU : K ⊆ U) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ d, ∀ x ∈ K, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  have hEach : ∀ m : Fin (d + 1), ∃ Cm : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m.val f x‖ ≤ Cm :=
    fun m => hK.exists_bound_of_continuousOn ((hf.iteratedFDeriv m.val).continuousOn.mono hKU)
  choose Cm hCm using hEach
  obtain ⟨C, hC0, hCle⟩ := s35c_exists_nonneg_max Cm
  exact ⟨C, hC0, fun m hm x hx => (hCm ⟨m, Nat.lt_succ_of_le hm⟩ x hx).trans (hCle ⟨m, Nat.lt_succ_of_le hm⟩)⟩

/-! ### Section 2: Real-Slice Embeddings, `realPathEval`, and `gR` Real-Analyticity -/

private def s35c_ofRealVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private def s35c_realPartVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private def s35c_ofRealParamCLM (k : ℕ) : ((Fin k → ℝ) × ℝ) →L[ℝ] H1PassiveParameterV1 k :=
  (s35c_ofRealVecCLM k).prodMap Complex.ofRealCLM

private def s35c_physCoordCLM : RealPoint →L[ℝ] Point :=
  (PhysicalFrame.complexFrameEquiv.toLinearMap.toContinuousLinearMap.restrictScalars ℝ).comp
    (s35c_ofRealVecCLM 4)

private lemma s35c_ofRealVec_realPartVec {n : ℕ} {z : Fin n → ℂ} (hz : IsRealVec z) :
    ofRealVec (realPartVec z) = z := by
  funext i; exact Complex.ext rfl (by simp [ofRealVec, realPartVec, hz i])

private lemma s35c_realPartVec_ofRealVec {n : ℕ} (x : Fin n → ℝ) :
    realPartVec (ofRealVec x) = x := by
  funext i; simp [realPartVec, ofRealVec]

private lemma s35c_ofRealVec_dist {n : ℕ} (x y : Fin n → ℝ) :
    dist (ofRealVec x) (ofRealVec y) = dist x y := by
  simp only [dist_eq_norm, Pi.norm_def]
  congr 1; refine Finset.sup_congr rfl fun b _ => ?_
  show ‖((x b : ℂ) - (y b : ℂ))‖₊ = ‖x b - y b‖₊
  rw [← Complex.ofReal_sub, Complex.nnnorm_real]

private lemma s35c_h4ConjParam_ofReal {k : ℕ} (st : (Fin k → ℝ) × ℝ) :
    h4ConjParamV1 (h4OfRealParamV1 st) = h4OfRealParamV1 st := by
  ext i
  · simp [h4ConjParamV1, h4OfRealParamV1, conjVec, ofRealVec]
  · simp [h4ConjParamV1, h4OfRealParamV1]

private lemma s35c_realPath_comm {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {realBase : Set (Fin k → ℝ)}
    {D : ConditionedDiagramData k V E U C}
    (hRD : IsRealCompatibleDiagram a Tin realBase D)
    {s : Fin k → ℝ} (hs : s ∈ realBase) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) Tin) :
    ∀ {u w : V} (p : DiagramPath D.src D.tgt u w) (x : Fin (D.dim u) → ℝ),
      PathAdmissibleOn D (ofRealVec s) (t : ℂ) p (ofRealVec x) →
      ofRealVec (realPathEval D s t p x) = pathEval D (ofRealVec s) (t : ℂ) p (ofRealVec x) := by
  intro u w p
  induction p with
  | nil _ => intro _ _; rfl
  | @cons u v w step rest ih =>
    intro x hadm
    have hstep_real : IsRealVec (stepEval D (ofRealVec s) (t : ℂ) step (ofRealVec x)) := by
      cases step with
      | fwd e => exact (hRD.2.2.2 e s hs t ht).1 x hadm.1
      | bwd e => exact (hRD.2.2.2 e s hs t ht).2 x hadm.1
    have hstep_eq : ofRealVec (realStepEval D s t step x) =
        stepEval D (ofRealVec s) (t : ℂ) step (ofRealVec x) :=
      s35c_ofRealVec_realPartVec hstep_real
    change ofRealVec (realPathEval D s t rest (realStepEval D s t step x)) = _
    rw [ih (realStepEval D s t step x) (by simpa only [hstep_eq] using hadm.2), hstep_eq]; rfl

private lemma s35c_realSlice_analytic {k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Ω : Set (H1PassiveParameterV1 k)} {U : Set Y} {f : H1PassiveParameterV1 k × Y → ℂ}
    (hf : AnalyticOnNhd ℂ f (Ω ×ˢ U)) :
    AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × Y => f (h4OfRealParamV1 z.1, z.2))
      ((h4OfRealParamV1 ⁻¹' Ω) ×ˢ U) := fun z hz => by
  let L : (((Fin k → ℝ) × ℝ) × Y) →L[ℝ] (H1PassiveParameterV1 k × Y) :=
    (s35c_ofRealParamCLM k).prodMap (ContinuousLinearMap.id ℝ Y)
  exact ((hf (h4OfRealParamV1 z.1, z.2) hz).restrictScalars).comp_of_eq (L.analyticAt z) rfl

private lemma s35c_realSlice_analytic_vec {k m : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set (H1PassiveParameterV1 k)} {U : Set (Fin m → ℂ)}
    {f : H1PassiveParameterV1 k × (Fin m → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f (Ω ×ˢ U)) :
    AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × (Fin m → ℝ) => f (h4OfRealParamV1 z.1, ofRealVec z.2))
      ((h4OfRealParamV1 ⁻¹' Ω) ×ˢ realSliceSet U) := fun z hz => by
  let L : (((Fin k → ℝ) × ℝ) × (Fin m → ℝ)) →L[ℝ] (H1PassiveParameterV1 k × (Fin m → ℂ)) :=
    (s35c_ofRealParamCLM k).prodMap (s35c_ofRealVecCLM m)
  exact ((hf (h4OfRealParamV1 z.1, ofRealVec z.2) hz).restrictScalars).comp_of_eq (L.analyticAt z) rfl

/-! ### Section 3: Main Theorem Proof -/

theorem S_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1_v1 :
    T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1 := by
  constructor
  · -- Part (1): Complex conditioned finite diagram D compatibility + simultaneous order-d ℂ bounds
    intro k V E U C _ _ _ _ a Tin D L Ω_cov r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
      hBase hD hΩ_sub hL_an hCurv
    rcases hCurv with ⟨hΩ_open, _, _, hρN, hrN, _, hKN, h3rN, hgF_an, _, _, hγ_an, hP_an, _⟩
    have hTmN : 0 < Tm_N := by linarith
    obtain ⟨rVert, hrVert, hrVertLe⟩ := s35c_exists_pos_min (fun v : V => D.coordBuf v) fun v => (hD.2.1 v).2.2.2.1
    obtain ⟨rConic, hrConic, hrConicLe⟩ := s35c_exists_pos_min (fun v : V => D.conicBuf v) fun v => (hD.2.1 v).2.2.2.2.1
    obtain ⟨rComp, hrComp, hrCompLe⟩ := s35c_exists_pos_min (fun c : C => D.compBuf c) fun c => (hD.2.2.2.2 c).1
    obtain ⟨uMin, huMin, huMinLe⟩ := s35c_exists_pos_min (fun u : U => D.unitLower u) fun u => (hD.2.2.2.1 u).1
    obtain ⟨MEdge, hMEdge0, hMEdgeLe⟩ := s35c_exists_nonneg_max (fun e : E => D.mapBound e)
    obtain ⟨MUnit, hMUnit0, hMUnitLe⟩ := s35c_exists_nonneg_max (fun u : U => D.unitUpper u)
    let rCommon : ℝ := min ρ_N (min r_N (min rVert (min rConic rComp)))
    let MCommon : ℝ := max MEdge MUnit
    have hrC : 0 < rCommon := lt_min hρN (lt_min hrN (lt_min hrVert (lt_min hrConic hrComp)))
    have hrC_ρ : rCommon ≤ ρ_N := min_le_left _ _
    have hrC_r : rCommon ≤ r_N := (min_le_right _ _).trans (min_le_left _ _)
    have hrC_v : rCommon ≤ rVert := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrC_co : rCommon ≤ rConic := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hrC_cp : rCommon ≤ rComp := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hPathAn : ∀ c : C, AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
          pathEval D x.1.1 x.1.2 (D.compPath c) x.2) (Ω_cov ×ˢ D.compDomain c) := fun c =>
      (s35c_pathEval_open_analytic hBase hD (D.compPath c)).2.mono fun x hx =>
        ⟨hΩ_sub hx.1, ((hD.2.2.2.2 c).2.2 x.1.1 (hΩ_sub hx.1).1 x.1.2 (hΩ_sub hx.1).2 x.2 hx.2).1⟩
    refine ⟨rCommon, uMin, MCommon, hrC, huMin, le_max_of_le_left hMEdge0, hrC_ρ, hrC_r,
      fun v => ⟨hrC_v.trans (hrVertLe v), hrC_co.trans (hrConicLe v),
        fun z hz => (Metric.closedBall_subset_ball (by linarith [hrC_v.trans (hrVertLe v)])).trans
          ((hD.2.1 v).2.2.2.2.2.1 z hz),
        fun z hz => (Metric.closedBall_subset_ball (by linarith [hrC_co.trans (hrConicLe v)])).trans
          ((hD.2.1 v).2.2.2.2.2.2 z hz)⟩,
      fun e => (hMEdgeLe e).trans (le_max_left _ _),
      fun u => ⟨huMinLe u, (hMUnitLe u).trans (le_max_right _ _),
        fun x hx => ((hD.2.2.2.1 u).2.2.1 x ⟨hΩ_sub hx.1, hx.2⟩).inv (fun h0 => by
          have hlo := ((hD.2.2.2.1 u).2.2.2 x.1.1 (hΩ_sub hx.1).1 x.1.2 (hΩ_sub hx.1).2 x.2 hx.2).1
          rw [h0, norm_zero] at hlo; linarith [(hD.2.2.2.1 u).1]),
        fun p hp z hz => by
          have hlo := ((hD.2.2.2.1 u).2.2.2 p.1 (hΩ_sub hp).1 p.2 (hΩ_sub hp).2 z hz).1
          have hne : D.unitVal u p.1 p.2 z ≠ 0 := fun h0 => by
            rw [h0, norm_zero] at hlo; linarith [(hD.2.2.2.1 u).1]
          exact ⟨hne, by rw [norm_inv]; exact inv_anti₀ huMin ((huMinLe u).trans hlo)⟩⟩,
      fun c => ⟨hrC_cp.trans (hrCompLe c), hPathAn c, fun p hp z hz =>
        ⟨(Metric.ball_subset_ball (hrC_cp.trans (hrCompLe c))).trans
            ((hD.2.2.2.2 c).2.2 p.1 (hΩ_sub hp).1 p.2 (hΩ_sub hp).2 z hz).2,
         (Metric.closedBall_subset_ball (by linarith [hrC_cp.trans (hrCompLe c)])).trans
            ((hD.2.2.2.2 c).2.2 p.1 (hΩ_sub hp).1 p.2 (hΩ_sub hp).2 z hz).2⟩⟩,
      fun d K_p K_v K_c hKp hKp_sub hKv hKc => ?_⟩
    -- Simultaneous order-d ℂ Fréchet derivative bounds on compact subsets
    obtain ⟨C_L, hCL0, hCL⟩ := s35c_iteratedFDeriv_bound_C hL_an hKp hKp_sub d
    have hE_bd : ∀ e : E, ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ j ≤ d, ∀ p ∈ K_p,
        (∀ z ∈ K_v (D.src e), ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.src e)) → ℂ) =>
          D.edgeMap e x.1.1 x.1.2 x.2) (p, z)‖ ≤ Ce) ∧
        (∀ w ∈ K_v (D.tgt e), ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.tgt e)) → ℂ) =>
          D.edgeInv e x.1.1 x.1.2 x.2) (p, w)‖ ≤ Ce) := fun e => by
      obtain ⟨C1, hC10, hC1⟩ := s35c_iteratedFDeriv_bound_C (hD.2.2.1 e).2.1 (hKp.prod (hKv (D.src e)).1)
        (Set.prod_mono (hKp_sub.trans hΩ_sub) (hKv (D.src e)).2) d
      obtain ⟨C2, _, hC2⟩ := s35c_iteratedFDeriv_bound_C (hD.2.2.1 e).2.2.1 (hKp.prod (hKv (D.tgt e)).1)
        (Set.prod_mono (hKp_sub.trans hΩ_sub) (hKv (D.tgt e)).2) d
      exact ⟨max C1 C2, le_max_of_le_left hC10, fun j hj p hp =>
        ⟨fun z hz => (hC1 j hj (p, z) ⟨hp, hz⟩).trans (le_max_left _ _),
         fun w hw => (hC2 j hj (p, w) ⟨hp, hw⟩).trans (le_max_right _ _)⟩⟩
    choose Ce _ hCe using hE_bd
    obtain ⟨C_E, _, hCE⟩ := s35c_exists_nonneg_max Ce
    have hC_bd : ∀ c : C, ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ j ≤ d, ∀ p ∈ K_p, ∀ z ∈ K_c c,
        ‖iteratedFDeriv ℂ j (fun x : H1PassiveParameterV1 k × (Fin (D.dim (D.compStart c)) → ℂ) =>
          pathEval D x.1.1 x.1.2 (D.compPath c) x.2) (p, z)‖ ≤ Cc := fun c => by
      obtain ⟨Cc, hCc0, hCc⟩ := s35c_iteratedFDeriv_bound_C (hPathAn c) (hKp.prod (hKc c).1)
        (Set.prod_mono hKp_sub (hKc c).2) d
      exact ⟨Cc, hCc0, fun j hj p hp z hz => hCc j hj (p, z) ⟨hp, hz⟩⟩
    choose Cc _ hCc using hC_bd
    obtain ⟨C_C, _, hCC⟩ := s35c_exists_nonneg_max Cc
    have hKpt_sub : K_p ×ˢ Metric.closedBall (0 : Point) (rCommon / 2) ⊆ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N :=
      Set.prod_mono hKp_sub (Metric.closedBall_subset_ball (by linarith))
    have hGF_bd : ∀ ab : Index × Index, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ j ≤ d, ∀ p ∈ K_p,
        ∀ x ∈ Metric.closedBall (0 : Point) (rCommon / 2),
          ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => gN q ab.1 ab.2) (p, x)‖ ≤ Cab ∧
          ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × Point => F_N q ab.1 ab.2) (p, x)‖ ≤ Cab := fun ab => by
      obtain ⟨C1, hC10, hC1⟩ := s35c_iteratedFDeriv_bound_C (hgF_an ab.1 ab.2).1
        (hKp.prod (isCompact_closedBall 0 (rCommon / 2))) hKpt_sub d
      obtain ⟨C2, _, hC2⟩ := s35c_iteratedFDeriv_bound_C (hgF_an ab.1 ab.2).2
        (hKp.prod (isCompact_closedBall 0 (rCommon / 2))) hKpt_sub d
      exact ⟨max C1 C2, le_max_of_le_left hC10, fun j hj p hp x hx =>
        ⟨(hC1 j hj (p, x) ⟨hp, hx⟩).trans (le_max_left _ _),
         (hC2 j hj (p, x) ⟨hp, hx⟩).trans (le_max_right _ _)⟩⟩
    choose Cgf _ hCgf using hGF_bd
    obtain ⟨C_GF, _, hCGF⟩ := s35c_exists_nonneg_max Cgf
    let K_fl : Set (Point × Point × ℂ) :=
      Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
        (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2))
    have hKfl_comp : IsCompact K_fl :=
      (isCompact_closedBall 0 (r_N / 2)).prod
        ((isCompact_closedBall 0 (K_N / 2)).prod (isCompact_closedBall 0 (Tm_N / 2)))
    have hKfl_sub : K_p ×ˢ K_fl ⊆ Ω_cov ×ˢ flowDom r_N K_N Tm_N :=
      Set.prod_mono hKp_sub fun u hu =>
        ⟨by have h := mem_closedBall_zero_iff.mp hu.1; linarith,
         by have h := mem_closedBall_zero_iff.mp hu.2.1; linarith,
         by have h := mem_closedBall_zero_iff.mp hu.2.2; linarith⟩
    obtain ⟨C_γ, _, hCγ⟩ := s35c_iteratedFDeriv_bound_C hγ_an (hKp.prod hKfl_comp) hKfl_sub d
    have hP_bd : ∀ ab : Fin 4 × Fin 4, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ j ≤ d, ∀ p ∈ K_p, ∀ u ∈ K_fl,
        ‖iteratedFDeriv ℂ j (fun q : H1PassiveParameterV1 k × (Point × Point × ℂ) => P_LT q ab.1 ab.2) (p, u)‖ ≤ Cab := fun ab => by
      obtain ⟨Cab, hCab0, hCab⟩ := s35c_iteratedFDeriv_bound_C (hP_an ab.1 ab.2) (hKp.prod hKfl_comp) hKfl_sub d
      exact ⟨Cab, hCab0, fun j hj p hp u hu => hCab j hj (p, u) ⟨hp, hu⟩⟩
    choose Cp _ hCp using hP_bd
    obtain ⟨C_P, _, hCP⟩ := s35c_exists_nonneg_max Cp
    let Cd : ℝ := max C_L (max C_E (max C_C (max C_GF (max C_γ C_P))))
    refine ⟨Cd, le_max_of_le_left hCL0, fun j hj p hp =>
      ⟨(hCL j hj p hp).trans (le_max_left _ _),
       fun e => ⟨fun z hz => ((hCe e j hj p hp).1 z hz).trans ((hCE e).trans (le_max_of_le_right (le_max_left _ _))),
         fun w hw => ((hCe e j hj p hp).2 w hw).trans ((hCE e).trans (le_max_of_le_right (le_max_left _ _)))⟩,
       fun c z hz => (hCc c j hj p hp z hz).trans ((hCC c).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
       fun x hx a b => ⟨((hCgf (a, b) j hj p hp x hx).1).trans ((hCGF (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))),
         ((hCgf (a, b) j hj p hp x hx).2).trans ((hCGF (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))⟩,
       fun u hu => ⟨(hCγ j hj (p, u) ⟨hp, hu⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))),
         fun a b => (hCp (a, b) j hj p hp u hu).trans ((hCP (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))⟩⟩⟩
  · -- Part (2): Real-analytic Lorentzian Einstein family gR & real-compatible diagram D + order-d ℝ bounds
    intro k V E U C _ _ _ _ a Tin Rrad D L realBase realRetained Ω_cov r_G ρ_N r_N K_N Tm_N
      G gN F_N φ_exp ψ_exp γ_N P_LT hBase hRD hRetComp hRetSub hRrad0 hRradTin hRetCov hL_an hCurv
    rcases hCurv with ⟨hΩ_open, _, _, hρN, hrN, _, hKN, h3rN, hgF_an, _, _, hγ_an, hP_an, hCurvPt⟩
    have hTmN : 0 < Tm_N := by linarith
    have hD : IsConditionedFiniteDiagram a Tin D := hRD.1
    have hRealBaseOpen : IsOpen realBase := hRD.2.1
    have hRealBaseSub : ofRealVec '' realBase ⊆ a.base := hRD.2.2.1
    let realΩ_cov : Set ((Fin k → ℝ) × ℝ) := h4OfRealParamV1 ⁻¹' Ω_cov
    let ΩR : Set ((Fin k → ℝ) × ℝ) := realBase ×ˢ Metric.ball (0 : ℝ) Tin
    let realU : Set ((Fin k → ℝ) × ℝ) := realΩ_cov ∩ ΩR
    have hRealU_open : IsOpen realU :=
      (hΩ_open.preimage (s35c_ofRealParamCLM k).continuous).inter (hRealBaseOpen.prod Metric.isOpen_ball)
    have hRet_in_U : realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realU := fun st hst =>
      ⟨hRetCov hst, hRetSub hst.1, Metric.closedBall_subset_ball hRradTin hst.2⟩
    have hU_to_Ω : ∀ st ∈ realU, h4OfRealParamV1 st ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin := fun st hst =>
      ⟨hRealBaseSub ⟨st.1, hst.2.1, rfl⟩,
       by have ht := mem_ball_zero_iff.mp hst.2.2; simpa [h4OfRealParamV1, mem_ball_zero_iff] using ht⟩
    obtain ⟨rComp, hrComp, hrCompLe⟩ := s35c_exists_pos_min (fun c : C => D.compBuf c) fun c => (hD.2.2.2.2 c).1
    obtain ⟨uMin, huMin, huMinLe⟩ := s35c_exists_pos_min (fun u : U => D.unitLower u) fun u => (hD.2.2.2.1 u).1
    obtain ⟨MEdge, hMEdge0, hMEdgeLe⟩ := s35c_exists_nonneg_max (fun e : E => D.mapBound e)
    obtain ⟨MUnit, _, hMUnitLe⟩ := s35c_exists_nonneg_max (fun u : U => D.unitUpper u)
    let C_fr : ℝ := ‖s35c_physCoordCLM‖ + 1
    have hCfr : 0 < C_fr := by linarith [norm_nonneg s35c_physCoordCLM]
    let rReal : ℝ := min ρ_N (min r_N (min rComp (ρ_N / C_fr)))
    let MReal : ℝ := max MEdge MUnit
    have hrR : 0 < rReal := lt_min hρN (lt_min hrN (lt_min hrComp (div_pos hρN hCfr)))
    have hrR_ρ : rReal ≤ ρ_N := min_le_left _ _
    have hrR_r : rReal ≤ r_N := (min_le_right _ _).trans (min_le_left _ _)
    have hrR_cp : rReal ≤ rComp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrR_div : rReal ≤ ρ_N / C_fr := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCoordBall : ∀ u ∈ Metric.ball (0 : RealPoint) rReal,
        PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) ρ_N := fun u hu => by
      rw [mem_ball_zero_iff]; change ‖s35c_physCoordCLM u‖ < ρ_N
      calc ‖s35c_physCoordCLM u‖ ≤ ‖s35c_physCoordCLM‖ * ‖u‖ := s35c_physCoordCLM.le_opNorm u
        _ ≤ C_fr * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
        _ < C_fr * (ρ_N / C_fr) := mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp hu).trans_le hrR_div) hCfr
        _ = ρ_N := mul_div_cancel₀ ρ_N hCfr.ne'
    let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
      fun s t => restrictToRealMetric (fun x : Point => gN (h4OfRealParamV1 (s, t), x))
    have hgR_an : ∀ a' b' : Fin 4,
        AnalyticOnNhd ℝ (fun v : ((Fin k → ℝ) × ℝ) × RealPoint => gR v.1.1 v.1.2 v.2 a' b')
          (realU ×ˢ Metric.ball (0 : RealPoint) rReal) := fun a' b' v hv => by
      let Lmap : (((Fin k → ℝ) × ℝ) × RealPoint) →L[ℝ] (H1PassiveParameterV1 k × Point) :=
        (s35c_ofRealParamCLM k).prodMap s35c_physCoordCLM
      have hEnt : ∀ p q : Index, AnalyticAt ℝ (fun w : ((Fin k → ℝ) × ℝ) × RealPoint =>
          gN (h4OfRealParamV1 w.1, PhysicalFrame.coordinatesToPoint (ofRealVec w.2)) p q) v := fun p q =>
        (((hgF_an p q).1 (Lmap v) ⟨hv.1.1, hCoordBall v.2 hv.2⟩).restrictScalars).comp_of_eq (Lmap.analyticAt v) rfl
      have hPhys : AnalyticAt ℝ (fun w : ((Fin k → ℝ) × ℝ) × RealPoint =>
          toPhysMetric (fun x => gN (h4OfRealParamV1 w.1, x)) (ofRealVec w.2) a' b') v := by
        change AnalyticAt ℝ (fun w : ((Fin k → ℝ) × ℝ) × RealPoint =>
          ∑ q : Index, (∑ p : Index, physFrameMatrix p a' *
            gN (h4OfRealParamV1 w.1, PhysicalFrame.coordinatesToPoint (ofRealVec w.2)) p q) *
            physFrameMatrix q b') v
        exact Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun p _ => analyticAt_const.mul (hEnt p q)).mul analyticAt_const
      exact (Complex.reCLM.analyticAt _).comp_of_eq hPhys rfl
    have hStepFwd_an : ∀ e : E, AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) => realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.src e))) := fun e x hx =>
      ((s35c_realPartVecCLM (D.dim (D.tgt e))).analyticAt _).comp_of_eq
        (s35c_realSlice_analytic_vec (hD.2.2.1 e).2.1 x ⟨hU_to_Ω x.1 hx.1, hx.2⟩) rfl
    have hStepBwd_an : ∀ e : E, AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) => realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
        (realU ×ˢ realSliceSet (D.parent (D.tgt e))) := fun e x hx =>
      ((s35c_realPartVecCLM (D.dim (D.src e))).analyticAt _).comp_of_eq
        (s35c_realSlice_analytic_vec (hD.2.2.1 e).2.2.1 x ⟨hU_to_Ω x.1 hx.1, hx.2⟩) rfl
    have hPathComm : ∀ c : C, ∀ st ∈ realU, ∀ x ∈ realSliceSet (D.compDomain c),
        ofRealVec (realPathEval D st.1 st.2 (D.compPath c) x) =
          pathEval D (ofRealVec st.1) (st.2 : ℂ) (D.compPath c) (ofRealVec x) := fun c st hst x hx =>
      s35c_realPath_comm hRD hst.2.1 hst.2.2 (D.compPath c) x
        ((hD.2.2.2.2 c).2.2 _ (hU_to_Ω st hst).1 _ (hU_to_Ω st hst).2 _ hx).1
    have hPathR_an : ∀ c : C, AnalyticOnNhd ℝ
        (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
          realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
        (realU ×ˢ realSliceSet (D.compDomain c)) := fun c x hx => by
      have hInd : ∀ {u w : V} (p : DiagramPath D.src D.tgt u w),
          AnalyticOnNhd ℝ (fun y : ((Fin k → ℝ) × ℝ) × (Fin (D.dim u) → ℝ) =>
            realPathEval D y.1.1 y.1.2 p y.2)
            {y | y.1 ∈ realU ∧ PathAdmissibleOn D (ofRealVec y.1.1) (y.1.2 : ℂ) p (ofRealVec y.2)} := by
        intro u w p; induction p with
        | nil _ => exact analyticOnNhd_snd
        | @cons u v w step rest ih =>
          intro y hy
          have hst_an : AnalyticAt ℝ (fun z : ((Fin k → ℝ) × ℝ) × (Fin (D.dim u) → ℝ) =>
              realStepEval D z.1.1 z.1.2 step z.2) y := by
            cases step with
            | fwd e => exact hStepFwd_an e y ⟨hy.1, hy.2.1⟩
            | bwd e => exact hStepBwd_an e y ⟨hy.1, hy.2.1⟩
          have hst_eq : ofRealVec (realStepEval D y.1.1 y.1.2 step y.2) =
              stepEval D (ofRealVec y.1.1) (y.1.2 : ℂ) step (ofRealVec y.2) := by
            cases step with
            | fwd e => exact s35c_ofRealVec_realPartVec ((hRD.2.2.2 e y.1.1 hy.1.2.1 y.1.2 hy.1.2.2).1 y.2 hy.2.1)
            | bwd e => exact s35c_ofRealVec_realPartVec ((hRD.2.2.2 e y.1.1 hy.1.2.1 y.1.2 hy.1.2.2).2 y.2 hy.2.1)
          exact (ih (y.1, realStepEval D y.1.1 y.1.2 step y.2) ⟨hy.1, by simpa only [hst_eq] using hy.2.2⟩).comp_of_eq
            (analyticAt_fst.prod hst_an) rfl
      exact hInd (D.compPath c) x ⟨hx.1, ((hD.2.2.2.2 c).2.2 _ (hU_to_Ω x.1 hx.1).1 _ (hU_to_Ω x.1 hx.1).2 _ hx.2).1⟩
    refine ⟨realU, rReal, uMin, MReal, hRealU_open, hRet_in_U, Set.inter_subset_left,
      fun _ hst => hst.2.1, hrR, hrR_ρ, hrR_r, huMin, le_max_of_le_left hMEdge0, hCoordBall, hgR_an,
      fun st hst => by
        have hRealP := (hCurvPt (h4OfRealParamV1 st) hst.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (s35c_h4ConjParam_ofReal st)
        exact ⟨hRealP.1, hRealP.2.1, hRealP.2.2.1⟩,
      fun e => ⟨(hMEdgeLe e).trans (le_max_left _ _), hStepFwd_an e, hStepBwd_an e, fun st hst => ⟨fun x hx => by
        have hPar : ofRealVec x ∈ D.parent (D.src e) :=
          (hD.2.1 (D.src e)).2.2.2.2.2.1 (ofRealVec x) hx (Metric.mem_ball_self (hD.2.1 (D.src e)).2.2.2.1)
        have hEq := s35c_ofRealVec_realPartVec ((hRD.2.2.2 e st.1 hst.2.1 st.2 hst.2.2).1 x hPar)
        have hInv := ((hD.2.2.1 e).2.2.2 _ (hU_to_Ω st hst).1 _ (hU_to_Ω st hst).2).2.2.1 (ofRealVec x) hx
        dsimp only [h4OfRealParamV1] at hInv
        exact ⟨by change ofRealVec (realPartVec (D.edgeMap e _ _ _)) ∈ D.parent (D.tgt e); simpa only [hEq] using hInv.1,
          by change realPartVec (D.edgeInv e _ _ (ofRealVec (realPartVec (D.edgeMap e _ _ _)))) = x
             rw [hEq, hInv.2, s35c_realPartVec_ofRealVec]⟩,
        fun y hy => by
        have hPar : ofRealVec y ∈ D.parent (D.tgt e) :=
          (hD.2.1 (D.tgt e)).2.2.2.2.2.1 (ofRealVec y) hy (Metric.mem_ball_self (hD.2.1 (D.tgt e)).2.2.2.1)
        have hEq := s35c_ofRealVec_realPartVec ((hRD.2.2.2 e st.1 hst.2.1 st.2 hst.2.2).2 y hPar)
        have hInv := ((hD.2.2.1 e).2.2.2 _ (hU_to_Ω st hst).1 _ (hU_to_Ω st hst).2).2.2.2 (ofRealVec y) hy
        dsimp only [h4OfRealParamV1] at hInv
        exact ⟨by change ofRealVec (realPartVec (D.edgeInv e _ _ _)) ∈ D.parent (D.src e); simpa only [hEq] using hInv.1,
          by change realPartVec (D.edgeMap e _ _ (ofRealVec (realPartVec (D.edgeInv e _ _ _)))) = y
             rw [hEq, hInv.2, s35c_realPartVec_ofRealVec]⟩⟩⟩,
      fun u => ⟨huMinLe u, (hMUnitLe u).trans (le_max_right _ _)⟩,
      fun c => ⟨hrR_cp.trans (hrCompLe c), hPathR_an c, fun st hst x hx => by
        have hcm := hPathComm c st hst x hx
        have hbuf := ((hD.2.2.2.2 c).2.2 _ (hU_to_Ω st hst).1 _ (hU_to_Ω st hst).2 _ hx).2
        dsimp only [h4OfRealParamV1] at hbuf
        refine ⟨hcm, fun y hy => ?_, fun y hy => ?_⟩
        · change ofRealVec y ∈ D.parent (D.compEnd c)
          apply hbuf; rw [Metric.mem_ball, ← hcm, s35c_ofRealVec_dist]
          exact (Metric.mem_ball.mp hy).trans_le (hrR_cp.trans (hrCompLe c))
        · change ofRealVec y ∈ D.parent (D.compEnd c)
          apply hbuf; rw [Metric.mem_ball, ← hcm, s35c_ofRealVec_dist]
          exact (Metric.mem_closedBall.mp hy).trans_lt (by linarith [hrR_cp.trans (hrCompLe c)])⟩,
      fun d K_v K_c hKv hKc => ?_⟩
    -- Simultaneous order-d ℝ Fréchet derivative bounds on compact real subsets
    let K_st : Set ((Fin k → ℝ) × ℝ) := realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad
    have hKst_comp : IsCompact K_st := hRetComp.prod (isCompact_closedBall 0 Rrad)
    have hLre_an : AnalyticOnNhd ℝ (fun q : (Fin k → ℝ) × ℝ => (L (ofRealVec q.1) (q.2 : ℂ)).re) realU :=
      fun q hq => (Complex.reCLM.analyticAt _).comp_of_eq
        (((hL_an (h4OfRealParamV1 q) hq.1).restrictScalars).comp_of_eq ((s35c_ofRealParamCLM k).analyticAt q) rfl) rfl
    obtain ⟨C_L, hCL0, hCL⟩ := s35c_iteratedFDeriv_bound_R hLre_an hKst_comp hRet_in_U d
    have hE_bd : ∀ e : E, ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ j ≤ d, ∀ st ∈ K_st,
        (∀ x ∈ K_v (D.src e), ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
          realStepEval D v.1.1 v.1.2 (.fwd e) v.2) (st, x)‖ ≤ Ce) ∧
        (∀ y ∈ K_v (D.tgt e), ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
          realStepEval D v.1.1 v.1.2 (.bwd e) v.2) (st, y)‖ ≤ Ce) := fun e => by
      obtain ⟨C1, hC10, hC1⟩ := s35c_iteratedFDeriv_bound_R (hStepFwd_an e) (hKst_comp.prod (hKv (D.src e)).1)
        (Set.prod_mono hRet_in_U (hKv (D.src e)).2) d
      obtain ⟨C2, _, hC2⟩ := s35c_iteratedFDeriv_bound_R (hStepBwd_an e) (hKst_comp.prod (hKv (D.tgt e)).1)
        (Set.prod_mono hRet_in_U (hKv (D.tgt e)).2) d
      exact ⟨max C1 C2, le_max_of_le_left hC10, fun j hj st hst =>
        ⟨fun x hx => (hC1 j hj (st, x) ⟨hst, hx⟩).trans (le_max_left _ _),
         fun y hy => (hC2 j hj (st, y) ⟨hst, hy⟩).trans (le_max_right _ _)⟩⟩
    choose Ce _ hCe using hE_bd
    obtain ⟨C_E, _, hCE⟩ := s35c_exists_nonneg_max Ce
    have hC_bd : ∀ c : C, ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ j ≤ d, ∀ st ∈ K_st, ∀ x ∈ K_c c,
        ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
          realPathEval D v.1.1 v.1.2 (D.compPath c) v.2) (st, x)‖ ≤ Cc := fun c => by
      obtain ⟨Cc, hCc0, hCc⟩ := s35c_iteratedFDeriv_bound_R (hPathR_an c) (hKst_comp.prod (hKc c).1)
        (Set.prod_mono hRet_in_U (hKc c).2) d
      exact ⟨Cc, hCc0, fun j hj st hst x hx => hCc j hj (st, x) ⟨hst, hx⟩⟩
    choose Cc _ hCc using hC_bd
    obtain ⟨C_C, _, hCC⟩ := s35c_exists_nonneg_max Cc
    have hGR_bd : ∀ ab : Fin 4 × Fin 4, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ j ≤ d, ∀ st ∈ K_st,
        ∀ x ∈ Metric.closedBall (0 : RealPoint) (rReal / 2),
          ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × RealPoint => gR v.1.1 v.1.2 v.2 ab.1 ab.2) (st, x)‖ ≤ Cab := fun ab => by
      obtain ⟨Cab, hCab0, hCab⟩ := s35c_iteratedFDeriv_bound_R (hgR_an ab.1 ab.2)
        (hKst_comp.prod (isCompact_closedBall 0 (rReal / 2)))
        (Set.prod_mono hRet_in_U (Metric.closedBall_subset_ball (by linarith))) d
      exact ⟨Cab, hCab0, fun j hj st hst x hx => hCab j hj (st, x) ⟨hst, hx⟩⟩
    choose Cgr _ hCgr using hGR_bd
    obtain ⟨C_GR, _, hCGR⟩ := s35c_exists_nonneg_max Cgr
    have hFN_bd : ∀ ab : Index × Index, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ j ≤ d, ∀ st ∈ K_st,
        ∀ x ∈ Metric.closedBall (0 : Point) (rReal / 2),
          ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × Point => F_N (h4OfRealParamV1 v.1, v.2) ab.1 ab.2) (st, x)‖ ≤ Cab := fun ab => by
      obtain ⟨Cab, hCab0, hCab⟩ := s35c_iteratedFDeriv_bound_R (s35c_realSlice_analytic (hgF_an ab.1 ab.2).2)
        (hKst_comp.prod (isCompact_closedBall 0 (rReal / 2)))
        (Set.prod_mono hRetCov (Metric.closedBall_subset_ball (by linarith))) d
      exact ⟨Cab, hCab0, fun j hj st hst x hx => hCab j hj (st, x) ⟨hst, hx⟩⟩
    choose Cfn _ hCfn using hFN_bd
    obtain ⟨C_FN, _, hCFN⟩ := s35c_exists_nonneg_max Cfn
    let K_fl : Set (Point × Point × ℂ) :=
      Metric.closedBall (0 : Point) (r_N / 2) ×ˢ
        (Metric.closedBall (0 : Point) (K_N / 2) ×ˢ Metric.closedBall (0 : ℂ) (Tm_N / 2))
    have hKfl_comp : IsCompact K_fl :=
      (isCompact_closedBall 0 (r_N / 2)).prod
        ((isCompact_closedBall 0 (K_N / 2)).prod (isCompact_closedBall 0 (Tm_N / 2)))
    have hKfl_sub : K_st ×ˢ K_fl ⊆ (h4OfRealParamV1 ⁻¹' Ω_cov) ×ˢ flowDom r_N K_N Tm_N :=
      Set.prod_mono hRetCov fun u hu =>
        ⟨by have h := mem_closedBall_zero_iff.mp hu.1; linarith,
         by have h := mem_closedBall_zero_iff.mp hu.2.1; linarith,
         by have h := mem_closedBall_zero_iff.mp hu.2.2; linarith⟩
    have hγR_an : AnalyticOnNhd ℝ (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) => γ_N (h4OfRealParamV1 v.1, v.2))
        ((h4OfRealParamV1 ⁻¹' Ω_cov) ×ˢ flowDom r_N K_N Tm_N) := fun z hz => by
      let Lmap : (((Fin k → ℝ) × ℝ) × (Point × Point × ℂ)) →L[ℝ] (H1PassiveParameterV1 k × (Point × Point × ℂ)) :=
        (s35c_ofRealParamCLM k).prodMap (ContinuousLinearMap.id ℝ (Point × Point × ℂ))
      exact ((hγ_an (h4OfRealParamV1 z.1, z.2) hz).restrictScalars).comp_of_eq (Lmap.analyticAt z) rfl
    obtain ⟨C_γ, _, hCγ⟩ := s35c_iteratedFDeriv_bound_R hγR_an (hKst_comp.prod hKfl_comp) hKfl_sub d
    have hP_bd : ∀ ab : Fin 4 × Fin 4, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ j ≤ d, ∀ st ∈ K_st, ∀ u ∈ K_fl,
        ‖iteratedFDeriv ℝ j (fun v : ((Fin k → ℝ) × ℝ) × (Point × Point × ℂ) =>
          P_LT (h4OfRealParamV1 v.1, v.2) ab.1 ab.2) (st, u)‖ ≤ Cab := fun ab => by
      obtain ⟨Cab, hCab0, hCab⟩ := s35c_iteratedFDeriv_bound_R (s35c_realSlice_analytic (hP_an ab.1 ab.2))
        (hKst_comp.prod hKfl_comp) hKfl_sub d
      exact ⟨Cab, hCab0, fun j hj st hst u hu => hCab j hj (st, u) ⟨hst, hu⟩⟩
    choose Cp _ hCp using hP_bd
    obtain ⟨C_P, _, hCP⟩ := s35c_exists_nonneg_max Cp
    let Cd : ℝ := max C_L (max C_E (max C_C (max C_GR (max C_FN (max C_γ C_P)))))
    refine ⟨Cd, le_max_of_le_left hCL0, fun j hj st hst =>
      ⟨(hCL j hj st hst).trans (le_max_left _ _),
       fun e => ⟨fun x hx => ((hCe e j hj st hst).1 x hx).trans ((hCE e).trans (le_max_of_le_right (le_max_left _ _))),
         fun y hy => ((hCe e j hj st hst).2 y hy).trans ((hCE e).trans (le_max_of_le_right (le_max_left _ _)))⟩,
       fun c x hx => (hCc c j hj st hst x hx).trans ((hCC c).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
       fun x hx a b => (hCgr (a, b) j hj st hst x hx).trans ((hCGR (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))),
       fun x hx a b => (hCfn (a, b) j hj st hst x hx).trans ((hCFN (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))),
       fun u hu => ⟨(hCγ j hj (st, u) ⟨hst, hu⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))),
         fun a b => (hCp (a, b) j hj st hst u hu).trans ((hCP (a, b)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))))⟩⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
