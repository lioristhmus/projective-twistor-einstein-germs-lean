module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_sky_graph_contraction_local_inverse_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_fixed_contact_edge_fd_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_leibniz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_f4_moving_input_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def angleCLM : F1PhasePt →L[ℂ] H3ModQ :=
  ContinuousLinearMap.pi (fun i : Fin 2 =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i.succ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord))

private theorem angleCLM_eq (pt : F1PhasePt) : angleCLM pt = h3BaseQ pt := by
  ext i
  fin_cases i <;> rfl

private theorem point_angle_analytic {pt : F1PhasePt} :
    AnalyticAt ℂ h3BaseQ pt := by
  have he : (fun q => angleCLM q) = h3BaseQ := funext angleCLM_eq
  rw [← he]
  exact angleCLM.analyticAt _

private theorem graph_joint_input {x : ℂ × E × F1PhasePt} :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => (y.1, y.2.1, h3BaseQ y.2.2)) x := by
  have htail : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.snd) analyticAt_snd analyticAt_snd
  have hpass : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.1) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd
  exact analyticAt_fst.prod (hpass.prod
    (AnalyticAt.comp (g := h3BaseQ) point_angle_analytic htail))

private theorem angular_analytic {f : ℂ × E × H3ModQ → ℂ} {x}
    (hf : AnalyticAt ℂ f x) (i : Fin 2) : AnalyticAt ℂ (h4ContractionAngularV1 f i) x :=
  analyticAt_directional hf _

private theorem coordinate_analytic {x : ℂ × E × F1PhasePt} (i : Fin 3) :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2.1 i) x ∧
      AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2.2 i) x := by
  have htail : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.snd) analyticAt_snd analyticAt_snd
  let pr : F1Coord →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
  exact ⟨AnalyticAt.comp (g := fun v : F1Coord => pr v) (pr.analyticAt _)
      (AnalyticAt.comp (g := Prod.fst) analyticAt_fst htail),
    AnalyticAt.comp (g := fun v : F1Coord => pr v) (pr.analyticAt _)
      (AnalyticAt.comp (g := Prod.snd) analyticAt_snd htail)⟩

private theorem phase_analytic {f : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × F1PhasePt}
    (h : AnalyticAt ℂ f (x.1, x.2.1, h3BaseQ x.2.2))
    (h0 : AnalyticAt ℂ f (0, x.2.1, h3BaseQ x.2.2)) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
      h4ContractionPhaseV1 f s y.1 y.2.1 y.2.2) x := by
  have hJ := graph_joint_input (x := x)
  have hJ0 : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
      ((0 : ℂ), y.2.1, h3BaseQ y.2.2)) x :=
    analyticAt_const.prod (AnalyticAt.comp (g := Prod.snd) analyticAt_snd hJ)
  let J := fun y : ℂ × E × F1PhasePt => (y.1, y.2.1, h3BaseQ y.2.2)
  let J0 := fun y : ℂ × E × F1PhasePt => ((0 : ℂ), y.2.1, h3BaseQ y.2.2)
  have hf := AnalyticAt.comp (f := J) (g := f) h hJ
  have hf0 := AnalyticAt.comp (f := J0) (g := f) h0 hJ0
  have hg (i : Fin 2) := (AnalyticAt.comp (f := J) (g := h4ContractionAngularV1 f i)
      (angular_analytic h i) hJ).sub
    (AnalyticAt.comp (f := J0) (g := h4ContractionAngularV1 f i) (angular_analytic h0 i) hJ0)
  have hs : AnalyticAt ℂ (fun _ : ℂ × E × F1PhasePt => s) x := analyticAt_const
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (coordinate_analytic 0).1.add (hs.mul (hf.sub hf0))
    · exact (coordinate_analytic 1).1
    · exact (coordinate_analytic 2).1
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (coordinate_analytic 0).2
    · exact (coordinate_analytic 1).2.sub ((hs.mul (coordinate_analytic 0).2).mul (hg 0))
    · exact (coordinate_analytic 2).2.sub ((hs.mul (coordinate_analytic 0).2).mul (hg 1))

private theorem phase_scale (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E)
    (pt : F1PhasePt) (c : ℂ) :
    h4ContractionPhaseV1 f s a μ (pt.1, c • pt.2) =
      ((h4ContractionPhaseV1 f s a μ pt).1, c • (h4ContractionPhaseV1 f s a μ pt).2) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp [h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem graph_axis_line {F : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × H3ModQ}
    (h : AnalyticAt ℂ F x) (i : Fin 2) :
    HasDerivAt (fun t : ℂ => F (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (h4ContractionAngularV1 F i x) 0 := by
  have hline : HasDerivAt (fun t : ℂ => (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (0, 0, Pi.single i 1) 0 := by
    have hd := (hasDerivAt_affine_line x.2.2 (Pi.single i (1 : ℂ))).hasFDerivAt
    have he := (hasFDerivAt_const x.1 (0 : ℂ)).prodMk
      ((hasFDerivAt_const x.2.1 (0 : ℂ)).prodMk hd)
    simpa only [ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using he.hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem phase_fixed_core {f : ℂ × E × H3ModQ → ℂ} {a : ℂ} {μ : E}
    {V : Set H3ModQ} {pt : F1PhasePt} (s : ℂ)
    (hV : IsOpen V) (hq : h3BaseQ pt ∈ V)
    (h : AnalyticAt ℂ f (a, μ, h3BaseQ pt)) (h0 : AnalyticAt ℂ f (0, μ, h3BaseQ pt))
    (hf : ∀ q ∈ V, f (a, μ, q) = f (0, μ, q)) :
    h4ContractionPhaseV1 f s a μ pt = pt := by
  have hd (i : Fin 2) : h4ContractionAngularV1 f i (a, μ, h3BaseQ pt) =
      h4ContractionAngularV1 f i (0, μ, h3BaseQ pt) := by
    have hNear : ∀ᶠ t : ℂ in 𝓝 0, h3BaseQ pt + t • Pi.single i 1 ∈ V := by
      have hc := (hasDerivAt_affine_line (h3BaseQ pt) (Pi.single i 1)).continuousAt
      exact hc.eventually (by simpa using hV.mem_nhds hq)
    exact (graph_axis_line h i).unique
      ((graph_axis_line h0 i).congr_of_eventuallyEq (hNear.mono fun _ ht => hf _ ht))
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [h4ContractionPhaseV1,
    h4ContractionDisplacementV1, hf _ hq, hd]

private def rayShift (c : ℂ) (pt : F1PhasePt) : F1PhasePt := (pt.1, c • pt.2)

private def raySat (W : Set F1PhasePt) : Set F1PhasePt :=
  ⋃ c : {a : ℂ // a ≠ 0}, rayShift c.val ⁻¹' W

private theorem raySat_open {W : Set F1PhasePt} (hW : IsOpen W) : IsOpen (raySat W) := by
  apply isOpen_iUnion
  intro c
  have h : Continuous (rayShift c.val) :=
    continuous_fst.prodMk ((continuous_const (y := c.val)).smul continuous_snd)
  exact hW.preimage h

private theorem raySat_contains {W : Set F1PhasePt} : W ⊆ raySat W := by
  intro pt hpt
  refine mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, ?_⟩
  simpa [rayShift] using hpt

private theorem raySat_conic (W : Set F1PhasePt) : f1IsConic (raySat W) := by
  intro pt hpt b hb
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  refine mem_iUnion.mpr ⟨⟨c.val * b⁻¹, mul_ne_zero c.property (inv_ne_zero hb)⟩, ?_⟩
  change rayShift (c.val * b⁻¹) (pt.1, b • pt.2) ∈ W
  simpa [rayShift, smul_smul, mul_assoc, hb] using hc

private theorem raySat_sub {W U : Set F1PhasePt} (hW : W ⊆ U) (hU : f1IsConic U) :
    raySat W ⊆ U := by
  intro pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hh := hU _ (hW hc) c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hh

omit [NormedSpace ℂ E] in
private theorem phase_shrink
    {D C : Set ℂ} {Ω : Set E} {U W : Set F1PhasePt} {μ₀ : E} {pt₀ : F1PhasePt}
    {F : ℂ → E → F1PhasePt → F1PhasePt}
    (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D) (hΩ : IsOpen Ω) (hμ : μ₀ ∈ Ω)
    (hU : IsOpen U) (hUc : f1IsConic U) (hp : pt₀ ∈ U) (hW : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) (D ×ˢ Ω ×ˢ U))
    (hScale : ∀ a μ pt c, F a μ (rayShift c pt) = rayShift c (F a μ pt))
    (hSeed : ∀ a ∈ C, F a μ₀ pt₀ ∈ W) :
    ∃ Ω' U', IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen U' ∧ f1IsConic U' ∧ pt₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ C, ∀ μ ∈ Ω', Set.MapsTo (F a μ) U' W := by
  let G := (D ×ˢ Ω ×ˢ U) ∩ (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) ⁻¹' W
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hD.prod (hΩ.prod hU)) hW
  have hCG : C ×ˢ ({(μ₀, pt₀)} : Set (E × F1PhasePt)) ⊆ G := by
    rintro ⟨a, μ, pt⟩ ⟨ha, hmp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmp)
    exact ⟨⟨hCD ha, hμ, hp⟩, hSeed a ha⟩
  obtain ⟨Dc, N, _, hN, hDc, hN₀, hProd⟩ :=
    generalized_tube_lemma hC isCompact_singleton hG hCG
  obtain ⟨Ns, W', hNs, hW', hNs₀, hW₀, hNW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := μ₀)) (isCompact_singleton (x := pt₀)) hN
    (by
      rintro ⟨a, pt⟩ ⟨ha, hpt⟩
      have ha' : a = μ₀ := Set.mem_singleton_iff.mp ha
      have hp' : pt = pt₀ := Set.mem_singleton_iff.mp hpt
      subst a
      subst pt
      exact hN₀ (Set.mem_singleton (μ₀, pt₀)))
  refine ⟨Ns ∩ Ω, raySat (W' ∩ U), hNs.inter hΩ, ⟨hNs₀ (by simp), hμ⟩, inter_subset_right,
    raySat_open (hW'.inter hU), raySat_conic _, raySat_contains ⟨hW₀ (by simp), hp⟩,
    raySat_sub inter_subset_right hUc, ?_⟩
  intro a ha μ hm pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hpair : (μ, rayShift c.val pt) ∈ Ns ×ˢ W' :=
    ⟨hm.1, (show rayShift c.val pt ∈ W' ∩ U from hc).1⟩
  have hmapped : (a, μ, rayShift c.val pt) ∈ G :=
    hProd (show (a, μ, rayShift c.val pt) ∈ Dc ×ˢ N from ⟨hDc ha, hNW hpair⟩)
  have hout : F a μ (rayShift c.val pt) ∈ W := hmapped.2
  rw [hScale] at hout
  have hw := hWc _ hout c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hw

end Graph

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private theorem base_q_continuous : Continuous h3BaseQ := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 1).comp continuous_fst
  · exact (continuous_apply 2).comp continuous_fst

private theorem compose_local {U V W : Set F1PhasePt} {Φ Ψ Θ : F1PhasePt → F1PhasePt}
    {g h : F1ZSym → F1ZSym} (hMap : MapsTo Ψ W V) (hPhase : EqOn (Φ ∘ Ψ) Θ W)
    (h1 : f1IsLocalOpMap U V g (fun f q => f (Φ q)))
    (h2 : f1IsLocalOpMap V W h (fun f q => f (Ψ q))) :
    f1IsLocalOpMap U W (fun P => h (g P)) (fun f q => f (Θ q)) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Ψ q) (hMap hq)).trans (congrArg _ (hPhase hq)))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private def phaseWindow (D : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ contactProjection ⁻¹' D

private theorem continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private theorem continuous_p9_h2 : Continuous p9ToH2Pt :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun k => by fin_cases k <;> exact continuous_apply _).prodMk
      (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _))

private theorem projection_continuous {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ContinuousAt contactProjection q := by
  have hy (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.1 k) q :=
    ((continuous_apply k).comp continuous_fst).continuousAt
  have hp (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.2 k) q :=
    ((continuous_apply k).comp continuous_snd).continuousAt
  have h : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hq
    · exact (hp 2).div (hp 0) hq
    · exact hy 2
  exact continuous_p9_h2.continuousAt.comp h

private theorem phase_window_spec {D : Set H2ContactPt} (hD : IsOpen D) :
    IsOpen (phaseWindow D) ∧ f1IsConic (phaseWindow D) ∧ phaseWindow D ⊆ f1ConicSector := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn contactProjection f1ConicSector := fun _ hq =>
    (projection_continuous hq).continuousWithinAt
  exact ⟨hπ.isOpen_inter_preimage hs hD, by
      intro q hq c hc
      refine ⟨mul_ne_zero hc hq.1,?_⟩
      have he : f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
        funext k
        fin_cases k <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
      change p9ToH2Pt (f1PhaseToContact (q.1,c • q.2)) ∈ D
      rw [he]
      exact hq.2, fun _ hq => hq.1⟩

private theorem lift_continuous {A : Set H2ContactPt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A) (hJ : ContinuousOn J A) (hd : ContinuousOn d A)
    (hn : ∀ y ∈ A, d y ≠ 0) :
    ContinuousOn (h4CentralContactLiftV1 J d) (phaseWindow A) := by
  intro p hp
  have hJn : ContinuousAt J (contactProjection p) :=
    (hJ _ hp.2).continuousAt (hA.mem_nhds hp.2)
  have hdn : ContinuousAt d (contactProjection p) :=
    (hd _ hp.2).continuousAt (hA.mem_nhds hp.2)
  have h := (continuous_h2_p9.continuousAt.comp (hJn.comp (projection_continuous hp.1)))
  have ht : ContinuousAt (fun w : F1PhasePt => ((d (contactProjection w))⁻¹ * w.2 0)) p :=
    ((hdn.comp (projection_continuous hp.1)).inv₀ (hn _ hp.2)).mul
      (((continuous_apply 0).comp continuous_snd).continuousAt)
  have hy (k : Fin 5) : ContinuousAt (fun w : F1PhasePt => h2ToP9Pt (J (contactProjection w)) k) p :=
    ((continuous_apply k).continuousAt.comp h)
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · exact continuousAt_pi.mpr fun k => by
      fin_cases k
      · exact ht
      · exact ht.mul (hy 2)
      · exact ht.mul (hy 3)

private theorem reference_coordinates (q : H3ModQ) (t : ℂ) :
    h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
  funext k
  fin_cases k <;> rfl

private theorem reference_reconstruct {p : F1PhasePt} (hp : p ∈ h3Lambda0Set) :
    h4ReferenceSkyPhaseV1 (h3BaseQ p) (p.2 0) = p := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k
    · exact hp.1.symm
    · rfl
    · rfl
  · fin_cases k
    · rfl
    · change p.2 0 * 0 = p.2 1
      rw [mul_zero,hp.2.1]
    · change p.2 0 * 0 = p.2 2
      rw [mul_zero,hp.2.2.1]

private theorem graph_skew (hH3 : T_h_3_complete_point_objects_v1)
    {F : ℂ × MPt × H3ModQ → ℂ} {a : ℂ} {μ : MPt}
    {V : Set H3ModQ} {U : Set F1PhasePt}
    (hV : IsOpen V) (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    (hF : ∀ q ∈ V, AnalyticAt ℂ F (a,μ,q)) (hQ : ∀ z ∈ U, h3BaseQ z ∈ V) :
    let B := h3FlattenGen (fun q => -h4ContractionSpeedV1 F (a,μ,q))
    f1ZIsAnalytic 1 U B ∧ f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B) := by
  let f := fun q : H3ModQ => F (a,μ,q)
  let g := fun q : H3ModQ => -h4ContractionSpeedV1 F (a,μ,q)
  let fill := fun q : H3ModQ => (a,μ,q)
  have hfill (q : H3ModQ) : AnalyticAt ℂ fill q :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hf : AnalyticOnNhd ℂ f V := fun q hq =>
    AnalyticAt.comp (f := fill) (g := F) (hF q hq) (hfill q)
  have hg : AnalyticOnNhd ℂ g V := fun q hq =>
    AnalyticAt.comp (f := fill) (g := fun z => -h4ContractionSpeedV1 F z)
      ((analyticAt_directional (hF q hq) (1,0,0)).neg) (hfill q)
  have h := hH3.2.2.2.2.2.2.1.1 V f g U hV hU hUc hUs hf hg hQ
  exact ⟨h.2.2.1,h.2.2.2.1⟩

private theorem skew_sub (hH3 : T_h_3_complete_point_objects_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    {B C : F1ZSym} (hB : f1ZIsAnalytic 1 U B) (hC : f1ZIsAnalytic 1 U C)
    (hBs : f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B))
    (hCs : f1ZEqOn U (f1ZAdjoint 1 C) (f1ZSmul (-1) C)) :
    f1ZIsAnalytic 1 U (f1ZSub B C) ∧
      f1ZEqOn U (f1ZAdjoint 1 (f1ZSub B C)) (f1ZSmul (-1) (f1ZSub B C)) := by
  have hid : f1IsLocalOpMap U U id id :=
    ⟨fun _ _ h => h,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun _ _ h => ⟨h,fun _ _ => rfl⟩,fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have hz := hH3.2.2.2.2.2.2.1.1 univ (fun _ => 0) (fun _ => 0) U isOpen_univ
    hU hUc hUs analyticOnNhd_const analyticOnNhd_const (fun _ _ => mem_univ _)
  have hz0 : h3FlattenGen (fun _ => 0) = f1ZZero := by
    funext d y t
    simp [h3FlattenGen,f1OfDrop,f1DropQ0,f1ZZero]
  have ha := hz.2.2.1
  have hs := hz.2.2.2.1
  rw [hz0] at ha hs
  have h := hH3.2.2.2.2.2.2.1.2 U id id id id id id B C f1ZZero hU hUc hUs
    hid hid hid (fun _ _ h => h) (fun _ _ h => h) hB hBs hC hCs ha hs
  have hEq : h3FlattenedGen id (h3FlattenedComp id id id) B C f1ZZero = f1ZSub B C := by
    funext d y t
    simp [h3FlattenedGen,h3FlattenedComp,f1ZSub,f1ZAdd,f1ZZero]
  exact hEq ▸ ⟨h.1,h.2.1⟩

private theorem skew_image {U W : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (hm : f1IsLocalOpMap U W φ F)
    {B : F1ZSym} (hB : f1ZIsAnalytic 1 U B)
    (hS : f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B)) :
    f1ZEqOn W (f1ZAdjoint 1 (φ B)) (f1ZSmul (-1) (φ B)) := by
  intro d p hp
  rw [← hm.2.2.2.2.2.2 1 B hB d p hp,hm.1 _ _ hS d p hp,hm.2.2.2.1 (-1) B d p hp]

private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem restrict_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T Big X Y : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S)
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYT : Y ⊆ T)
    (hMap : ∀ a ∈ D, ∀ μ ∈ Ω, MapsTo (Φ a μ) Y X) :
    f4IsClassicalTubeFlow D Ω X Y Big H Φ Ψ := by
  rcases hFlow with ⟨hD,hΩ,_,_,_,_,hBig,hBigc,hTB,hH,hHom,hΦ,hΨ,hInv,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  exact ⟨hD,hΩ,hX,hXc,hY,hYc,hBig,hBigc,hYT.trans hTB,hH,hHom,hΦ,
    hΨ.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hXS)),
    fun a ha μ hμ q hq => ⟨hMap a ha μ hμ hq,(hInv a ha μ hμ q (hYT hq)).2⟩,
    fun a ha μ hμ q hq => hRight a ha μ hμ q (hXS hq),hΦ0,
    fun μ hμ q hq => hΨ0 μ hμ q (hXS hq),hΦc,
    fun a ha μ hμ q hq => hΨc a ha μ hμ q (hXS hq),hODE⟩

private theorem map_sub {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E) (P Q : F1ZSym) :
    f1ZEqOn W (T (f1ZSub P Q)) (f1ZSub (T P) (T Q)) := by
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p
    simp [f1ZSub,f1ZAdd,f1ZSmul,sub_eq_add_neg]
  intro d q hq
  rw [he,h.2.2.1 P _ d q hq]
  simp only [f1ZSub,f1ZAdd,h.2.2.2.1 (-1) Q d q hq,f1ZSmul,neg_one_mul,sub_eq_add_neg]

private theorem map_comm {U W : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T E)
    {m n : ℤ} {P Q : F1ZSym} (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn W (T (f1ZComm m n P Q)) (f1ZComm m n (T P) (T Q)) := by
  intro d q hq
  unfold f1ZComm
  rw [map_sub h _ _ d q hq]
  simp only [f1ZSub,h.2.2.2.2.2.1 m n P Q hP hQ d q hq,h.2.2.2.2.2.1 n m Q P hQ hP d q hq]

private theorem comm_sub_left (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m n : ℤ} {P Q T : F1ZSym}
    (hP : f1ZIsAnalytic m W P) (hQ : f1ZIsAnalytic m W Q) :
    f1ZEqOn W (f1ZComm m n (f1ZSub P Q) T)
      (f1ZSub (f1ZComm m n P T) (f1ZComm m n Q T)) := by
  rcases hF1 with ⟨_,_,_,_,_,_,_,_,_,_,hAna,hAlg⟩
  rcases hAlg with ⟨_,_,_,_,_,hPlusL,hPlusR,hMultL,hMultR,_⟩
  have hQ' := hAna.2.2.2.2.1 W m (-1) Q hQ
  have he : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p
    simp [f1ZSub,f1ZAdd,f1ZSmul,sub_eq_add_neg]
  have hL := hPlusL m n W hP.2.1 P _ T (fun r => (hP.2.2.2.1 r).1) fun r => (hQ'.2.2.2.1 r).1
  have hR := hPlusR n m W hP.2.1 T P _ (fun r => (hP.2.2.2.1 r).1) fun r => (hQ'.2.2.2.1 r).1
  have hL₁ := hMultL m n W hP.2.1 (-1) Q T fun r => (hQ.2.2.2.1 r).1
  have hR₁ := hMultR n m W hP.2.1 (-1) T Q fun r => (hQ.2.2.2.1 r).1
  intro d q hq
  simp only [he,f1ZComm,f1ZSub,hL d q hq,hR d q hq,f1ZAdd,hL₁ d q hq,hR₁ d q hq,f1ZSmul]
  ring

private theorem analytic_coefficient {A : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m A U P) {a : ℂ} (ha : a ∈ A) {q : F1PhasePt} (hq : q ∈ U)
    (d : ℤ) : AnalyticAt ℂ (fun t : ℂ => P t d q.1 q.2) a := by
  by_cases hd : d ≤ m
  · let r : ℕ := (m-d).toNat
    have he : m - (r : ℤ) = d := by dsimp [r]; omega
    have h := (hP.1.2.2.2.2 r).1 (a,q) ⟨ha,hq⟩
    rw [he] at h
    exact AnalyticAt.comp (f := fun t : ℂ => (t,q)) h (analyticAt_id.prod analyticAt_const)
  · have h : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 a] (fun t : ℂ => P t d q.1 q.2) :=
      Filter.eventually_of_mem (hP.1.1.mem_nhds ha) fun t ht =>
        (hP.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq).symm
    exact analyticAt_const.congr h

private theorem s6JointDeriv_analyticOnNhd {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1)
      (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) := by
    intro x hx
    have hι : HasDerivAt (fun τ : ℂ => (τ, x.2)) (1, 0) x.1 :=
      ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)).hasDerivAt
    exact ((hF x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hι).deriv
  have hAna : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s6Family_deriv {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D U P) :
    f4FamilyIsAnalytic m D U (fun a d y p => deriv (fun τ => P τ d y p) a) := by
  have hD := hP.1.1; have hU := hP.1.2.1; have hUc := hP.1.2.2.1
  refine ⟨⟨hD, hU, hUc, fun a ha d hd q hq => ?_, fun r => ⟨?_, fun a ha q hq c hc => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · dsimp only
    have hev : (fun τ => P τ d q.1 q.2) =ᶠ[𝓝 a] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => hP.1.2.2.2.1 τ hτ d hd q hq
    rw [hev.deriv_eq]; simp
  · exact s6JointDeriv_analyticOnNhd hD hU (hP.1.2.2.2.2 r).1
  · dsimp only [f1ZPiece]
    have hev : (fun τ => P τ (m - (r : ℤ)) q.1 (c • q.2)) =ᶠ[𝓝 a]
        fun τ => c ^ (m - (r : ℤ)) * P τ (m - (r : ℤ)) q.1 q.2 :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => (hP.1.2.2.2.2 r).2 τ hτ q hq c hc
    have hdiff : DifferentiableAt ℂ (fun τ => P τ (m - (r : ℤ)) q.1 q.2) a :=
      (((hP.1.2.2.2.2 r).1 (a, q) ⟨ha, hq⟩).comp (f := fun τ : ℂ => (τ, q))
        (analyticAt_id.prod analyticAt_const)).differentiableAt
    rw [hev.deriv_eq, (hdiff.hasDerivAt.const_mul (c ^ (m - (r : ℤ)))).deriv]
  · by_cases hSne : S.Nonempty
    · have hdis : ∀ s ∈ S, ∃ ρ > 0, Metric.closedBall s ρ ⊆ D := fun s hs => by
        obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.mp hD s (hSsub hs)
        exact ⟨r0 / 2, half_pos hr0, fun z hz =>
          hb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))⟩
      choose r_of hr_pos hr_sub using hdis
      have hcov : S ⊆ ⋃ s : S, Metric.ball s.1 (r_of s.1 s.2 / 2) := fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos s hs))⟩
      obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun s : S => Metric.ball s.1 (r_of s.1 s.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have htne : t.Nonempty := by
        obtain ⟨s0, hs0⟩ := hSne
        have hmem := htcov hs0; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, _⟩; exact ⟨s1, hs1t⟩
      let ρ : ℝ := (t.image fun s : S => r_of s.1 s.2 / 2).min' (htne.image _)
      have hρ_pos : 0 < ρ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (t.image fun s : S => r_of s.1 s.2 / 2) (htne.image _)) with ⟨s1, _, hs1⟩
        dsimp only [ρ]; rw [← hs1]; exact half_pos (hr_pos s1.1 s1.2)
      set S_th : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (S ×ˢ Metric.closedBall (0 : ℂ) ρ)
      have hSth_comp : IsCompact S_th := (hS.prod (isCompact_closedBall 0 ρ)).image continuous_add
      have hSth_sub : S_th ⊆ D := by
        rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨s1, hs1t, hs_ball⟩
        have hρ_le : ρ ≤ r_of s1.1 s1.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s1, hs1t, rfl⟩)
        have h1 : dist (s + u) s ≤ ρ := by simpa [dist_eq_norm, add_sub_cancel_left] using Metric.mem_closedBall.mp hu
        have h2 : dist s s1.1 < r_of s1.1 s1.2 / 2 := Metric.mem_ball.mp hs_ball
        exact hr_sub s1.1 s1.2 (Metric.mem_closedBall.mpr (by linarith [dist_triangle (s + u) s s1.1]))
      obtain ⟨M, A, hG⟩ := hP.2 S_th K hSth_comp hSth_sub hK hKsub
      refine ⟨M / ρ, A, div_nonneg hG.1 hρ_pos.le, hG.2.1, fun s hs =>
        ⟨div_nonneg hG.1 hρ_pos.le, hG.2.1, fun r q hq => ?_⟩⟩
      let f : ℂ → ℂ := fun τ => P τ (m - (r : ℤ)) q.1 q.2
      have hcb_Sth : Metric.closedBall s ρ ⊆ S_th := fun z hz =>
        ⟨(s, z - s), ⟨hs, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz⟩, by ring⟩
      have hdiff : DiffContOnCl ℂ f (Metric.ball s ρ) := by
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have hzD : z ∈ D := hSth_sub (hcb_Sth (Metric.ball_subset_closedBall hz))
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
        · rw [closure_ball s hρ_pos.ne'] at hz
          have hzD : z ∈ D := hSth_sub (hcb_Sth hz)
          exact (((hP.1.2.2.2.2 r).1 (z, q) ⟨hzD, hKsub hq⟩).comp (f := fun τ : ℂ => (τ, q))
            (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt
      have hnorm := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hρ_pos hdiff
        (C := M * A ^ r * (r.factorial : ℝ)) fun z hz =>
          (hG.2.2 z (hcb_Sth (Metric.sphere_subset_closedBall hz))).2.2 r q hq
      change ‖deriv f s‖ ≤ (M / ρ) * A ^ r * (r.factorial : ℝ)
      rw [← iteratedDeriv_one]
      calc ‖iteratedDeriv 1 f s‖
          ≤ (1 : ℕ).factorial * (M * A ^ r * (r.factorial : ℝ)) / ρ ^ 1 := hnorm
        _ = (M / ρ) * A ^ r * (r.factorial : ℝ) := by simp [div_eq_mul_inv]; ring
    · refine ⟨0, 1, le_rfl, one_pos, fun s hs => absurd ⟨s, hs⟩ hSne⟩

private theorem s6Family_of_local_cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    (hLoc : ∀ x0 ∈ Ω, ∃ V : Set E, IsOpen V ∧ x0 ∈ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F) :
    f4FamilyIsAnalytic m Ω U F := by
  refine ⟨⟨hΩ, hU, hUc, fun x hx => ?_, fun r => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact hFV.1.2.2.2.1 x hxV
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x.1 hx.1
    exact (hFV.1.2.2.2.2 r).1 x ⟨hxV, hx.2⟩
  · obtain ⟨V, _, hxV, _, hFV⟩ := hLoc x hx
    exact (hFV.1.2.2.2.2 r).2 x hxV
  · classical
    have hdis : ∀ x ∈ S, ∃ r > 0, ∃ V : Set E,
        IsOpen V ∧ Metric.closedBall x r ⊆ V ∧ V ⊆ Ω ∧ f4FamilyIsAnalytic m V U F := by
      intro x hx
      obtain ⟨V, hV, hxV, hVΩ, hFV⟩ := hLoc x (hSsub hx)
      obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hV x hxV
      exact ⟨r0 / 2, half_pos hr0, V, hV,
        fun y hy => hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr0))),
        hVΩ, hFV⟩
    choose r_of hr_pos V_of _ hcb_sub _ hFV_of using hdis
    have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (r_of x.1 x.2) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
    obtain ⟨t, htcov⟩ := hS.elim_finite_subcover (fun x : S => Metric.ball x.1 (r_of x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hPiece : ∀ x : S, ∃ M A : ℝ,
        f1DropHasUniformGevrey (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K (fun μ => f1ToDrop m (F μ)) M A :=
      fun x => (hFV_of x.1 x.2).2 (S ∩ Metric.closedBall x.1 (r_of x.1 x.2)) K
        (hS.inter_right Metric.isClosed_closedBall)
        (fun y hy => hcb_sub x.1 x.2 hy.2) hK hKsub
    choose M_of A_of hG_of using hPiece
    set M : ℝ := ∑ x ∈ t, M_of x
    set A : ℝ := 1 + ∑ x ∈ t, A_of x
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ => (hG_of x).1
    have hA_pos : 0 < A := by
      have hsum_nn : 0 ≤ ∑ x ∈ t, A_of x := Finset.sum_nonneg fun x _ => (hG_of x).2.1.le
      linarith
    refine ⟨M, A, hM_nn, hA_pos, fun s hs => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
    have hmem := htcov hs; simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨x, hxt, hs_ball⟩
    have hs_cb : s ∈ S ∩ Metric.closedBall x.1 (r_of x.1 x.2) := ⟨hs, Metric.ball_subset_closedBall hs_ball⟩
    have hMx : M_of x ≤ M := Finset.single_le_sum (fun y _ => (hG_of y).1) hxt
    have hAx : A_of x ≤ A := by
      have h2 : A_of x ≤ ∑ y ∈ t, A_of y := Finset.single_le_sum (fun y _ => (hG_of y).2.1.le) hxt
      linarith
    have hb := ((hG_of x).2.2 s hs_cb).2.2 r q hq
    have hApow : (A_of x) ^ r ≤ A ^ r := pow_le_pow_left₀ (hG_of x).2.1.le hAx r
    calc ‖f1ToDrop m (F s) r q.1 q.2‖
        ≤ M_of x * (A_of x) ^ r * (r.factorial : ℝ) := hb
      _ ≤ M * A ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMx hApow (pow_nonneg (hG_of x).2.1.le r) hM_nn) (by positivity)

private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem fixed_edge_hasDerivAt (hF6 : T_f_6_tube_transport_v1)
    {D_src D_tgt : Set F1PhasePt} {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hMap : f1IsLocalOpMap D_src D_tgt φ0 E0)
    (hFamily : ∀ (A : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym),
      f4FamilyIsAnalytic m A D_src P → f4FamilyIsAnalytic m A D_tgt (fun a => φ0 (P a)))
    {D : Set ℂ} {m : ℤ} {P P' : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m D D_src P) (hP' : f4FamilyIsAnalytic m D D_src P')
    (hd : ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_src, HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
      HasDerivAt (fun τ => φ0 (P τ) d q.1 q.2) (φ0 (P' a) d q.1 q.2) a := by
  intro a0 ha0 d hdq q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hP.1.1 a0 ha0
  have hP_b := s6Family_restrict hP Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  have hP'_b := s6Family_restrict hP' Metric.isOpen_ball hball hP.1.2.1 hP.1.2.2.1 Set.Subset.rfl
  obtain ⟨hG_fam, hG_eq⟩ := (hF6.2.2.2.2.2.1) a0 r D_src m P P' hr hP_b hP'_b (fun a ha => hd a (hball ha))
  set G : ℂ → F1ZSym := fun a d y p =>
    if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
  have hφG_fam : f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) D_tgt (fun a => φ0 (G a)) :=
    hFamily (Metric.ball a0 (r / 2)) m G hG_fam
  set k := (m - d).toNat
  have hdk : d = m - (k : ℤ) := by omega
  have hcont : ContinuousAt (fun a : ℂ => φ0 (G a) d q.1 q.2) a0 := by
    rw [hdk]
    exact ((hφG_fam.1.2.2.2.2 k).1 (a0, q) ⟨Metric.mem_ball_self (half_pos hr), hq⟩).comp
      (f := fun a : ℂ => (a, q)) (analyticAt_id.prod analyticAt_const) |>.continuousAt
  have hGa0 : G a0 = P' a0 := by ext e y p; simp [G]
  have hlim : Filter.Tendsto (fun a : ℂ => (a - a0)⁻¹ * (φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have h1 : Filter.Tendsto (fun a : ℂ => φ0 (G a) d q.1 q.2) (𝓝[≠] a0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
      rw [← hGa0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))),
      self_mem_nhdsWithin] with a ha hne
    have hlin : φ0 (P a) d q.1 q.2 - φ0 (P a0) d q.1 q.2 = (a - a0) * φ0 (G a) d q.1 q.2 := by
      have hSub : f1ZEqOn D_src (f1ZAdd (P a) (f1ZSmul (-1) (P a0))) (f1ZSmul (a - a0) (G a)) := fun e z hz => by
        have h0 := hG_eq a ha e z hz
        unfold f1ZSub f1ZSmul at h0; unfold f1ZAdd f1ZSmul; linear_combination h0
      have hφ1 := hMap.1 _ _ hSub d q hq
      rw [hMap.2.2.1 (P a) (f1ZSmul (-1) (P a0)) d q hq] at hφ1
      dsimp only [f1ZAdd] at hφ1
      rw [hMap.2.2.2.1 (-1) (P a0) d q hq,
          hMap.2.2.2.1 (a - a0) (G a) d q hq] at hφ1
      unfold f1ZSmul at hφ1; linear_combination hφ1
    rw [hlin, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomp : Filter.Tendsto (fun t : ℂ => t⁻¹ * (φ0 (P (a0 + t)) d q.1 q.2 - φ0 (P a0) d q.1 q.2))
      (𝓝[≠] 0) (𝓝 (φ0 (P' a0) d q.1 q.2)) := by
    have hmap_t : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_⟩
      · have hc : ContinuousAt (fun t : ℂ => a0 + t) 0 := continuousAt_const.add continuousAt_id
        have ht0 : Filter.Tendsto (fun t : ℂ => a0 + t) (𝓝 (0 : ℂ)) (𝓝 a0) := by simpa using hc.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      · intro heq; exact ht (by simpa using heq)
    exact (hlim.comp hmap_t).congr fun t => by simp [Function.comp, add_sub_cancel_left]
  simpa [smul_eq_mul] using hcomp

/-- Compose the derivative of the fixed edge with the moving-input rule of the same
forward transport. The reverse endpoint derivative is used on its actual source. -/
private theorem compose_fixed_edge_derivative
    (hF1 : T_f_1_local_model_v1) (hF6 : T_f_6_tube_transport_v1)
    {A : Set ℂ} {Y X_j X_i W : Set F1PhasePt}
    {Eφ : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {L K : ℂ → F1ZSym → F1ZSym} {φ : F1ZSym → F1ZSym}
    {Bi Bj : ℂ → F1ZSym} {Gi Gj : ℂ → F1PhasePt → F1PhasePt}
    (hL : ∀ a ∈ A, f1IsLocalOpMap X_i W (L a) (fun f q => f (Gi a q)))
    (hK : ∀ a ∈ A, f1IsLocalOpMap Y X_j (K a) (fun f q => f (Gj a q)))
    (hφ : f1IsLocalOpMap X_j X_i φ Eφ)
    (hφFam : ∀ (D : Set ℂ) (m : ℤ) (F : ℂ → F1ZSym), f4FamilyIsAnalytic m D X_j F →
      f4FamilyIsAnalytic m D X_i (fun a => φ (F a)))
    (hBi : ∀ a ∈ A, f1ZIsAnalytic 1 W (Bi a))
    (hBj : ∀ a ∈ A, f1ZIsAnalytic 1 Y (Bj a))
    (hLeibniz : ∀ m F, f4FamilyIsAnalytic m A X_i F →
      f4FamilyIsAnalytic m A W (fun a => L a (F a)) ∧
      ∀ a ∈ A, ∀ q ∈ W, ∀ d : ℤ,
        HasDerivAt (fun s => L s (F s) d q.1 q.2)
          (f1ZComm 1 m (Bi a) (L a (F a)) d q.1 q.2 +
           L a (fun e y p => deriv (fun s => F s e y p) a) d q.1 q.2) a)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m Y P)
    (hKFam : f4FamilyIsAnalytic m A X_j (fun a => K a P))
    (hKDer : ∀ a ∈ A, ∀ q ∈ X_j, ∀ d : ℤ,
      HasDerivAt (fun s => K s P d q.1 q.2)
        (-(K a (f1ZComm 1 m (Bj a) P) d q.1 q.2)) a) :
    let ψ := fun a P => L a (φ (K a P))
    f4FamilyIsAnalytic m A W (fun a => ψ a P) ∧
    ∀ a ∈ A, ∀ q ∈ W, ∀ d : ℤ,
      HasDerivAt (fun s => ψ s P d q.1 q.2)
        (f1ZComm 1 m (f1ZSub (Bi a) (ψ a (Bj a))) (ψ a P) d q.1 q.2) a := by
  let R := fun a => K a P
  let Rp := fun a d y p => deriv (fun s => R s d y p) a
  let F := fun a => φ (R a)
  let Fp := fun a => φ (Rp a)
  let Cj := fun a => f1ZComm 1 m (Bj a) P
  let ψ := fun a P => L a (φ (K a P))
  have hRF : f4FamilyIsAnalytic m A X_j R := hKFam
  have hRp : f4FamilyIsAnalytic m A X_j Rp := s6Family_deriv hRF
  have hFam : f4FamilyIsAnalytic m A X_i F := hφFam A m R hRF
  have hFamD : f4FamilyIsAnalytic m A X_i Fp := hφFam A m Rp hRp
  have hDiff (a : ℂ) (ha : a ∈ A) (q : F1PhasePt) (hq : q ∈ X_i) (d : ℤ) :
      HasDerivAt (fun s => F s d q.1 q.2) (Fp a d q.1 q.2) a := by
    by_cases hd : d ≤ m
    · exact fixed_edge_hasDerivAt hF6 hφ hφFam hRF hRp
        (fun t ht e _ z hz => (analytic_coefficient hRF ht hz e).differentiableAt.hasDerivAt)
        a ha d hd q hq
    · rw [hFamD.1.2.2.2.1 a ha d (lt_of_not_ge hd) q hq]
      exact (hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hFam.1.1.mem_nhds ha) fun t ht =>
          hFam.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq)
  obtain ⟨hPsiFam,hPsiDer⟩ := hLeibniz m F hFam
  refine ⟨hPsiFam,?_⟩
  intro a ha q hq d
  have hKp : f1ZEqOn X_j (Rp a) (f1ZSmul (-1) (K a (Cj a))) := by
    intro e z hz
    simpa only [Rp,R,Cj,f1ZSmul,neg_one_mul] using (hKDer a ha z hz e).deriv
  have hFpEq : f1ZEqOn X_i (Fp a) (f1ZSmul (-1) (φ (K a (Cj a)))) := by
    have hh := hφ.1 _ _ hKp
    exact fun e z hz => (hh e z hz).trans (hφ.2.2.2.1 (-1) (K a (Cj a)) e z hz)
  have hDerEq : f1ZEqOn W (L a (fun e y p => deriv (fun s => F s e y p) a))
      (f1ZSmul (-1) (ψ a (Cj a))) := by
    have h₁ : f1ZEqOn X_i (fun e y p => deriv (fun s => F s e y p) a) (Fp a) :=
      fun e z hz => (hDiff a ha z hz e).deriv
    have hBoth : f1ZEqOn X_i (fun e y p => deriv (fun s => F s e y p) a)
        (f1ZSmul (-1) (φ (K a (Cj a)))) :=
      fun e z hz => (h₁ e z hz).trans (hFpEq e z hz)
    have h₂ := (hL a ha).1 _ _ hBoth
    exact fun e z hz => (h₂ e z hz).trans ((hL a ha).2.2.2.1 (-1) _ e z hz)
  have hK_B := ((hK a ha).2.2.2.2.1 1 (Bj a) (hBj a ha)).1
  have hK_P := ((hK a ha).2.2.2.2.1 m P hP).1
  have hφ_B := (hφ.2.2.2.2.1 1 _ hK_B).1
  have hφ_P := (hφ.2.2.2.2.1 m _ hK_P).1
  have hψ_B := ((hL a ha).2.2.2.2.1 1 _ hφ_B).1
  have hEqK := map_comm (hK a ha) (hBj a ha) hP
  have hφTerm := hφ.1 _ _ hEqK
  have hEqΦ := map_comm hφ hK_B hK_P
  have hLTerm := (hL a ha).1 _ _ (fun e z hz => (hφTerm e z hz).trans (hEqΦ e z hz))
  have hEqL := map_comm (hL a ha) hφ_B hφ_P
  have hEqΨ : f1ZEqOn W (ψ a (Cj a)) (f1ZComm 1 m (ψ a (Bj a)) (ψ a P)) :=
    fun e z hz => (hLTerm e z hz).trans (hEqL e z hz)
  have h := hPsiDer a ha q hq d
  rw [hDerEq d q hq] at h
  simp only [f1ZSmul,neg_one_mul,hEqΨ d q hq,← sub_eq_add_neg] at h
  rw [comm_sub_left hF1 (T := ψ a P) (n := m) (hBi a ha) hψ_B d q hq]
  exact h

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext k; fin_cases k <;> rfl)

private theorem p9_contact_contact_inverse (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma contact_linear_equiv :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := p9_contact_contact_inverse
      right_inv := contact_contact_inverse
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv,fun _ => rfl,fun _ => rfl⟩

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_contact_analytic (hOsgood : T_holo_osgood)
    {ι : Type} {O : IndependentOperatorTuple ι} (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (i j : ι) :
    AnalyticOnNhd ℂ (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y)))
      (h2ToP9Pt ⁻¹' O.OY i j) := by
  have h (k : Fin 5) : AnalyticOnNhd ℂ (fun x => O.phiY i j x k) (O.OY i j) := by
    let proj : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have hd : DifferentiableOn ℂ proj univ := proj.differentiable.differentiableOn
    exact hOsgood P9Pt _ _ (hAt.2.1 i j).1
      (hd.comp (hAt.2.2.2.1 i j) (fun _ _ => mem_univ _))
  have hPhi : AnalyticOnNhd ℂ (O.phiY i j) (O.OY i j) := by
    intro x hx
    have he : O.phiY i j = fun y =>
        ![O.phiY i j y 0,O.phiY i j y 1,O.phiY i j y 2,O.phiY i j y 3,O.phiY i j y 4] := by
      funext y k
      fin_cases k <;> rfl
    rw [he]
    exact h4s_analyticAt_fin5 (h 0 x hx) (h 1 x hx) (h 2 x hx) (h 3 x hx) (h 4 x hx)
  obtain ⟨L,hL,hL'⟩ := contact_linear_equiv
  have he₁ : (L : P9Pt → H2ContactPt) = p9ToH2Pt := funext hL
  have he₂ : (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt := funext hL'
  rw [← he₁,← he₂]
  intro y hy
  exact ((L : P9Pt →L[ℂ] H2ContactPt).analyticAt _).comp
    ((hPhi _ hy).comp ((L.symm : H2ContactPt →L[ℂ] P9Pt).analyticAt y))

private theorem fixed_central_family
    (hFamily : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1) (hOsgood : T_holo_osgood)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} (hO : IsH3PointAlgebroidV4 Lam O)
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (hi : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i)
    (hj : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j)
    (C : Set H2ContactPt) (U V : Set F1PhasePt) (φ : F1ZSym → F1ZSym) :
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    let Φ := h4CentralContactLiftV1 g' c'
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    IsOpen C → 0 ∈ C → C ⊆ G.CNew → MapsTo (h2ToP9Pt ∘ G.J) C (O.OY i j) →
    MapsTo (g ∘ G.J) C K.COld → g' 0 = 0 → AnalyticOnNhd ℂ g' C → AnalyticOnNhd ℂ c' C →
    (∀ y ∈ C, c' y ≠ 0 ∧ ∀ v, h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v) →
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V →
    p₀ ∈ U → Φ p₀ ∈ V → f1IsSheafLocalOpMap V U φ Φ →
    ∃ (V' U' : Set F1PhasePt),
      IsOpen V' ∧ f1IsConic V' ∧ IsOpen U' ∧ f1IsConic U' ∧ V' ⊆ V ∧ U' ⊆ U ∧
      Φ p₀ ∈ V' ∧ p₀ ∈ U' ∧
      ∀ (Xj Xi : Set F1PhasePt), IsOpen Xj → f1IsConic Xj → Xj ⊆ V' →
        IsOpen Xi → f1IsConic Xi → Xi ⊆ U' → MapsTo Φ Xi Xj →
        ∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
          f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun x => φ (P x)) := by
  intro g g' c' Φ p₀ hC hC0 hCG hOij hgJ h0 hg'a hc'a hlaw hU hUc hV hVc hp hΦp hOp
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
  let gInv' := G.JInv ∘ gInv ∘ K.J
  have hOldInv (s t : ι) (y : H2ContactPt) (hy : h2ToP9Pt y ∈ O.OY s t) :
      p9ToH2Pt (O.phiY t s (h2ToP9Pt (p9ToH2Pt (O.phiY s t (h2ToP9Pt y))))) = y := by
    rw [p9_contact_contact_inverse,hAt.2.2.2.2.2.1 s t _ hy,contact_contact_inverse]
  let C1 := K.CNew ∩ (h2ToP9Pt ∘ K.J) ⁻¹' O.OY j i
  let C2 := C1 ∩ (gInv ∘ K.J) ⁻¹' G.COld
  have hKcont : ContinuousOn (h2ToP9Pt ∘ K.J) K.CNew :=
    continuous_h2_p9.continuousOn.comp K.J_analytic.continuousOn (fun _ _ => mem_univ _)
  have hC1 : IsOpen C1 := hKcont.isOpen_inter_preimage K.contact_open_new (hAt.2.1 j i).1
  have hInvJa : AnalyticOnNhd ℂ (gInv ∘ K.J) C1 := by
    intro y hy
    exact AnalyticAt.comp (f := K.J) (g := gInv) (actual_contact_analytic hOsgood hAt j i _ hy.2)
      (K.J_analytic _ hy.1)
  have hC2 : IsOpen C2 := hInvJa.continuousOn.isOpen_inter_preimage hC1 G.contact_open_old
  have hj0 : h2ToP9Pt (K.J 0) ∈ O.OY j i := by
    rw [K.at_center,p9_contact_contact_inverse]
    exact (overlap_coords hAt hj hi).1
  have hInv0 : gInv (K.J 0) = G.J 0 := by
    rw [K.at_center,G.at_center]
    simpa only [gInv,p9_contact_contact_inverse] using congrArg p9ToH2Pt (overlap_coords hAt hj hi).2
  have hC20 : (0 : H2ContactPt) ∈ C2 := ⟨⟨K.contact_center_new,hj0⟩,by
    change gInv (K.J 0) ∈ G.COld
    rw [hInv0]
    exact G.J_maps G.contact_center_new⟩
  have hInv'a : AnalyticOnNhd ℂ gInv' C2 := fun y hy =>
    (G.JInv_analytic _ hy.2).comp (hInvJa _ hy.1)
  have hl : LeftInvOn gInv' g' C := by
    intro y hy
    change G.JInv (gInv (K.J (K.JInv (g (G.J y))))) = y
    rw [show K.J (K.JInv (g (G.J y))) = g (G.J y) from K.right_inv (hgJ hy)]
    have he : gInv (g (G.J y)) = G.J y := hOldInv i j (G.J y) (hOij hy)
    rw [he,G.left_inv (hCG hy)]
  have hr : LeftInvOn g' gInv' C2 := by
    intro y hy
    change K.JInv (g (G.J (G.JInv (gInv (K.J y))))) = y
    rw [show G.J (G.JInv (gInv (K.J y))) = gInv (K.J y) from G.right_inv hy.2]
    have he : g (gInv (K.J y)) = K.J y := hOldInv j i (K.J y) hy.1.2
    rw [he,K.left_inv hy.1.1]
  obtain ⟨r1,h1,hC1r⟩ := Metric.isOpen_iff.mp hC 0 hC0
  obtain ⟨r2,h2,hC2r⟩ := Metric.isOpen_iff.mp hC2 0 hC20
  let r := min r1 r2
  have hCr : ball (0 : H2ContactPt) r ⊆ C := (ball_subset_ball (min_le_left _ _)).trans hC1r
  have hC2r' : ball (g' 0) r ⊆ C2 := by
    rw [h0]
    exact (ball_subset_ball (min_le_right _ _)).trans hC2r
  have hR0 : g' 0 ∈ C2 := h0.symm ▸ hC20
  obtain ⟨V',U',hV',hV'c,hU',hU'c,hV'V,hU'U,_,_,hV'0,hU'0,_,_,_,_,hFam⟩ :=
    hFamily (ℂ × MPt) g' gInv' c' r V U φ 1 (lt_min h1 h2) one_ne_zero
      (hg'a.mono hCr) (hInv'a.mono hC2r') (hc'a.mono hCr) (hlaw _ hC0).1
      (fun y hy => (hlaw _ (hCr hy)).2)
      (Filter.eventually_of_mem (hC.mem_nhds hC0) (fun _ hy => hl hy))
      (Filter.eventually_of_mem (hC2.mem_nhds hR0) (fun _ hy => hr hy))
      hV hVc hU hUc hp hΦp hOp
  exact ⟨V',U',hV',hV'c,hU',hU'c,hV'V,hU'U,hV'0,hU'0,hFam⟩


private theorem change_target {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T T' Big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hT : IsOpen T') (hTc : f1IsConic T') (hTB : T' ⊆ Big)
    (hM : ∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ T', Φ a μ q ∈ S ∧ Ψ a μ (Φ a μ q) = q) :
    f4IsClassicalTubeFlow D Ω S T' Big H Φ Ψ := by
  obtain ⟨hDO,hΩ,hSO,hSC,_,_,hBO,hBC,_,hH,hHom,hΦ,hΨ,_,hRight,hΦ0,hΨ0,hΦs,hΨs,hODE⟩ := hFlow
  exact ⟨hDO,hΩ,hSO,hSC,hT,hTc,hBO,hBC,hTB,hH,hHom,hΦ,hΨ,hM,hRight,hΦ0,hΨ0,hΦs,hΨs,hODE⟩

private theorem s6Family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFG : ∀ x ∈ Ω, f1ZEqOn U (F x) (G x)) :
    f4FamilyIsAnalytic m Ω U G := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by rw [← hFG x hx d q hq]; exact hF.1.2.2.2.1 x hx d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).congr
        (Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hx) fun y hy => hFG y.1 hy.1 (m - r) y.2 hy.2),
      fun x hx q hq c hc => by
        unfold f1ZPiece
        rw [← hFG x hx (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hFG x hx (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 x hx q hq c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨M, A, hG.1, hG.2.1, fun x hx => ⟨hG.1, hG.2.1, fun r q hq => ?_⟩⟩
  change ‖G x (m - r) q.1 q.2‖ ≤ _
  rw [← hFG x (hSsub hx) (m - r) q (hKsub hq)]
  exact (hG.2.2 x hx).2.2 r q hq

private theorem s6Family_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZAdd (F x) (G x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZAdd
      rw [hF.1.2.2.2.1 x hx d hd q hq, hG.1.2.2.2.1 x hx d hd q hq, add_zero],
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 x hx).add ((hG.1.2.2.2.2 r).1 x hx),
      fun x hx q hq c hc => by
        dsimp only [f1ZPiece, f1ZAdd]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq c hc
        have h2 := (hG.1.2.2.2.2 r).2 x hx q hq c hc
        dsimp only [f1ZPiece] at h1 h2
        rw [h1, h2]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M1, A1, h1⟩ := hF.2 S K hS hSsub hK hKsub
  obtain ⟨M2, A2, h2⟩ := hG.2 S K hS hSsub hK hKsub
  refine ⟨M1 + M2, max A1 A2, add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun x hx =>
    ⟨add_nonneg h1.1 h2.1, lt_max_of_lt_left h1.2.1, fun r q hq => ?_⟩⟩
  have hb1 := (h1.2.2 x hx).2.2 r q hq
  have hb2 := (h2.2.2 x hx).2.2 r q hq
  have ha1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h1.2.1.le (le_max_left _ _) r
  have ha2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ h2.2.1.le (le_max_right _ _) r
  calc ‖f1ToDrop m (f1ZAdd (F x) (G x)) r q.1 q.2‖
      ≤ ‖F x (m - r) q.1 q.2‖ + ‖G x (m - r) q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add hb1 hb2
    _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 h1.1) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 h2.1) (by positivity))
    _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private theorem s6Family_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} (c : ℂ) {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (F x)) := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by
      dsimp only; unfold f1ZSmul
      rw [hF.1.2.2.2.1 x hx d hd q hq, mul_zero],
    fun r => ⟨fun x hx => analyticAt_const.mul ((hF.1.2.2.2.2 r).1 x hx),
      fun x hx q hq lam hlam => by
        dsimp only [f1ZPiece, f1ZSmul]
        have h1 := (hF.1.2.2.2.2 r).2 x hx q hq lam hlam
        dsimp only [f1ZPiece] at h1
        rw [h1]; ring⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, h1⟩ := hF.2 S K hS hSsub hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun x hx =>
    ⟨mul_nonneg (norm_nonneg c) h1.1, h1.2.1, fun r q hq => ?_⟩⟩
  change ‖c * F x (m - r) q.1 q.2‖ ≤ _
  rw [norm_mul, mul_assoc, mul_assoc]
  have hb : ‖F x (m - r) q.1 q.2‖ ≤ M * (A ^ r * (r.factorial : ℝ)) := by
    have h0 := (h1.2.2 x hx).2.2 r q hq
    dsimp only [f1ToDrop] at h0
    linarith
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)

private theorem s6Family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hG : f4FamilyIsAnalytic m Ω U G) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSub (F x) (G x)) :=
  s6Family_congr (s6Family_add hF (s6Family_smul (-1) hG)) fun _ _ _ _ _ => by
    unfold f1ZAdd f1ZSmul f1ZSub; ring

private def s6DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s6DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s6DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s6DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s6DirD v f) (s6DirD v g) U := fun _ hq =>
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) hfg))

private theorem s6DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s6DirD v)^[n] f) ((s6DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (s6DirD_congr v hU hfg) hq

private theorem s6IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s6DirD_iter_congr (s6DirY 2) (α 2) hU
    (s6DirD_iter_congr (s6DirY 1) (α 1) hU (s6DirD_iter_congr (s6DirY 0) (α 0) hU hfg))

private theorem s6IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s6DirD_iter_congr (s6DirP 2) (β 2) hU
    (s6DirD_iter_congr (s6DirP 1) (β 1) hU (s6DirD_iter_congr (s6DirP 0) (β 0) hU hfg))


private theorem s6NormalTransportZ_zero (hF1 : T_f_1_local_model_v1)
    {U_src W_tgt : Set F1PhasePt} (hWtgt : IsOpen W_tgt) (hWtgt_c : f1IsConic W_tgt)
    (hSub : W_tgt ⊆ U_src)
    {B : ℂ → F1ZSym} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ0 : ∀ q ∈ W_tgt, Φ 0 q = q)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U_src P) :
    f1ZEqOn W_tgt (f4NormalTransportZ B Φ Ψ m P 0) P := by
  have hP_W : f1ZIsAnalytic m W_tgt P :=
    ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hWtgt, hWtgt_c,
     fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
     fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hSub)⟩
  have hInt0 : ∀ (BW : ℂ → F1DropSym) (PW : F1DropSym) (n k : ℕ) (q : F1PhasePt),
      f4WeylInteractPrefix BW Φ Ψ PW n 0 k q.1 q.2 = if k ≤ n then PW k q.1 q.2 else 0 := by
    intro BW PW n
    induction n with
    | zero => intro k q; unfold f4WeylInteractPrefix; by_cases hk : k = 0 <;> simp [hk]
    | succ n ih =>
      intro k q; unfold f4WeylInteractPrefix; dsimp only
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, ite_eq_left (by omega : k ≤ n + 1), ih k q, ite_eq_left hkn]
      · by_cases hk1 : k = n + 1
        · subst hk1; simp [hkn]
        · rw [ite_eq_right hkn, ite_eq_right hk1, ite_eq_right (by omega : ¬ k ≤ n + 1)]
  intro d q hq
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · rw [ite_eq_left hdm]
    unfold f4NormalTransportDrop
    set k : ℕ := (m - d).toNat
    have hdk : m - (k : ℤ) = d := by omega
    have hWT_eq : ∀ r : ℕ, Set.EqOn
        (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) r)
        (f1Piece (f1NormalToWeyl (f1ToDrop m P)) r) W_tgt := fun r w hw => by
      unfold f1Piece f4WeylTransport f4WeylInteract
      rw [hΦ0 w hw, hInt0 _ _ r r w, ite_eq_left le_rfl]
    have hEqW : f1WeylToNormal (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) k q.1 q.2 =
        f1WeylToNormal (f1NormalToWeyl (f1ToDrop m P)) k q.1 q.2 := by
      unfold f1WeylToNormal f1DropWeylConv
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      exact congrArg ((1 / 2 : ℂ) ^ (k - r) * ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ * ·)
        (s6IterP_congr _ hWtgt (s6IterY_congr _ hWtgt (hWT_eq r)) hq)
    rw [hEqW, (hF1.2.2.1 W_tgt m m (f1ToDrop m P) (f1ToDrop m P) hP_W.2 hP_W.2).2.2.2.2.2.2.1 k q hq]
    unfold f1ToDrop; rw [hdk]
  · rw [ite_eq_right hdm]; exact (hP.1 d (by omega) q (hSub hq)).symm

private theorem contraction_zero (f : ℂ × MPt × H3ModQ → ℂ) (s : ℂ) (μ : MPt) (p : F1PhasePt) :
    h4ContractionPhaseV1 f s 0 μ p = p := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1, h4ContractionDisplacementV1]

private theorem restrict_symbol {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hVU hq),hV,hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU,fun q hq => (hP.2.2.2.1 r).2 q (hVU hq)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem enlarge_local_source {X Y W : Set F1PhasePt} {F : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap X W F E) (hXo : IsOpen X) (hXc : f1IsConic X) (hXY : X ⊆ Y) :
    f1IsLocalOpMap Y W F E :=
  ⟨fun P Q hPQ => h.1 P Q (fun d q hq => hPQ d q (hXY hq)),
    h.2.1,h.2.2.1,h.2.2.2.1,
    fun m P hP => h.2.2.2.2.1 m P (restrict_symbol hP hXo hXc hXY),
    fun m n P Q hP hQ => h.2.2.2.2.2.1 m n P Q
      (restrict_symbol hP hXo hXc hXY) (restrict_symbol hQ hXo hXc hXY),
    fun m P hP => h.2.2.2.2.2.2 m P (restrict_symbol hP hXo hXc hXY)⟩

theorem S_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4_v1
    (hGeom : T_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4)
    (hQuant : T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4)
    (hFlow : T_h_4c2c_sky_graph_contraction_local_inverse_clock_v1)
    (hH3 : T_h_3_complete_point_objects_v1)
    (hFamily : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1)
    (hOsgood : T_holo_osgood)
    (hMoving : T_9_7_actual_f4_moving_input_family_v1)
    (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4 := by
  intro ι Lam O hO
  obtain ⟨Wg,hWg,hWgo,hG⟩ := hGeom ι Lam O hO
  obtain ⟨Wq,hWq,hWqo,hQ⟩ := hQuant ι Lam O hO
  refine ⟨Wg ∩ Wq,inter_mem hWg hWq,hWgo.inter hWqo,?_⟩
  intro x₀ hx₀ b₁ b₂ u₀ i j hi hj R hR
  obtain ⟨G,K,D,Ω₀,Vq,Cc,hD,hCD,hΩ₀,hμ₀,hVq,hVq0,_hVqG,hCc,hCc0,
    hCG,hGm,hKgm,_hKg'm,hg0,hGa,hCa,hCcontact,_hMoved,hF_i,hF_j,hRead⟩ :=
    hG x₀ hx₀.1 b₁ b₂ u₀ i j hi hj R hR
  obtain ⟨U,V,X,Y,Qi,Qj,hWindows,hCenter,hFitX,hFitY,_,_,hΦm,_,_,_,hΦcomp,_,hOp, _⟩ :=
    hQ x₀ hx₀.2 b₁ b₂ u₀ i j G K
  let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
  let g' := K.JInv ∘ g ∘ G.J
  let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
  let Φ := h4CentralContactLiftV1 g' c'
  let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
  let Φi := h4ContractionPhaseV1 G.contracted 1
  let Ψi := h4ContractionPhaseV1 G.contracted (-1)
  let H_i := fun a μ p => h4ContractionSpeedV1 G.contracted (a,μ,h3BaseQ p) * p.2 0
  let Φj := h4ContractionPhaseV1 K.contracted 1
  let Ψj := h4ContractionPhaseV1 K.contracted (-1)
  let H_j := fun a μ p => h4ContractionSpeedV1 K.contracted (a,μ,h3BaseQ p) * p.2 0
  let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
  let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
  let A := ball (0 : ℂ) R
  have hAC : A ⊆ closedBall (0 : ℂ) R := ball_subset_closedBall
  have h0D : (0 : ℂ) ∈ D := hCD (mem_closedBall_self hR.le)
  let p₀ := h4ReferenceSkyPhaseV1 0 1
  let p₁ := Φ p₀
  have hp₀U : p₀ ∈ U := (hCenter 1 one_ne_zero).1.1
  have hp₁V : p₁ ∈ V := hΦm hp₀U
  have hp₀q : h3BaseQ p₀ = 0 := reference_coordinates _ _
  have hp₀π : contactProjection p₀ = 0 := by
    change p9ToH2Pt (f1PhaseToContact (f1ContactToPhase (h2ToP9Pt (0,0,0)) 1)) = 0
    ext k <;> simp [f1PhaseToContact,f1ContactToPhase,h2ToP9Pt,p9ToH2Pt] <;> fin_cases k <;> rfl
  have hp₁ref : p₁ = h4ReferenceSkyPhaseV1 0 ((c' 0)⁻¹) := by
    change f1ContactToPhase (h2ToP9Pt (g' (contactProjection p₀))) ((c' (contactProjection p₀))⁻¹ * p₀.2 0) = _
    rw [hp₀π,show g' 0 = 0 from hg0,show p₀.2 0 = 1 from rfl,mul_one]
    rfl
  have hp₁q : h3BaseQ p₁ = 0 := by rw [hp₁ref,reference_coordinates]
  have hU := hWindows U (by simp)
  have hV := hWindows V (by simp)
  have hp₀C : p₀ ∈ phaseWindow Cc := by
    refine ⟨hU.2.2 hp₀U,?_⟩
    change contactProjection p₀ ∈ Cc
    simpa only [hp₀π] using hCc0
  obtain ⟨Vpre,Upre,hVpre,hVprec,hUpre,hUprec,hVpreV,hUpreU,hp₁pre,hp₀pre,hFam⟩ :=
    fixed_central_family hFamily hOsgood hO G K hi hj Cc U V φ hCc hCc0 hCG hGm hKgm
      hg0 hGa hCa hCcontact hU.1 hU.2.1 hV.1 hV.2.1 hp₀U hp₁V hOp
  let U₀ := (Upre ∩ phaseWindow Cc) ∩ h3BaseQ ⁻¹' G.VNew
  let V₀ := Vpre ∩ h3BaseQ ⁻¹' K.VNew
  have hCcP := phase_window_spec hCc
  have hU₀o : IsOpen U₀ := (hUpre.inter hCcP.1).inter (G.open_new.preimage base_q_continuous)
  have hV₀o : IsOpen V₀ := hVpre.inter (K.open_new.preimage base_q_continuous)
  have hU₀c : f1IsConic U₀ := fun w hw s hs =>
    ⟨⟨hUprec _ hw.1.1 s hs,hCcP.2.1 _ hw.1.2 s hs⟩,hw.2⟩
  have hV₀c : f1IsConic V₀ := fun w hw s hs => ⟨hVprec _ hw.1 s hs,hw.2⟩
  have hp₀U₀ : p₀ ∈ U₀ := ⟨⟨hp₀pre,hp₀C⟩,by simpa only [mem_preimage,hp₀q] using G.center_new⟩
  have hp₁V₀ : p₁ ∈ V₀ := ⟨hp₁pre,by simpa only [mem_preimage,hp₁q] using K.center_new⟩
  have hp₀Vn : h3BaseQ p₀ ∈ G.VNew := hp₀U₀.2
  have hp₁Vn : h3BaseQ p₁ ∈ K.VNew := hp₁V₀.2
  have hF_i0 (a : ℂ) (_ha : a ∈ closedBall (0 : ℂ) R) (q : H3ModQ) (_hq : q ∈ G.VNew) :
      G.contracted (a,0,q) = G.contracted (0,0,q) := by
    simp [H4CentralLabelledSkyGraphV1.contracted]
  have hF_j0 (a : ℂ) (_ha : a ∈ closedBall (0 : ℂ) R) (q : H3ModQ) (_hq : q ∈ K.VNew) :
      K.contracted (a,0,q) = K.contracted (0,0,q) := by
    simp [H4CentralLabelledSkyGraphV1.contracted]
  obtain ⟨Ω_i,Big_i,Src_i,_Tgt_i,_Rev_i,_Inv_i,Li,_Ki,hΩ_i,hμ_i,hΩiΩ,hOpen_i,
      _,_,_,hSB_i,hBU_i,_,hFlow_i,hInv_i,hB_i,hBH_i,hOp_i,hRaw_i,_,_,_,hDer_i,_⟩ :=
    hFlow MPt R D Ω₀ 0 G.VNew G.contracted U₀ p₀ hR hCD hD hΩ₀ hμ₀ G.open_new hF_i hF_i0
      hU₀o hU₀c (fun _ h => hU.2.2 (hUpreU h.1.1)) hp₀U₀ hp₀Vn
  obtain ⟨Ω_j,Big_j,Src_j,Tgt_j,Rev_j,Yj,_Lj,Kj,hΩ_j,hμ_j,hΩjΩ,hOpen_j,
      hYR_j,hRT_j,hTS_j,hSB_j,hBU_j,hGuard_j,hFlow_j,hInv_j,hB_j,hBH_j,hOp_j,_,hRaw_j,_,hFamily_j,_,hClose_j⟩ :=
    hFlow MPt R D Ω₀ 0 K.VNew K.contracted V₀ p₁ hR hCD hD hΩ₀ hμ₀ K.open_new hF_j hF_j0
      hV₀o hV₀c (fun _ h => hV.2.2 (hVpreV h.1)) hp₁V₀ hp₁Vn
  obtain ⟨Ω_j',Xm,Yt,Xe,hΩ_j',hμ_j',hΩ_j'j,
      _,_,_,hXmR,_,_,_,_,hYtY,hXe,hXec,hp₁Xe,hXeXm,hJMaps,hJDer⟩ := hClose_j Yj (hOpen_j Yj (by simp)).1 (hOpen_j Yj (by simp)).2.1
      (hOpen_j Yj (by simp)).2.2 Subset.rfl
  obtain ⟨hYj,hYjc,hp₁Yj⟩ := hOpen_j Yj (by simp)
  obtain ⟨hSi,hSic,hp₀Si⟩ := hOpen_i Src_i (by simp)
  have hYj₀ : Yj ⊆ V₀ := hYR_j.trans (hRT_j.trans (hTS_j.trans (hSB_j.trans hBU_j)))
  have hXeT : Xe ⊆ Tgt_j := hXeXm.trans (hXmR.trans hRT_j)
  let Xj := Vpre ∩ Xe
  let Xi := Src_i ∩ Φ ⁻¹' Xj
  have hXj : IsOpen Xj := hVpre.inter hXe
  have hXjc : f1IsConic Xj := fun _ h s hs => ⟨hVprec _ h.1 s hs,hXec _ h.2 s hs⟩
  have hXjT : Xj ⊆ Tgt_j := fun _ h => hXeT h.2
  have hXjPre : Xj ⊆ Vpre := fun _ h => h.1
  have hXjV : Xj ⊆ V := hXjPre.trans hVpreV
  have hp₁Xj : p₁ ∈ Xj := ⟨hp₁pre,hp₁Xe⟩
  have hStaticCont : ContinuousOn Φ Src_i :=
    (lift_continuous hCc hGa.continuousOn hCa.continuousOn (fun y hy => (hCcontact y hy).1)).mono
      (fun _ hp => (hBU_i (hSB_i hp)).1.2)
  have hXi : IsOpen Xi := hStaticCont.isOpen_inter_preimage hSi hXj
  have hXic : f1IsConic Xi := by
    intro p hp s hs
    refine ⟨hSic _ hp.1 s hs,?_⟩
    change Φ (p.1,s • p.2) ∈ Xj
    rw [show Φ (p.1,s • p.2) = ((Φ p).1,s • (Φ p).2) from h4c2_f1ContactSymplect_smul _ _ p hs]
    exact hXjc _ hp.2 s hs
  have hp₀Xi : p₀ ∈ Xi := ⟨hp₀Si,hp₁Xj⟩
  have hXiS : Xi ⊆ Src_i := fun _ h => h.1
  have hXiPre : Xi ⊆ Upre := fun _ h => (hBU_i (hSB_i h.1)).1.1
  have hXiU : Xi ⊆ U := hXiPre.trans hUpreU
  have hMapsΦ : MapsTo Φ Xi Xj := fun _ h => h.2
  have hLocalφ : f1IsLocalOpMap Xj Xi φ (fun f p => f (Φ p)) :=
    hOp Xj Xi hXj hXjc hXjV hXi hXic hXiU hMapsΦ
  have hFamφ_joint := hFam Xj Xi hXj hXjc hXjPre hXi hXic hXiPre hMapsΦ
  have hFamφ (D₁ : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym) (hP : f4FamilyIsAnalytic m D₁ Xj P) :
      f4FamilyIsAnalytic m D₁ Xi (fun a => φ (P a)) := by
    have hP' : f4FamilyIsAnalytic m (D₁ ×ˢ (univ : Set MPt)) Xj (fun x : ℂ × MPt => P x.1) :=
      s6Family_comp (g := Prod.fst) hP (hP.1.1.prod isOpen_univ)
        (fun _ _ => analyticAt_fst) (fun _ h => h.1)
    exact s6Family_comp (g := fun a : ℂ => (a,(0 : MPt))) (hFamφ_joint _ m _ hP') hP.1.1
      (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ h => ⟨h,mem_univ _⟩)
  let Ωseed := Ω_i ∩ Ω_j'
  let Wseed := Xi ∩ h3BaseQ ⁻¹' Vq
  have hΩseed : IsOpen Ωseed := hΩ_i.inter hΩ_j'
  have hΩseedΩ : Ωseed ⊆ Ω₀ := fun _ h => hΩiΩ h.1
  have hWseed : IsOpen Wseed := hXi.inter (hVq.preimage base_q_continuous)
  have hWseedc : f1IsConic Wseed := fun p hp s hs => ⟨hXic p hp.1 s hs,hp.2⟩
  have hp₀Wseed : p₀ ∈ Wseed := ⟨hp₀Xi,by simpa only [mem_preimage,hp₀q] using hVq0⟩
  have hCont : ContinuousOn (fun p : ℂ × MPt × F1PhasePt => Φi p.1 p.2.1 p.2.2)
      (D ×ˢ Ωseed ×ˢ Wseed) := by
    apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
    intro p hp
    have hq : h3BaseQ p.2.2 ∈ G.VNew := (hBU_i (hSB_i hp.2.2.1.1)).2
    exact phase_analytic (hF_i _ ⟨hp.1,hΩseedΩ hp.2.1,hq⟩)
      (hF_i _ ⟨h0D,hΩseedΩ hp.2.1,hq⟩) 1
  have hSeed (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) R) : Φi a 0 p₀ ∈ Xi := by
    have hId : Φi a 0 p₀ = p₀ := phase_fixed_core 1 G.open_new hp₀Vn
      (hF_i _ ⟨hCD ha,hμ₀,hp₀Vn⟩) (hF_i _ ⟨h0D,hμ₀,hp₀Vn⟩) (hF_i0 a ha)
    rwa [hId]
  obtain ⟨Θ,W,hΘ,hμΘ,hΘseed,hW,hWc,hp₀W,hWseed',hWMap⟩ :=
    phase_shrink hD (isCompact_closedBall _ _) hCD hΩseed ⟨hμ_i,hμ_j'⟩
      hWseed hWseedc hp₀Wseed hXi hXic hCont (phase_scale G.contracted 1) hSeed
  have hΘi : Θ ⊆ Ω_i := fun _ h => (hΘseed h).1
  have hΘj' : Θ ⊆ Ω_j' := fun _ h => (hΘseed h).2
  have hΘj : Θ ⊆ Ω_j := hΘj'.trans hΩ_j'j
  have hΘ0 : Θ ⊆ Ω₀ := hΘi.trans hΩiΩ
  have hWXi : W ⊆ Xi := fun _ h => (hWseed' h).1
  have hWU : W ⊆ U := hWXi.trans hXiU
  have hWBig : W ⊆ Big_i := hWXi.trans (hXiS.trans hSB_i)
  have hWq : ∀ p ∈ W, h3BaseQ p ∈ Vq := fun _ hp => (hWseed' hp).2
  have hMap_i (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :
      MapsTo (Φi a μ) W Xi := hWMap a (hAC ha) μ hμ
  have hMap_j (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :
      MapsTo (Ψj a μ) Xj Yj := fun _ hq =>
    hYtY ((hJMaps a ha μ (hΘj' hμ)).2.2 hq.2)
  have hLo_i (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :=
    (hOp_i a ha μ (hΘi hμ)).1 Xi W hXi hXic hXiS hW hWc hWBig (hMap_i a ha μ hμ)
  have hLo_j (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :=
    (hOp_j a ha μ (hΘj hμ)).2 Yj Xj hYj hYjc Subset.rfl hXj hXjc hXjT (hMap_j a ha μ hμ)
  have hYjBig : Yj ⊆ Big_j := hYR_j.trans (hRT_j.trans (hTS_j.trans hSB_j))
  have hA : IsOpen A := isOpen_ball
  have hBiFam : f4FamilyIsAnalytic 1 (A ×ˢ Θ) W (fun x : ℂ × MPt => Bi x.1 x.2) :=
    s6Family_restrict hB_i (hA.prod hΘ) (fun _ h => ⟨h.1,hΘi h.2⟩) hW hWc hWBig
  have hBjFam : f4FamilyIsAnalytic 1 (A ×ˢ Θ) Yj (fun x : ℂ × MPt => Bj x.1 x.2) :=
    s6Family_restrict hB_j (hA.prod hΘ) (fun _ h => ⟨h.1,hΘj h.2⟩) hYj hYjc hYjBig
  have hTube_i : f4IsClassicalTubeFlow A Ω_i Src_i ∅ Big_i H_i Φi Ψi :=
    restrict_flow hFlow_i hSi hSic Subset.rfl isOpen_empty
      (fun _ h => h.elim) (empty_subset _) (fun _ _ _ _ _ h => h.elim)
  obtain ⟨hTj,hTjc,_⟩ := hOpen_j Tgt_j (by simp)
  obtain ⟨hRj,hRjc,_⟩ := hOpen_j Rev_j (by simp)
  have hYjT : Yj ⊆ Tgt_j := hYR_j.trans hRT_j
  have hTjBig : Tgt_j ⊆ Big_j := hTS_j.trans hSB_j
  have hFlow_jT : f4IsClassicalTubeFlow A Ω_j Src_j Tgt_j Big_j H_j Φj Ψj :=
    change_target hFlow_j hTj hTjc hTjBig
      (fun a ha μ hμ q hq => ⟨(hGuard_j a ha μ hμ).1 hq,hInv_j a μ q⟩)
  have hFlow_jRI : f4IsClassicalTubeFlow A Ω_j Rev_j Yj Big_j H_j Φj Ψj :=
    restrict_flow hFlow_j hRj hRjc (hRT_j.trans hTS_j) hYj hYjc Subset.rfl
      (fun a ha μ hμ _ hq => (hGuard_j a ha μ hμ).2.2 hq)
  have hPsiFamily (m : ℤ) (P : ℂ × MPt → F1ZSym)
      (hP : f4FamilyIsAnalytic m (A ×ˢ Θ) Yj P) :
      f4FamilyIsAnalytic m (A ×ˢ Θ) W (fun x => Li x.1 x.2 (φ (Kj x.1 x.2 (P x)))) := by
    have hReverse := hMoving.2 MPt R Ω_j Θ Big_j Src_j Rev_j Tgt_j Yj Xj H_j Φj Ψj Bj
      hFlow_jT hFlow_jRI (fun a ha μ hμ => (hGuard_j a ha μ hμ).2) hYjT hB_j hBH_j
      hΘ hΘj hXj hXjc hXjT hMap_j m P hP
    have hKjP : f4FamilyIsAnalytic m (A ×ˢ Θ) Xj (fun x : ℂ × MPt => Kj x.1 x.2 (P x)) := by
      refine s6Family_congr hReverse ?_
      intro x hx d q hq
      have hExact := hRaw_j x.1 hx.1 x.2 (hΘj hx.2) Yj Xj m (P x)
        hYj hYjc Subset.rfl hXjT (hMap_j x.1 hx.1 x.2 hx.2) (s6Family_eval hP hx)
      exact (hExact d q hq).symm
    let P_φ := fun x : ℂ × MPt => φ (Kj x.1 x.2 (P x))
    have hPφ : f4FamilyIsAnalytic m (A ×ˢ Θ) Xi P_φ := hFamφ_joint _ m _ hKjP
    have hForward := hMoving.1 MPt A Ω_i Θ Src_i Big_i Xi W H_i Φi Ψi Bi hTube_i
      (fun a _ μ _ q _ _ => hInv_i a μ q) hB_i hBH_i hΘ hΘi hXi hXic hXiS hW hWc hWBig hMap_i
      m P_φ hPφ
    refine s6Family_congr hForward ?_
    intro x hx d q hq
    have hExact := hRaw_i x.1 hx.1 x.2 (hΘi hx.2) Xi W m (P_φ x)
      hXi hXic hXiS hWBig (hMap_i x.1 hx.1 x.2 hx.2) (s6Family_eval hPφ hx)
    exact (hExact d q hq).symm
  have hDelta := s6Family_sub hBiFam (hPsiFamily 1 (fun x : ℂ × MPt => Bj x.1 x.2) hBjFam)
  have hZero : ∀ μ ∈ Θ, ∀ (S T : Set F1PhasePt),
      IsOpen S → f1IsConic S → S ⊆ Xj ∩ Yj →
      IsOpen T → f1IsConic T → T ⊆ W ∩ Xi → MapsTo Φ T S →
      ∀ m P, f1ZIsAnalytic m S P →
        f1ZIsAnalytic m T (φ P) ∧ f1ZIsAnalytic m T (Li 0 μ (φ (Kj 0 μ P))) ∧
        f1ZEqOn T (Li 0 μ (φ (Kj 0 μ P))) (φ P) := by
    intro μ hμ S T hSo hSc hS hTo hTc hT hST m P hP
    have h0 : (0 : ℂ) ∈ A := mem_ball_self hR
    have hFi : ∀ p : F1PhasePt, Φi 0 μ p = p := contraction_zero G.contracted 1 μ
    have hFj : ∀ p : F1PhasePt, Φj 0 μ p = p := contraction_zero K.contracted 1 μ
    have hPj : ∀ p : F1PhasePt, Ψj 0 μ p = p := contraction_zero K.contracted (-1) μ
    have hRev0 (p : F1PhasePt) : f4RevPhi (fun s => Φj s μ) (fun s => Ψj s μ) 0 0 p = p := by
      simp only [f4RevPhi, sub_zero, hFj, hPj]
    have hSmap : MapsTo (Ψj 0 μ) S S := fun p hp => (hPj p).symm ▸ hp
    have hTmap : MapsTo (Φi 0 μ) T T := fun p hp => (hFi p).symm ▸ hp
    have hSInv : S ⊆ Yj := hS.trans inter_subset_right
    have hSTgt : S ⊆ Tgt_j := (hS.trans inter_subset_left).trans hXjT
    have hTSrc : T ⊆ Src_i := (hT.trans inter_subset_right).trans hXiS
    have hTBig : T ⊆ Big_i := (hT.trans inter_subset_left).trans hWBig
    have hK0 := hRaw_j 0 h0 μ (hΘj hμ) S S m P hSo hSc hSInv hSTgt hSmap hP
    have hKeq := s6NormalTransportZ_zero hF1 hSo hSc Subset.rfl
      (B := fun s => f1ZSmul (-1) (Bj (0-s) μ))
      (Ψ := f4RevPsi (fun s => Φj s μ) (fun s => Ψj s μ) 0) (fun p _ => hRev0 p) hP
    have hK : f1ZEqOn S (Kj 0 μ P) P := fun d p hp => (hK0 d p hp).trans (hKeq d p hp)
    have hKlaw := (hOp_j 0 h0 μ (hΘj hμ)).2 S S hSo hSc hSInv hSo hSc hSTgt hSmap
    have hKAn : f1ZIsAnalytic m S (Kj 0 μ P) := (hKlaw.2.2.2.2.1 m P hP).1
    have hφlaw := hOp S T hSo hSc (hSInv.trans (fun _ h => hVpreV (hYj₀ h).1))
      hTo hTc ((hT.trans inter_subset_left).trans hWU) hST
    have hφP := (hφlaw.2.2.2.2.1 m P hP).1
    have hφK := (hφlaw.2.2.2.2.1 m (Kj 0 μ P) hKAn).1
    have hLi0 := hRaw_i 0 h0 μ (hΘi hμ) T T m (φ (Kj 0 μ P)) hTo hTc hTSrc hTBig hTmap hφK
    have hLieq := s6NormalTransportZ_zero hF1 hTo hTc Subset.rfl
      (B := fun s => Bi s μ) (Φ := fun s => Φi s μ)
      (Ψ := fun s => Ψi s μ) (fun p _ => hFi p) hφK
    have hLiLaw := (hOp_i 0 h0 μ (hΘi hμ)).1 T T hTo hTc hTSrc hTo hTc hTBig hTmap
    refine ⟨hφP,(hLiLaw.2.2.2.2.1 m _ hφK).1,fun d p hp => ?_⟩
    exact (hLi0 d p hp).trans ((hLieq d p hp).trans (hφlaw.1 _ _ hK d p hp))
  refine ⟨G,K,U,V,X,Y,Qi,Qj,Θ,Yj,Xj,Xi,W,Li,Kj,hΘ,hμΘ,?_,⟨hp₀W,hp₀Xi⟩,
    ⟨hp₁Xj,hp₁Yj⟩,hWU,hXiU,hXjV,fun _ h => hVpreV (hYj₀ h).1,hFitX,hFitY,hMapsΦ,hOp,
    hFamφ,hBiFam,hBjFam,hFamφ_joint,hPsiFamily,hDelta,fun a ha μ hμ =>
      ⟨hMap_i a ha μ hμ,hMap_j a ha μ hμ,hLo_i a ha μ hμ,hLo_j a ha μ hμ⟩,?_,?_,?_,hΦcomp,
      ⟨(c' 0)⁻¹,inv_ne_zero (hCcontact 0 hCc0).1,hp₁ref⟩,hZero,?_⟩
  · intro T hT
    simp only [mem_insert_iff,mem_singleton_iff] at hT
    rcases hT with h | h | h | h | h | h | h | h
    all_goals rw [h]
    · exact hU
    · exact hV
    · exact hWindows X (by simp)
    · exact hWindows Y (by simp)
    · exact ⟨hYj,hYjc,fun _ h => hV.2.2 (hVpreV (hYj₀ h).1)⟩
    · exact ⟨hXj,hXjc,hXjV.trans hV.2.2⟩
    · exact ⟨hXi,hXic,hXiU.trans hU.2.2⟩
    · exact ⟨hW,hWc,hWU.trans hU.2.2⟩
  · intro a ha μ hμ m P
    constructor
    · intro hP
      refine ⟨hRaw_i a ha μ (hΘi hμ) Xi W m P hXi hXic hXiS hWBig (hMap_i a ha μ hμ) hP,
        fun p hp d => hDer_i a ha μ (hΘi hμ) Xi m P hXi hXic hXiS hP p (hWBig hp)
          (hMap_i a ha μ hμ hp) d⟩
    · intro hP
      refine ⟨hRaw_j a ha μ (hΘj hμ) Yj Xj m P hYj hYjc Subset.rfl hXjT (hMap_j a ha μ hμ) hP,
        fun p hp d => hJDer a ha μ (hΘj' hμ) m P hP p hp.2 d⟩
  · intro a ha μ hμ
    let ψ := Li a μ ∘ φ ∘ Kj a μ
    have hMid : f1IsLocalOpMap Yj Xi (φ ∘ Kj a μ)
        (fun f p => f (Ψj a μ (Φ p))) :=
      compose_local (g := Kj a μ) (h := φ) (Φ := Ψj a μ) (Ψ := Φ) (Θ := Ψj a μ ∘ Φ)
        hMapsΦ (fun _ _ => rfl) (hLo_j a ha μ hμ) hLocalφ
    have hψ : f1IsLocalOpMap Yj W ψ (fun f p => f (Ψj a μ (Φ (Φi a μ p)))) :=
      compose_local (g := φ ∘ Kj a μ) (h := Li a μ) (Φ := Ψj a μ ∘ Φ) (Ψ := Φi a μ)
        (Θ := Ψj a μ ∘ Φ ∘ Φi a μ)
        (hMap_i a ha μ hμ) (fun _ _ => rfl) hMid (hLo_i a ha μ hμ)
    have hBi := graph_skew hH3 G.open_new hW hWc (hWU.trans hU.2.2)
      (fun q hq => hF_i (a,μ,q) ⟨hCD (hAC ha),hΘ0 hμ,hq⟩)
      (fun _ hp => (hBU_i (hWBig hp)).2)
    have hBj := graph_skew hH3 K.open_new hYj hYjc (fun _ h => hV.2.2 (hVpreV (hYj₀ h).1))
      (fun q hq => hF_j (a,μ,q) ⟨hCD (hAC ha),hΘ0 hμ,hq⟩)
      (fun _ hp => (hYj₀ hp).2)
    have hPush := hψ.2.2.2.2.1 1 (Bj a μ) hBj.1
    have hS := skew_sub hH3 hW hWc (hWU.trans hU.2.2) hBi.1 hPush.1 hBi.2
      (skew_image hψ hBj.1 hBj.2)
    have hReadAt (p : F1PhasePt) (hp : p ∈ W) :=
      hRead a (hCD (hAC ha)) μ (hΘ0 hμ) (h3BaseQ p) (hWq p hp)
    refine ⟨hψ,⟨hS.1,hS.2,?_⟩,?_⟩
    · intro p hp
      change f1Principal 1 (Bi a μ) p - f1Principal 1 (ψ (Bj a μ)) p = 0
      rw [hPush.2 p hp.1]
      have hEq := (hReadAt p hp.1).2.2.2.2.2.2 (p.2 0) hp.2.2.2.2
      have hVan := hEq.2.2.2.2.2
      rwa [reference_reconstruct hp.2] at hVan
    · intro p hp
      have h := hReadAt p hp.1
      have hEq := h.2.2.2.2.2.2 (p.2 0) hp.2.2.2.2
      have hAxis := hEq.2.2.2.1
      rw [reference_reconstruct hp.2] at hAxis
      exact ⟨h.2.2.2.1,h.2.2.2.2.1,hEq.1,hAxis⟩

  · intro μ hμ m P hP
    have hKFam : f4FamilyIsAnalytic m A Xj (fun a => Kj a μ P) := by
      apply s6Family_of_local_cover hA hXj hXjc
      intro a ha
      obtain ⟨N,hN,haN,hNA,hNF⟩ := hFamily_j a ha
      have hConst : f4FamilyIsAnalytic m Ω_j Yj (fun _ => P) := s6Family_const hΩ_j hP
      have hF := hNF Θ Yj Xj m (fun _ => P) hΘ hΘj hYj hYjc Subset.rfl hXj hXjc hXjT
        (fun s hs ν hn => hMap_j s (hNA hs) ν hn) hConst
      exact ⟨N,hN,haN,hNA,s6Family_comp (g := fun s : ℂ => (s,μ)) hF hN
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ hs => ⟨hs,hμ⟩)⟩
    have hB_i' a (ha : a ∈ A) : f1ZIsAnalytic 1 W (Bi a μ) :=
      s6Family_eval hBiFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hμ⟩)
    have hB_j' a (ha : a ∈ A) : f1ZIsAnalytic 1 Yj (Bj a μ) :=
      s6Family_eval hBjFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hμ⟩)
    have hLeib := hLeibniz MPt A Ω_i Src_i Big_i H_i Φi Ψi Bi hTube_i
      (fun s _ ν _ z _ _ => hInv_i s ν z) hB_i hBH_i μ (hΘi hμ)
      A Xi W (fun a => Li a μ) hA Subset.rfl hXi hXic hXiS hW hWc hWBig
      (fun a ha => hMap_i a ha μ hμ) (fun a ha => hLo_i a ha μ hμ)
      (fun a ha n F hF => hRaw_i a ha μ (hΘi hμ) Xi W n F hXi hXic hXiS hWBig (hMap_i a ha μ hμ) hF)
      (fun a ha n F hF p hp d => hDer_i a ha μ (hΘi hμ) Xi n F hXi hXic hXiS hF
        p (hWBig hp) (hMap_i a ha μ hμ hp) d)
    exact compose_fixed_edge_derivative hF1 hF6
      (fun a ha => hLo_i a ha μ hμ) (fun a ha => hLo_j a ha μ hμ)
      hLocalφ hFamφ hB_i' hB_j'
      (fun n F hF => ⟨(hLeib n F hF).1,(hLeib n F hF).2.2⟩) hP hKFam
      (fun a ha p hp d => hJDer a ha μ (hΘj' hμ) m P hP p hp.2 d)


  · intro N hN hNc hp₁N
    let Y' := (Xj ∩ Yj) ∩ N
    have hY'o : IsOpen Y' := (hXj.inter hYj).inter hN
    have hY'c : f1IsConic Y' := fun p hp s hs =>
      ⟨⟨hXjc p hp.1.1 s hs,hYjc p hp.1.2 s hs⟩,hNc p hp.2 s hs⟩
    have hY'Y : Y' ⊆ Yj := fun _ hp => hp.1.2
    have hpY' : p₁ ∈ Y' := ⟨⟨hp₁Xj,hp₁Yj⟩,hp₁N⟩
    obtain ⟨Θj,Xm',Yt',Xe',hΘjo,hΘj0,hΘjj,_,_,_,_,_,_,_,_,hYt'Y,hXe'o,hXe'c,hpXe',_,
      hJMap',hJDer'⟩ := hClose_j Y' hY'o hY'c hpY' hY'Y
    let Xj' := Xj ∩ Xe'
    have hXj'o : IsOpen Xj' := hXj.inter hXe'o
    have hXj'c : f1IsConic Xj' := fun p hp s hs => ⟨hXjc p hp.1 s hs,hXe'c p hp.2 s hs⟩
    have hpXj' : p₁ ∈ Xj' := ⟨hp₁Xj,hpXe'⟩
    have hXj'T : Xj' ⊆ Tgt_j := inter_subset_left.trans hXjT
    let Xi' := Xi ∩ Φ ⁻¹' Xj'
    have hXi'o : IsOpen Xi' :=
      (hStaticCont.mono hXiS).isOpen_inter_preimage hXi hXj'o
    have hXi'c : f1IsConic Xi' := by
      intro p hp s hs
      refine ⟨hXic p hp.1 s hs,?_⟩
      change Φ (p.1,s • p.2) ∈ Xj'
      rw [show Φ (p.1,s • p.2) = ((Φ p).1,s • (Φ p).2) from h4c2_f1ContactSymplect_smul _ _ p hs]
      exact hXj'c _ hp.2 s hs
    have hpXi' : p₀ ∈ Xi' := ⟨hp₀Xi,hpXj'⟩
    have hXi'S : Xi' ⊆ Src_i := inter_subset_left.trans hXiS
    have hMapΦ' : MapsTo Φ Xi' Xj' := fun _ hp => hp.2
    let Wseed' := W ∩ Xi'
    let Ωseed' := Θ ∩ Θj
    have hWseed'o : IsOpen Wseed' := hW.inter hXi'o
    have hWseed'c : f1IsConic Wseed' := fun p hp s hs => ⟨hWc p hp.1 s hs,hXi'c p hp.2 s hs⟩
    have hCont' : ContinuousOn (fun p : ℂ × MPt × F1PhasePt => Φi p.1 p.2.1 p.2.2)
        (D ×ˢ Ωseed' ×ˢ Wseed') :=
      hCont.mono (prod_mono Subset.rfl (prod_mono
        (fun _ hp => hΘseed hp.1) (fun _ hp => hWseed' hp.1)))
    have hSeed' (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) R) : Φi a 0 p₀ ∈ Xi' := by
      have he : Φi a 0 p₀ = p₀ := phase_fixed_core 1 G.open_new hp₀Vn
        (hF_i _ ⟨hCD ha,hμ₀,hp₀Vn⟩) (hF_i _ ⟨h0D,hμ₀,hp₀Vn⟩) (hF_i0 a ha)
      exact he.symm ▸ hpXi'
    obtain ⟨Ω',W',hΩ'o,hΩ'0,hΩ's,hW'o,hW'c,hpW',hW'Ws,hMaps_i⟩ :=
      phase_shrink hD (isCompact_closedBall _ _) hCD (hΘ.inter hΘjo) ⟨hμΘ,hΘj0⟩
        hWseed'o hWseed'c ⟨hp₀W,hpXi'⟩ hXi'o hXi'c hCont'
        (phase_scale G.contracted 1) hSeed'
    have hΩ'Θ : Ω' ⊆ Θ := hΩ's.trans inter_subset_left
    have hΩ'j' : Ω' ⊆ Θj := hΩ's.trans inter_subset_right
    have hΩ'j : Ω' ⊆ Ω_j := hΩ'j'.trans hΘjj
    have hW'W : W' ⊆ W := hW'Ws.trans inter_subset_left
    have hW'Xi : W' ⊆ Xi := fun _ hp => (hW'Ws hp).2.1
    have hW'B : W' ⊆ Big_i := hW'W.trans hWBig
    have hMi a (ha : a ∈ A) μ (hμ : μ ∈ Ω') : MapsTo (Φi a μ) W' Xi' :=
      hMaps_i a (hAC ha) μ hμ
    have hMj a (ha : a ∈ A) μ (hμ : μ ∈ Ω') : MapsTo (Ψj a μ) Xj' Y' :=
      fun _ hp => hYt'Y ((hJMap' a ha μ (hΩ'j' hμ)).2.2 hp.2)
    have hΦY' : MapsTo Φ W' Y' := by
      intro p hp
      have h0 : (0 : ℂ) ∈ A := mem_ball_self hR
      have hm := hMj 0 h0 0 hΩ'0 (hMapΦ' ((hW'Ws hp).2))
      change Ψj 0 0 (Φ p) ∈ Y' at hm
      rwa [show Ψj 0 0 (Φ p) = Φ p from contraction_zero K.contracted (-1) 0 _] at hm
    have hLj a (ha : a ∈ A) μ (hμ : μ ∈ Ω') :=
      (hOp_j a ha μ (hΩ'j hμ)).2 Y' Xj' hY'o hY'c hY'Y hXj'o hXj'c hXj'T (hMj a ha μ hμ)
    have hLi a (ha : a ∈ A) μ (hμ : μ ∈ Ω') :=
      (hOp_i a ha μ (hΘi (hΩ'Θ hμ))).1 Xi' W' hXi'o hXi'c hXi'S hW'o hW'c hW'B (hMi a ha μ hμ)
    have hφ' := hOp Xj' Xi' hXj'o hXj'c (inter_subset_left.trans hXjV)
      hXi'o hXi'c (inter_subset_left.trans hXiU) hMapΦ'
    have hFam' := hFam Xj' Xi' hXj'o hXj'c (inter_subset_left.trans hXjPre)
      hXi'o hXi'c (inter_subset_left.trans hXiPre) hMapΦ'
    have hFamC (Dt : Set ℂ) (m : ℤ) (P : ℂ → F1ZSym)
        (hP : f4FamilyIsAnalytic m Dt Xj' P) :
        f4FamilyIsAnalytic m Dt Xi' (fun a => φ (P a)) := by
      have hh := s6Family_comp (g := Prod.fst) hP (hP.1.1.prod ((isOpen_univ : IsOpen (univ : Set MPt))))
        (fun _ _ => analyticAt_fst) (fun _ h => h.1)
      exact s6Family_comp (g := fun a : ℂ => (a,(0 : MPt))) (hFam' _ m _ hh) hP.1.1
        (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ h => ⟨h,mem_univ _⟩)
    refine ⟨Ω',W',hΩ'o,hΩ'0,hΩ'Θ,hW'o,hW'c,hpW',hW'W,
      fun p hp => (hΦY' hp).2,?_,?_⟩
    · intro a ha μ hμ
      have hBase := compose_local (g := Kj a μ) (h := φ) (Φ := Ψj a μ) (Ψ := Φ)
        (Θ := Ψj a μ ∘ Φ) hMapΦ' (fun _ _ => rfl) (hLj a ha μ hμ) hφ'
      have hTot := compose_local (g := φ ∘ Kj a μ) (h := Li a μ) (Φ := Ψj a μ ∘ Φ)
        (Ψ := Φi a μ) (Θ := Ψj a μ ∘ Φ ∘ Φi a μ)
        (hMi a ha μ hμ) (fun _ _ => rfl) hBase (hLi a ha μ hμ)
      exact ⟨fun p hp => (hMj a ha μ hμ (hMapΦ' (hMi a ha μ hμ hp))).2,
        enlarge_local_source hTot hY'o hY'c (fun _ hp => hp.2)⟩
    · intro μ hμ m P hP
      have hP' := restrict_symbol hP hY'o hY'c (show Y' ⊆ N from inter_subset_right)
      have h0laws := hZero μ (hΩ'Θ hμ) Y' W' hY'o hY'c inter_subset_left
        hW'o hW'c (fun _ hp => ⟨hW'W hp,hW'Xi hp⟩) hΦY' m P hP'
      refine ⟨h0laws.1,h0laws.2.2,?_⟩
      have hKFam : f4FamilyIsAnalytic m A Xj' (fun a => Kj a μ P) := by
        apply s6Family_of_local_cover hA hXj'o hXj'c
        intro a ha
        obtain ⟨Nt,hNt,haNt,hNA,hNF⟩ := hFamily_j a ha
        have hConst : f4FamilyIsAnalytic m Ω_j Y' (fun _ => P) := s6Family_const hΩ_j hP'
        have hF := hNF Ω' Y' Xj' m (fun _ => P) hΩ'o hΩ'j hY'o hY'c hY'Y hXj'o hXj'c hXj'T
          (fun s hs ν hn => hMj s (hNA hs) ν hn) hConst
        exact ⟨Nt,hNt,haNt,hNA,s6Family_comp (g := fun s : ℂ => (s,μ)) hF hNt
          (fun _ _ => analyticAt_id.prod analyticAt_const) (fun _ hs => ⟨hs,hμ⟩)⟩
      have hBi' a (ha : a ∈ A) : f1ZIsAnalytic 1 W' (Bi a μ) :=
        restrict_symbol (s6Family_eval hBiFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hΩ'Θ hμ⟩)) hW'o hW'c hW'W
      have hBj' a (ha : a ∈ A) : f1ZIsAnalytic 1 Y' (Bj a μ) :=
        restrict_symbol (s6Family_eval hBjFam (show (a,μ) ∈ A ×ˢ Θ from ⟨ha,hΩ'Θ hμ⟩)) hY'o hY'c hY'Y
      have hLeib := hLeibniz MPt A Ω_i Src_i Big_i H_i Φi Ψi Bi hTube_i
        (fun s _ ν _ z _ _ => hInv_i s ν z) hB_i hBH_i μ (hΘi (hΩ'Θ hμ))
        A Xi' W' (fun a => Li a μ) hA Subset.rfl hXi'o hXi'c hXi'S hW'o hW'c hW'B
        (fun a ha => hMi a ha μ hμ) (fun a ha => hLi a ha μ hμ)
        (fun a ha n F hF => hRaw_i a ha μ (hΘi (hΩ'Θ hμ)) Xi' W' n F
          hXi'o hXi'c hXi'S hW'B (hMi a ha μ hμ) hF)
        (fun a ha n F hF p hp d => hDer_i a ha μ (hΘi (hΩ'Θ hμ)) Xi' n F hXi'o hXi'c hXi'S hF
          p (hW'B hp) (hMi a ha μ hμ hp) d)
      exact compose_fixed_edge_derivative hF1 hF6
        (fun a ha => hLi a ha μ hμ) (fun a ha => hLj a ha μ hμ)
        hφ' hFamC hBi' hBj' (fun n F hF => ⟨(hLeib n F hF).1,(hLeib n F hF).2.2⟩)
        hP' hKFam (fun a ha p hp d => hJDer' a ha μ (hΩ'j' hμ) m P hP' p hp.2 d)

end ProjectiveTwistorEinsteinGerms.Cards
