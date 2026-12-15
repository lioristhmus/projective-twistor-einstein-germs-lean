module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_sky_graph_contraction_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_ops_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1

import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology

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

private theorem speed_analytic {f : ℂ × E × H3ModQ → ℂ} {x}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (h4ContractionSpeedV1 f) x :=
  analyticAt_directional hf _

private theorem analytic_joint_fibre {F : ℂ × E × H3ModQ → ℂ} {a : ℂ} {μ : E}
    {pt : F1PhasePt} (h : AnalyticAt ℂ F (a, μ, h3BaseQ pt)) :
    AnalyticAt ℂ (fun z => F (a, μ, h3BaseQ z)) pt :=
  AnalyticAt.comp (g := F) h (analyticAt_const.prod (analyticAt_const.prod point_angle_analytic))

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

private theorem phase_inverse (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E) (pt : F1PhasePt) :
    h4ContractionPhaseV1 f (-s) a μ (h4ContractionPhaseV1 f s a μ pt) = pt := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1, h3BaseQ]

private theorem phase_zero (f : ℂ × E × H3ModQ → ℂ) (s : ℂ) (μ : E) (pt : F1PhasePt) :
    h4ContractionPhaseV1 f s 0 μ pt = pt := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1, h4ContractionDisplacementV1]

private theorem phase_scale (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E)
    (pt : F1PhasePt) (c : ℂ) :
    h4ContractionPhaseV1 f s a μ (pt.1, c • pt.2) =
      ((h4ContractionPhaseV1 f s a μ pt).1, c • (h4ContractionPhaseV1 f s a μ pt).2) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp [h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem speed_fibre_line {F : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × H3ModQ}
    (h : AnalyticAt ℂ F x) :
    HasDerivAt (fun a : ℂ => F (a, x.2)) (h4ContractionSpeedV1 F x) x.1 := by
  have hline : HasDerivAt (fun a : ℂ => (a, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x.1 hline (Prod.eta x)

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

private theorem momentum_deriv_on_line {F : F1PhasePt → ℂ} {pt : F1PhasePt} {j : Fin 3}
    (h : AnalyticAt ℂ F pt) {d : ℂ}
    (hd : HasDerivAt (fun t : ℂ => F (pt.1, pt.2 + t • Pi.single j 1)) d 0) :
    f1DP j F pt = d := by
  have hl : HasDerivAt (fun t : ℂ => (pt.1, pt.2 + t • Pi.single j 1))
      (0, Pi.single j 1) 0 :=
    (hasDerivAt_const (0 : ℂ) pt.1).prodMk (hasDerivAt_affine_line _ _)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique hd

private theorem base_deriv_on_line {F : F1PhasePt → ℂ} {pt : F1PhasePt} {j : Fin 3}
    (h : AnalyticAt ℂ F pt) {d : ℂ}
    (hd : HasDerivAt (fun t : ℂ => F (pt.1 + t • Pi.single j 1, pt.2)) d 0) :
    f1DY j F pt = d := by
  have hl : HasDerivAt (fun t : ℂ => (pt.1 + t • Pi.single j 1, pt.2))
      (Pi.single j 1, 0) 0 :=
    (hasDerivAt_affine_line _ _).prodMk (hasDerivAt_const (0 : ℂ) pt.2)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique hd

private theorem base_zero_axis (pt : F1PhasePt) (t : ℂ) :
    h3BaseQ (pt.1 + t • Pi.single 0 1, pt.2) = h3BaseQ pt := by
  ext k
  fin_cases k <;> simp [h3BaseQ, Pi.smul_apply, smul_eq_mul]

private theorem base_angular_axis (pt : F1PhasePt) (i : Fin 2) (t : ℂ) :
    h3BaseQ (pt.1 + t • Pi.single i.succ 1, pt.2) = h3BaseQ pt + t • Pi.single i 1 := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [h3BaseQ, Pi.smul_apply, smul_eq_mul]

private theorem phase_poisson {f : ℂ × E × H3ModQ → ℂ}
    {a : ℂ} {μ : E} {pt : F1PhasePt}
    (hf : AnalyticAt ℂ f (a, μ, h3BaseQ pt)) (hf0 : AnalyticAt ℂ f (0, μ, h3BaseQ pt))
    (i : Fin 3) :
    let Φ := h4ContractionPhaseV1 f 1
    let H := fun z : F1PhasePt => h4ContractionSpeedV1 f (a, μ, h3BaseQ z) * z.2 0
    HasDerivAt (fun τ => (Φ τ μ pt).1 i) (f1Poisson H (fun w => (Φ a μ w).1 i) pt) a ∧
    HasDerivAt (fun τ => (Φ τ μ pt).2 i) (f1Poisson H (fun w => (Φ a μ w).2 i) pt) a := by
  let Φ := h4ContractionPhaseV1 f 1
  let v := h4ContractionSpeedV1 f (a, μ, h3BaseQ pt)
  let vq := fun j => h4ContractionAngularV1 (h4ContractionSpeedV1 f) j (a, μ, h3BaseQ pt)
  let H := fun z : F1PhasePt => h4ContractionSpeedV1 f (a, μ, h3BaseQ z) * z.2 0
  have hMom0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) pt :=
    AnalyticAt.comp (g := (fun y : F1Coord => y 0)) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt _) analyticAt_snd
  have hH : AnalyticAt ℂ H pt := (analytic_joint_fibre (speed_analytic hf)).mul hMom0
  have hΦ : AnalyticAt ℂ (Φ a μ) pt :=
    AnalyticAt.comp (f := fun z : F1PhasePt => (a, μ, z))
      (phase_analytic hf hf0 1) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hY (k : Fin 3) : AnalyticAt ℂ (fun z => (Φ a μ z).1 k) pt :=
    AnalyticAt.comp (g := (fun y : F1Coord => y k)) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt _)
      (AnalyticAt.comp (g := Prod.fst) analyticAt_fst hΦ)
  have hP (k : Fin 3) : AnalyticAt ℂ (fun z => (Φ a μ z).2 k) pt :=
    AnalyticAt.comp (g := (fun y : F1Coord => y k)) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt _)
      (AnalyticAt.comp (g := Prod.snd) analyticAt_snd hΦ)
  have hDP_H (j : Fin 3) : f1DP j H pt = v * (Pi.single j (1 : ℂ) : F1Coord) 0 := by
    apply momentum_deriv_on_line hH
    simpa [H, v, h3BaseQ, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single j (1 : ℂ) : F1Coord) 0)).const_add
        (pt.2 0)).const_mul v
  have hDY_H0 : f1DY 0 H pt = 0 := by
    apply base_deriv_on_line hH
    simpa only [H, base_zero_axis] using (hasDerivAt_const (0 : ℂ) (H pt))
  have hDY_H (j : Fin 2) : f1DY j.succ H pt = vq j * pt.2 0 := by
    apply base_deriv_on_line hH
    simpa only [H, base_angular_axis, vq] using
      (graph_axis_line (speed_analytic hf) j).mul_const (pt.2 0)
  have hDP_Y (j k : Fin 3) : f1DP j (fun w => (Φ a μ w).1 k) pt = 0 := by
    apply momentum_deriv_on_line (hY k)
    simpa only [Φ, h4ContractionPhaseV1, h3BaseQ] using
      (hasDerivAt_const (0 : ℂ) ((Φ a μ pt).1 k))
  have hDY_Y (k : Fin 3) : f1DY 0 (fun w => (Φ a μ w).1 k) pt =
      (Pi.single 0 (1 : ℂ) : F1Coord) k := by
    apply base_deriv_on_line (hY k)
    fin_cases k
    · simpa [Φ, h4ContractionPhaseV1, base_zero_axis, Pi.smul_apply, smul_eq_mul, add_assoc,
        add_left_comm, add_comm] using
        (hasDerivAt_id (0 : ℂ)).const_add ((Φ a μ pt).1 0)
    · simpa [Φ, h4ContractionPhaseV1, Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_const (0 : ℂ) (pt.1 1))
    · simpa [Φ, h4ContractionPhaseV1, Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_const (0 : ℂ) (pt.1 2))
  have hDY_P (k : Fin 3) : f1DY 0 (fun w => (Φ a μ w).2 k) pt = 0 := by
    apply base_deriv_on_line (hP k)
    simpa only [Φ, h4ContractionPhaseV1, base_zero_axis] using
      (hasDerivAt_const (0 : ℂ) ((Φ a μ pt).2 k))
  have hDP_P (j : Fin 2) (k : Fin 3) :
      f1DP j.succ (fun w => (Φ a μ w).2 k) pt = (Pi.single j.succ (1 : ℂ) : F1Coord) k := by
    apply momentum_deriv_on_line (hP k)
    fin_cases j <;> fin_cases k <;>
      simp [Φ, h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul,
        sub_eq_add_neg, add_assoc, add_comm] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_id (0 : ℂ)
  have hPoissonY : f1Poisson H (fun w => (Φ a μ w).1 i) pt =
      v * (Pi.single 0 (1 : ℂ) : F1Coord) i := by
    simp [f1Poisson, Fin.sum_univ_three, hDP_Y, hDP_H, hDY_Y]
  have hPoissonP : f1Poisson H (fun w => (Φ a μ w).2 i) pt =
      -(vq 0 * pt.2 0 * (Pi.single 1 (1 : ℂ) : F1Coord) i) -
        vq 1 * pt.2 0 * (Pi.single 2 (1 : ℂ) : F1Coord) i := by
    have h1 := hDY_H 0
    have h2 := hDY_H 1
    have hp1 := hDP_P 0 i
    have hp2 := hDP_P 1 i
    change f1DY 1 H pt = _ at h1
    change f1DY 2 H pt = _ at h2
    change f1DP 1 _ pt = _ at hp1
    change f1DP 2 _ pt = _ at hp2
    simp [f1Poisson, Fin.sum_univ_three, hDP_H, hDY_H0, hDY_P, h1, h2, hp1, hp2]
    ring
  have htime (j : Fin 2) :
      HasDerivAt (fun τ => h4ContractionAngularV1 f j (τ, μ, h3BaseQ pt)) (vq j) a := by
    have hs := speed_fibre_line (angular_analytic hf j)
    have he : h4ContractionSpeedV1 (h4ContractionAngularV1 f j) (a, μ, h3BaseQ pt) = vq j :=
      directional_commute hf (1, 0, 0) (0, 0, Pi.single j 1)
    rwa [he] at hs
  change HasDerivAt (fun τ => (Φ τ μ pt).1 i) (f1Poisson H _ pt) a ∧
    HasDerivAt (fun τ => (Φ τ μ pt).2 i) (f1Poisson H _ pt) a
  rw [hPoissonY, hPoissonP]
  constructor
  · fin_cases i
    · simpa [Φ, h4ContractionPhaseV1, h4ContractionDisplacementV1, v] using
        ((speed_fibre_line hf).sub_const (f (0, μ, h3BaseQ pt))).const_add (pt.1 0)
    · simpa [Φ, h4ContractionPhaseV1] using (hasDerivAt_const a (pt.1 1))
    · simpa [Φ, h4ContractionPhaseV1] using (hasDerivAt_const a (pt.1 2))
  · fin_cases i
    · simpa [Φ, h4ContractionPhaseV1] using (hasDerivAt_const a (pt.2 0))
    · simpa [Φ, h4ContractionPhaseV1, mul_comm] using
        (((htime 0).sub_const (h4ContractionAngularV1 f 0 (0, μ, h3BaseQ pt))).const_mul
          (pt.2 0)).const_sub (pt.2 1)
    · simpa [Φ, h4ContractionPhaseV1, mul_comm] using
        (((htime 1).sub_const (h4ContractionAngularV1 f 1 (0, μ, h3BaseQ pt))).const_mul
          (pt.2 0)).const_sub (pt.2 2)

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

private theorem speed_gen_family
    {D : Set ℂ} {Ω : Set E} {U : Set F1PhasePt}
    {f : ℂ × E × H3ModQ → ℂ} (hO : IsOpen (D ×ˢ Ω)) (hU : IsOpen U) (hUc : f1IsConic U)
    (hAn : ∀ a ∈ D, ∀ μ ∈ Ω, ∀ pt ∈ U, AnalyticAt ℂ f (a, μ, h3BaseQ pt)) :
    f4FamilyIsAnalytic 1 (D ×ˢ Ω) U
      (fun x : ℂ × E => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (x.1, x.2, q))) := by
  let B := fun x : ℂ × E => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (x.1, x.2, q))
  let H := fun x : (ℂ × E) × F1PhasePt =>
    h4ContractionSpeedV1 f (x.1.1, x.1.2, h3BaseQ x.2) * x.2.2 0
  have hH : AnalyticOnNhd ℂ H ((D ×ˢ Ω) ×ˢ U) := by
    intro x hx
    have hMap : AnalyticAt ℂ (fun w : (ℂ × E) × F1PhasePt => (w.1.1, w.1.2, w.2)) x :=
      (AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_fst).prod
        ((AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_fst).prod analyticAt_snd)
    have hz : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        h4ContractionSpeedV1 f (w.1, w.2.1, h3BaseQ w.2.2)) (x.1.1, x.1.2, x.2) :=
      AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, h3BaseQ w.2.2))
        (g := h4ContractionSpeedV1 f) (speed_analytic (hAn _ hx.1.1 _ hx.1.2 _ hx.2)) graph_joint_input
    exact AnalyticAt.comp (f := fun w : (ℂ × E) × F1PhasePt => (w.1.1, w.1.2, w.2))
      (hz.mul (coordinate_analytic 0).2) hMap
  have hcoeff (r : ℕ) (x : ℂ × E) (pt : F1PhasePt) :
      B x (1 - (r : ℤ)) pt.1 pt.2 = if r = 0 then H (x, pt) else 0 := by
    simp [B, H, h3FlattenGen, f1OfDrop, f1DropQ0,
      show (1 : ℤ) - (r : ℤ) ≤ 1 by omega]
  refine ⟨⟨hO, hU, hUc, ?_, ?_⟩, ?_⟩
  · intro x _ d hd pt _
    simp [h3FlattenGen, f1OfDrop, not_le.mpr hd]
  · intro r
    refine ⟨?_, ?_⟩
    · change AnalyticOnNhd ℂ (fun z : (ℂ × E) × F1PhasePt =>
        B z.1 (1 - (r : ℤ)) z.2.1 z.2.2) ((D ×ˢ Ω) ×ˢ U)
      have he : (fun z : (ℂ × E) × F1PhasePt => B z.1 (1 - (r : ℤ)) z.2.1 z.2.2) =
          fun z => if r = 0 then H z else 0 := funext (fun z => hcoeff r z.1 z.2)
      rw [he]
      by_cases hr : r = 0
      · simpa only [hr, ite_true] using hH
      · simpa only [hr, ite_false] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : (ℂ × E) × F1PhasePt => (0 : ℂ))
            ((D ×ˢ Ω) ×ˢ U))
    · intro x _ pt _ c _
      change B x (1 - (r : ℤ)) pt.1 (c • pt.2) =
        c ^ (1 - (r : ℤ)) * B x (1 - (r : ℤ)) pt.1 pt.2
      rw [hcoeff r x (pt.1, c • pt.2), hcoeff r x pt]
      by_cases hr : r = 0
      · subst hr
        simp [H, h3BaseQ, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [hr]
  · intro S K hS hSD hK hKU
    have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S ×ˢ K, ‖H x‖ ≤ M := by
      by_cases he : (S ×ˢ K).Nonempty
      · obtain ⟨x, _, hx⟩ := (hS.prod hK).exists_isMaxOn he
          (hH.continuousOn.mono (prod_mono hSD hKU)).norm
        exact ⟨‖H x‖, norm_nonneg _, hx⟩
      · exact ⟨0, le_rfl, fun x hx => (he ⟨x, hx⟩).elim⟩
    obtain ⟨M, hM, hb⟩ := hM
    refine ⟨M, 1, hM, one_pos, fun x hx => ⟨hM, one_pos, fun r pt hp => ?_⟩⟩
    change ‖B x (1 - (r : ℤ)) pt.1 pt.2‖ ≤ M * 1 ^ r * (r.factorial : ℝ)
    rw [hcoeff r x pt]
    by_cases hr : r = 0
    · subst hr
      simpa using hb (x, pt) ⟨hx, hp⟩
    · simp only [hr, ite_false, norm_zero]
      positivity

theorem S_h_4c2c_sky_graph_contraction_transport_v1_v1
    (hOps : T_f_4_transport_ops_v1) (hInv : T_f_4_transport_inv_v1)
    (hH3 : T_h_3_complete_point_objects_v1) : T_h_4c2c_sky_graph_contraction_transport_v1 := by
  intro E _ _ _ R D Ω μ₀ V f U pt₀ Dₐ Φ Ψ H B L LInv hR hCD hD hΩ hμ₀ hV hAn hStation
    hU hUc hSector hpt₀ hq₀
  let C := closedBall (0 : ℂ) R
  have h0a : (0 : ℂ) ∈ Dₐ := mem_ball_self hR
  have haC : Dₐ ⊆ C := ball_subset_closedBall
  have h0D : (0 : ℂ) ∈ D := hCD (haC h0a)
  let Big := U ∩ h3BaseQ ⁻¹' V
  have hBo : IsOpen Big := hU.inter
    (hV.preimage (continuous_iff_continuousAt.mpr fun _ => point_angle_analytic.continuousAt))
  have hBc : f1IsConic Big := fun pt hpt c hc => ⟨hUc pt hpt.1 c hc, hpt.2⟩
  have hpB : pt₀ ∈ Big := ⟨hpt₀, hq₀⟩
  have hPhi : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2)
      (D ×ˢ Ω ×ˢ Big) := fun x hx => phase_analytic
      (hAn _ ⟨hx.1, hx.2.1, hx.2.2.2⟩) (hAn _ ⟨h0D, hx.2.1, hx.2.2.2⟩) 1
  have hPsi : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2)
      (D ×ˢ Ω ×ˢ Big) := fun x hx => phase_analytic
      (hAn _ ⟨hx.1, hx.2.1, hx.2.2.2⟩) (hAn _ ⟨h0D, hx.2.1, hx.2.2.2⟩) (-1)
  have hSeed (s a : ℂ) (ha : a ∈ C) : h4ContractionPhaseV1 f s a μ₀ pt₀ = pt₀ :=
    phase_fixed_core s hV hq₀ (hAn _ ⟨hCD ha, hμ₀, hq₀⟩) (hAn _ ⟨h0D, hμ₀, hq₀⟩) (hStation a ha)
  have hShrink (s : ℂ) {W : Set F1PhasePt} (hWo : IsOpen W) (hWc : f1IsConic W)
      (hpW : pt₀ ∈ W) (hWB : W ⊆ Big) :
      ∃ Ω' W', IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen W' ∧ f1IsConic W' ∧
        pt₀ ∈ W' ∧ W' ⊆ W ∧
        ∀ a ∈ C, ∀ μ ∈ Ω', Set.MapsTo (h4ContractionPhaseV1 f s a μ) W' W := by
    have hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt =>
        h4ContractionPhaseV1 f s x.1 x.2.1 x.2.2) (D ×ˢ Ω ×ˢ W) := by
      apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
      intro x hx
      exact phase_analytic (hAn _ ⟨hx.1, hx.2.1, (hWB hx.2.2).2⟩)
        (hAn _ ⟨h0D, hx.2.1, (hWB hx.2.2).2⟩) s
    exact phase_shrink hD (isCompact_closedBall _ _) hCD hΩ hμ₀ hWo hWc hpW hWo hWc
      hCont (phase_scale f s) (fun a ha => (hSeed s a ha).symm ▸ hpW)
  obtain ⟨Ωs, Src, hΩso, hμs, hΩs, hSo, hSc, hpS, hSB, hMapS⟩ :=
    hShrink (-1) hBo hBc hpB Subset.rfl
  obtain ⟨Ωt, Tgt, hΩto, hμt, _, hTo, hTc, hpT, hTS, hMapT⟩ :=
    hShrink 1 hSo hSc hpS hSB
  obtain ⟨Ωr, Rev, hΩro, hμr, _, hRo, hRc, hpR, hRT, hMapR⟩ :=
    hShrink (-1) hTo hTc hpT (hTS.trans hSB)
  obtain ⟨Ωi, Inv, hΩio, hμi, _, hIo, hIc, hpI, hIR, hMapI⟩ :=
    hShrink 1 hRo hRc hpR (hRT.trans (hTS.trans hSB))
  let Ω' := Ωs ∩ (Ωt ∩ (Ωr ∩ Ωi))
  have hΩ'o : IsOpen Ω' := hΩso.inter (hΩto.inter (hΩro.inter hΩio))
  have hΩ' : Ω' ⊆ Ω := fun _ hx => hΩs hx.1
  have hAnB (a : ℂ) (ha : a ∈ Dₐ) (μ : E) (hμ : μ ∈ Ω') (pt : F1PhasePt) (hp : pt ∈ Big) :
      AnalyticAt ℂ f (a, μ, h3BaseQ pt) :=
    hAn _ ⟨hCD (haC ha), hΩ' hμ, hp.2⟩
  have hH : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2)
      (Dₐ ×ˢ Ω' ×ˢ Big) := by
    intro x hx
    exact (AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, h3BaseQ w.2.2))
      (g := h4ContractionSpeedV1 f) (speed_analytic (hAnB _ hx.1 _ hx.2.1 _ hx.2.2)) graph_joint_input).mul
      (coordinate_analytic 0).2
  have hHH (a : ℂ) (μ : E) : f1IsHomog 1 Big (H a μ) := by
    intro pt _ c _
    simp [H, h3BaseQ, Pi.smul_apply, smul_eq_mul]
    ring
  have hStar : f4IsStarTimeDom Dₐ := by
    refine ⟨isOpen_ball, h0a, ?_⟩
    intro t ht σ hσ
    change (σ : ℂ) * t ∈ ball (0 : ℂ) R
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    have ht' : ‖t‖ < R := by
      change t ∈ ball (0 : ℂ) R at ht
      simpa only [mem_ball, dist_zero_right] using ht
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans_lt ht'
  have hFlow : f4IsClassicalTubeFlow Dₐ Ω' Src Tgt Big H Φ Ψ := by
    refine ⟨hStar, hΩ'o, hSo, hSc, hTo, hTc, hBo, hBc, hTS.trans hSB, hH,
      fun a _ μ _ => hHH a μ,
      hPhi.mono (prod_mono (haC.trans hCD) (prod_mono hΩ' Subset.rfl)),
      hPsi.mono (prod_mono (haC.trans hCD) (prod_mono hΩ' hSB)), ?_, ?_,
      fun μ _ pt _ => phase_zero f 1 μ pt,
      fun μ _ pt _ => phase_zero f (-1) μ pt,
      fun a _ μ _ pt _ c _ => phase_scale f 1 a μ pt c,
      fun a _ μ _ pt _ c _ => phase_scale f (-1) a μ pt c, ?_⟩
    · intro a ha μ hm pt hp
      exact ⟨hMapT a (haC ha) μ hm.2.1 hp, phase_inverse f 1 a μ pt⟩
    · intro a ha μ hm pt hp
      exact ⟨hMapS a (haC ha) μ hm.1 hp, by simpa only [neg_neg] using phase_inverse f (-1) a μ pt⟩
    · intro a ha μ hm pt hp i
      exact phase_poisson (hAnB a ha μ hm pt hp) (hAnB 0 h0a μ hm pt hp) i
  have hB := speed_gen_family (f := f) (isOpen_ball.prod hΩ'o) hBo hBc hAnB
  have hBH : ∀ a ∈ Dₐ, ∀ μ ∈ Ω', ∀ pt ∈ Big, f1Principal 1 (B a μ) pt = H a μ pt := by
    intro a _ μ _ pt _
    simp [B, H, h3FlattenGen, f1Principal, f1OfDrop, f1DropQ0]
  have hSkew : ∀ a ∈ Dₐ, ∀ μ ∈ Ω',
      f1ZEqOn Big (f1ZAdjoint 1 (B a μ)) (f1ZSmul (-1) (B a μ)) := by
    intro a ha μ hm
    let sl := fun q => f (a, μ, q)
    let ds := fun q => -h4ContractionSpeedV1 f (a, μ, q)
    have hf (q : H3ModQ) (hq : q ∈ V) := hAn (a, μ, q) ⟨hCD (haC ha), hΩ' hm, hq⟩
    have hin (q : H3ModQ) :
        AnalyticAt ℂ (fun q' : H3ModQ => (a, μ, q')) q :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    have hs : AnalyticOnNhd ℂ sl V := fun q hq =>
      AnalyticAt.comp (f := fun q' : H3ModQ => (a, μ, q')) (g := f) (hf q hq) (hin q)
    have hd : AnalyticOnNhd ℂ ds V := fun q hq =>
      (AnalyticAt.comp (f := fun q' : H3ModQ => (a, μ, q'))
        (g := h4ContractionSpeedV1 f) (speed_analytic (hf q hq)) (hin q)).neg
    exact (hH3.2.2.2.2.2.2.1.1 V sl ds Big hV hBo hBc
      (inter_subset_left.trans hSector) hs hd (fun _ hp => hp.2)).2.2.2.1
  have hOp := (hOps E Dₐ Ω' Src Tgt Big H Φ Ψ B hFlow hB hBH).2.1
  have hReverse := (hInv.1 E Dₐ Ω' Src Tgt Big H Φ Ψ B hFlow hB hBH).2
  refine ⟨Ω', Big, Src, Tgt, Rev, Inv, hΩ'o, ⟨hμs, hμt, hμr, hμi⟩, hΩ', ?_,
    hIR, hRT, hTS, hSB, inter_subset_left, ?_, hFlow, hB, hBH, hSkew, ?_, ?_, ?_⟩
  · intro W hW
    simp only [mem_insert_iff, mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl
    exacts [⟨hBo, hBc, hpB⟩, ⟨hSo, hSc, hpS⟩, ⟨hTo, hTc, hpT⟩,
      ⟨hRo, hRc, hpR⟩, ⟨hIo, hIc, hpI⟩]
  · exact fun a ha μ hm => ⟨hMapR a (haC ha) μ hm.2.2.1, hMapI a (haC ha) μ hm.2.2.2⟩
  · intro m P hP
    obtain ⟨hA, hZ, hPrincipal, hODE⟩ := hOp m P hP
    exact ⟨hA, fun μ hm => hZ μ hm hTS, hPrincipal, hODE⟩
  · intro a ha μ hm m P hP
    exact hReverse.1 m a μ Rev P ha hm hRo hRc (hRT.trans hTS)
      (hMapR a (haC ha) μ hm.2.2.1) hP
  · intro a ha μ hm m P hP
    exact hReverse.2 m a μ Rev Inv P ha hm hRo hRc (hRT.trans hTS) hIo hIc (hIR.trans hRT)
      (hMapR a (haC ha) μ hm.2.2.1) (hMapI a (haC ha) μ hm.2.2.2) hP

end ProjectiveTwistorEinsteinGerms.Cards

end
