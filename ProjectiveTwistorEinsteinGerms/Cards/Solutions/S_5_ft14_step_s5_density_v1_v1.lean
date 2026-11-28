module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_hessian_primitive_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_to_metric_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

private class FT14S5DenCtx : Prop where
  u1 : T_5_2_nine_grid_right_inverse
  u2 : T_5_flat_charts_cocycle
  u3 : T_5_jet_coeff_basic
  u4 : T_5_jet_lift
  u5 : T_6_amp_coeff_spatial_deriv
  u6 : T_6_jet_coeff_trunc_formula
  u7 : T_6_jet_trunc_lift
  u8 : T_6_jet_trunc_residue
  u9 : T_6_jet_trunc_ring_hom
  u10 : T_6_jet_trunc_truncate
  u11 : T_holo_osgood
  u12 : T_5_ft13_linearized_curvature_v1
  u13 : T_5_ft13_hessian_primitive_v1
  u14 : T_5_ft13_contact_to_metric_v1

private abbrev C_5_2_nine_grid_right_inverse [h : FT14S5DenCtx] : T_5_2_nine_grid_right_inverse := h.u1
private abbrev C_5_flat_charts_cocycle [h : FT14S5DenCtx] : T_5_flat_charts_cocycle := h.u2
private abbrev C_5_jet_coeff_basic [h : FT14S5DenCtx] : T_5_jet_coeff_basic := h.u3
private abbrev C_5_jet_lift [h : FT14S5DenCtx] : T_5_jet_lift := h.u4
private abbrev C_6_amp_coeff_spatial_deriv [h : FT14S5DenCtx] : T_6_amp_coeff_spatial_deriv := h.u5
private abbrev C_6_jet_coeff_trunc_formula [h : FT14S5DenCtx] : T_6_jet_coeff_trunc_formula := h.u6
private abbrev C_6_jet_trunc_lift [h : FT14S5DenCtx] : T_6_jet_trunc_lift := h.u7
private abbrev C_6_jet_trunc_residue [h : FT14S5DenCtx] : T_6_jet_trunc_residue := h.u8
private abbrev C_6_jet_trunc_ring_hom [h : FT14S5DenCtx] : T_6_jet_trunc_ring_hom := h.u9
private abbrev C_6_jet_trunc_truncate [h : FT14S5DenCtx] : T_6_jet_trunc_truncate := h.u10
private abbrev C_holo_osgood [h : FT14S5DenCtx] : T_holo_osgood := h.u11
private abbrev ft13_linearized_curvature_shift [h : FT14S5DenCtx] {U : Set MPt} := h.u12.1 (U := U)
private abbrev ft13_conformal_metric_shift [h : FT14S5DenCtx] {U : Set MPt} {N : ℕ} {d₁ d₂ : ℂ → MPt → ℂ} {A₁ A₂ : ℂ → MetricField} := h.u12.2.1 (U := U) (N := N) (d₁ := d₁) (d₂ := d₂) (A₁ := A₁) (A₂ := A₂)
private abbrev ft13_pure_conformal_curvature_shift [h : FT14S5DenCtx] {U : Set MPt} := h.u12.2.2.1 (U := U)
private abbrev ft13_analytic_hess0_primitive [h : FT14S5DenCtx] {ρ : ℝ} := h.u13.2.2.2.2.2.2.2.2.2.2.2.2.1 (ρ := ρ)
private abbrev ft14_symbol_obstruction_of_mk [h : FT14S5DenCtx] {m : ℕ} := h.u14.2.2.2.1 (m := m)


/-! ## Part 0: Lightweight jet-truncation & stage-residue helpers (no `FT14StepJetCalculus` import) -/

private theorem ft14mh_jetLift_zero [FT14S5DenCtx] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm

private theorem ft14mh_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := fun n => by
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft14mh_jetTrunc_const [FT14S5DenCtx] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private theorem ft14mh_jetTrunc_zero [FT14S5DenCtx] (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [ft14mh_jetTrunc_const, map_zero]

private theorem ft14mh_jetTrunc_one [FT14S5DenCtx] (M : ℕ) : jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 := by
  rw [ft14mh_jetTrunc_const, map_one]

private theorem ft14mh_jetTrunc_add [FT14S5DenCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).1

private theorem ft14mh_jetTrunc_mul [FT14S5DenCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1

private theorem ft14mh_jetTrunc_neg [FT14S5DenCtx] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have e : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun _ => by ring
  rw [e, ft14mh_jetTrunc_mul M analyticAt_const hf, ft14mh_jetTrunc_const, map_neg, map_one,
    neg_one_mul]

private theorem ft14mh_jetTrunc_sub [FT14S5DenCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have e : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [e, ft14mh_jetTrunc_add M hf hg.fun_neg, ft14mh_jetTrunc_neg M hg, sub_eq_add_neg]

private theorem ft14mh_jetTrunc_sum [FT14S5DenCtx] (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ft14mh_jetTrunc_zero M
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun ε => ∑ b ∈ s, f b ε) 0 :=
      Finset.analyticAt_fun_sum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have e : (fun ε => ∑ b ∈ insert a s, f b ε) = fun ε => f a ε + ∑ b ∈ s, f b ε :=
      funext fun ε => Finset.sum_insert ha
    rw [e, ft14mh_jetTrunc_add M hfa hfs, Finset.sum_insert ha,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem ft14mh_jetTrunc_inv_mul [FT14S5DenCtx] (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    jetTrunc M (fun ε => (f ε)⁻¹) * jetTrunc M f = 1 ∧
    jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹) = 1 := by
  have hfi : AnalyticAt ℂ (fun ε => (f ε)⁻¹) 0 := hf.fun_inv hf0
  have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε ≠ 0 := hf.continuousAt.eventually_ne hf0
  refine ⟨?_, ?_⟩
  · rw [← ft14mh_jetTrunc_mul M hfi hf, ← ft14mh_jetTrunc_one M]
    exact ft14mh_jetTrunc_congr M (hev.mono fun ε hε => inv_mul_cancel₀ hε)
  · rw [← ft14mh_jetTrunc_mul M hf hfi, ← ft14mh_jetTrunc_one M]
    exact ft14mh_jetTrunc_congr M (hev.mono fun ε hε => mul_inv_cancel₀ hε)

private theorem ft14mh_jetTrunc_inv_congr [FT14S5DenCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hf0 : f 0 ≠ 0) (heq : jetTrunc M f = jetTrunc M g) :
    jetTrunc M (fun ε => (f ε)⁻¹) = jetTrunc M (fun ε => (g ε)⁻¹) := by
  have hg0 : g 0 ≠ 0 := by
    have hr := congrArg (residue M) heq
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    rwa [← hr]
  have h1 := (ft14mh_jetTrunc_inv_mul M hf hf0).2
  have h2 := (ft14mh_jetTrunc_inv_mul M hg hg0).1
  rw [← heq] at h2
  calc jetTrunc M (fun ε => (f ε)⁻¹)
      = 1 * jetTrunc M (fun ε => (f ε)⁻¹) := (one_mul _).symm
    _ = (jetTrunc M (fun ε => (g ε)⁻¹) * jetTrunc M f) * jetTrunc M (fun ε => (f ε)⁻¹) := by rw [h2]
    _ = jetTrunc M (fun ε => (g ε)⁻¹) * (jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹)) := mul_assoc _ _ _
    _ = jetTrunc M (fun ε => (g ε)⁻¹) * 1 := by rw [h1]
    _ = jetTrunc M (fun ε => (g ε)⁻¹) := mul_one _

private theorem ft14mh_jetTrunc_div [FT14S5DenCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹) := by
  have e : (fun ε => f ε / g ε) = fun ε => f ε * (g ε)⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [e]
  exact ft14mh_jetTrunc_mul M hf (hg.fun_inv hg0)

private theorem ft14mh_jetTrunc_eq_iff [FT14S5DenCtx] (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k := by
  constructor
  · intro h k hk
    have h1 := C_6_jet_coeff_trunc_formula M f k
    have h2 := C_6_jet_coeff_trunc_formula M g k
    rw [h] at h1
    have h12 := h1.symm.trans h2
    simpa only [hk, ↓reduceIte] using h12
  · intro h
    apply (C_5_jet_coeff_basic M).2.2.2.2.2
    intro k hk
    rw [C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula]
    simp only [hk, ↓reduceIte]
    exact h k hk

private theorem ft14mh_jetTrunc_eq_zero_iff [FT14S5DenCtx] (M : ℕ) (f : ℂ → ℂ) :
    jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 := by
  rw [← ft14mh_jetTrunc_zero M, ft14mh_jetTrunc_eq_iff]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  have h0 : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
    have hc := C_6_jet_coeff_trunc_formula k (fun _ : ℂ => (0 : ℂ)) k
    rw [ft14mh_jetTrunc_zero] at hc
    have hz : jetCoeff k (0 : JetAlgebra k) k = 0 := by
      have hb := (C_5_jet_coeff_basic k).2.2.2.1 0 k
      rw [map_zero] at hb
      simpa using hb
    rw [hz] at hc
    simpa only [le_refl, ↓reduceIte] using hc.symm
  rw [h0]

private theorem ft14mh_jetTrunc_fderiv_zero [FT14S5DenCtx] {ι : Type} [Fintype ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ) (hH : AnalyticAt ℂ H (0, y₀))
    (h0 : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) (w : ι → ℂ) :
    ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0 := by
  have hev_eq : ∀ᶠ p : ℂ × (ι → ℂ) in 𝓝 ((0 : ℂ), y₀),
      jetTrunc M (fun ε => H (ε, p.2)) = 0 :=
    (continuous_snd : Continuous (Prod.snd : ℂ × (ι → ℂ) → (ι → ℂ))).continuousAt.eventually
      (p := fun y => jetTrunc M (fun ε => H (ε, y)) = 0) h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hH.eventually_analyticAt.and hev_eq)
  have hHA : AnalyticOnNhd ℂ H (ball (0 : ℂ) δ ×ˢ ball y₀ δ) := fun p hp =>
    (hball (by rw [← ball_prod_same]; exact hp)).1
  have hDH := (C_6_amp_coeff_spatial_deriv (ι → ℂ) (ball y₀ δ) δ H isOpen_ball hδ hHA).2
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun y hy => ?_
  rw [ft14mh_jetTrunc_eq_zero_iff]
  intro k hk
  have hcoeff_eq : (fun u => ampTaylorCoeff (fun ε => H (ε, u)) k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu => ?_
    have hju := (hball (show ((0 : ℂ), u) ∈ ball ((0 : ℂ), y₀) δ by
      rw [← ball_prod_same]
      exact Set.mk_mem_prod (mem_ball_self hδ) hu)).2
    exact (ft14mh_jetTrunc_eq_zero_iff M _).1 hju k hk
  have hd := hDH k 1 y hy (fun _ => w)
  simp only [iteratedFDeriv_one_apply] at hd
  have hfd0 : fderiv ℂ (fun u => ampTaylorCoeff (fun ε => H (ε, u)) k) y w = 0 := by
    rw [hcoeff_eq.fderiv_eq (𝕜 := ℂ), (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) y).fderiv]
    rfl
  have hev_fd : (fun ε => fderiv ℂ H (ε, y) (0, w)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun u => H (ε, u)) y w := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
    have hcomp := (hHA (ε, y) (Set.mk_mem_prod hε hy)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℂ) ε y).prodMk (hasFDerivAt_id y))
    have hfd_eq : fderiv ℂ (fun u => H (ε, u)) y = _ := hcomp.fderiv
    dsimp only
    rw [hfd_eq]
    rfl
  have hteq : ampTaylorCoeff (fun ε => fderiv ℂ H (ε, y) (0, w)) k =
      ampTaylorCoeff (fun ε => fderiv ℂ (fun u => H (ε, u)) y w) k := by
    show ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1) =
      ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k _ 0 (fun _ => 1)
    rw [(hev_fd.iteratedFDeriv ℂ k).eq_of_nhds]
  rw [hteq, ← hd, hfd0]

private theorem ft14mh_trialMetricOfGraph_symm (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt)
    (a b : Index) :
    trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a := by
  have hunpack : ∀ u : Fin 10 → ℂ, (trialUnpack u)ᵀ = trialUnpack u := fun u => by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    rw [Matrix.transpose_apply]
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [trialUnpack, trialMetricSpinIndex]
  have htr : (trialMetricOfGraph f ε x)ᵀ = trialMetricOfGraph f ε x := by
    unfold trialMetricOfGraph
    rw [Matrix.transpose_nonsing_inv, hunpack]
  exact congrFun (congrFun htr b) a

private theorem ft14mh_stage_point_residue [FT14S5DenCtx] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r) (hann : FT4OverlapInAnnulus C r) :
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z := by
  have hres_log : ∀ (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra (N + 1)) (w : P9Pt),
      residue (N + 1) (generationLogAction (N + 1) h f w) = 0 := fun h f w => by
    unfold generationLogAction
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  have hres_pt : ∀ (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 5),
      residue (N + 1) (generationPointFromLog (N + 1) h i j z q) = k5Transition i j z q :=
    fun h i j z q => by
      unfold generationPointFromLog
      rw [map_sum, Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range (N + 1),
          residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1))
            (((-1 : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) *
            ((generationLogAction (N + 1) h)^[k + 1]) (fun w => algebraMap ℂ _ (w q))
              (k5Transition i j z)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [map_mul, Function.iterate_succ_apply', hres_log, mul_zero]
      rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, map_one, one_mul]
      simpa using (residue (N + 1)).commutes (k5Transition i j z q)
  have hov : ∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j := by
    intro i j z hz
    obtain ⟨a2, a4⟩ := hann i j z hz
    have hr0 : (0 : ℝ) < r⁻¹ := inv_pos.2 (by linarith)
    exact ⟨fun hne1 => norm_pos_iff.1 (hr0.trans (a4 hne1)),
      fun hne2 => norm_pos_iff.1 (hr0.trans (a2 hne2))⟩
  refine ⟨hov, fun i j z hz => ?_⟩
  obtain ⟨-, hopen, hdiag, -, -, hinv, -⟩ := hfin
  have hres_eq : ∀ u : P9Pt, ft4PolyTransition C.point 0 i j u =
      fun q => residue (N + 1) (C.point i j u q) :=
    fun u => funext fun q => ft14mh_jetLift_zero (N + 1) _
  rw [hres_eq z]
  by_cases hij : i = j
  · subst hij
    funext q
    rw [(hdiag i).2 z ((hopen i i).2 hz) q]
    have htr : k5Transition i i z = z := by unfold k5Transition; simp
    rw [htr]
    simpa using (residue (N + 1)).commutes (z q)
  · by_cases hpi : P.independent i j
    · funext q
      rw [hind i j hpi z hz q, hres_pt]
    · have hpji : P.independent j i := (hP.2.2.1 i j hij).not.1 hpi |> not_not.1
      have hw_ov : (fun q => residue (N + 1) (C.point i j z q)) ∈ C.overlap j i :=
        (hinv i j z hz).1
      let w : P9Pt := fun q => residue (N + 1) (C.point i j z q)
      have hback : k5Transition j i w = z := by
        funext q
        have hcomp := (hinv i j z hz).2 q
        have hr := congrArg (residue (N + 1)) hcomp
        unfold generationPointComp at hr
        rw [C_6_jet_trunc_residue] at hr
        have hw0 : (fun s => jetLift (N + 1) (C.point i j z s) 0) = w :=
          funext fun s => ft14mh_jetLift_zero (N + 1) _
        rw [hw0, ft14mh_jetLift_zero, hind j i hpji w hw_ov q, hres_pt] at hr
        have hzq : residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) = z q := by
          simpa using (residue (N + 1)).commutes (z q)
        exact hr.trans hzq
      have hw_k5 : w ∈ k5Overlap j i := hov j i w hw_ov
      have hinv_k5 := (C_5_flat_charts_cocycle.2.1 j i w hw_k5).2
      rw [hback] at hinv_k5
      exact hinv_k5.symm

/-! ## Part 1: Identity theorem on open balls in `MPt` -/

/-- Radial Taylor identity theorem: an analytic function on `ball (0 : MPt) r` that vanishes on a
neighborhood of `0` vanishes identically on `ball (0 : MPt) r`. -/
private theorem ft14_zero_on_ball_of_eventually {r : ℝ} (hr : 0 < r) {g : MPt → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : MPt) r))
    (hev : ∀ᶠ x in 𝓝 (0 : MPt), g x = 0) :
    ∀ x ∈ ball (0 : MPt) r, g x = 0 := by
  intro x hx
  have hxn : ‖x‖ < r := mem_ball_zero_iff.1 hx
  let R : ℝ := if ‖x‖ = 0 then 2 else r / ‖x‖
  have hR1 : 1 < R := by
    dsimp only [R]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
      exact (one_lt_div hpos).2 hxn
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => g (t • x)) (ball (0 : ℂ) R) := by
    have hsm : Differentiable ℂ (fun t : ℂ => t • x) :=
      differentiable_pi.2 fun a => differentiable_id.mul (differentiable_const (x a))
    refine hg.differentiableOn.comp hsm.differentiableOn fun t ht => ?_
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_smul]
    dsimp only [R] at ht
    split_ifs at ht with h0
    · rw [h0, mul_zero]; exact hr
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
      calc ‖t‖ * ‖x‖ < (r / ‖x‖) * ‖x‖ := mul_lt_mul_of_pos_right ht hpos
        _ = r := div_mul_cancel₀ r hpos.ne'
  have hslice_ev : (fun t : ℂ => g (t • x)) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    have htend : Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
      have hc : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℂ))).tendsto
    exact htend.eventually hev
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff (by rw [mem_ball_zero_iff, norm_one]; exact hR1)
  have hzero_it : ∀ n : ℕ, iteratedDeriv n (fun t : ℂ => g (t • x)) 0 = 0 := fun n => by
    rw [hslice_ev.iteratedDeriv_eq n]
    cases n with
    | zero => rfl
    | succ m =>
      rw [iteratedDeriv_succ']
      have hc : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
      rw [hc]
      clear hc hslice_ev hT hdiff
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [iteratedDeriv_succ']
        have hc2 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := funext fun _ => deriv_const _ _
        rw [hc2]
        exact ih
  have hS : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((1 : ℂ) - 0) ^ n •
      iteratedDeriv n (fun t : ℂ => g (t • x)) 0) 0 := by
    have h0fun : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((1 : ℂ) - 0) ^ n •
        iteratedDeriv n (fun t : ℂ => g (t • x)) 0) = fun _ => (0 : ℂ) :=
      funext fun n => by rw [hzero_it n, smul_zero, smul_zero]
    rw [h0fun]
    exact hasSum_zero
  simpa only [one_smul] using hT.unique hS

/-- Constant identity theorem on `ball (0 : MPt) r`. -/
private theorem ft14_const_on_ball_of_eventually {r : ℝ} (hr : 0 < r) {g : MPt → ℂ} (c : ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : MPt) r))
    (hev : ∀ᶠ x in 𝓝 (0 : MPt), g x = c) :
    ∀ x ∈ ball (0 : MPt) r, g x = c := by
  intro x hx
  have h0 := ft14_zero_on_ball_of_eventually hr (g := fun y => g y - c)
    (fun y hy => (hg y hy).fun_sub analyticAt_const)
    (hev.mono fun y hy => sub_eq_zero.2 hy) x hx
  exact sub_eq_zero.1 h0

/-! ## Part 2: Specification of `ctmHomTaylorPoly` -/

private theorem mh_taylorCoeff_of_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun n : ℕ => b n * t ^ n) (f t)) :
    ∀ k : ℕ, ampTaylorCoeff f k = b k := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hdiff₀ : DifferentiableOn ℂ f (ball (0 : ℂ) r₀) := fun z hz =>
    (hball₀ hz).differentiableAt.differentiableWithinAt
  let ρ : ℝ := min r r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hr₀)
  let c : ℕ → ℂ := fun n => b n - ampTaylorCoeff f n
  have hc_sum : ∀ t ∈ ball (0 : ℂ) (min r r₀), HasSum (fun n : ℕ => c n * t ^ n) 0 := by
    intro t ht
    have hT := Complex.hasSum_taylorSeries_on_ball hdiff₀ (ball_subset_ball (min_le_right _ _) ht)
    have hT' : HasSum (fun n : ℕ => ampTaylorCoeff f n * t ^ n) (f t) :=
      hT.congr_fun fun n => by simp only [ampTaylorCoeff, sub_zero, smul_eq_mul]; ring
    have hsub := (hsum t (ball_subset_ball (min_le_left _ _) ht)).sub hT'
    rw [sub_self] at hsub
    exact hsub.congr_fun fun n => by dsimp only [c]; ring
  have hρ_in : (ρ : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ.le]
    exact half_lt_self (lt_min hr hr₀)
  have hbd_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ * ρ ^ n ≤ M := by
    have htend : Tendsto (fun n : ℕ => ‖c n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ((hc_sum (ρ : ℂ) hρ_in).summable.tendsto_atTop_zero).norm
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    let M : ℝ := max 1 (∑ n ∈ Finset.range N₀, ‖c n‖ * ρ ^ n)
    refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n < N₀
    · exact (Finset.single_le_sum (f := fun m => ‖c m‖ * ρ ^ m)
        (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)) (Finset.mem_range.2 hn)).trans
        (le_max_right _ _)
    · have h1 := hN₀ n (Nat.not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_of_nonneg hρ.le] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨M, hM0, hMbd⟩ := hbd_ex
  have hc_zero : ∀ k : ℕ, c k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hle_t : ∀ s : ℝ, 0 < s → s < ρ / 2 → ‖c k‖ ≤ s * (2 * M / ρ ^ (k + 1)) := by
        intro s hs0 hs_lt
        have hs_in : (s : ℂ) ∈ ball (0 : ℂ) (min r r₀) := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg hs0.le]
          exact hs_lt.trans ((half_lt_self hρ).trans (half_lt_self (lt_min hr hr₀)))
        have htail : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ (m + k)) 0 := by
          have h := hc_sum (s : ℂ) hs_in
          rw [← hasSum_nat_add_iff' k] at h
          have hfin : ∑ i ∈ Finset.range k, c i * (s : ℂ) ^ i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
          rwa [hfin, sub_zero] at h
        have hsC0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
        have hdiv : HasSum (fun m : ℕ => c (m + k) * (s : ℂ) ^ m) 0 := by
          have h := htail.div_const ((s : ℂ) ^ k)
          rw [zero_div] at h
          exact h.congr_fun fun m => by
            rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hsC0)]
        rw [← hasSum_nat_add_iff' 1] at hdiv
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hdiv
        have hmaj_sum : Summable (fun m : ℕ => (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        have hterm_le : ∀ m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ ≤
            (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := fun m => by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg hs0.le]
          have hcn : ‖c (m + 1 + k)‖ ≤ M / ρ ^ (m + 1 + k) :=
            (le_div_iff₀ (pow_pos hρ _)).mpr (hMbd (m + 1 + k))
          have hsm : s ^ (m + 1) ≤ s * (ρ / 2) ^ m := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs_lt.le m) hs0.le
          calc ‖c (m + 1 + k)‖ * s ^ (m + 1)
              ≤ (M / ρ ^ (m + 1 + k)) * (s * (ρ / 2) ^ m) :=
                mul_le_mul hcn hsm (pow_nonneg hs0.le _) (div_nonneg hM0 (pow_nonneg hρ.le _))
            _ = (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := by
                have hpow : ρ ^ (m + 1 + k) = ρ ^ m * ρ ^ (k + 1) := by
                  rw [← pow_add]; congr 1; omega
                have hdiv1 : (ρ / 2) ^ m = ρ ^ m * (1 / 2 : ℝ) ^ m := by
                  rw [div_eq_mul_one_div, mul_pow]
                rw [hpow, hdiv1]
                have hρm : ρ ^ m ≠ 0 := pow_ne_zero m hρ.ne'
                have hρk : ρ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hρ.ne'
                field_simp [hρm, hρk]
        have hnorm_eq : ‖c k‖ = ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ := by
          rw [hdiv.tsum_eq, norm_neg]
        rw [hnorm_eq]
        have hnorm_sum : Summable (fun m : ℕ => ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖) :=
          hmaj_sum.of_norm_bounded fun m => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le m
        calc ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' m : ℕ, (s * M / ρ ^ (k + 1)) * (1 / 2 : ℝ) ^ m :=
              Summable.tsum_le_tsum hterm_le hnorm_sum hmaj_sum
          _ = (s * M / ρ ^ (k + 1)) * (1 - 1 / 2 : ℝ)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          _ = s * (2 * M / ρ ^ (k + 1)) := by ring
      have hle0 : ‖c k‖ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let K : ℝ := 2 * M / ρ ^ (k + 1)
        have hK0 : 0 ≤ K := by positivity
        let s : ℝ := min (ρ / 4) (‖c k‖ / (2 * (K + 1)))
        have hs0 : 0 < s := lt_min (by positivity) (by positivity)
        have hs_lt : s < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
        have h1 := hle_t s hs0 hs_lt
        have h2 : s ≤ ‖c k‖ / (2 * (K + 1)) := min_le_right _ _
        have h3 : s * K ≤ (‖c k‖ / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right h2 hK0
        have h4 : (‖c k‖ / (2 * (K + 1))) * K < ‖c k‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  intro k
  exact (sub_eq_zero.mp (hc_zero k)).symm

private theorem mh_multilinear_expand {d : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin d => MPt) ℂ) (x : MPt) :
    M (fun _ => x) =
      ∑ v : Fin d → Index, (∏ i : Fin d, x (v i)) * M (fun i => Pi.single (v i) (1 : ℂ)) := by
  induction d with
  | zero =>
    have h1 : (∑ v : Fin 0 → Index,
        (∏ i : Fin 0, x (v i)) * M (fun i => Pi.single (v i) (1 : ℂ))) =
        M (fun i : Fin 0 => Pi.single (Fin.elim0 i) (1 : ℂ)) := by
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rfl
    rw [h1]
    congr 1; funext i; exact Fin.elim0 i
  | succ d ih =>
    have hx_sum : x = ∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hupd : (fun _ : Fin (d + 1) => x) =
        Function.update (fun _ : Fin (d + 1) => x) 0 (∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt)) := by
      funext i; by_cases hi : i = 0 <;> simp [hi, ← hx_sum]
    conv_lhs => rw [hupd]
    change M.toMultilinearMap (Function.update (fun _ : Fin (d + 1) => x) 0
      (∑ a : Index, x a • (Pi.single a (1 : ℂ) : MPt))) = _
    rw [M.toMultilinearMap.map_update_sum]
    have hstep : ∀ a : Index,
        M.toMultilinearMap (Function.update (fun _ : Fin (d + 1) => x) 0 (x a • (Pi.single a (1 : ℂ) : MPt))) =
          x a * ∑ w : Fin d → Index,
            (∏ i : Fin d, x (w i)) * M (Fin.cons (Pi.single a (1 : ℂ)) (fun i => Pi.single (w i) (1 : ℂ))) := by
      intro a
      rw [M.toMultilinearMap.map_update_smul, smul_eq_mul]
      congr 1
      have hcons : Function.update (fun _ : Fin (d + 1) => x) 0 (Pi.single a (1 : ℂ)) =
          Fin.cons (Pi.single a (1 : ℂ)) (fun _ : Fin d => x) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons]
      exact ih (M.curryLeft (Pi.single a (1 : ℂ)))
    simp_rw [hstep, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Index)) _ _ fun p => ?_
    have hprod : ∏ i : Fin (d + 1), x (Fin.cons (α := fun _ => Index) p.1 p.2 i) =
        x p.1 * ∏ i : Fin d, x (p.2 i) := by
      rw [Fin.prod_univ_succ]; rfl
    have harg : (fun i : Fin (d + 1) => Pi.single (Fin.cons (α := fun _ => Index) p.1 p.2 i) (1 : ℂ)) =
        Fin.cons (α := fun _ => MPt) (Pi.single p.1 (1 : ℂ)) (fun i => Pi.single (p.2 i) (1 : ℂ)) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    simp only [Fin.consEquiv_apply, hprod, harg]
    ring

private theorem mh_exists_homTaylorPoly {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ∃ P : D5Poly, P ∈ d5Hom d ∧
      ∀ x : MPt, MvPolynomial.eval x P = ampTaylorCoeff (fun t : ℂ => f (t • x)) d := by
  have hf_orig : AnalyticAt ℂ f 0 := hf
  obtain ⟨p, r, hp⟩ := hf
  let P : D5Poly := ∑ v : Fin d → Index,
    (p d (fun i => Pi.single (v i) (1 : ℂ))) • ∏ i : Fin d, (MvPolynomial.X (v i) : D5Poly)
  have hP_hom : P ∈ d5Hom d := by
    refine Submodule.sum_mem (d5Hom d) fun v _ => Submodule.smul_mem _ _ ?_
    change (∏ i : Fin d, (MvPolynomial.X (v i) : D5Poly)).IsHomogeneous d
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin d => (MvPolynomial.X (v i) : D5Poly))
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ (v i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hprod
  refine ⟨P, hP_hom, fun x => ?_⟩
  have hP_eval : MvPolynomial.eval x P = p d (fun _ => x) := by
    rw [mh_multilinear_expand (p d) x]
    simp only [P, map_sum, MvPolynomial.smul_eval, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hP_eval]
  have hf_slice : AnalyticAt ℂ (fun t : ℂ => f (t • x)) 0 :=
    AnalyticAt.comp (g := f) (f := fun t : ℂ => t • x) (by simpa only [zero_smul] using hf_orig)
      (analyticAt_id.fun_smul analyticAt_const)
  have hr_pos : (0 : ENNReal) < r := hp.r_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr_pos with ⟨ρ, _, hlt⟩
    exact ⟨ρ, ENNReal.ofReal_pos.mp hlt.1, hlt.2⟩
  let r_t : ℝ := ρ / (‖x‖ + 1)
  have hr_t : 0 < r_t := div_pos hρ_pos (by positivity)
  have hsum_t : ∀ t ∈ ball (0 : ℂ) r_t, HasSum (fun n : ℕ => p n (fun _ => x) * t ^ n) (f (t • x)) := by
    intro t ht
    have htx : (t • x) ∈ Metric.eball (0 : MPt) r := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hn : ‖t • x‖ < ρ := by
        rw [norm_smul]
        have h1 : ‖t‖ < ρ / (‖x‖ + 1) := mem_ball_zero_iff.mp ht
        have h2 : ‖t‖ * ‖x‖ ≤ (ρ / (‖x‖ + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
        have h3 : (ρ / (‖x‖ + 1)) * ‖x‖ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
        exact h2.trans_lt h3
      have hlt' : ENNReal.ofReal ‖t • x‖ < r := ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hn).trans hρ_lt
      rwa [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] at hlt'
    have hs := hp.hasSum htx
    rw [zero_add] at hs
    refine hs.congr_fun fun n => ?_
    have hsm : p n (fun _ => t • x) = t ^ n * p n (fun _ => x) := by
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsm]; ring
  exact (mh_taylorCoeff_of_series hf_slice hr_t hsum_t d).symm

/-- Specification of `ctmHomTaylorPoly`: homogeneous degree `d` and radial Taylor evaluation. -/
private theorem ft14_homTaylorPoly_spec {f : MPt → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ctmHomTaylorPoly f d ∈ d5Hom d ∧
    ∀ x : MPt, MvPolynomial.eval x (ctmHomTaylorPoly f d) =
      ampTaylorCoeff (fun t : ℂ => f (t • x)) d :=
  Classical.epsilon_spec (mh_exists_homTaylorPoly hf d)


private theorem ft14mh_jetLift_eq_sum [FT14S5DenCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem ft14mh_polyLift_analyticAt_any [FT14S5DenCtx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) (ε₀ : ℂ) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (ε₀, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => ft14mh_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    C_holo_osgood E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  exact (AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := Prod.snd) hc analyticAt_snd).fun_mul
    (analyticAt_fst.pow l)

private theorem ft14mh_partial_eq {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : P × E → ℂ) (q : P × E) (hG : DifferentiableAt ℂ G q) (w : E) :
    fderiv ℂ (fun y => G (q.1, y)) q.2 w = fderiv ℂ G q (0, w) := by
  have h : HasFDerivAt (fun y => G (q.1, y))
      ((fderiv ℂ G q).comp (ContinuousLinearMap.inr ℂ P E)) q.2 :=
    hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem ft14mh_cov_analyticAt {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => F (p.1, y)) p.2 (Pi.single a 1)) (0, x) := by
  let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p ((0 : ℂ), Pi.single a 1)) (0, x) :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ F) (ev.analyticAt _) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  exact (ft14mh_partial_eq F p hp.differentiableAt (Pi.single a 1)).symm


/-! ## Part 4: Order-`N` matrix-inverse & 9-direction metric congruence -/

private theorem ft14mh_jetTrunc_mat_mul [FT14S5DenCtx] {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0) :
    Matrix.of (fun i j => jetTrunc N (fun ε => (A ε * B ε) i j)) =
      Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => B ε i j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [ft14mh_jetTrunc_sum N Finset.univ (fun k ε => A ε i k * B ε k j)
    fun k _ => (hA i k).fun_mul (hB k j)]
  exact Finset.sum_congr rfl fun k _ => ft14mh_jetTrunc_mul N (hA i k) (hB k j)

private theorem ft14mh_jetTrunc_mat_one [FT14S5DenCtx] {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) :
    Matrix.of (fun i j : n => jetTrunc N (fun _ : ℂ => (1 : Matrix n n ℂ) i j)) =
      (1 : Matrix n n (JetAlgebra N)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  rw [ft14mh_jetTrunc_const]
  by_cases hij : i = j <;> simp [hij]

private theorem ft14mh_jetTrunc_mat_inv_mul [FT14S5DenCtx] {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A : ℂ → Matrix n n ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hdet : (A 0).det ≠ 0) :
    Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) = 1 ∧
      Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) = 1 := by
  have hAi : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  refine ⟨?_, ?_⟩
  · rw [← ft14mh_jetTrunc_mat_mul N A (fun ε => (A ε)⁻¹) hA hAi, ← ft14mh_jetTrunc_mat_one N]
    ext i j; simp only [Matrix.of_apply]
    exact ft14mh_jetTrunc_congr N (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.mul_nonsing_inv (A ε) (isUnit_iff_ne_zero.2 hε)])
  · rw [← ft14mh_jetTrunc_mat_mul N (fun ε => (A ε)⁻¹) A hAi hA, ← ft14mh_jetTrunc_mat_one N]
    ext i j; simp only [Matrix.of_apply]
    exact ft14mh_jetTrunc_congr N (hdet_ev.mono fun ε hε => by
      dsimp only; rw [Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.2 hε)])

private theorem ft14mh_jetTrunc_mat_inv_congr [FT14S5DenCtx] {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0)
    (hdetA : (A 0).det ≠ 0)
    (heq : ∀ i j, jetTrunc N (fun ε => A ε i j) = jetTrunc N (fun ε => B ε i j)) :
    ∀ i j, jetTrunc N (fun ε => (A ε)⁻¹ i j) = jetTrunc N (fun ε => (B ε)⁻¹ i j) := by
  have hB0 : B 0 = A 0 := by
    ext i j
    have hr := congrArg (residue N) (heq i j)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    exact hr.symm
  have hdetB : (B 0).det ≠ 0 := hB0.symm ▸ hdetA
  have hM : Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) =
      Matrix.of (fun i j => jetTrunc N (fun ε => B ε i j)) := by
    ext i j; exact heq i j
  have h1 := (ft14mh_jetTrunc_mat_inv_mul N A hA hdetA).1
  have h2 := (ft14mh_jetTrunc_mat_inv_mul N B hB hdetB).2
  rw [← hM] at h2
  have hinv_eq : Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) =
      Matrix.of (fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)) := by
    calc Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j))
        = 1 * Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) := (Matrix.one_mul _).symm
      _ = (Matrix.of (fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)) *
            Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j))) *
            Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) := by rw [h2]
      _ = Matrix.of (fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)) *
            (Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) *
              Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j))) := Matrix.mul_assoc _ _ _
      _ = Matrix.of (fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)) * 1 := by rw [h1]
      _ = Matrix.of (fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)) := Matrix.mul_one _
  intro i j
  exact congrFun (congrFun hinv_eq i) j

private theorem ft14mh_slice_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {x : E} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem ft14mh_fderiv_jetTrunc_congr [FT14S5DenCtx] (N : ℕ) {F₁ F₂ : ℂ × MPt → ℂ} {x : MPt}
    (hF₁ : AnalyticAt ℂ F₁ (0, x)) (hF₂ : AnalyticAt ℂ F₂ (0, x))
    (heq : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => F₁ (ε, y)) = jetTrunc N (fun ε => F₂ (ε, y)))
    (a : Index) :
    jetTrunc N (fun ε => fderiv ℂ (fun y => F₁ (ε, y)) x (Pi.single a 1)) =
      jetTrunc N (fun ε => fderiv ℂ (fun y => F₂ (ε, y)) x (Pi.single a 1)) := by
  have hsub_ev : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => F₁ (ε, y) - F₂ (ε, y)) = 0 := by
    have hA1 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => F₁ (ε, y)) 0 :=
      ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x).eventually
        hF₁.eventually_analyticAt).mono fun y hy => ft14mh_slice_eps hy
    have hA2 : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun ε => F₂ (ε, y)) 0 :=
      ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x).eventually
        hF₂.eventually_analyticAt).mono fun y hy => ft14mh_slice_eps hy
    filter_upwards [heq, hA1, hA2] with y hy h1 h2
    rw [ft14mh_jetTrunc_sub N h1 h2, hy, sub_self]
  have hfd0 := (ft14mh_jetTrunc_fderiv_zero N (fun p => F₁ p - F₂ p) x (hF₁.fun_sub hF₂) hsub_ev
    (Pi.single a 1)).self_of_nhds
  have hev_fd : (fun ε => fderiv ℂ (fun p : ℂ × MPt => F₁ p - F₂ p) (ε, x) (0, Pi.single a 1)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun y => F₁ (ε, y)) x (Pi.single a 1) -
        fderiv ℂ (fun y => F₂ (ε, y)) x (Pi.single a 1) := by
    have hcont : ContinuousAt (fun ε : ℂ => (ε, x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ F₁ (ε, x) := hcont.eventually hF₁.eventually_analyticAt
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ F₂ (ε, x) := hcont.eventually hF₂.eventually_analyticAt
    filter_upwards [h1, h2] with ε h1ε h2ε
    rw [fderiv_fun_sub h1ε.differentiableAt h2ε.differentiableAt, _root_.sub_apply,
      ← ft14mh_partial_eq F₁ (ε, x) h1ε.differentiableAt, ← ft14mh_partial_eq F₂ (ε, x) h2ε.differentiableAt]
  rw [ft14mh_jetTrunc_congr N hev_fd,
    ft14mh_jetTrunc_sub N (ft14mh_slice_eps (ft14mh_cov_analyticAt hF₁ a))
      (ft14mh_slice_eps (ft14mh_cov_analyticAt hF₂ a))] at hfd0
  exact sub_eq_zero.1 hfd0


/-! ## Part 5: Monotonicity of `FT4FiveCoordinateLaw` -/

/-- `FT4FiveCoordinateLaw` is monotone in `(ball 0 r_pt, r_dir)` for `0 < r_dir₁ ≤ r_dir₂`. -/
private theorem ft14_fiveCoordinateLaw_mono {M : ℕ} {C : GenerationStage M}
    {f : K5Chart → MPt → K5Dir → JetAlgebra M}
    {r_pt₁ r_pt₂ r_dir₁ r_dir₂ : ℝ}
    (hrpt : r_pt₁ ≤ r_pt₂) (hr1 : 0 < r_dir₁) (hrdir : r_dir₁ ≤ r_dir₂)
    (hLaw : FT4FiveCoordinateLaw C f (ball (0 : MPt) r_pt₂) r_dir₂) :
    FT4FiveCoordinateLaw C f (ball (0 : MPt) r_pt₁) r_dir₁ := by
  intro x hx σ τ p hp m
  have hp2 : p ∈ p1p1Overlap r_dir₂ σ τ :=
    ⟨⟨hp.1.1.trans_le hrdir, fun hc => (inv_anti₀ hr1 hrdir).trans_lt (hp.1.2 hc)⟩,
     ⟨hp.2.1.trans_le hrdir, fun hc => (inv_anti₀ hr1 hrdir).trans_lt (hp.2.2 hc)⟩⟩
  exact hLaw x (ball_subset_ball hrpt hx) σ τ p hp2 m

/-! ## Part 6: Shared curvature/record analyticity and `ampTaylorCoeff` algebra -/

private theorem ft14_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rwa [residue_mk] at h

private theorem ft14_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt} (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have hsh : ∀ t : ℂ, shift x a t = x + t • Pi.single a (1 : ℂ) := fun t => by
    funext j
    by_cases h : j = a <;> simp [shift, h]
  unfold coordPartial
  simp_rw [hsh]
  exact DirectionalDerivatives.line_deriv_eq_directional hf (Pi.single a 1)

private theorem ft14_analyticAt_joint_coordPartial {F : ℂ × MPt → ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (0, x)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) (0, x) := by
  refine (ft14mh_cov_analyticAt hF a).congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hslice : AnalyticAt ℂ (fun y : MPt => F (p.1, y)) p.2 :=
    AnalyticAt.comp (g := F) (f := fun y : MPt => (p.1, y)) hp
      (analyticAt_const.prod analyticAt_id)
  exact (ft14_coordPartial_eq_fderiv hslice a).symm

private theorem ft14mh_analyticAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (c : ℂ) :
    AnalyticAt ℂ (fun y => f y / c) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul analyticAt_const

private theorem ft14mh_analyticAt_joint_inverse {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (a b : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1) p.2 a b) (0, x) :=
  AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2) hg hdet a b

private theorem ft14mh_analyticAt_joint_connection {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c m : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1))
        p.2 b c m) (0, x) := by
  simp only [connection, Matrix.mulVec, dotProduct]
  refine Finset.analyticAt_fun_sum Finset.univ fun n _ =>
    (ft14mh_analyticAt_joint_inverse hg hdet m n).fun_mul ?_
  unfold lowerConnection metricFirst
  exact ft14mh_analyticAt_div_const
    (((ft14_analyticAt_joint_coordPartial (hg c n) b).fun_add
      (ft14_analyticAt_joint_coordPartial (hg b n) c)).fun_sub
      (ft14_analyticAt_joint_coordPartial (hg b c) n)) 2

private theorem ft14mh_analyticAt_joint_curvature {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (a b c d : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      curvature (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1))
        p.2 a b c d) (0, x) := by
  unfold curvature raisedCurvature
  refine Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul ?_
  apply ((ft14_analyticAt_joint_coordPartial (ft14mh_analyticAt_joint_connection hg hdet b c m) a).fun_sub
    (ft14_analyticAt_joint_coordPartial (ft14mh_analyticAt_joint_connection hg hdet a c m) b)).fun_add
  exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
    ((ft14mh_analyticAt_joint_connection hg hdet a n m).fun_mul
      (ft14mh_analyticAt_joint_connection hg hdet b c n)).fun_sub
    ((ft14mh_analyticAt_joint_connection hg hdet b n m).fun_mul
      (ft14mh_analyticAt_joint_connection hg hdet a c n))

private theorem ft14_analyticAt_joint_ricci {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x) := by
  unfold generationRicci WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (ft14mh_analyticAt_joint_inverse hg hdet a d).fun_mul
        (ft14mh_analyticAt_joint_curvature hg hdet a b c d)

private theorem ft14_analyticAt_joint_einsteinTrace {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x) := by
  unfold generationEinsteinTrace
  exact ft14mh_analyticAt_div_const (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (ft14mh_analyticAt_joint_inverse hg hdet a b).fun_mul
        (ft14_analyticAt_joint_ricci hg hdet a b)) 4

private theorem ft14_analyticAt_joint_traceFreeSchouten {g : ℂ → MetricField} {x : MPt}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c) (0, x) := by
  unfold generationTraceFreeSchouten
  exact ft14mh_analyticAt_div_const ((ft14_analyticAt_joint_ricci hg hdet b c).fun_sub
    ((ft14_analyticAt_joint_einsteinTrace hg hdet).fun_mul (hg b c))) 2


private theorem ft14_ampTaylorCoeff_zero (f : ℂ → ℂ) : ampTaylorCoeff f 0 = f 0 := by
  simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

private theorem ft14_ampTaylorCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (k : ℕ) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  show ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ => 1) =
    ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k g 0 (fun _ => 1)
  rw [(h.iteratedFDeriv ℂ k).eq_of_nhds]

private theorem ft14_ampTaylorCoeff_add [FT14S5DenCtx] {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) k = ampTaylorCoeff f k + ampTaylorCoeff g k := by
  have h1 := C_6_jet_coeff_trunc_formula k (fun ε => f ε + g ε) k
  rw [ft14mh_jetTrunc_add k hf hg, (C_5_jet_coeff_basic k).1,
    C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at h1
  simpa only [le_refl, ↓reduceIte] using h1.symm

private theorem ft14_ampTaylorCoeff_const_mul [FT14S5DenCtx] (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) k = c * ampTaylorCoeff f k := by
  have h1 := C_6_jet_coeff_trunc_formula k (fun ε => c * f ε) k
  rw [ft14mh_jetTrunc_mul k analyticAt_const hf, ft14mh_jetTrunc_const, ← Algebra.smul_def,
    (C_5_jet_coeff_basic k).2.1, C_6_jet_coeff_trunc_formula] at h1
  simpa only [le_refl, ↓reduceIte] using h1.symm

private theorem ft14_ampTaylorCoeff_neg [FT14S5DenCtx] {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => -f ε) k = -ampTaylorCoeff f k := by
  have h := ft14_ampTaylorCoeff_const_mul (-1 : ℂ) hf k
  simpa only [neg_one_mul] using h

private theorem ft14_ampTaylorCoeff_sub [FT14S5DenCtx] {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  have h := ft14_ampTaylorCoeff_add hf hg.fun_neg k
  rw [ft14_ampTaylorCoeff_neg hg k] at h
  simpa only [sub_eq_add_neg] using h

private theorem ft14_ampTaylorCoeff_pow_id [FT14S5DenCtx] (m k : ℕ) :
    ampTaylorCoeff (fun ε : ℂ => ε ^ m) k = if k = m then 1 else 0 := by
  let M : ℕ := max m k
  have hm : m ≤ M := le_max_left m k
  have hk : k ≤ M := le_max_right m k
  have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
    rw [ft14mh_jetLift_eq_sum M (parameter M ^ m) ε, Finset.sum_eq_single m]
    · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m hm]
      simp only [↓reduceIte, one_mul]
    · intro l _ hl
      rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m l hm]
      simp only [hl, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
  have htr : jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
    rw [← hlift, C_6_jet_trunc_lift]
  have hc := congrArg (fun b => jetCoeff M b k) htr
  rw [C_6_jet_coeff_trunc_formula, (C_5_jet_coeff_basic M).2.2.2.2.1 m k hm] at hc
  simpa only [hk, ↓reduceIte] using hc

private theorem ft14_jetTrunc_pow_id [FT14S5DenCtx] (M m : ℕ) :
    jetTrunc M (fun ε : ℂ => ε ^ m) = parameter M ^ m := by
  by_cases hm : m ≤ M
  · have hlift : jetLift M (parameter M ^ m) = fun ε : ℂ => ε ^ m := funext fun ε => by
      rw [ft14mh_jetLift_eq_sum M (parameter M ^ m) ε, Finset.sum_eq_single m]
      · rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m m hm]
        simp only [↓reduceIte, one_mul]
      · intro l _ hl
        rw [(C_5_jet_coeff_basic M).2.2.2.2.1 m l hm]
        simp only [hl, ↓reduceIte, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
    rw [← hlift, C_6_jet_trunc_lift]
  · have hpow0 : parameter M ^ m = 0 := by
      have hs : M + 1 + (m - (M + 1)) = m := by omega
      rw [← hs, pow_add, parameter_pow_succ, zero_mul]
    rw [hpow0, ft14mh_jetTrunc_eq_zero_iff]
    intro k hk
    rw [ft14_ampTaylorCoeff_pow_id m k]
    have hne : k ≠ m := by omega
    simp only [hne, ↓reduceIte]

private theorem ft14_ampTaylorCoeff_analyticAt_x [FT14S5DenCtx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : ℂ × E → ℂ} {x : E}
    (hF : AnalyticAt ℂ F (0, x)) (k : ℕ) :
    AnalyticAt ℂ (fun y : E => ampTaylorCoeff (fun ε : ℂ => F (ε, y)) k) x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hF.eventually_analyticAt
  have hOn : AnalyticOnNhd ℂ F (ball (0 : ℂ) δ ×ˢ ball x δ) := fun p hp =>
    hball (by rw [← ball_prod_same]; exact hp)
  exact (C_6_amp_coeff_spatial_deriv E (ball x δ) δ F isOpen_ball hδ hOn).1 k x (mem_ball_self hδ)

private theorem ft14_ampTaylorCoeff_swap_radial [FT14S5DenCtx] {F : ℂ × MPt → ℂ}
    (hF : AnalyticAt ℂ F (0, (0 : MPt))) (x : MPt) (k m : ℕ) :
    ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε : ℂ => F (ε, t • x)) k) m =
      ampTaylorCoeff (fun ε : ℂ => ampTaylorCoeff (fun t : ℂ => F (ε, t • x)) m) k := by
  let G : ℂ × ℂ → ℂ := fun p => F (p.1, p.2 • x)
  have hG : AnalyticAt ℂ G (0, 0) :=
    AnalyticAt.comp (g := F) (f := fun p : ℂ × ℂ => (p.1, p.2 • x))
      (by simpa only [zero_smul] using hF)
      (analyticAt_fst.prod (analyticAt_snd.fun_smul analyticAt_const))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hG.eventually_analyticAt
  have hOn : AnalyticOnNhd ℂ G (ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ) := fun p hp =>
    hball (by rw [← ball_prod_same]; exact hp)
  have hcomm := (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) δ) δ G isOpen_ball hδ hOn).2
    k m 0 (mem_ball_self hδ) (fun _ => (1 : ℂ))
  have hOn_swap : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => G (p.2, p.1))
      (ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ) := fun p hp =>
    AnalyticAt.comp (g := G) (f := Prod.swap) (hOn (p.2, p.1) ⟨hp.2, hp.1⟩)
      (analyticAt_snd.prod analyticAt_fst)
  have hcoeff_an : AnalyticAt ℂ (fun ε : ℂ => ampTaylorCoeff (fun t : ℂ => G (ε, t)) m) 0 :=
    (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) δ) δ (fun p => G (p.2, p.1))
      isOpen_ball hδ hOn_swap).1 m 0 (mem_ball_self hδ)
  have hiter_eq : (fun ε : ℂ => iteratedFDeriv ℂ m (fun t : ℂ => G (ε, t)) 0 (fun _ => 1)) =
      fun ε => (m.factorial : ℂ) * ampTaylorCoeff (fun t : ℂ => G (ε, t)) m := funext fun ε => by
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    change _ = (m.factorial : ℂ) * (((m.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ m (fun t => G (ε, t)) 0 (fun _ => 1))
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  have hiter_an : AnalyticAt ℂ (fun ε : ℂ => iteratedFDeriv ℂ m (fun t : ℂ => G (ε, t)) 0 (fun _ => 1)) 0 := by
    rw [hiter_eq]
    exact analyticAt_const.fun_mul hcoeff_an
  change ((m.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ m (fun t => ampTaylorCoeff (fun ε => G (ε, t)) k) 0 (fun _ => 1) = _
  rw [hcomm, smul_eq_mul, ← ft14_ampTaylorCoeff_const_mul ((m.factorial : ℂ))⁻¹ hiter_an k]
  rfl




private theorem mh_flatNine_det_ne_zero [FT14S5DenCtx] :
    ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact ((Matrix.isUnit_det_of_right_inverse C_5_2_nine_grid_right_inverse).map
    (algebraMap ℚ ℂ)).ne_zero

private theorem ft14mh_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 :=
  (FixedTangent.metricOver_isUnit_det ℂ).ne_zero

private theorem ft14mh_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem mh_nineSystemSample {K : Type} [CommRing K]
    (ell : Fin 9 → Fin 4 → K) (j : Fin 9) :
    nineDirectionSystem ell j.castSucc = nineQuadRow (ell j) := by
  fin_cases j <;> rfl

private theorem mh_ft14NineSystem_castSucc {K : Type} [CommRing K]
    (ell : Fin 9 → Fin 4 → K) (j : Fin 9) :
    nineDirectionSystem ell j.castSucc = nineQuadRow (ell j) := by
  fin_cases j <;> rfl

private theorem mh_ft14NineSystem_last {K : Type} [CommRing K]
    (ell : Fin 9 → Fin 4 → K) :
    nineDirectionSystem ell (Fin.last 9) = ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl

private def mhUnpackIdx (a b : Index) : Fin 10 :=
  ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]]
    (trialMetricSpinIndex a) (trialMetricSpinIndex b)

private theorem mh_trialUnpack_apply (u : Fin 10 → ℂ) (a b : Index) :
    trialUnpack u a b = u (mhUnpackIdx a b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

private def mhFlatAnswer : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]

private theorem mh_unpack_flat : trialUnpack mhFlatAnswer = FixedTangent.metric := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [trialUnpack, trialMetricSpinIndex, mhFlatAnswer, FixedTangent.metric, epsilonLower]

private theorem mh_flat_solves :
    ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).mulVec mhFlatAnswer =
      nineTraceRhs := by
  have hdot : ∀ v : Fin 10 → ℂ, dotProduct v mhFlatAnswer = v 3 - v 5 := fun v => by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    change v 0 * 0 + (v 1 * 0 + (v 2 * 0 + (v 3 * 1 + (v 4 * 0 + (v 5 * (-1) +
      (v 6 * 0 + (v 7 * 0 + (v 8 * 0 + v 9 * 0)))))))) = v 3 - v 5
    ring
  funext r
  change dotProduct (((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)) r)
    mhFlatAnswer = nineTraceRhs r
  rw [hdot]
  refine Fin.lastCases ?_ (fun j => ?_) r
  · simp only [nineTraceRhs, Fin.lastCases_last]
    change algebraMap ℚ ℂ (2 : ℚ) - algebraMap ℚ ℂ (-2 : ℚ) = 4
    norm_num
  · simp only [nineTraceRhs, Fin.lastCases_castSucc]
    change algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors j.castSucc 3) -
      algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors j.castSucc 5) = 0
    rw [mh_nineSystemSample]
    change algebraMap ℚ ℂ (2 * (1 : ℚ) * ((nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2)) -
      algebraMap ℚ ℂ (2 * (nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2) = 0
    rw [← map_sub]
    have hz : 2 * (1 : ℚ) * ((nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2) -
        2 * (nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2 = 0 := by ring
    rw [hz, map_zero]

private theorem mh_nineSystemAtFlat (ell : Fin 9 → Fin 4 → ℂ)
    (h : ∀ j l, ell j l = algebraMap ℚ ℂ (nineFlatCovectors j l)) :
    nineDirectionSystem ell =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  funext r c
  change nineDirectionSystem ell r c =
    algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors r c)
  refine Fin.lastCases ?_ (fun j => ?_) r
  · change (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) c =
      algebraMap ℚ ℂ ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) c)
    fin_cases c <;> norm_num
  · rw [mh_ft14NineSystem_castSucc, mh_nineSystemSample]
    fin_cases c <;> simp [nineQuadRow, nineQuadRow, h]

private theorem mh_quadRow_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x₀ : E} {v : E → Fin 4 → ℂ} (hv : ∀ l : Fin 4, AnalyticAt ℂ (fun p => v p l) x₀)
    (c : Fin 10) : AnalyticAt ℂ (fun p => nineQuadRow (v p) c) x₀ := by
  fin_cases c
  · exact (hv 0).fun_mul (hv 0)
  · exact (analyticAt_const.fun_mul (hv 0)).fun_mul (hv 1)
  · exact (analyticAt_const.fun_mul (hv 0)).fun_mul (hv 2)
  · exact (analyticAt_const.fun_mul (hv 0)).fun_mul (hv 3)
  · exact (hv 1).fun_mul (hv 1)
  · exact (analyticAt_const.fun_mul (hv 1)).fun_mul (hv 2)
  · exact (analyticAt_const.fun_mul (hv 1)).fun_mul (hv 3)
  · exact (hv 2).fun_mul (hv 2)
  · exact (analyticAt_const.fun_mul (hv 2)).fun_mul (hv 3)
  · exact (hv 3).fun_mul (hv 3)

private theorem mh_quadRow_jetTrunc_eq [FT14S5DenCtx] (N : ℕ) {v₁ v₂ : ℂ → Fin 4 → ℂ}
    (hA₁ : ∀ l : Fin 4, AnalyticAt ℂ (fun ε => v₁ ε l) 0)
    (hA₂ : ∀ l : Fin 4, AnalyticAt ℂ (fun ε => v₂ ε l) 0)
    (heq : ∀ l : Fin 4, jetTrunc N (fun ε => v₂ ε l) = jetTrunc N (fun ε => v₁ ε l))
    (c : Fin 10) :
    jetTrunc N (fun ε => nineQuadRow (v₂ ε) c) =
      jetTrunc N (fun ε => nineQuadRow (v₁ ε) c) := by
  have hpair : ∀ l₁ l₂ : Fin 4,
      jetTrunc N (fun ε => v₂ ε l₁ * v₂ ε l₂) = jetTrunc N (fun ε => v₁ ε l₁ * v₁ ε l₂) := by
    intro l₁ l₂
    rw [ft14mh_jetTrunc_mul N (hA₂ l₁) (hA₂ l₂), ft14mh_jetTrunc_mul N (hA₁ l₁) (hA₁ l₂),
      heq l₁, heq l₂]
  have h2pair : ∀ l₁ l₂ : Fin 4,
      jetTrunc N (fun ε => (2 : ℂ) * v₂ ε l₁ * v₂ ε l₂) =
        jetTrunc N (fun ε => (2 : ℂ) * v₁ ε l₁ * v₁ ε l₂) := by
    intro l₁ l₂
    rw [ft14mh_jetTrunc_mul N (analyticAt_const.fun_mul (hA₂ l₁)) (hA₂ l₂),
      ft14mh_jetTrunc_mul N analyticAt_const (hA₂ l₁),
      ft14mh_jetTrunc_mul N (analyticAt_const.fun_mul (hA₁ l₁)) (hA₁ l₂),
      ft14mh_jetTrunc_mul N analyticAt_const (hA₁ l₁), heq l₁, heq l₂]
  fin_cases c
  · exact hpair 0 0
  · exact h2pair 0 1
  · exact h2pair 0 2
  · exact h2pair 0 3
  · exact hpair 1 1
  · exact h2pair 1 2
  · exact h2pair 1 3
  · exact hpair 2 2
  · exact h2pair 2 3
  · exact hpair 3 3

private theorem mh_grid_cov_analyticAt [FT14S5DenCtx] {M : ℕ} (g : MPt → K5Dir → JetAlgebra M)
    {r_pt r_dir : ℝ} (hrdir : 1 < r_dir)
    (hg : JetHolomorphicOn M (fun p : MPt × K5Dir => g p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt) (j : Fin 9) (l : Fin 4) :
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (fun y q => jetLift M (g y q) p.1) p.2 j) l)
      (0, x) := by
  let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
  have hqj : qj ∈ ball (0 : K5Dir) r_dir :=
    mem_ball_zero_iff.2 ((ft14mh_grid_norm_le_one j).trans_lt hrdir)
  have hFq : AnalyticAt ℂ (fun p : ℂ × MPt => jetLift M (g p.2 qj) p.1) (0, x) :=
    AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => jetLift M (g v.2.1 v.2.2) v.1)
      (f := fun p : ℂ × MPt => (p.1, (p.2, qj)))
      (ft14mh_polyLift_analyticAt_any (isOpen_ball.prod isOpen_ball) (fun u => g u.1 u.2) hg 0
        (Set.mk_mem_prod hx hqj))
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  fin_cases l
  · exact ft14mh_cov_analyticAt hFq (0, 0)
  · exact ft14mh_cov_analyticAt hFq (1, 0)
  · exact ft14mh_cov_analyticAt hFq (0, 1)
  · exact ft14mh_cov_analyticAt hFq (1, 1)

private theorem mh_nineSystem_zero_eq_flat {f : ℂ → MPt → K5Dir → ℂ} {r_pt : ℝ}
    (hflat : ∀ x ∈ ball (0 : MPt) r_pt, ∀ j : Fin 9,
      f 0 x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] =
        ft2FlatScalar (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
    {x : MPt} (hx : x ∈ ball (0 : MPt) r_pt) :
    trialNineDirectionSystem f (0, x) =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  have hcov : ∀ j : Fin 9, nineGraphCovectors (f 0) x j =
      fun a => ft2FlatScalar (false, false) (Pi.single a 1)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    intro j
    funext a
    have hev : (fun y : MPt => f 0 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 x]
        fun y => ft2FlatScalar (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hflat y hy j
    have hclm : (fun y => ft2FlatScalar (false, false) y
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
        ⇑(ft2ScalarCLM (false, false)
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) :=
      funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
    change fderiv ℂ (fun y => f 0 y _) x (Pi.single a 1) = _
    rw [hev.fderiv_eq (𝕜 := ℂ), hclm, ContinuousLinearMap.fderiv]
    simp [ft2ScalarCLM, ft2FlatScalar]
  have hspin_gen : ∀ (q : K5Dir) (l : Fin 4),
      nineSpinEntries (fun a => ft2FlatScalar (false, false) (Pi.single a 1) q) l =
        (![1, q 0, q 1, q 0 * q 1] : Fin 4 → ℂ) l := fun q l => by
    fin_cases l <;> simp [nineSpinEntries, ft2FlatScalar, p1Hat, p1Other]
  have hgrid_cast : ∀ j : Fin 9,
      (nineDirectionGrid (K := ℂ) j).1 = algebraMap ℚ ℂ (nineDirectionGrid j).1 ∧
      (nineDirectionGrid (K := ℂ) j).2 = algebraMap ℚ ℂ (nineDirectionGrid j).2 := fun j => by
    fin_cases j <;> norm_num [nineDirectionGrid, nineDirectionGrid]
  refine mh_nineSystemAtFlat _ fun j l => ?_
  rw [hcov j, hspin_gen]
  obtain ⟨h1, h2⟩ := hgrid_cast j
  fin_cases l <;> simp [nineFlatCovectors, h1, h2]

/-- `FT5NineDensity`-free joint analyticity and flat value `A 0 x = FixedTangent.metric` of
`trialMetricOfGraph` for any `JetHolomorphicOn` graph family with flat residue. -/
private theorem ft14_auxMetric_analytic_on_ball [FT14S5DenCtx] {M : ℕ} (g : MPt → K5Dir → JetAlgebra M)
    {r_pt r_dir : ℝ} (hrdir : 1 < r_dir)
    (hg : JetHolomorphicOn M (fun p : MPt × K5Dir => g p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue M (g x q) = ft2FlatScalar (false, false) x q) :
    let f : ℂ → MPt → K5Dir → ℂ := fun ε x q => jetLift M (g x q) ε
    let A := trialMetricOfGraph f
    ∀ x ∈ ball (0 : MPt) r_pt,
      (∀ r c : Fin 10, AnalyticAt ℂ (fun p : ℂ × MPt => trialNineDirectionSystem f p r c) (0, x)) ∧
      (trialNineDirectionSystem f (0, x)).det ≠ 0 ∧
      (∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x)) ∧
      A 0 x = FixedTangent.metric := by
  intro f A x hx
  have hSysA : ∀ r c : Fin 10, AnalyticAt ℂ (fun p : ℂ × MPt => trialNineDirectionSystem f p r c) (0, x) := by
    intro r c
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp_rw [trialNineDirectionSystem, mh_ft14NineSystem_last]
      exact analyticAt_const
    · simp_rw [trialNineDirectionSystem, mh_ft14NineSystem_castSucc]
      exact mh_quadRow_analyticAt (fun l => mh_grid_cov_analyticAt g hrdir hg hx j l) c
  have hflat_f : ∀ y ∈ ball (0 : MPt) r_pt, ∀ j : Fin 9,
      f 0 y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] =
        ft2FlatScalar (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    intro y hy j
    show jetLift M (g y _) 0 = _
    rw [ft14mh_jetLift_zero]
    exact hflat y hy _
  have hSys0 : trialNineDirectionSystem f (0, x) =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) :=
    mh_nineSystem_zero_eq_flat hflat_f hx
  have hDetSys : (trialNineDirectionSystem f (0, x)).det ≠ 0 := by
    rw [hSys0]; exact mh_flatNine_det_ne_zero
  have hCoeffA : ∀ r : Fin 10, AnalyticAt ℂ (fun p : ℂ × MPt => trialNineDirectionCoefficients f p r) (0, x) := by
    intro r
    unfold trialNineDirectionCoefficients
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (trialNineDirectionSystem f) hSysA hDetSys r c).fun_mul
        analyticAt_const
  have hUnpA : ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients f p) a b) (0, x) :=
    fun a b => by simp_rw [mh_trialUnpack_apply]; exact hCoeffA (mhUnpackIdx a b)
  have hCoeff0 : trialNineDirectionCoefficients f (0, x) = mhFlatAnswer := by
    unfold trialNineDirectionCoefficients
    rw [← mh_flat_solves, ← hSys0, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hDetSys), Matrix.one_mulVec]
  have hUnp0 : trialUnpack (trialNineDirectionCoefficients f (0, x)) = FixedTangent.metric := by
    rw [hCoeff0]; exact mh_unpack_flat
  have hA0 : A 0 x = FixedTangent.metric := by
    show (trialUnpack (trialNineDirectionCoefficients f (0, x)))⁻¹ = FixedTangent.metric
    rw [hUnp0]
    exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hDetUnp : (trialUnpack (trialNineDirectionCoefficients f (0, x))).det ≠ 0 := by
    rw [hUnp0]; exact ft14mh_metric_det_ne_zero
  refine ⟨hSysA, hDetSys, fun a b => ?_, hA0⟩
  exact AnalyticMatrixInverse.analyticAt_inverse_component
    (fun p : ℂ × MPt => trialUnpack (trialNineDirectionCoefficients f p)) hUnpA hDetUnp a b

/-- Order-`N` congruence of `trialMetricOfGraph` for two stages whose north graphs agree
through order `N` on `ball 0 r_pt × ball 0 r_dir` (`1 < r_dir`). -/
private theorem ft14_auxMetric_jetTrunc_eq_of_graph_eq [FT14S5DenCtx] {N : ℕ}
    (g₁ g₂ : MPt → K5Dir → JetAlgebra (N + 1)) {r_pt r_dir : ℝ} (hrdir : 1 < r_dir)
    (hg₁ : JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => g₁ p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hg₂ : JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => g₂ p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat₁ : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (g₁ x q) = ft2FlatScalar (false, false) x q)
    (hflat₂ : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (g₂ x q) = ft2FlatScalar (false, false) x q)
    (heq : ∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (g₂ x q) = restriction N (g₁ x q)) :
    let f₁ : ℂ → MPt → K5Dir → ℂ := fun ε x q => jetLift (N + 1) (g₁ x q) ε
    let f₂ : ℂ → MPt → K5Dir → ℂ := fun ε x q => jetLift (N + 1) (g₂ x q) ε
    ∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      jetTrunc N (fun ε => trialMetricOfGraph f₂ ε x a b) =
        jetTrunc N (fun ε => trialMetricOfGraph f₁ ε x a b) := by
  intro f₁ f₂ x hx
  obtain ⟨hSysA₁, hDetSys₁, _, _⟩ := ft14_auxMetric_analytic_on_ball g₁ hrdir hg₁ hflat₁ x hx
  obtain ⟨hSysA₂, hDetSys₂, _, hA20⟩ := ft14_auxMetric_analytic_on_ball g₂ hrdir hg₂ hflat₂ x hx
  have hcov_eq : ∀ (j : Fin 9) (l : Fin 4),
      jetTrunc N (fun ε => nineSpinEntries (nineGraphCovectors (f₂ ε) x j) l) =
        jetTrunc N (fun ε => nineSpinEntries (nineGraphCovectors (f₁ ε) x j) l) := by
    intro j l
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    have hqj : qj ∈ ball (0 : K5Dir) r_dir :=
      mem_ball_zero_iff.2 ((ft14mh_grid_norm_le_one j).trans_lt hrdir)
    have hF₁ : AnalyticAt ℂ (fun p : ℂ × MPt => f₁ p.1 p.2 qj) (0, x) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => jetLift (N + 1) (g₁ v.2.1 v.2.2) v.1)
        (f := fun p : ℂ × MPt => (p.1, (p.2, qj)))
        (ft14mh_polyLift_analyticAt_any (isOpen_ball.prod isOpen_ball) (fun u => g₁ u.1 u.2) hg₁ 0
          (Set.mk_mem_prod hx hqj))
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hF₂ : AnalyticAt ℂ (fun p : ℂ × MPt => f₂ p.1 p.2 qj) (0, x) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => jetLift (N + 1) (g₂ v.2.1 v.2.2) v.1)
        (f := fun p : ℂ × MPt => (p.1, (p.2, qj)))
        (ft14mh_polyLift_analyticAt_any (isOpen_ball.prod isOpen_ball) (fun u => g₂ u.1 u.2) hg₂ 0
          (Set.mk_mem_prod hx hqj))
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hG_ev : ∀ᶠ y in 𝓝 x,
        jetTrunc N (fun ε => f₂ ε y qj) = jetTrunc N (fun ε => f₁ ε y qj) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
        show jetTrunc N (jetLift (N + 1) (g₂ y qj)) = jetTrunc N (jetLift (N + 1) (g₁ y qj))
        rw [← C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N),
          ← C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N),
          C_6_jet_trunc_lift, C_6_jet_trunc_lift]
        exact heq y hy qj hqj
    fin_cases l
    · exact ft14mh_fderiv_jetTrunc_congr N hF₂ hF₁ hG_ev (0, 0)
    · exact ft14mh_fderiv_jetTrunc_congr N hF₂ hF₁ hG_ev (1, 0)
    · exact ft14mh_fderiv_jetTrunc_congr N hF₂ hF₁ hG_ev (0, 1)
    · exact ft14mh_fderiv_jetTrunc_congr N hF₂ hF₁ hG_ev (1, 1)
  have hSys_eq : ∀ r c : Fin 10,
      jetTrunc N (fun ε => trialNineDirectionSystem f₂ (ε, x) r c) =
        jetTrunc N (fun ε => trialNineDirectionSystem f₁ (ε, x) r c) := by
    intro r c
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp_rw [trialNineDirectionSystem, mh_ft14NineSystem_last]
    · simp_rw [trialNineDirectionSystem, mh_ft14NineSystem_castSucc]
      exact mh_quadRow_jetTrunc_eq N
        (fun l => ft14mh_slice_eps (mh_grid_cov_analyticAt g₁ hrdir hg₁ hx j l))
        (fun l => ft14mh_slice_eps (mh_grid_cov_analyticAt g₂ hrdir hg₂ hx j l))
        (fun l => hcov_eq j l) c
  have hSysInv_eq := ft14mh_jetTrunc_mat_inv_congr N
    (fun ε => trialNineDirectionSystem f₂ (ε, x)) (fun ε => trialNineDirectionSystem f₁ (ε, x))
    (fun r c => ft14mh_slice_eps (hSysA₂ r c)) (fun r c => ft14mh_slice_eps (hSysA₁ r c)) hDetSys₂ hSys_eq
  have hSysInvA₁ : ∀ r c : Fin 10,
      AnalyticAt ℂ (fun ε => (trialNineDirectionSystem f₁ (ε, x))⁻¹ r c) 0 :=
    fun r c => AnalyticMatrixInverse.analyticAt_inverse_component _
      (fun u v => ft14mh_slice_eps (hSysA₁ u v)) hDetSys₁ r c
  have hSysInvA₂ : ∀ r c : Fin 10,
      AnalyticAt ℂ (fun ε => (trialNineDirectionSystem f₂ (ε, x))⁻¹ r c) 0 :=
    fun r c => AnalyticMatrixInverse.analyticAt_inverse_component _
      (fun u v => ft14mh_slice_eps (hSysA₂ u v)) hDetSys₂ r c
  have hCoeff_eq : ∀ r : Fin 10,
      jetTrunc N (fun ε => trialNineDirectionCoefficients f₂ (ε, x) r) =
        jetTrunc N (fun ε => trialNineDirectionCoefficients f₁ (ε, x) r) := by
    intro r
    unfold trialNineDirectionCoefficients
    simp only [Matrix.mulVec, dotProduct]
    rw [ft14mh_jetTrunc_sum N Finset.univ _ (fun c _ => (hSysInvA₂ r c).fun_mul analyticAt_const),
      ft14mh_jetTrunc_sum N Finset.univ _ (fun c _ => (hSysInvA₁ r c).fun_mul analyticAt_const)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ft14mh_jetTrunc_mul N (hSysInvA₂ r c) analyticAt_const,
      ft14mh_jetTrunc_mul N (hSysInvA₁ r c) analyticAt_const, hSysInv_eq r c]
  have hUnpA₁ : ∀ a b : Index,
      AnalyticAt ℂ (fun ε => trialUnpack (trialNineDirectionCoefficients f₁ (ε, x)) a b) 0 := fun a b => by
    simp_rw [mh_trialUnpack_apply]
    unfold trialNineDirectionCoefficients
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (hSysInvA₁ (mhUnpackIdx a b) c).fun_mul analyticAt_const
  have hUnpA₂ : ∀ a b : Index,
      AnalyticAt ℂ (fun ε => trialUnpack (trialNineDirectionCoefficients f₂ (ε, x)) a b) 0 := fun a b => by
    simp_rw [mh_trialUnpack_apply]
    unfold trialNineDirectionCoefficients
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (hSysInvA₂ (mhUnpackIdx a b) c).fun_mul analyticAt_const
  have hUnp_eq : ∀ a b : Index,
      jetTrunc N (fun ε => trialUnpack (trialNineDirectionCoefficients f₂ (ε, x)) a b) =
        jetTrunc N (fun ε => trialUnpack (trialNineDirectionCoefficients f₁ (ε, x)) a b) := fun a b => by
    simp_rw [mh_trialUnpack_apply]
    exact hCoeff_eq (mhUnpackIdx a b)
  have hDetUnp₂ : (trialUnpack (trialNineDirectionCoefficients f₂ (0, x))).det ≠ 0 := by
    intro h0
    have hinv0 : trialMetricOfGraph f₂ 0 x = 0 := by
      unfold trialMetricOfGraph
      rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]
    rw [hA20] at hinv0
    exact ft14mh_metric_det_ne_zero (by rw [hinv0, Matrix.det_zero])
  exact ft14mh_jetTrunc_mat_inv_congr N
    (fun ε => trialUnpack (trialNineDirectionCoefficients f₂ (ε, x)))
    (fun ε => trialUnpack (trialNineDirectionCoefficients f₁ (ε, x)))
    hUnpA₂ hUnpA₁ hDetUnp₂ hUnp_eq



private theorem s5d_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 :=
  (FixedTangent.metricOver_isUnit_det ℂ).ne_zero

private theorem s5d_coordPartial_eq_hess {U : Set MPt} (hU : IsOpen U) {f : MPt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {x : MPt} (hx : x ∈ U) (b c : Index) :
    coordPartial b (coordPartial c f) x = ft13AnalyticHess f x b c := by
  have hev : coordPartial c f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single c 1) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ft14_coordPartial_eq_fderiv (hf y hy) c
  have hc_an : AnalyticAt ℂ (coordPartial c f) x :=
    (DirectionalDerivatives.analyticAt_directional (hf x hx) (Pi.single c 1)).congr
      (hev.mono fun _ h => h.symm)
  rw [ft14_coordPartial_eq_fderiv hc_an b, hev.fderiv_eq (𝕜 := ℂ)]
  rfl

private theorem s5d_jetCoeff_sum [FT14S5DenCtx] {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → JetAlgebra M)
    (k : ℕ) :
    jetCoeff M (∑ i ∈ s, F i) k = ∑ i ∈ s, jetCoeff M (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : JetAlgebra M) = algebraMap ℂ _ 0 from (map_zero _).symm,
      (C_5_jet_coeff_basic M).2.2.2.1 0 k, ite_self]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, (C_5_jet_coeff_basic M).1, ih, Finset.sum_insert ha]

private theorem s5d_jetCoeff_param_sum [FT14S5DenCtx] (M : ℕ) (g : ℕ → ℂ) {k : ℕ} (hk : k ≤ M) :
    jetCoeff M (∑ l ∈ Finset.range (M + 1), parameter M ^ l * algebraMap ℂ _ (g l)) k = g k := by
  rw [s5d_jetCoeff_sum, Finset.sum_eq_single k]
  · rw [mul_comm, ← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
      (C_5_jet_coeff_basic M).2.2.2.2.1 k k hk]
    simp
  · intro l hl hne
    have hle : l ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [mul_comm, ← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1,
      (C_5_jet_coeff_basic M).2.2.2.2.1 l k hle]
    have hne' : k ≠ l := Ne.symm hne
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hnot

private theorem s5d_jetCoeff_highestGen [FT14S5DenCtx] (N : ℕ) (c : ℂ) (k : ℕ) :
    jetCoeff (N + 1) (highestGenerator N * algebraMap ℂ _ c) k = if k = N + 1 then c else 0 := by
  rw [mul_comm, ← Algebra.smul_def, (C_5_jet_coeff_basic (N + 1)).2.1]
  unfold highestGenerator
  rw [(C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) k le_rfl]
  split_ifs <;> ring

private theorem s5d_jetTrunc_highestGen [FT14S5DenCtx] (N : ℕ) (c : ℂ) :
    jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1) * c) =
      highestGenerator N * algebraMap ℂ _ c := by
  have hp : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.fun_pow (N + 1)
  rw [ft14mh_jetTrunc_mul (N + 1) hp analyticAt_const,
    ft14_jetTrunc_pow_id (N + 1) (N + 1), ft14mh_jetTrunc_const]
  rfl

private theorem s5d_mk_eq_of_val {m : ℕ} (x : d5SymTF m) (y : d5SymTF (m + 2 - 2))
    (hval : x.1 = y.1) (hy : (Submodule.Quotient.mk y : D5Q (m + 2)) = 0) :
    (Submodule.Quotient.mk x : D5Q (m + 2)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy ⊢
  simpa only [Submodule.coe_subtype, hval] using hy

/-- **S-5 density & trace-free Schouten cancellation core**: proves `FT14StepS5DensitySpec`
from `FT14ContactToMetricSpec`, `FT13HessianPrimitive`, `FT13LinearizedCurvature`, and closed
`C_5_symbol_correction`. -/
private theorem ft14_stepS5DensityCore [FT14S5DenCtx] (hCTM : FT14ContactToMetricSpec) : FT14StepS5DensitySpec := by
  intro N P hP R_guard lower hLift C_density d_t trial next H Δc sch
    e r_n r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n
    he hr_n1 hr_nG hle_n hNextOv hOvSub hGraph_t hGraph_n hRestr_both
    hd_t hFlatDenC g_trial hSchZero hSchRead hObs hH_cg hH_pt hH_hasSum
  have hrpt_n : 0 < r_pt_n := hGraph_n.2.2.1
  have hrdir_t : 1 < r_dir_t := hGraph_t.2.2.2.1
  have hrdir_n : 1 < r_dir_n := hGraph_n.2.2.2.1
  let r_dir : ℝ := min r_dir_t r_dir_n
  have hrdir : 1 < r_dir := lt_min hrdir_t hrdir_n
  have hrdir_pos : 0 < r_dir := zero_lt_one.trans hrdir
  let U : Set MPt := ball (0 : MPt) r_pt_n
  have hUo : IsOpen U := isOpen_ball
  have h0U : (0 : MPt) ∈ U := mem_ball_self hrpt_n
  let A_t : ℂ → MetricField := trialMetricOfGraph (fun ε => ft4GraphLift trial.graph ε (false, false))
  let A_n : ℂ → MetricField := trialMetricOfGraph (fun ε => ft4GraphLift next.graph ε (false, false))
  have hAt_ball := ft14_auxMetric_analytic_on_ball (trial.graph (false, false)) hrdir_t
    (hGraph_t.2.2.2.2.2.2.1 (false, false)) (hGraph_t.2.2.2.2.2.2.2.1 (false, false))
  have hAn_ball := ft14_auxMetric_analytic_on_ball (next.graph (false, false)) hrdir_n
    (hGraph_n.2.2.2.2.2.2.1 (false, false)) (hGraph_n.2.2.2.2.2.2.2.1 (false, false))
  have hAt_an : ∀ x ∈ U, ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A_t p.1 p.2 a b) (0, x) :=
    fun x hx => (hAt_ball x (ball_subset_ball hle_n hx)).2.2.1
  have hAt_0 : ∀ x ∈ U, A_t 0 x = FixedTangent.metric :=
    fun x hx => (hAt_ball x (ball_subset_ball hle_n hx)).2.2.2
  have hAn_an : ∀ x ∈ U, ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A_n p.1 p.2 a b) (0, x) :=
    fun x hx => (hAn_ball x hx).2.2.1
  have hAn_0 : ∀ x ∈ U, A_n 0 x = FixedTangent.metric :=
    fun x hx => (hAn_ball x hx).2.2.2
  have hhol_t_sub : ∀ i : K5Chart, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (U ×ˢ ball (0 : K5Dir) r_dir) := fun i k =>
    (hGraph_t.2.2.2.2.2.2.1 i k).mono
      (Set.prod_mono (ball_subset_ball hle_n) (ball_subset_ball (min_le_left _ _)))
  have hhol_n_sub : ∀ i : K5Chart, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (U ×ˢ ball (0 : K5Dir) r_dir) := fun i k =>
    (hGraph_n.2.2.2.2.2.2.1 i k).mono
      (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _)))
  have hflat_t_sub : ∀ i : K5Chart, ∀ x ∈ U, ∀ q : K5Dir,
      residue (N + 1) (trial.graph i x q) = ft2FlatScalar i x q :=
    fun i x hx q => hGraph_t.2.2.2.2.2.2.2.1 i x (ball_subset_ball hle_n hx) q
  have hA_eq : ∀ x ∈ U, ∀ a b : Index,
      jetTrunc N (fun ε => A_n ε x a b) = jetTrunc N (fun ε => A_t ε x a b) :=
    ft14_auxMetric_jetTrunc_eq_of_graph_eq (trial.graph (false, false)) (next.graph (false, false))
      hrdir (hhol_t_sub (false, false)) (hhol_n_sub (false, false))
      (hflat_t_sub (false, false)) (hGraph_n.2.2.2.2.2.2.2.1 (false, false))
      (fun x hx q hq => hRestr_both x hx (false, false) q hq)
  have hdt0 : ∀ x ∈ U, d_t 0 x = 1 := by
    refine ft14_const_on_ball_of_eventually hrpt_n 1 (fun x hx => ?_) ?_
    · exact AnalyticAt.comp (g := fun p : ℂ × MPt => d_t p.1 p.2)
        (f := fun y : MPt => ((0 : ℂ), y)) (hd_t x hx).1 (analyticAt_const.prod analyticAt_id)
    · filter_upwards [isOpen_ball.mem_nhds h0U, hFlatDenC] with x hx h1
      have hr := congrArg (residue (N + 1)) (hd_t x hx).2
      rw [C_6_jet_trunc_residue, ft14_residue_jetCoeffLift, h1] at hr
      exact hr
  let g_mid : ℂ → MetricField := ft5RawOfAux (fun ε => ft4GraphLift next.graph ε (false, false)) d_t
  have hconf := ft13_conformal_metric_shift (U := U) (N := N)
    (fun x hx => (hd_t x hx).1) (fun x hx => (hd_t x hx).1)
    hAt_an hAn_an hdt0 hAt_0 (fun _ _ => rfl) hA_eq
  have hg_t_an : ∀ x ∈ U, ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g_trial p.1 p.2 a b) (0, x) :=
    hconf.1
  have hg_m_an : ∀ x ∈ U, ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g_mid p.1 p.2 a b) (0, x) :=
    hconf.2.1
  have hg_t0 : ∀ x ∈ U, g_trial 0 x = FixedTangent.metric := hconf.2.2.1
  have hg_eq : ∀ x ∈ U, ∀ a b : Index,
      jetTrunc N (fun ε => g_mid ε x a b) = jetTrunc N (fun ε => g_trial ε x a b) := hconf.2.2.2.1
  have hg_m0 : ∀ x ∈ U, g_mid 0 x = FixedTangent.metric := fun x hx => by
    ext a b
    have hr := congrArg (residue N) (hg_eq x hx a b)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hg_t0 x hx] at hr
    exact hr
  let h_gm : MetricField := fun x a b => ampTaylorCoeff (fun ε => g_mid ε x a b - g_trial ε x a b) (N + 1)
  let δA : MetricField := fun x a b => ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
  have hh_eq_δA : ∀ x ∈ U, ∀ a b : Index, h_gm x a b = δA x a b := by
    intro x hx a b
    have hsh := hconf.2.2.2.2 x hx a b
    have h0 : ampTaylorCoeff (fun ε : ℂ => d_t ε x - d_t ε x) (N + 1) = 0 := by
      simp only [sub_self]
      exact (ft14mh_jetTrunc_eq_zero_iff (N + 1) _).1 (ft14mh_jetTrunc_zero (N + 1)) (N + 1) le_rfl
    rw [h0] at hsh
    dsimp only [h_gm, δA, g_mid, g_trial, ft5RawOfAux, A_n, A_t] at hsh ⊢
    simpa only [mul_zero, zero_mul, sub_zero] using hsh
  have hlin := ft13_linearized_curvature_shift hUo hg_t_an hg_m_an hg_t0 hg_eq
  have hSch_t_an : ∀ x ∈ U, ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g_trial p.1) p.2 b c) (0, x) :=
    fun x hx b c => ft14_analyticAt_joint_traceFreeSchouten (hg_t_an x hx)
      (by rw [hg_t0 x hx]; exact s5d_metric_det_ne_zero) b c
  have hSch_m_an : ∀ x ∈ U, ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g_mid p.1) p.2 b c) (0, x) :=
    fun x hx b c => ft14_analyticAt_joint_traceFreeSchouten (hg_m_an x hx)
      (by rw [hg_m0 x hx]; exact s5d_metric_det_ne_zero) b c
  have hSch_t_zero : ∀ x ∈ U, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x b c) = 0 := by
    intro x hx b c
    rw [ft14mh_jetTrunc_eq_zero_iff]
    intro k hk
    refine ft14_zero_on_ball_of_eventually hrpt_n
      (fun y hy => ft14_ampTaylorCoeff_analyticAt_x (hSch_t_an y hy b c) k) ?_ x hx
    filter_upwards [hSchZero] with y hy
    exact (ft14mh_jetTrunc_eq_zero_iff N _).1 (hy b c) k hk
  have hSch_m_zero : ∀ x ∈ U, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) = 0 := fun x hx b c =>
    (hlin.2.2.2.2.1 x hx b c).1.trans (hSch_t_zero x hx b c)
  let S_trial : MPt → Index → Index → ℂ :=
    fun x b c => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) x b c) (N + 1)
  let S_mid : MPt → Index → Index → ℂ :=
    fun x b c => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) (N + 1)
  have hS_mid_ana : ∀ b c : Index, AnalyticOnNhd ℂ (fun x => S_mid x b c) U :=
    fun b c x hx => ft14_ampTaylorCoeff_analyticAt_x (hSch_m_an x hx b c) (N + 1)
  have hS_trial_ana : ∀ b c : Index, AnalyticOnNhd ℂ (fun x => S_trial x b c) U :=
    fun b c x hx => ft14_ampTaylorCoeff_analyticAt_x (hSch_t_an x hx b c) (N + 1)
  have hS_mid_eq : ∀ x ∈ U, ∀ b c : Index, S_mid x b c = S_trial x b c + ft13LinSchoutenTF h_gm x b c := by
    intro x hx b c
    have hdiff := (hlin.2.2.2.2.1 x hx b c).2
    have hm_e : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g_mid p.1) p.2 b c)
        (f := fun ε => (ε, x)) (hSch_m_an x hx b c) (analyticAt_id.prod analyticAt_const)
    have ht_e : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_trial ε) x b c) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g_trial p.1) p.2 b c)
        (f := fun ε => (ε, x)) (hSch_t_an x hx b c) (analyticAt_id.prod analyticAt_const)
    rw [ft14_ampTaylorCoeff_sub hm_e ht_e (N + 1)] at hdiff
    exact eq_add_of_sub_eq' hdiff
  -- Call M2 contract `hCTM : FT14ContactToMetricSpec`
  have hNextOv_eq : ∀ i j, next.overlap i j =
      {x | x ∈ k5Tube e r_n ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube e r_n} :=
    fun i j => congrFun (congrFun hNextOv i) j
  have hResPt_t : ∀ i j, ∀ z ∈ trial.overlap i j,
      (fun d => residue (N + 1) (trial.point i j z d)) = k5Transition i j z := by
    have hsr := (ft14mh_stage_point_residue trial hP hGraph_t.1 hGraph_t.2.1 hrdir_t
      hGraph_t.2.2.2.2.2.1).2
    intro i j z hz
    rw [← hsr i j z hz]
    funext d
    exact (ft14mh_jetLift_zero (N + 1) _).symm
  have hCTM_out := hCTM P hP R_guard lower hLift trial next H Δc
    he hr_n1 hr_nG hrpt_n hrdir hNextOv_eq hGraph_t.1 hGraph_n.1
    (ft14_fiveCoordinateLaw_mono hle_n hrdir_pos (min_le_left _ _) hGraph_t.2.2.2.2.1)
    (ft14_fiveCoordinateLaw_mono le_rfl hrdir_pos (min_le_right _ _) hGraph_n.2.2.2.2.1)
    hhol_t_sub hhol_n_sub hflat_t_sub hGraph_n.2.2.2.2.2.2.2.1 hRestr_both
    hResPt_t hOvSub hH_pt hH_cg hH_hasSum
    (fun y hy q hq => hGraph_t.2.2.2.2.2.2.2.2.1 (false, false) y (ball_subset_ball hle_n hy) q
      (ball_subset_ball (min_le_left _ _) hq))
    (fun y hy q hq => hGraph_n.2.2.2.2.2.2.2.2.1 (false, false) y hy q
      (ball_subset_ball (min_le_right _ _) hq))
  let δA_poly : ℕ → D5Tensor := fun m a b => ctmHomTaylorPoly (fun x => δA x a b) (m + 2)
  have hδA_an0 : ∀ a b : Index, AnalyticAt ℂ (fun x => δA x a b) 0 := fun a b =>
    ft14_ampTaylorCoeff_analyticAt_x ((hAn_an 0 h0U a b).fun_sub (hAt_an 0 h0U a b)) (N + 1)
  let hδA : (m : ℕ) → d5SymTF (m + 2) := fun m => ⟨δA_poly m, (hCTM_out m).choose⟩
  have hP_sch_ex := fun m =>
    ft14_symbol_obstruction_of_mk (hδA m) (hCTM_out m).choose_spec (hObs m)
  let A_poly_q : (m : ℕ) → d5SymTF (m + 2 - 2) := fun m =>
    -(sch (m + 2) + ⟨d5SchoutenTF (hδA m).1, (hP_sch_ex m).choose⟩)
  let A_poly : (m : ℕ) → d5SymTF m := fun m =>
    ⟨(A_poly_q m).1, by simpa only [Nat.add_sub_cancel] using (A_poly_q m).2⟩
  have hA_cls : ∀ m : ℕ, (Submodule.Quotient.mk (A_poly m) : D5Q (m + 2)) = 0 := fun m => by
    refine s5d_mk_eq_of_val (A_poly m) (A_poly_q m) rfl ?_
    dsimp only [A_poly_q]
    rw [Submodule.Quotient.mk_neg, Submodule.Quotient.mk_add, (hP_sch_ex m).choose_spec,
      add_neg_cancel, neg_zero]
  have hA_eq_taylor : ∀ (m : ℕ) (b c : Index) (x : MPt),
      MvPolynomial.eval x ((A_poly m).1 b c) = ampTaylorCoeff (fun t : ℂ => -S_mid (t • x) b c) m := by
    intro m b c x
    have hsm_tend : Tendsto (fun t : ℂ => t • x) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
      have hc : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℂ))).tendsto
    have hδA_eval : ∀ a b₁ y, MvPolynomial.eval y (δA_poly m a b₁) =
        ampTaylorCoeff (fun t : ℂ => h_gm (t • y) a b₁) (m + 2) := by
      intro a b₁ y
      rw [(ft14_homTaylorPoly_spec (hδA_an0 a b₁) (m + 2)).2 y]
      have hty : Tendsto (fun t : ℂ => t • y) (𝓝 (0 : ℂ)) (𝓝 (0 : MPt)) := by
        have hc : Continuous (fun t : ℂ => t • y) := continuous_id.smul continuous_const
        simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℂ))).tendsto
      refine ft14_ampTaylorCoeff_congr ?_ (m + 2)
      filter_upwards [hty.eventually (isOpen_ball.mem_nhds h0U)] with t ht
      exact (hh_eq_δA (t • y) ht a b₁).symm
    have hlin_eval : ampTaylorCoeff (fun t : ℂ => ft13LinSchoutenTF h_gm (t • x) b c) m =
        MvPolynomial.eval x (d5SchoutenTF (δA_poly m) b c) :=
      hlin.2.2.2.2.2 h0U m (δA_poly m) hδA_eval b c x
    have hsch_eval : MvPolynomial.eval x ((sch (m + 2)).1 b c) =
        ampTaylorCoeff (fun t : ℂ => S_trial (t • x) b c) m := by
      rw [(hSchRead (m + 2) (by omega)).1 b c x]
      exact (ft14_ampTaylorCoeff_swap_radial (hSch_t_an 0 h0U b c) x (N + 1) m).symm
    have hSm_slice : AnalyticAt ℂ (fun t : ℂ => S_mid (t • x) b c) 0 :=
      AnalyticAt.comp (g := fun y => S_mid y b c) (f := fun t => t • x)
        (by simpa only [zero_smul] using hS_mid_ana b c 0 h0U)
        (analyticAt_id.fun_smul analyticAt_const)
    have hSt_slice : AnalyticAt ℂ (fun t : ℂ => S_trial (t • x) b c) 0 :=
      AnalyticAt.comp (g := fun y => S_trial y b c) (f := fun t => t • x)
        (by simpa only [zero_smul] using hS_trial_ana b c 0 h0U)
        (analyticAt_id.fun_smul analyticAt_const)
    have hLin_slice : AnalyticAt ℂ (fun t : ℂ => ft13LinSchoutenTF h_gm (t • x) b c) 0 := by
      have hev : (fun t : ℂ => ft13LinSchoutenTF h_gm (t • x) b c) =ᶠ[𝓝 (0 : ℂ)]
          fun t => S_mid (t • x) b c - S_trial (t • x) b c := by
        filter_upwards [hsm_tend.eventually (isOpen_ball.mem_nhds h0U)] with t ht
        exact (eq_sub_of_add_eq' (hS_mid_eq (t • x) ht b c).symm)
      exact (hSm_slice.fun_sub hSt_slice).congr (hev.mono fun _ h => h.symm)
    have hsum_ev : (fun t : ℂ => S_mid (t • x) b c) =ᶠ[𝓝 (0 : ℂ)]
        fun t => S_trial (t • x) b c + ft13LinSchoutenTF h_gm (t • x) b c := by
      filter_upwards [hsm_tend.eventually (isOpen_ball.mem_nhds h0U)] with t ht
      exact hS_mid_eq (t • x) ht b c
    have hAp_val : (A_poly m).1 b c = -((sch (m + 2)).1 b c + d5SchoutenTF (hδA m).1 b c) := rfl
    have hh_val : (hδA m).1 = δA_poly m := rfl
    rw [hAp_val, hh_val]
    rw [map_neg, map_add, hsch_eval, ← hlin_eval, ← ft14_ampTaylorCoeff_add hSt_slice hLin_slice m,
      ← ft14_ampTaylorCoeff_congr hsum_ev m, ft14_ampTaylorCoeff_neg hSm_slice m]
  -- Apply S5-b analytic `Hess₀` primitive
  obtain ⟨f, hf_ana, hf0, hfd0, hHess⟩ := ft13_analytic_hess0_primitive hrpt_n
    (fun x b c => -S_mid x b c)
    (fun b c x hx => (hS_mid_ana b c x hx).fun_neg)
    A_poly hA_eq_taylor hA_cls
  let d_pre : ℂ → MPt → ℂ := fun ε x => d_t ε x + ε ^ (N + 1) * f x
  let den_pre : MPt → JetAlgebra (N + 1) := fun x =>
    jetCoeffLift N (C_density x) + highestGenerator N * algebraMap ℂ _ (f x)
  let g_pre : ℂ → MetricField := ft5RawOfAux (fun ε => ft4GraphLift next.graph ε (false, false)) d_pre
  have hpure := ft13_pure_conformal_curvature_shift (N := N) hUo
    (fun x hx => (hd_t x hx).1) hf_ana hAn_an hdt0 hAn_0
  have hd_pre_an : ∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d_pre p.1 p.2) (0, x) := fun x hx =>
    (hd_t x hx).1.fun_add ((analyticAt_fst.fun_pow (N + 1)).fun_mul
      (AnalyticAt.comp (g := f) (f := Prod.snd) (hf_ana x hx) analyticAt_snd))
  have hd_pre_0 : ∀ x ∈ U, d_pre 0 x = 1 := fun x hx => by
    simp only [d_pre, hdt0 x hx, zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero]
  have hden_pre_trunc : ∀ x ∈ U, den_pre x = jetTrunc (N + 1) (fun ε => d_pre ε x) := fun x hx => by
    have h1e : AnalyticAt ℂ (fun ε => d_t ε x) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_t p.1 p.2) (f := fun ε => (ε, x))
        (hd_t x hx).1 (analyticAt_id.prod analyticAt_const)
    have h2e : AnalyticAt ℂ (fun ε => ε ^ (N + 1) * f x) 0 :=
      (analyticAt_id.fun_pow (N + 1)).fun_mul analyticAt_const
    dsimp only [den_pre, d_pre]
    rw [ft14mh_jetTrunc_add (N + 1) h1e h2e, (hd_t x hx).2, s5d_jetTrunc_highestGen N (f x)]
  refine ⟨den_pre, d_pre, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `FT14LightStageDensityHyp`
    intro x hx
    exact ⟨hd_pre_an x hx, by rw [hd_pre_0 x hx]; exact one_ne_zero, hden_pre_trunc x hx⟩
  · -- (2) `∀ᶠ x in 𝓝 0, residue (N + 1) (den_pre x) = 1`
    filter_upwards [hFlatDenC] with x hx
    dsimp only [den_pre]
    rw [map_add, map_mul, ft14_residue_jetCoeffLift, hx]
    have hrh : residue (N + 1) (highestGenerator N) = 0 := by
      unfold highestGenerator
      rw [map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]
    rw [hrh, zero_mul, add_zero]
  · -- (3) `∀ x ∈ ball 0 r_pt_n, restriction N (den_pre x) = C_density x`
    intro x _
    dsimp only [den_pre]
    rw [map_add, map_mul, (C_5_jet_lift N).1, restriction_highestGenerator, zero_mul, add_zero]
  · -- (4) `∀ x ∈ ball 0 r_pt_n, ∀ b c, jetTrunc (N + 1) P°(g_pre) = 0`
    intro x hx b c
    have hg_pre_an : ∀ a₁ b₁ : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g_pre p.1 p.2 a₁ b₁) (0, x) := by
      have hsq : AnalyticAt ℂ (fun p : ℂ × MPt => d_pre p.1 p.2 ^ 2) (0, x) :=
        (hd_pre_an x hx).fun_pow 2
      have hinv : AnalyticAt ℂ (fun p : ℂ × MPt => (d_pre p.1 p.2 ^ 2)⁻¹) (0, x) :=
        hsq.fun_inv (by rw [hd_pre_0 x hx]; norm_num)
      exact fun a₁ b₁ => hinv.fun_mul (hAn_an x hx a₁ b₁)
    have hg_pre_0 : g_pre 0 x = FixedTangent.metric := by
      show ((d_pre 0 x ^ 2)⁻¹ : ℂ) • A_n 0 x = FixedTangent.metric
      rw [hd_pre_0 x hx, one_pow, inv_one, one_smul, hAn_0 x hx]
    have hSch_pre_e : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g_pre p.1) p.2 b c)
        (f := fun ε => (ε, x))
        (ft14_analyticAt_joint_traceFreeSchouten hg_pre_an
          (by rw [hg_pre_0]; exact s5d_metric_det_ne_zero) b c)
        (analyticAt_id.prod analyticAt_const)
    have hSch_m_e : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g_mid ε) x b c) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g_mid p.1) p.2 b c)
        (f := fun ε => (ε, x)) (hSch_m_an x hx b c) (analyticAt_id.prod analyticAt_const)
    rw [ft14mh_jetTrunc_eq_zero_iff]
    intro k hk
    by_cases hkN : k ≤ N
    · exact (ft14mh_jetTrunc_eq_zero_iff N _).1 ((hpure.1 x hx b c).1.trans (hSch_m_zero x hx b c)) k hkN
    · have hk1 : k = N + 1 := by omega
      subst hk1
      have hsh : ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_pre ε) x b c -
          generationTraceFreeSchouten (g_mid ε) x b c) (N + 1) =
          coordPartial b (coordPartial c f) x -
            (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
              FixedTangent.metric b c := (hpure.1 x hx b c).2
      rw [ft14_ampTaylorCoeff_sub hSch_pre_e hSch_m_e (N + 1)] at hsh
      have hhess_eq :
          coordPartial b (coordPartial c f) x -
            (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
              FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
              FixedTangent.metric b c = ft13AnalyticHess0 f x b c := by
        unfold ft13AnalyticHess0 ft13AnalyticLap
        simp_rw [s5d_coordPartial_eq_hess hUo hf_ana hx]
      rw [hhess_eq, hHess x hx b c] at hsh
      have hres := eq_add_of_sub_eq' hsh
      simpa only [S_mid, add_neg_cancel] using hres
  · -- (5) `den_pre 0 = jetCoeffLift N (C_density 0)`
    simp only [den_pre, hf0, map_zero, mul_zero, add_zero]
  · -- (6) `generationJetDerivative (N + 1) den_pre 0 v = jetCoeffLift N (generationJetDerivative N C_density 0 v)`
    intro v
    apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
    intro k hk
    rw [(C_5_jet_lift N).2.1]
    unfold generationJetDerivative
    rw [s5d_jetCoeff_param_sum (N + 1) _ hk]
    have hcoeff_den : ∀ y : MPt, jetCoeff (N + 1) (den_pre y) k =
        jetCoeff N (C_density y) k + if k = N + 1 then f y else 0 := fun y => by
      dsimp only [den_pre]
      rw [(C_5_jet_coeff_basic (N + 1)).1, (C_5_jet_lift N).2.1, s5d_jetCoeff_highestGen]
    by_cases hkN : k ≤ N
    · have hne : k ≠ N + 1 := by omega
      have hfun : (fun y => jetCoeff (N + 1) (den_pre y) k) = fun y => jetCoeff N (C_density y) k :=
        funext fun y => by rw [hcoeff_den y]; simp [hne]
      rw [hfun, s5d_jetCoeff_param_sum N _ hkN]
    · have hk1 : k = N + 1 := by omega
      subst hk1
      have hzero_rhs : jetCoeff N (∑ l ∈ Finset.range (N + 1),
          parameter N ^ l * algebraMap ℂ _ (fderiv ℂ (fun y => jetCoeff N (C_density y) l) 0 v))
          (N + 1) = 0 :=
        (C_5_jet_coeff_basic N).2.2.1 _ (N + 1) (Nat.lt_succ_self N)
      have hfun : (fun y => jetCoeff (N + 1) (den_pre y) (N + 1)) = f := funext fun y => by
        rw [hcoeff_den y, (C_5_jet_coeff_basic N).2.2.1 (C_density y) (N + 1) (Nat.lt_succ_self N)]
        simp
      rw [hzero_rhs, hfun, hfd0]
      rfl

@[expose] public section

theorem S_5_ft14_step_s5_density_v1_v1
    (h1 : T_5_2_nine_grid_right_inverse)
    (h2 : T_5_flat_charts_cocycle)
    (h3 : T_5_jet_coeff_basic)
    (h4 : T_5_jet_lift)
    (h5 : T_6_amp_coeff_spatial_deriv)
    (h6 : T_6_jet_coeff_trunc_formula)
    (h7 : T_6_jet_trunc_lift)
    (h8 : T_6_jet_trunc_residue)
    (h9 : T_6_jet_trunc_ring_hom)
    (h10 : T_6_jet_trunc_truncate)
    (h11 : T_holo_osgood)
    (h12 : T_5_ft13_linearized_curvature_v1)
    (h13 : T_5_ft13_hessian_primitive_v1)
    (h14 : T_5_ft13_contact_to_metric_v1) :
    T_5_ft14_step_s5_density_v1 := by
  have : FT14S5DenCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  intro N
  exact ft14_stepS5DensityCore h14.2.2.1 (N := N)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
