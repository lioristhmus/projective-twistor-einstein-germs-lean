module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_uniform_sources_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_optical_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_repair_coboundary_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_corrected_atlas_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_seed_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_guarded_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_scalar_lift_cocycle_of_cut_read
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-A Card A6 (`S_5_9_family_s4_step_v1_v1`)

Combines Card A5a (`T_5_9_family_s4_uniform_sources_v1`) and Card A5b
(`T_5_9_family_s4_optical_bounds_v1`) to build ONE parameter-uniform shrunk tube radius
`e := (B_opt + 2)⁻¹ * δ_t` and the jointly `(p, w)`-holomorphic optical shift
`H p i j w := ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w`, establishing
`IsFamilyUniformContactData P V' e r_t next` and all fiberwise S-4 step laws on `V'`, with zero
Cartan witness `W` dependencies.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric MvPolynomial Set Filter
open scoped NNReal Topology BigOperators

private class P59A6Ctx : Prop where
  f_hHolo : T_5_9_family_holo_tools_v1
  f_hSrc : T_5_9_family_s4_uniform_sources_v1
  f_hBnd : T_5_9_family_s4_optical_bounds_v1
  f_hCob : T_5_1_repair_coboundary_target_germ
  f_hCBr : T_5_contact_bracket_chart_naturality
  f_hCoc : T_5_flat_charts_cocycle
  f_hCon : T_5_flat_charts_contact
  f_hCAC : T_5_ft13_corrected_atlas_core_v1
  f_hGlue : T_5_ft13_repair_gluing_v1
  f_hZSeed : T_5_ft13_zero_seed_class_v1
  f_hIdCalc : T_5_ideal_calculus
  f_hJBasic : T_5_jet_coeff_basic
  f_hJTr : T_5_jet_coeff_truncate
  f_hPDeriv : T_5_poly_pderiv_hom
  f_hTRay : T_5_trial_ray_derivative
  f_hCompIn : T_6_jet_multivariate_comp_inner
  f_hJEq : T_6_jet_trunc_eq_iff_congruent
  f_hTrLift : T_6_jet_trunc_lift
  f_hTrRes : T_6_jet_trunc_residue
  f_hTrHom : T_6_jet_trunc_ring_hom
  f_hTrTr : T_6_jet_trunc_truncate
  f_hCGrd : T_c_1_cech_guarded_read_at_overlap
  f_hCRd : T_c_1_cech_read_at_overlap
  f_hFixL : T_c_1_fixed_lift
  f_hLPrim : T_c_1_local_primitive
  f_hMP : T_c_1_ray_moore_penrose.{0}
  f_hSCoc : T_c_1_scalar_lift_cocycle_of_cut_read
  f_hOsg : T_holo_osgood
  f_hSerD : T_holo_series_differentiable
  f_hSerF : T_holo_series_fderiv

private abbrev hHolo [h : P59A6Ctx] : T_5_9_family_holo_tools_v1 := h.f_hHolo
private abbrev hSrc [h : P59A6Ctx] : T_5_9_family_s4_uniform_sources_v1 := h.f_hSrc
private abbrev hBnd [h : P59A6Ctx] : T_5_9_family_s4_optical_bounds_v1 := h.f_hBnd
private abbrev hCob [h : P59A6Ctx] : T_5_1_repair_coboundary_target_germ := h.f_hCob
private abbrev hCBr [h : P59A6Ctx] : T_5_contact_bracket_chart_naturality := h.f_hCBr
private abbrev hCoc [h : P59A6Ctx] : T_5_flat_charts_cocycle := h.f_hCoc
private abbrev hCon [h : P59A6Ctx] : T_5_flat_charts_contact := h.f_hCon
private abbrev hCAC [h : P59A6Ctx] : T_5_ft13_corrected_atlas_core_v1 := h.f_hCAC
private abbrev hGlue [h : P59A6Ctx] : T_5_ft13_repair_gluing_v1 := h.f_hGlue
private abbrev hZSeed [h : P59A6Ctx] : T_5_ft13_zero_seed_class_v1 := h.f_hZSeed
private abbrev hIdCalc [h : P59A6Ctx] : T_5_ideal_calculus := h.f_hIdCalc
private abbrev hJBasic [h : P59A6Ctx] : T_5_jet_coeff_basic := h.f_hJBasic
private abbrev hJTr [h : P59A6Ctx] : T_5_jet_coeff_truncate := h.f_hJTr
private abbrev hPDeriv [h : P59A6Ctx] : T_5_poly_pderiv_hom := h.f_hPDeriv
private abbrev hTRay [h : P59A6Ctx] : T_5_trial_ray_derivative := h.f_hTRay
private abbrev hCompIn [h : P59A6Ctx] : T_6_jet_multivariate_comp_inner := h.f_hCompIn
private abbrev hJEq [h : P59A6Ctx] : T_6_jet_trunc_eq_iff_congruent := h.f_hJEq
private abbrev hTrLift [h : P59A6Ctx] : T_6_jet_trunc_lift := h.f_hTrLift
private abbrev hTrRes [h : P59A6Ctx] : T_6_jet_trunc_residue := h.f_hTrRes
private abbrev hTrHom [h : P59A6Ctx] : T_6_jet_trunc_ring_hom := h.f_hTrHom
private abbrev hTrTr [h : P59A6Ctx] : T_6_jet_trunc_truncate := h.f_hTrTr
private abbrev hCGrd [h : P59A6Ctx] : T_c_1_cech_guarded_read_at_overlap := h.f_hCGrd
private abbrev hCRd [h : P59A6Ctx] : T_c_1_cech_read_at_overlap := h.f_hCRd
private abbrev hFixL [h : P59A6Ctx] : T_c_1_fixed_lift := h.f_hFixL
private abbrev hLPrim [h : P59A6Ctx] : T_c_1_local_primitive := h.f_hLPrim
private abbrev hMP [h : P59A6Ctx] : T_c_1_ray_moore_penrose.{0} := h.f_hMP
private abbrev hSCoc [h : P59A6Ctx] : T_c_1_scalar_lift_cocycle_of_cut_read := h.f_hSCoc
private abbrev hOsg [h : P59A6Ctx] : T_holo_osgood := h.f_hOsg
private abbrev hSerD [h : P59A6Ctx] : T_holo_series_differentiable := h.f_hSerD
private abbrev hSerF [h : P59A6Ctx] : T_holo_series_fderiv := h.f_hSerF

private theorem p59a6_mpTypeZero.{u} (mp : T_c_1_ray_moore_penrose.{u}) :
    T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(mp lower).1, ?_, (mp lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  exact ((mp lower).2.1 m (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e).comp up

/-! ## Section 1: Normal homogeneity, tube shrinking, and uniform-`e` corrected contact atlas -/

private theorem p59a6_tube_sub {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem p59a6_ov_sub {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) (i j : K5Chart) :
    supplementTubeOverlap δ₁ R₁ i j ⊆ supplementTubeOverlap δ₂ R₂ i j := fun _ hz =>
  ⟨p59a6_tube_sub hδ hR hz.1, hz.2.1, p59a6_tube_sub hδ hR hz.2.2⟩

private theorem p59a6_cubicGauge_mono [P59A6Ctx]
    {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U) : h ∈ k5CubicGauge V :=
  (hIdCalc 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 h V hV hVU hh

private theorem p59a6_skyNormalScale_apply (t : ℂ) (z : P9Pt) (j : Fin 5) :
    skyNormalScale t z j = if j ∈ k5NormalIdx then t * z j else z j := by
  by_cases mem : j ∈ k5NormalIdx <;> simp [skyNormalScale, skyNormalProjection, mem]
  all_goals ring

private theorem p59a6_normal_scale_transition (t : ℂ) (i j : K5Chart) (z : P9Pt) :
    k5Transition i j (skyNormalScale t z) = skyNormalScale t (k5Transition i j z) := by
  have kap (w : P9Pt) : k5FlipKappa (skyNormalScale t w) = skyNormalScale t (k5FlipKappa w) := by
    funext d; fin_cases d <;> simp [k5FlipKappa, p59a6_skyNormalScale_apply, k5NormalIdx]; all_goals ring
  have pi (w : P9Pt) : k5FlipPi (skyNormalScale t w) = skyNormalScale t (k5FlipPi w) := by
    funext d; fin_cases d <;> simp [k5FlipPi, p59a6_skyNormalScale_apply, k5NormalIdx]; all_goals ring
  unfold k5Transition
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [a, b, pi, kap]

private theorem p59a6_normal_scale_cut (P : GenerationPresentation) (i : K5Chart) (t : ℂ) (z : P9Pt) :
    appendixCCechCut P i (skyNormalScale t z) = t • appendixCCechCut P i z := by
  funext b
  simp only [appendixCCechCut, hitBase, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [generationFlatToPhysical, p59a6_skyNormalScale_apply, k5NormalIdx]; all_goals ring

private theorem p59a6_eval_hom_scaled (d : ℕ) (f : D5Poly) (h : f ∈ d5Hom d)
    (t : ℂ) (x : Index → ℂ) : eval (t • x) f = t ^ d * eval x f := by
  classical
  have expand (y : Index → ℂ) : eval y f = ∑ e ∈ f.support, eval y (monomial e (f.coeff e)) := by
    rw [← map_sum, ← f.as_sum]
  rw [expand (t • x), expand x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have powDeg : e.prod (fun _ j => t ^ j) = t ^ d := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum,
      ← (show f.IsHomogeneous d from h).degree_eq_sum_deg_support he]
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, powDeg]; ring

private theorem p59a6_mp_cont [P59A6Ctx]
    (P : GenerationPresentation) (lower : C1HomogeneousPartial) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassMoorePenrose P lower m c s q).coeff e) := by
  have hunit : ∀ i : Index, Continuous (fun q : ℂ × ℂ => appendixCUnitChartRay P s q i) := fun i => by
    have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
        Continuous (fun q => p1Spinor b (f q) j) := by unfold p1Spinor; split <;> first | exact continuous_const | exact hf
    exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)
  have hcin : ∀ e' : Index →₀ ℕ, Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e') := fun e' => by
    let read : D5Poly →ₗ[ℂ] ℂ := (Finsupp.lapply e').comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
    simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        ((hunit i).mul (hunit j)).mul continuous_const)
  have down : Continuous (ULift.down : ULift.{0} (ℂ × ℂ) → ℂ × ℂ) := continuous_uliftDown
  have up : Continuous (ULift.up : ℂ × ℂ → ULift.{0} (ℂ × ℂ)) := continuous_uliftUp
  have hpiv : ∀ q : ℂ × ℂ, appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 :=
    fun q => by simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]
  exact ((hMP lower).2.1 m (fun q : ULift.{0} (ℂ × ℂ) => appendixCUnitChartRay P s q.down)
    (appendixCUnitChartPivot P s) (fun q => hpiv q.down) (fun i => (hunit i).comp down)
    (fun q => appendixCClassRayInput P m c s q.down) (fun j => (hcin j).comp down) e).comp up

private theorem p59a6_mp_right [P59A6Ctx]
    (P : GenerationPresentation) (lower : C1HomogeneousPartial) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (q : ℂ × ℂ) :
    wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P lower m c s q) =
      ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
  (hMP lower).1 m (appendixCUnitChartRay P s q) (appendixCUnitChartPivot P s)
    (by simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor])
    (appendixCClassRayInput P m c s q)

private theorem p59a6_weight_normal_degree
    [P59A6Ctx]
    {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation) (R : ℝ≥0) (hR : 0 < R)
    (δ r : ℝ) (nested : r ≤ R) (m : ℕ) (i j : K5Chart) :
    IsSkyNormalHomogeneousOn (sec5TubeOverlap δ r j i) (m + 3) (fixedOpticalWeight n a p C P R m i j) := by
  let c := opticalTrialClass n a p C m
  let h := appendixCFischerClassSection (m + 2) c
  let prim := appendixCComputedClassPrimitives P hPDeriv R (m + 2) c
  have graded : WScalar0 R (m + 3) prim :=
    (hLPrim.1 P R hR δ (m + 2) h (appendixCClassMoorePenrose P hPDeriv (m + 2) c)
      (fun s e => (p59a6_mp_cont P hPDeriv (m + 2) c s e).continuousOn)
      (fun s q _ => p59a6_mp_right P hPDeriv (m + 2) c s q)).1
  have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2, z 4) ∈ p1p1ChartDomain (R : ℝ) :=
    ⟨⟨hz.2.2.2.1.trans_le nested, False.elim⟩, ⟨hz.2.2.2.2.trans_le nested, False.elim⟩⟩
  intro t _ w hw _
  let z := k5Transition j i w
  let cut := appendixCCechCut P i z
  have first := p59a6_eval_hom_scaled (m + 3) _ (graded.2 i.swap (z 2, z 4) (angle hw.2.2)) t cut
  have last := p59a6_eval_hom_scaled (m + 3) _ (graded.2 j.swap (w 2, w 4) (angle hw.1)) t cut
  have read (y : P9Pt) : fixedOpticalWeight n a p C P R m i j y =
      k5Multiplier i j (k5Transition j i y) *
        eval (appendixCCechCut P i (k5Transition j i y)) (prim i.swap ((k5Transition j i y) 2, (k5Transition j i y) 4)) -
        eval (appendixCCechCut P i (k5Transition j i y)) (prim j.swap (y 2, y 4)) := rfl
  rw [read, read, p59a6_normal_scale_transition, p59a6_normal_scale_cut]
  change k5Multiplier i j (skyNormalScale t z) * _ - _ = t ^ (m + 3) * (k5Multiplier i j z * _ - _)
  have hmul : k5Multiplier i j (skyNormalScale t z) = k5Multiplier i j z := by
    simp [k5Multiplier, p59a6_skyNormalScale_apply, k5NormalIdx]
  have h2 : (2 : Fin 5) ∉ k5NormalIdx := by decide
  have h4 : (4 : Fin 5) ∉ k5NormalIdx := by decide
  rw [hmul]; simp only [p59a6_skyNormalScale_apply, h2, h4, ↓reduceIte]; rw [first, last]; ring

private theorem p59a6_inner_tube_uniform_bound
    {δ r M B s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1)
    {L : ℕ → K5Chart → K5Chart → P9Pt → ℂ}
    (hom : ∀ m i j, IsSkyNormalHomogeneousOn (sec5TubeOverlap δ r j i) (m + 3) (L m i j))
    (growth : ∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M * B ^ m) :
    ∀ m i j, ∀ w ∈ sec5TubeOverlap (s * δ) r j i,
      ‖L m i j w‖ ≤ (s ^ 3 * M) * (s * B) ^ m := by
  have rad : s * δ ≤ δ := mul_le_of_le_one_left hδ.le hs1
  let t : ℂ := s
  have ht : t ≠ 0 := by change (s : ℂ) ≠ 0; exact_mod_cast hs.ne'
  have nt : ‖t‖ = s := by simp [t, Real.norm_eq_abs, abs_of_pos hs]
  have expand {z : P9Pt} (hz : z ∈ k5Tube (s * δ) r) : skyNormalScale t⁻¹ z ∈ k5Tube δ r := by
    have pos := norm_pos_iff.mpr (inv_ne_zero ht)
    have h1 : skyNormalScale t⁻¹ z ∈ k5Tube (‖t⁻¹‖ * (s * δ)) r := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [p59a6_skyNormalScale_apply, k5NormalIdx, norm_mul] using mul_lt_mul_of_pos_left hz.1 pos
      · simpa [p59a6_skyNormalScale_apply, k5NormalIdx, norm_mul] using mul_lt_mul_of_pos_left hz.2.1 pos
      · simpa [p59a6_skyNormalScale_apply, k5NormalIdx, norm_mul] using mul_lt_mul_of_pos_left hz.2.2.1 pos
      · simpa [p59a6_skyNormalScale_apply, k5NormalIdx] using hz.2.2.2.1
      · simpa [p59a6_skyNormalScale_apply, k5NormalIdx] using hz.2.2.2.2
    simpa [norm_inv, nt, ← mul_assoc, hs.ne'] using h1
  have undo (z : P9Pt) : skyNormalScale t (skyNormalScale t⁻¹ z) = z := by
    funext d; by_cases h : d ∈ k5NormalIdx <;> simp [p59a6_skyNormalScale_apply, h, ht]
  intro m i j w hw
  let v := skyNormalScale t⁻¹ w
  have reg : v ∈ k5Overlap j i := by simpa [v, k5Overlap, p59a6_skyNormalScale_apply, k5NormalIdx] using hw.2.1
  have next : k5Transition j i v ∈ k5Tube δ r := by
    change k5Transition j i (skyNormalScale t⁻¹ w) ∈ _; rw [p59a6_normal_scale_transition]; exact expand hw.2.2
  have hv : v ∈ sec5TubeOverlap δ r j i := ⟨expand hw.1, reg, next⟩
  have scaled := hom m i j t ht v hv
    (show skyNormalScale t v ∈ sec5TubeOverlap δ r j i from (undo w).symm ▸ p59a6_ov_sub rad le_rfl j i hw)
  rw [show skyNormalScale t v = w from undo w] at scaled
  rw [scaled, norm_mul, norm_pow, nt]
  calc s ^ (m + 3) * ‖L m i j v‖ ≤ s ^ (m + 3) * (M * B ^ m) :=
        mul_le_mul_of_nonneg_left (growth m i j v hv) (pow_nonneg hs.le _)
    _ = (s ^ 3 * M) * (s * B) ^ m := by rw [pow_add, mul_pow]; ring

private theorem p59a6_normal_weight_series_ideal
    [P59A6Ctx]
    (U : Set P9Pt) (op : IsOpen U) (k : ℕ) (f : ℕ → P9Pt → ℂ)
    (hol : ∀ m, AnalyticOnNhd ℂ (f m) U)
    (degree : ∀ m, IsSkyNormalHomogeneousOn U (m + k) (f m))
    (bound : LocallyBoundedWeightSum U f) :
    (fun z => ∑' m, f m z) ∈ k5GenIdeal k5NormalIdx U k := by
  induction k generalizing f with
  | zero =>
    exact hOsg P9Pt U _ op (hSerD P9Pt ℕ U f op (fun m => (hol m).differentiableOn) bound).1
  | succ k ih =>
    let c := fun m : ℕ => ((m + k + 1 : ℕ) : ℂ)⁻¹
    let g := fun i m z => c m * p9D i (f m) z
    have normC (m : ℕ) : ‖c m‖ ≤ 1 := by
      simp only [c, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ m + k + 1 by omega))
    have hg (i : Fin 5) (m : ℕ) : AnalyticOnNhd ℂ (g i m) U := fun z hz =>
      analyticAt_const.mul
        (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).analyticAt _).comp (hol m z hz).fderiv)
    have bg (i : Fin 5) : LocallyBoundedWeightSum U (g i) := fun z hz => by
      obtain ⟨e, he, sub, u, su, hs⟩ := (hSerF P9Pt ℕ U f op (fun m => (hol m).differentiableOn) bound).2
        (Pi.single i 1) z hz
      refine ⟨e, he, sub, u, su, fun m y hy => ?_⟩
      change ‖c m * p9D i (f m) y‖ ≤ u m; rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (normC m)).trans (hs m y hy)
    have dg (i : Fin 5) (hi : i ∈ k5NormalIdx) (m : ℕ) : IsSkyNormalHomogeneousOn U (m + k) (g i m) := by
      intro t ht z hz htz
      let A := skyNormalScale t
      have eq : (fun w => f m (A w)) =ᶠ[𝓝 z] (fun w => t ^ (m + k + 1) • f m w) := by
        filter_upwards [op.mem_nhds hz, A.continuous.continuousAt.tendsto.eventually (op.mem_nhds htz)] with w hw hw'
        exact degree m t ht w hw hw'
      have left := (hol m _ htz).differentiableAt.hasFDerivAt.comp z A.hasFDerivAt
      have right := (hol m _ hz).differentiableAt.hasFDerivAt.const_smul (t ^ (m + k + 1))
      have acted := congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single i 1))
        (left.fderiv.symm.trans ((eq.fderiv_eq (𝕜 := ℂ)).trans right.fderiv))
      have eigen : A (Pi.single i 1) = t • Pi.single i (1 : ℂ) := by
        funext j; rw [show A (Pi.single i 1) j = _ from p59a6_skyNormalScale_apply t _ j]
        by_cases ij : i = j
        · subst j; simp [hi]
        · simp [ij]
      change fderiv ℂ (f m) (A z) (A (Pi.single i 1)) = t ^ (m + k + 1) * p9D i (f m) z at acted
      rw [eigen, map_smul, smul_eq_mul, pow_succ] at acted
      have hd_hom : p9D i (f m) (A z) = t ^ (m + k) * p9D i (f m) z := by
        apply mul_left_cancel₀ ht; change t * fderiv ℂ (f m) (A z) (Pi.single i 1) = _; rw [acted]; ring
      dsimp [g]; rw [hd_hom]; ring
    refine ⟨fun i z => ∑' m, g i m z, fun i hi => ih (g i) (hg i) (dg i hi) (bg i), fun z hz => ?_⟩
    have hsum (i : Fin 5) : HasSum (fun m => z i * g i m z) (z i * ∑' m, g i m z) :=
      ((hSerD P9Pt ℕ U (g i) op (fun m => (hg i m).differentiableOn) (bg i)).2 z hz).mul_left (z i)
    have euler (m : ℕ) : f m z = ∑ i ∈ k5NormalIdx, z i * g i m z := by
      have line : HasDerivAt (fun t : ℂ => skyNormalScale t z) (skyNormalProjection z) 1 := by
        have hcoord : ∀ j : Fin 5, HasFDerivAt (fun t : ℂ => skyNormalScale t z j)
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (skyNormalProjection z j)) 1 := fun j => by
          by_cases hj : j ∈ k5NormalIdx
          · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
              simpa [p59a6_skyNormalScale_apply, skyNormalProjection, hj] using
                (hasDerivAt_id (1 : ℂ)).mul_const (z j)
            exact hd.hasFDerivAt
          · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
              simpa [p59a6_skyNormalScale_apply, skyNormalProjection, hj] using
                hasDerivAt_const (1 : ℂ) (z j)
            exact hd.hasFDerivAt
        convert (hasFDerivAt_pi.mpr hcoord).hasDerivAt using 1; ext j; simp
      have one : skyNormalScale 1 z = z := by simp [skyNormalScale]
      have near := line.continuousAt.tendsto.eventually (op.mem_nhds (one.symm ▸ hz))
      have eq : (fun t : ℂ => f m (skyNormalScale t z)) =ᶠ[𝓝 1] (fun t => t ^ (m + k + 1) * f m z) := by
        filter_upwards [near, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht nt
        exact degree m t nt z hz ht
      have hproj : skyNormalProjection z = ∑ i ∈ k5NormalIdx, z i • Pi.single i (1 : ℂ) := by
        classical
        funext j
        by_cases h : j ∈ k5NormalIdx <;> simp [skyNormalProjection, Finset.sum_apply, Pi.single_apply, h]
      have eqD := ((hol m z hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 line one.symm).deriv.symm.trans
        (eq.deriv_eq.trans ((hasDerivAt_pow (m + k + 1) (1 : ℂ)).mul_const (f m z)).deriv)
      have heu : ∑ i ∈ k5NormalIdx, z i * p9D i (f m) z = ((m + k + 1 : ℕ) : ℂ) * f m z := by
        simpa [hproj, map_sum, map_smul, p9D] using eqD
      have nz : ((m + k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + k + 1 ≠ 0 by omega)
      calc f m z = c m * (((m + k + 1 : ℕ) : ℂ) * f m z) := by
            rw [← mul_assoc, show c m * ((m + k + 1 : ℕ) : ℂ) = 1 from inv_mul_cancel₀ nz, one_mul]
        _ = _ := by rw [← heu, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp [g]; ring
    exact ((hasSum_sum fun i (_ : i ∈ k5NormalIdx) => hsum i).congr_fun euler).tsum_eq

private theorem p59a6_contact_atlas_at_e
    [P59A6Ctx]
    {k n : ℕ} (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation)
    (hP : IsP59RepairPresentation P)
    {δ r M B : ℝ} (hδ : 0 < δ) (hr1 : 1 < r) (hr3 : r < (3 : ℝ)) (hB : 0 ≤ B)
    (hFin : IsFiniteContactStage C)
    (hWithin : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (hFlat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n + 1) (C.point i j w) = k5Transition i j w)
    (hPts : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (hOldAll : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i))
    (hGrowth : ∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖fixedOpticalWeight n a p C P 3 m i j z‖ ≤ M * B ^ m) :
    let e : ℝ := (B + 2)⁻¹ * δ
    let H : K5Chart → K5Chart → P9Pt → ℂ := fun i j z => ∑' m, fixedOpticalWeight n a p C P 3 m i j z
    let D : GenerationStage (n + 1) := addOpticalContactClass n P C H e r
    OpticalContactUpdateLawsIndependent n P C D H ∧
    (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
    (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
    (∀ i j, ∀ w ∈ D.overlap j i,
      HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w) (H i j w)) := by
  let s : ℝ := (B + 2)⁻¹
  have hden : 0 < B + 2 := by linarith
  have hs : 0 < s := inv_pos.mpr hden
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrat : s * B < 1 := by change (B + 2)⁻¹ * B < 1; rw [inv_mul_eq_div, div_lt_iff₀ hden, one_mul]; linarith
  let e : ℝ := s * δ
  have he : 0 < e := mul_pos hs hδ
  have he_le : e ≤ δ := mul_le_of_le_one_left hδ.le hs1
  have hr_le3 : r ≤ ((3 : ℝ≥0) : ℝ) := by norm_num; exact hr3.le
  have h3pos : (0 : ℝ≥0) < 3 := by norm_num
  let L := fixedOpticalWeight n a p C P 3
  let H : K5Chart → K5Chart → P9Pt → ℂ := fun i j z => ∑' m, L m i j z
  let D : GenerationStage (n + 1) := addOpticalContactClass n P C H e r
  have hop := fun i j => hGlue.2.2.2.2.2.1 e r i j
  have hdeg (δ' : ℝ) (m : ℕ) (i j : K5Chart) :=
    p59a6_weight_normal_degree n a p C P 3 h3pos δ' r hr_le3 m i j
  have hinner := p59a6_inner_tube_uniform_bound hδ hs hs1 (hdeg δ) hGrowth
  have hlbs (i j : K5Chart) : LocallyBoundedWeightSum (sec5TubeOverlap e r j i) (fun m => L m i j) := by
    intro z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp (hop j i) z hz
    exact ⟨ρ, hρ, hsub, fun m => (s ^ 3 * M) * (s * B) ^ m,
      (summable_geometric_of_lt_one (mul_nonneg hs.le hB) hrat).mul_left _,
      fun m w hw => hinner m i j w (hsub hw)⟩
  have hL_ana (m : ℕ) (i j : K5Chart) : AnalyticOnNhd ℂ (L m i j) (sec5TubeOverlap e r j i) := by
    have hguard := (hFixL hPDeriv).2.2.2.2.1 P 3 h3pos (m + 2) (opticalTrialClass n a p C m) i j
    have hvalid (w : P9Pt) (hw : w ∈ sec5TubeOverlap e r j i) : w ∈ appendixCAngularLiftOverlap 3 i j :=
      ⟨hw.2.1, ⟨⟨hw.1.2.2.2.1.trans_le hr_le3, False.elim⟩, ⟨hw.1.2.2.2.2.trans_le hr_le3, False.elim⟩⟩,
        ⟨⟨hw.2.2.2.2.2.1.trans_le hr_le3, False.elim⟩, ⟨hw.2.2.2.2.2.2.trans_le hr_le3, False.elim⟩⟩⟩
    intro w hw
    refine (hguard w (hvalid w hw)).congr ?_
    filter_upwards [(hop j i).mem_nhds hw] with y hy
    simp [L, fixedOpticalWeight, appendixCGuardedC1Presentation, appendixCFischerMoorePenrosePresentation,
      appendixCSetConstructedLift, appendixCGuardedReadFixedLift, appendixCComputedClassPrimitives, hvalid y hy]
  have hH_ser (i j : K5Chart) := hSerD P9Pt ℕ (sec5TubeOverlap e r j i) (fun m => L m i j)
    (hop j i) (fun m => (hL_ana m i j).differentiableOn) (hlbs i j)
  have hH_ana (i j : K5Chart) : AnalyticOnNhd ℂ (H i j) (sec5TubeOverlap e r j i) :=
    hOsg P9Pt (sec5TubeOverlap e r j i) (H i j) (hop j i) (hH_ser i j).1
  have hH_cg (i j : K5Chart) : H i j ∈ k5CubicGauge (sec5TubeOverlap e r j i) := fun w hw =>
    ⟨_, hop j i, hw, Subset.rfl, p59a6_normal_weight_series_ideal _ (hop j i) 3 (fun m => L m i j)
      (fun m => hL_ana m i j) (fun m => hdeg e m i j) (hlbs i j)⟩
  have hclosed : IsC1ScalarLiftCocycleOnTube e r H := by
    have hlaw (m : ℕ) : IsC1ScalarLiftCocycleOnTube e r (L m) := by
      let c := opticalTrialClass n a p C m
      let prim := appendixCComputedClassPrimitives P hPDeriv 3 (m + 2) c
      have hray : ∀ i, ∀ z ∈ k5Tube e r,
          wRayD (generationFlatNull P i z) (prim i.swap (z 2, z 4)) =
            (1 / 2 : ℂ) • wTensorValue (appendixCFischerClassSection (m + 2) c).1 (generationFlatNull P i z) :=
        fun i z hz => (hLPrim.1 P 3 h3pos e (m + 2) (appendixCFischerClassSection (m + 2) c)
          (appendixCClassMoorePenrose P hPDeriv (m + 2) c)
          (fun s' e' => (p59a6_mp_cont P hPDeriv (m + 2) c s' e').continuousOn)
          (fun s' q _ => p59a6_mp_right P hPDeriv (m + 2) c s' q)).2 i z
          ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans_le hr_le3, hz.2.2.2.2.trans_le hr_le3⟩
      exact hSCoc P hP.1 e r prim _ hray _ (by intro i j z _ hcom _ _ _; exact hCRd P prim i j z hcom)
    have rev {i j : K5Chart} {z : P9Pt} (hz : z ∈ sec5TubeOverlap e r i j) :
        k5Transition i j z ∈ sec5TubeOverlap e r j i := by
      obtain ⟨ok, back⟩ := hCoc.2.1 i j z hz.2.1; exact ⟨hz.2.2, ok, back.symm ▸ hz.1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      simp only [H, fun m => (hlaw m).1 i z hz, tsum_zero]
    · intro i j z hz ok w hw
      have hs' := ((hH_ser i j).2 w (rev ⟨hz, ok, hw⟩)).mul_left (k5Multiplier j i w) |>.neg
      exact (hs'.congr_fun fun m => (hlaw m).2.1 i j z hz ok hw).tsum_eq
    · intro i j k z hz ok w hw ok' v hv
      have hs1' := ((hH_ser i j).2 w (rev ⟨hz, ok, hw⟩)).mul_left (k5Multiplier j k w)
      have hs2' := (hH_ser j k).2 v (rev ⟨hw, ok', hv⟩)
      exact ((hs1'.add hs2').congr_fun fun m => (hlaw m).2.2 i j k z hz ok hw ok' hv).tsum_eq
  have hold_e (i j : K5Chart) (m : ℕ) : C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap e r j i) :=
    p59a6_cubicGauge_mono (hGlue.2.2.2.2.2.1 δ r j i) (hop j i) (p59a6_ov_sub he_le le_rfl j i)
      (hOldAll i j m)
  -- Glue `D = addOpticalContactClass n P C H e r` via `hGlue`
  let b : K5Chart → K5Chart → P9Pt → ℂ := fun i j w => -H i j w
  have back {i j : K5Chart} {z : P9Pt} (hz : z ∈ sec5TubeOverlap e r i j) :
      k5Transition i j z ∈ sec5TubeOverlap e r j i := by
    obtain ⟨ji, inv⟩ := hCoc.2.1 i j z hz.2.1; exact ⟨hz.2.2, ji, inv.symm ▸ hz.1⟩
  have hwithin_e (i j : K5Chart) : sec5TubeOverlap e r i j ⊆ C.overlap i j :=
    (p59a6_ov_sub he_le le_rfl i j).trans (hWithin i j)
  have hflat_e (i j : K5Chart) (w : P9Pt) (hw : w ∈ sec5TubeOverlap e r i j) :
      stagePointJetBody (n + 1) (C.point i j w) = k5Transition i j w :=
    hFlat i j w (p59a6_ov_sub he_le le_rfl i j hw)
  have hdef0 : ∀ i j k x, x ∈ sec5TubeOverlap e r i j → x ∈ sec5TubeOverlap e r i k →
      k5Transition i j x ∈ sec5TubeOverlap e r j k →
      sec5TrialTripleDisplacement n C i j k x = 0 ∧
      sec5TrialTripleHamiltonian n C i j k =ᶠ[𝓝 (k5Transition i k x)] 0 := by
    intro i j k x ij ik jk
    have exactTr (u v w : K5Chart) (z : P9Pt) (uv : z ∈ sec5TubeOverlap e r u v)
        (vw : k5Transition u v z ∈ sec5TubeOverlap e r v w) :
        ∀ d, generationPointComp (n + 1) (C.point v w) (C.point u v) z d = C.point u w z d :=
      (hFin.2.2.2.2.2.2 u v w z (hwithin_e _ _ uv)
        (show stagePointJetBody (n + 1) (C.point u v z) ∈ C.overlap v w from
          (hflat_e u v z uv).symm ▸ hwithin_e _ _ vw)).2
    have zV (u v w : K5Chart) (z : P9Pt) (uv : z ∈ sec5TubeOverlap e r u v)
        (vw : k5Transition u v z ∈ sec5TubeOverlap e r v w) :
        sec5TrialTripleDisplacement n C u v w z = 0 := by
      funext d; simp [sec5TrialTripleDisplacement, exactTr u v w z uv vw d, jetCoeff]
    have zH (u v w : K5Chart) (z : P9Pt) (uv : z ∈ sec5TubeOverlap e r u v)
        (uw : z ∈ sec5TubeOverlap e r u w) (vw : k5Transition u v z ∈ sec5TubeOverlap e r v w) :
        sec5TrialTripleHamiltonian n C u v w (k5Transition u w z) = 0 := by
      simp [sec5TrialTripleHamiltonian, (hCoc.2.1 u w z uw.2.1).2, zV u v w z uv vw, k5Alpha]
    have germ := hCob (sec5TubeOverlap e r) hop (fun _ _ _ h => h.2.1)
      (sec5TrialTripleHamiltonian n C) (fun _ _ _ => 0)
      (fun u v w z uv uw vw => by simp [zH u v w z uv uw vw]) i j k x ij ik jk (back ik)
    exact ⟨zV i j k x ij jk, germ.mono fun w hw => by simpa [contactSectionPush, Pi.zero_apply] using hw.symm⟩
  have hD_laws : OpticalContactUpdateLawsIndependent n P C D H := by
    refine ⟨?_, ?_, ?_, ?_, hGlue.2.2.2.1 n P C b, ?_, ?_⟩
    · apply hGlue.2.2.2.2.2.2.2.2.2.2.2.1 n
        (hGlue.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n)
        (hGlue.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n) P C b e r he hr1
      · exact fun i j d m => (hFin.2.2.2.2.1 i j d m).mono (hwithin_e i j)
      · intro i x hx d
        obtain ⟨pair, idX, _⟩ := hCoc.1 i x
        exact (hFin.2.2.1 i).2 x ((hFin.2.1 i i).2 (hwithin_e i i ⟨hx, pair, idX.symm ▸ hx⟩)) d
      · exact hflat_e
      · exact fun i j x hx => (hH_ana i j _ (back hx)).neg
      · intro i j k x ij ik jk y z
        have heq := hclosed.2.2 i j k x ij.1 ij.2.1 ij.2.2 jk.2.1 jk.2.2
        have hcomp := (hCoc.2.2.1 i j k x ij.2.1 jk.2.1).2.1
        change H i k (k5Transition j k y) = k5Multiplier j k y * H i j y + H j k (k5Transition j k y) at heq
        change k5Transition j k y = z at hcomp; rw [hcomp] at heq
        have hz0 : sec5TrialTripleHamiltonian n C i j k z = 0 := (hdef0 i j k x ij ik jk).2.self_of_nhds
        change -H j k z + k5Multiplier j k y * (-H i j y) - (-H i k z) = _; rw [hz0, heq]; ring
      · intro i j k x ij ik jk z V
        obtain ⟨hv0, hh0⟩ := hdef0 i j k x ij ik jk
        have hcomp := (hFin.2.2.2.2.2.2 i j k x (hwithin_e _ _ ij)
          (show stagePointJetBody (n + 1) (C.point i j x) ∈ C.overlap j k from
            (hflat_e i j x ij).symm ▸ hwithin_e _ _ jk)).2
        have hvec0 : p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z = 0 := by
          have hv : sec5TrialTripleHamiltonian n C i j k z = 0 := hh0.self_of_nhds
          have hd : fderiv ℂ (sec5TrialTripleHamiltonian n C i j k) z = 0 :=
            (hh0.fderiv_eq (𝕜 := ℂ)).trans (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) z).fderiv
          funext d; fin_cases d
          · simp [p81ContactVector, p9D, hv, hd]
          · simp [p81ContactVector, p9D, hd]
          · simp [p81ContactVector, p9D, hd]
          · simp [p81ContactVector, p9D, hd]
          · simp [p81ContactVector, p9D, hd]
        exact ⟨fun d => by simp [hcomp d, show V = 0 from hv0], by rw [hvec0, neg_zero]; exact hv0⟩
    · intro i j ind x hx
      obtain ⟨hzero, hdown, _⟩ := hIdCalc 5 k5NormalIdx (sec5TubeOverlap e r j i) (hop j i)
      have hClog_ana := (hzero _).1 (hdown 0 _ (hdown 1 _ (hdown 2 _ (hold_e i j (n + 1)))))
      exact hGlue.2.2.2.2.1 n P C b i j ind x (hop j i) (back hx)
        (hClog_ana _ (back hx)).differentiableAt (hH_ana i j _ (back hx)).neg.differentiableAt
        (hPts i j ind x (p59a6_ov_sub he_le le_rfl i j hx))
    · intro i j z _ d
      have hneg : p81ContactVector (b i j) (k5Transition i j z) = -p81ContactVector (H i j) (k5Transition i j z) := by
        funext s'; fin_cases s' <;> simp [b, p81ContactVector, p9D, fderiv_fun_neg] <;> ring
      change (C.point i j z d + p81ContactVector (b i j) (k5Transition i j z) d • highestGenerator n) -
          C.point i j z d = _
      rw [add_sub_cancel_left, hneg]; rfl
    · intro i j z d
      change restriction n (C.point i j z d +
        p81ContactVector (b i j) (k5Transition i j z) d • highestGenerator n) = _
      rw [map_add, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
        smul_zero, add_zero]
    · intro i j ind z; simp [D, addOpticalContactClass, sec5RepairFromCochain, ind]
    · intro gauge i j ind m hm
      obtain ⟨_, _, hadd, _, _, _, _, _, _, hcongr, _, _⟩ := hIdCalc 5 k5NormalIdx (sec5TubeOverlap e r j i) (hop j i)
      by_cases changed : P.independent i j ∧ m = n + 1
      · refine hcongr 3 _ _ (hadd 3 _ _ (hold_e i j m) (gauge i j)).1 fun w _ => ?_
        simp [D, addOpticalContactClass, sec5RepairFromCochain, changed]
      · refine hcongr 3 _ _ (hold_e i j m) fun w _ => ?_
        simp [D, addOpticalContactClass, sec5RepairFromCochain, changed]
  have hD_allCG : ∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i) := by
    intro i j m
    by_cases hch : P.independent i j ∧ m = n + 1
    · exact hD_laws.2.2.2.2.2.2 hH_cg i j hch.1 m (hch.2 ▸ le_rfl)
    · obtain ⟨_, _, _, _, _, _, _, _, _, hcongr, _, _⟩ := hIdCalc 5 k5NormalIdx (sec5TubeOverlap e r j i) (hop j i)
      exact hcongr 3 _ _ (hold_e i j m) fun w _ => by
        simp [D, addOpticalContactClass, sec5RepairFromCochain, hch]
  refine ⟨hD_laws, hH_cg, hD_allCG, fun i j w hw => ?_⟩
  refine ((hH_ser i j).2 w hw).congr_fun fun m => ?_
  exact (hCAC.1 n a p C P 3 hPDeriv (hP.2.2.2.1 hPDeriv) e r hr_le3 m i j hw).symm

/-! ## Section 2: Joint `(p, w)`-holomorphicity of `H`, `next.logCoeff`, and `next.point` -/

private theorem p59a6_joint_contact_diff
    [P59A6Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V' : Set (GenerationParam k)} {δ_t r_t M_opt B_opt : ℝ}
    {trial_filled : GenerationParam k → GenerationStage (N + 1)}
    (hV' : IsOpen V') (hδ_t : 0 < δ_t) (hB : 0 ≤ B_opt)
    (hTrLog : ∀ i j, ∀ m ≤ N + 1,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (trial_filled v.1).logCoeff i j m v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i))
    (hTrPt : ∀ i j q, ∀ l ≤ N + 1,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff (N + 1) ((trial_filled v.1).point i j v.2 q) l)
        (V' ×ˢ supplementTubeOverlap δ_t r_t i j))
    (hW_diff : ∀ m i j,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
          fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i))
    (hW_bd : ∀ p ∈ V', ∀ m i j, ∀ w ∈ sec5TubeOverlap ((B_opt + 2)⁻¹ * δ_t) r_t j i,
      ‖fixedOpticalWeight N a p (trial_filled p) P 3 m i j w‖ ≤
        ((B_opt + 2)⁻¹ ^ 3 * M_opt) * ((B_opt + 2)⁻¹ * B_opt) ^ m) :
    let e : ℝ := (B_opt + 2)⁻¹ * δ_t
    let H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ :=
      fun p i j w => ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w
    let next : GenerationParam k → GenerationStage (N + 1) :=
      fun p => addOpticalContactClass N P (trial_filled p) (H p) e r_t
    (∀ i j, ∀ m ≤ N + 1,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (next v.1).logCoeff i j m v.2)
        (V' ×ˢ supplementTubeOverlap e r_t j i)) ∧
    (∀ i j q, ∀ l ≤ N + 1,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff (N + 1) ((next v.1).point i j v.2 q) l)
        (V' ×ˢ supplementTubeOverlap e r_t i j)) := by
  dsimp only
  let s : ℝ := (B_opt + 2)⁻¹
  have hden : 0 < B_opt + 2 := by linarith
  have hs : 0 < s := inv_pos.mpr hden
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrat : s * B_opt < 1 := by change (B_opt + 2)⁻¹ * B_opt < 1; rw [inv_mul_eq_div, div_lt_iff₀ hden, one_mul]; linarith
  let e : ℝ := s * δ_t
  have he_le : e ≤ δ_t := mul_le_of_le_one_left hδ_t.le hs1
  let H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ :=
    fun p i j w => ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w
  have hop : ∀ i j, IsOpen (supplementTubeOverlap e r_t i j) := fun i j => hGlue.2.2.2.2.2.1 e r_t i j
  have hH_diff : ∀ i j, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => H v.1 i j v.2)
      (V' ×ˢ supplementTubeOverlap e r_t j i) := by
    intro i j
    have hUop : IsOpen (V' ×ˢ supplementTubeOverlap e r_t j i) := hV'.prod (hop j i)
    have hterm : ∀ m, DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
        (V' ×ˢ supplementTubeOverlap e r_t j i) := fun m =>
      (hW_diff m i j).mono (Set.prod_mono Subset.rfl (p59a6_ov_sub he_le le_rfl j i))
    have hlbs : ∀ v ∈ V' ×ˢ supplementTubeOverlap e r_t j i,
        ∃ ρ > 0, Metric.ball v ρ ⊆ V' ×ˢ supplementTubeOverlap e r_t j i ∧
          ∃ u : ℕ → ℝ, Summable u ∧
            ∀ m, ∀ w ∈ Metric.ball v ρ,
              ‖fixedOpticalWeight N a w.1 (trial_filled w.1) P 3 m i j w.2‖ ≤ u m := by
      intro v hv
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hUop v hv
      exact ⟨ρ, hρ, hsub, fun m => (s ^ 3 * M_opt) * (s * B_opt) ^ m,
        (summable_geometric_of_lt_one (mul_nonneg hs.le hB) hrat).mul_left _,
        fun m u hu => hW_bd u.1 (hsub hu).1 m i j u.2 (hsub hu).2⟩
    exact (hSerD (GenerationParam k × P9Pt) ℕ _ _ hUop hterm hlbs).1
  refine ⟨?_, ?_⟩
  · intro i j m hm
    have htr := (hTrLog i j m hm).mono (Set.prod_mono Subset.rfl (p59a6_ov_sub he_le le_rfl j i))
    by_cases hch : P.independent i j ∧ m = N + 1
    · have hsum : DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt => (trial_filled v.1).logCoeff i j m v.2 + H v.1 i j v.2)
          (V' ×ˢ supplementTubeOverlap e r_t j i) := fun v hv => (htr v hv).add (hH_diff i j v hv)
      exact hsum.congr fun v _ => by
        simp [addOpticalContactClass, sec5RepairFromCochain, hch, H]
    · exact htr.congr fun v _ => by
        simp [addOpticalContactClass, sec5RepairFromCochain, hch]
  · intro i j q l hl
    have htr := (hTrPt i j q l hl).mono (Set.prod_mono Subset.rfl (p59a6_ov_sub he_le le_rfl i j))
    have hvec_ji : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => p81ContactVector (H v.1 i j) v.2 q)
        (V' ×ˢ supplementTubeOverlap e r_t j i) := by
      have hc : ∀ m : Fin 5, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => v.2 m)
          (V' ×ˢ supplementTubeOverlap e r_t j i) := fun m =>
        ((differentiable_apply m : Differentiable ℂ (fun f : P9Pt => f m)).comp
          (f := fun v : GenerationParam k × P9Pt => v.2) differentiable_snd).differentiableOn
      have hd : ∀ m : Fin 5, DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt => p9D m (H v.1 i j) v.2)
          (V' ×ˢ supplementTubeOverlap e r_t j i) := fun m =>
        hHolo.2.2.1 hV' (hop j i) (hH_diff i j) (Pi.single m 1)
      fin_cases q
      · exact fun v hv => ((hH_diff i j v hv).sub ((hc 2 v hv).mul (hd 2 v hv))).sub ((hc 3 v hv).mul (hd 3 v hv))
      · exact hd 2
      · exact fun v hv => ((hc 2 v hv).mul (hd 0 v hv)).sub (hd 1 v hv)
      · exact fun v hv => ((hc 3 v hv).mul (hd 0 v hv)).sub (hd 4 v hv)
      · exact hd 3
    have hmaps : MapsTo (fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
        (V' ×ˢ supplementTubeOverlap e r_t i j) (V' ×ˢ supplementTubeOverlap e r_t j i) := fun u hu => by
      obtain ⟨ji, inv⟩ := hCoc.2.1 i j u.2 hu.2.2.1
      exact ⟨hu.1, hu.2.2.2, ji, inv.symm ▸ hu.2.1⟩
    have htr_map : DifferentiableOn ℂ
        (fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
        (V' ×ˢ supplementTubeOverlap e r_t i j) :=
      differentiableOn_fst.prodMk
        (DifferentiableOn.comp (g := k5Transition i j) (f := Prod.snd)
          (fun z hz => (hCon.1 i j z hz).1.differentiableWithinAt)
          differentiableOn_snd fun _ hu => hu.2.2.1)
    have hvec_pull : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => p81ContactVector (H v.1 i j) (k5Transition i j v.2) q)
        (V' ×ˢ supplementTubeOverlap e r_t i j) := fun v hv =>
      DifferentiableWithinAt.comp
        (g := fun u : GenerationParam k × P9Pt => p81ContactVector (H u.1 i j) u.2 q)
        (f := fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
        v (hvec_ji _ (hmaps hv)) (htr_map v hv) hmaps
    have hcoeff_eq : ∀ v : GenerationParam k × P9Pt,
        jetCoeff (N + 1) ((addOpticalContactClass N P (trial_filled v.1) (H v.1) e r_t).point i j v.2 q) l =
          jetCoeff (N + 1) ((trial_filled v.1).point i j v.2 q) l -
            if l = N + 1 then p81ContactVector (H v.1 i j) (k5Transition i j v.2) q else 0 := by
      intro v
      have hneg : p81ContactVector (fun w => -H v.1 i j w) (k5Transition i j v.2) q =
          -p81ContactVector (H v.1 i j) (k5Transition i j v.2) q := by
        fin_cases q <;> simp [p81ContactVector, p9D, fderiv_fun_neg] <;> ring
      change jetCoeff (N + 1) ((trial_filled v.1).point i j v.2 q +
        p81ContactVector (fun w => -H v.1 i j w) (k5Transition i j v.2) q • highestGenerator N) l = _
      rw [hneg, (hJBasic (N + 1)).1, (hJBasic (N + 1)).2.1, highestGenerator,
        (hJBasic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl]
      split_ifs <;> ring
    by_cases hlN : l = N + 1
    · refine (htr.sub hvec_pull).congr fun v _ => ?_
      rw [hcoeff_eq v, ite_eq_left hlN]; rfl
    · refine htr.congr fun v _ => ?_
      rw [hcoeff_eq v, ite_eq_right hlN, sub_zero]

/-! ## Section 3: Helper to shrink `Sec5StepRepair` from `trial` to `next` -/

private theorem p59a6_shrink_stepRepair [P59A6Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {prev : GenerationStage N} {zeroLift trial trial1 next : GenerationStage (N + 1)}
    {T_read : SourceStageReadout}
    {D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hRep : Sec5StepRepair P a p prev
      ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hch_eq : trial1.chart = trial.chart) (hov_eq : trial1.overlap = trial.overlap)
    (hlog_eq : trial1.logCoeff = trial.logCoeff) (hpt_eq : trial1.point = trial.point)
    (hdef_eq : next.trialDefect = D_trial)
    (hTrOp : ∀ i j, IsOpen (trial.overlap i j)) (hNxOp : ∀ i j, IsOpen (next.overlap i j))
    (hch_sub : ∀ i, next.chart i ⊆ trial.chart i)
    (hov_sub : ∀ i j, next.overlap i j ⊆ trial.overlap i j) :
    Sec5StepRepair P a p prev
      ⟨next, sec5JunkReadout, zeroLift, trial1, T_read,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  rcases hRep with ⟨hUnrep, hFin, _, hRepCG, hRepCob, hTrLog, hTrPt, _, hOvPrev, hChPrev, hSeedCG⟩
  have hFin1 : IsFiniteContactStage trial1 := by
    rcases hFin with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hch_eq] using h1
    · simpa only [hch_eq, hov_eq] using h2
    · simpa only [hch_eq, hov_eq, hpt_eq] using h3
    · simpa only [hch_eq, hov_eq, hpt_eq] using h4
    · simpa only [hov_eq, hpt_eq] using h5
    · simpa only [hov_eq, hpt_eq] using h6
    · simpa only [hov_eq, hpt_eq] using h7
  refine ⟨⟨fun i j => (hov_sub i j).trans (hUnrep.1 i j),
    fun i j hij z hz => hUnrep.2.1 i j hij z (hov_sub j i hz),
    fun hN0 => ⟨fun z hz => (hUnrep.2.2.1 hN0).1 z (hov_sub _ _ hz),
      fun z hz => (hUnrep.2.2.1 hN0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hUnrep.2.2.2.1 i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hUnrep.2.2.2.2.1 i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => by
      rw [hdef_eq]; exact hUnrep.2.2.2.2.2 i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    hFin1, fun i j => by rw [hov_eq]; exact hov_sub i j,
    fun i j => by
      rw [hdef_eq]; exact p59a6_cubicGauge_mono (hTrOp j i) (hNxOp j i) (hov_sub j i) (hRepCG i j),
    fun i j l z hz1 hz2 hz3 => by
      rw [hdef_eq]; exact hRepCob i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hz3),
    fun i j hij z hz => by
      rw [hlog_eq, hdef_eq]; exact hTrLog i j hij z (hov_sub j i hz),
    fun i j hij z hz q => by
      rw [hov_eq] at hz; rw [hpt_eq, hlog_eq]; exact hTrPt i j hij z hz q,
    fun i => by rw [hch_eq]; exact hch_sub i,
    fun i j => (hov_sub i j).trans (hOvPrev i j),
    fun i => (hch_sub i).trans (hChPrev i),
    fun hN0 i j hij => p59a6_cubicGauge_mono (hTrOp j i) (hNxOp j i) (hov_sub j i) (hSeedCG hN0 i j hij)⟩

private theorem p59a6_fiber_pack
    [P59A6Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t e : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {zeroLift trial trial_d trial_filled next : GenerationParam k → GenerationStage (N + 1)}
    {T_read : GenerationParam k → SourceStageReadout}
    {D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    {H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hV'V : V' ⊆ V) (hV'base : V' ⊆ a.base) (hδ_t : 0 < δ_t) (hr_t1 : 1 < r_t) (hr_t3 : r_t < (3 : ℝ))
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hTr : IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial)
    (hRestr : ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_t, restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q)
    (hRep : ∀ p ∈ V, Sec5StepRepair P a p (S_prev p).1
      ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout, zeroLift p, trial p,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hSeed0 : N = 0 → ∀ p ∈ V, D_trial p = 0 ∧
      (∀ z ∈ (trial p).overlap (false, false) (true, false),
        (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ (trial p).overlap (false, false) (false, true),
        (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))
    (hTrialD : ∀ p, trial_d p = { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) })
    (hTrialF : ∀ p, trial_filled p = { trial_d p with
      trialSchouten := ft3TrialSchoutenOf N (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)),
      opticalClass := fun m => Submodule.Quotient.mk (ft3TrialSchoutenOf N (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) m),
      trialRecord := fun m => trialCoefficientRecord (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)) (N + 1) (m - 2) })
    (hNextDef : ∀ p, next p = { addOpticalContactClass N P (trial_filled p) (H p) e r_t with trialDefect := D_trial p })
    (hFib : ∀ p ∈ V',
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)
      FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity (S_prev p).1) ft14LightConstBundle (T_read p) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) ∧
      (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
        g_trial q.1 q.2 a₁ b₁ = g_trial q.1 q.2 b₁ a₁) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), g_trial 0 x = FixedTangent.metric) ∧
      (∀ m, 2 ≤ m → ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
        d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0) ∧
      (∀ r a₁ j : ℕ,
        residuePlusComp r (trialCoefficientRecord g_trial (N + 1) (r + 2 - 2)).1 a₁ j =
          ampTaylorCoeff (fun ε => residuePlusComp r
            (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1) ∧
        residueMinusComp r (trialCoefficientRecord g_trial (N + 1) (r + 2 - 2)).2 a₁ j =
          ampTaylorCoeff (fun ε => residueMinusComp r
            (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r) a₁ j) (N + 1)))
    (hAtlas_p : ∀ p ∈ V',
      OpticalContactUpdateLawsIndependent N P (trial_filled p) (addOpticalContactClass N P (trial_filled p) (H p) e r_t) (H p) ∧
      (∀ i j, H p i j ∈ k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j m, (addOpticalContactClass N P (trial_filled p) (H p) e r_t).logCoeff i j m ∈
        k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j, ∀ w ∈ (addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass N a p (trial_filled p) m) i j w) (H p i j w)))
    (hNxCh_sub : ∀ p ∈ V', ∀ i, (next p).chart i ⊆ (trial p).chart i)
    (hNxOv_sub : ∀ p ∈ V', ∀ i j, (next p).overlap i j ⊆ (trial p).overlap i j)
    (hLow : ∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (next p).overlap j i, ∀ t ≤ N,
      (next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z)
    (p : GenerationParam k) (hp : p ∈ V') :
    let d_trial := ft4LiftedDensity (S_prev p).1
    let g_trial := ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) d_trial
    let schouten := ft3TrialSchoutenOf N g_trial
    let record := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2)
    (∀ i, (next p).chart i ⊆ (trial p).chart i) ∧
    (∀ i j, (next p).overlap i j ⊆ (trial p).overlap i j) ∧
    (next p).trialDefect = D_trial p ∧
    (∀ m, (next p).trialSchouten m = schouten m ∧
      (next p).opticalClass m = Submodule.Quotient.mk (schouten m) ∧
      (next p).trialRecord m = record m) ∧
    FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t d_trial ft14LightConstBundle (T_read p) ∧
    let trial1 : GenerationStage (N + 1) :=
      { trial_d p with
        cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState (T_read p).lift ε i z q) }
    Sec5StepRepair P a p (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
    Sec5StepTrialReadout (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
    Sec5StepTrialCurvature
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
    Sec5StepCorrectedAtlas P a p (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
    (∀ i j, H p i j ∈ k5CubicGauge ((next p).overlap j i)) ∧
    (∀ i j, ∀ z ∈ (next p).overlap i j, ∀ d : Fin 5,
      (next p).point i j z d - (trial p).point i j z d =
        -(p81ContactVector (H p i j) (k5Transition i j z) d) • highestGenerator N) ∧
    (∀ i j, ∀ w ∈ (next p).overlap j i,
      HasSum
        (fun m : ℕ => P.liftCorrection (m + 2)
          (-d5L (m + 2) ((next p).opticalClass (m + 2)) +
            d5Iota (m + 2)
              (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) -
                (next p).trialRecord (m + 2))) i j w)
        (H p i j w)) := by
  dsimp only
  have hpV := hV'V hp
  obtain ⟨hT_can, hSchZero, hSym, hFlat, hSchRead, hRecRead⟩ := hFib p hp
  obtain ⟨hLaws, hH_cg, hAllCG, hSumAll⟩ := hAtlas_p p hp
  let trial1 : GenerationStage (N + 1) :=
    { trial_d p with
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState (T_read p).lift ε i z q) }
  have htd_ch : (trial_d p).chart = (trial p).chart := by rw [hTrialD]
  have htd_ov : (trial_d p).overlap = (trial p).overlap := by rw [hTrialD]
  have htd_log : (trial_d p).logCoeff = (trial p).logCoeff := by rw [hTrialD]
  have htd_pt : (trial_d p).point = (trial p).point := by rw [hTrialD]
  have htd_gr : (trial_d p).graph = (trial p).graph := by rw [hTrialD]
  have hT_raw : (T_read p).lift.rawMetric =
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1) := by
    simpa only [htd_gr] using hT_can.2.2.2.2.2.2.1
  have hnx_def : (next p).trialDefect = D_trial p := by rw [hNextDef]
  have hnx_ov : (next p).overlap = (addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap := by rw [hNextDef]
  have hnx_ch : (next p).chart = (addOpticalContactClass N P (trial_filled p) (H p) e r_t).chart := by rw [hNextDef]
  have hnx_log : (next p).logCoeff = (addOpticalContactClass N P (trial_filled p) (H p) e r_t).logCoeff := by rw [hNextDef]
  have hnx_pt : (next p).point = (addOpticalContactClass N P (trial_filled p) (H p) e r_t).point := by rw [hNextDef]
  have hnx_sch : (next p).trialSchouten = (trial_filled p).trialSchouten := by
    rw [hNextDef]; rfl
  have hnx_oc : (next p).opticalClass = (trial_filled p).opticalClass := by
    rw [hNextDef]; rfl
  have hnx_rec : (next p).trialRecord = (trial_filled p).trialRecord := by
    rw [hNextDef]; rfl
  have hRep_nx : Sec5StepRepair P a p (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    p59a6_shrink_stepRepair (hRep p hpV) htd_ch htd_ov htd_log htd_pt hnx_def
      (fun i j => ((hTr.1.2.2.2.1 p hpV).2.1 i j).1)
      (fun i j => by rw [hnx_ov]; exact (hLaws.1.2.1 i j).1) (hNxCh_sub p hp) (hNxOv_sub p hp)
  have hTrRead : Sec5StepTrialReadout (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    ⟨hT_can.2.2.2.2.2.2.2.2.2.1,
     fun x _ => by change (trial_d p).density x = _; rw [hTrialD],
     hSchZero.mono fun x hx => by rw [hT_raw]; exact hx,
     hSym.mono fun q hq => by rw [hT_raw]; exact hq,
     hFlat.mono fun x hx => by rw [hT_raw]; exact hx⟩
  have hTrCurv : Sec5StepTrialCurvature
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    ⟨fun r a₁ b₁ v => by rw [hT_raw, hnx_sch, hTrialF]; exact (hSchRead (r + 2) (by omega)).1 a₁ b₁ v,
     fun r a₁ j => by rw [hT_raw, hnx_rec, hTrialF]; exact hRecRead r a₁ j,
     fun _ _ => by rw [hnx_oc, hnx_sch, hTrialF],
     fun m hm => by rw [hnx_oc, hTrialF]; exact (hSchRead m hm).2⟩
  have hSeed_nx : N = 0 →
      (∀ z ∈ (next p).overlap (false, false) (true, false),
        (next p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ (next p).overlap (false, false) (false, true),
        (next p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) := by
    intro hN0; subst hN0
    obtain ⟨hD0, hSp, hSm⟩ := hSeed0 rfl p hpV
    have hRep0 : Sec5StepRepair P a p (S_prev p).1
        ⟨{ trial p with trialDefect := 0 }, sec5JunkReadout, zeroLift p, trial p,
          sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
      have h := hRep p hpV; rwa [hD0] at h
    have hZ0 := hZSeed P 3 a hP.1 hP.2.2.1 hIn p (hV'base hp) (S_prev p).1 (S_prev p).2
      (hS.2.2.2.2.2.2.2.2.1 p hpV).1 δ_t r_t (zeroLift p) (trial p) r_pt_t r_dir_t ρ₀_t (T_read p)
      hδ_t hr_t1 hr_t3 (hTr.1.2.2.1 p hpV).1 (hTr.1.2.2.1 p hpV).2
      (hTr.1.2.2.2.2.2.1 p hpV) hRep0 (hTr.2.2.2.2.1 p hpV) (hRestr p hpV)
      (hTr.2.2.2.2.2.1 p hpV) (by rw [← hTrialD]; exact hT_can) hSchRead
    have hH0 : ∀ i j, ∀ w ∈ (next p).overlap j i, H p i j w = 0 := fun i j w hw => by
      have hw' : w ∈ (addOpticalContactClass 0 P (trial_filled p) (H p) e r_t).overlap j i := by
        rwa [← hnx_ov]
      have hterm0 : ∀ m, P.liftCorrection (m + 2) (opticalTrialClass 0 a p (trial_filled p) m) i j w = 0 := fun m => by
        have hcl0 : opticalTrialClass 0 a p (trial_filled p) m = 0 := by
          rw [hTrialF, hTrialD]; exact hZ0 m
        rw [hcl0, hP.2.2.2.2.1 (m + 2) (by omega)]; rfl
      exact ((hSumAll i j w hw').congr_fun fun m => (hterm0 m).symm).unique hasSum_zero
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [hnx_log, hLaws.2.2.2.2.2.1 (true, false) (false, false) hP.1.1 z,
        hH0 (true, false) (false, false) z hz, add_zero]
      have : (trial_filled p).logCoeff = (trial p).logCoeff := by rw [hTrialF, hTrialD]
      rw [this]; exact hSp z (hNxOv_sub p hp _ _ hz)
    · rw [hnx_log, hLaws.2.2.2.2.2.1 (false, true) (false, false) hP.1.2.1 z,
        hH0 (false, true) (false, false) z hz, add_zero]
      have : (trial_filled p).logCoeff = (trial p).logCoeff := by rw [hTrialF, hTrialD]
      rw [this]; exact hSm z (hNxOv_sub p hp _ _ hz)
  have hFin_nx : IsFiniteContactStage (next p) := by
    rcases hLaws.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hnx_ch] using h1
    · simpa only [hnx_ch, hnx_ov] using h2
    · simpa only [hnx_ch, hnx_ov, hnx_pt] using h3
    · simpa only [hnx_ch, hnx_ov, hnx_pt] using h4
    · simpa only [hnx_ov, hnx_pt] using h5
    · simpa only [hnx_ov, hnx_pt] using h6
    · simpa only [hnx_ov, hnx_pt] using h7
  have hCorrAtlas : Sec5StepCorrectedAtlas P a p (S_prev p).1
      ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
    ⟨fun i j hij z hz => by
        have hz' : z ∈ (addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i := by
          rwa [← hnx_ov]
        have h := hSumAll i j z hz'
        have hlog_tf : (trial_filled p).logCoeff = (trial_d p).logCoeff := by rw [hTrialF]
        rw [hnx_log, hLaws.2.2.2.2.2.1 i j hij z, hlog_tf, add_sub_cancel_left]
        simpa only [opticalTrialClass, hnx_oc, hnx_rec] using h,
     hLow p hp, hFin_nx,
     fun i j hij z hz q => by
       rw [hnx_ov] at hz; rw [hnx_pt, hnx_log]; exact congrFun (hLaws.2.1 i j hij z hz) q,
     fun i j m => by rw [hnx_log, hnx_ov]; exact hAllCG i j m, hSeed_nx⟩
  refine ⟨hNxCh_sub p hp, hNxOv_sub p hp, hnx_def,
    fun m => ⟨by rw [hnx_sch, hTrialF], by rw [hnx_oc, hTrialF], by rw [hnx_rec, hTrialF]⟩,
    hT_can, hRep_nx, hTrRead, hTrCurv, hCorrAtlas,
    fun i j => by rw [hnx_ov]; exact hH_cg i j,
    fun i j z hz d => by
      rw [hnx_ov] at hz; rw [hnx_pt]
      have htf_pt : (trial_filled p).point = (trial p).point := by rw [hTrialF, hTrialD]
      rw [← htf_pt]; exact hLaws.2.2.1 i j z hz d,
    fun i j w hw => by
      rw [hnx_ov] at hw
      simpa only [opticalTrialClass, hnx_oc, hnx_rec] using hSumAll i j w hw⟩

private theorem p59a6_atlas_and_contact
    [P59A6Ctx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ_t r_t r_pt_t r_dir_t ρ₀_t M_opt B_opt : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {trial trial_filled : GenerationParam k → GenerationStage (N + 1)}
    {D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hP : IsP59RepairPresentation P) (hV' : IsOpen V') (hV'V : V' ⊆ V)
    (hδ_t : 0 < δ_t) (hr_t1 : 1 < r_t) (hr_t3 : r_t < (3 : ℝ)) (hB_opt : 0 ≤ B_opt)
    (hTr : IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial)
    (hPrevLog : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ N,
      (trial p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z)
    (hTF_ch : ∀ p, (trial_filled p).chart = (trial p).chart)
    (hTF_ov : ∀ p, (trial_filled p).overlap = (trial p).overlap)
    (hTF_log : ∀ p, (trial_filled p).logCoeff = (trial p).logCoeff)
    (hTF_pt : ∀ p, (trial_filled p).point = (trial p).point)
    (hOptBd : ∀ p ∈ V', ∀ (m : ℕ) (i j : K5Chart), ∀ z ∈ sec5TubeOverlap δ_t r_t j i,
      ‖fixedOpticalWeight N a p (trial_filled p) P 3 m i j z‖ ≤ M_opt * B_opt ^ m)
    (hW_diff : ∀ (m : ℕ) (i j : K5Chart),
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i)) :
    let s : ℝ := (B_opt + 2)⁻¹
    let e : ℝ := s * δ_t
    let H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ :=
      fun p i j w => ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w
    let next : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { addOpticalContactClass N P (trial_filled p) (H p) e r_t with trialDefect := D_trial p }
    0 < e ∧ e ≤ δ_t ∧
    IsFamilyUniformContactData P V' e r_t next ∧
    (∀ p ∈ V',
      OpticalContactUpdateLawsIndependent N P (trial_filled p)
        (addOpticalContactClass N P (trial_filled p) (H p) e r_t) (H p) ∧
      (∀ i j, H p i j ∈ k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j m, (addOpticalContactClass N P (trial_filled p) (H p) e r_t).logCoeff i j m ∈
        k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j, ∀ w ∈ (addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass N a p (trial_filled p) m) i j w) (H p i j w))) ∧
    (∀ p ∈ V', ∀ i, (next p).chart i ⊆ (trial p).chart i) ∧
    (∀ p ∈ V', ∀ i j, (next p).overlap i j ⊆ (trial p).overlap i j) ∧
    (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (next p).overlap j i, ∀ t ≤ N,
      (next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) := by
  dsimp only
  let s : ℝ := (B_opt + 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let e : ℝ := s * δ_t
  have he : 0 < e := mul_pos hs hδ_t
  have he_le : e ≤ δ_t := mul_le_of_le_one_left hδ_t.le hs1
  let H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ :=
    fun p i j w => ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w
  let next : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { addOpticalContactClass N P (trial_filled p) (H p) e r_t with trialDefect := D_trial p }
  have hAtlas_p : ∀ p ∈ V',
      OpticalContactUpdateLawsIndependent N P (trial_filled p)
        (addOpticalContactClass N P (trial_filled p) (H p) e r_t) (H p) ∧
      (∀ i j, H p i j ∈ k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j m, (addOpticalContactClass N P (trial_filled p) (H p) e r_t).logCoeff i j m ∈
        k5CubicGauge ((addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i)) ∧
      (∀ i j, ∀ w ∈ (addOpticalContactClass N P (trial_filled p) (H p) e r_t).overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass N a p (trial_filled p) m) i j w) (H p i j w)) := by
    intro p hp
    have hpV := hV'V hp
    have htf_fin : IsFiniteContactStage (trial_filled p) := by
      rcases hTr.1.2.2.2.1 p hpV with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hTF_ch p] using h1
      · simpa only [hTF_ch p, hTF_ov p] using h2
      · simpa only [hTF_ch p, hTF_ov p, hTF_pt p] using h3
      · simpa only [hTF_ch p, hTF_ov p, hTF_pt p] using h4
      · simpa only [hTF_ov p, hTF_pt p] using h5
      · simpa only [hTF_ov p, hTF_pt p] using h6
      · simpa only [hTF_ov p, hTF_pt p] using h7
    have htf_ov : ∀ i j, sec5TubeOverlap δ_t r_t i j ⊆ (trial_filled p).overlap i j := fun i j => by
      rw [hTF_ov p, (hTr.1.2.2.1 p hpV).2]; exact Subset.rfl
    have htf_flat : ∀ i j w, w ∈ sec5TubeOverlap δ_t r_t i j →
        stagePointJetBody (N + 1) ((trial_filled p).point i j w) = k5Transition i j w := fun i j w hw => by
      rw [hTF_pt p]; exact hTr.1.2.2.2.2.2.2.1 p hpV i j w (by rw [← hTF_ov p]; exact htf_ov i j hw)
    have htf_pts : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ_t r_t i j,
        (trial_filled p).point i j z = generationPointFromLog (N + 1) ((trial_filled p).logCoeff i j) i j z :=
      fun i j hij z hz => funext fun q => by
        rw [hTF_pt p, hTF_log p]
        exact hTr.1.2.2.2.2.1 p hpV i j hij z (by rw [← hTF_ov p]; exact htf_ov i j hz) q
    have htf_cg : ∀ i j m, (trial_filled p).logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ_t r_t j i) :=
      fun i j m => by
        rw [hTF_log p]
        have h := hTr.1.2.2.2.2.2.1 p hpV i j m
        rwa [(hTr.1.2.2.1 p hpV).2] at h
    exact p59a6_contact_atlas_at_e a p (trial_filled p) P hP hδ_t hr_t1 hr_t3 hB_opt
      htf_fin htf_ov htf_flat htf_pts htf_cg (hOptBd p hp)
  have hinner_bd : ∀ p ∈ V', ∀ m i j, ∀ w ∈ sec5TubeOverlap e r_t j i,
      ‖fixedOpticalWeight N a p (trial_filled p) P 3 m i j w‖ ≤
        (s ^ 3 * M_opt) * (s * B_opt) ^ m := fun p hp =>
    p59a6_inner_tube_uniform_bound hδ_t hs hs1
      (fun m i j => p59a6_weight_normal_degree N a p (trial_filled p) P 3 (by norm_num)
        δ_t r_t (by norm_num; exact hr_t3.le) m i j)
      (hOptBd p hp)
  obtain ⟨hNextLogDiff, hNextPtDiff⟩ := p59a6_joint_contact_diff hV' hδ_t hB_opt
    (fun i j m hm => ((hTr.1.2.2.2.2.2.2.2.1 i j m hm).mono (Set.prod_mono hV'V Subset.rfl)).congr
      fun v _ => by rw [hTF_log v.1])
    (fun i j q l hl => ((hTr.1.2.2.2.2.2.2.2.2 i j q l hl).mono (Set.prod_mono hV'V Subset.rfl)).congr
      fun v _ => by rw [hTF_pt v.1])
    hW_diff hinner_bd
  have hNxCh_sub : ∀ p ∈ V', ∀ i, (next p).chart i ⊆ (trial p).chart i := fun p hp i => by
    change k5Tube e r_t ⊆ (trial p).chart i; rw [(hTr.1.2.2.1 p (hV'V hp)).1]; exact p59a6_tube_sub he_le le_rfl
  have hNxOv_sub : ∀ p ∈ V', ∀ i j, (next p).overlap i j ⊆ (trial p).overlap i j := fun p hp i j => by
    change supplementTubeOverlap e r_t i j ⊆ (trial p).overlap i j
    rw [(hTr.1.2.2.1 p (hV'V hp)).2]; exact p59a6_ov_sub he_le le_rfl i j
  have hNextFlat : ∀ p ∈ V', ∀ i j, ∀ z ∈ (next p).overlap i j,
      (fun q => residue (N + 1) ((next p).point i j z q)) = k5Transition i j z := by
    intro p hp i j z hz
    have hshift := (hAtlas_p p hp).1.2.2.1 i j z hz
    have hres_hg : residue (N + 1) (highestGenerator N) = 0 := by
      rw [highestGenerator, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]
    funext q
    have h1 : (next p).point i j z q = (trial p).point i j z q +
        -(p81ContactVector (H p i j) (k5Transition i j z) q) • highestGenerator N := by
      have hs' := hshift q
      change (next p).point i j z q - (trial_filled p).point i j z q = _ at hs'
      rw [hTF_pt p] at hs'
      rw [← hs']; abel
    rw [h1, map_add, map_smul, hres_hg, smul_zero, add_zero]
    exact congrFun (hTr.1.2.2.2.2.2.2.1 p (hV'V hp) i j z (hNxOv_sub p hp i j hz)) q
  have hLow : ∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (next p).overlap j i, ∀ t ≤ N,
      (next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z := fun p hp i j hij z hz t ht => by
    rw [(hAtlas_p p hp).1.2.2.2.2.1 i j z t ht, hTF_log p]
    exact hPrevLog p (hV'V hp) i j hij z (hNxOv_sub p hp j i hz) t ht
  exact ⟨he, he_le,
    ⟨he, hr_t1, fun _ _ => ⟨rfl, rfl⟩,
     fun p hp => (hAtlas_p p hp).1.1,
     fun p hp i j hij z hz q => congrFun ((hAtlas_p p hp).1.2.1 i j hij z hz) q,
     fun p hp => (hAtlas_p p hp).2.2.1,
     hNextFlat, hNextLogDiff, hNextPtDiff⟩,
    hAtlas_p, hNxCh_sub, hNxOv_sub, hLow⟩

private theorem p59a6_main
    [P59A6Ctx] :
    T_5_9_family_s4_step_v1 := by
  intro k N P a V V' δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t S_prev zeroLift trial D_trial
    hP hIn hV' hVc hV'sub hS hTr _hδ_le _hr_le hr_t3 hr_pt_le hRestr hPrevLog hRep hSeed0
  dsimp only
  have hV'V : V' ⊆ V := subset_closure.trans hV'sub
  have hV'base : V' ⊆ a.base := hV'V.trans hS.2.1
  have hδ_t : 0 < δ_t := hTr.1.1
  have hr_t1 : 1 < r_t := hTr.1.2.1
  let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
  let trial_filled : GenerationParam k → GenerationStage (N + 1) := fun p =>
    let g_tr := ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (ft4LiftedDensity (S_prev p).1)
    { trial_d p with
      trialSchouten := ft3TrialSchoutenOf N g_tr
      opticalClass := fun m => Submodule.Quotient.mk (ft3TrialSchoutenOf N g_tr m)
      trialRecord := fun m => trialCoefficientRecord g_tr (N + 1) (m - 2) }
  obtain ⟨T_read, L_pot, J_pot, H_rec, D_rec, hL_pot, hJ_pot, hH_rec, hD_rec, hFib, hPot, hRec, hW_diff⟩ :=
    hSrc hP hIn hV' hVc hV'sub hS hTr hr_t3 hr_pt_le hRestr
  obtain ⟨M_opt, B_opt, _hM_opt, hB_opt, hOptBd⟩ :=
    hBnd N a P V' trial_filled δ_t r_t L_pot J_pot H_rec D_rec hIn hV'base hδ_t hr_t1 hr_t3
      hL_pot hJ_pot hH_rec hD_rec hPot hRec
  obtain ⟨he, he_le, hCont, hAtlas_p, hNxCh_sub, hNxOv_sub, hLow⟩ :=
    p59a6_atlas_and_contact (a := a) (S_prev := S_prev) (trial := trial) (trial_filled := trial_filled)
      (D_trial := D_trial) hP hV' hV'V hδ_t hr_t1 hr_t3 hB_opt hTr hPrevLog
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hOptBd hW_diff
  let e : ℝ := (B_opt + 2)⁻¹ * δ_t
  let H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ :=
    fun p i j w => ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w
  let next : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { addOpticalContactClass N P (trial_filled p) (H p) e r_t with trialDefect := D_trial p }
  exact ⟨e, next, T_read, H, he, he_le, hCont, hLow,
    fun p hp => p59a6_fiber_pack hP hIn hV'V hV'base hδ_t hr_t1 hr_t3
      hS hTr hRestr hRep hSeed0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hFib hAtlas_p hNxCh_sub hNxOv_sub hLow p hp⟩

@[expose] public section

theorem S_5_9_family_s4_step_v1_v2
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_src : T_5_9_family_s4_uniform_sources_v1)
    (h_bnd : T_5_9_family_s4_optical_bounds_v1)
    (h_cob : T_5_1_repair_coboundary_target_germ)
    (h_cbr : T_5_contact_bracket_chart_naturality)
    (h_coc : T_5_flat_charts_cocycle)
    (h_con : T_5_flat_charts_contact)
    (h_cac : T_5_ft13_corrected_atlas_core_v1)
    (h_glue : T_5_ft13_repair_gluing_v1)
    (h_zseed : T_5_ft13_zero_seed_class_v1)
    (h_id : T_5_ideal_calculus)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jtr : T_5_jet_coeff_truncate)
    (h_pderiv : T_5_poly_pderiv_hom)
    (h_tray : T_5_trial_ray_derivative)
    (h_compin : T_6_jet_multivariate_comp_inner)
    (h_jeq : T_6_jet_trunc_eq_iff_congruent)
    (h_trlift : T_6_jet_trunc_lift)
    (h_trres : T_6_jet_trunc_residue)
    (h_trhom : T_6_jet_trunc_ring_hom)
    (h_trtr : T_6_jet_trunc_truncate)
    (h_cgrd : T_c_1_cech_guarded_read_at_overlap)
    (h_crd : T_c_1_cech_read_at_overlap)
    (h_fixl : T_c_1_fixed_lift)
    (h_lprim : T_c_1_local_primitive)
    (h_mp : T_c_1_ray_moore_penrose)
    (h_scoc : T_c_1_scalar_lift_cocycle_of_cut_read)
    (h_osg : T_holo_osgood)
    (h_serd : T_holo_series_differentiable)
    (h_serf : T_holo_series_fderiv) :
    T_5_9_family_s4_step_v1 := by
  have : P59A6Ctx := ⟨h_holo, h_src, h_bnd, h_cob, h_cbr, h_coc, h_con, h_cac, h_glue, h_zseed, h_id, h_jbasic, h_jtr, h_pderiv, h_tray, h_compin, h_jeq, h_trlift, h_trres, h_trhom, h_trtr, h_cgrd, h_crd, h_fixl, h_lprim, p59a6_mpTypeZero h_mp, h_scoc, h_osg, h_serd, h_serf⟩
  exact @p59a6_main _

end

end ProjectiveTwistorEinsteinGerms.Cards

end
