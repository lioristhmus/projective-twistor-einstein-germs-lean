module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_step_tractor_affine_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_ray_tractor_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_bundle_transport_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_tractor_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_4_strict_step_tractor_affine_v2` (Section 5, v2)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private class StepAffHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_7_strict_contact_multiplier_v1 [h : StepAffHyp T_5_7_strict_contact_multiplier_v1] : T_5_7_strict_contact_multiplier_v1 := h.out
private abbrev C_5_4_strict_ray_tractor_transport_v1 [h : StepAffHyp T_5_4_strict_ray_tractor_transport_v1] : T_5_4_strict_ray_tractor_transport_v1 := h.out
private abbrev C_5_4_strict_bundle_transport_cocycle_v1 [h : StepAffHyp T_5_4_strict_bundle_transport_cocycle_v1] : T_5_4_strict_bundle_transport_cocycle_v1 := h.out
private abbrev C_5_ft14_step_tractor_affine_v1 [h : StepAffHyp T_5_ft14_step_tractor_affine_v1] : T_5_ft14_step_tractor_affine_v1 := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : StepAffHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_ft14_step_optical_ode_v1 [h : StepAffHyp T_5_ft14_step_optical_ode_v1] : T_5_ft14_step_optical_ode_v1 := h.out
private abbrev C_4_2_tractor_const_data [h : StepAffHyp T_4_2_tractor_const_data] : T_4_2_tractor_const_data := h.out
private abbrev C_4_2_tractor_linear [h : StepAffHyp T_4_2_tractor_linear] : T_4_2_tractor_linear := h.out
private abbrev C_6_jet_multivariate_comp_inner [h : StepAffHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := h.out
private abbrev C_6_jet_trunc_residue [h : StepAffHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out

private def trConnMat (lam : ℂ) (g : MetricField) (x v : Point) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l k => trConn lam g x v (Pi.single k 1) l

private theorem trConnMat_mulVec [StepAffHyp T_4_2_tractor_linear]
    (lam : ℂ) (g : MetricField) (x v : Point) (u : Fin 6 → ℂ) :
    (trConnMat lam g x v).mulVec u = trConn lam g x v u := by
  funext l
  rw [C_4_2_tractor_linear.2.2.2.2.1 lam g x v u l]
  rfl

private theorem strictContactMultiplier_isStrict_of_graphHyp [StepAffHyp T_5_7_strict_contact_multiplier_v1]
    {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (R : SourceStageReadout) (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hφ : ∀ ε i j z, (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point ε i j z)
    (hc : ∀ ε i j z, (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) =
      strictContactMultiplier C ε i j z) :
    IsStrictSourceContactMultiplier C R :=
  (C_5_7_strict_contact_multiplier_v1.2.2.1 C R hP hGraph hCG hφ hc).1

private theorem ssta_hasDerivAt_pi_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (hf : HasDerivAt f f' t) (k : ι) :
    HasDerivAt (fun s => f s k) (f' k) t :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf

/-! ### Section 1: Pure algebraic helpers for `trFormMatAt`, `trI`, `trX`, `trTheta` -/

private theorem ssta_slice_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x)) hf (analyticAt_id.prod analyticAt_const)

private theorem ssta_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × ℂ → F} {x : E} {t : ℂ} (hf : AnalyticAt ℂ f (x, t)) :
    AnalyticAt ℂ (fun s => f (x, s)) t :=
  AnalyticAt.comp (g := f) (f := fun s : ℂ => (x, s)) hf (analyticAt_const.prod analyticAt_id)

private theorem ssta_jetTrunc_eq_of_comp_eq [StepAffHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {F₁ F₂ : ℂ × ℂ → ℂ} {τ : ℂ → ℂ}
    (hF₁ : AnalyticAt ℂ F₁ (0, τ 0)) (hF₂ : AnalyticAt ℂ F₂ (0, τ 0))
    (hτ : AnalyticAt ℂ τ 0)
    (hloc : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F₁ (ε, t)) = jetTrunc M (fun ε => F₂ (ε, t))) :
    jetTrunc M (fun ε => F₁ (ε, τ ε)) = jetTrunc M (fun ε => F₂ (ε, τ ε)) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have h0 : jetTrunc M (fun ε => F₁ (ε, τ ε) - F₂ (ε, τ ε)) = 0 :=
    hJC.2.1.2.2.2.2.2.2.2.2.1 M (fun p => F₁ p - F₂ p) τ (hF₁.fun_sub hF₂) hτ (by
      filter_upwards [hloc,
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually hF₁.eventually_analyticAt,
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually hF₂.eventually_analyticAt]
        with t ht h1 h2
      rw [hJC.1.2.2.2.2.2.2.2.2.1 M (ssta_slice_eps h1) (ssta_slice_eps h2), ht, sub_self])
  have hA1 : AnalyticAt ℂ (fun ε => F₁ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₁) (f := fun ε => (ε, τ ε)) hF₁ (analyticAt_id.prod hτ)
  have hA2 : AnalyticAt ℂ (fun ε => F₂ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₂) (f := fun ε => (ε, τ ε)) hF₂ (analyticAt_id.prod hτ)
  rw [hJC.1.2.2.2.2.2.2.2.2.1 M hA1 hA2] at h0
  exact sub_eq_zero.1 h0

private theorem ssta_trFormMatAt_symm [StepAffHyp T_4_2_tractor_const_data] {m : Matrix Index Index ℂ}
    (hsym : ∀ a b : Index, m a b = m b a) (a b : Fin 6) :
    trFormMatAt m a b = trFormMatAt m b a := by
  have htr : m.transpose = m := by ext p q; exact hsym q p
  exact congrFun (congrFun (C_4_2_tractor_const_data.2.2.2.1 m htr) b) a

private theorem ssta_trFormMatAt_det_ne_zero [StepAffHyp T_4_2_tractor_const_data] {m : Matrix Index Index ℂ} (hdet : m.det ≠ 0) :
    (trFormMatAt m).det ≠ 0 :=
  C_4_2_tractor_const_data.2.2.2.2.1 m hdet

private theorem ssta_bundleForm_trI [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] (m : Matrix Index Index ℂ) (lam : ℂ) (u : Fin 6 → ℂ) :
    bundleForm (trFormMatAt m) (trI lam) u = u 5 - (lam / 6) * u 0 := by
  rw [C_4_2_tractor_linear.2.1]
  have h := C_4_2_tractor_const_data.1 1 (-lam / 6) 0
  unfold trFormAt trI
  rw [h.1, h.2.1, h.2.2]
  simp [metricPair]; ring

private theorem ssta_bundleForm_trX_trX [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] (m : Matrix Index Index ℂ) :
    bundleForm (trFormMatAt m) trX trX = 0 := by
  rw [C_4_2_tractor_linear.2.1]
  have h := C_4_2_tractor_const_data.1 0 1 0
  unfold trFormAt trX
  rw [h.1, h.2.1, h.2.2]; simp [metricPair]

private theorem ssta_bundleForm_trX_trTheta [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] (m : Matrix Index Index ℂ) (v : Point) :
    bundleForm (trFormMatAt m) trX (trTheta v) = 0 := by
  rw [C_4_2_tractor_linear.2.1]
  have hx := C_4_2_tractor_const_data.1 0 1 0
  have ht := C_4_2_tractor_const_data.1 0 0 v
  unfold trFormAt trX trTheta
  rw [hx.1, hx.2.1, hx.2.2, ht.1, ht.2.1, ht.2.2]; simp [metricPair]

private theorem ssta_bundleForm_trTheta_trTheta [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] (m : Matrix Index Index ℂ) (v : Point) :
    bundleForm (trFormMatAt m) (trTheta v) (trTheta v) = metricPair m v v := by
  rw [C_4_2_tractor_linear.2.1]
  have ht := C_4_2_tractor_const_data.1 0 0 v
  unfold trFormAt trTheta
  rw [ht.1, ht.2.1, ht.2.2]; simp

private theorem ssta_k5Multiplier_ne_zero {i j : K5Chart} {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    k5Multiplier i j z ≠ 0 := by
  unfold k5Multiplier
  have h1 : (if i.1 = j.1 then (1 : ℂ) else (z 4)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (hz.1 h)
  have h2 : (if i.2 = j.2 then (1 : ℂ) else (z 2)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (hz.2 h)
  exact mul_ne_zero h1 h2

/-! ### Section 2: Main strict S-6 tractor bundle theorems -/

/-- Strict S-6 tractor bundle construction from vanishing trace-free Schouten modulo `ε^(N+2)`:
rebundles a canonical readout `R_base` with the true contact pullback multiplier `strictContactMultiplier next`
and the true canonical standard tractor bundle `(H, I, Y, T, G_strict)`, establishing all strict
M1 and M2 clauses simultaneously. -/
private theorem strict_stepTractorAffine_of_schouten_zero [StepAffHyp T_5_7_strict_contact_multiplier_v1] [StepAffHyp T_5_4_strict_ray_tractor_transport_v1] [StepAffHyp T_5_4_strict_bundle_transport_cocycle_v1] [StepAffHyp T_5_ft14_step_tractor_affine_v1] [StepAffHyp T_5_ft14_step_jet_calculus_v1] [StepAffHyp T_5_ft14_step_optical_ode_v1] [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] [StepAffHyp T_6_jet_multivariate_comp_inner] [StepAffHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (hDen : FT14LightStageDensityHyp next r_pt d)
    (hCan : FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R_base.lift.rawMetric ε) x b c') = 0) :
    ∃ B_next : FT14LightRawBundle,
      B_next.c = strictContactMultiplier next ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsStrictSourceContactMultiplier nextC R_next ∧
      IsStrictSourceSelectedTractor Λ nextC R_next ∧
      IsStrictSourceAffineOverlap Λ nextC R_next := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  -- Obtain jointly analytic canonical tractor transition matrix `G_strict` from Stage 3B Part 2
  obtain ⟨G_strict, hG_ana, hG_ray, hG_diag, hG_coc⟩ :=
    C_5_4_strict_bundle_transport_cocycle_v1.2 Λ next d R_base hP hGraph hCG hDen hCan
  let c_strict := strictContactMultiplier next
  let B_next : FT14LightRawBundle :=
    { c := c_strict
      G := G_strict
      H := fun ε i z => trFormMatAt (R_base.lift.rawMetric ε (R_base.lift.rayPoint ε i z 0))
      I := fun ε _ _ => trI (ε * Λ)
      Y := fun _ _ _ => trX
      T := fun ε i z => trTheta (R_base.lift.density ε (R_base.lift.rayPoint ε i z 0) ^ 2 •
              deriv (R_base.lift.rayPoint ε i z) 0) }
  let R_next : SourceStageReadout := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
  let nextC : GenerationStage (N + 1) :=
    { next with
      cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
  -- Step 1: Joint analyticity `FT14LightBundleAnalytic next B_next`
  have hBun : FT14LightBundleAnalytic next B_next := by
    refine ⟨fun i j z hz => ⟨C_5_7_strict_contact_multiplier_v1.1 next hGraph.1 i j hz, hG_ana i j z hz⟩,
      fun i z hz q => ?_⟩
    have hy0_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz (mem_ball_self hρ₀)).2
    have hR3 : ∀ a : Index, AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => R_base.lift.rayPoint p.1.1 i p.1.2 p.2 a)
        ((0, z), 0) := fun a =>
      AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 i v.2.1 v.2.2 a)
        (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, p.1.2, p.2))
        ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 i z (Or.inl (Or.inl hz))).1 a)
        ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
    have hyA : AnalyticAt ℂ (fun v : ℂ × P9Pt => R_base.lift.rayPoint v.1 i v.2 0) (0, z) :=
      AnalyticAt.pi fun a => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => R_base.lift.rayPoint p.1.1 i p.1.2 p.2 a)
        (f := fun v : ℂ × P9Pt => (v, (0 : ℂ))) (hR3 a) (analyticAt_id.prod analyticAt_const)
    have hdyA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => deriv (R_base.lift.rayPoint v.1 i v.2) 0 a) (0, z) := by
      intro a
      refine (AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s => R_base.lift.rayPoint p.1.1 i p.1.2 s a) p.2)
        (f := fun v : ℂ × P9Pt => (v, (0 : ℂ))) (hJC.2.1.2.1 (hR3 a)) (analyticAt_id.prod analyticAt_const)).congr ?_
      have hev : ∀ᶠ v : ℂ × P9Pt in 𝓝 (0, z), ∀ c' : Index, AnalyticAt ℂ (fun s => R_base.lift.rayPoint v.1 i v.2 s c') 0 := by
        rw [Filter.eventually_all]; intro c'
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ × P9Pt => (0 : ℂ)) (0, z))).eventually
          (hR3 c').eventually_analyticAt).mono fun v hv => ssta_slice_snd hv
      exact hev.mono fun v hv => (congrFun (hJC.2.1.1 fun c' => (hv c').differentiableAt.hasDerivAt).deriv a).symm
    have hgA : ∀ p r' : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        R_base.lift.rawMetric v.1 (R_base.lift.rayPoint v.1 i v.2 0) p r') (0, z) := fun p r' =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => R_base.lift.rawMetric u.1 u.2 p r')
        (f := fun v : ℂ × P9Pt => (v.1, R_base.lift.rayPoint v.1 i v.2 0))
        ((hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2 p r')
        (analyticAt_fst.prod hyA)
    have hdA : AnalyticAt ℂ (fun v : ℂ × P9Pt => R_base.lift.density v.1 (R_base.lift.rayPoint v.1 i v.2 0)) (0, z) := by
      rw [hCan.2.2.2.2.1]
      exact AnalyticAt.comp (g := fun u : ℂ × MPt => d u.1 u.2)
        (f := fun v : ℂ × P9Pt => (v.1, R_base.lift.rayPoint v.1 i v.2 0))
        (hDen _ hy0_in).1 (analyticAt_fst.prod hyA)
    refine ⟨fun r => ?_, ?_, analyticAt_const, ?_⟩
    · -- `B_next.H` analyticity
      have hrw : (fun v : ℂ × P9Pt => trFormMatAt (R_base.lift.rawMetric v.1 (R_base.lift.rayPoint v.1 i v.2 0)) q r) =
          fun v => (Pi.single q (1 : ℂ) : Fin 6 → ℂ) 0 * (Pi.single r (1 : ℂ) : Fin 6 → ℂ) 5 +
            (Pi.single q (1 : ℂ) : Fin 6 → ℂ) 5 * (Pi.single r (1 : ℂ) : Fin 6 → ℂ) 0 +
            ∑ p : Index, trMu (Pi.single q 1) p *
              ∑ s : Index, R_base.lift.rawMetric v.1 (R_base.lift.rayPoint v.1 i v.2 0) p s *
                trMu (Pi.single r 1) s := funext fun v => by
        simp [trFormMatAt, trFormAt, metricPair, dotProduct, Matrix.mulVec]
      rw [show (fun v : ℂ × P9Pt => B_next.H v.1 i v.2 q r) = _ from hrw]
      exact analyticAt_const.fun_add (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
          (hgA p s).fun_mul analyticAt_const))
    · -- `B_next.I` analyticity
      fin_cases q
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact ((analyticAt_fst.fun_mul analyticAt_const).fun_neg).fun_div
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × P9Pt => (6 : ℂ)) (0, z)) (by norm_num)
    · -- `B_next.T` analyticity
      fin_cases q
      · exact analyticAt_const
      · exact (hdA.pow 2).fun_mul (hdyA (0, 0))
      · exact (hdA.pow 2).fun_mul (hdyA (0, 1))
      · exact (hdA.pow 2).fun_mul (hdyA (1, 0))
      · exact (hdA.pow 2).fun_mul (hdyA (1, 1))
      · exact analyticAt_const
  -- Step 2: Rebundle readout via `C_5_ft14_step_tractor_affine_v1.1`
  have hφ_base : ∀ ε i j z,
      (match R_base.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
        ft4PolyTransition next.point ε i j z := fun ε i j z => by
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
  have hReb := C_5_ft14_step_tractor_affine_v1.1 nextC R_base B_next (ft4PolyTransition next.point)
    hCan.2.2.2.2.2.2.2.2.2.1 hCan.2.2.2.2.2.2.2.2.2.2.1 hφ_base hBun
  -- Step 3: `IsStrictSourceContactMultiplier nextC R_next` (Stage 2)
  have hStrictMult : IsStrictSourceContactMultiplier nextC R_next :=
    strictContactMultiplier_isStrict_of_graphHyp nextC R_next hP hGraph hCG
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  -- Step 4: `IsStrictSourceSelectedTractor Λ nextC R_next`
  have hStrictTr : IsStrictSourceSelectedTractor Λ nextC R_next := by
    -- Legacy `IsSourceSelectedTractor` using `pairCLM ε u = u 5 - ((ε * Λ) / 6) * u 0`
    have hLegTr : IsSourceSelectedTractor Λ nextC R_next := by
      intro i z hz
      have hev := C_5_ft14_step_optical_ode_v1.1 next d ft14LightConstBundle R_base
        hGraph hDen hCan hP0 hz
      have hFode_ev := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
      have hdom : R_next.rayDomain i z = ball (0 : ℂ) ρ₀ := congrFun (congrFun hCan.2.2.1 i) z
      have hα0_ev : (fun ε => sourceReadoutAffineOffset R_next ε i z 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        hFode_ev.mono fun ε hFε => by
          obtain ⟨-, -, hinit, -⟩ := hFε
          have hinit' : R_base.lift.fundamental ε i 0 z = 1 := hinit
          dsimp only
          unfold sourceReadoutAffineOffset generationAffineDisplacement
          change R_base.lift.fundamental ε i 0 z 0 1 / _ = 0
          rw [hinit']; simp
      have hpair_pos : ∀ ε s,
          bundleForm (B_next.H ε i z) (B_next.I ε i z) (sourceReadoutPosition R_next ε i z s) = 1 :=
        fun ε s => by
          rw [ssta_bundleForm_trI]
          show (trX + sourceReadoutAffineOffset R_next ε i z s • B_next.T ε i z) 5 -
            ((ε * Λ) / 6) * (trX + sourceReadoutAffineOffset R_next ε i z s • B_next.T ε i z) 0 = 1
          have hx := C_4_2_tractor_const_data.1 0 1 0
          have ht := C_4_2_tractor_const_data.1 0 0 (R_base.lift.density ε (R_base.lift.rayPoint ε i z 0) ^ 2 •
            deriv (R_base.lift.rayPoint ε i z) 0)
          simp only [B_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trX, trTheta, hx.1, hx.2.1, ht.1, ht.2.1]
          ring
      have hpair_aux : ∀ ε s,
          bundleForm (B_next.H ε i z) (B_next.I ε i z)
            (sourceRayDensity R_next.lift ε i z s • sourceReadoutPosition R_next ε i z s) =
          sourceRayDensity R_next.lift ε i z s := fun ε s => by
        rw [C_4_2_tractor_linear.2.1, (C_4_2_tractor_linear.1 _ _ 0 _ _).2.2.2,
            ← C_4_2_tractor_linear.2.1, hpair_pos ε s, mul_one]
      let pairCLM : ℂ → (Fin 6 → ℂ) →L[ℂ] ℂ := fun ε =>
        (ContinuousLinearMap.proj (5 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ) -
          ((ε * Λ) / 6) • (ContinuousLinearMap.proj (0 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ)
      have hpair_clm : ∀ ε u, bundleForm (B_next.H ε i z) (B_next.I ε i z) u = pairCLM ε u :=
        fun ε u => by rw [ssta_bundleForm_trI]; rfl
      have hdiff_pos_aux : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ᶠ ε in 𝓝 (0 : ℂ),
          DifferentiableAt ℂ (sourceReadoutPosition R_next ε i z) s ∧
          DifferentiableAt ℂ (fun u => sourceRayDensity R_next.lift ε i z u •
            sourceReadoutPosition R_next ε i z u) s := by
        intro s hs
        have hσA_s := (hev s hs).1
        have hσ0_ne := (hev 0 (mem_ball_self hρ₀)).2.1
        have hσs_ne := (hev s hs).2.1
        have hσ0A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z 0) 0 :=
          ssta_slice_eps (hev 0 (mem_ball_self hρ₀)).1
        have hσsA : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z s) 0 :=
          ssta_slice_eps hσA_s
        have hσd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (sourceRayDensity R_base.lift ε i z) s :=
          ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
            hσA_s.eventually_analyticAt).mono fun ε hε => (ssta_slice_snd hε).differentiableAt
        filter_upwards [hFode_ev, hσd_ev, hσ0A.continuousAt.eventually_ne hσ0_ne,
          hσsA.continuousAt.eventually_ne hσs_ne] with ε hFε hσd h0ne hsne
        obtain ⟨-, -, -, hode⟩ := hFε
        have hαd : DifferentiableAt ℂ (sourceReadoutAffineOffset R_next ε i z) s :=
          ((hode s hs 1).1.differentiableAt).div
            ((differentiableAt_const (sourceRayDensity R_base.lift ε i z 0)).mul hσd)
            (mul_ne_zero h0ne hsne)
        have hposd : DifferentiableAt ℂ (sourceReadoutPosition R_next ε i z) s := by
          show DifferentiableAt ℂ (fun u => trX + sourceReadoutAffineOffset R_next ε i z u • B_next.T ε i z) s
          exact (differentiableAt_const trX).add (hαd.smul (differentiableAt_const (B_next.T ε i z)))
        exact ⟨hposd, hσd.smul hposd⟩
      have hpair_daux : ∀ s ∈ ball (0 : ℂ) ρ₀,
          (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z)
            (deriv (fun u => sourceRayDensity R_next.lift ε i z u •
              sourceReadoutPosition R_next ε i z u) s)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (sourceRayDensity R_next.lift ε i z) s := fun s hs =>
        (hdiff_pos_aux s hs).mono fun ε ⟨_, hauxd⟩ => by
          dsimp only
          rw [hpair_clm ε]
          have hcomp := (pairCLM ε).hasFDerivAt.comp_hasDerivAt s hauxd.hasDerivAt
          have heq : (fun u => pairCLM ε (sourceRayDensity R_next.lift ε i z u •
              sourceReadoutPosition R_next ε i z u)) = sourceRayDensity R_next.lift ε i z :=
            funext fun u => (hpair_clm ε _).symm.trans (hpair_aux ε u)
          have h1 := hcomp.deriv
          change deriv (fun u => pairCLM ε (sourceRayDensity R_next.lift ε i z u •
            sourceReadoutPosition R_next ε i z u)) s = _ at h1
          rw [heq] at h1; exact h1.symm
      have hpair_dpos : ∀ s ∈ ball (0 : ℂ) ρ₀,
          (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z)
            (deriv (sourceReadoutPosition R_next ε i z) s)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := fun s hs =>
        (hdiff_pos_aux s hs).mono fun ε ⟨hposd, _⟩ => by
          dsimp only
          rw [hpair_clm ε]
          have hcomp := (pairCLM ε).hasFDerivAt.comp_hasDerivAt s hposd.hasDerivAt
          have heq : (fun u => pairCLM ε (sourceReadoutPosition R_next ε i z u)) = fun _ => (1 : ℂ) :=
            funext fun u => (hpair_clm ε _).symm.trans (hpair_pos ε u)
          have h1 := hcomp.deriv
          change deriv (fun u => pairCLM ε (sourceReadoutPosition R_next ε i z u)) s = _ at h1
          rw [heq, deriv_const] at h1; exact h1.symm
      rw [hdom]
      refine ⟨isOpen_ball, (convex_ball (0 : ℂ) ρ₀).isPreconnected, mem_ball_self hρ₀,
        (hJC.1.2.1 (N + 1) hα0_ev).trans (hJC.1.2.2.2.1 (N + 1)), ?_, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
      · show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z) trX) = 1
        have hval : ∀ ε, bundleForm (B_next.H ε i z) (B_next.I ε i z) trX = 1 := fun ε => by
          rw [ssta_bundleForm_trI]; have hx := C_4_2_tractor_const_data.1 0 1 0
          unfold trX; rw [hx.1, hx.2.1]; ring
        simp_rw [hval]; exact hJC.1.2.2.2.2.1 (N + 1)
      · show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z) (B_next.T ε i z)) = 0
        have hval : ∀ ε, bundleForm (B_next.H ε i z) (B_next.I ε i z) (B_next.T ε i z) = 0 := fun ε => by
          rw [ssta_bundleForm_trI]
          have ht := C_4_2_tractor_const_data.1 0 0 (R_base.lift.density ε (R_base.lift.rayPoint ε i z 0) ^ 2 •
            deriv (R_base.lift.rayPoint ε i z) 0)
          dsimp only [B_next]; unfold trTheta; rw [ht.1, ht.2.1]; ring
        simp_rw [hval]; exact hJC.1.2.2.2.1 (N + 1)
      · show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z) (B_next.I ε i z)) =
          jetTrunc (N + 1) (fun ε => -(ε * Λ) / 3)
        have hval : ∀ ε, bundleForm (B_next.H ε i z) (B_next.I ε i z) (B_next.I ε i z) = -(ε * Λ) / 3 := fun ε => by
          rw [ssta_bundleForm_trI]
          have hi := C_4_2_tractor_const_data.1 1 (-(ε * Λ) / 6) 0
          dsimp only [B_next]; unfold trI; rw [hi.1, hi.2.1]; ring
        simp_rw [hval]
      · show jetTrunc (N + 1) (fun ε => sourceRayDensity R_next.lift ε i z 0) =
          jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z)
            (sourceRayDensity R_next.lift ε i z 0 • sourceReadoutPosition R_next ε i z 0))
        simp_rw [hpair_aux]
      · show jetTrunc (N + 1) (fun ε => deriv (sourceRayDensity R_next.lift ε i z) 0) =
          jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z)
            (deriv (fun u => sourceRayDensity R_next.lift ε i z u •
              sourceReadoutPosition R_next ε i z u) 0))
        exact (hJC.1.2.1 (N + 1) (hpair_daux 0 (mem_ball_self hρ₀))).symm
      · have hF_an := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
          (by rw [hCan.2.2.1]; exact ht)).2.2.1
        refine ⟨(hev t ht).1, hF_an, (hev t ht).2.1, (hev t ht).2.2.1, (hev t ht).2.2.2.1,
          (hev t ht).2.2.2.2, ?_, ?_, ?_⟩
        · show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.I ε i z)
              (sourceRayDensity R_next.lift ε i z t • sourceReadoutPosition R_next ε i z t)) =
            jetTrunc (N + 1) (fun ε => sourceRayDensity R_next.lift ε i z t)
          simp_rw [hpair_aux]
        · exact hJC.1.2.1 (N + 1) (hpair_daux t ht)
        · exact (hJC.1.2.1 (N + 1) (hpair_dpos t ht)).trans (hJC.1.2.2.2.1 (N + 1))
    -- Strict clauses M1-1..5 + canonical binding
    refine ⟨hLegTr, fun i z hz => ?_⟩
    have hy0_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz (mem_ball_self hρ₀)).2
    have hg_det0 : (R_base.lift.rawMetric 0 (R_base.lift.rayPoint 0 i z 0)).det ≠ 0 := by
      have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
      have hd0 := (hDen _ hy0_in).2.1
      have hraw_eq : R_base.lift.rawMetric 0 (R_base.lift.rayPoint 0 i z 0) =
          (d 0 (R_base.lift.rayPoint 0 i z 0) ^ 2)⁻¹ • R_base.lift.auxMetric 0 (R_base.lift.rayPoint 0 i z 0) := by
        rw [hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]; rfl
      rw [hraw_eq, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd0))) hAdet
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · -- M1-1: symmetry of `H`
      intro a b
      show jetTrunc (N + 1) (fun ε => B_next.H ε i z a b) = jetTrunc (N + 1) (fun ε => B_next.H ε i z b a)
      have hsym : ∀ ε, B_next.H ε i z a b = B_next.H ε i z b a := fun ε =>
        ssta_trFormMatAt_symm (hCan.2.2.2.2.2.2.2.2.2.2.2.1 ε _) a b
      simp_rw [hsym]
    · -- M1-2: nondegeneracy `(H 0).det ≠ 0`
      exact ssta_trFormMatAt_det_ne_zero hg_det0
    · -- M1-3: `bundleForm H Y Y = 0`
      show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) trX trX) = 0
      dsimp only [B_next]
      simp_rw [ssta_bundleForm_trX_trX]; exact hJC.1.2.2.2.1 (N + 1)
    · -- M1-4: `bundleForm H Y T = 0`
      show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) trX (B_next.T ε i z)) = 0
      dsimp only [B_next]
      simp_rw [ssta_bundleForm_trX_trTheta]; exact hJC.1.2.2.2.1 (N + 1)
    · -- M1-5a: `T 0 ≠ 0`
      intro hT0
      have hray0_eq : R_base.lift.rayPoint 0 i z =ᶠ[𝓝 (0 : ℂ)] ft2RayPoint i z :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun s hs =>
          (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz hs).1
      have hder0 : deriv (R_base.lift.rayPoint 0 i z) 0 = ft2RayDir i z := by
        rw [hray0_eq.deriv_eq]
        have hd : HasDerivAt (ft2RayPoint i z) (ft2RayDir i z) 0 :=
          hJC.2.1.1 fun a => by
            simpa only [ft2RayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
              ((hasDerivAt_id' (0 : ℂ)).mul_const (ft2RayDir i z a)).const_add (ft2RayBase i z a)
        exact hd.deriv
      have hmu := congrFun ((C_4_2_tractor_const_data.1 0 0 (R_base.lift.density 0 (R_base.lift.rayPoint 0 i z 0) ^ 2 •
        deriv (R_base.lift.rayPoint 0 i z) 0)).2.2) (p1Other i.2, p1Other i.1)
      have hcomp : B_next.T 0 i z (trIdx (p1Other i.2, p1Other i.1)) = 0 :=
        congrFun hT0 (trIdx (p1Other i.2, p1Other i.1))
      have hzero : (R_base.lift.density 0 (R_base.lift.rayPoint 0 i z 0) ^ 2 •
          deriv (R_base.lift.rayPoint 0 i z) 0) (p1Other i.2, p1Other i.1) = 0 := by
        rw [← hmu]
        exact hcomp
      rw [hder0, Pi.smul_apply, smul_eq_mul, hCan.2.2.2.2.1] at hzero
      have hdir_val : ft2RayDir i z (p1Other i.2, p1Other i.1) = ft2Sign i := by
        rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
      rw [hdir_val] at hzero
      have hsg : ft2Sign i ≠ 0 := by unfold ft2Sign; split_ifs <;> norm_num
      exact mul_ne_zero (pow_ne_zero 2 (hDen _ hy0_in).2.1) hsg hzero
    · -- M1-5b: `bundleForm H T T ≡ 0` via `C_5_4_strict_ray_tractor_transport_v1.1`
      have hNull := (C_5_4_strict_ray_tractor_transport_v1.1 next d ft14LightConstBundle R_base hGraph hCan hz
        (mem_ball_self hρ₀)).1
      have hxA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => R_base.lift.rayPoint p.1 i z p.2 a) (0, 0) := fun a =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) 0 (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 a
      have hx_eps : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z 0) 0 :=
        AnalyticAt.pi fun a => ssta_slice_eps (hxA a)
      have hd_eps : AnalyticAt ℂ (fun ε => d ε (R_base.lift.rayPoint ε i z 0)) 0 :=
        AnalyticAt.comp (g := fun u : ℂ × MPt => d u.1 u.2)
          (f := fun ε => (ε, R_base.lift.rayPoint ε i z 0)) (hDen _ hy0_in).1 (analyticAt_id.prod hx_eps)
      have hd2_ne : ∀ᶠ ε in 𝓝 (0 : ℂ), d ε (R_base.lift.rayPoint ε i z 0) ^ 2 ≠ 0 :=
        (hd_eps.pow 2).continuousAt.eventually_ne (pow_ne_zero 2 (hDen _ hy0_in).2.1)
      have hev : (fun ε => bundleForm (B_next.H ε i z) (B_next.T ε i z) (B_next.T ε i z)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => d ε (R_base.lift.rayPoint ε i z 0) ^ 2 *
            metricPair (R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i z 0))
              (deriv (R_base.lift.rayPoint ε i z) 0) (deriv (R_base.lift.rayPoint ε i z) 0) :=
        hd2_ne.mono fun ε hε => by
          dsimp only [B_next]
          rw [ssta_bundleForm_trTheta_trTheta, hCan.2.2.2.2.1, hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]
          show metricPair ((d ε (R_base.lift.rayPoint ε i z 0) ^ 2)⁻¹ •
                trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε (R_base.lift.rayPoint ε i z 0))
              (d ε (R_base.lift.rayPoint ε i z 0) ^ 2 • deriv (R_base.lift.rayPoint ε i z) 0)
              (d ε (R_base.lift.rayPoint ε i z 0) ^ 2 • deriv (R_base.lift.rayPoint ε i z) 0) = _
          simp only [metricPair, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          have hinv : (d ε (R_base.lift.rayPoint ε i z 0) ^ 2)⁻¹ * d ε (R_base.lift.rayPoint ε i z 0) ^ 2 = 1 :=
            inv_mul_cancel₀ hε
          calc d ε (R_base.lift.rayPoint ε i z 0) ^ 2 *
                ((d ε (R_base.lift.rayPoint ε i z 0) ^ 2)⁻¹ *
                  (d ε (R_base.lift.rayPoint ε i z 0) ^ 2 *
                    dotProduct (deriv (R_base.lift.rayPoint ε i z) 0)
                      ((trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε
                        (R_base.lift.rayPoint ε i z 0)).mulVec (deriv (R_base.lift.rayPoint ε i z) 0))))
              = d ε (R_base.lift.rayPoint ε i z 0) ^ 2 *
                  (((d ε (R_base.lift.rayPoint ε i z 0) ^ 2)⁻¹ * d ε (R_base.lift.rayPoint ε i z 0) ^ 2) *
                    dotProduct (deriv (R_base.lift.rayPoint ε i z) 0)
                      ((trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε
                        (R_base.lift.rayPoint ε i z 0)).mulVec (deriv (R_base.lift.rayPoint ε i z) 0))) := by ring
            _ = _ := by rw [hinv, one_mul]
      have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (R_base.lift.rayPoint ε i z) 0 a) 0 := fun a => by
        refine (ssta_slice_eps (hJC.2.1.2.1 (hxA a))).congr ?_
        have hev' : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s => R_base.lift.rayPoint ε i z s c') 0 := by
          rw [Filter.eventually_all]; intro c'
          exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
            (hxA c').eventually_analyticAt).mono fun ε hε => ssta_slice_snd hε
        exact hev'.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv a).symm
      have hmpA : AnalyticAt ℂ (fun ε => metricPair (R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i z 0))
          (deriv (R_base.lift.rayPoint ε i z) 0) (deriv (R_base.lift.rayPoint ε i z) 0)) 0 := by
        have hrw : (fun ε => metricPair (R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i z 0))
            (deriv (R_base.lift.rayPoint ε i z) 0) (deriv (R_base.lift.rayPoint ε i z) 0)) =
            fun ε => ∑ a : Index, deriv (R_base.lift.rayPoint ε i z) 0 a *
              ∑ b : Index, R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i z 0) a b *
                deriv (R_base.lift.rayPoint ε i z) 0 b := funext fun _ => rfl
        rw [hrw]
        exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (AnalyticAt.comp (g := fun u : ℂ × MPt => R_base.lift.auxMetric u.1 u.2 a b)
              (f := fun ε => (ε, R_base.lift.rayPoint ε i z 0))
              (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in) a b)
              (analyticAt_id.prod hx_eps)).fun_mul (hxd_eps b))
      have hd2_eps : AnalyticAt ℂ (fun ε => d ε (R_base.lift.rayPoint ε i z 0) ^ 2) 0 := hd_eps.pow 2
      show jetTrunc (N + 1) (fun ε => bundleForm (B_next.H ε i z) (B_next.T ε i z) (B_next.T ε i z)) = 0
      rw [hJC.1.2.1 (N + 1) hev, hJC.1.2.2.2.2.2.2.1 (N + 1) hd2_eps hmpA, hNull, mul_zero]
  -- Step 5: `IsStrictSourceAffineOverlap Λ nextC R_next`
  have hStrictAff : IsStrictSourceAffineOverlap Λ nextC R_next := by
    -- Shared overlap setup proved once per `(i, j, z)`
    have hOv : ∀ i j, ∀ z ∈ next.overlap i j,
        let τ := fun ε => R_base.lift.hitTime ε i j z
        let φ := ft4PolyTransition next.point
        (jetTrunc (N + 1) (fun ε => generationAffineDisplacement (R_base.lift.fundamental ε i (τ ε) z)
              (sourceRayDensity R_base.lift ε i z 0) (sourceRayDensity R_base.lift ε j (φ ε i j z) 0)) =
            jetTrunc (N + 1) (fun ε => sourceReadoutAffineOffset R_base ε i z (τ ε))) ∧
        (∀ q : Fin 6,
          jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (sourceReadoutPosition R_next ε i z (τ ε))) q) =
            jetTrunc (N + 1) (fun _ => trX q)) ∧
        (∀ q : Fin 6,
          jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (B_next.T ε i z)) q) =
            jetTrunc (N + 1) (fun ε => (c_strict ε i j z)⁻¹ * B_next.T ε j (φ ε i j z) q)) ∧
        (∀ a b : Fin 6,
          jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).transpose * B_next.H ε j (φ ε i j z) * G_strict ε i j z) a b) =
            jetTrunc (N + 1) (fun ε => B_next.H ε i z a b)) ∧
        (∀ q : Fin 6,
          jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (B_next.I ε i z)) q) =
            jetTrunc (N + 1) (fun ε => B_next.I ε j (φ ε i j z) q)) ∧
        (∃ U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ,
          IsSourceRayTractorTransport Λ R_next i z U ∧
          ∀ a b : Fin 6, jetTrunc (N + 1) (fun ε => G_strict ε i j z a b) =
            jetTrunc (N + 1) (fun ε => U ε (τ ε) a b)) := by
      intro i j z hz τ φ
      have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
      obtain ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop, hG_eq_U⟩ := hG_ray i j z hz
      have hU_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t) :=
        fun t ht a b => hU_tr.1 t (by rw [hCan.2.2.1]; exact ht) a b
      have hev := C_5_ft14_step_optical_ode_v1.1 next d ft14LightConstBundle R_base
        hGraph hDen hCan hP0 hz_ch
      have hτA : AnalyticAt ℂ τ 0 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
      have hτ0 : τ 0 = ft2HitTime i j z := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
      have hτ0_in : τ 0 ∈ ball (0 : ℂ) ρ₀ := by rw [hτ0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
      have hx_hit_in : R_base.lift.rayPoint 0 i z (τ 0) ∈ ball (0 : MPt) r_pt :=
        (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch hτ0_in).2
      have hx0_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
        (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch (mem_ball_self hρ₀)).2
      have hφA : AnalyticAt ℂ (fun ε => φ ε i j z) 0 := AnalyticAt.pi fun q => by
        have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz q
        rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact ssta_slice_eps hpt.1
      have hw_base : φ 0 i j z ∈ readoutRayBase next R_base j := by
        right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
        simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
      have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => R_base.lift.rayPoint p.1 i z p.2 a) (0, t) :=
        fun t ht a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 a
      have hY1A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z (τ ε)) 0 :=
        AnalyticAt.pi fun a => AnalyticAt.comp (g := fun p : ℂ × ℂ => R_base.lift.rayPoint p.1 i z p.2 a)
          (f := fun ε => (ε, τ ε)) (hxi_A _ hτ0_in a) (analyticAt_id.prod hτA)
      have hY2A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε j (φ ε i j z) 0) 0 :=
        AnalyticAt.pi fun a => AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 j v.2.1 v.2.2 a)
          (f := fun ε => (ε, φ ε i j z, (0 : ℂ))) ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
          (analyticAt_id.prod (hφA.prod analyticAt_const))
      have hjet_land : jetTruncVec (N + 1) (fun ε => R_base.lift.rayPoint ε i z (τ ε)) =
          jetTruncVec (N + 1) (fun ε => R_base.lift.rayPoint ε j (φ ε i j z) 0) := funext fun a => by
        have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 a
        rw [hCan.2.2.2.2.2.2.2.1] at hL; exact hL
      have hpt0 : R_base.lift.rayPoint 0 j (φ 0 i j z) 0 = R_base.lift.rayPoint 0 i z (τ 0) := funext fun a => by
        have hr := congrArg (residue (N + 1)) (congrFun hjet_land a)
        change residue (N + 1) (jetTrunc (N + 1) (fun ε => R_base.lift.rayPoint ε i z (τ ε) a)) =
          residue (N + 1) (jetTrunc (N + 1) (fun ε => R_base.lift.rayPoint ε j (φ ε i j z) 0 a)) at hr
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr; exact hr.symm
      have hd_land : jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0) =
          jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε i z (τ ε)) := by
        have e1 : (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0) =
            fun ε => d ε (R_base.lift.rayPoint ε j (φ ε i j z) 0) := funext fun ε => by
          unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
        have e2 : (fun ε => sourceRayDensity R_base.lift ε i z (τ ε)) =
            fun ε => d ε (R_base.lift.rayPoint ε i z (τ ε)) := funext fun ε => by
          unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
        rw [e1, e2]
        exact (C_6_jet_multivariate_comp_inner Index (N + 1) (fun p : ℂ × MPt => d p.1 p.2)
          _ _ hY1A hY2A (hDen _ hx_hit_in).1 hjet_land).symm
      have hσ0A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z 0) 0 :=
        ssta_slice_eps (hev 0 (mem_ball_self hρ₀)).1
      have hσ0_ne : sourceRayDensity R_base.lift 0 i z 0 ≠ 0 := (hev 0 (mem_ball_self hρ₀)).2.1
      have hσhit_A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z (τ ε)) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × ℂ => sourceRayDensity R_base.lift p.1 i z p.2)
          (f := fun ε => (ε, τ ε)) (hev _ hτ0_in).1 (analyticAt_id.prod hτA)
      have hσhit_ne : sourceRayDensity R_base.lift 0 i z (τ 0) ≠ 0 := (hev _ hτ0_in).2.1
      have hσtgt_A : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0) 0 := by
        have e1 : (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0) =
            fun ε => d ε (R_base.lift.rayPoint ε j (φ ε i j z) 0) := funext fun ε => by
          unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
        rw [e1]
        exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
          (f := fun ε => (ε, R_base.lift.rayPoint ε j (φ ε i j z) 0))
          (hpt0.symm ▸ (hDen _ hx_hit_in).1) (analyticAt_id.prod hY2A)
      have hσtgt_ne : sourceRayDensity R_base.lift 0 j (φ 0 i j z) 0 ≠ 0 := by
        have hr := congrArg (residue (N + 1)) hd_land
        rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr; rw [hr]; exact hσhit_ne
      have hFhit_A : AnalyticAt ℂ (fun ε => R_base.lift.fundamental ε i (τ ε) z 0 1) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × ℂ => R_base.lift.fundamental p.1 i p.2 z 0 1)
          (f := fun ε => (ε, τ ε))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _ (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 0 1)
          (analyticAt_id.prod hτA)
      have hGA_eps : ∀ a b : Fin 6, AnalyticAt ℂ (fun ε => G_strict ε i j z a b) 0 := fun a b =>
        ssta_slice_eps (hG_ana i j z hz a b)
      have hUτ_eps : ∀ a b : Fin 6, AnalyticAt ℂ (fun ε => U ε (τ ε) a b) 0 := fun a b =>
        AnalyticAt.comp (g := fun p : ℂ × ℂ => U p.1 p.2 a b) (f := fun ε => (ε, τ ε))
          (hU_2A _ hτ0_in a b) (analyticAt_id.prod hτA)
      have hTi_eps : ∀ q : Fin 6, AnalyticAt ℂ (fun ε => B_next.T ε i z q) 0 := fun q =>
        ssta_slice_eps (hBun.2 i z hz_ch q).2.2.2
      have hα_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R_base p.1 i z p.2) (0, t) :=
        fun t ht =>
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).2.2.1 0 1).fun_div
            ((AnalyticAt.comp (g := fun ε => sourceRayDensity R_base.lift ε i z 0) (f := Prod.fst) hσ0A analyticAt_fst).fun_mul
              (hev t ht).1)
            (mul_ne_zero hσ0_ne (hev t ht).2.1)
      have hατ_eps : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R_base ε i z (τ ε)) 0 :=
        hFhit_A.fun_div (hσ0A.fun_mul hσhit_A) (mul_ne_zero hσ0_ne hσhit_ne)
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨U, hU_tr, hG_eq_U⟩⟩
      · -- (1) Affine displacement denominator match
        show jetTrunc (N + 1) (fun ε => R_base.lift.fundamental ε i (τ ε) z 0 1 /
              (sourceRayDensity R_base.lift ε i z 0 * sourceRayDensity R_base.lift ε j (φ ε i j z) 0)) =
            jetTrunc (N + 1) (fun ε => R_base.lift.fundamental ε i (τ ε) z 0 1 /
              (sourceRayDensity R_base.lift ε i z 0 * sourceRayDensity R_base.lift ε i z (τ ε)))
        rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) hFhit_A (hσ0A.fun_mul hσtgt_A) (mul_ne_zero hσ0_ne hσtgt_ne),
          hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) hFhit_A (hσ0A.fun_mul hσhit_A) (mul_ne_zero hσ0_ne hσhit_ne)]
        congr 1
        refine hJC.1.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) (hσ0A.fun_mul hσtgt_A) (hσ0A.fun_mul hσhit_A)
          (mul_ne_zero hσ0_ne hσtgt_ne) ?_
        rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hσ0A hσtgt_A, hJC.1.2.2.2.2.2.2.1 (N + 1) hσ0A hσhit_A, hd_land]
      · -- (2) `G_{ij} · sourceReadoutPosition(τ) ≡ trX` via `C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.2.2`
        intro q
        have hpos_eps : ∀ k : Fin 6, AnalyticAt ℂ (fun ε => sourceReadoutPosition R_next ε i z (τ ε) k) 0 := fun k =>
          analyticAt_const.fun_add (hατ_eps.fun_mul (hTi_eps k))
        have hG_to_U : jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (sourceReadoutPosition R_next ε i z (τ ε))) q) =
            jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).mulVec (sourceReadoutPosition R_next ε i z (τ ε))) q) := by
          simp only [Matrix.mulVec, dotProduct]
          rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hGA_eps q k).fun_mul (hpos_eps k)),
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hUτ_eps q k).fun_mul (hpos_eps k))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hGA_eps q k) (hpos_eps k),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (hUτ_eps q k) (hpos_eps k), hG_eq_U q k]
        have hU_posA : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ =>
            ((U p.1 p.2).mulVec (trX + sourceReadoutAffineOffset R_base p.1 i z p.2 • B_next.T p.1 i z)) q) (0, t) :=
          fun t ht => Finset.analyticAt_fun_sum Finset.univ fun k _ =>
            (hU_2A t ht q k).fun_mul (analyticAt_const.fun_add ((hα_2A t ht).fun_mul
              (AnalyticAt.comp (g := fun ε => B_next.T ε i z k) (f := Prod.fst) (hTi_eps k) analyticAt_fst)))
        have h0 := ssta_jetTrunc_eq_of_comp_eq (N + 1)
          (F₁ := fun p => ((U p.1 p.2).mulVec (trX + sourceReadoutAffineOffset R_base p.1 i z p.2 • B_next.T p.1 i z)) q)
          (F₂ := fun _ => trX q)
          (hU_posA _ hτ0_in) analyticAt_const hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht =>
            C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.2.2 Λ next d ft14LightConstBundle R_base hGraph hDen hCan hP0 hz_ch
              hU_2A hUinvA hUinv0 hUinv_prop ht q)
        exact hG_to_U.trans h0
      · -- (3) `G_{ij} · T_i ≡ c_{ij}⁻¹ • T_j(φ_{ij})` via `C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.2.1` + Stage 2 velocity scaling
        intro q
        let k_phys_i : ℂ → ℂ → MPt := fun ε s =>
          R_base.lift.density ε (R_base.lift.rayPoint ε i z s) ^ 2 • deriv (R_base.lift.rayPoint ε i z) s
        have hG_to_U : jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (B_next.T ε i z)) q) =
            jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).mulVec (B_next.T ε i z)) q) := by
          simp only [Matrix.mulVec, dotProduct]
          rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hGA_eps q k).fun_mul (hTi_eps k)),
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hUτ_eps q k).fun_mul (hTi_eps k))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hGA_eps q k) (hTi_eps k),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (hUτ_eps q k) (hTi_eps k), hG_eq_U q k]
        have hk2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => trTheta (k_phys_i p.1 p.2) q) (0, t) := by
          intro t ht
          have hxdA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R_base.lift.rayPoint p.1 i z) p.2 a) (0, t) := fun a => by
            refine (hJC.2.1.2.1 (hxi_A t ht a)).congr ?_
            have hev' : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ c' : Index, AnalyticAt ℂ (fun u => R_base.lift.rayPoint p.1 i z u c') p.2 := by
              rw [Filter.eventually_all]; intro c'
              exact (hxi_A t ht c').eventually_analyticAt.mono fun p hp => ssta_slice_snd hp
            exact hev'.mono fun p hp => (congrFun (hJC.2.1.1 fun c' => (hp c').differentiableAt.hasDerivAt).deriv a).symm
          have hd2A : AnalyticAt ℂ (fun p : ℂ × ℂ => R_base.lift.density p.1 (R_base.lift.rayPoint p.1 i z p.2)) (0, t) := by
            rw [hCan.2.2.2.2.1]
            exact AnalyticAt.comp (g := fun u : ℂ × MPt => d u.1 u.2) (f := fun p : ℂ × ℂ => (p.1, R_base.lift.rayPoint p.1 i z p.2))
              (hDen _ (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch ht).2).1
              (analyticAt_fst.prod (AnalyticAt.pi (hxi_A t ht)))
          fin_cases q
          · exact analyticAt_const
          · exact (hd2A.pow 2).fun_mul (hxdA (0, 0))
          · exact (hd2A.pow 2).fun_mul (hxdA (0, 1))
          · exact (hd2A.pow 2).fun_mul (hxdA (1, 0))
          · exact (hd2A.pow 2).fun_mul (hxdA (1, 1))
          · exact analyticAt_const
        have hUT_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => ((U p.1 p.2).mulVec (B_next.T p.1 i z)) q) (0, t) :=
          fun t ht => Finset.analyticAt_fun_sum Finset.univ fun k _ =>
            (hU_2A t ht q k).fun_mul (AnalyticAt.comp (g := fun ε => B_next.T ε i z k) (f := Prod.fst) (hTi_eps k) analyticAt_fst)
        have hU_to_k : jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).mulVec (B_next.T ε i z)) q) =
            jetTrunc (N + 1) (fun ε => trTheta (k_phys_i ε (τ ε)) q) :=
          ssta_jetTrunc_eq_of_comp_eq (N + 1)
            (F₁ := fun p => ((U p.1 p.2).mulVec (B_next.T p.1 i z)) q)
            (F₂ := fun p => trTheta (k_phys_i p.1 p.2) q)
            (hUT_2A _ hτ0_in) (hk2A _ hτ0_in) hτA
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht =>
              C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.2.1 Λ next d ft14LightConstBundle R_base hGraph hDen hCan hz_ch
                hU_2A hUinvA hUinv0 hUinv_prop ht q)
        -- Compare `trTheta (k_phys_i ε (τ ε)) q` with `(c_strict ε i j z)⁻¹ * B_next.T ε j (φ ε i j z) q`
        have hcA : AnalyticAt ℂ (fun ε => c_strict ε i j z) 0 := ssta_slice_eps (hStrictMult.1 i j z hz).1
        have hc0_ne : c_strict 0 i j z ≠ 0 := by
          have hc0_eq : c_strict 0 i j z = k5Multiplier i j z := (hStrictMult.1 i j z hz).2
          rw [hc0_eq]; exact ssta_k5Multiplier_ne_zero (hres_pt.1 i j z hz)
        have hciA : AnalyticAt ℂ (fun ε => (c_strict ε i j z)⁻¹) 0 := hcA.fun_inv hc0_ne
        have hTj_eps : AnalyticAt ℂ (fun ε => B_next.T ε j (φ ε i j z) q) 0 := by
          have hw_ch : φ 0 i j z ∈ next.chart j := by
            have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
              rw [← hres_pt.2 i j z hz]; funext m; exact (hJC.1.1 (N + 1) _).symm
            dsimp only [φ]
            rw [hres_pt.2 i j z hz]
            exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
          exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => B_next.T v.1 j v.2 q) (f := fun ε => (ε, φ ε i j z))
            (hBun.2 j _ hw_ch q).2.2.2 (analyticAt_id.prod hφA)
        have hkτ_A : AnalyticAt ℂ (fun ε => trTheta (k_phys_i ε (τ ε)) q) 0 :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => trTheta (k_phys_i p.1 p.2) q)
            (f := fun ε => (ε, τ ε)) (hk2A _ hτ0_in) (analyticAt_id.prod hτA)
        have hTj_eq_ck : jetTrunc (N + 1) (fun ε => B_next.T ε j (φ ε i j z) q) =
            jetTrunc (N + 1) (fun ε => c_strict ε i j z * trTheta (k_phys_i ε (τ ε)) q) := by
          have hcomp_idx : ∀ m : Index,
              jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0 ^ 2 *
                  deriv (R_base.lift.rayPoint ε j (φ ε i j z)) 0 m) =
                jetTrunc (N + 1) (fun ε => c_strict ε i j z *
                  (sourceRayDensity R_base.lift ε i z (τ ε) ^ 2 * deriv (R_base.lift.rayPoint ε i z) (τ ε) m)) := by
            intro m
            have hvj_A : AnalyticAt ℂ (fun ε => deriv (R_base.lift.rayPoint ε j (φ ε i j z)) 0 m) 0 := by
              have hR3j : ∀ c' : Index, AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => R_base.lift.rayPoint p.1.1 j p.1.2 p.2 c')
                  ((0, φ 0 i j z), 0) := fun c' =>
                AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 j v.2.1 v.2.2 c')
                  (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, p.1.2, p.2))
                  ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 c')
                  ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
              refine (AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s => R_base.lift.rayPoint p.1.1 j p.1.2 s m) p.2)
                (f := fun ε => ((ε, φ ε i j z), (0 : ℂ))) (hJC.2.1.2.1 (hR3j m))
                ((analyticAt_id.prod hφA).prod analyticAt_const)).congr ?_
              have hev' : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s => R_base.lift.rayPoint ε j (φ ε i j z) s c') 0 := by
                rw [Filter.eventually_all]; intro c'
                exact (((continuousAt_id.prodMk hφA.continuousAt).prodMk
                  (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
                  (hR3j c').eventually_analyticAt).mono fun ε hε => ssta_slice_snd hε
              exact hev'.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv m).symm
            have hvi_A : AnalyticAt ℂ (fun ε => deriv (R_base.lift.rayPoint ε i z) (τ ε) m) 0 := by
              refine (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s => R_base.lift.rayPoint p.1 i z s m) p.2)
                (f := fun ε => (ε, τ ε)) (hJC.2.1.2.1 (hxi_A _ hτ0_in m)) (analyticAt_id.prod hτA)).congr ?_
              have hev' : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s => R_base.lift.rayPoint ε i z s c') (τ ε) := by
                rw [Filter.eventually_all]; intro c'
                exact ((continuousAt_id.prodMk hτA.continuousAt).eventually
                  (hxi_A _ hτ0_in c').eventually_analyticAt).mono fun ε hε => ssta_slice_snd hε
              exact hev'.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv m).symm
            have hσt2 : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0 ^ 2) 0 := hσtgt_A.pow 2
            have hσh2 : AnalyticAt ℂ (fun ε => sourceRayDensity R_base.lift ε i z (τ ε) ^ 2) 0 := hσhit_A.pow 2
            have hd2_eq : jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε j (φ ε i j z) 0 ^ 2) =
                jetTrunc (N + 1) (fun ε => sourceRayDensity R_base.lift ε i z (τ ε) ^ 2) := by
              simp_rw [sq]
              rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hσtgt_A hσtgt_A, hJC.1.2.2.2.2.2.2.1 (N + 1) hσhit_A hσhit_A, hd_land]
            have hscale := C_5_7_strict_contact_multiplier_v1.2.2.2.1 next next.density d hP hGraph hCG R_base hCan hz m
            rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hσt2 hvj_A,
                hJC.1.2.2.2.2.2.2.1 (N + 1) hcA (hσh2.fun_mul hvi_A),
                hJC.1.2.2.2.2.2.2.1 (N + 1) hσh2 hvi_A,
                hd2_eq, hscale, hJC.1.2.2.2.2.2.2.1 (N + 1) hcA hvi_A]
            ring
          fin_cases q
          · simp [B_next, trTheta, trVec]
          · exact hcomp_idx (0, 0)
          · exact hcomp_idx (0, 1)
          · exact hcomp_idx (1, 0)
          · exact hcomp_idx (1, 1)
          · simp [B_next, trTheta, trVec]
        have hk_eq_ciTj : jetTrunc (N + 1) (fun ε => trTheta (k_phys_i ε (τ ε)) q) =
            jetTrunc (N + 1) (fun ε => (c_strict ε i j z)⁻¹ * B_next.T ε j (φ ε i j z) q) := by
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hciA hTj_eps, hTj_eq_ck,
              hJC.1.2.2.2.2.2.2.1 (N + 1) hcA hkτ_A, ← mul_assoc,
              (hJC.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) hcA hc0_ne).1, one_mul]
        exact hG_to_U.trans (hU_to_k.trans hk_eq_ciTj)
      · -- (4) M1-6a: `G_{ij}ᵀ * H_j(φ_{ij}) * G_{ij} ≡ H_i` via `C_5_4_strict_ray_tractor_transport_v1.2.2.2.1`
        intro a b
        have hHj_eps : ∀ k l : Fin 6, AnalyticAt ℂ (fun ε => B_next.H ε j (φ ε i j z) k l) 0 := fun k l => by
          have hw_ch : φ 0 i j z ∈ next.chart j := by
            have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
              rw [← hres_pt.2 i j z hz]; funext m; exact (hJC.1.1 (N + 1) _).symm
            dsimp only [φ]
            rw [hres_pt.2 i j z hz]
            exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
          exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => B_next.H v.1 j v.2 k l) (f := fun ε => (ε, φ ε i j z))
            ((hBun.2 j _ hw_ch k).1 l) (analyticAt_id.prod hφA)
        have hHhit_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ k l : Fin 6,
            AnalyticAt ℂ (fun p : ℂ × ℂ => trFormMatAt (R_base.lift.rawMetric p.1 (R_base.lift.rayPoint p.1 i z p.2)) k l) (0, t) := by
          intro t ht k l
          have hy_in := (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch ht).2
          have hg2 := fun p' r' => AnalyticAt.comp (g := fun u : ℂ × MPt => R_base.lift.rawMetric u.1 u.2 p' r')
            (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 i z v.2))
            ((hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy_in)).2 p' r')
            (analyticAt_fst.prod (AnalyticAt.pi (hxi_A t ht)))
          have hrw : (fun v : ℂ × ℂ => trFormMatAt (R_base.lift.rawMetric v.1 (R_base.lift.rayPoint v.1 i z v.2)) k l) =
              fun v => (Pi.single k (1 : ℂ) : Fin 6 → ℂ) 0 * (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 5 +
                (Pi.single k (1 : ℂ) : Fin 6 → ℂ) 5 * (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 0 +
                ∑ p' : Index, trMu (Pi.single k 1) p' *
                  ∑ s' : Index, R_base.lift.rawMetric v.1 (R_base.lift.rayPoint v.1 i z v.2) p' s' *
                    trMu (Pi.single l 1) s' := funext fun v => by
            simp [trFormMatAt, trFormAt, metricPair, dotProduct, Matrix.mulVec]
          rw [hrw]
          exact analyticAt_const.fun_add (Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
            analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun s' _ =>
              (hg2 p' s').fun_mul analyticAt_const))
        have hHhit_eps : ∀ k l : Fin 6,
            AnalyticAt ℂ (fun ε => trFormMatAt (R_base.lift.rawMetric ε (R_base.lift.rayPoint ε i z (τ ε))) k l) 0 :=
          fun k l => AnalyticAt.comp (g := fun p : ℂ × ℂ => trFormMatAt (R_base.lift.rawMetric p.1 (R_base.lift.rayPoint p.1 i z p.2)) k l)
            (f := fun ε => (ε, τ ε)) (hHhit_2A _ hτ0_in k l) (analyticAt_id.prod hτA)
        have hH_land : ∀ k l : Fin 6, jetTrunc (N + 1) (fun ε => B_next.H ε j (φ ε i j z) k l) =
            jetTrunc (N + 1) (fun ε => trFormMatAt (R_base.lift.rawMetric ε (R_base.lift.rayPoint ε i z (τ ε))) k l) := by
          intro k l
          have hFA : AnalyticAt ℂ (fun u : ℂ × MPt => trFormMatAt (R_base.lift.rawMetric u.1 u.2) k l) (0, R_base.lift.rayPoint 0 i z (τ 0)) := by
            have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hx_hit_in)).2
            have hrw : (fun u : ℂ × MPt => trFormMatAt (R_base.lift.rawMetric u.1 u.2) k l) =
                fun u => (Pi.single k (1 : ℂ) : Fin 6 → ℂ) 0 * (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 5 +
                  (Pi.single k (1 : ℂ) : Fin 6 → ℂ) 5 * (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 0 +
                  ∑ p' : Index, trMu (Pi.single k 1) p' *
                    ∑ s' : Index, R_base.lift.rawMetric u.1 u.2 p' s' * trMu (Pi.single l 1) s' := funext fun u => by
              simp [trFormMatAt, trFormAt, metricPair, dotProduct, Matrix.mulVec]
            rw [hrw]
            exact analyticAt_const.fun_add (Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
              analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun s' _ =>
                (hgA p' s').fun_mul analyticAt_const))
          exact (C_6_jet_multivariate_comp_inner Index (N + 1) (fun u : ℂ × MPt => trFormMatAt (R_base.lift.rawMetric u.1 u.2) k l)
            _ _ hY1A hY2A hFA hjet_land).symm
        -- Replace `(G, H_j(φ))` with `(U(τ), H_hit)`
        have hstep1 : jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).transpose * B_next.H ε j (φ ε i j z) * G_strict ε i j z) a b) =
            jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).transpose *
              trFormMatAt (R_base.lift.rawMetric ε (R_base.lift.rayPoint ε i z (τ ε))) * U ε (τ ε)) a b) := by
          have hrw : ∀ (M₁ M₂ : ℂ → Matrix (Fin 6) (Fin 6) ℂ),
              (fun ε => ((M₁ ε).transpose * M₂ ε * M₁ ε) a b) =
              fun ε => ∑ l : Fin 6, (∑ k : Fin 6, M₁ ε k a * M₂ ε k l) * M₁ ε l b := fun M₁ M₂ => funext fun ε => by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hrw, hrw,
            hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun l _ =>
              (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hGA_eps k a).fun_mul (hHj_eps k l)).fun_mul (hGA_eps l b)),
            hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun l _ =>
              (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hUτ_eps k a).fun_mul (hHhit_eps k l)).fun_mul (hUτ_eps l b))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hGA_eps k a).fun_mul (hHj_eps k l)) (hGA_eps l b),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hUτ_eps k a).fun_mul (hHhit_eps k l)) (hUτ_eps l b),
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hGA_eps k a).fun_mul (hHj_eps k l)),
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hUτ_eps k a).fun_mul (hHhit_eps k l)),
              hG_eq_U l b]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hGA_eps k a) (hHj_eps k l),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (hUτ_eps k a) (hHhit_eps k l),
              hG_eq_U k a, hH_land k l]
        -- Evaluate `C_5_4_strict_ray_tractor_transport_v1.2.2.2.1` at `t = τ ε`
        have hstep2 : jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).transpose *
              trFormMatAt (R_base.lift.rawMetric ε (R_base.lift.rayPoint ε i z (τ ε))) * U ε (τ ε)) a b) =
            jetTrunc (N + 1) (fun ε => B_next.H ε i z a b) := by
          have hP2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ =>
              ((U p.1 p.2).transpose * trFormMatAt (R_base.lift.rawMetric p.1 (R_base.lift.rayPoint p.1 i z p.2)) * U p.1 p.2) a b) (0, t) :=
            fun t ht => Finset.analyticAt_fun_sum Finset.univ fun l _ =>
              (Finset.analyticAt_fun_sum Finset.univ fun k _ => (hU_2A t ht k a).fun_mul (hHhit_2A t ht k l)).fun_mul (hU_2A t ht l b)
          have hHi_eps : AnalyticAt ℂ (fun ε => B_next.H ε i z a b) 0 := ssta_slice_eps ((hBun.2 i z hz_ch a).1 b)
          exact ssta_jetTrunc_eq_of_comp_eq (N + 1)
            (F₁ := fun p => ((U p.1 p.2).transpose * trFormMatAt (R_base.lift.rawMetric p.1 (R_base.lift.rayPoint p.1 i z p.2)) * U p.1 p.2) a b)
            (F₂ := fun p => B_next.H p.1 i z a b)
            (hP2A _ hτ0_in)
            (AnalyticAt.comp (g := fun ε => B_next.H ε i z a b) (f := Prod.fst) hHi_eps analyticAt_fst) hτA
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht =>
              C_5_4_strict_ray_tractor_transport_v1.2.2.2.1 Λ next d ft14LightConstBundle R_base hGraph hDen hCan hz_ch hU_tr ht a b)
        exact hstep1.trans hstep2
      · -- (5) M1-6b: `G_{ij} · trI(ε Λ) ≡ trI(ε Λ)` via `C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.1`
        intro q
        have hI_eps : ∀ k : Fin 6, AnalyticAt ℂ (fun ε => trI (ε * Λ) k) 0 := fun k =>
          ssta_slice_eps (hBun.2 i z hz_ch k).2.1
        have hG_to_U : jetTrunc (N + 1) (fun ε => ((G_strict ε i j z).mulVec (trI (ε * Λ))) q) =
            jetTrunc (N + 1) (fun ε => ((U ε (τ ε)).mulVec (trI (ε * Λ))) q) := by
          simp only [Matrix.mulVec, dotProduct]
          rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hGA_eps q k).fun_mul (hI_eps k)),
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ => (hUτ_eps q k).fun_mul (hI_eps k))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hGA_eps q k) (hI_eps k),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (hUτ_eps q k) (hI_eps k), hG_eq_U q k]
        have hUI_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => ((U p.1 p.2).mulVec (trI (p.1 * Λ))) q) (0, t) :=
          fun t ht => Finset.analyticAt_fun_sum Finset.univ fun k _ =>
            (hU_2A t ht q k).fun_mul (AnalyticAt.comp (g := fun ε => trI (ε * Λ) k) (f := Prod.fst) (hI_eps k) analyticAt_fst)
        have h0 := ssta_jetTrunc_eq_of_comp_eq (N + 1)
          (F₁ := fun p => ((U p.1 p.2).mulVec (trI (p.1 * Λ))) q)
          (F₂ := fun p => trI (p.1 * Λ) q)
          (hUI_2A _ hτ0_in)
          (AnalyticAt.comp (g := fun ε => trI (ε * Λ) q) (f := Prod.fst) (hI_eps q) analyticAt_fst) hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht =>
            C_5_4_strict_ray_tractor_transport_v1.2.2.2.2.1 Λ next d ft14LightConstBundle R_base hGraph hDen hCan hz_ch
              hU_2A hUinvA hUinv0 hUinv_prop ht q)
        exact hG_to_U.trans h0
    refine ⟨fun i j z hz => ⟨(hOv i j z hz).1, fun q => ⟨(hOv i j z hz).2.1 q, (hOv i j z hz).2.2.1 q⟩⟩,
      fun i j z hz => ⟨(hOv i j z hz).2.2.2.1, (hOv i j z hz).2.2.2.2.1, (hOv i j z hz).2.2.2.2.2⟩,
      hG_diag, hG_coc⟩
  exact ⟨B_next, rfl, hBun, hReb.1, hReb.2, hStrictMult, hStrictTr, hStrictAff⟩

/-- Strict S-6 tractor bundle construction from the modulo-`ε^(N+2)` Einstein equation:
derives trace-free Schouten vanishing via `C_5_ft14_step_optical_ode_v1.2` and delegates to
`strict_stepTractorAffine_of_schouten_zero`. -/
private theorem strict_stepTractorAffine [StepAffHyp T_5_7_strict_contact_multiplier_v1] [StepAffHyp T_5_4_strict_ray_tractor_transport_v1] [StepAffHyp T_5_4_strict_bundle_transport_cocycle_v1] [StepAffHyp T_5_ft14_step_tractor_affine_v1] [StepAffHyp T_5_ft14_step_jet_calculus_v1] [StepAffHyp T_5_ft14_step_optical_ode_v1] [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] [StepAffHyp T_6_jet_multivariate_comp_inner] [StepAffHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (hDen : FT14LightStageDensityHyp next r_pt d)
    (hCan : FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base)
    (hRic : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c')) :
    ∃ B_next : FT14LightRawBundle,
      B_next.c = strictContactMultiplier next ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsStrictSourceContactMultiplier nextC R_next ∧
      IsStrictSourceSelectedTractor Λ nextC R_next ∧
      IsStrictSourceAffineOverlap Λ nextC R_next :=
  strict_stepTractorAffine_of_schouten_zero Λ next d R_base hP hGraph hCG hDen hCan
    (C_5_ft14_step_optical_ode_v1.2 Λ next d ft14LightConstBundle R_base hDen hCan hRic)


/-! ### Section 1b: V2 upgrade of `strict_stepTractorAffine` (`D_5_4_strict_source_tractor_v2`) -/

private theorem sftv2_slice_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {x : E} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem sftv2_jetTrunc_eq_of_comp_eq [StepAffHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {F₁ F₂ : ℂ × ℂ → ℂ} {τ : ℂ → ℂ}
    (hF₁ : AnalyticAt ℂ F₁ (0, τ 0)) (hF₂ : AnalyticAt ℂ F₂ (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (heq : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F₁ (ε, t)) = jetTrunc M (fun ε => F₂ (ε, t))) :
    jetTrunc M (fun ε => F₁ (ε, τ ε)) = jetTrunc M (fun ε => F₂ (ε, τ ε)) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hA1_ev : ∀ᶠ t in 𝓝 (τ 0), AnalyticAt ℂ (fun ε => F₁ (ε, t)) 0 :=
    (((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) (τ 0)).prodMk continuousAt_id).eventually
      hF₁.eventually_analyticAt).mono fun _ h => by dsimp only [id] at h; exact sftv2_slice_eps h
  have hA2_ev : ∀ᶠ t in 𝓝 (τ 0), AnalyticAt ℂ (fun ε => F₂ (ε, t)) 0 :=
    (((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) (τ 0)).prodMk continuousAt_id).eventually
      hF₂.eventually_analyticAt).mono fun _ h => by dsimp only [id] at h; exact sftv2_slice_eps h
  have h0 := hJC.2.1.2.2.2.2.2.2.2.2.1 M (fun p : ℂ × ℂ => F₁ p - F₂ p) τ (hF₁.fun_sub hF₂) hτ
    (by
      filter_upwards [hA1_ev, hA2_ev, heq] with t h1 h2 he
      rw [hJC.1.2.2.2.2.2.2.2.2.1 M h1 h2, he, sub_self])
  have hA1 : AnalyticAt ℂ (fun ε => F₁ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₁) (f := fun ε => (ε, τ ε)) hF₁ (analyticAt_id.prod hτ)
  have hA2 : AnalyticAt ℂ (fun ε => F₂ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₂) (f := fun ε => (ε, τ ε)) hF₂ (analyticAt_id.prod hτ)
  rw [hJC.1.2.2.2.2.2.2.2.2.1 M hA1 hA2] at h0
  exact sub_eq_zero.1 h0

/-- V2 upgrade of `strict_stepTractorAffine`: strengthens the strict M1 and M2 predicates on the
rebundled stage readout `(nextC, R_next)` to `IsStrictSourceContactMultiplierV2`,
`IsStrictSourceSelectedTractorV2` (ray-ball inclusion on `readoutRayEvalBase`), and
`IsStrictSourceAffineOverlapV2` (single `j`-independent `IsSourceRayTractorTransportV2` per
chart point `(i, z)`). -/
private theorem strict_stepTractorAffine_v2 [StepAffHyp T_5_7_strict_contact_multiplier_v1] [StepAffHyp T_5_4_strict_ray_tractor_transport_v1] [StepAffHyp T_5_4_strict_bundle_transport_cocycle_v1] [StepAffHyp T_5_ft14_step_tractor_affine_v1] [StepAffHyp T_5_ft14_step_jet_calculus_v1] [StepAffHyp T_5_ft14_step_optical_ode_v1] [StepAffHyp T_4_2_tractor_const_data] [StepAffHyp T_4_2_tractor_linear] [StepAffHyp T_6_jet_multivariate_comp_inner] [StepAffHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (next : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ)
    (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (hDen : FT14LightStageDensityHyp next r_pt d)
    (hCan : FT14CanonicalReadoutData next r_pt r_dir ρ₀ d ft14LightConstBundle R_base)
    (hRic : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c' : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c') =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c')) :
    ∃ B_next : FT14LightRawBundle,
      B_next.c = strictContactMultiplier next ∧
      FT14LightBundleAnalytic next B_next ∧
      let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
      let nextC : GenerationStage (N + 1) :=
        { next with
          cauchy := fun i z q =>
            jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
      IsSourceStageReadout nextC R_next ∧
      IsAnalyticSourceReadout nextC R_next ∧
      IsStrictSourceContactMultiplierV2 nextC R_next ∧
      IsStrictSourceSelectedTractorV2 Λ nextC R_next ∧
      IsStrictSourceAffineOverlapV2 Λ nextC R_next := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨B_next, hBc, hBun, hSr, hAn, hMult1, hTr1, hAff1⟩ :=
    strict_stepTractorAffine Λ next d R_base hP hGraph hCG hDen hCan hRic
  let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
  let nextC : GenerationStage (N + 1) :=
    { next with
      cauchy := fun i z q =>
        jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
  refine ⟨B_next, hBc, hBun, hSr, hAn, ?_, ?_, ?_⟩
  · -- V2 contact multiplier
    exact ⟨hMult1, hres_pt.1, hres_pt.2⟩
  · -- V2 selected tractor (ray-ball inclusion on `readoutRayEvalBase`)
    refine ⟨hTr1, fun i z hz t ht => ?_⟩
    have hz_ch : z ∈ next.chart i := by
      rcases hz with h | h
      · exact h
      · rw [Set.mem_iUnion] at h
        obtain ⟨j, hj⟩ := h
        exact (hGraph.1.2.1 i j).2 hj
    have ht' : t ∈ ball (0 : ℂ) ρ₀ := by
      change t ∈ R_base.rayDomain i z at ht
      rwa [hCan.2.2.1] at ht
    change R_base.lift.rayPoint 0 i z t ∈ ball (0 : MPt) R_base.pointRadius
    rw [hCan.1]
    exact (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch ht').2
  · -- V2 affine overlap: one `j`-independent `IsSourceRayTractorTransportV2` per chart point `(i, z)`
    refine ⟨hAff1, fun i z hz_ch => ?_⟩
    obtain ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop⟩ :=
      C_5_4_strict_ray_tractor_transport_v1.2.1 Λ next d ft14LightConstBundle R_base hGraph hDen hCan hz_ch
    have hU_tr2 : IsSourceRayTractorTransportV2 Λ R_next i z U := by
      refine ⟨?_, ?_, ?_, ?_, hU_tr⟩
      · change IsOpen (R_base.rayDomain i z); rw [hCan.2.2.1]; exact isOpen_ball
      · change IsPreconnected (R_base.rayDomain i z)
        rw [hCan.2.2.1]; exact (convex_ball (0 : ℂ) ρ₀).isPreconnected
      · change (0 : ℂ) ∈ R_base.rayDomain i z; rw [hCan.2.2.1]; exact mem_ball_self hρ₀
      · intro t ht
        have ht' : t ∈ ball (0 : ℂ) ρ₀ := by
          change t ∈ R_base.rayDomain i z at ht; rwa [hCan.2.2.1] at ht
        change R_base.lift.rayPoint 0 i z t ∈ ball (0 : MPt) R_base.pointRadius
        rw [hCan.1]
        exact (hJC.2.2.2.2.2.2.2.2.1 next d ft14LightConstBundle R_base hGraph hCan hz_ch ht').2
    refine ⟨U, hU_tr2, fun j hz_ov a b => ?_⟩
    obtain ⟨-, -, U_j, hUj_tr, hG_eq_Uj⟩ := hAff1.2.1 i j z hz_ov
    let V : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε s => Uinv ε s * U_j ε s
    have hU_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 6,
        AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a' b') (0, t) := fun t ht a' b' =>
      hU_tr.1 t (by rw [hCan.2.2.1]; exact ht) a' b'
    have hUj_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 6,
        AnalyticAt ℂ (fun p : ℂ × ℂ => U_j p.1 p.2 a' b') (0, t) := fun t ht a' b' =>
      hUj_tr.1 t (by change t ∈ R_base.rayDomain i z; rw [hCan.2.2.1]; exact ht) a' b'
    have hVA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 6,
        AnalyticAt ℂ (fun p : ℂ × ℂ => V p.1 p.2 a' b') (0, t) := fun t ht a' b' =>
      Finset.analyticAt_fun_sum Finset.univ fun k _ => (hUinvA t ht a' k).fun_mul (hUj_2A t ht k b')
    have hV0_ev : ∀ a' b' : Fin 6,
        (fun ε => V ε 0 a' b' - (1 : Matrix (Fin 6) (Fin 6) ℂ) a' b') =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
      fun a' b' => by
        filter_upwards [hUinv0, hUj_tr.2.1] with ε h1 h2
        dsimp only [V]; rw [h1, h2, Matrix.mul_one, sub_self]
    have hVd_ev : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 6,
        (fun ε => deriv (fun s => V ε s a' b' - (1 : Matrix (Fin 6) (Fin 6) ℂ) a' b') t) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => 0 := by
      intro t ht a' b'
      have h1 := (continuousAt_id.prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually (hUinv_prop t ht)
      have h2 := (continuousAt_id.prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        (hUj_tr.2.2 t (by change t ∈ R_base.rayDomain i z; rw [hCan.2.2.1]; exact ht))
      filter_upwards [h1, h2] with ε ⟨_, _, hdUinv⟩ hdUj
      dsimp only [id] at hdUinv hdUj ⊢
      let A : Matrix (Fin 6) (Fin 6) ℂ :=
        trConnMat (ε * Λ) (R_base.lift.rawMetric ε) (R_base.lift.rayPoint ε i z t)
          (deriv (R_base.lift.rayPoint ε i z) t)
      have hdUj_ent : ∀ k : Fin 6,
          HasDerivAt (fun s => U_j ε s k b') (-((A * U_j ε t) k b')) t := fun k => by
        have hode := ssta_hasDerivAt_pi_apply (hdUj (Pi.single b' 1)) k
        have hfun : (fun s => (U_j ε s).mulVec (Pi.single b' 1) k) = fun s => U_j ε s k b' :=
          funext fun s => by
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hfun] at hode
        refine hode.congr_deriv ?_
        show -(trConn (ε * Λ) (R_base.lift.rawMetric ε) (R_base.lift.rayPoint ε i z t)
            (deriv (R_base.lift.rayPoint ε i z) t) ((U_j ε t).mulVec (Pi.single b' 1)) k) =
          -((A * U_j ε t) k b')
        congr 1
        rw [← trConnMat_mulVec]
        have hv : (U_j ε t).mulVec (Pi.single b' 1) = fun r => U_j ε t r b' := funext fun r => by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hv]
        rfl
      have hdV : HasDerivAt (fun s => V ε s a' b' - (1 : Matrix (Fin 6) (Fin 6) ℂ) a' b')
          (∑ k : Fin 6, ((Uinv ε t * A) a' k * U_j ε t k b' +
            Uinv ε t a' k * (-((A * U_j ε t) k b')))) t :=
        (HasDerivAt.fun_sum fun k _ => (hdUinv a' k).fun_mul (hdUj_ent k)).sub_const _
      rw [hdV.deriv]
      have hsum_eq : (∑ k : Fin 6, ((Uinv ε t * A) a' k * U_j ε t k b' +
            Uinv ε t a' k * (-((A * U_j ε t) k b')))) =
          ((Uinv ε t * A) * U_j ε t - Uinv ε t * (A * U_j ε t)) a' b' := by
        rw [Matrix.sub_apply]
        change _ = (∑ k : Fin 6, (Uinv ε t * A) a' k * U_j ε t k b') -
            (∑ k : Fin 6, Uinv ε t a' k * (A * U_j ε t) k b')
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_eq, Matrix.mul_assoc, sub_self, Matrix.zero_apply]
    have hV_eq : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 6,
        jetTrunc (N + 1) (fun ε => V ε t a' b') =
          jetTrunc (N + 1) (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a' b') := fun t ht a' b' => by
      have h0 := C_5_4_strict_bundle_transport_cocycle_v1.1 (N + 1) isOpen_ball
        (convex_ball (0 : ℂ) ρ₀).isPreconnected (mem_ball_self hρ₀)
        (F := fun p => V p.1 p.2 a' b' - (1 : Matrix (Fin 6) (Fin 6) ℂ) a' b')
        (fun s hs => (hVA s hs a' b').fun_sub analyticAt_const)
        ((hJC.1.2.1 (N + 1) (hV0_ev a' b')).trans (hJC.1.2.2.2.1 (N + 1)))
        (fun s hs => (hJC.1.2.1 (N + 1) (hVd_ev s hs a' b')).trans (hJC.1.2.2.2.1 (N + 1)))
        t ht
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (sftv2_slice_eps (hVA t ht a' b')) analyticAt_const] at h0
      exact sub_eq_zero.1 h0
    have hUj_eq_U : ∀ t ∈ ball (0 : ℂ) ρ₀,
        jetTrunc (N + 1) (fun ε => U_j ε t a b) = jetTrunc (N + 1) (fun ε => U ε t a b) := fun t ht => by
      have hev : (fun ε => U_j ε t a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => (U ε t * V ε t) a b :=
        ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hUinv_prop t ht)).mono fun ε ⟨_, hRU, _⟩ => by
            dsimp only [V, id] at hRU ⊢
            rw [← Matrix.mul_assoc, hRU, Matrix.one_mul]
      rw [hJC.1.2.1 (N + 1) hev]
      simp only [Matrix.mul_apply]
      rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun k _ =>
        (sftv2_slice_eps (hU_2A t ht a k)).fun_mul (sftv2_slice_eps (hVA t ht k b))]
      have hsum : ∑ k : Fin 6, jetTrunc (N + 1) (fun ε => U ε t a k * V ε t k b) =
          ∑ k : Fin 6, jetTrunc (N + 1) (fun ε => U ε t a k * (1 : Matrix (Fin 6) (Fin 6) ℂ) k b) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (sftv2_slice_eps (hU_2A t ht a k))
                (sftv2_slice_eps (hVA t ht k b)),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (sftv2_slice_eps (hU_2A t ht a k)) analyticAt_const,
              hV_eq t ht k b]
      rw [hsum, ← hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun k _ =>
        (sftv2_slice_eps (hU_2A t ht a k)).fun_mul analyticAt_const]
      have heq1 : (fun ε => ∑ k : Fin 6, U ε t a k * (1 : Matrix (Fin 6) (Fin 6) ℂ) k b) =
          fun ε => U ε t a b := funext fun ε => by simp [Matrix.one_apply]
      rw [heq1]
    have hτA : AnalyticAt ℂ (fun ε => R_base.lift.hitTime ε i j z) 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz_ov).1
    have hτ0_in : R_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
      rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz_ov, mem_ball_zero_iff]
      exact hGraph.2.2.2.2.2.2.2.2.2.2.2 i j z hz_ov
    have hcomp : jetTrunc (N + 1) (fun ε => U_j ε (R_base.lift.hitTime ε i j z) a b) =
        jetTrunc (N + 1) (fun ε => U ε (R_base.lift.hitTime ε i j z) a b) :=
      sftv2_jetTrunc_eq_of_comp_eq (N + 1)
        (F₁ := fun p => U_j p.1 p.2 a b) (F₂ := fun p => U p.1 p.2 a b)
        (hUj_2A _ hτ0_in a b) (hU_2A _ hτ0_in a b) hτA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht => hUj_eq_U t ht)
    exact (hG_eq_Uj a b).trans hcomp



@[expose] public section

theorem S_5_4_strict_step_tractor_affine_v2_v1
    (h_1 : T_5_7_strict_contact_multiplier_v1)
    (h_2 : T_5_4_strict_ray_tractor_transport_v1)
    (h_3 : T_5_4_strict_bundle_transport_cocycle_v1)
    (h_4 : T_5_ft14_step_tractor_affine_v1)
    (h_5 : T_5_ft14_step_jet_calculus_v1)
    (h_6 : T_5_ft14_step_optical_ode_v1)
    (h_7 : T_4_2_tractor_const_data)
    (h_8 : T_4_2_tractor_linear)
    (h_9 : T_6_jet_multivariate_comp_inner)
    (h_10 : T_6_jet_trunc_residue) :
    T_5_4_strict_step_tractor_affine_v2 := by
  have : StepAffHyp T_5_7_strict_contact_multiplier_v1 := ⟨h_1⟩
  have : StepAffHyp T_5_4_strict_ray_tractor_transport_v1 := ⟨h_2⟩
  have : StepAffHyp T_5_4_strict_bundle_transport_cocycle_v1 := ⟨h_3⟩
  have : StepAffHyp T_5_ft14_step_tractor_affine_v1 := ⟨h_4⟩
  have : StepAffHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_5⟩
  have : StepAffHyp T_5_ft14_step_optical_ode_v1 := ⟨h_6⟩
  have : StepAffHyp T_4_2_tractor_const_data := ⟨h_7⟩
  have : StepAffHyp T_4_2_tractor_linear := ⟨h_8⟩
  have : StepAffHyp T_6_jet_multivariate_comp_inner := ⟨h_9⟩
  have : StepAffHyp T_6_jet_trunc_residue := ⟨h_10⟩
  intro N P
  exact strict_stepTractorAffine_v2

end

end ProjectiveTwistorEinsteinGerms.Cards

end
