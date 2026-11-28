module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Proof of `T_5_ft14_step_optical_ode_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open ActualMetricCovariantSlotCommutator DirectionalDerivatives
open MultiParameterNativeJets (analyticAt_coordinatePartial)
open scoped Topology BigOperators

private class OptODEHyp (P : Prop) : Prop where
  out : P

private theorem ft14j_jetTrunc_congr [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : f =ᶠ[𝓝 (0 : ℂ)] g), jetTrunc M f = jetTrunc M g :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.1
private theorem ft14j_jetTrunc_const [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (c : ℂ), jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.1
private theorem ft14j_jetTrunc_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.1
private theorem ft14j_jetTrunc_one [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ), jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.1
private theorem ft14j_jetTrunc_add [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.1
private theorem ft14j_jetTrunc_mul [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_neg [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f : ℂ → ℂ} (_ : AnalyticAt ℂ f 0), jetTrunc M (fun ε => -f ε) = -jetTrunc M f :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_sub [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0), jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_sum [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (_ : ∀ a ∈ s, AnalyticAt ℂ (f a) 0), jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_inv_mul [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : f 0 ≠ 0), jetTrunc M (fun ε => (f ε)⁻¹) * jetTrunc M f = 1 ∧
    jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹) = 1 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_div [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {f g : ℂ → ℂ} (_ : AnalyticAt ℂ f 0)
    (_ : AnalyticAt ℂ g 0) (_ : g 0 ≠ 0), jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹) :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_eq_zero_iff [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) (f : ℂ → ℂ), jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (m : ℕ) {f g : ℂ → ℂ}
    (_ : AnalyticAt ℂ f 0) (_ : AnalyticAt ℂ g 0)
    (_ : f 0 = 0) (_ : jetTrunc m g = 0), jetTrunc (m + 1) (fun ε => f ε * g ε) = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem ft14j_hasDerivAt_pi [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (_ : ∀ a : ι, HasDerivAt (fun s => f s a) (f' a) t), HasDerivAt f f' t :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.1
private theorem ft14j_analyticAt_deriv_snd [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p₀ : E × ℂ} (_ : AnalyticAt ℂ F p₀), AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.1
private theorem ft14j_jetTrunc_deriv_snd_congr [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {F G : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (_ : AnalyticAt ℂ F (0, t₀)) (_ : AnalyticAt ℂ G (0, t₀))
    (_ : ∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => G (ε, t))), jetTrunc M (fun ε => deriv (fun t => F (ε, t)) t₀) =
      jetTrunc M (fun ε => deriv (fun t => G (ε, t)) t₀) :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.1
private theorem ft14j_const_on_ball [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {c : ℂ} {ρ : ℝ} (_ : 0 < ρ) {f : ℂ → ℂ}
    (_ : ∀ t ∈ ball c ρ, DifferentiableAt ℂ f t)
    (_ : ∀ t ∈ ball c ρ, deriv f t = 0), ∀ t ∈ ball c ρ, f t = f c :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.1
private theorem ft14j_jetTrunc_zero_of_deriv_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (M : ℕ) {ρ : ℝ} (_ : 0 < ρ)
    {F : ℂ × ℂ → ℂ} (_ : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ F (0, t))
    (_ : jetTrunc M (fun ε => F (ε, 0)) = 0)
    (_ : ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) t) = 0), ∀ t ∈ ball (0 : ℂ) ρ, jetTrunc M (fun ε => F (ε, t)) = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.1
private theorem ft14j_jetTrunc_fderiv_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {ι : Type} [Fintype ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ) (_ : AnalyticAt ℂ H (0, y₀))
    (_ : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) (w : ι → ℂ), ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.1
private theorem ft14j_jetTrunc_comp_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (_ : AnalyticAt ℂ H (0, Y 0))
    (_ : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (_ : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0), jetTrunc M (fun ε => H (ε, Y ε)) = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.1.2.2.2.2.2.2.2.1
private theorem ft14_trialMetricOfGraph_symm [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt)
    (a b : Index), trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.1
private theorem ft14_auxMetric_zero_eq_flat [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {x : MPt} (_ : x ∈ ball (0 : MPt) r_pt), R.lift.auxMetric 0 x = FixedTangent.metric :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.1
private theorem ft14_flat_ray_eq [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (_ : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (_ : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (_ : z ∈ C.chart i) {t : ℂ} (_ : t ∈ ball (0 : ℂ) ρ₀), R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧ R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.2.2.1
private theorem ft14_ricci_congr_of_eventuallyEq [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ {g g' : MetricField} {x : MPt}
    (_ : g =ᶠ[𝓝 x] g') (b c : Index), generationRicci g x b c = generationRicci g' x b c :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.2.2.2.1
private theorem ft14_ricci_flat_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] : ∀ (x : MPt) (b c : Index), generationRicci (fun _ => FixedTangent.metric) x b c = 0 :=
  (OptODEHyp.out (P := T_5_ft14_step_jet_calculus_v1)).2.2.2.2.2.2.2.2.2.2.1

private theorem ft14o_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have he : (fun t : ℂ => shift x a t) = fun t => x + t • Pi.single a (1 : ℂ) := by
    funext t j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  have h0 : x + (0 : ℂ) • Pi.single a (1 : ℂ) = x := by simp
  have h1 := hf.hasFDerivAt
  rw [← h0] at h1
  have hcomp := h1.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x)
  simpa only [coordPartial, he, Function.comp_def, id_eq, h0, one_smul] using hcomp.deriv


private theorem ft14o_coordPartial_comm {f : MPt → ℂ} {x : MPt} (hf : AnalyticAt ℂ f x)
    (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have hev_b : coordPartial b f =ᶠ[𝓝 x] directional (Pi.single b 1) f :=
    hf.eventually_analyticAt.mono fun y hy => ft14o_coordPartial_eq_fderiv hy.differentiableAt b
  have hev_a : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a 1) f :=
    hf.eventually_analyticAt.mono fun y hy => ft14o_coordPartial_eq_fderiv hy.differentiableAt a
  have hdb : AnalyticAt ℂ (directional (Pi.single b 1) f) x := analyticAt_directional hf _
  have hda : AnalyticAt ℂ (directional (Pi.single a 1) f) x := analyticAt_directional hf _
  have h1 : coordPartial a (coordPartial b f) x =
      directional (Pi.single a 1) (directional (Pi.single b 1) f) x := by
    rw [ft14o_coordPartial_eq_fderiv (hdb.differentiableAt.congr_of_eventuallyEq hev_b) a]
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single a 1)) (hev_b.fderiv_eq (𝕜 := ℂ))
  have h2 : coordPartial b (coordPartial a f) x =
      directional (Pi.single b 1) (directional (Pi.single a 1) f) x := by
    rw [ft14o_coordPartial_eq_fderiv (hda.differentiableAt.congr_of_eventuallyEq hev_a) b]
    exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b 1)) (hev_a.fderiv_eq (𝕜 := ℂ))
  rw [h1, h2]
  exact directional_commute hf (Pi.single a 1) (Pi.single b 1)


private theorem ft14o_coordPartial_congr {f g : MPt → ℂ} {x : MPt} (a : Index)
    (h : f =ᶠ[𝓝 x] g) : coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 0) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  have hev : (fun t => f (shift x a t)) =ᶠ[𝓝 (0 : ℂ)] fun t => g (shift x a t) := ht.eventually h
  exact hev.deriv_eq


private theorem ft14o_coordPartial_add {f g : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    coordPartial a (fun y => f y + g y) x = coordPartial a f x + coordPartial a g x := by
  have hfd : fderiv ℂ (fun y => f y + g y) x = fderiv ℂ f x + fderiv ℂ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  have hfg : DifferentiableAt ℂ (fun y => f y + g y) x := hf.add hg
  rw [ft14o_coordPartial_eq_fderiv hfg a, ft14o_coordPartial_eq_fderiv hf a,
    ft14o_coordPartial_eq_fderiv hg a, hfd]
  rfl


private theorem ft14o_coordPartial_sub {f g : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    coordPartial a (fun y => f y - g y) x = coordPartial a f x - coordPartial a g x := by
  have hfd : fderiv ℂ (fun y => f y - g y) x = fderiv ℂ f x - fderiv ℂ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  have hfg : DifferentiableAt ℂ (fun y => f y - g y) x := hf.sub hg
  rw [ft14o_coordPartial_eq_fderiv hfg a, ft14o_coordPartial_eq_fderiv hf a,
    ft14o_coordPartial_eq_fderiv hg a, hfd]
  rfl


private theorem ft14o_hasDerivAt_shift (x : MPt) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a 1) 0 := by
  have he : shift x a = fun t : ℂ => x + t • Pi.single a (1 : ℂ) := by
    funext t j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x


private theorem ft14o_coordPartial_mul {f g : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    coordPartial a (fun y => f y * g y) x =
      coordPartial a f x * g x + f x * coordPartial a g x := by
  have hs := ft14o_hasDerivAt_shift x a
  have h1 : HasDerivAt (fun t => f (shift x a t)) (coordPartial a f x) 0 := by
    have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (shift_zero x a).symm
    rwa [← ft14o_coordPartial_eq_fderiv hf a] at hc
  have h2 : HasDerivAt (fun t => g (shift x a t)) (coordPartial a g x) 0 := by
    have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (shift_zero x a).symm
    rwa [← ft14o_coordPartial_eq_fderiv hg a] at hc
  have hmul := h1.mul h2
  simp only [shift_zero] at hmul
  exact hmul.deriv


private theorem ft14o_coordPartial_sum {ι : Type*} (s : Finset ι) (f : ι → MPt → ℂ)
    {x : MPt} (a : Index) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    coordPartial a (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordPartial a (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial]
  | insert i s hi ih =>
    have hfi : DifferentiableAt ℂ (f i) x := hf i (Finset.mem_insert_self i s)
    have hfs : DifferentiableAt ℂ (fun y => ∑ j ∈ s, f j y) x :=
      DifferentiableAt.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e, ft14o_coordPartial_add a hfi hfs, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]


private theorem ft14o_coordPartial_inv {f : MPt → ℂ} {x : MPt} (a : Index)
    (hf : DifferentiableAt ℂ f x) (hf0 : f x ≠ 0) :
    coordPartial a (fun y => (f y)⁻¹) x = -((f x)⁻¹ ^ 2) * coordPartial a f x := by
  have hs := ft14o_hasDerivAt_shift x a
  have h1 : HasDerivAt (fun t => f (shift x a t)) (coordPartial a f x) 0 := by
    have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (shift_zero x a).symm
    rwa [← ft14o_coordPartial_eq_fderiv hf a] at hc
  have hinv := h1.inv (by simpa [shift_zero] using hf0)
  simp only [shift_zero] at hinv
  have hder : deriv (fun t => (f (shift x a t))⁻¹) 0 = -coordPartial a f x / f x ^ 2 := hinv.deriv
  show deriv (fun t => (f (shift x a t))⁻¹) 0 = _
  rw [hder]
  field_simp [hf0]


private theorem ft14o_analyticAt_coordPartial {f : MPt → ℂ} {x : MPt} (hf : AnalyticAt ℂ f x)
    (a : Index) : AnalyticAt ℂ (coordPartial a f) x :=
  (analyticAt_directional hf (Pi.single a 1)).congr
    (hf.eventually_analyticAt.mono fun _ hy => (ft14o_coordPartial_eq_fderiv hy.differentiableAt a).symm)



private theorem ft14o_smul_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ}
    {M : Matrix n n ℂ} (hc : c ≠ 0) (hdet : M.det ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet)]


private theorem ft14o_ricci_eq_sum_raised (g inv : MetricField) (x : MPt)
    (hinv : inv x * g x = 1) (b c : Index) :
    WaveMetricGeometry.ricci g inv x b c = ∑ a : Index, raisedCurvature g inv x a b c a := by
  unfold WaveMetricGeometry.ricci curvature
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ d : Index, inv x a d * ∑ m : Index, g x d m * raisedCurvature g inv x a b c m
      = ∑ m : Index, (∑ d : Index, inv x a d * g x d m) * raisedCurvature g inv x a b c m := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    _ = ∑ m : Index, (if a = m then (1 : ℂ) else 0) * raisedCurvature g inv x a b c m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have h1 : (∑ d : Index, inv x a d * g x d m) = (inv x * g x) a m := rfl
          rw [h1, hinv, Matrix.one_apply]
    _ = raisedCurvature g inv x a b c a := by simp


private theorem ft14o_connection_symm (g inv : MetricField) (x : MPt)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ p q : Index, g y p q = g y q p) (b c m : Index) :
    connection g inv x b c m = connection g inv x c b m := by
  simp only [connection, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  unfold lowerConnection metricFirst
  have hbc : coordPartial n (fun y => g y b c) x = coordPartial n (fun y => g y c b) x :=
    ft14o_coordPartial_congr n (hsym.mono fun y hy => hy b c)
  rw [hbc]
  ring


private theorem ft14o_connection_metric_compat (g inv : MetricField) (x : MPt)
    (hgi : g x * inv x = 1) (hsym : ∀ᶠ y in 𝓝 x, ∀ p q : Index, g y p q = g y q p)
    (a b c : Index) :
    (∑ m : Index, g x c m * connection g inv x a b m) +
      (∑ m : Index, g x b m * connection g inv x a c m) = metricFirst g x a b c := by
  rw [lower_connection g inv x hgi a b c, lower_connection g inv x hgi a c b]
  have hs : ∀ p q r : Index, metricFirst g x p q r = metricFirst g x p r q := fun p q r =>
    ft14o_coordPartial_congr p (hsym.mono fun y hy => hy q r)
  unfold lowerConnection
  rw [hs b a c, hs c a b, hs a c b]
  ring


private def ft14ConfF (d : MPt → ℂ) (a : Index) (y : MPt) : ℂ :=
  (d y)⁻¹ * coordPartial a d y


private def ft14ConfFUp (g : MetricField) (d : MPt → ℂ) (m : Index) (y : MPt) : ℂ :=
  ∑ n : Index, (g y)⁻¹ m n * ft14ConfF d n y


private def ft14ConfC (g : MetricField) (d : MPt → ℂ) (y : MPt) (b c m : Index) : ℂ :=
  (if m = c then ft14ConfF d b y else 0) + (if m = b then ft14ConfF d c y else 0) -
    g y b c * ft14ConfFUp g d m y


private theorem ft14o_conformal_connection (g : MetricField) (d : MPt → ℂ) (y : MPt)
    (hg : ∀ p q, DifferentiableAt ℂ (fun u => g u p q) y)
    (hd : DifferentiableAt ℂ d y) (hd0 : d y ≠ 0) (hdet : (g y).det ≠ 0)
    (hsym : ∀ p q, g y p q = g y q p) (b c m : Index) :
    let gtilde : MetricField := fun u => (d u ^ 2) • g u
    connection gtilde (ordinaryMetricInverse gtilde) y b c m =
      connection g (ordinaryMetricInverse g) y b c m + ft14ConfC g d y b c m := by
  intro gtilde
  have hgt_inv : ordinaryMetricInverse gtilde y = ((d y ^ 2)⁻¹ : ℂ) • (g y)⁻¹ :=
    ft14o_smul_inv_eq (pow_ne_zero 2 hd0) hdet
  have hd2_diff : DifferentiableAt ℂ (fun u => d u ^ 2) y := hd.pow 2
  have hd2_pd : ∀ a : Index, coordPartial a (fun u => d u ^ 2) y = 2 * d y * coordPartial a d y :=
    fun a => by
      have e : (fun u => d u ^ 2) = fun u => d u * d u := funext fun _ => pow_two _
      rw [e, ft14o_coordPartial_mul a hd hd]
      ring
  have hfirst_t : ∀ a p q : Index,
      metricFirst gtilde y a p q =
        2 * d y * coordPartial a d y * g y p q + d y ^ 2 * metricFirst g y a p q := fun a p q => by
    show coordPartial a (fun u => d u ^ 2 * g u p q) y = _
    rw [ft14o_coordPartial_mul a hd2_diff (hg p q), hd2_pd a]
    rfl
  have hlow_t : ∀ n : Index,
      lowerConnection (metricFirst gtilde y) b c n =
        d y ^ 2 * lowerConnection (metricFirst g y) b c n +
        d y * (coordPartial b d y * g y c n + coordPartial c d y * g y b n -
          coordPartial n d y * g y b c) := fun n => by
    unfold lowerConnection
    rw [hfirst_t b c n, hfirst_t c b n, hfirst_t n b c]
    ring
  have hmul_g : ∀ q : Index, (∑ n : Index, (g y)⁻¹ m n * g y q n) = if m = q then 1 else 0 :=
    fun q => by
      have h1 : (∑ n : Index, (g y)⁻¹ m n * g y q n) = ((g y)⁻¹ * g y) m q := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun n _ => by rw [hsym q n]
      rw [h1, Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
  simp only [connection, Matrix.mulVec, dotProduct, hgt_inv, Matrix.smul_apply, smul_eq_mul,
    hlow_t]
  have hterm : ∀ n : Index,
      (d y ^ 2)⁻¹ * (g y)⁻¹ m n *
        (d y ^ 2 * lowerConnection (metricFirst g y) b c n +
          d y * (coordPartial b d y * g y c n + coordPartial c d y * g y b n -
            coordPartial n d y * g y b c)) =
      (g y)⁻¹ m n * lowerConnection (metricFirst g y) b c n +
      ((g y)⁻¹ m n * g y c n) * ft14ConfF d b y +
      ((g y)⁻¹ m n * g y b n) * ft14ConfF d c y -
      g y b c * ((g y)⁻¹ m n * ft14ConfF d n y) := fun n => by
    unfold ft14ConfF
    field_simp [hd0]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hmul_g c, hmul_g b]
  simp only [ft14ConfC, ft14ConfFUp, ordinaryMetricInverse]
  split_ifs <;> ring


private theorem ft14o_conformal_C_trace (g : MetricField) (d : MPt → ℂ) (y : MPt)
    (hdet : (g y).det ≠ 0) (hsym : ∀ p q, g y p q = g y q p) (c : Index) :
    (∑ a : Index, ft14ConfC g d y a c a) = 4 * ft14ConfF d c y := by
  unfold ft14ConfC ft14ConfFUp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ a : Index, if a = c then ft14ConfF d a y else 0) = ft14ConfF d c y := by simp
  have h2 : (∑ a : Index, if a = a then ft14ConfF d c y else 0) = 4 * ft14ConfF d c y := by
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num
  have h3 : (∑ a : Index, g y a c * ∑ n : Index, (g y)⁻¹ a n * ft14ConfF d n y) =
      ft14ConfF d c y := by
    calc ∑ a : Index, g y a c * ∑ n : Index, (g y)⁻¹ a n * ft14ConfF d n y
        = ∑ n : Index, (∑ a : Index, g y c a * (g y)⁻¹ a n) * ft14ConfF d n y := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [hsym a c]; ring
      _ = ∑ n : Index, (if c = n then (1 : ℂ) else 0) * ft14ConfF d n y := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have hm : (∑ a : Index, g y c a * (g y)⁻¹ a n) = (g y * (g y)⁻¹) c n := rfl
            rw [hm, Matrix.mul_nonsing_inv (g y) (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
      _ = ft14ConfF d c y := by simp
  rw [h1, h2, h3]
  ring


private theorem ft14o_conformal_CC_quad (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (hdet : (g x).det ≠ 0) (hsym : ∀ p q, g x p q = g x q p) (b c : Index) :
    (∑ a : Index, ∑ n : Index,
      (ft14ConfC g d x a n a * ft14ConfC g d x b c n -
        ft14ConfC g d x b n a * ft14ConfC g d x a c n)) =
    2 * ft14ConfF d b x * ft14ConfF d c x -
      2 * g x b c * (∑ n : Index, ft14ConfF d n x * ft14ConfFUp g d n x) := by
  have hsum_gf : ∀ q : Index, (∑ a : Index, g x q a * ft14ConfFUp g d a x) = ft14ConfF d q x :=
    fun q => by
      unfold ft14ConfFUp
      calc ∑ a : Index, g x q a * ∑ n : Index, (g x)⁻¹ a n * ft14ConfF d n x
          = ∑ n : Index, (∑ a : Index, g x q a * (g x)⁻¹ a n) * ft14ConfF d n x := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ n : Index, (if q = n then (1 : ℂ) else 0) * ft14ConfF d n x := by
              refine Finset.sum_congr rfl fun n _ => ?_
              have hm : (∑ a : Index, g x q a * (g x)⁻¹ a n) = (g x * (g x)⁻¹) q n := rfl
              rw [hm, Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
        _ = ft14ConfF d q x := by simp
  have hsum_gf' : ∀ q : Index, (∑ a : Index, g x a q * ft14ConfFUp g d a x) = ft14ConfF d q x :=
    fun q => by
      simpa only [hsym _ q] using hsum_gf q
  have hcard : (∑ _ : Index, (1 : ℂ)) = 4 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    norm_num
  have h1 : (∑ a : Index, ∑ n : Index, ft14ConfC g d x a n a * ft14ConfC g d x b c n) =
      8 * ft14ConfF d b x * ft14ConfF d c x -
        4 * g x b c * (∑ n : Index, ft14ConfF d n x * ft14ConfFUp g d n x) := by
    rw [Finset.sum_comm]
    have htr : ∀ n : Index, (∑ a : Index, ft14ConfC g d x a n a * ft14ConfC g d x b c n) =
        4 * ft14ConfF d n x * ft14ConfC g d x b c n := fun n => by
      rw [← Finset.sum_mul, ft14o_conformal_C_trace g d x hdet hsym n]
    simp_rw [htr]
    unfold ft14ConfC
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ n : Index, 4 * ft14ConfF d n x * if n = c then ft14ConfF d b x else 0) =
        4 * ft14ConfF d b x * ft14ConfF d c x := by
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]; ring
      · intro n _ hnc; simp only [hnc, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hb : (∑ n : Index, 4 * ft14ConfF d n x * if n = b then ft14ConfF d c x else 0) =
        4 * ft14ConfF d b x * ft14ConfF d c x := by
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
      · intro n _ hnb; simp only [hnb, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hc : (∑ n : Index, 4 * ft14ConfF d n x * (g x b c * ft14ConfFUp g d n x)) =
        4 * g x b c * (∑ n : Index, ft14ConfF d n x * ft14ConfFUp g d n x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [ha, hb, hc]
    ring
  have h2 : (∑ a : Index, ∑ n : Index, ft14ConfC g d x b n a * ft14ConfC g d x a c n) =
      6 * ft14ConfF d b x * ft14ConfF d c x -
        2 * g x b c * (∑ n : Index, ft14ConfF d n x * ft14ConfFUp g d n x) := by
    let f := fun a => ft14ConfF d a x
    let fu := fun a => ft14ConfFUp g d a x
    have hexp : ∀ a n : Index, ft14ConfC g d x b n a * ft14ConfC g d x a c n =
        ((if a = n then f b else 0) * (if n = c then f a else 0) +
         (if a = n then f b else 0) * (if n = a then f c else 0) -
         (if a = n then f b else 0) * (g x a c * fu n)) +
        ((if a = b then f n else 0) * (if n = c then f a else 0) +
         (if a = b then f n else 0) * (if n = a then f c else 0) -
         (if a = b then f n else 0) * (g x a c * fu n)) -
        ((g x b n * fu a) * (if n = c then f a else 0) +
         (g x b n * fu a) * (if n = a then f c else 0) -
         (g x b n * fu a) * (g x a c * fu n)) := fun a n => by
      dsimp only [ft14ConfC, f, fu]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have t1 : (∑ a : Index, ∑ n : Index, (if a = n then f b else 0) * (if n = c then f a else 0)) =
        f b * f c := by simp
    have t2 : (∑ a : Index, ∑ n : Index, (if a = n then f b else 0) * (if n = a then f c else 0)) =
        4 * (f b * f c) := by
      have hi : ∀ a : Index, (∑ n : Index, (if a = n then f b else 0) * (if n = a then f c else 0)) =
          (1 : ℂ) * (f b * f c) := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul]
        · intro n _ hna; simp only [hna, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      simp_rw [hi, ← Finset.sum_mul, hcard]
    have t3 : (∑ a : Index, ∑ n : Index, (if a = n then f b else 0) * (g x a c * fu n)) =
        f b * f c := by
      have hi : ∀ a : Index, (∑ n : Index, (if a = n then f b else 0) * (g x a c * fu n)) =
          f b * (g x a c * fu a) := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
        · intro n _ hna; simp only [hna.symm, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      simp_rw [hi]
      rw [← Finset.mul_sum]
      dsimp only [f, fu]
      rw [hsum_gf' c]
    have t4 : (∑ a : Index, ∑ n : Index, (if a = b then f n else 0) * (if n = c then f a else 0)) =
        f b * f c := by simp [mul_comm]
    have t5 : (∑ a : Index, ∑ n : Index, (if a = b then f n else 0) * (if n = a then f c else 0)) =
        f b * f c := by simp
    have t6 : (∑ a : Index, ∑ n : Index, (if a = b then f n else 0) * (g x a c * fu n)) =
        g x b c * (∑ n : Index, f n * fu n) := by
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      · intro a _ hab; simp only [hab, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have t7 : (∑ a : Index, ∑ n : Index, (g x b n * fu a) * (if n = c then f a else 0)) =
        g x b c * (∑ a : Index, f a * fu a) := by
      have hi : ∀ a : Index, (∑ n : Index, (g x b n * fu a) * (if n = c then f a else 0)) =
          g x b c * (f a * fu a) := fun a => by
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]; ring
        · intro n _ hnc; simp only [hnc, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      simp_rw [hi, ← Finset.mul_sum]
    have t8 : (∑ a : Index, ∑ n : Index, (g x b n * fu a) * (if n = a then f c else 0)) =
        f b * f c := by
      have hi : ∀ a : Index, (∑ n : Index, (g x b n * fu a) * (if n = a then f c else 0)) =
          (g x b a * fu a) * f c := fun a => by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
        · intro n _ hna; simp only [hna, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      simp_rw [hi]
      rw [← Finset.sum_mul]
      dsimp only [f, fu]
      rw [hsum_gf b]
    have t9 : (∑ a : Index, ∑ n : Index, (g x b n * fu a) * (g x a c * fu n)) =
        f b * f c := by
      calc ∑ a : Index, ∑ n : Index, (g x b n * fu a) * (g x a c * fu n)
          = (∑ a : Index, g x a c * fu a) * (∑ n : Index, g x b n * fu n) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
        _ = f c * f b := by rw [hsum_gf' c, hsum_gf b]
        _ = f b * f c := mul_comm _ _
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
    ring
  simp_rw [Finset.sum_sub_distrib]
  rw [h1, h2]
  ring


private theorem ft14o_conformal_ricci_D1 (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) x)
    (hd : AnalyticAt ℂ d x) (hd0 : d x ≠ 0) (hdet : (g x).det ≠ 0) (b c : Index) :
    (∑ a : Index, coordPartial a (fun y => ft14ConfC g d y b c a) x) =
      2 * coordPartial b (ft14ConfF d c) x -
      (∑ a : Index, metricFirst g x a b c * ft14ConfFUp g d a x) -
      g x b c * (∑ a : Index, coordPartial a (ft14ConfFUp g d a) x) := by
  have hfA : ∀ a : Index, AnalyticAt ℂ (ft14ConfF d a) x := fun a =>
    (hd.fun_inv hd0).fun_mul (ft14o_analyticAt_coordPartial hd a)
  have hfupA : ∀ m : Index, AnalyticAt ℂ (ft14ConfFUp g d m) x := fun m =>
    Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m n).fun_mul (hfA n)
  have hpdf : ∀ p q : Index,
      coordPartial p (ft14ConfF d q) x =
        (d x)⁻¹ * coordPartial p (coordPartial q d) x - ft14ConfF d p x * ft14ConfF d q x :=
    fun p q => by
      unfold ft14ConfF
      rw [ft14o_coordPartial_mul p (hd.fun_inv hd0).differentiableAt
        (ft14o_analyticAt_coordPartial hd q).differentiableAt,
        ft14o_coordPartial_inv p hd.differentiableAt hd0]
      ring
  have hpd_symm : coordPartial c (ft14ConfF d b) x = coordPartial b (ft14ConfF d c) x := by
    rw [hpdf c b, hpdf b c, ft14o_coordPartial_comm hd c b]
    ring
  have hterm : ∀ a : Index,
      coordPartial a (fun y => ft14ConfC g d y b c a) x =
      (if a = c then coordPartial a (ft14ConfF d b) x else 0) +
      (if a = b then coordPartial a (ft14ConfF d c) x else 0) -
      (metricFirst g x a b c * ft14ConfFUp g d a x +
        g x b c * coordPartial a (ft14ConfFUp g d a) x) := fun a => by
    unfold ft14ConfC
    have h1 : DifferentiableAt ℂ (fun y => if a = c then ft14ConfF d b y else 0) x := by
      by_cases h : a = c
      · simp only [h, ↓reduceIte]; exact (hfA b).differentiableAt
      · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
    have h2 : DifferentiableAt ℂ (fun y => if a = b then ft14ConfF d c y else 0) x := by
      by_cases h : a = b
      · simp only [h, ↓reduceIte]; exact (hfA c).differentiableAt
      · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
    have h12 : DifferentiableAt ℂ (fun y => (if a = c then ft14ConfF d b y else 0) +
        (if a = b then ft14ConfF d c y else 0)) x := h1.add h2
    have h3 : DifferentiableAt ℂ (fun y => g y b c * ft14ConfFUp g d a y) x :=
      (hg b c).differentiableAt.mul (hfupA a).differentiableAt
    rw [ft14o_coordPartial_sub a h12 h3,
      ft14o_coordPartial_add a h1 h2,
      ft14o_coordPartial_mul a (hg b c).differentiableAt (hfupA a).differentiableAt]
    congr 1
    · congr 1
      · by_cases h : a = c <;> simp [h, coordPartial]
      · by_cases h : a = b <;> simp [h, coordPartial]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ha : (∑ a : Index, if a = c then coordPartial a (ft14ConfF d b) x else 0) =
      coordPartial c (ft14ConfF d b) x := by simp
  have hb : (∑ a : Index, if a = b then coordPartial a (ft14ConfF d c) x else 0) =
      coordPartial b (ft14ConfF d c) x := by simp
  rw [ha, hb, hpd_symm]
  ring


private theorem ft14o_conformal_ricci_GammaC_s1 (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (Γ : Index → Index → Index → ℂ) (b c : Index) :
    (∑ a : Index, ∑ n : Index, Γ a n a * ft14ConfC g d x b c n) =
      (∑ a : Index, Γ a c a) * ft14ConfF d b x + (∑ a : Index, Γ a b a) * ft14ConfF d c x -
      g x b c * (∑ a : Index, ∑ n : Index, Γ a n a * ft14ConfFUp g d n x) := by
  have hi : ∀ a : Index, (∑ n : Index, Γ a n a * ft14ConfC g d x b c n) =
      Γ a c a * ft14ConfF d b x + Γ a b a * ft14ConfF d c x -
        g x b c * (∑ n : Index, Γ a n a * ft14ConfFUp g d n x) := fun a => by
    unfold ft14ConfC
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]
        · intro n _ hnc; simp only [hnc, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
        · intro n _ hnb; simp only [hnb, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ b) hm
    · exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum]


private theorem ft14o_conformal_ricci_GammaC_s2 (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (Γ : Index → Index → Index → ℂ)
    (hdet : (g x).det ≠ 0) (hsym0 : ∀ p q : Index, g x p q = g x q p) (b c : Index) :
    (∑ a : Index, ∑ n : Index, ft14ConfC g d x a n a * Γ b c n) =
      4 * (∑ n : Index, ft14ConfF d n x * Γ b c n) := by
  rw [Finset.sum_comm]
  have hi : ∀ n : Index, (∑ a : Index, ft14ConfC g d x a n a * Γ b c n) =
      4 * (ft14ConfF d n x * Γ b c n) := fun n => by
    rw [← Finset.sum_mul, ft14o_conformal_C_trace g d x hdet hsym0 n]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum]


private theorem ft14o_conformal_ricci_GammaC_s3 (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (Γ : Index → Index → Index → ℂ)
    (hΓsym : ∀ p q m : Index, Γ p q m = Γ q p m)
    (hsym0 : ∀ p q : Index, g x p q = g x q p) (b c : Index) :
    (∑ a : Index, ∑ n : Index, Γ b n a * ft14ConfC g d x a c n) =
      (∑ a : Index, ft14ConfF d a x * Γ b c a) + (∑ a : Index, Γ a b a) * ft14ConfF d c x -
      (∑ n : Index, (∑ a : Index, g x c a * Γ n b a) * ft14ConfFUp g d n x) := by
  have hi : ∀ a : Index, (∑ n : Index, Γ b n a * ft14ConfC g d x a c n) =
      ft14ConfF d a x * Γ b c a + Γ a b a * ft14ConfF d c x -
        ∑ n : Index, g x c a * Γ n b a * ft14ConfFUp g d n x := fun a => by
    unfold ft14ConfC
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]; ring
        · intro n _ hnc; simp only [hnc, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, hΓsym b a a]
        · intro n _ hna; simp only [hna, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ a) hm
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hsym0 a c, hΓsym b n a]
      ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm


private theorem ft14o_conformal_ricci_GammaC_s4 (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (Γ : Index → Index → Index → ℂ) (b c : Index) :
    (∑ a : Index, ∑ n : Index, ft14ConfC g d x b n a * Γ a c n) =
      (∑ a : Index, Γ a c a) * ft14ConfF d b x + (∑ a : Index, ft14ConfF d a x * Γ b c a) -
      (∑ a : Index, (∑ n : Index, g x b n * Γ a c n) * ft14ConfFUp g d a x) := by
  have hi : ∀ a : Index, (∑ n : Index, ft14ConfC g d x b n a * Γ a c n) =
      Γ a c a * ft14ConfF d b x + (if a = b then ∑ n : Index, ft14ConfF d n x * Γ a c n else 0) -
      (∑ n : Index, g x b n * Γ a c n) * ft14ConfFUp g d a x := fun a => by
    unfold ft14ConfC
    simp_rw [sub_mul, add_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; ring
        · intro n _ hna; simp only [hna.symm, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      · by_cases hab : a = b
        · simp only [hab, ↓reduceIte]
        · simp only [hab, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  congr 1
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
  · intro a _ hab; simp only [hab, ↓reduceIte]
  · intro hm; exact absurd (Finset.mem_univ b) hm


private theorem ft14o_conformal_ricci_GammaC (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (hdet : (g x).det ≠ 0) (hsym : ∀ᶠ y in 𝓝 x, ∀ p q : Index, g y p q = g y q p)
    (b c : Index) :
    let Γ := fun p q m => connection g (ordinaryMetricInverse g) x p q m
    let C := fun p q m => ft14ConfC g d x p q m
    let f := fun a => ft14ConfF d a x
    let fu := fun a => ft14ConfFUp g d a x
    (∑ a : Index, ∑ n : Index,
      (Γ a n a * C b c n + C a n a * Γ b c n - Γ b n a * C a c n - C b n a * Γ a c n)) =
    2 * (∑ m : Index, f m * Γ b c m) + (∑ a : Index, metricFirst g x a b c * fu a) -
      g x b c * (∑ a : Index, ∑ n : Index, Γ a n a * fu n) := by
  intro Γ C f fu
  have hgi' : g x * ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet)
  have hΓsym : ∀ p q m : Index, Γ p q m = Γ q p m := fun p q m =>
    ft14o_connection_symm g (ordinaryMetricInverse g) x hsym p q m
  have hsym0 : ∀ p q : Index, g x p q = g x q p := hsym.self_of_nhds
  have hmc : (∑ n : Index, (∑ a : Index, g x c a * Γ n b a) * ft14ConfFUp g d n x) +
      (∑ a : Index, (∑ n : Index, g x b n * Γ a c n) * ft14ConfFUp g d a x) =
      ∑ a : Index, metricFirst g x a b c * ft14ConfFUp g d a x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_mul, ft14o_connection_metric_compat g (ordinaryMetricInverse g) x hgi' hsym a b c]
  have hcomb : ∀ (Γ₀ : Index → Index → Index → ℂ),
      (∀ p q m : Index, Γ₀ p q m = Γ₀ q p m) →
      ((∑ n : Index, (∑ a : Index, g x c a * Γ₀ n b a) * ft14ConfFUp g d n x) +
        (∑ a : Index, (∑ n : Index, g x b n * Γ₀ a c n) * ft14ConfFUp g d a x) =
        ∑ a : Index, metricFirst g x a b c * ft14ConfFUp g d a x) →
      (∑ a : Index, ∑ n : Index,
        (Γ₀ a n a * ft14ConfC g d x b c n + ft14ConfC g d x a n a * Γ₀ b c n -
          Γ₀ b n a * ft14ConfC g d x a c n - ft14ConfC g d x b n a * Γ₀ a c n)) =
      2 * (∑ m : Index, ft14ConfF d m x * Γ₀ b c m) +
        (∑ a : Index, metricFirst g x a b c * ft14ConfFUp g d a x) -
        g x b c * (∑ a : Index, ∑ n : Index, Γ₀ a n a * ft14ConfFUp g d n x) := by
    intro Γ₀ hΓ₀sym hmc₀
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ft14o_conformal_ricci_GammaC_s1 g d x Γ₀ b c,
      ft14o_conformal_ricci_GammaC_s2 g d x Γ₀ hdet hsym0 b c,
      ft14o_conformal_ricci_GammaC_s3 g d x Γ₀ hΓ₀sym hsym0 b c,
      ft14o_conformal_ricci_GammaC_s4 g d x Γ₀ b c]
    linear_combination hmc₀
  exact hcomb Γ hΓsym hmc


private theorem ft14o_conformal_ricci_Gamma_to_Gammat (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (b c : Index)
    (hconn_at : ∀ m : Index,
      connection (fun u => (d u ^ 2) • g u) (ordinaryMetricInverse (fun u => (d u ^ 2) • g u)) x b c m =
        connection g (ordinaryMetricInverse g) x b c m + ft14ConfC g d x b c m) :
    let gtilde : MetricField := fun u => (d u ^ 2) • g u
    2 * (∑ m : Index, ft14ConfF d m x * connection g (ordinaryMetricInverse g) x b c m) =
      2 * (d x)⁻¹ * (∑ m : Index, connection gtilde (ordinaryMetricInverse gtilde) x b c m *
        coordPartial m d x) -
      4 * ft14ConfF d b x * ft14ConfF d c x +
      2 * g x b c * (∑ n : Index, ft14ConfF d n x * ft14ConfFUp g d n x) := by
  intro gtilde
  have hsub : ∀ m : Index, ft14ConfF d m x * connection g (ordinaryMetricInverse g) x b c m =
      ft14ConfF d m x * connection gtilde (ordinaryMetricInverse gtilde) x b c m -
        ft14ConfF d m x * ft14ConfC g d x b c m := fun m => by
    rw [hconn_at m]; ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  have hterm1 : (∑ m : Index, ft14ConfF d m x *
        connection gtilde (ordinaryMetricInverse gtilde) x b c m) =
      (d x)⁻¹ * (∑ m : Index, connection gtilde (ordinaryMetricInverse gtilde) x b c m *
        coordPartial m d x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold ft14ConfF; ring
  have hterm2 : (∑ m : Index, ft14ConfF d m x * ft14ConfC g d x b c m) =
      2 * ft14ConfF d b x * ft14ConfF d c x -
        g x b c * (∑ m : Index, ft14ConfF d m x * ft14ConfFUp g d m x) := by
    unfold ft14ConfC
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have ha : (∑ m : Index, ft14ConfF d m x * if m = c then ft14ConfF d b x else 0) =
        ft14ConfF d b x * ft14ConfF d c x := by
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]; ring
      · intro m _ hmc; simp only [hmc, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hb : (∑ m : Index, ft14ConfF d m x * if m = b then ft14ConfF d c x else 0) =
        ft14ConfF d b x * ft14ConfF d c x := by
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
      · intro m _ hmb; simp only [hmb, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hc : (∑ m : Index, ft14ConfF d m x * (g x b c * ft14ConfFUp g d m x)) =
        ∑ m : Index, g x b c * (ft14ConfF d m x * ft14ConfFUp g d m x) :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [ha, hb, hc]
    ring
  rw [hterm1, hterm2]
  ring


private theorem ft14o_conformal_ricci_diff (g : MetricField) (d : MPt → ℂ) (x : MPt)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) x)
    (hd : AnalyticAt ℂ d x) (hd0 : d x ≠ 0) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ p q : Index, g y p q = g y q p) (b c : Index) :
    let gtilde : MetricField := fun u => (d u ^ 2) • g u
    let S_conf : ℂ :=
      (∑ a : Index, coordPartial a (ft14ConfFUp g d a) x) +
        ∑ a : Index, ∑ n : Index,
          connection g (ordinaryMetricInverse g) x a n a * ft14ConfFUp g d n x
    generationRicci gtilde x b c - generationRicci g x b c =
      -(2 : ℂ) * (d x)⁻¹ *
        (coordPartial b (coordPartial c d) x -
          ∑ m : Index, connection gtilde (ordinaryMetricInverse gtilde) x b c m *
            coordPartial m d x) -
      S_conf * g x b c := by
  intro gtilde S_conf
  have hgt_det : (gtilde x).det ≠ 0 := by
    have h1 : (gtilde x).det = (d x ^ 2) ^ Fintype.card Index * (g x).det :=
      Matrix.det_smul (g x) (d x ^ 2)
    rw [h1]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hd0)) hdet
  have hgi : ordinaryMetricInverse g x * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.2 hdet)
  have hgt_i : ordinaryMetricInverse gtilde x * gtilde x = 1 :=
    Matrix.nonsing_inv_mul (gtilde x) (isUnit_iff_ne_zero.2 hgt_det)
  have hg_ev : ∀ᶠ y in 𝓝 x, ∀ p q : Index, AnalyticAt ℂ (fun u => g u p q) y := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
    exact (hg p q).eventually_analyticAt
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hd_ev : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ d y ∧ d y ≠ 0 :=
    hd.eventually_analyticAt.and (hd.continuousAt.eventually_ne hd0)
  have hconn_ev : ∀ p q m : Index,
      (fun y => connection gtilde (ordinaryMetricInverse gtilde) y p q m) =ᶠ[𝓝 x]
      fun y => connection g (ordinaryMetricInverse g) y p q m + ft14ConfC g d y p q m :=
    fun p q m => by
      filter_upwards [hg_ev, hdet_ev, hd_ev, hsym] with y hyg hydet ⟨hyd, hyd0⟩ hys
      exact ft14o_conformal_connection g d y (fun u v => (hyg u v).differentiableAt)
        hyd.differentiableAt hyd0 hydet hys p q m
  have hfA : ∀ a : Index, AnalyticAt ℂ (ft14ConfF d a) x := fun a =>
    (hd.fun_inv hd0).fun_mul (ft14o_analyticAt_coordPartial hd a)
  have hfupA : ∀ m : Index, AnalyticAt ℂ (ft14ConfFUp g d m) x := fun m =>
    Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m n).fun_mul (hfA n)
  have hCA : ∀ p q m : Index, AnalyticAt ℂ (fun y => ft14ConfC g d y p q m) x := fun p q m => by
    unfold ft14ConfC
    have h1 : AnalyticAt ℂ (fun y => if m = q then ft14ConfF d p y else 0) x := by
      by_cases hmq : m = q
      · simp only [hmq, ↓reduceIte]; exact hfA p
      · simp only [hmq, ↓reduceIte]; exact analyticAt_const
    have h2 : AnalyticAt ℂ (fun y => if m = p then ft14ConfF d q y else 0) x := by
      by_cases hmp : m = p
      · simp only [hmp, ↓reduceIte]; exact hfA q
      · simp only [hmp, ↓reduceIte]; exact analyticAt_const
    exact (h1.fun_add h2).fun_sub ((hg p q).fun_mul (hfupA m))
  have hΓA : ∀ p q m : Index,
      AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y p q m) x := fun p q m => by
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    refine Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m n).fun_mul ?_
    exact (((ft14o_analyticAt_coordPartial (hg q n) p).fun_add
      (ft14o_analyticAt_coordPartial (hg p n) q)).fun_sub
      (ft14o_analyticAt_coordPartial (hg p q) n)).div_const
  let Γ := fun p q m => connection g (ordinaryMetricInverse g) x p q m
  let C := fun p q m => ft14ConfC g d x p q m
  have hdiff_rc : generationRicci gtilde x b c - generationRicci g x b c =
      (∑ a : Index, coordPartial a (fun y => ft14ConfC g d y b c a) x) -
      (∑ a : Index, coordPartial b (fun y => ft14ConfC g d y a c a) x) +
      (∑ a : Index, ∑ n : Index,
        (Γ a n a * C b c n + C a n a * Γ b c n - Γ b n a * C a c n - C b n a * Γ a c n)) +
      (∑ a : Index, ∑ n : Index, (C a n a * C b c n - C b n a * C a c n)) := by
    unfold generationRicci
    rw [ft14o_ricci_eq_sum_raised gtilde _ x hgt_i b c,
      ft14o_ricci_eq_sum_raised g _ x hgi b c, ← Finset.sum_sub_distrib]
    have hterm : ∀ a : Index,
        raisedCurvature gtilde (ordinaryMetricInverse gtilde) x a b c a -
          raisedCurvature g (ordinaryMetricInverse g) x a b c a =
        coordPartial a (fun y => ft14ConfC g d y b c a) x -
          coordPartial b (fun y => ft14ConfC g d y a c a) x +
          (∑ n : Index, (Γ a n a * C b c n + C a n a * Γ b c n -
            Γ b n a * C a c n - C b n a * Γ a c n)) +
          (∑ n : Index, (C a n a * C b c n - C b n a * C a c n)) := fun a => by
      unfold raisedCurvature
      rw [ft14o_coordPartial_congr a (hconn_ev b c a),
        ft14o_coordPartial_congr b (hconn_ev a c a),
        ft14o_coordPartial_add a (hΓA b c a).differentiableAt (hCA b c a).differentiableAt,
        ft14o_coordPartial_add b (hΓA a c a).differentiableAt (hCA a c a).differentiableAt]
      have hquad : ∀ n : Index,
          (connection gtilde (ordinaryMetricInverse gtilde) x a n a *
            connection gtilde (ordinaryMetricInverse gtilde) x b c n -
           connection gtilde (ordinaryMetricInverse gtilde) x b n a *
            connection gtilde (ordinaryMetricInverse gtilde) x a c n) -
          (Γ a n a * Γ b c n - Γ b n a * Γ a c n) =
          (Γ a n a * C b c n + C a n a * Γ b c n - Γ b n a * C a c n - C b n a * Γ a c n) +
          (C a n a * C b c n - C b n a * C a c n) := fun n => by
        have h1 : connection gtilde (ordinaryMetricInverse gtilde) x a n a = Γ a n a + C a n a :=
          (hconn_ev a n a).self_of_nhds
        have h2 : connection gtilde (ordinaryMetricInverse gtilde) x b c n = Γ b c n + C b c n :=
          (hconn_ev b c n).self_of_nhds
        have h3 : connection gtilde (ordinaryMetricInverse gtilde) x b n a = Γ b n a + C b n a :=
          (hconn_ev b n a).self_of_nhds
        have h4 : connection gtilde (ordinaryMetricInverse gtilde) x a c n = Γ a c n + C a c n :=
          (hconn_ev a c n).self_of_nhds
        rw [h1, h2, h3, h4]
        ring
      have hsum_sub :
          (∑ n : Index,
              (connection gtilde (ordinaryMetricInverse gtilde) x a n a *
                connection gtilde (ordinaryMetricInverse gtilde) x b c n -
               connection gtilde (ordinaryMetricInverse gtilde) x b n a *
                connection gtilde (ordinaryMetricInverse gtilde) x a c n)) -
            (∑ n : Index, (Γ a n a * Γ b c n - Γ b n a * Γ a c n)) =
          (∑ n : Index, (Γ a n a * C b c n + C a n a * Γ b c n -
            Γ b n a * C a c n - C b n a * Γ a c n)) +
          (∑ n : Index, (C a n a * C b c n - C b n a * C a c n)) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hquad, Finset.sum_add_distrib]
      linear_combination hsum_sub
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hD1 := ft14o_conformal_ricci_D1 g d x hg hd hd0 hdet b c
  have hD2 : (∑ a : Index, coordPartial b (fun y => ft14ConfC g d y a c a) x) =
      4 * coordPartial b (ft14ConfF d c) x := by
    rw [← ft14o_coordPartial_sum Finset.univ (fun a y => ft14ConfC g d y a c a) b
      fun a _ => (hCA a c a).differentiableAt]
    have hev : (fun y => ∑ a : Index, ft14ConfC g d y a c a) =ᶠ[𝓝 x]
        fun y => 4 * ft14ConfF d c y := by
      filter_upwards [hdet_ev, hsym] with y hydet hys
      exact ft14o_conformal_C_trace g d y hydet hys c
    rw [ft14o_coordPartial_congr b hev, WaveMetricGeometry.coordPartial_const_mul]
  have hΓC := ft14o_conformal_ricci_GammaC g d x hdet hsym b c
  have hpdf : coordPartial b (ft14ConfF d c) x =
      (d x)⁻¹ * coordPartial b (coordPartial c d) x - ft14ConfF d b x * ft14ConfF d c x := by
    unfold ft14ConfF
    rw [ft14o_coordPartial_mul b (hd.fun_inv hd0).differentiableAt
      (ft14o_analyticAt_coordPartial hd c).differentiableAt,
      ft14o_coordPartial_inv b hd.differentiableAt hd0]
    ring
  have hΓ_to_Γt := ft14o_conformal_ricci_Gamma_to_Gammat g d x b c fun m =>
    (hconn_ev b c m).self_of_nhds
  rw [hdiff_rc, hD1, hD2, hΓC, ft14o_conformal_CC_quad g d x hdet hsym.self_of_nhds b c,
    hpdf, hΓ_to_Γt]
  dsimp only [S_conf, Γ]
  ring



private theorem ft14o_chain_deriv_ray {F : MPt → ℂ} {x : ℂ → MPt} {t : ℂ}
    (hF : DifferentiableAt ℂ F (x t)) (hx : DifferentiableAt ℂ x t) :
    HasDerivAt (fun s => F (x s)) (∑ a : Index, coordPartial a F (x t) * deriv x t a) t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  have hdecomp : deriv x t = ∑ a : Index, deriv x t a • (Pi.single a (1 : ℂ) : MPt) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  have heval : fderiv ℂ F (x t) (deriv x t) =
      ∑ a : Index, coordPartial a F (x t) * deriv x t a := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, ft14o_coordPartial_eq_fderiv hF a, mul_comm]
  simpa only [Function.comp_def, heval] using hcomp


private theorem ft14o_coordPartial_matInv (A : MetricField) (y : MPt) (a p q : Index)
    (hA : ∀ r s, DifferentiableAt ℂ (fun u => A u r s) y)
    (hAi : ∀ r s, DifferentiableAt ℂ (fun u => (A u)⁻¹ r s) y)
    (hdet : ∀ᶠ u in 𝓝 y, (A u).det ≠ 0) :
    coordPartial a (fun u => (A u)⁻¹ p q) y =
      -∑ r : Index, ∑ s : Index, (A y)⁻¹ p r * metricFirst A y a r s * (A y)⁻¹ s q := by
  have hmul_ev : ∀ r : Index, (fun u => ∑ s : Index, (A u)⁻¹ p s * A u s r) =ᶠ[𝓝 y]
      fun _ => if p = r then (1 : ℂ) else 0 := fun r =>
    hdet.mono fun u hu => by
      dsimp only
      have hm : (∑ s : Index, (A u)⁻¹ p s * A u s r) = ((A u)⁻¹ * A u) p r := rfl
      rw [hm, Matrix.nonsing_inv_mul (A u) (isUnit_iff_ne_zero.2 hu), Matrix.one_apply]
  have h0 : ∀ r : Index,
      (∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r) =
      -(∑ s : Index, (A y)⁻¹ p s * metricFirst A y a s r) := fun r => by
    have hpd := ft14o_coordPartial_congr a (hmul_ev r)
    have hterm_diff : ∀ s ∈ (Finset.univ : Finset Index),
        DifferentiableAt ℂ (fun u => (A u)⁻¹ p s * A u s r) y := fun s _ => (hAi p s).mul (hA s r)
    rw [ft14o_coordPartial_sum Finset.univ (fun s u => (A u)⁻¹ p s * A u s r) a hterm_diff] at hpd
    have hconst0 : coordPartial a (fun _ : MPt => if p = r then (1 : ℂ) else 0) y = 0 := by
      simp [coordPartial]
    rw [hconst0] at hpd
    have hterm : ∀ s : Index,
        coordPartial a (fun u => (A u)⁻¹ p s * A u s r) y =
        coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r +
          (A y)⁻¹ p s * metricFirst A y a s r := fun s =>
      ft14o_coordPartial_mul a (hAi p s) (hA s r)
    simp_rw [hterm, Finset.sum_add_distrib] at hpd
    exact eq_neg_of_add_eq_zero_left hpd
  calc coordPartial a (fun u => (A u)⁻¹ p q) y
      = ∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * (if s = q then (1 : ℂ) else 0) := by
          simp
    _ = ∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y *
          (∑ r : Index, A y s r * (A y)⁻¹ r q) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hm : (∑ r : Index, A y s r * (A y)⁻¹ r q) = (A y * (A y)⁻¹) s q := rfl
          rw [hm, Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.2 hdet.self_of_nhds),
            Matrix.one_apply]
    _ = ∑ r : Index, (∑ s : Index, coordPartial a (fun u => (A u)⁻¹ p s) y * A y s r) *
          (A y)⁻¹ r q := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
    _ = ∑ r : Index, -(∑ s : Index, (A y)⁻¹ p s * metricFirst A y a s r) * (A y)⁻¹ r q := by
          simp_rw [h0]
    _ = -∑ r : Index, ∑ s : Index, (A y)⁻¹ p r * metricFirst A y a r s * (A y)⁻¹ s q := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]


private theorem ft14o_eikonal_ray_null_geodesic [OptODEHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    let x := fun ε s => R.lift.rayPoint ε i z s
    let A := R.lift.auxMetric
    jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
    ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun s => deriv (x ε) s m) t +
        ∑ a : Index, ∑ b : Index,
          connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) a b m *
            deriv (x ε) t a * deriv (x ε) t b) = 0 := by
  intro x A
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt := (ft14_flat_ray_eq C d B R hGraph hCan hz ht).2
  have hq_in : (![z 2, z 4] : K5Dir) ∈ ball (0 : K5Dir) r_dir := by
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff (by linarith [hGraph.2.2.2.1])).2 fun m => by
      fin_cases m
      · exact (hfit.2.1 i z hz).1
      · exact (hfit.2.1 i z hz).2.1
  let G : ℂ × MPt → ℂ := fun p => R.lift.graph p.1 i p.2 ![z 2, z 4]
  have hGA : ∀ y ∈ ball (0 : MPt) r_pt, AnalyticAt ℂ G (0, y) := fun y hy => by
    have h1 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
      (by rw [hCan.2.1]; exact mem_ball_zero_iff.1 hq_in)
    exact AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
      (f := fun p : ℂ × MPt => (p.1, (p.2, ![z 2, z 4]))) h1
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hAA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, y) := fun y hy a b =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) a b
  have hAdet : ∀ y ∈ ball (0 : MPt) r_pt, (A 0 y).det ≠ 0 := fun y hy =>
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
  have hAsym : ∀ ε y a b, A ε y a b = A ε y b a := fun ε y a b => by
    dsimp only [A]
    rw [hCan.2.2.2.2.2.1]
    exact ft14_trialMetricOfGraph_symm _ ε y a b
  have hAinv_sym : ∀ ε y a b, (A ε y)⁻¹ a b = (A ε y)⁻¹ b a := fun ε y a b => by
    have htr : ((A ε y)⁻¹)ᵀ = (A ε y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      ext p q
      exact hAsym ε y q p
    exact congrFun (congrFun htr b) a
  have hAinvA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => (A p.1 p.2)⁻¹ a b) (0, y) := fun y hy a b =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => A p.1 p.2)
      (hAA y hy) (hAdet y hy) a b
  have hGpdA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun u => G (p.1, u)) p.2) (0, y) :=
    fun y hy a => analyticAt_coordinatePartial (hGA y hy) a
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, s) := fun s hs a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
  have hxdA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, s) := fun s hs a => by
    have h1 := ft14j_analyticAt_deriv_snd (hxA s hs a)
    refine h1.congr ?_
    have hev_all : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ b : Index,
        AnalyticAt ℂ (fun u : ℂ => x v.1 u b) v.2 := by
      rw [Filter.eventually_all]
      intro b
      exact (hxA s hs b).eventually_analyticAt.mono fun v hv =>
        AnalyticAt.comp (g := fun w : ℂ × ℂ => x w.1 w.2 b) (f := fun u : ℂ => (v.1, u)) hv
          (analyticAt_const.prod analyticAt_id)
    exact hev_all.mono fun v hv => by
      have hpi : HasDerivAt (x v.1) (fun b => deriv (fun u => x v.1 u b) v.2) v.2 :=
        ft14j_hasDerivAt_pi fun b => (hv b).differentiableAt.hasDerivAt
      exact (congrFun hpi.deriv a).symm
  have hxddA : ∀ a : Index,
      AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s => deriv (x v.1) s a) v.2)
      (f := fun ε : ℂ => (ε, t)) (ft14j_analyticAt_deriv_snd (hxdA t ht a))
      (analyticAt_id.prod analyticAt_const)
  have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2 a) (f := fun ε => (ε, t)) (hxA t ht a)
      (analyticAt_id.prod analyticAt_const)
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi hx_eps
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (f := fun ε => (ε, t))
      (hxdA t ht a) (analyticAt_id.prod analyticAt_const)
  have hAx_eps : ∀ a b : Index, AnalyticAt ℂ (fun ε => A ε (x ε t) a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b) (f := fun ε => (ε, x ε t))
      (hAA (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)
  have hAix_eps : ∀ a b : Index, AnalyticAt ℂ (fun ε => (A ε (x ε t))⁻¹ a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => (A p.1 p.2)⁻¹ a b) (f := fun ε => (ε, x ε t))
      (hAinvA (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)
  have hGpdx_eps : ∀ a : Index,
      AnalyticAt ℂ (fun ε => coordPartial a (fun u => G (ε, u)) (x ε t)) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (fun u => G (p.1, u)) p.2)
      (f := fun ε => (ε, x ε t)) (hGpdA (x 0 t) hx0_in a) (analyticAt_id.prod hxp_eps)
  -- Coordinate velocity equation at any `s ∈ ball 0 ρ₀`
  have hvel_s : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε s) c b * deriv (x ε) s b) =
      jetTrunc (N + 1) (fun ε => coordPartial c (fun u => G (ε, u)) (x ε s)) := by
    intro s hs c
    have hxs_in : x 0 s ∈ ball (0 : MPt) r_pt := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    have hray := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov
    have hv := hray.2.2.2.1 s (by rw [hCan.2.2.1]; exact hs) (Pi.single c 1)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hv
    have eL : (fun ε => metricPair (A ε (x ε s)) (deriv (x ε) s) (Pi.single c 1)) =
        fun ε => ∑ b : Index, A ε (x ε s) c b * deriv (x ε) s b := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp only [Pi.single_eq_same, hAsym ε (x ε s) b c, mul_comm, one_mul]
      · intro a _ hac; simp [Pi.single_eq_of_ne hac]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hxps : AnalyticAt ℂ (fun ε => x ε s) 0 := AnalyticAt.pi fun a =>
      AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2 a) (f := fun ε => (ε, s))
        (hxA s hs a) (analyticAt_id.prod analyticAt_const)
    have hGeps : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun u => G (ε, u)) (x ε s) :=
      ((continuousAt_id.prodMk hxps.continuousAt).eventually
        (hGA (x 0 s) hxs_in).eventually_analyticAt).mono fun ε hε =>
        hε.differentiableAt.comp (x ε s) ((differentiableAt_const ε).prodMk differentiableAt_id)
    have eR : (fun ε => fderiv ℂ (fun u => G (ε, u)) (x ε s) (Pi.single c 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => coordPartial c (fun u => G (ε, u)) (x ε s) :=
      hGeps.mono fun ε hε => (ft14o_coordPartial_eq_fderiv hε c).symm
    rw [← eL]
    exact hv.trans (ft14j_jetTrunc_congr (N + 1) eR)
  have hvel_inv : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (x ε) t a) =
      jetTrunc (N + 1) (fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c *
        coordPartial c (fun u => G (ε, u)) (x ε t)) := by
    intro a
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
        (hAdet (x 0 t) hx0_in)
    have h1 : (fun ε => deriv (x ε) t a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c *
          (∑ b : Index, A ε (x ε t) c b * deriv (x ε) t b) := by
      refine hdet_ev.mono fun ε hε => ?_
      calc deriv (x ε) t a
          = ∑ b : Index, (if a = b then (1 : ℂ) else 0) * deriv (x ε) t b := by simp
        _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) *
              deriv (x ε) t b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hm : (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) =
                  ((A ε (x ε t))⁻¹ * A ε (x ε t)) a b := rfl
              rw [hm, Matrix.nonsing_inv_mul (A ε (x ε t)) (isUnit_iff_ne_zero.2 hε),
                Matrix.one_apply]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [ft14j_jetTrunc_congr (N + 1) h1,
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun c _ =>
        (hAix_eps a c).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAx_eps c b).fun_mul (hxd_eps b)),
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun c _ => (hAix_eps a c).fun_mul (hGpdx_eps c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ft14j_jetTrunc_mul (N + 1) (hAix_eps a c)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxd_eps b)),
        ft14j_jetTrunc_mul (N + 1) (hAix_eps a c) (hGpdx_eps c), hvel_s t ht c]
  -- Eikonal function `Eik(ε, y)` and its `jetTrunc = 0` on `ball 0 r_pt`
  let Eik : ℂ × MPt → ℂ := fun p =>
    ∑ a : Index, ∑ b : Index, (A p.1 p.2)⁻¹ a b *
      coordPartial a (fun u => G (p.1, u)) p.2 * coordPartial b (fun u => G (p.1, u)) p.2
  have hEikA : AnalyticAt ℂ Eik (0, x 0 t) :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hAinvA (x 0 t) hx0_in a b).fun_mul (hGpdA (x 0 t) hx0_in a)).fun_mul
          (hGpdA (x 0 t) hx0_in b)
  have hEik0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Eik (ε, y)) = 0 := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => ?_
    have he := hGraph.2.2.2.2.2.2.2.2.1 i y hy ![z 2, z 4] hq_in
    have hGeps : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun u => G (ε, u)) y :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => y) 0)).eventually
        (hGA y hy).eventually_analyticAt).mono fun ε hε =>
        hε.differentiableAt.comp y ((differentiableAt_const ε).prodMk differentiableAt_id)
    have hcongr : (fun ε => Eik (ε, y)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ft14LightStageEik (fun p : MPt × K5Dir => ft4GraphLift C.graph ε i p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false, false)) ε y)⁻¹ y
          ![z 2, z 4] := by
      refine hGeps.mono fun ε hε => ?_
      dsimp only [Eik, A, ft14LightStageEik]
      rw [hCan.2.2.2.2.2.1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ft14o_coordPartial_eq_fderiv hε a, ft14o_coordPartial_eq_fderiv hε b]
      dsimp only [G]
      rw [hCan.2.2.2.1]
      ring
    exact (ft14j_jetTrunc_congr (N + 1) hcongr).trans he
  -- Part A: Null velocity
  have hNull : jetTrunc (N + 1)
      (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 := by
    have hEik_x : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) = 0 :=
      ft14j_jetTrunc_comp_zero (N + 1) Eik (fun ε => x ε t) hEikA hx_eps hEik0
    have hEik_eq : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) =
        jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) := by
      have h1 : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) =
          ∑ a : Index, jetTrunc (N + 1) (fun ε => deriv (x ε) t a) *
            jetTrunc (N + 1) (fun ε => coordPartial a (fun u => G (ε, u)) (x ε t)) := by
        have eEik : (fun ε => Eik (ε, x ε t)) =
            fun ε => ∑ a : Index,
              (∑ b : Index, (A ε (x ε t))⁻¹ a b * coordPartial b (fun u => G (ε, u)) (x ε t)) *
              coordPartial a (fun u => G (ε, u)) (x ε t) := funext fun ε => by
          dsimp only [Eik]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [eEik, ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAix_eps a b).fun_mul (hGpdx_eps b)).fun_mul (hGpdx_eps a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ft14j_jetTrunc_mul (N + 1)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b))
          (hGpdx_eps a), ← hvel_inv a]
      have h2 : jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
          ∑ a : Index, jetTrunc (N + 1) (fun ε => deriv (x ε) t a) *
            jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b) := by
        have eM : (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
            fun ε => ∑ a : Index, deriv (x ε) t a *
              ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b := funext fun ε => by
          simp [metricPair, dotProduct, Matrix.mulVec]
        rw [eM, ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ =>
          (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAx_eps a b).fun_mul (hxd_eps b))]
        exact Finset.sum_congr rfl fun a _ =>
          ft14j_jetTrunc_mul (N + 1) (hxd_eps a)
            (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps a b).fun_mul (hxd_eps b))
      rw [h1, h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hvel_s t ht a]
    exact hEik_eq.symm.trans hEik_x
  refine ⟨hNull, ?_⟩
  -- Part B: Differentiate `Eik` in `y^c` and evaluate at `x ε t`
  have hEik_pd : ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
        coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
      jetTrunc (N + 1) (fun ε => (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) := by
    intro c
    let Ec : ℂ × MPt → ℂ := fun p => fderiv ℂ Eik p ((0 : ℂ), Pi.single c 1)
    have hEcA : AnalyticAt ℂ Ec (0, x 0 t) := by
      let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single c (1 : ℂ) : MPt))
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ Eik) (ev.analyticAt (fderiv ℂ Eik (0, x 0 t)))
        hEikA.fderiv
    have hEc0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Ec (ε, y)) = 0 :=
      ft14j_jetTrunc_fderiv_zero (N + 1) Eik (x 0 t) hEikA hEik0 (Pi.single c 1)
    have hEc_x : jetTrunc (N + 1) (fun ε => Ec (ε, x ε t)) = 0 :=
      ft14j_jetTrunc_comp_zero (N + 1) Ec (fun ε => x ε t) hEcA hx_eps hEc0
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ u in 𝓝 (x ε t), (A ε u).det ≠ 0 := by
      have hdet_joint : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x 0 t), (A p.1 p.2).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => A p.1 p.2)
          (hAA (x 0 t) hx0_in)).continuousAt.eventually_ne (hAdet (x 0 t) hx0_in)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hdet_joint
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ((ε, x ε t) : ℂ × MPt) ∈ ball (0, x 0 t) δ :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hδ))
      exact hev.mono fun ε hε => by
        have hopen : IsOpen {u : MPt | ((ε, u) : ℂ × MPt) ∈ ball (0, x 0 t) δ} :=
          isOpen_ball.preimage (continuous_const.prodMk continuous_id)
        exact Filter.eventually_of_mem (hopen.mem_nhds hε) fun u hu => hball hu
    have hreg_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ Eik (ε, x ε t) ∧
        AnalyticAt ℂ (fun u => G (ε, u)) (x ε t) ∧
        (∀ p q, AnalyticAt ℂ (fun u => A ε u p q) (x ε t)) ∧
        (∀ p q, AnalyticAt ℂ (fun u => (A ε u)⁻¹ p q) (x ε t)) := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ Eik (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually hEikA.eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ G (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hGA (x 0 t) hx0_in).eventually_analyticAt
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => A u.1 u.2 p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAA (x 0 t) hx0_in p q).eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAinvA (x 0 t) hx0_in p q).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      refine ⟨h1ε,
        AnalyticAt.comp (g := G) (f := fun u : MPt => (ε, u)) h2ε (analyticAt_const.prod analyticAt_id),
        fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => A u.1 u.2 p q) (f := fun u : MPt => (ε, u))
          (h3ε p q) (analyticAt_const.prod analyticAt_id),
        fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (f := fun u : MPt => (ε, u))
          (h4ε p q) (analyticAt_const.prod analyticAt_id)⟩
    let W := fun ε a => ∑ b : Index, (A ε (x ε t))⁻¹ a b * coordPartial b (fun u => G (ε, u)) (x ε t)
    have hEc_ev : (fun ε => Ec (ε, x ε t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) +
          2 * ∑ a : Index, W ε a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
      filter_upwards [hdet_ev, hreg_ev] with ε hdetε hregε
      obtain ⟨hEε, hGε, hAε, hAiε⟩ := hregε
      have hcomp := hEε.differentiableAt.hasFDerivAt.comp (x ε t)
        ((hasFDerivAt_const (𝕜 := ℂ) ε (x ε t)).prodMk (hasFDerivAt_id (x ε t)))
      have hfd_eq : fderiv ℂ (fun u => Eik (ε, u)) (x ε t) = _ := hcomp.fderiv
      have hdiff_E : DifferentiableAt ℂ (fun u => Eik (ε, u)) (x ε t) := hcomp.differentiableAt
      have hEc_eq : Ec (ε, x ε t) = coordPartial c (fun u => Eik (ε, u)) (x ε t) := by
        rw [ft14o_coordPartial_eq_fderiv hdiff_E c, hfd_eq]
        rfl
      rw [hEc_eq]
      have hGpdε : ∀ a : Index, AnalyticAt ℂ (coordPartial a (fun u => G (ε, u))) (x ε t) :=
        fun a => ft14o_analyticAt_coordPartial hGε a
      have hprod_diff : ∀ a b : Index, DifferentiableAt ℂ
          (fun u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u) (x ε t) :=
        fun a b => (hAiε a b).differentiableAt.mul (hGpdε a).differentiableAt
      have hterm_diff : ∀ a b : Index, DifferentiableAt ℂ
          (fun u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) (x ε t) :=
        fun a b => (hprod_diff a b).mul (hGpdε b).differentiableAt
      have hsum_diff : ∀ a ∈ (Finset.univ : Finset Index), DifferentiableAt ℂ
          (fun u => ∑ b : Index, (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) (x ε t) :=
        fun a _ => DifferentiableAt.fun_sum fun b _ => hterm_diff a b
      dsimp only [Eik]
      rw [ft14o_coordPartial_sum Finset.univ
        (fun a u => ∑ b : Index, (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
          coordPartial b (fun v => G (ε, v)) u) c hsum_diff]
      have hinner : ∀ a : Index,
          coordPartial c (fun u => ∑ b : Index, (A ε u)⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) u * coordPartial b (fun v => G (ε, v)) u) (x ε t) =
          ∑ b : Index,
            (coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b *
              coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) := fun a => by
        rw [ft14o_coordPartial_sum Finset.univ
          (fun b u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u *
            coordPartial b (fun v => G (ε, v)) u) c fun b _ => hterm_diff a b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ft14o_coordPartial_mul c (hprod_diff a b) (hGpdε b).differentiableAt,
          ft14o_coordPartial_mul c (hAiε a b).differentiableAt (hGpdε a).differentiableAt]
        ring
      simp_rw [hinner, Finset.sum_add_distrib]
      have hterm1 : (∑ a : Index, ∑ b : Index,
            coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
              coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t)) =
          -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) := by
        have hmi : ∀ a b : Index, coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) =
            -∑ p : Index, ∑ q : Index, (A ε (x ε t))⁻¹ a p *
              metricFirst (A ε) (x ε t) c p q * (A ε (x ε t))⁻¹ q b := fun a b =>
          ft14o_coordPartial_matInv (A ε) (x ε t) c a b
            (fun r s => (hAε r s).differentiableAt) (fun r s => (hAiε r s).differentiableAt) hdetε
        simp_rw [hmi, neg_mul, Finset.sum_neg_distrib]
        congr 1
        dsimp only [W]
        calc ∑ a : Index, ∑ b : Index,
              (∑ p : Index, ∑ q : Index, (A ε (x ε t))⁻¹ a p *
                metricFirst (A ε) (x ε t) c p q * (A ε (x ε t))⁻¹ q b) *
                coordPartial a (fun v => G (ε, v)) (x ε t) *
                coordPartial b (fun v => G (ε, v)) (x ε t)
            = ∑ a : Index, ∑ b : Index, ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [hAinv_sym ε (x ε t) a p]; ring
          _ = ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                (∑ a : Index, (A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                (∑ b : Index, (A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      have hterm2 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) *
            coordPartial b (fun v => G (ε, v)) (x ε t)) =
          ∑ a : Index, W ε a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ft14o_coordPartial_comm hGε c a]; ring
      have hterm3 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) (x ε t) *
            coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) =
          ∑ b : Index, W ε b *
            coordPartial b (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAinv_sym ε (x ε t) a b, ft14o_coordPartial_comm hGε c b]
      rw [hterm1, hterm2, hterm3]
      ring
    have hWA : ∀ a : Index, AnalyticAt ℂ (fun ε => W ε a) 0 := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b)
    have hmfA : ∀ p q : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) c p q) 0 :=
      fun p q => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial c (fun v => A u.1 v p q) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in p q) c)
        (analyticAt_id.prod hxp_eps)
    have hG2A : ∀ a : Index, AnalyticAt ℂ
        (fun ε => coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) 0 :=
      fun a => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial a (fun v => coordPartial c (fun w => G (u.1, w)) v) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hGpdA (x 0 t) hx0_in c) a)
        (analyticAt_id.prod hxp_eps)
    rw [ft14j_jetTrunc_congr (N + 1) hEc_ev] at hEc_x
    have hS1A : AnalyticAt ℂ (fun ε => ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q)
    have hS2A : AnalyticAt ℂ (fun ε => ∑ a : Index, W ε a *
        coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun a _ => (hWA a).fun_mul (hG2A a)
    rw [ft14j_jetTrunc_add (N + 1) hS1A.fun_neg (analyticAt_const.fun_mul hS2A),
      ft14j_jetTrunc_neg (N + 1) hS1A,
      ft14j_jetTrunc_mul (N + 1) analyticAt_const hS2A, ft14j_jetTrunc_const] at hEc_x
    have hW_eq : ∀ a : Index, jetTrunc (N + 1) (fun ε => W ε a) =
        jetTrunc (N + 1) (fun ε => deriv (x ε) t a) := fun a => (hvel_inv a).symm
    have hS1_eq : jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) := by
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [ft14j_jetTrunc_mul (N + 1) ((hmfA p q).fun_mul (hWA p)) (hWA q),
          ft14j_jetTrunc_mul (N + 1) (hmfA p q) (hWA p),
          ft14j_jetTrunc_mul (N + 1) ((hmfA p q).fun_mul (hxd_eps p)) (hxd_eps q),
          ft14j_jetTrunc_mul (N + 1) (hmfA p q) (hxd_eps p), hW_eq p, hW_eq q]
    have hS2_eq : jetTrunc (N + 1) (fun ε => ∑ a : Index, W ε a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) := by
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ => (hWA a).fun_mul (hG2A a),
          ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ => (hxd_eps a).fun_mul (hG2A a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14j_jetTrunc_mul (N + 1) (hWA a) (hG2A a),
          ft14j_jetTrunc_mul (N + 1) (hxd_eps a) (hG2A a), hW_eq a]
    rw [hS1_eq, hS2_eq] at hEc_x
    have h2eq : algebraMap ℂ (JetAlgebra (N + 1)) 2 *
          jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) :=
      eq_of_sub_eq_zero (by linear_combination hEc_x)
    have hhalf := congrArg (fun u => algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) * u) h2eq
    have h12 : algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) *
        algebraMap ℂ (JetAlgebra (N + 1)) 2 = 1 := by
      rw [← map_mul]; norm_num
    rw [← mul_assoc, h12, one_mul] at hhalf
    rw [hhalf, ft14j_jetTrunc_mul (N + 1) analyticAt_const
      (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)),
      ft14j_jetTrunc_const]
  -- Part C: Differentiate velocity equation in `s` at `s = t` and combine with Part B
  have hlow_eq : ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
        ∑ a : Index, ∑ b : Index,
          lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b) = 0 := by
    intro c
    let FL : ℂ × ℂ → ℂ := fun v => ∑ b : Index, A v.1 (x v.1 v.2) c b * deriv (x v.1) v.2 b
    let FR : ℂ × ℂ → ℂ := fun v => coordPartial c (fun u => G (v.1, u)) (x v.1 v.2)
    have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) :=
      AnalyticAt.pi fun a => hxA t ht a
    have hFLA : AnalyticAt ℂ FL (0, t) :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 c b)
          (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hAA (x 0 t) hx0_in c b)
          (analyticAt_fst.prod hxp2)).fun_mul (hxdA t ht b)
    have hFRA : AnalyticAt ℂ FR (0, t) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c (fun u => G (p.1, u)) p.2)
        (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hGpdA (x 0 t) hx0_in c)
        (analyticAt_fst.prod hxp2)
    have hder := ft14j_jetTrunc_deriv_snd_congr (N + 1) hFLA hFRA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => hvel_s s hs c)
    have hEv_eps : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) ∧
        (∀ b, AnalyticAt ℂ (fun u => A ε u c b) (x ε t)) ∧
        AnalyticAt ℂ (x ε) t ∧
        (∀ b, AnalyticAt ℂ (fun s => deriv (x ε) s b) t) := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun p : ℂ × MPt =>
          coordPartial c (fun v => G (p.1, v)) p.2) (ε, x ε t) :=
        (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hGpdA (x 0 t) hx0_in c).eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b,
          AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 c b) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
          (hAA (x 0 t) hx0_in c b).eventually_analyticAt
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (ε, t) :=
        (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          hxp2.eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b,
          AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 b) (ε, t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hxdA t ht b).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      exact ⟨AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c (fun v => G (p.1, v)) p.2)
          (f := fun u : MPt => (ε, u)) h1ε (analyticAt_const.prod analyticAt_id),
        fun b => AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 c b)
          (f := fun u : MPt => (ε, u)) (h2ε b) (analyticAt_const.prod analyticAt_id),
        AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2) (f := fun s : ℂ => (ε, s)) h3ε
          (analyticAt_const.prod analyticAt_id),
        fun b => AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 b)
          (f := fun s : ℂ => (ε, s)) (h4ε b) (analyticAt_const.prod analyticAt_id)⟩
    have hL_ev : (fun ε => deriv (fun s => FL (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b := by
      refine hEv_eps.mono fun ε hε => ?_
      obtain ⟨_, hAε, hxε, hxdε⟩ := hε
      have hd_sum : HasDerivAt (fun s => FL (ε, s))
          (∑ b : Index, ((∑ a : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a) *
              deriv (x ε) t b +
            A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t)) t := by
        refine HasDerivAt.fun_sum fun b _ => ?_
        exact (ft14o_chain_deriv_ray (hAε b).differentiableAt hxε.differentiableAt).mul
          (hxdε b).differentiableAt.hasDerivAt
      change deriv (fun s => FL (ε, s)) t = _
      rw [hd_sum.deriv, Finset.sum_add_distrib, add_comm]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hR_ev : (fun ε => deriv (fun s => FR (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
      refine hEv_eps.mono fun ε hε => ?_
      obtain ⟨hGcε, _, hxε, _⟩ := hε
      have hd_r : deriv (fun s => FR (ε, s)) t =
          ∑ a : Index, coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) *
            deriv (x ε) t a :=
        (ft14o_chain_deriv_ray hGcε.differentiableAt hxε.differentiableAt).deriv
      change deriv (fun s => FR (ε, s)) t = _
      rw [hd_r]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [ft14j_jetTrunc_congr (N + 1) hL_ev, ft14j_jetTrunc_congr (N + 1) hR_ev, hEik_pd c] at hder
    have hmf_all : ∀ p q r : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r) 0 :=
      fun p q r => AnalyticAt.comp
        (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r) u.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in q r) p)
        (analyticAt_id.prod hxp_eps)
    have hLA : AnalyticAt ℂ (fun ε => ∑ b : Index, A ε (x ε t) c b *
        deriv (fun s => deriv (x ε) s b) t +
        ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
          deriv (x ε) t a * deriv (x ε) t b) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxddA b)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            ((hmf_all a c b).fun_mul (hxd_eps a)).fun_mul (hxd_eps b))
    have hRA : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          ((hmf_all c p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q))
    have hsub0 : jetTrunc (N + 1) (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) = 0 := by
      rw [ft14j_jetTrunc_sub (N + 1) hLA hRA, hder, sub_self]
    have hsym_eq : (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) =
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := funext fun ε => by
      have hswap : (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b *
            deriv (x ε) t a * deriv (x ε) t b) =
          (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b := by
        have h1 : ∀ a b : Index, metricFirst (A ε) (x ε t) a c b = metricFirst (A ε) (x ε t) a b c :=
          fun a b => by
            show coordPartial a (fun u => A ε u c b) (x ε t) = coordPartial a (fun u => A ε u b c) (x ε t)
            congr 1; funext u; exact hAsym ε u c b
        simp_rw [h1]
        have h2 : (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) b a c *
              deriv (x ε) t a * deriv (x ε) t b) =
            ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a b c *
              deriv (x ε) t a * deriv (x ε) t b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hex : (∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b) =
            (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a b c *
              deriv (x ε) t a * deriv (x ε) t b) +
            (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) b a c *
              deriv (x ε) t a * deriv (x ε) t b) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hex, h2]; ring
      rw [hswap]
      have hsub_s : (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            (metricFirst (A ε) (x ε t) a b c + metricFirst (A ε) (x ε t) b a c) *
              deriv (x ε) t a * deriv (x ε) t b -
          (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            metricFirst (A ε) (x ε t) c a b * deriv (x ε) t a * deriv (x ε) t b =
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold lowerConnection; ring
      linear_combination hsub_s
    rwa [hsym_eq] at hsub0
  -- Multiply `hlow_eq c` by `(A ε (x ε t))⁻¹ m c` and sum over `c`
  intro m
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
      (hAdet (x 0 t) hx0_in)
  have hmf_all : ∀ p q r : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r) 0 :=
    fun p q r => AnalyticAt.comp
      (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r) u.2)
      (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hAA (x 0 t) hx0_in q r) p)
      (analyticAt_id.prod hxp_eps)
  have hlowA : ∀ c : Index, AnalyticAt ℂ (fun ε =>
      ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
      ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
        deriv (x ε) t a * deriv (x ε) t b) 0 := fun c =>
    (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxddA b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          ((((hmf_all a b c).fun_add (hmf_all b a c)).fun_sub (hmf_all c a b)).div_const.fun_mul
            (hxd_eps a)).fun_mul (hxd_eps b))
  have hcongr : (fun ε => deriv (fun s => deriv (x ε) s m) t +
        ∑ a : Index, ∑ b : Index,
          connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) a b m *
            deriv (x ε) t a * deriv (x ε) t b) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ m c *
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b) := by
    refine hdet_ev.mono fun ε hε => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc deriv (fun s => deriv (x ε) s m) t
          = ∑ b : Index, (if m = b then (1 : ℂ) else 0) * deriv (fun s => deriv (x ε) s b) t := by
              simp
        _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) *
              deriv (fun s => deriv (x ε) s b) t := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hm : (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) =
                  ((A ε (x ε t))⁻¹ * A ε (x ε t)) m b := rfl
              rw [hm, Matrix.nonsing_inv_mul (A ε (x ε t)) (isUnit_iff_ne_zero.2 hε),
                Matrix.one_apply]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    · simp_rw [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [ft14j_jetTrunc_congr (N + 1) hcongr,
    ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun c _ => (hAix_eps m c).fun_mul (hlowA c)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [ft14j_jetTrunc_mul (N + 1) (hAix_eps m c) (hlowA c), hlow_eq c, mul_zero]



private theorem ft14o_ricci_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, y) := by
  have hraised : ∀ a p q m : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      raisedCurvature (g u.1) (ordinaryMetricInverse (g u.1)) u.2 a p q m) (0, y) :=
    fun a p q m => by
      have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet
      unfold raisedCurvature
      exact ((analyticAt_coordinatePartial (conn p q m) a).fun_sub
        (analyticAt_coordinatePartial (conn a q m) p)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((conn a n m).fun_mul (conn p q n)).fun_sub ((conn p n m).fun_mul (conn a q n)))
  unfold generationRicci WaveMetricGeometry.ricci curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a e).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg e m).fun_mul (hraised a b c m))


private theorem ft14o_trace_joint_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, y) := by
  unfold generationEinsteinTrace
  exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a b).fun_mul
        (ft14o_ricci_joint_analyticAt g y hg hdet a b)).div_const


private theorem ft14o_density_optical_ode_of_schouten_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    jetTrunc (N + 1) (fun ε =>
      deriv (deriv (sourceRayDensity R.lift ε i z)) t +
        ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t) = 0 := by
  let x := fun ε s => R.lift.rayPoint ε i z s
  let A := R.lift.auxMetric
  let g := R.lift.rawMetric
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt := (ft14_flat_ray_eq C d B R hGraph hCan hz ht).2
  have hd_an : ∀ y ∈ ball (0 : MPt) r_pt, AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, y) :=
    fun y hy => (hDen y hy).1
  have hd0 : ∀ y ∈ ball (0 : MPt) r_pt, d 0 y ≠ 0 := fun y hy => (hDen y hy).2.1
  have hg_an : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y) := fun y hy a b =>
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 y (by rw [hCan.1]; exact hy)).2 a b
  have hA_an : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, y) := fun y hy a b =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) a b
  have hAdet : (A 0 (x 0 t)).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 (x 0 t) (by rw [hCan.1]; exact hx0_in)).1
  have hg_eq_A : ∀ ε y, d ε y ≠ 0 → A ε y = (d ε y ^ 2) • g ε y := fun ε y hdε => by
    dsimp only [A, g]
    rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
    unfold ft5RawOfAux
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hdε), one_smul]
  have hgdet : (g 0 (x 0 t)).det ≠ 0 := by
    have h1 := hg_eq_A 0 (x 0 t) (hd0 (x 0 t) hx0_in)
    rw [h1, Matrix.det_smul] at hAdet
    exact right_ne_zero_of_mul hAdet
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, s) := fun s hs a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
  have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) := AnalyticAt.pi fun a => hxA t ht a
  have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2 a) (f := fun ε => (ε, t)) (hxA t ht a)
      (analyticAt_id.prod analyticAt_const)
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi hx_eps
  have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, t) := fun a => by
    have h1 := ft14j_analyticAt_deriv_snd (hxA t ht a)
    refine h1.congr ?_
    have hev_all : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, t), ∀ b : Index,
        AnalyticAt ℂ (fun u : ℂ => x v.1 u b) v.2 := by
      rw [Filter.eventually_all]; intro b
      exact (hxA t ht b).eventually_analyticAt.mono fun v hv =>
        AnalyticAt.comp (g := fun w : ℂ × ℂ => x w.1 w.2 b) (f := fun u : ℂ => (v.1, u)) hv
          (analyticAt_const.prod analyticAt_id)
    exact hev_all.mono fun v hv => by
      have hpi : HasDerivAt (x v.1) (fun b => deriv (fun u => x v.1 u b) v.2) v.2 :=
        ft14j_hasDerivAt_pi fun b => (hv b).differentiableAt.hasDerivAt
      exact (congrFun hpi.deriv a).symm
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (f := fun ε => (ε, t))
      (hxdA a) (analyticAt_id.prod analyticAt_const)
  have hxdd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 :=
    fun a => AnalyticAt.comp
      (g := fun v : ℂ × ℂ => deriv (fun s => deriv (x v.1) s a) v.2)
      (f := fun ε : ℂ => (ε, t)) (ft14j_analyticAt_deriv_snd (hxdA a))
      (analyticAt_id.prod analyticAt_const)
  have hσ_eps : AnalyticAt ℂ (fun ε => d ε (x ε t)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun ε => (ε, x ε t))
      (hd_an (x 0 t) hx0_in) (analyticAt_id.prod hxp_eps)
  have hdpd_eps : ∀ m : Index,
      AnalyticAt ℂ (fun ε => coordPartial m (d ε) (x ε t)) 0 := fun m =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial m (d p.1) p.2) (f := fun ε => (ε, x ε t))
      (analyticAt_coordinatePartial (hd_an (x 0 t) hx0_in) m) (analyticAt_id.prod hxp_eps)
  have hd2_eps : ∀ b c : Index,
      AnalyticAt ℂ (fun ε => coordPartial b (coordPartial c (d ε)) (x ε t)) 0 := fun b c =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial b (coordPartial c (d p.1)) p.2)
      (f := fun ε => (ε, x ε t))
      (analyticAt_coordinatePartial (analyticAt_coordinatePartial (hd_an (x 0 t) hx0_in) c) b)
      (analyticAt_id.prod hxp_eps)
  have hconnA_eps : ∀ b c m : Index,
      AnalyticAt ℂ (fun ε => connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m) 0 :=
    fun b c m => AnalyticAt.comp
      (g := fun p : ℂ × MPt => connection (A p.1) (ordinaryMetricInverse (A p.1)) p.2 b c m)
      (f := fun ε => (ε, x ε t))
      (GenericAnalyticGeodesic.analyticAt_connection_joint A (hA_an (x 0 t) hx0_in) hAdet b c m)
      (analyticAt_id.prod hxp_eps)
  -- Express `σ''(ε, t)` for `ε` near `0`
  have hσdd_ev : (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (∑ b : Index, ∑ c : Index, coordPartial b (coordPartial c (d ε)) (x ε t) *
          deriv (x ε) t b * deriv (x ε) t c) +
        ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × MPt => d v.1 v.2) (ε, x ε t) :=
      (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hd_an (x 0 t) hx0_in).eventually_analyticAt
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (ε, t) :=
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        hxp2.eventually_analyticAt
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ m, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 m) (ε, t) := by
      rw [Filter.eventually_all]; intro m
      exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        (hxdA m).eventually_analyticAt
    filter_upwards [h1, h2, h3] with ε h1ε h2ε h3ε
    have hd_at : AnalyticAt ℂ (d ε) (x ε t) :=
      AnalyticAt.comp (g := fun v : ℂ × MPt => d v.1 v.2) (f := fun u : MPt => (ε, u)) h1ε
        (analyticAt_const.prod analyticAt_id)
    have hx_at : AnalyticAt ℂ (x ε) t :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => x v.1 v.2) (f := fun s : ℂ => (ε, s)) h2ε
        (analyticAt_const.prod analyticAt_id)
    have hσ_eq : sourceRayDensity R.lift ε i z = fun s => d ε (x ε s) := by
      funext s; unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
    have hder1_ev : deriv (sourceRayDensity R.lift ε i z) =ᶠ[𝓝 t]
        fun s => ∑ c : Index, coordPartial c (d ε) (x ε s) * deriv (x ε) s c := by
      have hs_ev : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ (d ε) (x ε s) ∧ AnalyticAt ℂ (x ε) s :=
        (hx_at.continuousAt.eventually hd_at.eventually_analyticAt).and hx_at.eventually_analyticAt
      filter_upwards [hs_ev] with s hs
      obtain ⟨hds, hxs⟩ := hs
      rw [hσ_eq]
      exact (ft14o_chain_deriv_ray hds.differentiableAt hxs.differentiableAt).deriv
    rw [hder1_ev.deriv_eq]
    have hd2 : HasDerivAt (fun s => ∑ c : Index, coordPartial c (d ε) (x ε s) * deriv (x ε) s c)
        (∑ c : Index, ((∑ b : Index, coordPartial b (coordPartial c (d ε)) (x ε t) * deriv (x ε) t b) *
            deriv (x ε) t c +
          coordPartial c (d ε) (x ε t) * deriv (fun s => deriv (x ε) s c) t)) t := by
      refine HasDerivAt.fun_sum fun c _ => ?_
      have h3c : AnalyticAt ℂ (fun s => deriv (x ε) s c) t :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (x v.1) v.2 c) (f := fun s : ℂ => (ε, s))
          (h3ε c) (analyticAt_const.prod analyticAt_id)
      exact (ft14o_chain_deriv_ray (ft14o_analyticAt_coordPartial hd_at c).differentiableAt
        hx_at.differentiableAt).mul h3c.differentiableAt.hasDerivAt
    rw [hd2.deriv, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Combine with geodesic equation
  obtain ⟨hNull, hGeo⟩ := ft14o_eikonal_ray_null_geodesic C d B R hGraph hCan hz ht
  have hσdd_hess : jetTrunc (N + 1) (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) =
      jetTrunc (N + 1) (fun ε => ∑ b : Index, ∑ c : Index,
        (coordPartial b (coordPartial c (d ε)) (x ε t) -
          ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
            coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) := by
    rw [ft14j_jetTrunc_congr (N + 1) hσdd_ev]
    have hdiff_zero : jetTrunc (N + 1) (fun ε =>
        ((∑ b : Index, ∑ c : Index, coordPartial b (coordPartial c (d ε)) (x ε t) *
            deriv (x ε) t b * deriv (x ε) t c) +
          ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) -
        (∑ b : Index, ∑ c : Index,
          (coordPartial b (coordPartial c (d ε)) (x ε t) -
            ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c)) = 0 := by
      have heq : (fun ε =>
          ((∑ b : Index, ∑ c : Index, coordPartial b (coordPartial c (d ε)) (x ε t) *
              deriv (x ε) t b * deriv (x ε) t c) +
            ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) -
          (∑ b : Index, ∑ c : Index,
            (coordPartial b (coordPartial c (d ε)) (x ε t) -
              ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c)) =
          fun ε => ∑ m : Index, coordPartial m (d ε) (x ε t) *
            (deriv (fun s => deriv (x ε) s m) t +
              ∑ b : Index, ∑ c : Index,
                connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                  deriv (x ε) t b * deriv (x ε) t c) := funext fun ε => by
        have hswap : (∑ b : Index, ∑ c : Index,
            (∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) =
            ∑ m : Index, coordPartial m (d ε) (x ε t) *
              ∑ b : Index, ∑ c : Index,
                connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                  deriv (x ε) t b * deriv (x ε) t c := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        have hsub : (∑ b : Index, ∑ c : Index,
            (coordPartial b (coordPartial c (d ε)) (x ε t) -
              ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) =
            (∑ b : Index, ∑ c : Index, coordPartial b (coordPartial c (d ε)) (x ε t) *
              deriv (x ε) t b * deriv (x ε) t c) -
            (∑ b : Index, ∑ c : Index,
              (∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hsub, hswap]
        simp_rw [mul_add, Finset.sum_add_distrib]
        ring
      rw [heq, ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun m _ =>
        (hdpd_eps m).fun_mul ((hxdd_eps m).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            Finset.analyticAt_fun_sum Finset.univ fun c _ =>
              ((hconnA_eps b c m).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)))]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ft14j_jetTrunc_mul (N + 1) (hdpd_eps m) ((hxdd_eps m).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            Finset.analyticAt_fun_sum Finset.univ fun c _ =>
              ((hconnA_eps b c m).fun_mul (hxd_eps b)).fun_mul (hxd_eps c))),
        hGeo m, mul_zero]
    have hL_A : AnalyticAt ℂ (fun ε => (∑ b : Index, ∑ c : Index,
        coordPartial b (coordPartial c (d ε)) (x ε t) * deriv (x ε) t b * deriv (x ε) t c) +
        ∑ m : Index, coordPartial m (d ε) (x ε t) * deriv (fun s => deriv (x ε) s m) t) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((hd2_eps b c).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hdpd_eps m).fun_mul (hxdd_eps m))
    have hR_A : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
        (coordPartial b (coordPartial c (d ε)) (x ε t) -
          ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
            coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          (((hd2_eps b c).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
            (hconnA_eps b c m).fun_mul (hdpd_eps m))).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
    rw [ft14j_jetTrunc_sub (N + 1) hL_A hR_A] at hdiff_zero
    exact sub_eq_zero.1 hdiff_zero
  -- Joint analyticity of Ricci(g), trace(g), and Ricci(A)
  have hRic_g_joint : ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x 0 t) := fun b c =>
    ft14o_ricci_joint_analyticAt g (x 0 t) (hg_an (x 0 t) hx0_in) hgdet b c
  have hTr_g_joint :
      AnalyticAt ℂ (fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2) (0, x 0 t) :=
    ft14o_trace_joint_analyticAt g (x 0 t) (hg_an (x 0 t) hx0_in) hgdet
  have hRic_A_joint : ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (A p.1) p.2 b c) (0, x 0 t) := fun b c =>
    ft14o_ricci_joint_analyticAt A (x 0 t) (hA_an (x 0 t) hx0_in) hAdet b c
  -- Trace-free Schouten vanishing along `x ε t`
  have hP0_x : ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g ε) (x ε t) b c) = 0 := by
    intro b c
    let HP : ℂ × MPt → ℂ := fun p => generationTraceFreeSchouten (g p.1) p.2 b c
    have hHPA : AnalyticAt ℂ HP (0, x 0 t) := by
      unfold HP generationTraceFreeSchouten
      exact ((hRic_g_joint b c).fun_sub (hTr_g_joint.fun_mul (hg_an (x 0 t) hx0_in b c))).div_const
    have hHP0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => HP (ε, y)) = 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => hP0 y hy b c
    exact ft14j_jetTrunc_comp_zero (N + 1) HP (fun ε => x ε t) hHPA hx_eps hHP0
  -- Nullity of `x'(t)` for `g` (since `A = d^2 • g`)
  have hNull_g : jetTrunc (N + 1)
      (fun ε => metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 := by
    have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), d ε (x ε t) ≠ 0 :=
      hσ_eps.continuousAt.eventually_ne (hd0 (x 0 t) hx0_in)
    have hcongr : (fun ε => metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (d ε (x ε t) ^ 2)⁻¹ *
          metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) := by
      refine hd_ev.mono fun ε hε => ?_
      dsimp only
      rw [hg_eq_A ε (x ε t) hε]
      simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      linear_combination
        -(deriv (x ε) t a * g ε (x ε t) a b * deriv (x ε) t b) *
          inv_mul_cancel₀ (pow_ne_zero 2 hε)
    have hMA : AnalyticAt ℂ (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 := by
      have eM : (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
          fun ε => ∑ a : Index, deriv (x ε) t a * ∑ b : Index,
            A ε (x ε t) a b * deriv (x ε) t b := funext fun ε => by
        simp [metricPair, dotProduct, Matrix.mulVec]
      rw [eM]
      exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 a b) (f := fun ε => (ε, x ε t))
            (hA_an (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
    have hinv2A : AnalyticAt ℂ (fun ε => (d ε (x ε t) ^ 2)⁻¹) 0 :=
      (hσ_eps.pow 2).fun_inv (pow_ne_zero 2 (hd0 (x 0 t) hx0_in))
    rw [ft14j_jetTrunc_congr (N + 1) hcongr,
      ft14j_jetTrunc_mul (N + 1) hinv2A hMA,
      hNull, mul_zero]
  -- Pointwise conformal Ricci identity along `(ε, x ε t)`
  let S_conf_fn : ℂ → ℂ := fun ε =>
    (∑ a : Index, coordPartial a (ft14ConfFUp (g ε) (d ε) a) (x ε t)) +
      ∑ a : Index, ∑ n : Index,
        connection (g ε) (ordinaryMetricInverse (g ε)) (x ε t) a n a *
          ft14ConfFUp (g ε) (d ε) n (x ε t)
  have hSconfA : AnalyticAt ℂ S_conf_fn 0 := by
    have hfJ : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => ft14ConfF (d p.1) a p.2) (0, x 0 t) :=
      fun a => ((hd_an (x 0 t) hx0_in).fun_inv (hd0 (x 0 t) hx0_in)).fun_mul
        (analyticAt_coordinatePartial (hd_an (x 0 t) hx0_in) a)
    have hfuJ : ∀ m : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => ft14ConfFUp (g p.1) (d p.1) m p.2) (0, x 0 t) := fun m =>
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (GenericAnalyticGeodesic.analyticAt_inverse_component g (hg_an (x 0 t) hx0_in) hgdet m n).fun_mul
          (hfJ n)
    have h1 := Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial a (ft14ConfFUp (g p.1) (d p.1) a) p.2)
        (f := fun ε => (ε, x ε t)) (analyticAt_coordinatePartial (hfuJ a) a)
        (analyticAt_id.prod hxp_eps)
    have h2 := Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (AnalyticAt.comp (g := fun p : ℂ × MPt =>
            connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a n a)
          (f := fun ε => (ε, x ε t))
          (GenericAnalyticGeodesic.analyticAt_connection_joint g (hg_an (x 0 t) hx0_in) hgdet a n a)
          (analyticAt_id.prod hxp_eps)).fun_mul
          (AnalyticAt.comp (g := fun p : ℂ × MPt => ft14ConfFUp (g p.1) (d p.1) n p.2)
            (f := fun ε => (ε, x ε t)) (hfuJ n) (analyticAt_id.prod hxp_eps))
    exact h1.fun_add h2
  have hpot_ev : (fun ε => ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => -(∑ b : Index, ∑ c : Index,
          (coordPartial b (coordPartial c (d ε)) (x ε t) -
            ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) +
        (1 / 2 : ℂ) * d ε (x ε t) *
          ((∑ b : Index, ∑ c : Index, (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
              deriv (x ε) t b * deriv (x ε) t c) +
            (generationEinsteinTrace (g ε) (x ε t) - S_conf_fn ε) *
              metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) := by
    have hdet_g_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => g ε (x ε t))
        (fun a b => AnalyticAt.comp (g := fun p : ℂ × MPt => g p.1 p.2 a b)
          (f := fun ε => (ε, x ε t)) (hg_an (x 0 t) hx0_in a b)
          (analyticAt_id.prod hxp_eps))).continuousAt.eventually_ne hgdet
    have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (ε, x ε t) ∧
        d ε (x ε t) ≠ 0 :=
      ((continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hd_an (x 0 t) hx0_in).eventually_analyticAt).and
        (hσ_eps.continuousAt.eventually_ne (hd0 (x 0 t) hx0_in))
    have hg_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q : Index,
        AnalyticAt ℂ (fun u : ℂ × MPt => g u.1 u.2 p q) (ε, x ε t) := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
      exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (hg_an (x 0 t) hx0_in p q).eventually_analyticAt
    filter_upwards [hdet_g_ev, hd_ev, hg_ev] with ε hεdet hεd hεgA
    obtain ⟨hεdA, hεd0⟩ := hεd
    have hd_loc : AnalyticAt ℂ (d ε) (x ε t) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun u : MPt => (ε, u)) hεdA
        (analyticAt_const.prod analyticAt_id)
    have hg_loc : ∀ p q, AnalyticAt ℂ (fun u => g ε u p q) (x ε t) := fun p q =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => g u.1 u.2 p q) (f := fun u : MPt => (ε, u))
        (hεgA p q) (analyticAt_const.prod analyticAt_id)
    have hsym_loc : ∀ᶠ u in 𝓝 (x ε t), ∀ p q : Index, g ε u p q = g ε u q p :=
      Filter.Eventually.of_forall fun u p q => hCan.2.2.2.2.2.2.2.2.2.2.2.1 ε u p q
    have hA_eq_ev : A ε =ᶠ[𝓝 (x ε t)] fun u => (d ε u ^ 2) • g ε u :=
      (hd_loc.continuousAt.eventually_ne hεd0).mono fun u hu => hg_eq_A ε u hu
    have hconn_eq : ∀ b c m : Index,
        connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m =
        connection (fun u => (d ε u ^ 2) • g ε u)
          (ordinaryMetricInverse (fun u => (d ε u ^ 2) • g ε u)) (x ε t) b c m := fun b c m => by
      have hmf : ∀ p q r, metricFirst (A ε) (x ε t) p q r =
          metricFirst (fun u => (d ε u ^ 2) • g ε u) (x ε t) p q r := fun p q r =>
        ft14o_coordPartial_congr p (hA_eq_ev.mono fun u hu => congrFun (congrFun hu q) r)
      have hAx0 : A ε (x ε t) = (d ε (x ε t) ^ 2) • g ε (x ε t) := hA_eq_ev.self_of_nhds
      simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, ordinaryMetricInverse]
      rw [hAx0]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hmf b c n, hmf c b n, hmf n b c]
    have hrc : ∀ b c : Index,
        generationRicci (A ε) (x ε t) b c =
        generationRicci (g ε) (x ε t) b c -
        2 * (d ε (x ε t))⁻¹ *
          (coordPartial b (coordPartial c (d ε)) (x ε t) -
            ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) -
        S_conf_fn ε * g ε (x ε t) b c := fun b c => by
      have h1 := ft14o_conformal_ricci_diff (g ε) (d ε) (x ε t) hg_loc hd_loc hεd0 hεdet hsym_loc b c
      rw [ft14_ricci_congr_of_eventuallyEq hA_eq_ev b c]
      simp_rw [hconn_eq]
      linear_combination h1
    have hσ_eq : sourceRayDensity R.lift ε i z t = d ε (x ε t) := by
      unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
    rw [hσ_eq]
    unfold ft14LightStageOptPot
    change (1 / 2 : ℂ) * (∑ b : Index, ∑ c : Index,
      generationRicci (A ε) (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) * d ε (x ε t) = _
    simp_rw [hrc]
    have hm_sum : metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) =
        ∑ b : Index, ∑ c : Index, g ε (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c := by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hm_sum]
    have hsplit : ∀ b c : Index,
        (generationRicci (g ε) (x ε t) b c -
          2 * (d ε (x ε t))⁻¹ *
            (coordPartial b (coordPartial c (d ε)) (x ε t) -
              ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
                coordPartial m (d ε) (x ε t)) -
          S_conf_fn ε * g ε (x ε t) b c) * deriv (x ε) t b * deriv (x ε) t c =
        (-2 * (d ε (x ε t))⁻¹) *
          ((coordPartial b (coordPartial c (d ε)) (x ε t) -
            ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
              coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) +
        (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
          deriv (x ε) t b * deriv (x ε) t c +
        (generationEinsteinTrace (g ε) (x ε t) - S_conf_fn ε) *
          (g ε (x ε t) b c * deriv (x ε) t b * deriv (x ε) t c) := fun b c => by
      unfold generationTraceFreeSchouten
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd_cancel : (1 / 2 : ℂ) * (-2 * (d ε (x ε t))⁻¹) * d ε (x ε t) = -1 := by
      field_simp [hεd0]
    linear_combination
      (∑ b : Index, ∑ c : Index,
        (coordPartial b (coordPartial c (d ε)) (x ε t) -
          ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
            coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) * hd_cancel
  -- Analyticity and `jetTrunc (N + 1)`
  have hσdd_A : AnalyticAt ℂ (fun ε => deriv (deriv (sourceRayDensity R.lift ε i z)) t) 0 := by
    have hσ2 : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) := by
      have e : (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) =
          fun v => d v.1 (x v.1 v.2) := funext fun v => by unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [e]
      exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hd_an (x 0 t) hx0_in)
        (analyticAt_fst.prod hxp2)
    exact AnalyticAt.comp
      (g := fun v : ℂ × ℂ => deriv (deriv (sourceRayDensity R.lift v.1 i z)) v.2)
      (f := fun ε : ℂ => (ε, t)) (ft14j_analyticAt_deriv_snd (ft14j_analyticAt_deriv_snd hσ2))
      (analyticAt_id.prod analyticAt_const)
  have hpot_A : AnalyticAt ℂ
      (fun ε => ft14LightStageOptPot R.lift ε i z t * sourceRayDensity R.lift ε i z t) 0 := by
    have hσ1 : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z t) 0 := by
      have e : (fun ε => sourceRayDensity R.lift ε i z t) = fun ε => d ε (x ε t) :=
        funext fun ε => by unfold sourceRayDensity; rw [hCan.2.2.2.2.1]
      rw [e]; exact hσ_eps
    have hp : AnalyticAt ℂ (fun ε => ft14LightStageOptPot R.lift ε i z t) 0 := by
      unfold ft14LightStageOptPot
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (A p.1) p.2 b c)
            (f := fun ε => (ε, x ε t)) (hRic_A_joint b c)
            (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b)).fun_mul (hxd_eps c))
    exact hp.fun_mul hσ1
  have hHessA : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
      (coordPartial b (coordPartial c (d ε)) (x ε t) -
        ∑ m : Index, connection (A ε) (ordinaryMetricInverse (A ε)) (x ε t) b c m *
          coordPartial m (d ε) (x ε t)) * deriv (x ε) t b * deriv (x ε) t c) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (((hd2_eps b c).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hconnA_eps b c m).fun_mul (hdpd_eps m))).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
  have hP_eps : ∀ b c : Index,
      AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (g ε) (x ε t) b c) 0 := fun b c => by
    have hPJ : AnalyticAt ℂ (fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c)
        (0, x 0 t) := by
      unfold generationTraceFreeSchouten
      exact ((hRic_g_joint b c).fun_sub (hTr_g_joint.fun_mul (hg_an (x 0 t) hx0_in b c))).div_const
    exact AnalyticAt.comp (g := fun p : ℂ × MPt => generationTraceFreeSchouten (g p.1) p.2 b c)
      (f := fun ε => (ε, x ε t)) hPJ (analyticAt_id.prod hxp_eps)
  have hTr_eps : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g ε) (x ε t)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2)
      (f := fun ε => (ε, x ε t)) hTr_g_joint (analyticAt_id.prod hxp_eps)
  have hSchSumA : AnalyticAt ℂ (fun ε => ∑ b : Index, ∑ c : Index,
      (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
        deriv (x ε) t b * deriv (x ε) t c) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        ((analyticAt_const.fun_mul (hP_eps b c)).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)
  have hMgA : AnalyticAt ℂ (fun ε => metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 := by
    have eM : (fun ε => metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
        fun ε => ∑ a : Index, deriv (x ε) t a * ∑ b : Index,
          g ε (x ε t) a b * deriv (x ε) t b := funext fun ε => by
      simp [metricPair, dotProduct, Matrix.mulVec]
    rw [eM]
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (AnalyticAt.comp (g := fun p : ℂ × MPt => g p.1 p.2 a b) (f := fun ε => (ε, x ε t))
          (hg_an (x 0 t) hx0_in a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
  have hRestA : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * d ε (x ε t) *
      ((∑ b : Index, ∑ c : Index, (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
          deriv (x ε) t b * deriv (x ε) t c) +
        (generationEinsteinTrace (g ε) (x ε t) - S_conf_fn ε) *
          metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t))) 0 :=
    (analyticAt_const.fun_mul hσ_eps).fun_mul
      (hSchSumA.fun_add ((hTr_eps.fun_sub hSconfA).fun_mul hMgA))
  have hRest0 : jetTrunc (N + 1) (fun ε => (1 / 2 : ℂ) * d ε (x ε t) *
      ((∑ b : Index, ∑ c : Index, (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
          deriv (x ε) t b * deriv (x ε) t c) +
        (generationEinsteinTrace (g ε) (x ε t) - S_conf_fn ε) *
          metricPair (g ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t))) = 0 := by
    rw [ft14j_jetTrunc_mul (N + 1) (analyticAt_const.fun_mul hσ_eps)
      (hSchSumA.fun_add ((hTr_eps.fun_sub hSconfA).fun_mul hMgA)),
      ft14j_jetTrunc_add (N + 1) hSchSumA ((hTr_eps.fun_sub hSconfA).fun_mul hMgA),
      ft14j_jetTrunc_mul (N + 1) (hTr_eps.fun_sub hSconfA) hMgA,
      hNull_g, mul_zero, add_zero,
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun b _ =>
        Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          ((analyticAt_const.fun_mul (hP_eps b c)).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)]
    have hE0 : (∑ b : Index, jetTrunc (N + 1) (fun ε => ∑ c : Index,
        (2 * generationTraceFreeSchouten (g ε) (x ε t) b c) *
          deriv (x ε) t b * deriv (x ε) t c)) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun c _ =>
          ((analyticAt_const.fun_mul (hP_eps b c)).fun_mul (hxd_eps b)).fun_mul (hxd_eps c)]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ft14j_jetTrunc_mul (N + 1)
          ((analyticAt_const.fun_mul (hP_eps b c)).fun_mul (hxd_eps b)) (hxd_eps c),
          ft14j_jetTrunc_mul (N + 1) (analyticAt_const.fun_mul (hP_eps b c)) (hxd_eps b),
          ft14j_jetTrunc_mul (N + 1) analyticAt_const (hP_eps b c),
          hP0_x b c, mul_zero, zero_mul, zero_mul]
    rw [hE0, mul_zero]
  rw [ft14j_jetTrunc_add (N + 1) hσdd_A hpot_A, hσdd_hess,
    ft14j_jetTrunc_congr (N + 1) hpot_ev,
    ft14j_jetTrunc_add (N + 1) hHessA.fun_neg hRestA,
    ft14j_jetTrunc_neg (N + 1) hHessA, hRest0, add_zero, add_neg_cancel]


private theorem ft14_fundamental_evolution_of_schouten_zero [OptODEHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) :
    ∀ t ∈ ball (0 : ℂ) ρ₀,
      AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, t) ∧
      sourceRayDensity R.lift 0 i z t ≠ 0 ∧
      jetTrunc (N + 1) (fun ε => (R.lift.fundamental ε i t z).det) = 1 ∧
      (∀ q : Fin 2, jetTrunc (N + 1) (fun ε => ((R.lift.fundamental ε i t z).mulVec
          (finiteSourceState R.lift ε i z)) q) =
        jetTrunc (N + 1) (fun ε => opticalCauchyJet (sourceRayDensity R.lift ε i z) t q)) ∧
      jetTrunc (N + 1) (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =
        jetTrunc (N + 1) (fun ε => (sourceRayDensity R.lift ε i z t)⁻¹ ^ 2) := by
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hz_eval : z ∈ readoutRayEvalBase C i := Or.inl hz
  let σ := fun ε s => sourceRayDensity R.lift ε i z s
  let F := fun ε s => R.lift.fundamental ε i s z
  let κ := fun ε s => ft14LightStageOptPot R.lift ε i z s
  have hσA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun v : ℂ × ℂ => σ v.1 v.2) (0, s) := by
    intro s hs
    have hxs := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    have hxA : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, s) :=
      AnalyticAt.pi fun a =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
    have e : (fun v : ℂ × ℂ => σ v.1 v.2) = fun v => d v.1 (R.lift.rayPoint v.1 i z v.2) :=
      funext fun v => by unfold σ sourceRayDensity; rw [hCan.2.2.2.2.1]
    rw [e]
    exact AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2)
      (f := fun v : ℂ × ℂ => (v.1, R.lift.rayPoint v.1 i z v.2))
      (hDen (R.lift.rayPoint 0 i z s) hxs).1 (analyticAt_fst.prod hxA)
  have hσ0_ne : ∀ s ∈ ball (0 : ℂ) ρ₀, σ 0 s ≠ 0 := fun s hs => by
    have hxs := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    unfold σ sourceRayDensity
    rw [hCan.2.2.2.2.1]
    exact (hDen (R.lift.rayPoint 0 i z s) hxs).2.1
  have hFA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ q r : Fin 2,
      AnalyticAt ℂ (fun v : ℂ × ℂ => F v.1 v.2 q r) (0, s) := fun s hs q r =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).2.2.1 q r
  have hFode_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (κ ε) (F ε) :=
    hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
  -- Wronskian: `(F ε s).det = 1` for `ε` near `0` and all `s ∈ ball 0 ρ₀`
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ s ∈ ball (0 : ℂ) ρ₀, (F ε s).det = 1 := by
    refine hFode_ev.mono fun ε hFε s hs => ?_
    obtain ⟨-, -, hinit, hode⟩ := hFε
    have hconst := ft14j_const_on_ball hρ₀ (f := fun u => (F ε u).det)
      (fun u hu => by
        have hd : HasDerivAt (fun w => F ε w 0 0 * F ε w 1 1 - F ε w 0 1 * F ε w 1 0) _ u :=
          ((hode u hu 0).1.mul (hode u hu 1).2).sub ((hode u hu 1).1.mul (hode u hu 0).2)
        have e : (fun w => (F ε w).det) = fun w => F ε w 0 0 * F ε w 1 1 - F ε w 0 1 * F ε w 1 0 :=
          funext fun w => Matrix.det_fin_two (F ε w)
        rw [e]; exact hd.differentiableAt)
      (fun u hu => by
        have hd : HasDerivAt (fun w => F ε w 0 0 * F ε w 1 1 - F ε w 0 1 * F ε w 1 0)
            (F ε u 1 0 * F ε u 1 1 + F ε u 0 0 * (-(κ ε u * F ε u 0 1)) -
              (F ε u 1 1 * F ε u 1 0 + F ε u 0 1 * (-(κ ε u * F ε u 0 0)))) u :=
          ((hode u hu 0).1.mul (hode u hu 1).2).sub ((hode u hu 1).1.mul (hode u hu 0).2)
        have e : (fun w => (F ε w).det) = fun w => F ε w 0 0 * F ε w 1 1 - F ε w 0 1 * F ε w 1 0 :=
          funext fun w => Matrix.det_fin_two (F ε w)
        rw [e, hd.deriv]; ring) s hs
    have hinit' : F ε 0 = 1 := hinit
    rw [hconst, hinit', Matrix.det_one]
  -- Clause 14: strong induction on `m ≤ N + 1` using `κ(0, s) = 0`
  let w : ℂ × ℂ → ℂ := fun v =>
    σ v.1 v.2 - (F v.1 v.2 0 0 * σ v.1 0 + F v.1 v.2 0 1 * deriv (σ v.1) 0)
  let dw : ℂ × ℂ → ℂ := fun v =>
    deriv (σ v.1) v.2 - (F v.1 v.2 1 0 * σ v.1 0 + F v.1 v.2 1 1 * deriv (σ v.1) 0)
  have hσ0A : AnalyticAt ℂ (fun ε => σ ε 0) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => σ v.1 v.2) (f := fun ε : ℂ => (ε, (0 : ℂ)))
      (hσA 0 (mem_ball_self hρ₀)) (analyticAt_id.prod analyticAt_const)
  have hσ0'A : AnalyticAt ℂ (fun ε => deriv (σ ε) 0) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (σ v.1) v.2) (f := fun ε : ℂ => (ε, (0 : ℂ)))
      (ft14j_analyticAt_deriv_snd (hσA 0 (mem_ball_self hρ₀))) (analyticAt_id.prod analyticAt_const)
  have hwA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ w (0, s) := fun s hs =>
    (hσA s hs).fun_sub
      (((hFA s hs 0 0).fun_mul (AnalyticAt.comp (g := fun ε => σ ε 0) (f := Prod.fst) hσ0A analyticAt_fst)).fun_add
        ((hFA s hs 0 1).fun_mul (AnalyticAt.comp (g := fun ε => deriv (σ ε) 0) (f := Prod.fst) hσ0'A analyticAt_fst)))
  have hdwA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ dw (0, s) := fun s hs =>
    (ft14j_analyticAt_deriv_snd (hσA s hs)).fun_sub
      (((hFA s hs 1 0).fun_mul (AnalyticAt.comp (g := fun ε => σ ε 0) (f := Prod.fst) hσ0A analyticAt_fst)).fun_add
        ((hFA s hs 1 1).fun_mul (AnalyticAt.comp (g := fun ε => deriv (σ ε) 0) (f := Prod.fst) hσ0'A analyticAt_fst)))
  have hw0_ev : (fun ε => w (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hFode_ev.mono fun ε hFε => by
      obtain ⟨-, -, hinit, -⟩ := hFε
      have hinit' : F ε 0 = 1 := hinit
      dsimp only [w]
      rw [hinit']
      simp
  have hdw0_ev : (fun ε => dw (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hFode_ev.mono fun ε hFε => by
      obtain ⟨-, -, hinit, -⟩ := hFε
      have hinit' : F ε 0 = 1 := hinit
      dsimp only [dw]
      rw [hinit']
      simp
  have hderiv_w : ∀ s ∈ ball (0 : ℂ) ρ₀,
      (fun ε => deriv (fun u => w (ε, u)) s) =ᶠ[𝓝 (0 : ℂ)] fun ε => dw (ε, s) := by
    intro s hs
    have hσs : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (σ ε) s :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hσA s hs).eventually_analyticAt).mono fun ε hε =>
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => σ v.1 v.2) (f := fun u : ℂ => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
    filter_upwards [hFode_ev, hσs] with ε hFε hσε
    obtain ⟨-, -, -, hode⟩ := hFε
    have hlin : HasDerivAt (fun u => F ε u 0 0 * σ ε 0 + F ε u 0 1 * deriv (σ ε) 0)
        (F ε s 1 0 * σ ε 0 + F ε s 1 1 * deriv (σ ε) 0) s :=
      ((hode s hs 0).1.mul_const (σ ε 0)).add ((hode s hs 1).1.mul_const (deriv (σ ε) 0))
    have hd : HasDerivAt (fun u => w (ε, u)) (dw (ε, s)) s :=
      hσε.hasDerivAt.sub hlin
    exact hd.deriv
  have hκ0 : ∀ s ∈ ball (0 : ℂ) ρ₀, κ 0 s = 0 := by
    intro s hs
    have hxs := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    have haux_ev : R.lift.auxMetric 0 =ᶠ[𝓝 (R.lift.rayPoint 0 i z s)] fun _ => FixedTangent.metric :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hxs) fun y hy =>
        ft14_auxMetric_zero_eq_flat C d B R hGraph hCan hy
    unfold κ ft14LightStageOptPot
    have hsum0 : ∑ a : Index, ∑ b : Index,
        generationRicci (R.lift.auxMetric 0) (R.lift.rayPoint 0 i z s) a b *
          deriv (R.lift.rayPoint 0 i z) s a * deriv (R.lift.rayPoint 0 i z) s b = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [ft14_ricci_congr_of_eventuallyEq haux_ev a b, ft14_ricci_flat_zero]; ring
    rw [hsum0, mul_zero]
  have hκA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun ε => κ ε s) 0 := by
    intro s hs
    have hxs := (ft14_flat_ray_eq C d B R hGraph hCan hz hs).2
    have hA_an : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b)
        (0, R.lift.rayPoint 0 i z s) := fun a b =>
      hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxs) a b
    have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z s)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxs)).1
    have hRicJ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt =>
        generationRicci (R.lift.auxMetric p.1) p.2 a b) (0, R.lift.rayPoint 0 i z s) := fun a b =>
      ft14o_ricci_joint_analyticAt R.lift.auxMetric (R.lift.rayPoint 0 i z s) hA_an hAdet a b
    have hxA_s : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) :=
      fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z hz_eval s (by rw [hCan.2.2.1]; exact hs)).1 a
    have hxp_s : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s) 0 :=
      AnalyticAt.pi fun a => AnalyticAt.comp
        (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (f := fun ε : ℂ => (ε, s))
        (hxA_s a) (analyticAt_id.prod analyticAt_const)
    have hxd_s : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) s a) 0 := fun a => by
      have h1 : AnalyticAt ℂ (fun ε => deriv (fun u => R.lift.rayPoint ε i z u a) s) 0 :=
        AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun u => R.lift.rayPoint v.1 i z u a) v.2)
          (f := fun ε : ℂ => (ε, s)) (ft14j_analyticAt_deriv_snd (hxA_s a))
          (analyticAt_id.prod analyticAt_const)
      refine h1.congr ?_
      have hev_all : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Index,
          AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u b) s := by
        rw [Filter.eventually_all]; intro b
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          (hxA_s b).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b)
            (f := fun u : ℂ => (ε, u)) hε (analyticAt_const.prod analyticAt_id)
      exact hev_all.mono fun ε hε => by
        have hpi : HasDerivAt (R.lift.rayPoint ε i z)
            (fun b => deriv (fun u => R.lift.rayPoint ε i z u b) s) s :=
          ft14j_hasDerivAt_pi fun b => (hε b).differentiableAt.hasDerivAt
        exact (congrFun hpi.deriv a).symm
    unfold κ ft14LightStageOptPot
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (R.lift.auxMetric p.1) p.2 a b)
          (f := fun ε => (ε, R.lift.rayPoint ε i z s)) (hRicJ a b)
          (analyticAt_id.prod hxp_s)).fun_mul (hxd_s a)).fun_mul (hxd_s b))
  have hode_w : ∀ s ∈ ball (0 : ℂ) ρ₀,
      jetTrunc (N + 1) (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) = 0 := by
    intro s hs
    have hσds : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (deriv (σ ε)) s :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (ft14j_analyticAt_deriv_snd (hσA s hs)).eventually_analyticAt).mono fun ε hε =>
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (σ v.1) v.2) (f := fun u : ℂ => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hev : (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (deriv (σ ε)) s + κ ε s * σ ε s := by
      filter_upwards [hFode_ev, hσds] with ε hFε hσε
      obtain ⟨-, -, -, hode⟩ := hFε
      have hlin : HasDerivAt (fun u => F ε u 1 0 * σ ε 0 + F ε u 1 1 * deriv (σ ε) 0)
          (-(κ ε s * F ε s 0 0) * σ ε 0 + -(κ ε s * F ε s 0 1) * deriv (σ ε) 0) s :=
        ((hode s hs 0).2.mul_const (σ ε 0)).add ((hode s hs 1).2.mul_const (deriv (σ ε) 0))
      have hd : HasDerivAt (fun u => dw (ε, u))
          (deriv (deriv (σ ε)) s - (-(κ ε s * F ε s 0 0) * σ ε 0 +
            -(κ ε s * F ε s 0 1) * deriv (σ ε) 0)) s :=
        hσε.hasDerivAt.sub hlin
      rw [hd.deriv]
      dsimp only [w]
      ring
    rw [ft14j_jetTrunc_congr (N + 1) hev]
    exact ft14o_density_optical_ode_of_schouten_zero C d B R hGraph hDen hCan hP0 hz hs
  have hwdw_zero : ∀ m : ℕ, m ≤ N + 1 → ∀ s ∈ ball (0 : ℂ) ρ₀,
      jetTrunc m (fun ε => w (ε, s)) = 0 ∧ jetTrunc m (fun ε => dw (ε, s)) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hdw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc 0 (fun ε => dw (ε, s)) = 0 := by
        refine ft14j_jetTrunc_zero_of_deriv_zero 0 hρ₀ hdwA
          ((ft14j_jetTrunc_congr 0 hdw0_ev).trans (ft14j_jetTrunc_zero 0)) fun s hs => ?_
        have hode0 : jetTrunc 0 (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) = 0 := by
          have h1 := (ft14j_jetTrunc_eq_zero_iff (N + 1) _).1 (hode_w s hs) 0 (Nat.zero_le _)
          rw [ft14j_jetTrunc_eq_zero_iff]
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          exact h1
        have hder_A : AnalyticAt ℂ (fun ε => deriv (fun u => dw (ε, u)) s) 0 :=
          AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun u => dw (v.1, u)) v.2)
            (f := fun ε : ℂ => (ε, s)) (ft14j_analyticAt_deriv_snd (hdwA s hs))
            (analyticAt_id.prod analyticAt_const)
        have hw_sA : AnalyticAt ℂ (fun ε => w (ε, s)) 0 :=
          AnalyticAt.comp (g := w) (f := fun ε : ℂ => (ε, s)) (hwA s hs)
            (analyticAt_id.prod analyticAt_const)
        rw [ft14j_jetTrunc_add 0 hder_A ((hκA s hs).fun_mul hw_sA)] at hode0
        have hκw0 : jetTrunc 0 (fun ε => κ ε s * w (ε, s)) = 0 := by
          rw [ft14j_jetTrunc_eq_zero_iff]
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp [ampTaylorCoeff, hκ0 s hs]
        rwa [hκw0, add_zero] at hode0
      have hw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc 0 (fun ε => w (ε, s)) = 0 :=
        ft14j_jetTrunc_zero_of_deriv_zero 0 hρ₀ hwA
          ((ft14j_jetTrunc_congr 0 hw0_ev).trans (ft14j_jetTrunc_zero 0)) fun s hs =>
          (ft14j_jetTrunc_congr 0 (hderiv_w s hs)).trans (hdw_z s hs)
      exact fun s hs => ⟨hw_z s hs, hdw_z s hs⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hdw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc (m + 1) (fun ε => dw (ε, s)) = 0 := by
        refine ft14j_jetTrunc_zero_of_deriv_zero (m + 1) hρ₀ hdwA
          ((ft14j_jetTrunc_congr (m + 1) hdw0_ev).trans (ft14j_jetTrunc_zero (m + 1))) fun s hs => ?_
        have hode_m : jetTrunc (m + 1) (fun ε => deriv (fun u => dw (ε, u)) s + κ ε s * w (ε, s)) = 0 := by
          rw [ft14j_jetTrunc_eq_zero_iff]
          exact fun k hk => (ft14j_jetTrunc_eq_zero_iff (N + 1) _).1 (hode_w s hs) k (by omega)
        have hder_A : AnalyticAt ℂ (fun ε => deriv (fun u => dw (ε, u)) s) 0 :=
          AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun u => dw (v.1, u)) v.2)
            (f := fun ε : ℂ => (ε, s)) (ft14j_analyticAt_deriv_snd (hdwA s hs))
            (analyticAt_id.prod analyticAt_const)
        have hw_sA : AnalyticAt ℂ (fun ε => w (ε, s)) 0 :=
          AnalyticAt.comp (g := w) (f := fun ε : ℂ => (ε, s)) (hwA s hs)
            (analyticAt_id.prod analyticAt_const)
        rw [ft14j_jetTrunc_add (m + 1) hder_A ((hκA s hs).fun_mul hw_sA)] at hode_m
        have hκw0 : jetTrunc (m + 1) (fun ε => κ ε s * w (ε, s)) = 0 :=
          ft14j_jetTrunc_mul_zero_of_res_zero_and_prev_zero m (hκA s hs) hw_sA (hκ0 s hs)
            (hprev s hs).1
        rwa [hκw0, add_zero] at hode_m
      have hw_z : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc (m + 1) (fun ε => w (ε, s)) = 0 :=
        ft14j_jetTrunc_zero_of_deriv_zero (m + 1) hρ₀ hwA
          ((ft14j_jetTrunc_congr (m + 1) hw0_ev).trans (ft14j_jetTrunc_zero (m + 1))) fun s hs =>
          (ft14j_jetTrunc_congr (m + 1) (hderiv_w s hs)).trans (hdw_z s hs)
      exact fun s hs => ⟨hw_z s hs, hdw_z s hs⟩
  -- Assemble all 5 properties at `t ∈ ball 0 ρ₀`
  intro t ht
  have hdet_t : jetTrunc (N + 1) (fun ε => (F ε t).det) = 1 :=
    (ft14j_jetTrunc_congr (N + 1) (hdet_ev.mono fun ε hε => hε t ht)).trans
      (ft14j_jetTrunc_one (N + 1))
  have hσ_tA : AnalyticAt ℂ (fun ε => σ ε t) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => σ v.1 v.2) (f := fun ε : ℂ => (ε, t)) (hσA t ht)
      (analyticAt_id.prod analyticAt_const)
  have hσ'_tA : AnalyticAt ℂ (fun ε => deriv (σ ε) t) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (σ v.1) v.2) (f := fun ε : ℂ => (ε, t))
      (ft14j_analyticAt_deriv_snd (hσA t ht)) (analyticAt_id.prod analyticAt_const)
  have hF_tA : ∀ q r : Fin 2, AnalyticAt ℂ (fun ε => F ε t q r) 0 := fun q r =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => F v.1 v.2 q r) (f := fun ε : ℂ => (ε, t))
      (hFA t ht q r) (analyticAt_id.prod analyticAt_const)
  have h14 : ∀ q : Fin 2, jetTrunc (N + 1) (fun ε => ((F ε t).mulVec
        (finiteSourceState R.lift ε i z)) q) =
      jetTrunc (N + 1) (fun ε => opticalCauchyJet (σ ε) t q) := by
    intro q
    obtain ⟨hwz, hdwz⟩ := hwdw_zero (N + 1) le_rfl t ht
    fin_cases q
    · have h1 := sub_eq_zero.1 ((ft14j_jetTrunc_sub (N + 1) hσ_tA
        (((hF_tA 0 0).fun_mul hσ0A).fun_add ((hF_tA 0 1).fun_mul hσ0'A))).symm.trans hwz)
      have e : (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 0) =
          fun ε => F ε t 0 0 * σ ε 0 + F ε t 0 1 * deriv (σ ε) 0 := funext fun ε => by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
          σ, sourceRayDensity, Function.comp_def]
      change jetTrunc (N + 1) (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 0) =
        jetTrunc (N + 1) (fun ε => σ ε t)
      rw [e]
      exact h1.symm
    · have h1 := sub_eq_zero.1 ((ft14j_jetTrunc_sub (N + 1) hσ'_tA
        (((hF_tA 1 0).fun_mul hσ0A).fun_add ((hF_tA 1 1).fun_mul hσ0'A))).symm.trans hdwz)
      have e : (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 1) =
          fun ε => F ε t 1 0 * σ ε 0 + F ε t 1 1 * deriv (σ ε) 0 := funext fun ε => by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
          σ, sourceRayDensity, Function.comp_def]
      change jetTrunc (N + 1) (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 1) =
        jetTrunc (N + 1) (fun ε => deriv (σ ε) t)
      rw [e]
      exact h1.symm
  -- Clause 15: `deriv α t ≡ (σ t)⁻¹ ^ 2`
  have h15 : jetTrunc (N + 1) (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =
      jetTrunc (N + 1) (fun ε => (σ ε t)⁻¹ ^ 2) := by
    have hσs : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (σ ε) t ∧ σ ε 0 ≠ 0 ∧ σ ε t ≠ 0 :=
      (((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hσA t ht).eventually_analyticAt).mono fun ε hε =>
        (AnalyticAt.comp (g := fun v : ℂ × ℂ => σ v.1 v.2) (f := fun u : ℂ => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)).differentiableAt).and
        ((hσ0A.continuousAt.eventually_ne (hσ0_ne 0 (mem_ball_self hρ₀))).and
          (hσ_tA.continuousAt.eventually_ne (hσ0_ne t ht)))
    have hd_ev : (fun ε => deriv (sourceReadoutAffineOffset R ε i z) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (F ε t 1 1 * σ ε t - F ε t 0 1 * deriv (σ ε) t) /
          (σ ε 0 * (σ ε t) ^ 2) := by
      filter_upwards [hFode_ev, hσs] with ε hFε hσe
      obtain ⟨-, -, -, hode⟩ := hFε
      obtain ⟨hσd, h0ne, htne⟩ := hσe
      have hd_num := (hode t ht 1).1
      have hd_den : HasDerivAt (fun s => σ ε 0 * σ ε s) (σ ε 0 * deriv (σ ε) t) t :=
        hσd.hasDerivAt.const_mul (σ ε 0)
      have hd_div : HasDerivAt (fun s => F ε s 0 1 / (σ ε 0 * σ ε s))
          ((F ε t 1 1 * (σ ε 0 * σ ε t) - F ε t 0 1 * (σ ε 0 * deriv (σ ε) t)) /
            (σ ε 0 * σ ε t) ^ 2) t :=
        hd_num.div hd_den (mul_ne_zero h0ne htne)
      have eα : sourceReadoutAffineOffset R ε i z = fun s => F ε s 0 1 / (σ ε 0 * σ ε s) := rfl
      rw [eα, hd_div.deriv]
      field_simp [h0ne, htne]
    have hnum_A : AnalyticAt ℂ (fun ε => F ε t 1 1 * σ ε t - F ε t 0 1 * deriv (σ ε) t) 0 :=
      ((hF_tA 1 1).fun_mul hσ_tA).fun_sub ((hF_tA 0 1).fun_mul hσ'_tA)
    have hden_A : AnalyticAt ℂ (fun ε => σ ε 0 * (σ ε t) ^ 2) 0 :=
      hσ0A.fun_mul (hσ_tA.pow 2)
    have hden0 : σ 0 0 * (σ 0 t) ^ 2 ≠ 0 :=
      mul_ne_zero (hσ0_ne 0 (mem_ball_self hρ₀)) (pow_ne_zero 2 (hσ0_ne t ht))
    have hnum_eq : jetTrunc (N + 1) (fun ε => F ε t 1 1 * σ ε t - F ε t 0 1 * deriv (σ ε) t) =
        jetTrunc (N + 1) (fun ε => σ ε 0) := by
      have hc0 : jetTrunc (N + 1) (fun ε => σ ε t) =
          jetTrunc (N + 1) (fun ε => F ε t 0 0) * jetTrunc (N + 1) (fun ε => σ ε 0) +
          jetTrunc (N + 1) (fun ε => F ε t 0 1) * jetTrunc (N + 1) (fun ε => deriv (σ ε) 0) := by
        have h := (h14 0).symm
        have e : (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 0) =
            fun ε => F ε t 0 0 * σ ε 0 + F ε t 0 1 * deriv (σ ε) 0 := funext fun ε => by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
            σ, sourceRayDensity, Function.comp_def]
        rw [e, ft14j_jetTrunc_add (N + 1) ((hF_tA 0 0).fun_mul hσ0A) ((hF_tA 0 1).fun_mul hσ0'A),
          ft14j_jetTrunc_mul (N + 1) (hF_tA 0 0) hσ0A,
          ft14j_jetTrunc_mul (N + 1) (hF_tA 0 1) hσ0'A] at h
        exact h
      have hc1 : jetTrunc (N + 1) (fun ε => deriv (σ ε) t) =
          jetTrunc (N + 1) (fun ε => F ε t 1 0) * jetTrunc (N + 1) (fun ε => σ ε 0) +
          jetTrunc (N + 1) (fun ε => F ε t 1 1) * jetTrunc (N + 1) (fun ε => deriv (σ ε) 0) := by
        have h := (h14 1).symm
        have e : (fun ε => ((F ε t).mulVec (finiteSourceState R.lift ε i z)) 1) =
            fun ε => F ε t 1 0 * σ ε 0 + F ε t 1 1 * deriv (σ ε) 0 := funext fun ε => by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finiteSourceState, opticalCauchyJet,
            σ, sourceRayDensity, Function.comp_def]
        rw [e, ft14j_jetTrunc_add (N + 1) ((hF_tA 1 0).fun_mul hσ0A) ((hF_tA 1 1).fun_mul hσ0'A),
          ft14j_jetTrunc_mul (N + 1) (hF_tA 1 0) hσ0A,
          ft14j_jetTrunc_mul (N + 1) (hF_tA 1 1) hσ0'A] at h
        exact h
      have hdet_exp : jetTrunc (N + 1) (fun ε => F ε t 0 0) * jetTrunc (N + 1) (fun ε => F ε t 1 1) -
          jetTrunc (N + 1) (fun ε => F ε t 0 1) * jetTrunc (N + 1) (fun ε => F ε t 1 0) = 1 := by
        have e : (fun ε => (F ε t).det) = fun ε => F ε t 0 0 * F ε t 1 1 - F ε t 0 1 * F ε t 1 0 :=
          funext fun ε => Matrix.det_fin_two (F ε t)
        rw [e, ft14j_jetTrunc_sub (N + 1) ((hF_tA 0 0).fun_mul (hF_tA 1 1))
          ((hF_tA 0 1).fun_mul (hF_tA 1 0)),
          ft14j_jetTrunc_mul (N + 1) (hF_tA 0 0) (hF_tA 1 1),
          ft14j_jetTrunc_mul (N + 1) (hF_tA 0 1) (hF_tA 1 0)] at hdet_t
        exact hdet_t
      rw [ft14j_jetTrunc_sub (N + 1) ((hF_tA 1 1).fun_mul hσ_tA) ((hF_tA 0 1).fun_mul hσ'_tA),
        ft14j_jetTrunc_mul (N + 1) (hF_tA 1 1) hσ_tA,
        ft14j_jetTrunc_mul (N + 1) (hF_tA 0 1) hσ'_tA, hc0, hc1]
      linear_combination jetTrunc (N + 1) (fun ε => σ ε 0) * hdet_exp
    have hinv_den : jetTrunc (N + 1) (fun ε => (σ ε 0 * (σ ε t) ^ 2)⁻¹) =
        jetTrunc (N + 1) (fun ε => (σ ε 0)⁻¹) * jetTrunc (N + 1) (fun ε => (σ ε t)⁻¹ ^ 2) := by
      have e : (fun ε => (σ ε 0 * (σ ε t) ^ 2)⁻¹) = fun ε => (σ ε 0)⁻¹ * (σ ε t)⁻¹ ^ 2 :=
        funext fun ε => by rw [mul_inv, inv_pow]
      rw [e]
      exact ft14j_jetTrunc_mul (N + 1) (hσ0A.fun_inv (hσ0_ne 0 (mem_ball_self hρ₀)))
        ((hσ_tA.fun_inv (hσ0_ne t ht)).pow 2)
    rw [ft14j_jetTrunc_congr (N + 1) hd_ev, ft14j_jetTrunc_div (N + 1) hnum_A hden_A hden0,
      hnum_eq, hinv_den, ← mul_assoc,
      (ft14j_jetTrunc_inv_mul (N + 1) hσ0A (hσ0_ne 0 (mem_ball_self hρ₀))).2, one_mul]
  exact ⟨hσA t ht, hσ0_ne t ht, hdet_t, h14, h15⟩


private theorem ft14_schouten_zero_of_einstein_ball [OptODEHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hRic : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R.lift.rawMetric ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R.lift.rawMetric ε x b c)) :
    ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0 := by
  intro x hx
  let g := R.lift.rawMetric
  have hg_an : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x) :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 x (by rw [hCan.1]; exact hx)).2
  have hd0 : d 0 x ≠ 0 := (hDen x hx).2.1
  have hAdet : (R.lift.auxMetric 0 x).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 x (by rw [hCan.1]; exact hx)).1
  have hdet : (g 0 x).det ≠ 0 := by
    have h1 : R.lift.auxMetric 0 x = (d 0 x ^ 2) • g 0 x := by
      dsimp only [g]
      rw [hCan.2.2.2.2.2.1, hCan.2.2.2.2.2.2.1]
      unfold ft5RawOfAux
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hd0), one_smul]
    rw [h1, Matrix.det_smul] at hAdet
    exact right_ne_zero_of_mul hAdet
  have hga : ∀ a b, AnalyticAt ℂ (fun ε => g ε x a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => g p.1 p.2 a b) (f := fun ε : ℂ => (ε, x))
      (hg_an a b) (analyticAt_id.prod analyticAt_const)
  have hia : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g ε) x a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => ordinaryMetricInverse (g p.1) p.2 a b)
      (f := fun ε : ℂ => (ε, x))
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg_an hdet a b)
      (analyticAt_id.prod analyticAt_const)
  have hra : ∀ a b, AnalyticAt ℂ (fun ε => generationRicci (g ε) x a b) 0 := fun a b =>
    AnalyticAt.comp (g := fun p : ℂ × MPt => generationRicci (g p.1) p.2 a b)
      (f := fun ε : ℂ => (ε, x)) (ft14o_ricci_joint_analyticAt g x hg_an hdet a b)
      (analyticAt_id.prod analyticAt_const)
  have hta : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g ε) x) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => generationEinsteinTrace (g p.1) p.2)
      (f := fun ε : ℂ => (ε, x)) (ft14o_trace_joint_analyticAt g x hg_an hdet)
      (analyticAt_id.prod analyticAt_const)
  have hΛa : AnalyticAt ℂ (fun ε : ℂ => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => g ε x) hga).continuousAt.eventually_ne hdet
  have htrace_id :
      (∑ a : Index, ∑ b : Index,
        jetTrunc (N + 1) (fun ε => ordinaryMetricInverse (g ε) x a b) *
          jetTrunc (N + 1) (fun ε => g ε x a b)) = algebraMap ℂ (JetAlgebra (N + 1)) 4 := by
    have h1 : (∑ a : Index, ∑ b : Index,
          jetTrunc (N + 1) (fun ε => ordinaryMetricInverse (g ε) x a b) *
            jetTrunc (N + 1) (fun ε => g ε x a b)) =
        jetTrunc (N + 1) (fun ε => ∑ a : Index, ∑ b : Index,
          ordinaryMetricInverse (g ε) x a b * g ε x a b) := by
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hga a b)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun b _ => (hia a b).fun_mul (hga a b)]
      exact Finset.sum_congr rfl fun b _ => (ft14j_jetTrunc_mul (N + 1) (hia a b) (hga a b)).symm
    rw [h1, ← ft14j_jetTrunc_const (N + 1) 4]
    refine ft14j_jetTrunc_congr (N + 1) (hdet_ev.mono fun ε hεdet => ?_)
    have hmul : (g ε x)⁻¹ * g ε x = 1 :=
      Matrix.nonsing_inv_mul (g ε x) (isUnit_iff_ne_zero.2 hεdet)
    have hsum : (∑ a : Index, ∑ b : Index, ordinaryMetricInverse (g ε) x a b * g ε x a b) =
        ∑ a : Index, ((g ε x)⁻¹ * g ε x) a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      show (g ε x)⁻¹ a b * g ε x a b = (g ε x)⁻¹ a b * g ε x b a
      dsimp only [g]
      rw [hCan.2.2.2.2.2.2.2.2.2.2.2.1 ε x a b]
    change (∑ a : Index, ∑ b : Index, ordinaryMetricInverse (g ε) x a b * g ε x a b) = 4
    rw [hsum, hmul]
    simp
  have htr : jetTrunc (N + 1) (fun ε => generationEinsteinTrace (g ε) x) =
      jetTrunc (N + 1) (fun ε => ε * Λ) := by
    unfold generationEinsteinTrace
    rw [ft14j_jetTrunc_div (N + 1)
      (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hra a b))
      analyticAt_const (by norm_num : (4 : ℂ) ≠ 0),
      ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hra a b)]
    have hsum_eq : (∑ a : Index, jetTrunc (N + 1) (fun ε =>
          ∑ b : Index, ordinaryMetricInverse (g ε) x a b * generationRicci (g ε) x a b)) =
        jetTrunc (N + 1) (fun ε => ε * Λ) * algebraMap ℂ (JetAlgebra (N + 1)) 4 := by
      rw [← htrace_id, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14j_jetTrunc_sum (N + 1) Finset.univ _ fun b _ => (hia a b).fun_mul (hra a b),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ft14j_jetTrunc_mul (N + 1) (hia a b) (hra a b), hRic x hx a b,
        ft14j_jetTrunc_mul (N + 1) hΛa (hga a b)]
      ring
    rw [hsum_eq, ft14j_jetTrunc_const, mul_assoc, ← map_mul]
    have h4 : (4 : ℂ) * (4 : ℂ)⁻¹ = 1 := by norm_num
    rw [h4, map_one, mul_one]
  intro b c
  unfold generationTraceFreeSchouten
  rw [ft14j_jetTrunc_div (N + 1) ((hra b c).fun_sub (hta.fun_mul (hga b c)))
    analyticAt_const (by norm_num : (2 : ℂ) ≠ 0),
    ft14j_jetTrunc_sub (N + 1) (hra b c) (hta.fun_mul (hga b c)),
    ft14j_jetTrunc_mul (N + 1) hta (hga b c), htr, hRic x hx b c,
    ft14j_jetTrunc_mul (N + 1) hΛa (hga b c), sub_self, zero_mul]



@[expose] public section

theorem S_5_ft14_step_optical_ode_v1_v1
    (h_jc : T_5_ft14_step_jet_calculus_v1) :
    T_5_ft14_step_optical_ode_v1 := by
  have : OptODEHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  exact ⟨ft14_fundamental_evolution_of_schouten_zero, ft14_schouten_zero_of_einstein_ball⟩

end

end ProjectiveTwistorEinsteinGerms.Cards
