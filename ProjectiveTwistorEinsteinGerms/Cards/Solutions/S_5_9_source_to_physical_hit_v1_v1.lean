module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_source_to_physical_hit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_isometry_geodesic_tractor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_source_to_physical_hit_v1` (Block I-C Card C3a)

Constructs the six non-bundle fields of `FiniteSourceMetricLift` (`physicalHitTime`,
`chartToPhysical`, `chartToSource`, `projectedVelocityScale`, `affineSlope`, `affineOrigin`)
jointly analytically on `k5Tube δ_sm R_sm` using `T_6_2_compact_parameter_inverse`, proves
the shifted modulo-`ε^(N+1)` geodesic pushforward identification via C2 Clause 2, and establishes
the overlap congruence `chartToPhysical j (φ i j z) ≡ hitTransition i j (chartToPhysical i z)`
via the Legendre contact identity on `k5Jet1` and `T_4_2_flow_reparam`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

/-! ### Part 1: Opaque jet-calculus & analyticity helpers -/

private theorem c3a_jt_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc M f = jetTrunc M g :=
  jetCalc.1.2.1 M h

private theorem c3a_jt_const (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (c : ℂ) : jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  jetCalc.1.2.2.1 M c

private theorem c3a_jt_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 :=
  jetCalc.1.2.2.2.1 M

private theorem c3a_jt_one (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) : jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 :=
  jetCalc.1.2.2.2.2.1 M

private theorem c3a_jt_add (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.1 M hf hg

private theorem c3a_jt_mul (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.2.1 M hf hg

private theorem c3a_jt_neg (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f :=
  jetCalc.1.2.2.2.2.2.2.2.1 M hf

private theorem c3a_jt_sub (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.2.2.2.1 M hf hg

private theorem c3a_jt_sum (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.1 M s f hf

private theorem c3a_jt_inv_mul (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    jetTrunc M (fun ε => (f ε)⁻¹) * jetTrunc M f = 1 ∧
      jetTrunc M f * jetTrunc M (fun ε => (f ε)⁻¹) = 1 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.1 M hf hf0

private theorem c3a_jt_div (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    jetTrunc M (fun ε => f ε / g ε) = jetTrunc M f * jetTrunc M (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 M hf hg hg0

private theorem c3a_jt_eq_iff (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M f g

private theorem c3a_jt_eq_zero_iff (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (f : ℂ → ℂ) :
    jetTrunc M f = 0 ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = 0 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M f

private theorem c3a_jt_param_deriv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p₀ : E × ℂ} (hF : AnalyticAt ℂ F p₀) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  jetCalc.2.1.2.1 hF

private theorem c3a_jt_ball_const (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ∀ t ∈ Metric.ball c ρ, DifferentiableAt ℂ f t) (hd : ∀ t ∈ Metric.ball c ρ, deriv f t = 0) :
    ∀ t ∈ Metric.ball c ρ, f t = f c :=
  jetCalc.2.1.2.2.2.2.1 hρ hf hd

private theorem c3a_snd_fst {α β γ : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β] [NormedAddCommGroup γ] [NormedSpace ℂ γ]
    (p : α × β × γ) : AnalyticAt ℂ (fun u : α × β × γ => u.2.1) p :=
  analyticAt_fst.comp analyticAt_snd

private theorem c3a_snd_snd {α β γ : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β] [NormedAddCommGroup γ] [NormedSpace ℂ γ]
    (p : α × β × γ) : AnalyticAt ℂ (fun u : α × β × γ => u.2.2) p :=
  analyticAt_snd.comp analyticAt_snd

private theorem c3a_jt_fderiv_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] (M : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ)
    (hH : AnalyticAt ℂ H (0, y₀))
    (h0 : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) (w : ι → ℂ) :
    ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.1 M H y₀ hH h0 w

private theorem c3a_jt_comp_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y 0)) (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0) :
    jetTrunc M (fun ε => H (ε, Y ε)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.2.1 M H Y hH hY h0

private theorem c3a_jt_comp_zero_1d (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ)
    (hH : AnalyticAt ℂ H (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0) :
    jetTrunc M (fun ε => H (ε, τ ε)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.2.2.1 M H τ hH hτ h0

private theorem c3a_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem c3a_mem_ball_zero {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ} :
    x ∈ Metric.ball (0 : E) r ↔ ‖x‖ < r := by
  rw [Metric.mem_ball, dist_zero_right]

private theorem c3a_jt_eval_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (h : jetTrunc M f = jetTrunc M g) : f 0 = g 0 := by
  have h0 := (c3a_jt_eq_iff jetCalc M f g).1 h 0 (Nat.zero_le M)
  simpa [ampTaylorCoeff] using h0

private theorem c3a_jt_eval_zero_of_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f : ℂ → ℂ} (h : jetTrunc M f = 0) : f 0 = 0 := by
  have h0 := (c3a_jt_eq_zero_iff jetCalc M f).1 h 0 (Nat.zero_le M)
  simpa [ampTaylorCoeff] using h0

private theorem c3a_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hy : f x = y := by rfl) :
    AnalyticAt ℂ (fun u => g (f u)) x :=
  (hy ▸ hg).comp hf

private theorem c3a_fst_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {y : E}
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun p : ℂ × E => f p.1) (0, y) :=
  c3a_comp hf (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × E => p.1) (0, y)) rfl

private theorem c3a_slice_eps {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × E → G} {y : E} (hF : AnalyticAt ℂ F (0, y)) :
    AnalyticAt ℂ (fun ε => F (ε, y)) 0 :=
  c3a_comp hF (analyticAt_id.prod analyticAt_const) rfl

private theorem c3a_slice_x {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {H : E × F → G} {a : E} {b : F} (hH : AnalyticAt ℂ H (a, b)) :
    AnalyticAt ℂ (fun y => H (a, y)) b :=
  c3a_comp hH (analyticAt_const.prod analyticAt_id) rfl

private theorem c3a_slice_curve {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × E → G} {γ : ℂ → E} {y : E}
    (hF : AnalyticAt ℂ F (0, y)) (hγ : AnalyticAt ℂ γ 0) (hy : γ 0 = y := by rfl) :
    AnalyticAt ℂ (fun ε => F (ε, γ ε)) 0 :=
  c3a_comp hF (analyticAt_id.prod hγ) (by simp [hy])

private theorem c3a_proj_an {ι : Type} [Fintype ι] (a : ι) {x : ι → ℂ} :
    AnalyticAt ℂ (fun v : ι → ℂ => v a) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).analyticAt x

private theorem c3a_deriv_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (a : ι) :
    deriv (fun s => f s a) t = deriv f t a :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

private theorem c3a_fderiv_apply {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : E → ι → ℂ} {x v : E} (hf : DifferentiableAt ℂ f x) (a : ι) :
    fderiv ℂ (fun y => f y a) x v = fderiv ℂ f x v a :=
  congrArg (fun L : E →L[ℂ] ℂ => L v)
    (HasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).hasFDerivAt hf.hasFDerivAt).fderiv

private theorem c3a_jt_comp_zero_1d_at (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ) (t₀ : ℂ) (hτ0 : τ 0 = t₀)
    (hH : AnalyticAt ℂ H (0, t₀)) (hτ : AnalyticAt ℂ τ 0)
    (h0 : ∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => H (ε, t)) = 0) :
    jetTrunc M (fun ε => H (ε, τ ε)) = 0 := by
  subst hτ0
  exact c3a_jt_comp_zero_1d jetCalc M H τ hH hτ h0

private theorem c3a_jt_comp_eq_1d (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (F G : ℂ × ℂ → ℂ) (τ : ℂ → ℂ) (t₀ : ℂ) (hτ0 : τ 0 = t₀)
    (hF : AnalyticAt ℂ F (0, t₀)) (hG : AnalyticAt ℂ G (0, t₀)) (hτ : AnalyticAt ℂ τ 0)
    (heq : ∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => G (ε, t))) :
    jetTrunc M (fun ε => F (ε, τ ε)) = jetTrunc M (fun ε => G (ε, τ ε)) := by
  subst hτ0
  have h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F (ε, t) - G (ε, t)) = 0 := by
    filter_upwards [heq, (continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hG.eventually_analyticAt] with t ht hFt hGt
    dsimp only [id] at hFt hGt
    rw [c3a_jt_sub jetCalc M (c3a_slice_eps hFt) (c3a_slice_eps hGt), ht, sub_self]
  have hsub := c3a_jt_comp_zero_1d jetCalc M (fun p => F p - G p) τ (hF.fun_sub hG) hτ h0
  rw [c3a_jt_sub jetCalc M (c3a_slice_curve hF hτ) (c3a_slice_curve hG hτ)] at hsub
  exact sub_eq_zero.1 hsub

private theorem c3a_jt_comp_eq_vec (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (F G : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ) (y₀ : ι → ℂ) (hY0 : Y 0 = y₀)
    (hF : AnalyticAt ℂ F (0, y₀)) (hG : AnalyticAt ℂ G (0, y₀))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (heq : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => F (ε, y)) = jetTrunc M (fun ε => G (ε, y))) :
    jetTrunc M (fun ε => F (ε, Y ε)) = jetTrunc M (fun ε => G (ε, Y ε)) := by
  subst hY0
  have h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => F (ε, y) - G (ε, y)) = 0 := by
    filter_upwards [heq, (continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hG.eventually_analyticAt] with y hy hFy hGy
    dsimp only [id] at hFy hGy
    rw [c3a_jt_sub jetCalc M (c3a_slice_eps hFy) (c3a_slice_eps hGy), hy, sub_self]
  have hsub := c3a_jt_comp_zero jetCalc M (fun p => F p - G p) Y (hF.fun_sub hG) hY h0
  have hYp : AnalyticAt ℂ Y 0 := AnalyticAt.pi hY
  rw [c3a_jt_sub jetCalc M (c3a_slice_curve hF hYp) (c3a_slice_curve hG hYp)] at hsub
  exact sub_eq_zero.1 hsub

private theorem c3a_analyticAt_mulVec {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {M : E → Matrix ι ι ℂ} {v : E → ι → ℂ} {p₀ : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun u => M u a b) p₀)
    (hv : ∀ b, AnalyticAt ℂ (fun u => v u b) p₀) (a : ι) :
    AnalyticAt ℂ (fun u => (M u).mulVec (v u) a) p₀ := by
  have hsum : AnalyticAt ℂ (fun u => ∑ b : ι, M u a b * v u b) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ => (hM a b).fun_mul (hv b)
  exact hsum.congr (Filter.Eventually.of_forall fun u => by simp [Matrix.mulVec, dotProduct])

private theorem c3a_analyticAt_metricPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {u v : E → Point} {p₀ : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun x => M x a b) p₀)
    (hu : ∀ a, AnalyticAt ℂ (fun x => u x a) p₀)
    (hv : ∀ b, AnalyticAt ℂ (fun x => v x b) p₀) :
    AnalyticAt ℂ (fun x => metricPair (M x) (u x) (v x)) p₀ := by
  have hsum : AnalyticAt ℂ (fun x => ∑ a : Index, u x a * ∑ b : Index, M x a b * v x b) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hu a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hM a b).fun_mul (hv b))
  exact hsum.congr (Filter.Eventually.of_forall fun x => by simp [metricPair, dotProduct, Matrix.mulVec])

private theorem c3a_metricPair_single (M : Matrix Index Index ℂ) (v : MPt) (b : Index) :
    metricPair M v (Pi.single b 1) = M.transpose.mulVec v b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem c3a_analyticAt_Fhit_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit : ℝ} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    (hF_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    {e : E → ℂ} {y : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit) (a b : Index) :
    AnalyticAt ℂ (fun u => F_hit (e u) (y u) a b) p₀ :=
  c3a_comp (hF_an a b (0, y p₀) ⟨Metric.mem_ball_self hη, c3a_mem_ball_zero.2 hy0⟩)
    (he.prod hy) (Prod.ext he0 rfl)

private theorem c3a_analyticAt_toNormal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ρ₀ : ℝ} {toNormal : ℂ → MPt → MPt}
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    {e : E → ℂ} {x : E → MPt} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hx : AnalyticAt ℂ x p₀) (hx0 : x p₀ ∈ Metric.ball (0 : MPt) ρ₀) :
    AnalyticAt ℂ (fun u => toNormal (e u) (x u)) p₀ :=
  c3a_comp (htoNormal_an (0, x p₀) ⟨Metric.mem_ball_self hη, hx0⟩)
    (he.prod hx) (Prod.ext he0 rfl)

private theorem c3a_analyticAt_γ_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit T_hit : ℝ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hγ_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {e t : E → ℂ} {y k : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit)
    (hk : AnalyticAt ℂ k p₀) (hk0 : ‖k p₀‖ < 5)
    (ht : AnalyticAt ℂ t p₀) (ht0 : ‖t p₀‖ < T_hit) :
    AnalyticAt ℂ (fun u => γ_hit (e u) (y u) (k u) (t u)) p₀ :=
  c3a_comp (hγ_an (0, y p₀, k p₀, t p₀) ⟨Metric.mem_ball_self hη, hy0, hk0, ht0⟩)
    (he.prod (hy.prod (hk.prod ht))) (Prod.ext he0 rfl)

private theorem c3a_proj_comp {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {p₀ : E} (a : ι) (hf : AnalyticAt ℂ f p₀) :
    AnalyticAt ℂ (fun u => f u a) p₀ :=
  (c3a_proj_an a).comp hf

private theorem c3a_analyticAt_christoffel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → MetricField} {e : E → ℂ} {x v : E → Point} {p₀ : E}
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × Point => g p.1 p.2 a b) (e p₀, x p₀))
    (hdet : (g (e p₀) (x p₀)).det ≠ 0)
    (he : AnalyticAt ℂ e p₀) (hx : AnalyticAt ℂ x p₀)
    (hv : ∀ a, AnalyticAt ℂ (fun u => v u a) p₀) (m : Index) :
    AnalyticAt ℂ (fun u => christoffelAction (g (e u)) (x u) (v u) (v u) m) p₀ := by
  have hsum : AnalyticAt ℂ (fun u => ∑ a : Index, ∑ b : Index,
      connection (g (e u)) (GenericAnalyticGeodesic.inverseField g (e u)) (x u) a b m *
        v u a * v u b) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((c3a_comp (GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet a b m)
          (he.prod hx) rfl).fun_mul (hv a)).fun_mul (hv b)
  exact hsum.congr (Filter.Eventually.of_forall fun _ => rfl)

private theorem c3a_comp_congr (compCong : T_6_jet_multivariate_comp_congruent)
    {ι : Type} [Fintype ι] (N : ℕ) (F : ℂ × (ι → ℂ) → ℂ) (Y Z : ℂ → ι → ℂ) (y₀ : ι → ℂ)
    (hY0 : Y 0 = y₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (hZ : ∀ a, AnalyticAt ℂ (fun ε => Z ε a) 0)
    (hF : AnalyticAt ℂ F (0, y₀))
    (heq : ∀ a, jetTrunc N (fun ε => Y ε a) = jetTrunc N (fun ε => Z ε a)) :
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => F (ε, Z ε)) := by
  subst hY0
  exact compCong ι N F F Y Z (AnalyticAt.pi hY) (AnalyticAt.pi hZ) hF hF
    (Filter.Eventually.of_forall fun _ => rfl) (funext heq)

private theorem c3a_comp_congr_1 (compCong : T_6_jet_multivariate_comp_congruent)
    (N : ℕ) (F : ℂ × ℂ → ℂ) (y z : ℂ → ℂ) (y₀ : ℂ) (hy0 : y 0 = y₀)
    (hy : AnalyticAt ℂ y 0) (hz : AnalyticAt ℂ z 0)
    (hF : AnalyticAt ℂ F (0, y₀))
    (heq : jetTrunc N y = jetTrunc N z) :
    jetTrunc N (fun ε => F (ε, y ε)) = jetTrunc N (fun ε => F (ε, z ε)) := by
  subst hy0
  let F' : ℂ × (Unit → ℂ) → ℂ := fun p => F (p.1, p.2 ())
  have hF' : AnalyticAt ℂ F' (0, fun _ => y 0) :=
    c3a_comp hF (analyticAt_fst.prod (c3a_proj_comp () analyticAt_snd)) rfl
  exact compCong Unit N F' F' (fun ε _ => y ε) (fun ε _ => z ε)
    (AnalyticAt.pi fun _ => hy) (AnalyticAt.pi fun _ => hz) hF' hF'
    (Filter.Eventually.of_forall fun _ => rfl) (funext fun _ => heq)

private theorem c3a_comp_congr_2 (compCong : T_6_jet_multivariate_comp_congruent)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (N : ℕ)
    (F : ℂ × (ι₁ → ℂ) × (ι₂ → ℂ) → ℂ)
    (Y₁ Z₁ : ℂ → ι₁ → ℂ) (Y₂ Z₂ : ℂ → ι₂ → ℂ) (y₁₀ : ι₁ → ℂ) (y₂₀ : ι₂ → ℂ)
    (hY₁0 : Y₁ 0 = y₁₀) (hY₂0 : Y₂ 0 = y₂₀)
    (hY₁ : ∀ a, AnalyticAt ℂ (fun ε => Y₁ ε a) 0) (hZ₁ : ∀ a, AnalyticAt ℂ (fun ε => Z₁ ε a) 0)
    (hY₂ : ∀ b, AnalyticAt ℂ (fun ε => Y₂ ε b) 0) (hZ₂ : ∀ b, AnalyticAt ℂ (fun ε => Z₂ ε b) 0)
    (hF : AnalyticAt ℂ F (0, y₁₀, y₂₀))
    (heq₁ : ∀ a, jetTrunc N (fun ε => Y₁ ε a) = jetTrunc N (fun ε => Z₁ ε a))
    (heq₂ : ∀ b, jetTrunc N (fun ε => Y₂ ε b) = jetTrunc N (fun ε => Z₂ ε b)) :
    jetTrunc N (fun ε => F (ε, Y₁ ε, Y₂ ε)) = jetTrunc N (fun ε => F (ε, Z₁ ε, Z₂ ε)) := by
  subst hY₁0; subst hY₂0
  let pack : (ι₁ ⊕ ι₂ → ℂ) → (ι₁ → ℂ) × (ι₂ → ℂ) :=
    fun u => (fun a => u (Sum.inl a), fun b => u (Sum.inr b))
  let F' : ℂ × (ι₁ ⊕ ι₂ → ℂ) → ℂ := fun p => F (p.1, pack p.2)
  have hpack : ∀ u, AnalyticAt ℂ pack u := fun _ =>
    (AnalyticAt.pi fun a => c3a_proj_an (Sum.inl a)).prod
      (AnalyticAt.pi fun b => c3a_proj_an (Sum.inr b))
  have hF' : AnalyticAt ℂ F' (0, Sum.elim (Y₁ 0) (Y₂ 0)) :=
    c3a_comp hF (analyticAt_fst.prod ((hpack _).comp analyticAt_snd)) rfl
  exact compCong (ι₁ ⊕ ι₂) N F' F'
    (fun ε => Sum.elim (Y₁ ε) (Y₂ ε)) (fun ε => Sum.elim (Z₁ ε) (Z₂ ε))
    (AnalyticAt.pi fun s => by cases s; exact hY₁ _; exact hY₂ _)
    (AnalyticAt.pi fun s => by cases s; exact hZ₁ _; exact hZ₂ _)
    hF' hF' (Filter.Eventually.of_forall fun _ => rfl)
    (funext fun s => by cases s; exact heq₁ _; exact heq₂ _)

private theorem c3a_deriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a t : ℂ) :
    deriv (fun τ => f (a + τ)) t = deriv f (a + t) := by
  have heq : (fun τ => f (a + τ)) = fun τ => f (τ + a) := funext fun τ => by rw [add_comm]
  rw [heq, deriv_comp_add_const, add_comm]

private theorem c3a_deriv_comp_map {χ : MPt → MPt} {x : ℂ → MPt} {t : ℂ}
    (hχ : DifferentiableAt ℂ χ (x t)) (hx : DifferentiableAt ℂ x t) :
    deriv (fun τ => χ (x τ)) t = fderiv ℂ χ (x t) (deriv x t) :=
  (hχ.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt).deriv

private theorem c3a_analyticAt_param_fderiv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [DecidableEq ι]
    {F : E × (ι → ℂ) → ℂ} {p₀ : E} {x₀ : ι → ℂ}
    (hF : AnalyticAt ℂ F (p₀, x₀)) (b : ι) :
    AnalyticAt ℂ (fun q : E × (ι → ℂ) => fderiv ℂ (fun y => F (q.1, y)) q.2 (Pi.single b 1)) (p₀, x₀) := by
  let G : (E × (ι → ℂ)) × ℂ → ℂ := fun u => F (u.1.1, u.1.2 + u.2 • Pi.single b 1)
  have hG : AnalyticAt ℂ G ((p₀, x₀), 0) :=
    c3a_comp hF ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))) (by simp)
  have hderiv : AnalyticAt ℂ (fun q : E × (ι → ℂ) => deriv (fun t => G (q, t)) 0) (p₀, x₀) :=
    c3a_comp (c3a_jt_param_deriv jetCalc hG) (analyticAt_id.prod analyticAt_const) rfl
  refine hderiv.congr ?_
  filter_upwards [hF.eventually_analyticAt] with q hFq
  have hdiff : DifferentiableAt ℂ (fun y => F (q.1, y)) q.2 := (c3a_slice_x hFq).differentiableAt
  have hline : HasDerivAt (fun t : ℂ => q.2 + t • Pi.single b 1) (Pi.single b 1) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single b (1 : ℂ) : ι → ℂ)).const_add q.2
  have hdiff' : HasFDerivAt (fun y => F (q.1, y)) (fderiv ℂ (fun y => F (q.1, y)) q.2)
      (q.2 + (0 : ℂ) • Pi.single b 1) := by simpa using hdiff.hasFDerivAt
  exact (hdiff'.comp_hasDerivAt (0 : ℂ) hline).deriv

private theorem c3a_analyticAt_param_fderiv_vec (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [DecidableEq ι]
    {F : E × (ι → ℂ) → ℂ} {p₀ : E} {x₀ : ι → ℂ}
    (hF : AnalyticAt ℂ F (p₀, x₀)) (v : ι → ℂ) :
    AnalyticAt ℂ (fun q : E × (ι → ℂ) => fderiv ℂ (fun y => F (q.1, y)) q.2 v) (p₀, x₀) := by
  have hsum : AnalyticAt ℂ (fun q : E × (ι → ℂ) =>
      ∑ b : ι, v b * fderiv ℂ (fun y => F (q.1, y)) q.2 (Pi.single b 1)) (p₀, x₀) :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      analyticAt_const.fun_mul (c3a_analyticAt_param_fderiv jetCalc hF b)
  refine hsum.congr ?_
  filter_upwards [hF.eventually_analyticAt] with q _
  have hv : v = ∑ b : ι, v b • (Pi.single b 1 : ι → ℂ) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun b _ => by simp [smul_eq_mul]

private theorem c3a_fderiv_vec_expand {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → E} {x v : ι → ℂ} :
    fderiv ℂ f x v = ∑ b : ι, v b • fderiv ℂ f x (Pi.single b 1) := by
  have hv : v = ∑ b : ι, v b • (Pi.single b 1 : ι → ℂ) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun b _ => map_smul _ _ _

private theorem c3a_scale_cle {d : ℂ} (hd : d ≠ 0) :
    ∃ L : ℂ ≃L[ℂ] ℂ, ∀ u : ℂ, L u = d * u := by
  refine ⟨{
    toFun := fun u => d * u
    invFun := fun u => d⁻¹ * u
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun c u => by simp [smul_eq_mul]; ring
    left_inv := fun u => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    right_inv := fun u => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }, fun _ => rfl⟩

private theorem c3a_analyticAt_1d_root (compInv : T_6_2_compact_parameter_inverse)
    {B : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (hB : AnalyticAt ℂ B (0, t₀)) (hB0 : B (0, t₀) = 0)
    (hd : deriv (fun τ => B (0, τ)) t₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = t₀ ∧ ∀ᶠ ε in 𝓝 (0 : ℂ), B (ε, τ ε) = 0 := by
  have hC : IsCompact ({(0, t₀)} : Set (ℂ × ℂ)) := isCompact_singleton
  have hinj : InjOn (fun q : ℂ × ℂ => (q.1, B q)) {(0, t₀)} := fun _ ha _ hb _ => by
    rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]
  have hder : ∀ q ∈ ({(0, t₀)} : Set (ℂ × ℂ)), ∃ L : ℂ ≃L[ℂ] ℂ,
      HasFDerivAt (fun x => B (q.1, x)) (L : ℂ →L[ℂ] ℂ) q.2 := by
    intro q hq; rw [mem_singleton_iff.1 hq]
    obtain ⟨L, hL⟩ := c3a_scale_cle hd
    refine ⟨L, ?_⟩
    have hhd : HasDerivAt (fun x => B (0, x)) (deriv (fun τ => B (0, τ)) t₀) t₀ :=
      (c3a_slice_x hB).differentiableAt.hasDerivAt
    convert hhd.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [hL u, smul_eq_mul, mul_comm]
  obtain ⟨_, V, J, _, hCU, hVo, hHV, _, hJH, hAJ, hJan⟩ :=
    compInv B {(0, t₀)} hC hinj (fun q hq => by rw [mem_singleton_iff.1 hq]; exact hB) hder
  have hV0 : ((0 : ℂ), (0 : ℂ)) ∈ V := by
    have := hHV ⟨(0, t₀), rfl, rfl⟩; simpa [hB0] using this
  refine ⟨fun ε => J (ε, 0), c3a_slice_eps (hJan _ hV0), ?_, ?_⟩
  · simpa [hB0] using hJH (0, t₀) (hCU rfl)
  · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hVo.mem_nhds hV0)] with ε hε
    exact hAJ (ε, 0) hε

private theorem c3a_jt_root_unique (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {B : ℂ × ℂ → ℂ} {t₁ t₂ : ℂ → ℂ}
    (hB : AnalyticAt ℂ B (0, t₁ 0))
    (ht₁ : AnalyticAt ℂ t₁ 0) (ht₂ : AnalyticAt ℂ t₂ 0)
    (h0 : t₁ 0 = t₂ 0)
    (hd : deriv (fun τ => B (0, τ)) (t₁ 0) ≠ 0)
    (heq : jetTrunc N (fun ε => B (ε, t₁ ε)) = jetTrunc N (fun ε => B (ε, t₂ ε))) :
    jetTrunc N t₁ = jetTrunc N t₂ := by
  have hC : IsCompact ({(0, t₁ 0)} : Set (ℂ × ℂ)) := isCompact_singleton
  have hinj : InjOn (fun z : ℂ × ℂ => (z.1, B z)) {(0, t₁ 0)} := fun _ ha _ hb _ => by
    rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]
  have hder : ∀ z ∈ ({(0, t₁ 0)} : Set (ℂ × ℂ)), ∃ L : ℂ ≃L[ℂ] ℂ,
      HasFDerivAt (fun x => B (z.1, x)) (L : ℂ →L[ℂ] ℂ) z.2 := by
    intro z hz; rw [mem_singleton_iff.1 hz]
    obtain ⟨L, hL⟩ := c3a_scale_cle hd
    refine ⟨L, ?_⟩
    have hhd := (c3a_slice_x hB).differentiableAt.hasDerivAt
    convert hhd.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [hL u, smul_eq_mul, mul_comm]
  obtain ⟨U, V, J, hUo, hCU, _, hHV, _, hJH, _, hJan⟩ :=
    compInv B {(0, t₁ 0)} hC hinj (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hB) hder
  have hmem0 : ((0 : ℂ), t₁ 0) ∈ U := hCU rfl
  have hmem2 : ((0 : ℂ), t₂ 0) ∈ U := by rwa [← h0]
  have hmemV : ((0 : ℂ), B (0, t₁ 0)) ∈ V := hHV ⟨(0, t₁ 0), rfl, rfl⟩
  have hJ_an : AnalyticAt ℂ J (0, B (0, t₁ 0)) := hJan _ hmemV
  have hleft1 : t₁ =ᶠ[𝓝 (0 : ℂ)] fun ε => J (ε, B (ε, t₁ ε)) := by
    filter_upwards [(continuousAt_id.prodMk ht₁.continuousAt).eventually (hUo.mem_nhds hmem0)] with ε hε
    exact (hJH (ε, t₁ ε) hε).symm
  have hleft2 : t₂ =ᶠ[𝓝 (0 : ℂ)] fun ε => J (ε, B (ε, t₂ ε)) := by
    filter_upwards [(continuousAt_id.prodMk ht₂.continuousAt).eventually (hUo.mem_nhds hmem2)] with ε hε
    exact (hJH (ε, t₂ ε) hε).symm
  rw [c3a_jt_congr jetCalc N hleft1, c3a_jt_congr jetCalc N hleft2]
  exact c3a_comp_congr_1 compCong N J (fun ε => B (ε, t₁ ε)) (fun ε => B (ε, t₂ ε)) (B (0, t₁ 0)) rfl
    (c3a_slice_curve hB ht₁) (c3a_slice_curve hB ht₂ h0.symm) hJ_an heq

private theorem c3a_analyticAt_deriv_vec (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {F : E × ℂ → ι → ℂ} {p₀ : E × ℂ} (hF : AnalyticAt ℂ F p₀) (a : ι) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2 a) p₀ := by
  refine (c3a_jt_param_deriv jetCalc ((c3a_proj_an a).comp hF)).congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  exact c3a_deriv_apply (c3a_slice_x hp).differentiableAt a

private theorem c3a_analyticAt_deriv_γ (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {η R_hit T_hit : ℝ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hγ_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {y₀ k₀ : Point} {t₀ : ℂ} (hη : 0 < η) (hy : ‖y₀‖ < R_hit) (hk : ‖k₀‖ < 5) (ht : ‖t₀‖ < T_hit) (a : Index) :
    AnalyticAt ℂ (fun q : (ℂ × Point × Point) × ℂ => deriv (γ_hit q.1.1 q.1.2.1 q.1.2.2) q.2 a)
      ((0, y₀, k₀), t₀) := by
  have hmem : ((0 : ℂ), (y₀, k₀, t₀)) ∈ Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit :=
    ⟨Metric.mem_ball_self hη, hy, hk, ht⟩
  have hγr : AnalyticAt ℂ (fun q : (ℂ × Point × Point) × ℂ => γ_hit q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((0, y₀, k₀), t₀) :=
    c3a_comp (hγ_an _ hmem)
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
          ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))) rfl
  exact c3a_analyticAt_deriv_vec jetCalc hγr a

private theorem c3a_analyticAt_deriv_γ_comp (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit T_hit : ℝ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hγ_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {e t : E → ℂ} {y k : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit)
    (hk : AnalyticAt ℂ k p₀) (hk0 : ‖k p₀‖ < 5)
    (ht : AnalyticAt ℂ t p₀) (ht0 : ‖t p₀‖ < T_hit) (a : Index) :
    AnalyticAt ℂ (fun u => deriv (γ_hit (e u) (y u) (k u)) (t u) a) p₀ :=
  c3a_comp (c3a_analyticAt_deriv_γ jetCalc hγ_an hη hy0 hk0 ht0 a)
    ((he.prod (hy.prod hk)).prod ht) (Prod.ext (Prod.ext he0 rfl) rfl)

private theorem c3a_analyticAt_hitBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Bool × Bool} {w : E → P9Pt} {p₀ : E}
    (hw : ∀ q : Fin 5, AnalyticAt ℂ (fun u => w u q) p₀) (a : Index) :
    AnalyticAt ℂ (fun u => hitBase c (w u) a) p₀ := by
  unfold hitBase; split_ifs
  · exact analyticAt_const
  · exact hw 0
  · exact hw 1
  · exact hw 2

private theorem c3a_analyticAt_nullDir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Bool × Bool} {w : E → P9Pt} {p₀ : E}
    (hw : ∀ q : Fin 5, AnalyticAt ℂ (fun u => w u q) p₀) (a : Index) :
    AnalyticAt ℂ (fun u => nullDir c (hitDir (w u)) a) p₀ := by
  unfold nullDir hitDir p1Spinor
  apply AnalyticAt.fun_mul
  · split_ifs
    · exact analyticAt_const
    · exact hw 3
  · split_ifs
    · exact analyticAt_const
    · exact hw 4

private theorem c3a_analyticAt_canonDir
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit : ℝ} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    (hF_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    {c : Bool × Bool} {e : E → ℂ} {w : E → P9Pt} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hw : ∀ q : Fin 5, AnalyticAt ℂ (fun u => w u q) p₀)
    (hy0 : ‖hitBase c (w p₀)‖ < R_hit) (a : Index) :
    AnalyticAt ℂ (fun u => canonDir (F_hit (e u)) c (w u) a) p₀ := by
  have hy_pi : AnalyticAt ℂ (fun u => hitBase c (w u)) p₀ :=
    AnalyticAt.pi (c3a_analyticAt_hitBase hw)
  have hF : ∀ a' b' : Index, AnalyticAt ℂ (fun u => F_hit (e u) (hitBase c (w u)) a' b') p₀ :=
    c3a_analyticAt_Fhit_comp hF_an hη he he0 hy_pi hy0
  exact c3a_analyticAt_mulVec hF (c3a_analyticAt_nullDir hw) a

private theorem c3a_analyticAt_toNormal_push (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ρ₀ : ℝ} {toNormal : ℂ → MPt → MPt}
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    {e : E → ℂ} {x v : E → MPt} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hx : AnalyticAt ℂ x p₀) (hx0 : x p₀ ∈ Metric.ball (0 : MPt) ρ₀)
    (hv : ∀ b : Index, AnalyticAt ℂ (fun u => v u b) p₀) (a : Index) :
    AnalyticAt ℂ (fun u => fderiv ℂ (toNormal (e u)) (x u) (v u) a) p₀ := by
  have hJ : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × MPt =>
      fderiv ℂ (fun y => toNormal p.1 y a) p.2 (Pi.single b 1)) (0, x p₀) := fun b =>
    c3a_analyticAt_param_fderiv jetCalc ((c3a_proj_an a).comp (htoNormal_an _ ⟨Metric.mem_ball_self hη, hx0⟩)) b
  have hsum : AnalyticAt ℂ (fun u => ∑ b : Index,
      v u b * fderiv ℂ (fun y => toNormal (e u) y a) (x u) (Pi.single b 1)) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (hv b).fun_mul (c3a_comp (hJ b) (he.prod hx) (by simp [he0]))
  refine hsum.congr ?_
  filter_upwards [(he.continuousAt.prodMk hx.continuousAt).eventually
      (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
        (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
        ⟨by dsimp only; rw [he0]; exact Metric.mem_ball_self hη, hx0⟩)] with u hu
  have htn_d : DifferentiableAt ℂ (toNormal (e u)) (x u) := (c3a_slice_x (htoNormal_an _ hu)).differentiableAt
  rw [c3a_fderiv_vec_expand]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (c3a_fderiv_apply htn_d a)

/-! ### Part 2: Flat chart & null-vector algebra -/

private theorem c3a_ft2Sign_ne_zero (i : K5Chart) : ft2Sign i ≠ 0 := by
  unfold ft2Sign; split_ifs <;> norm_num

private theorem c3a_sign_ne_zero (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num

private theorem c3a_p1Other_ne_hat (b : Bool) : p1Other b ≠ p1Hat b := by
  cases b <;> decide

private theorem c3a_eq_p1Other_of_ne_hat (b : Bool) {x : Fin 2} (h : x ≠ p1Hat b) : x = p1Other b := by
  cases b <;> fin_cases x <;> simp_all [p1Hat, p1Other]

private theorem c3a_ft2RayBase_eq_hitBase (i : K5Chart) (w : P9Pt) :
    ft2RayBase i w = hitBase (!i.2, !i.1) (generationFlatToPhysical w) := by
  funext u; rcases i with ⟨i1, i2⟩; rcases u with ⟨u1, u2⟩
  cases i1 <;> cases i2 <;> fin_cases u1 <;> fin_cases u2 <;>
    simp [ft2RayBase, ft2Coord, hitBase, generationFlatToPhysical, p1Hat, p1Other]

private theorem c3a_ft2RayDir_eq_nullDir (i : K5Chart) (w : P9Pt) :
    ft2RayDir i w = ft2Sign i • nullDir (!i.2, !i.1) (-w 2, -w 4) := by
  funext u; rcases i with ⟨i1, i2⟩; rcases u with ⟨u1, u2⟩
  cases i1 <;> cases i2 <;> fin_cases u1 <;> fin_cases u2 <;>
    simp [ft2RayDir, ft2Coord, ft2Sign, nullDir, p1Spinor, p1Hat, p1Other]

private theorem c3a_ft2RayDir_hat (i : K5Chart) (w : P9Pt) :
    ft2RayDir i w (p1Hat (!i.2), p1Hat (!i.1)) = ft2Sign i := by
  rw [c3a_ft2RayDir_eq_nullDir]; simp [nullDir, p1Spinor]

private theorem c3a_ft2RayBase_hat (i : K5Chart) (w : P9Pt) :
    ft2RayBase i w (p1Hat (!i.2), p1Hat (!i.1)) = 0 := by
  rw [c3a_ft2RayBase_eq_hitBase]; simp [hitBase]

private theorem c3a_p59ChartToPhysical_flat (i : K5Chart) (w : P9Pt) :
    p59ChartToPhysical (!i.2, !i.1) (ft2RayBase i w) (ft2RayDir i w) =
      generationFlatToPhysical w := by
  funext q; rcases i with ⟨i1, i2⟩
  cases i1 <;> cases i2 <;> fin_cases q <;>
    simp [p59ChartToPhysical, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign,
      generationFlatToPhysical, p1Hat, p1Other] <;> ring

private theorem c3a_generationFlatFrom_to (w : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical w) = w := by
  funext q; fin_cases q <;> simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem c3a_generationFlatTo_from (w : P9Pt) :
    generationFlatToPhysical (generationFlatFromPhysical w) = w := by
  funext q; fin_cases q <;> simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem c3a_hitBase_p59ChartToPhysical (c : Bool × Bool) (y u : MPt)
    (hy : y (p1Hat c.1, p1Hat c.2) = 0) :
    hitBase c (p59ChartToPhysical c y u) = y := by
  funext a; rcases c with ⟨c1, c2⟩; rcases a with ⟨a1, a2⟩
  cases c1 <;> cases c2 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp_all [hitBase, p59ChartToPhysical, p1Hat, p1Other]

private theorem c3a_p59ChartToPhysical_smul (c : Bool × Bool) (y u : MPt) {a : ℂ} (ha : a ≠ 0) :
    p59ChartToPhysical c y (a • u) = p59ChartToPhysical c y u := by
  funext q; fin_cases q <;> simp [p59ChartToPhysical, Pi.smul_apply, smul_eq_mul]
  · rw [mul_div_mul_left _ _ ha]
  · rw [mul_div_mul_left _ _ ha]

private theorem c3a_p59ChartToPhysical_canonDir (c : Bool × Bool) (w : P9Pt) :
    p59ChartToPhysical c (hitBase c w) (nullDir c (hitDir w)) = w := by
  funext q; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases q <;>
    simp [p59ChartToPhysical, hitBase, nullDir, hitDir, p1Spinor, p1Hat, p1Other]

private theorem c3a_dotProduct_mulVec_adj {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem c3a_metricPair_pullback_mat {ι : Type*} [Fintype ι]
    (J M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    dotProduct (J.mulVec u) (M.mulVec (J.mulVec v)) =
      dotProduct u ((J.transpose * M * J).mulVec v) := by
  rw [c3a_dotProduct_mulVec_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem c3a_metricPair_flat_chart (c : Bool × Bool) (u : MPt) :
    metricPair FixedTangent.metric u u =
      (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) *
        (u (p1Hat c.1, p1Hat c.2) * u (p1Other c.1, p1Other c.2) -
          u (p1Other c.1, p1Hat c.2) * u (p1Hat c.1, p1Other c.2)) := by
  have hq : metricPair FixedTangent.metric u u =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * u b := by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hq, FixedTangent.quadratic_normalization]
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> simp [p1Hat, p1Other] <;> ring

private theorem c3a_null_vec_eq_smul_nullDir (c : Bool × Bool) (y u : MPt)
    (hnull : metricPair FixedTangent.metric u u = 0)
    (hv : u (p1Hat c.1, p1Hat c.2) ≠ 0) :
    u = u (p1Hat c.1, p1Hat c.2) • nullDir c (hitDir (p59ChartToPhysical c y u)) := by
  have hdet : u (p1Hat c.1, p1Hat c.2) * u (p1Other c.1, p1Other c.2) =
      u (p1Other c.1, p1Hat c.2) * u (p1Hat c.1, p1Other c.2) := by
    rw [c3a_metricPair_flat_chart c u] at hnull
    have hc : (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) ≠ 0 := by split_ifs <;> norm_num
    exact sub_eq_zero.1 ((mul_eq_zero.1 hnull).resolve_left hc)
  funext ⟨a1, a2⟩
  by_cases h1 : a1 = p1Hat c.1 <;> by_cases h2 : a2 = p1Hat c.2
  · subst h1; subst h2
    simp [nullDir, p1Spinor]
  · have ha2 := c3a_eq_p1Other_of_ne_hat c.2 h2
    subst h1; subst ha2
    have h4 : p59ChartToPhysical c y u 4 = u (p1Hat c.1, p1Other c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h4, p1Spinor,
      ↓reduceIte, c3a_p1Other_ne_hat, one_mul, mul_div_cancel₀ _ hv]
  · have ha1 := c3a_eq_p1Other_of_ne_hat c.1 h1
    subst ha1; subst h2
    have h3 : p59ChartToPhysical c y u 3 = u (p1Other c.1, p1Hat c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h3, p1Spinor,
      ↓reduceIte, c3a_p1Other_ne_hat, mul_one, mul_div_cancel₀ _ hv]
  · have ha1 := c3a_eq_p1Other_of_ne_hat c.1 h1
    have ha2 := c3a_eq_p1Other_of_ne_hat c.2 h2
    subst ha1; subst ha2
    have h3 : p59ChartToPhysical c y u 3 = u (p1Other c.1, p1Hat c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    have h4 : p59ChartToPhysical c y u 4 = u (p1Hat c.1, p1Other c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h3, h4, p1Spinor,
      c3a_p1Other_ne_hat, ↓reduceIte]
    field_simp [hv]
    linear_combination hdet

private theorem c3a_metricPair_orthonormal {m F : Matrix Index Index ℂ} {v : MPt}
    (hF : F.transpose * m * F = FixedTangent.metric) (hdet : F.det ≠ 0) :
    metricPair FixedTangent.metric (F⁻¹.mulVec v) (F⁻¹.mulVec v) = metricPair m v v := by
  have hmul : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.2 hdet)
  have hv : F.mulVec (F⁻¹.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  unfold metricPair
  rw [← hF, ← c3a_metricPair_pullback_mat, hv]

private theorem c3a_metricPair_pullback_eq {χ : MPt → MPt} {g : MetricField} {x v : MPt} :
    metricPair (ActualNonlinearMetricPullback.pullback χ g x) v v =
      metricPair (g (χ x)) (fderiv ℂ χ x v) (fderiv ℂ χ x v) := by
  have hfv : fderiv ℂ χ x v = (ActualNonlinearMetricPullback.jacobian χ x).mulVec v := by
    funext a
    rw [c3a_fderiv_vec_expand]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      ActualNonlinearMetricPullback.jacobian]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hfv]
  exact (c3a_metricPair_pullback_mat (ActualNonlinearMetricPullback.jacobian χ x) (g (χ x)) v v).symm

private theorem c3a_null_vec_jet_eq_smul_nullDir (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (c : Bool × Bool) (y u : ℂ → MPt)
    (hu : ∀ a, AnalyticAt ℂ (fun ε => u ε a) 0)
    (hv0 : u 0 (p1Hat c.1, p1Hat c.2) ≠ 0)
    (hnull : jetTrunc N (fun ε => metricPair FixedTangent.metric (u ε) (u ε)) = 0)
    (a : Index) :
    jetTrunc N (fun ε => u ε a) =
      jetTrunc N (fun ε => u ε (p1Hat c.1, p1Hat c.2) *
        nullDir c (hitDir (p59ChartToPhysical c (y ε) (u ε))) a) := by
  let v : ℂ → ℂ := fun ε => u ε (p1Hat c.1, p1Hat c.2)
  let p1 : ℂ → ℂ := fun ε => u ε (p1Other c.1, p1Hat c.2)
  let p2 : ℂ → ℂ := fun ε => u ε (p1Hat c.1, p1Other c.2)
  let p3 : ℂ → ℂ := fun ε => u ε (p1Other c.1, p1Other c.2)
  have hv_an : AnalyticAt ℂ v 0 := hu _
  have hp1_an : AnalyticAt ℂ p1 0 := hu _
  have hp2_an : AnalyticAt ℂ p2 0 := hu _
  have hp3_an : AnalyticAt ℂ p3 0 := hu _
  have hdet : jetTrunc N (fun ε => v ε * p3 ε) = jetTrunc N (fun ε => p1 ε * p2 ε) := by
    have hq : (fun ε => metricPair FixedTangent.metric (u ε) (u ε)) =
        fun ε => (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) * (v ε * p3 ε - p1 ε * p2 ε) :=
      funext fun ε => c3a_metricPair_flat_chart c (u ε)
    rw [hq, c3a_jt_mul jetCalc N analyticAt_const ((hv_an.fun_mul hp3_an).fun_sub (hp1_an.fun_mul hp2_an))] at hnull
    have hc : (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) ≠ 0 := by split_ifs <;> norm_num
    have hzero : jetTrunc N (fun ε => v ε * p3 ε - p1 ε * p2 ε) = 0 := by
      have h1 := congrArg (jetTrunc N (fun _ => (2 * (if c.1 = c.2 then (1 : ℂ) else -1))⁻¹) * ·) hnull
      simp only [mul_zero, ← mul_assoc] at h1
      rw [← c3a_jt_mul jetCalc N analyticAt_const analyticAt_const] at h1
      simp only [inv_mul_cancel₀ hc, c3a_jt_one jetCalc N, one_mul] at h1
      exact h1
    rw [c3a_jt_sub jetCalc N (hv_an.fun_mul hp3_an) (hp1_an.fun_mul hp2_an)] at hzero
    exact sub_eq_zero.1 hzero
  have hp3_eq : jetTrunc N p3 = jetTrunc N (fun ε => v ε * ((p1 ε / v ε) * (p2 ε / v ε))) := by
    have hinv := (c3a_jt_inv_mul jetCalc N hv_an hv0).1
    have hmul : jetTrunc N v * jetTrunc N p3 = jetTrunc N p1 * jetTrunc N p2 := by
      rw [← c3a_jt_mul jetCalc N hv_an hp3_an, ← c3a_jt_mul jetCalc N hp1_an hp2_an]; exact hdet
    have hstep : jetTrunc N p3 = jetTrunc N (fun ε => (v ε)⁻¹) * (jetTrunc N p1 * jetTrunc N p2) := by
      rw [← hmul, ← mul_assoc, hinv, one_mul]
    rw [hstep]
    have h1 : AnalyticAt ℂ (fun ε => p1 ε / v ε) 0 := hp1_an.fun_div hv_an hv0
    have h2 : AnalyticAt ℂ (fun ε => p2 ε / v ε) 0 := hp2_an.fun_div hv_an hv0
    rw [c3a_jt_mul jetCalc N hv_an (h1.fun_mul h2), c3a_jt_mul jetCalc N h1 h2,
      c3a_jt_div jetCalc N hp1_an hv_an hv0, c3a_jt_div jetCalc N hp2_an hv_an hv0]
    have hinv2 := (c3a_jt_inv_mul jetCalc N hv_an hv0).2
    calc jetTrunc N (fun ε => (v ε)⁻¹) * (jetTrunc N p1 * jetTrunc N p2)
        = (jetTrunc N v * jetTrunc N (fun ε => (v ε)⁻¹)) *
            (jetTrunc N p1 * jetTrunc N (fun ε => (v ε)⁻¹) * jetTrunc N p2) := by
          rw [hinv2, one_mul]; ring
      _ = jetTrunc N v * (jetTrunc N p1 * jetTrunc N (fun ε => (v ε)⁻¹) *
            (jetTrunc N p2 * jetTrunc N (fun ε => (v ε)⁻¹))) := by ring
  rcases a with ⟨a1, a2⟩
  by_cases h1 : a1 = p1Hat c.1 <;> by_cases h2 : a2 = p1Hat c.2
  · subst h1; subst h2
    simp [nullDir, p1Spinor]
  · have ha2 := c3a_eq_p1Other_of_ne_hat c.2 h2
    subst h1; subst ha2
    refine c3a_jt_congr jetCalc N ?_
    filter_upwards [hv_an.continuousAt.eventually_ne hv0] with ε hε
    simp only [nullDir, hitDir, p59ChartToPhysical, p1Spinor, ↓reduceIte, c3a_p1Other_ne_hat, one_mul]
    exact (mul_div_cancel₀ _ hε).symm
  · have ha1 := c3a_eq_p1Other_of_ne_hat c.1 h1
    subst ha1; subst h2
    refine c3a_jt_congr jetCalc N ?_
    filter_upwards [hv_an.continuousAt.eventually_ne hv0] with ε hε
    simp only [nullDir, hitDir, p59ChartToPhysical, p1Spinor, ↓reduceIte, c3a_p1Other_ne_hat, mul_one]
    exact (mul_div_cancel₀ _ hε).symm
  · have ha1 := c3a_eq_p1Other_of_ne_hat c.1 h1
    have ha2 := c3a_eq_p1Other_of_ne_hat c.2 h2
    subst ha1; subst ha2
    have h3 : ∀ ε, p59ChartToPhysical c (y ε) (u ε) 3 = u ε (p1Other c.1, p1Hat c.2) / u ε (p1Hat c.1, p1Hat c.2) := fun _ => rfl
    have h4 : ∀ ε, p59ChartToPhysical c (y ε) (u ε) 4 = u ε (p1Hat c.1, p1Other c.2) / u ε (p1Hat c.1, p1Hat c.2) := fun _ => rfl
    simpa only [nullDir, hitDir, h3, h4, p1Spinor, c3a_p1Other_ne_hat, ↓reduceIte] using hp3_eq

private theorem c3a_closure_k5Tube_subset {δ_sm δ_big R_sm R_big : ℝ}
    (hδ : δ_sm < δ_big) (hR : R_sm < R_big) :
    closure (k5Tube δ_sm R_sm) ⊆ k5Tube δ_big R_big := by
  have hcl : k5Tube δ_sm R_sm ⊆ {x : P9Pt | ‖x 0‖ ≤ δ_sm ∧ ‖x 1‖ ≤ δ_sm ∧ ‖x 3‖ ≤ δ_sm ∧
      ‖x 2‖ ≤ R_sm ∧ ‖x 4‖ ≤ R_sm} := fun x hx =>
    ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.le⟩
  have hclosed : IsClosed {x : P9Pt | ‖x 0‖ ≤ δ_sm ∧ ‖x 1‖ ≤ δ_sm ∧ ‖x 3‖ ≤ δ_sm ∧
      ‖x 2‖ ≤ R_sm ∧ ‖x 4‖ ≤ R_sm} :=
    (isClosed_le (continuous_apply 0).norm continuous_const).inter
      ((isClosed_le (continuous_apply 1).norm continuous_const).inter
        ((isClosed_le (continuous_apply 3).norm continuous_const).inter
          ((isClosed_le (continuous_apply 2).norm continuous_const).inter
            (isClosed_le (continuous_apply 4).norm continuous_const))))
  intro x hx
  have hle := closure_minimal hcl hclosed hx
  exact ⟨hle.1.trans_lt hδ, hle.2.1.trans_lt hδ, hle.2.2.1.trans_lt hδ,
    hle.2.2.2.1.trans_lt hR, hle.2.2.2.2.trans_lt hR⟩

private theorem c3a_isCompact_closure_k5Tube {δ R : ℝ} : IsCompact (closure (k5Tube δ R)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : P9Pt)]
  refine ⟨max (max δ R) 0, closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro q; fin_cases q
  · exact hx.1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hx.2.1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hx.2.2.2.1.le.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hx.2.2.1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hx.2.2.2.2.le.trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem c3a_k5Tube_convex {δ R : ℝ} : Convex ℝ (k5Tube δ R) := by
  intro x hx y hy a b ha hb hab
  have h1 : ∀ (q : Fin 5) (r : ℝ), ‖x q‖ < r → ‖y q‖ < r → ‖(a • x + b • y) q‖ < r := by
    intro q r hxq hyq
    simp only [Pi.add_apply, Pi.smul_apply]
    calc ‖(a : ℂ) * x q + (b : ℂ) * y q‖
        ≤ ‖(a : ℂ) * x q‖ + ‖(b : ℂ) * y q‖ := norm_add_le _ _
      _ = a * ‖x q‖ + b * ‖y q‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          by_cases ha0 : a = 0
          · subst ha0; simp only [zero_add] at hab; subst hab; simp [hyq]
          · by_cases hb0 : b = 0
            · subst hb0; simp only [add_zero] at hab; subst hab; simp [hxq]
            · exact add_lt_add (mul_lt_mul_of_pos_left hxq (lt_of_le_of_ne ha (Ne.symm ha0)))
                (mul_lt_mul_of_pos_left hyq (lt_of_le_of_ne hb (Ne.symm hb0)))
      _ = r := by rw [← add_mul, hab, one_mul]
  exact ⟨h1 0 δ hx.1 hy.1, h1 1 δ hx.2.1 hy.2.1, h1 3 δ hx.2.2.1 hy.2.2.1,
    h1 2 R hx.2.2.2.1 hy.2.2.2.1, h1 4 R hx.2.2.2.2 hy.2.2.2.2⟩

private theorem c3a_k5Tube_isOpen {δ R : ℝ} : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply 0).norm continuous_const).inter
    ((isOpen_lt (continuous_apply 1).norm continuous_const).inter
      ((isOpen_lt (continuous_apply 3).norm continuous_const).inter
        ((isOpen_lt (continuous_apply 2).norm continuous_const).inter
          (isOpen_lt (continuous_apply 4).norm continuous_const))))

private theorem c3a_canonChart_isOpen {r : ℝ} {c : Bool × Bool} : IsOpen (canonChart r c) := by
  have hhb : Continuous (hitBase c) := continuous_pi fun a => by
    unfold hitBase; split_ifs
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  exact (isOpen_lt hhb.norm continuous_const).inter
    ((isOpen_lt (continuous_apply 3).norm continuous_const).inter
      (isOpen_lt (continuous_apply 4).norm continuous_const))

/-! ### Part 3: Legendre contact identity on `k5Jet1` -/

private theorem c3a_legendre_contact_identity
    {f : MPt → K5Dir → ℂ} {Q : MPt → K5Dir} {x : MPt}
    (hf : AnalyticAt ℂ (fun p : MPt × K5Dir => f p.1 p.2) (x, Q x))
    (hQ : AnalyticAt ℂ Q x) (v : MPt) :
    k5Alpha (k5Jet1 (f x) (Q x))
      (fderiv ℂ (fun y => k5Jet1 (f y) (Q y)) x v) =
      fderiv ℂ (fun y => f y (Q x)) x v := by
  let f0 : MPt → ℂ := fun y => f y (Q y)
  let p0 : MPt → ℂ := fun y => fderiv ℂ (f y) (Q y) (Pi.single 0 1)
  let p1 : MPt → ℂ := fun y => fderiv ℂ (f y) (Q y) (Pi.single 1 1)
  let q0 : MPt → ℂ := fun y => Q y 0
  let q1 : MPt → ℂ := fun y => Q y 1
  have hQ0 : DifferentiableAt ℂ q0 x := ((c3a_proj_an (0 : Fin 2)).comp hQ).differentiableAt
  have hQ1 : DifferentiableAt ℂ q1 x := ((c3a_proj_an (1 : Fin 2)).comp hQ).differentiableAt
  have hp_an : ∀ s : Fin 2, AnalyticAt ℂ (fun p : MPt × K5Dir => fderiv ℂ (f p.1) p.2 (Pi.single s 1)) (x, Q x) := fun s => by
    refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), (Pi.single s 1 : K5Dir))).analyticAt _).comp hf.fderiv).congr ?_
    filter_upwards [hf.eventually_analyticAt] with p hp
    have hline : HasFDerivAt (fun q : K5Dir => (p.1, q))
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := HasFDerivAt.comp p.2 hp.differentiableAt.hasFDerivAt hline
    exact (congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single s 1)) hcomp.fderiv).symm
  have hp0 : DifferentiableAt ℂ p0 x := (c3a_comp (hp_an 0) (analyticAt_id.prod hQ) rfl).differentiableAt
  have hp1 : DifferentiableAt ℂ p1 x := (c3a_comp (hp_an 1) (analyticAt_id.prod hQ) rfl).differentiableAt
  have hf0_d : HasFDerivAt f0
      ((fderiv ℂ (fun p : MPt × K5Dir => f p.1 p.2) (x, Q x)).comp
        ((ContinuousLinearMap.id ℂ MPt).prod (fderiv ℂ Q x))) x := by
    have hpair : HasFDerivAt (fun y : MPt => (y, Q y))
        ((ContinuousLinearMap.id ℂ MPt).prod (fderiv ℂ Q x)) x :=
      (hasFDerivAt_id (𝕜 := ℂ) x).prodMk hQ.differentiableAt.hasFDerivAt
    exact hf.differentiableAt.hasFDerivAt.comp x hpair
  have hf0_val : fderiv ℂ f0 x v =
      fderiv ℂ (fun y => f y (Q x)) x v +
        fderiv ℂ q0 x v * p0 x + fderiv ℂ q1 x v * p1 x := by
    rw [hf0_d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    have hsplit : (v, fderiv ℂ Q x v) =
        (v, (0 : K5Dir)) + fderiv ℂ Q x v 0 • ((0 : MPt), (Pi.single 0 1 : K5Dir)) +
          fderiv ℂ Q x v 1 • ((0 : MPt), (Pi.single 1 1 : K5Dir)) := by
      apply Prod.ext
      · simp
      · funext a; fin_cases a <;> simp
    rw [hsplit, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : fderiv ℂ (fun p : MPt × K5Dir => f p.1 p.2) (x, Q x) (v, 0) =
        fderiv ℂ (fun y => f y (Q x)) x v := by
      have hline : HasFDerivAt (fun y : MPt => (y, Q x))
          ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const (Q x) x)
      have hc := HasFDerivAt.comp x hf.differentiableAt.hasFDerivAt hline
      exact (congrArg (fun L : MPt →L[ℂ] ℂ => L v) hc.fderiv).symm
    have h2 : ∀ s : Fin 2, fderiv ℂ (fun p : MPt × K5Dir => f p.1 p.2) (x, Q x) (0, Pi.single s 1) =
        fderiv ℂ (f x) (Q x) (Pi.single s 1) := fun s => by
      have hline : HasFDerivAt (fun q : K5Dir => (x, q))
          ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)) (Q x) :=
        (hasFDerivAt_const x (Q x)).prodMk (hasFDerivAt_id (Q x))
      have hc := HasFDerivAt.comp (Q x) hf.differentiableAt.hasFDerivAt hline
      exact (congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single s 1)) hc.fderiv).symm
    rw [h1, h2 0, h2 1, c3a_fderiv_apply hQ.differentiableAt 0, c3a_fderiv_apply hQ.differentiableAt 1]
  have hJ_d : DifferentiableAt ℂ (fun y => k5Jet1 (f y) (Q y)) x := by
    rw [differentiableAt_pi]
    intro m; fin_cases m
    · exact hf0_d.differentiableAt.fun_sub (hQ0.fun_mul hp0)
    · exact hp0
    · exact hQ0
    · exact hp1.fun_neg
    · exact hQ1
  have hd0 : fderiv ℂ (fun y => k5Jet1 (f y) (Q y) 0) x v =
      fderiv ℂ f0 x v - (fderiv ℂ q0 x v * p0 x + q0 x * fderiv ℂ p0 x v) := by
    have hm : HasFDerivAt (fun y => q0 y * p0 y)
        (q0 x • fderiv ℂ p0 x + p0 x • fderiv ℂ q0 x) x :=
      hQ0.hasFDerivAt.fun_mul hp0.hasFDerivAt
    have hs := hf0_d.differentiableAt.hasFDerivAt.fun_sub hm
    have hval := congrArg (fun L : MPt →L[ℂ] ℂ => L v) hs.fderiv
    simpa [k5Jet1, f0, q0, p0, smul_eq_mul, add_comm, mul_comm] using hval
  have hd1 : fderiv ℂ (fun y => k5Jet1 (f y) (Q y) 1) x v = fderiv ℂ p0 x v := rfl
  have hd4 : fderiv ℂ (fun y => k5Jet1 (f y) (Q y) 4) x v = fderiv ℂ q1 x v := rfl
  unfold k5Alpha
  rw [← c3a_fderiv_apply hJ_d 0, ← c3a_fderiv_apply hJ_d 1, ← c3a_fderiv_apply hJ_d 4,
    hd0, hd1, hd4, hf0_val]
  simp only [k5Jet1, Matrix.cons_val, Fin.isValue, q0, q1, p0, p1]
  ring

/-! ### Part 4: Constructing the 6 fields on `k5Tube δ_mid R_mid` -/

private theorem c3a_construct_physicalHitTime
    (compInv : T_6_2_compact_parameter_inverse)
    (P : GenerationPresentation) (R : SourceStageReadout)
    (η ρ₀ R_hit δ_big R_big δ_mid R_mid ρ_ray : ℝ)
    (toNormal : ℂ → MPt → MPt)
    (hP : IsGenerationPresentation P)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray)
    (hδlt : δ_mid < δ_big) (hRlt : R_mid < R_big)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < R_hit ∧
      (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i w t = ft2RayPoint i w t))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (htoNormal_0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, toNormal 0 x = x) :
    ∃ physicalHitTime : ℂ → K5Chart → P9Pt → ℂ,
      ∀ i, ∀ w ∈ closure (k5Tube δ_mid R_mid),
        AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
        physicalHitTime 0 i w = 0 ∧
        ∀ᶠ v : ℂ × P9Pt in 𝓝 (0, w),
          toNormal v.1 (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))
            (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2) = 0 := by
  have hKsub : closure (k5Tube δ_mid R_mid) ⊆ k5Tube δ_big R_big := c3a_closure_k5Tube_subset hδlt hRlt
  have hKcomp : IsCompact (closure (k5Tube δ_mid R_mid)) := c3a_isCompact_closure_k5Tube
  have hper : ∀ i : K5Chart, ∃ tHit : ℂ → P9Pt → ℂ,
      ∀ w ∈ closure (k5Tube δ_mid R_mid),
        AnalyticAt ℂ (fun v : ℂ × P9Pt => tHit v.1 v.2) (0, w) ∧
        tHit 0 w = 0 ∧
        ∀ᶠ v : ℂ × P9Pt in 𝓝 (0, w),
          toNormal v.1 (R.lift.rayPoint v.1 i v.2 (tHit v.1 v.2))
            (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2) = 0 := by
    intro i
    let c := P.physicalChart i
    have hc_eq : c = (!i.2, !i.1) := hP.2.2.2.1 i
    let Cset : Set ((ℂ × P9Pt) × ℂ) := (({(0 : ℂ)} ×ˢ closure (k5Tube δ_mid R_mid)) ×ˢ {(0 : ℂ)})
    let A : (ℂ × P9Pt) × ℂ → ℂ := fun q =>
      toNormal q.1.1 (R.lift.rayPoint q.1.1 i q.1.2 q.2) (p1Hat c.1, p1Hat c.2)
    have hCcomp : IsCompact Cset := (isCompact_singleton.prod hKcomp).prod isCompact_singleton
    have hA0 : ∀ w ∈ closure (k5Tube δ_mid R_mid), A ((0, w), 0) = 0 := by
      intro w hw
      have hwB := hBig i w (hKsub hw)
      have hmem : ft2RayBase i w ∈ Metric.ball (0 : MPt) ρ₀ := c3a_mem_ball_zero.2 (hwB.2.2.1.trans hRρ)
      simp only [A, hwB.2.1, htoNormal_0 _ hmem, hc_eq]
      exact c3a_ft2RayBase_hat i w
    have hinj : InjOn (fun q : (ℂ × P9Pt) × ℂ => (q.1, A q)) Cset := by
      intro q1 hq1 q2 hq2 heq
      exact Prod.ext (Prod.ext_iff.1 heq).1
        ((mem_singleton_iff.1 hq1.2).trans (mem_singleton_iff.1 hq2.2).symm)
    have hAn : ∀ q ∈ Cset, AnalyticAt ℂ A q := by
      intro q hq
      rcases q with ⟨⟨ε, w⟩, t⟩
      have hε : ε = 0 := mem_singleton_iff.1 hq.1.1
      have ht : t = 0 := mem_singleton_iff.1 hq.2
      subst hε; subst ht
      have hwB := hBig i w (hKsub hq.1.2)
      have hray : AnalyticAt ℂ (fun u : (ℂ × P9Pt) × ℂ => R.lift.rayPoint u.1.1 i u.1.2 u.2) ((0, w), 0) :=
        AnalyticAt.pi fun b =>
          c3a_comp (hwB.1 b) ((analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
      have hmem : ((0 : ℂ), ft2RayBase i w) ∈ Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀ :=
        ⟨Metric.mem_ball_self hη, c3a_mem_ball_zero.2 (hwB.2.2.1.trans hRρ)⟩
      exact (c3a_proj_an (p1Hat c.1, p1Hat c.2)).comp
        (c3a_comp (htoNormal_an _ hmem) ((analyticAt_fst.comp analyticAt_fst).prod hray) (by simp [hwB.2.1]))
    have hderiv : ∀ q ∈ Cset, ∃ L : ℂ ≃L[ℂ] ℂ,
        HasFDerivAt (fun t => A (q.1, t)) (L : ℂ →L[ℂ] ℂ) q.2 := by
      intro q hq
      rcases q with ⟨⟨ε, w⟩, t⟩
      have hε : ε = 0 := mem_singleton_iff.1 hq.1.1
      have ht : t = 0 := mem_singleton_iff.1 hq.2
      subst hε; subst ht
      have hwB := hBig i w (hKsub hq.1.2)
      obtain ⟨L, hL⟩ := c3a_scale_cle (c3a_ft2Sign_ne_zero i)
      refine ⟨L, ?_⟩
      have hev : (fun τ : ℂ => A ((0, w), τ)) =ᶠ[𝓝 (0 : ℂ)] fun τ => τ * ft2Sign i := by
        have hcont : ContinuousAt (fun τ : ℂ => ft2RayPoint i w τ) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hmem0 : ft2RayPoint i w 0 ∈ Metric.ball (0 : MPt) ρ₀ := by
          simp only [ft2RayPoint, zero_smul, add_zero]
          exact c3a_mem_ball_zero.2 (hwB.2.2.1.trans hRρ)
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρray,
          hcont.eventually (Metric.isOpen_ball.mem_nhds hmem0)] with τ hτ1 hτ2
        have hτ2' : ft2RayPoint i w τ ∈ Metric.ball (0 : MPt) ρ₀ := hτ2
        dsimp only [A]
        rw [hwB.2.2.2 τ hτ1, htoNormal_0 _ hτ2', hc_eq]
        simp only [ft2RayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          c3a_ft2RayBase_hat, c3a_ft2RayDir_hat, zero_add]
      have hd : HasDerivAt (fun τ : ℂ => τ * ft2Sign i) (ft2Sign i) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const (ft2Sign i)
      convert (hd.congr_of_eventuallyEq hev).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun u => by simp [hL u, smul_eq_mul, mul_comm]
    obtain ⟨_, V, J, _, hCU, hVo, hHV, _, hJH, hAJ, hJan⟩ := compInv A Cset hCcomp hinj hAn hderiv
    refine ⟨fun ε w => J ((ε, w), 0), ?_⟩
    intro w hw
    have hqC : ((0, w), (0 : ℂ)) ∈ Cset := ⟨⟨rfl, hw⟩, rfl⟩
    have hV0 : ((0, w), (0 : ℂ)) ∈ V := by
      have := hHV ⟨((0, w), 0), hqC, rfl⟩; simpa [hA0 w hw] using this
    refine ⟨c3a_comp (hJan _ hV0) (analyticAt_id.prod analyticAt_const) rfl, ?_, ?_⟩
    · simpa [hA0 w hw] using hJH _ (hCU hqC)
    · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hVo.mem_nhds hV0)] with v hv
      exact hAJ (v, 0) hv
  choose tHit htHit using hper
  exact ⟨fun ε i w => tHit i ε w, htHit⟩

private theorem c3a_construct_chartToSource
    (compInv : T_6_2_compact_parameter_inverse)
    (δ_sm δ_mid R_sm R_mid : ℝ)
    (hδ : δ_sm < δ_mid) (hR : R_sm < R_mid)
    (chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt)
    (hAn : ∀ i, ∀ w ∈ k5Tube δ_mid R_mid,
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      chartToPhysical 0 i w = generationFlatToPhysical w) :
    ∃ chartToSource : ℂ → K5Chart → P9Pt → P9Pt,
      ∀ i, ∀ w ∈ closure (k5Tube δ_sm R_sm),
        ∀ᶠ ε in 𝓝 (0 : ℂ), chartToSource ε i (chartToPhysical ε i w) = w := by
  have hKsub : closure (k5Tube δ_sm R_sm) ⊆ k5Tube δ_mid R_mid := c3a_closure_k5Tube_subset hδ hR
  have hKcomp : IsCompact (closure (k5Tube δ_sm R_sm)) := c3a_isCompact_closure_k5Tube
  have hFlatDiff : ∀ w : P9Pt, DifferentiableAt ℂ generationFlatToPhysical w := fun w => by
    rw [differentiableAt_pi]; intro q; fin_cases q <;>
      simp [generationFlatToPhysical] <;> fun_prop
  have hFromDiff : ∀ w : P9Pt, DifferentiableAt ℂ generationFlatFromPhysical w := fun w => by
    rw [differentiableAt_pi]; intro q; fin_cases q <;>
      simp [generationFlatFromPhysical] <;> fun_prop
  have hper : ∀ i : K5Chart, ∃ invMap : ℂ → P9Pt → P9Pt,
      ∀ w ∈ closure (k5Tube δ_sm R_sm),
        ∀ᶠ ε in 𝓝 (0 : ℂ), invMap ε (chartToPhysical ε i w) = w := by
    intro i
    let Cset : Set (ℂ × P9Pt) := {(0 : ℂ)} ×ˢ closure (k5Tube δ_sm R_sm)
    let A : ℂ × P9Pt → P9Pt := fun v => chartToPhysical v.1 i v.2
    have hCcomp : IsCompact Cset := isCompact_singleton.prod hKcomp
    have hinj : InjOn (fun v : ℂ × P9Pt => (v.1, A v)) Cset := by
      intro v1 hv1 v2 hv2 heq
      have h1 : v1.1 = v2.1 := (Prod.ext_iff.1 heq).1
      have h2 : A v1 = A v2 := (Prod.ext_iff.1 heq).2
      have hv10 : v1.1 = 0 := mem_singleton_iff.1 hv1.1
      have hv20 : v2.1 = 0 := mem_singleton_iff.1 hv2.1
      have hw : generationFlatToPhysical v1.2 = generationFlatToPhysical v2.2 := by
        simpa [A, hv10, hv20, (hAn i v1.2 (hKsub hv1.2)).2, (hAn i v2.2 (hKsub hv2.2)).2] using h2
      have hw' : v1.2 = v2.2 := by
        simpa [c3a_generationFlatFrom_to] using congrArg generationFlatFromPhysical hw
      exact Prod.ext h1 hw'
    have hAnC : ∀ v ∈ Cset, AnalyticAt ℂ A v := by
      intro v hv; rcases v with ⟨ε, w⟩
      have hε : ε = 0 := mem_singleton_iff.1 hv.1; subst hε
      exact AnalyticAt.pi (hAn i w (hKsub hv.2)).1
    have hderiv : ∀ v ∈ Cset, ∃ L : P9Pt ≃L[ℂ] P9Pt,
        HasFDerivAt (fun w => A (v.1, w)) (L : P9Pt →L[ℂ] P9Pt) v.2 := by
      intro v hv; rcases v with ⟨ε, w⟩
      have hε : ε = 0 := mem_singleton_iff.1 hv.1; subst hε
      have hw_mid : w ∈ k5Tube δ_mid R_mid := hKsub hv.2
      have hev : (fun x => A (0, x)) =ᶠ[𝓝 w] generationFlatToPhysical :=
        Filter.eventually_of_mem (c3a_k5Tube_isOpen.mem_nhds hw_mid) fun x hx => (hAn i x hx).2
      let D1 := fderiv ℂ generationFlatToPhysical w
      let D2 := fderiv ℂ generationFlatFromPhysical (generationFlatToPhysical w)
      have hL1 : D2.comp D1 = ContinuousLinearMap.id ℂ P9Pt := by
        have hcomp := (hFromDiff (generationFlatToPhysical w)).hasFDerivAt.comp w (hFlatDiff w).hasFDerivAt
        have hid : generationFlatFromPhysical ∘ generationFlatToPhysical = id := funext c3a_generationFlatFrom_to
        rw [hid] at hcomp; exact hcomp.unique (hasFDerivAt_id w)
      have hL2 : D1.comp D2 = ContinuousLinearMap.id ℂ P9Pt := by
        have h1 : HasFDerivAt generationFlatToPhysical D1 (generationFlatFromPhysical (generationFlatToPhysical w)) := by
          rw [c3a_generationFlatFrom_to]; exact (hFlatDiff w).hasFDerivAt
        have hcomp := h1.comp (generationFlatToPhysical w) (hFromDiff (generationFlatToPhysical w)).hasFDerivAt
        have hid : generationFlatToPhysical ∘ generationFlatFromPhysical = id := funext c3a_generationFlatTo_from
        rw [hid] at hcomp; exact hcomp.unique (hasFDerivAt_id _)
      let L : P9Pt ≃L[ℂ] P9Pt :=
        { toFun := D1
          invFun := D2
          map_add' := D1.map_add
          map_smul' := D1.map_smul
          left_inv := fun u => congrArg (fun T : P9Pt →L[ℂ] P9Pt => T u) hL1
          right_inv := fun u => congrArg (fun T : P9Pt →L[ℂ] P9Pt => T u) hL2
          continuous_toFun := D1.continuous
          continuous_invFun := D2.continuous }
      have hLeq : (L : P9Pt →L[ℂ] P9Pt) = D1 := ContinuousLinearMap.ext fun _ => rfl
      refine ⟨L, ?_⟩
      rw [hLeq]
      exact (hFlatDiff w).hasFDerivAt.congr_of_eventuallyEq hev
    obtain ⟨U, _, J, hUo, hCU, _, _, _, hJH, _, _⟩ := compInv A Cset hCcomp hinj hAnC hderiv
    refine ⟨fun ε w' => J (ε, w'), ?_⟩
    intro w hw
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hUo.mem_nhds (hCU ⟨rfl, hw⟩))] with ε hε
    exact hJH (ε, w) hε
  choose invMap hinv using hper
  exact ⟨fun ε i w' => invMap i ε w', hinv⟩

private theorem c3a_fund_01_zero_on_tube (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout} {δ_sm R_sm : ℝ}
    (hC : IsFiniteContactStage C) (hTr : IsSourceSelectedTractor Λ C R)
    (hδsm : 0 < δ_sm) (hRsm : 1 < R_sm)
    (hBig_f : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 i v.2.2 v.2.1 0 1) (0, w, 0))
    (hDens0 : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm, sourceRayDensity R.lift 0 i w 0 = 1) :
    ∀ i, ∀ w ∈ k5Tube δ_sm R_sm, R.lift.fundamental 0 i 0 w 0 1 = 0 := by
  intro i
  obtain ⟨δ_c, R_c, hδc, hRc, hsub⟩ := hC.1
  let f : P9Pt → ℂ := fun w => R.lift.fundamental 0 i 0 w 0 1
  have hf_an : AnalyticOnNhd ℂ f (k5Tube δ_sm R_sm) := fun w hw =>
    c3a_comp (hBig_f i w hw) (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  have h0_mem : (0 : P9Pt) ∈ k5Tube δ_sm R_sm :=
    ⟨by simpa using hδsm, by simpa using hδsm, by simpa using hδsm,
     by simpa using zero_lt_one.trans hRsm, by simpa using zero_lt_one.trans hRsm⟩
  have h0_c : (0 : P9Pt) ∈ k5Tube (min δ_c δ_sm) (min R_c R_sm) := by
    have h1 : 0 < min δ_c δ_sm := lt_min hδc hδsm
    have h2 : 1 < min R_c R_sm := lt_min hRc hRsm
    exact ⟨by simpa using h1, by simpa using h1, by simpa using h1,
      by simpa using zero_lt_one.trans h2, by simpa using zero_lt_one.trans h2⟩
  have hzero_nhds : f =ᶠ[𝓝 (0 : P9Pt)] 0 := by
    refine Filter.eventually_of_mem (c3a_k5Tube_isOpen.mem_nhds h0_c) fun w hw => ?_
    have hwc : w ∈ C.chart i := hsub i ⟨lt_of_lt_of_le hw.1 (min_le_left _ _),
      lt_of_lt_of_le hw.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.1 (min_le_left _ _),
      lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
    have hwsm : w ∈ k5Tube δ_sm R_sm := ⟨lt_of_lt_of_le hw.1 (min_le_right _ _),
      lt_of_lt_of_le hw.2.1 (min_le_right _ _), lt_of_lt_of_le hw.2.2.1 (min_le_right _ _),
      lt_of_lt_of_le hw.2.2.2.1 (min_le_right _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_right _ _)⟩
    have hoff0 := c3a_jt_eval_zero_of_zero jetCalc N (hTr i w hwc).2.2.2.1
    simpa [sourceReadoutAffineOffset, generationAffineDisplacement, hDens0 i w hwsm, f] using hoff0
  intro w hw
  exact hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero c3a_k5Tube_convex.isPreconnected
    h0_mem hzero_nhds hw

private theorem c3a_affineOffset_flat (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ ρ_ray : ℝ} (hρray : 0 < ρ_ray)
    (hTr : IsSourceSelectedTractor Λ C R)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hray_in : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, sourceReadoutAffineOffset R 0 i z t = t := by
  let f : ℂ → ℂ := fun t => sourceReadoutAffineOffset R 0 i z t - t
  have htr := hTr i z hz
  have hoff_diff : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, DifferentiableAt ℂ (sourceReadoutAffineOffset R 0 i z) t := by
    intro t ht
    have htd := htr.2.2.2.2.2.2.2.2.2 t (hdom ht)
    have h0d := htr.2.2.2.2.2.2.2.2.2 0 htr.2.2.1
    exact ((c3a_slice_x (htd.2.1 0 1)).fun_div
      (analyticAt_const.fun_mul (c3a_slice_x htd.1)) (mul_ne_zero h0d.2.2.1 htd.2.2.1)).differentiableAt
  have hf_diff : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, DifferentiableAt ℂ f t := fun t ht =>
    (hoff_diff t ht).fun_sub differentiableAt_id
  have hf_deriv : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, deriv f t = 0 := by
    intro t ht
    have htd := htr.2.2.2.2.2.2.2.2.2 t (hdom ht)
    have hd0 := c3a_jt_eval_zero jetCalc N htd.2.2.2.2.2.1
    have hdens1 : sourceRayDensity R.lift 0 i z t = 1 := hDens0 _ (hray_in t ht)
    have hd1 : deriv (sourceReadoutAffineOffset R 0 i z) t = 1 := by rw [hd0, hdens1]; norm_num
    have hsubd : HasDerivAt (fun τ => sourceReadoutAffineOffset R 0 i z τ - τ)
        (deriv (sourceReadoutAffineOffset R 0 i z) t - 1) t :=
      (hoff_diff t ht).hasDerivAt.sub (hasDerivAt_id t)
    change deriv (fun τ => sourceReadoutAffineOffset R 0 i z τ - τ) t = 0
    rw [hsubd.deriv, hd1, sub_self]
  have hf0 : f 0 = 0 := by
    have h0 := c3a_jt_eval_zero_of_zero jetCalc N htr.2.2.2.1
    simp [f, h0]
  intro t ht
  have heq := c3a_jt_ball_const jetCalc hρray hf_diff hf_deriv t ht
  rw [hf0] at heq
  exact sub_eq_zero.1 heq

private theorem c3a_mid_fields_geom (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {P : GenerationPresentation} {R : SourceStageReadout}
    {η ρ₀ R_hit δ_big R_big δ_mid R_mid ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hη : 0 < η) (hRρ : R_hit < ρ₀)
    (hρray : 0 < ρ_ray) (hδlt : δ_mid < δ_big) (hRlt : R_mid < R_big)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < R_hit ∧
      (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i w t = ft2RayPoint i w t))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (htHit : ∀ i, ∀ w ∈ closure (k5Tube δ_mid R_mid),
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧ physicalHitTime 0 i w = 0)
    (i : K5Chart) (w : P9Pt) (hw : w ∈ k5Tube δ_mid R_mid) :
    let chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt := fun ε i w =>
      let t := physicalHitTime ε i w
      let y := toNormal ε (R.lift.rayPoint ε i w t)
      let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
      p59ChartToPhysical (P.physicalChart i) y ((F_hit ε y)⁻¹.mulVec v)
    let projectedVelocityScale : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
      let t := physicalHitTime ε i w
      let y := toNormal ε (R.lift.rayPoint ε i w t)
      let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
      ((F_hit ε y)⁻¹.mulVec v) (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => projectedVelocityScale v.1 i v.2) (0, w) ∧
    chartToPhysical 0 i w = generationFlatToPhysical w ∧
    projectedVelocityScale 0 i w = generationHilbertFrameSign i := by
  intro chartToPhysical projectedVelocityScale
  have hw_cl : w ∈ closure (k5Tube δ_mid R_mid) := subset_closure hw
  have hw_big : w ∈ k5Tube δ_big R_big := c3a_closure_k5Tube_subset hδlt hRlt hw_cl
  have hB := hBig i w hw_big
  have hT := htHit i w hw_cl
  have hbase_mem : ft2RayBase i w ∈ Metric.ball (0 : MPt) R_hit := c3a_mem_ball_zero.2 hB.2.2.1
  have hbase_ρ₀ : ft2RayBase i w ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le hbase_mem
  have hray_an : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2) b) (0, w) :=
    fun b => c3a_comp (hB.1 b) (analyticAt_fst.prod (analyticAt_snd.prod hT.1)) (by simp [hT.2])
  have hx0 : R.lift.rayPoint 0 i w (physicalHitTime 0 i w) = ft2RayBase i w := by rw [hT.2, hB.2.1]
  have hray_pi : AnalyticAt ℂ (fun v : ℂ × P9Pt => R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2)) (0, w) :=
    AnalyticAt.pi hray_an
  have hy_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => toNormal v.1 (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))) (0, w) :=
    c3a_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl hray_pi (by rw [hx0]; exact hbase_ρ₀)
  have hy0 : toNormal 0 (R.lift.rayPoint 0 i w (physicalHitTime 0 i w)) = ft2RayBase i w := by
    rw [hx0, (hg_off_0 _ hbase_ρ₀).2]
  have hray_re : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => R.lift.rayPoint q.1.1 i q.1.2 q.2) ((0, w), 0) :=
    AnalyticAt.pi fun c => c3a_comp (hB.1 c)
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have hdx_an : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      deriv (R.lift.rayPoint v.1 i v.2) (physicalHitTime v.1 i v.2) b) (0, w) := fun b =>
    c3a_comp (c3a_analyticAt_deriv_vec jetCalc hray_re b) (analyticAt_id.prod hT.1) (Prod.ext rfl hT.2)
  have hdx0 : deriv (R.lift.rayPoint 0 i w) (physicalHitTime 0 i w) = ft2RayDir i w := by
    rw [hT.2]
    have hev : R.lift.rayPoint 0 i w =ᶠ[𝓝 (0 : ℂ)] ft2RayPoint i w :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρray) hB.2.2.2
    have hd : HasDerivAt (ft2RayPoint i w) (ft2RayDir i w) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).smul_const (ft2RayDir i w)).const_add (ft2RayBase i w)
      rw [one_smul] at h1; exact h1
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hv_an : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      fderiv ℂ (toNormal v.1) (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))
        (deriv (R.lift.rayPoint v.1 i v.2) (physicalHitTime v.1 i v.2)) a) (0, w) :=
    c3a_analyticAt_toNormal_push jetCalc htoNormal_an hη analyticAt_fst rfl hray_pi (by rw [hx0]; exact hbase_ρ₀) hdx_an
  have hv0 : fderiv ℂ (toNormal 0) (R.lift.rayPoint 0 i w (physicalHitTime 0 i w))
      (deriv (R.lift.rayPoint 0 i w) (physicalHitTime 0 i w)) = ft2RayDir i w := by
    rw [hx0, hdx0]
    have hev : toNormal 0 =ᶠ[𝓝 (ft2RayBase i w)] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hbase_ρ₀) fun x hx => (hg_off_0 x hx).2
    have hd : fderiv ℂ (toNormal 0) (ft2RayBase i w) = ContinuousLinearMap.id ℂ MPt :=
      ((hasFDerivAt_id (ft2RayBase i w)).congr_of_eventuallyEq hev).fderiv
    simp [hd]
  have hF_an : ∀ a b, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      F_hit v.1 (toNormal v.1 (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))) a b) (0, w) :=
    c3a_analyticAt_Fhit_comp hF_hit_an hη analyticAt_fst rfl hy_an (by rw [hy0]; exact hB.2.2.1)
  have hFinv_an : ∀ a b, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      (F_hit v.1 (toNormal v.1 (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))))⁻¹ a b) (0, w) :=
    AnalyticMatrixInverse.analyticAt_inverse_component _ hF_an
      (by rw [hy0, hF_hit_0 _ hbase_mem, Matrix.det_one]; exact one_ne_zero)
  have hu_an : ∀ a, AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      ((F_hit v.1 (toNormal v.1 (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))))⁻¹.mulVec
        (fderiv ℂ (toNormal v.1) (R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2))
          (deriv (R.lift.rayPoint v.1 i v.2) (physicalHitTime v.1 i v.2)))) a) (0, w) :=
    c3a_analyticAt_mulVec hFinv_an hv_an
  have hu0 : (F_hit 0 (toNormal 0 (R.lift.rayPoint 0 i w (physicalHitTime 0 i w))))⁻¹.mulVec
      (fderiv ℂ (toNormal 0) (R.lift.rayPoint 0 i w (physicalHitTime 0 i w))
        (deriv (R.lift.rayPoint 0 i w) (physicalHitTime 0 i w))) = ft2RayDir i w := by
    rw [hy0, hF_hit_0 _ hbase_mem, inv_one, Matrix.one_mulVec, hv0]
  have hvscale0 : projectedVelocityScale 0 i w = generationHilbertFrameSign i := by
    change ((F_hit 0 _)⁻¹.mulVec _) _ = _
    rw [hu0, hP.2.2.2.1 i, c3a_ft2RayDir_hat]; rfl
  have hvscale0_ne : projectedVelocityScale 0 i w ≠ 0 := by rw [hvscale0]; exact c3a_sign_ne_zero i
  refine ⟨fun q => ?_, hu_an _, ?_, hvscale0⟩
  · fin_cases q
    · exact c3a_proj_comp (p1Other (P.physicalChart i).1, p1Hat (P.physicalChart i).2) hy_an
    · exact c3a_proj_comp (p1Hat (P.physicalChart i).1, p1Other (P.physicalChart i).2) hy_an
    · exact c3a_proj_comp (p1Other (P.physicalChart i).1, p1Other (P.physicalChart i).2) hy_an
    · exact (hu_an _).fun_div (hu_an _) hvscale0_ne
    · exact (hu_an _).fun_div (hu_an _) hvscale0_ne
  · change p59ChartToPhysical (P.physicalChart i) _ _ = _
    rw [hu0, hy0, hP.2.2.2.1 i, c3a_p59ChartToPhysical_flat]

private theorem c3a_mid_fields_props (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit δ_big R_big δ_mid R_mid rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P) (hR : IsSourceStageReadout C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hδlt : δ_mid < δ_big) (hRlt : R_mid < R_big)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < R_hit ∧
      (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
      (∀ q r : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 i v.2.2 v.2.1 q r) (0, w, 0)))
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (htHit : ∀ i, ∀ w ∈ closure (k5Tube δ_mid R_mid),
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧ physicalHitTime 0 i w = 0)
    (i : K5Chart) (w : P9Pt) (hw : w ∈ k5Tube δ_mid R_mid) :
    let chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt := fun ε i w =>
      let t := physicalHitTime ε i w
      let y := toNormal ε (R.lift.rayPoint ε i w t)
      let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
      p59ChartToPhysical (P.physicalChart i) y ((F_hit ε y)⁻¹.mulVec v)
    let projectedVelocityScale : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
      let t := physicalHitTime ε i w
      let y := toNormal ε (R.lift.rayPoint ε i w t)
      let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
      ((F_hit ε y)⁻¹.mulVec v) (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
    let affineSlope : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
      sourceRayDensity R.lift ε i w (physicalHitTime ε i w) ^ 2 * projectedVelocityScale ε i w
    let affineOrigin : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
      -sourceReadoutAffineOffset R ε i w (physicalHitTime ε i w) * affineSlope ε i w
    AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
    (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => projectedVelocityScale v.1 i v.2) (0, w) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
    physicalHitTime 0 i w = 0 ∧
    chartToPhysical 0 i w = generationFlatToPhysical w ∧
    projectedVelocityScale 0 i w = generationHilbertFrameSign i ∧
    affineSlope 0 i w = generationHilbertFrameSign i := by
  intro chartToPhysical projectedVelocityScale affineSlope affineOrigin
  have hG := c3a_mid_fields_geom jetCalc hP hη hRρ hρray hδlt hRlt
    (fun i' w' hw' => let h := hBig i' w' hw'; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    htoNormal_an hF_hit_an hg_off_0 hF_hit_0 htHit i w hw
  have hw_cl : w ∈ closure (k5Tube δ_mid R_mid) := subset_closure hw
  have hw_big : w ∈ k5Tube δ_big R_big := c3a_closure_k5Tube_subset hδlt hRlt hw_cl
  have hB := hBig i w hw_big
  have hT := htHit i w hw_cl
  have hbase_ρ₀ : ft2RayBase i w ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 hB.2.2.1)
  have hray_an : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => R.lift.rayPoint v.1 i v.2 (physicalHitTime v.1 i v.2) b) (0, w) :=
    fun b => c3a_comp (hB.1 b) (analyticAt_fst.prod (analyticAt_snd.prod hT.1)) (by simp [hT.2])
  have hx0 : R.lift.rayPoint 0 i w (physicalHitTime 0 i w) = ft2RayBase i w := by rw [hT.2, hB.2.1]
  have hdens_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => sourceRayDensity R.lift v.1 i v.2 (physicalHitTime v.1 i v.2)) (0, w) :=
    c3a_comp (hR.2.2.2.1 _ (Metric.ball_subset_ball (hρ₀r.trans hrPt) hbase_ρ₀)).1
      (analyticAt_fst.prod (AnalyticAt.pi hray_an)) (by simp [hx0])
  have hdens0_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => sourceRayDensity R.lift v.1 i v.2 0) (0, w) :=
    c3a_comp (hR.2.2.2.1 _ (Metric.ball_subset_ball (hρ₀r.trans hrPt) hbase_ρ₀)).1
      (analyticAt_fst.prod (AnalyticAt.pi fun b => c3a_comp (hB.1 b) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl))
      (by simp [hB.2.1])
  have hdens0_1 : sourceRayDensity R.lift 0 i w 0 = 1 := by
    simp only [sourceRayDensity, hB.2.1]; exact hDens0 _ hbase_ρ₀
  have hdensh_1 : sourceRayDensity R.lift 0 i w (physicalHitTime 0 i w) = 1 := by
    rw [hT.2]; exact hdens0_1
  have hfund_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => R.lift.fundamental v.1 i (physicalHitTime v.1 i v.2) v.2 0 1) (0, w) :=
    c3a_comp (hB.2.2.2.2 0 1) (analyticAt_fst.prod (analyticAt_snd.prod hT.1)) (by simp [hT.2])
  have hslope_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) :=
    ((hdens_an.fun_mul hdens_an).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)).fun_mul hG.2.1
  have hoff_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => sourceReadoutAffineOffset R v.1 i v.2 (physicalHitTime v.1 i v.2)) (0, w) :=
    hfund_an.fun_div (hdens0_an.fun_mul hdens_an) (by rw [hdens0_1, hdensh_1]; norm_num)
  exact ⟨hT.1, hG.1, hG.2.1, hslope_an, hoff_an.fun_neg.fun_mul hslope_an,
    hT.2, hG.2.2.1, hG.2.2.2, by dsimp only [affineSlope]; rw [hdensh_1, one_pow, one_mul]; exact hG.2.2.2⟩

/-! ### Part 5: Single-chart velocity, Cauchy & geodesic pushforward (split into 4 lemmas) -/

private theorem c3a_single_chart_u_null
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ}
    (hR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius) (hρray : 0 < ρ_ray)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hPullOrth : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      (∀ y ∈ Metric.ball (0 : Point) R_hit,
        (F_hit ε y).transpose * g_off ε y * F_hit ε y = FixedTangent.metric))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hray0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t = ft2RayPoint i z t)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hbase_lt : ‖ft2RayBase i z‖ < R_hit)
    (hnull_t : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
        (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t)) = 0)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0) :
    let y_star : ℂ → MPt := fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))
    let v_star : ℂ → MPt := fun ε =>
      fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
    let u_star : ℂ → MPt := fun ε => (F_hit ε (y_star ε))⁻¹.mulVec (v_star ε)
    (∀ a b : Index, AnalyticAt ℂ (fun ε => F_hit ε (y_star ε) a b) 0) ∧
    F_hit 0 (y_star 0) = 1 ∧
    (∀ a : Index, AnalyticAt ℂ (fun ε => u_star ε a) 0) ∧
    jetTrunc N (fun ε => metricPair FixedTangent.metric (u_star ε) (u_star ε)) = 0 := by
  intro y_star v_star u_star
  have hbase_mem : ft2RayBase i z ∈ Metric.ball (0 : MPt) R_hit := c3a_mem_ball_zero.2 hbase_lt
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le hbase_mem
  have hbase_rPt : ft2RayBase i z ∈ Metric.ball (0 : MPt) R.pointRadius :=
    Metric.ball_subset_ball (hρ₀r.trans hrPt) hbase_ρ₀
  have hray0_an : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, 0) :=
    AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) 0 (hdom (Metric.mem_ball_self hρray))).1
  have hx_star_an : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (physicalHitTime ε i z)) 0 :=
    c3a_slice_curve hray0_an htHit_an htHit0
  have hx_star0 : R.lift.rayPoint 0 i z (physicalHitTime 0 i z) = ft2RayBase i z := by
    rw [htHit0, hray0 0 (Metric.mem_ball_self hρray)]; simp [ft2RayPoint]
  have hy_star_an : AnalyticAt ℂ y_star 0 :=
    c3a_slice_curve (htoNormal_an _ ⟨Metric.mem_ball_self hη, hbase_ρ₀⟩) hx_star_an hx_star0
  have hy_star0 : y_star 0 = ft2RayBase i z := by simp [y_star, hx_star0, (hg_off_0 _ hbase_ρ₀).2]
  have hdx_an : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 b) (0, 0) :=
    c3a_analyticAt_deriv_vec jetCalc hray0_an
  have hdx_star_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z) b) 0 :=
    fun b => c3a_slice_curve (hdx_an b) htHit_an htHit0
  have hv_star_an : ∀ a : Index, AnalyticAt ℂ (fun ε => v_star ε a) 0 := fun a =>
    c3a_analyticAt_toNormal_push jetCalc htoNormal_an hη analyticAt_id rfl
      hx_star_an (by simpa [hx_star0] using hbase_ρ₀) hdx_star_an a
  have hF_star_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => F_hit ε (y_star ε) a b) 0 := fun a b =>
    c3a_slice_curve (hF_hit_an a b _ ⟨Metric.mem_ball_self hη, hbase_mem⟩) hy_star_an hy_star0
  have hF_star0 : F_hit 0 (y_star 0) = 1 := by rw [hy_star0]; exact hF_hit_0 _ hbase_mem
  have hF_inv_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => (F_hit ε (y_star ε))⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => F_hit ε (y_star ε)) hF_star_an
      (by rw [hF_star0, Matrix.det_one]; exact one_ne_zero)
  have hu_star_an : ∀ a : Index, AnalyticAt ℂ (fun ε => u_star ε a) 0 :=
    c3a_analyticAt_mulVec hF_inv_an hv_star_an
  refine ⟨hF_star_an, hF_star0, hu_star_an, ?_⟩
  let Q_aux : ℂ × ℂ → ℂ := fun p =>
    metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2))
      (deriv (R.lift.rayPoint p.1 i z) p.2) (deriv (R.lift.rayPoint p.1 i z) p.2)
  have haux_an_0 : AnalyticAt ℂ Q_aux (0, 0) :=
    c3a_analyticAt_metricPair
      (fun a b => c3a_comp (hAn.2.2.1 _ hbase_rPt a b) (analyticAt_fst.prod hray0_an)
        (Prod.ext rfl (by simp [hray0 0 (Metric.mem_ball_self hρray), ft2RayPoint])))
      hdx_an hdx_an
  have haux_null_star : jetTrunc N (fun ε => Q_aux (ε, physicalHitTime ε i z)) = 0 :=
    c3a_jt_comp_zero_1d_at jetCalc N Q_aux (fun ε => physicalHitTime ε i z) 0 htHit0 haux_an_0 htHit_an
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hρray) hnull_t)
  have haux_eq_raw : ∀ a b : Index,
      jetTrunc N (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b) =
      jetTrunc N (fun ε => R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2 *
        R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b) := fun a b => by
    have hd := (hR.2.2.2.1 _ hbase_rPt).1
    have hG : AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.density p.1 p.2 ^ 2 * R.lift.rawMetric p.1 p.2 a b)
        (0, ft2RayBase i z) := ((hd.fun_mul hd).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)).fun_mul
      ((hR.2.2.2.1 _ hbase_rPt).2 a b)
    have heq_nhds : ∀ᶠ x in 𝓝 (ft2RayBase i z),
        jetTrunc N (fun ε => R.lift.auxMetric ε x a b) =
          jetTrunc N (fun ε => R.lift.density ε x ^ 2 * R.lift.rawMetric ε x a b) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hbase_rPt) fun x hx => (hR.2.2.1.2.2.2.1 x hx).2 a b
    exact c3a_jt_comp_eq_vec jetCalc N
      (fun p => R.lift.auxMetric p.1 p.2 a b)
      (fun p => R.lift.density p.1 p.2 ^ 2 * R.lift.rawMetric p.1 p.2 a b)
      (fun ε => R.lift.rayPoint ε i z (physicalHitTime ε i z)) (ft2RayBase i z) hx_star0
      (hAn.2.2.1 _ hbase_rPt a b) hG (fun c => (c3a_proj_an c).comp hx_star_an) heq_nhds
  have hdens_an : AnalyticAt ℂ (fun ε => R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))) 0 :=
    c3a_slice_curve (hR.2.2.2.1 _ hbase_rPt).1 hx_star_an hx_star0
  have hdens_sq_an : AnalyticAt ℂ (fun ε => R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2) 0 :=
    (hdens_an.fun_mul hdens_an).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hdens_sq0 : R.lift.density 0 (R.lift.rayPoint 0 i z (physicalHitTime 0 i z)) ^ 2 ≠ 0 := by
    rw [hx_star0, hDens0 _ hbase_ρ₀]; norm_num
  have hraw_an : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b) 0 :=
    fun a b => c3a_slice_curve ((hR.2.2.2.1 _ hbase_rPt).2 a b) hx_star_an hx_star0
  have haux_e_an : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b) 0 :=
    fun a b => c3a_slice_curve (hAn.2.2.1 _ hbase_rPt a b) hx_star_an hx_star0
  have hpair_raw_an : AnalyticAt ℂ (fun ε =>
      metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))) 0 :=
    c3a_analyticAt_metricPair hraw_an hdx_star_an hdx_star_an
  have hfac : jetTrunc N (fun ε =>
      R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2 *
      metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))) = 0 := by
    rw [← haux_null_star]
    have h1 : (fun ε => R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2 *
        metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)))
          (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
          (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))) =
        fun ε => ∑ a : Index, ∑ b : Index,
          (R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2 *
            R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b) *
            (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z) a *
              deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z) b) := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h2 : (fun ε => Q_aux (ε, physicalHitTime ε i z)) =
        fun ε => ∑ a : Index, ∑ b : Index,
          R.lift.auxMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a b *
            (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z) a *
              deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z) b) := funext fun ε => by
      simp only [Q_aux, metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [c3a_jt_mul jetCalc N (hdens_sq_an.fun_mul (hraw_an a b)) ((hdx_star_an a).fun_mul (hdx_star_an b)),
          c3a_jt_mul jetCalc N (haux_e_an a b) ((hdx_star_an a).fun_mul (hdx_star_an b)), haux_eq_raw a b]
      · intro b _; exact (haux_e_an a b).fun_mul ((hdx_star_an a).fun_mul (hdx_star_an b))
      · intro b _; exact (hdens_sq_an.fun_mul (hraw_an a b)).fun_mul ((hdx_star_an a).fun_mul (hdx_star_an b))
    · intro a _; exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (haux_e_an a b).fun_mul ((hdx_star_an a).fun_mul (hdx_star_an b))
    · intro a _; exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (hdens_sq_an.fun_mul (hraw_an a b)).fun_mul ((hdx_star_an a).fun_mul (hdx_star_an b))
  rw [c3a_jt_mul jetCalc N hdens_sq_an hpair_raw_an] at hfac
  have hraw_null : jetTrunc N (fun ε =>
      metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
        (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))) = 0 := by
    have hinv := (c3a_jt_inv_mul jetCalc N hdens_sq_an hdens_sq0).1
    calc jetTrunc N (fun ε => metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))) _ _)
        = (jetTrunc N (fun ε => (R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2)⁻¹) *
            jetTrunc N (fun ε => R.lift.density ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) ^ 2)) *
            jetTrunc N (fun ε => metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))) _ _) := by
          rw [hinv, one_mul]
      _ = 0 := by rw [mul_assoc, hfac, mul_zero]
  rw [← hraw_null]
  apply c3a_jt_congr jetCalc N
  have hdet_ne : ∀ᶠ ε in 𝓝 (0 : ℂ), (F_hit ε (y_star ε)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_star ε)) hF_star_an).continuousAt.eventually_ne
      (by rw [hF_star0, Matrix.det_one]; exact one_ne_zero)
  have hx0_ρ₀ : R.lift.rayPoint 0 i z (physicalHitTime 0 i z) ∈ Metric.ball (0 : MPt) ρ₀ := by rw [hx_star0]; exact hbase_ρ₀
  have hy0_mem : y_star 0 ∈ Metric.ball (0 : MPt) R_hit := by rw [hy_star0]; exact hbase_mem
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη,
    hx_star_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hx0_ρ₀),
    hy_star_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hy0_mem),
    hdet_ne] with ε hε hxε hyε hdetε
  have horth := (hPullOrth ε hε).2 _ hyε
  rw [c3a_metricPair_orthonormal horth hdetε]
  have hpb : R.lift.rawMetric ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) =
      ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε)
        (R.lift.rayPoint ε i z (physicalHitTime ε i z)) := by
    ext a b; exact ((hPullOrth ε hε).1 _ hxε a b).symm
  rw [hpb, c3a_metricPair_pullback_eq]

private theorem c3a_single_chart_pos_vel
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {projectedVelocityScale : ℂ → K5Chart → P9Pt → ℂ}
    (hR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius) (hρray : 0 < ρ_ray)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hPullOrth : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      (∀ y ∈ Metric.ball (0 : Point) R_hit,
        (F_hit ε y).transpose * g_off ε y * F_hit ε y = FixedTangent.metric))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hray0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t = ft2RayPoint i z t)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hbase_lt : ‖ft2RayBase i z‖ < R_hit)
    (hnull_t : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
        (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t)) = 0)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (htHit_eq : ∀ᶠ ε in 𝓝 (0 : ℂ),
      toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))
        (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2) = 0)
    (hw_def : ∀ ε, chartToPhysical ε i z =
      p59ChartToPhysical (P.physicalChart i)
        (toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)))
        ((F_hit ε (toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))))⁻¹.mulVec
          (fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))
            (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z)))))
    (hv_def : ∀ ε, projectedVelocityScale ε i z =
      ((F_hit ε (toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))))⁻¹.mulVec
        (fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))
          (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))))
        (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2))
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hv_an : AnalyticAt ℂ (fun ε => projectedVelocityScale ε i z) 0)
    (hv0 : projectedVelocityScale 0 i z = generationHilbertFrameSign i) :
    (∀ a : Index, jetTrunc N (fun ε =>
      toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a) =
      jetTrunc N (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a)) ∧
    (∀ a : Index, jetTrunc N (fun ε =>
      let t := physicalHitTime ε i z
      fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z t) (deriv (R.lift.rayPoint ε i z) t) a) =
      jetTrunc N (fun ε => projectedVelocityScale ε i z *
        canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a)) := by
  let c := P.physicalChart i
  have hpos_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) = hitBase c (chartToPhysical ε i z) := by
    filter_upwards [htHit_eq] with ε hε
    rw [hw_def ε]; exact (c3a_hitBase_p59ChartToPhysical c _ _ hε).symm
  have hpos_jt : ∀ a : Index, jetTrunc N (fun ε =>
      toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a) =
      jetTrunc N (fun ε => hitBase c (chartToPhysical ε i z) a) := fun a =>
    c3a_jt_congr jetCalc N (hpos_ev.mono fun ε hε => congrFun hε a)
  let y_star : ℂ → MPt := fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z))
  let v_star : ℂ → MPt := fun ε =>
    fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))
      (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z))
  let u_star : ℂ → MPt := fun ε => (F_hit ε (y_star ε))⁻¹.mulVec (v_star ε)
  obtain ⟨hF_star_an, hF_star0, hu_star_an, hu_null⟩ :=
    c3a_single_chart_u_null jetCalc hR hAn hη hRρ hρ₀r hrPt hρray hDens0
      htoNormal_an hF_hit_an hg_off_0 hF_hit_0 hPullOrth hz hray0 hdom hbase_lt hnull_t htHit_an htHit0
  refine ⟨hpos_jt, fun a => ?_⟩
  have hu0_ne : u_star 0 (p1Hat c.1, p1Hat c.2) ≠ 0 := by
    have : u_star 0 (p1Hat c.1, p1Hat c.2) = projectedVelocityScale 0 i z := (hv_def 0).symm
    rw [this, hv0]; exact c3a_sign_ne_zero i
  have hu_eq : ∀ b : Index, jetTrunc N (fun ε => u_star ε b) =
      jetTrunc N (fun ε => projectedVelocityScale ε i z * nullDir c (hitDir (chartToPhysical ε i z)) b) := fun b => by
    simpa only [hw_def, hv_def] using c3a_null_vec_jet_eq_smul_nullDir jetCalc N c y_star u_star hu_star_an hu0_ne hu_null b
  have hv_eq_Fu : (fun ε => v_star ε a) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ b : Index, F_hit ε (y_star ε) a b * u_star ε b := by
    have hdet_ne := (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_star ε)) hF_star_an).continuousAt.eventually_ne
      (by rw [hF_star0, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [hdet_ne] with ε hdetε
    have hv : (F_hit ε (y_star ε)).mulVec (u_star ε) = v_star ε := by
      simp only [u_star, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using (congrFun hv a).symm
  have hrhs_ev : (fun ε => projectedVelocityScale ε i z * canonDir (F_hit ε) c (chartToPhysical ε i z) a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ b : Index, F_hit ε (y_star ε) a b *
        (projectedVelocityScale ε i z * nullDir c (hitDir (chartToPhysical ε i z)) b) := by
    filter_upwards [hpos_ev] with ε hε
    simp only [canonDir, ← hε, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [c3a_jt_congr jetCalc N hv_eq_Fu, c3a_jt_congr jetCalc N hrhs_ev, c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [c3a_jt_mul jetCalc N (hF_star_an a b) (hu_star_an b),
      c3a_jt_mul jetCalc N (hF_star_an a b) (hv_an.fun_mul (c3a_analyticAt_nullDir hw_an b)), hu_eq b]
  · intro b _; exact (hF_star_an a b).fun_mul (hv_an.fun_mul (c3a_analyticAt_nullDir hw_an b))
  · intro b _; exact (hF_star_an a b).fun_mul (hu_star_an b)

private theorem c3a_single_chart_cauchy
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ_ray : ℝ} {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ}
    (hTr : IsSourceSelectedTractor Λ C R) (hρray : 0 < ρ_ray)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0) :
    ∀ q : Fin 2, jetTrunc N (fun ε =>
      let t := physicalHitTime ε i z
      ((R.lift.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) q) =
      jetTrunc N (fun ε => opticalCauchyJet (R.lift.density ε ∘ R.lift.rayPoint ε i z)
        (physicalHitTime ε i z) q) := by
  intro q
  have htr := hTr i z hz
  have htr0 := htr.2.2.2.2.2.2.2.2.2 0 htr.2.2.1
  have hstate_an : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState R.lift ε i z r) 0 := by
    intro r; fin_cases r
    · exact c3a_slice_eps htr0.1
    · exact c3a_slice_eps (c3a_jt_param_deriv jetCalc htr0.1)
  have hL_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      ((R.lift.fundamental p.1 i p.2 z).mulVec (finiteSourceState R.lift p.1 i z)) q) (0, 0) :=
    c3a_analyticAt_mulVec (fun a b => htr0.2.1 a b) (fun r => c3a_fst_comp (hstate_an r)) q
  have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      opticalCauchyJet (R.lift.density p.1 ∘ R.lift.rayPoint p.1 i z) p.2 q) (0, 0) := by
    fin_cases q
    · exact htr0.1
    · exact c3a_jt_param_deriv jetCalc htr0.1
  have heq_t : ∀ᶠ t in 𝓝 (0 : ℂ),
      jetTrunc N (fun ε => ((R.lift.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) q) =
      jetTrunc N (fun ε => opticalCauchyJet (R.lift.density ε ∘ R.lift.rayPoint ε i z) t q) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρray) fun t ht =>
      (htr.2.2.2.2.2.2.2.2.2 t (hdom ht)).2.2.2.2.1 q
  exact c3a_jt_comp_eq_1d jetCalc N
    (fun p => ((R.lift.fundamental p.1 i p.2 z).mulVec (finiteSourceState R.lift p.1 i z)) q)
    (fun p => opticalCauchyJet (R.lift.density p.1 ∘ R.lift.rayPoint p.1 i z) p.2 q)
    (fun ε => physicalHitTime ε i z) 0 htHit0 hL_an hR_an htHit_an heq_t

private theorem c3a_single_chart_shift_ode
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ rPt ρ_ray : ℝ}
    {physicalHitTime affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R) (hTr : IsSourceSelectedTractor Λ C R)
    (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀)
    (hgeo : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
        (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t)) = 0 ∧
      ∀ m : Index, jetTrunc N (fun ε => deriv (fun u => deriv (R.lift.rayPoint ε i z) u m) t +
        christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε i z t)
          (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t) m) = 0)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    {τ : ℂ} (hτ : τ ∈ Metric.ball (0 : ℂ) ρ_ray) :
    let s := fun ε u => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z u
    let x_shift : ℂ → ℂ → MPt := fun ε u => R.lift.rayPoint ε i z (physicalHitTime ε i z + u)
    let s_shift : ℂ → ℂ → ℂ := fun ε u => s ε (physicalHitTime ε i z + u)
    jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (x_shift ε τ))
      (deriv (x_shift ε) τ) (deriv (x_shift ε) τ)) = 0 ∧
    (∀ m : Index, jetTrunc N (fun ε => deriv (fun u => deriv (x_shift ε) u m) τ +
      christoffelAction (R.lift.auxMetric ε) (x_shift ε τ) (deriv (x_shift ε) τ) (deriv (x_shift ε) τ) m) = 0) ∧
    jetTrunc N (fun ε => deriv (s_shift ε) τ) =
      jetTrunc N (fun ε => affineSlope ε i z * (R.lift.density ε (x_shift ε τ))⁻¹ ^ 2) := by
  intro s x_shift s_shift
  have htr := hTr i z hz
  have hray_τ : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, τ) :=
    AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) τ (hdom hτ)).1
  have hderiv_τ : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (R.lift.rayPoint v.1 i z) v.2 a) (0, τ) :=
    c3a_analyticAt_deriv_vec jetCalc hray_τ
  have hd_shift : ∀ ε, deriv (x_shift ε) τ = deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z + τ) :=
    fun ε => c3a_deriv_shift (R.lift.rayPoint ε i z) (physicalHitTime ε i z) τ
  have hdd_shift : ∀ ε m, deriv (fun u => deriv (x_shift ε) u m) τ =
      deriv (fun u => deriv (R.lift.rayPoint ε i z) u m) (physicalHitTime ε i z + τ) := fun ε m => by
    have h1 : (fun u => deriv (x_shift ε) u m) = fun u => deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z + u) m :=
      funext fun u => congrFun (c3a_deriv_shift (R.lift.rayPoint ε i z) (physicalHitTime ε i z) u) m
    rw [h1]; exact c3a_deriv_shift (fun u => deriv (R.lift.rayPoint ε i z) u m) (physicalHitTime ε i z) τ
  have ht_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z + τ) 0 := htHit_an.fun_add analyticAt_const
  have ht_0 : physicalHitTime 0 i z + τ = τ := by simp [htHit0]
  have hga_all : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b) (0, R.lift.rayPoint 0 i z τ) :=
    fun a b => hAn.2.2.1 _ (Metric.ball_subset_ball (hρ₀r.trans hrPt) (hray_in_ρ₀ τ hτ)) a b
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hd_shift]
    have hH_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2))
          (deriv (R.lift.rayPoint p.1 i z) p.2) (deriv (R.lift.rayPoint p.1 i z) p.2)) (0, τ) :=
      c3a_analyticAt_metricPair (fun a b => c3a_comp (hga_all a b) (analyticAt_fst.prod hray_τ) rfl) hderiv_τ hderiv_τ
    exact c3a_jt_comp_zero_1d_at jetCalc N
      (fun p => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2))
        (deriv (R.lift.rayPoint p.1 i z) p.2) (deriv (R.lift.rayPoint p.1 i z) p.2))
      (fun ε => physicalHitTime ε i z + τ) τ ht_0 hH_an ht_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun u hu => (hgeo u hu).1)
  · intro m; simp_rw [hd_shift, hdd_shift]
    have hH_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        deriv (fun u => deriv (R.lift.rayPoint p.1 i z) u m) p.2 +
          christoffelAction (R.lift.auxMetric p.1) (R.lift.rayPoint p.1 i z p.2)
            (deriv (R.lift.rayPoint p.1 i z) p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) m) (0, τ) :=
      (c3a_jt_param_deriv jetCalc (hderiv_τ m)).fun_add
        (c3a_analyticAt_christoffel hga_all
          (hR.2.2.1.2.1 _ (Metric.ball_subset_ball (hρ₀r.trans hrPt) (hray_in_ρ₀ τ hτ))).1
          analyticAt_fst hray_τ hderiv_τ m)
    exact c3a_jt_comp_zero_1d_at jetCalc N
      (fun p => deriv (fun u => deriv (R.lift.rayPoint p.1 i z) u m) p.2 +
        christoffelAction (R.lift.auxMetric p.1) (R.lift.rayPoint p.1 i z p.2)
          (deriv (R.lift.rayPoint p.1 i z) p.2) (deriv (R.lift.rayPoint p.1 i z) p.2) m)
      (fun ε => physicalHitTime ε i z + τ) τ ht_0 hH_an ht_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun u hu => (hgeo u hu).2 m)
  · have hds_eq : (fun ε => deriv (s_shift ε) τ) = fun ε =>
        affineSlope ε i z * deriv (sourceReadoutAffineOffset R ε i z) (physicalHitTime ε i z + τ) := funext fun ε => by
      rw [c3a_deriv_shift (s ε) (physicalHitTime ε i z) τ]
      simp only [s, p59PhysicalAffineParam, deriv_const_mul_field', deriv_sub_const]
    rw [hds_eq]
    have htd := htr.2.2.2.2.2.2.2.2.2 τ (hdom hτ)
    have h0d := htr.2.2.2.2.2.2.2.2.2 0 htr.2.2.1
    have hoff_an_τ : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, τ) :=
      (htd.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul htd.1)
        (mul_ne_zero h0d.2.2.1 htd.2.2.1)
    have hL_an : AnalyticAt ℂ (fun p : ℂ × ℂ => affineSlope p.1 i z * deriv (sourceReadoutAffineOffset R p.1 i z) p.2) (0, τ) :=
      (c3a_fst_comp hslope_an).fun_mul (c3a_jt_param_deriv jetCalc hoff_an_τ)
    have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        affineSlope p.1 i z * (R.lift.density p.1 (R.lift.rayPoint p.1 i z p.2))⁻¹ ^ 2) (0, τ) :=
      (c3a_fst_comp hslope_an).fun_mul
        (((htd.1.fun_inv htd.2.2.1).fun_mul (htd.1.fun_inv htd.2.2.1)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm))
    have heq_u : ∀ᶠ u in 𝓝 τ,
        jetTrunc N (fun ε => affineSlope ε i z * deriv (sourceReadoutAffineOffset R ε i z) u) =
        jetTrunc N (fun ε => affineSlope ε i z * (R.lift.density ε (R.lift.rayPoint ε i z u))⁻¹ ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with u hu
      have hud := htr.2.2.2.2.2.2.2.2.2 u (hdom hu)
      have hoff_u : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, u) :=
        (hud.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul hud.1)
          (mul_ne_zero h0d.2.2.1 hud.2.2.1)
      have hinv_u : AnalyticAt ℂ (fun ε => (R.lift.density ε (R.lift.rayPoint ε i z u))⁻¹ ^ 2) 0 :=
        (((c3a_slice_eps hud.1).fun_inv hud.2.2.1).fun_mul ((c3a_slice_eps hud.1).fun_inv hud.2.2.1)).congr
          (Filter.Eventually.of_forall fun _ => (sq _).symm)
      rw [c3a_jt_mul jetCalc N hslope_an (c3a_slice_eps (c3a_jt_param_deriv jetCalc hoff_u)),
        c3a_jt_mul jetCalc N hslope_an hinv_u, hud.2.2.2.2.2.1]; rfl
    exact c3a_jt_comp_eq_1d jetCalc N
      (fun p => affineSlope p.1 i z * deriv (sourceReadoutAffineOffset R p.1 i z) p.2)
      (fun p => affineSlope p.1 i z * (R.lift.density p.1 (R.lift.rayPoint p.1 i z p.2))⁻¹ ^ 2)
      (fun ε => physicalHitTime ε i z + τ) τ ht_0 hL_an hR_an ht_an heq_u

private theorem c3a_single_chart_shift_geo
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {projectedVelocityScale affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R) (hTr : IsSourceSelectedTractor Λ C R)
    (hη : 0 < η) (hRhit : 0 < R_hit) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) (hz2 : ‖z 2‖ < 2) (hz4 : ‖z 4‖ < 2)
    (hray0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t = ft2RayPoint i z t)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit)
    (hgeo : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
        (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t)) = 0 ∧
      ∀ m : Index, jetTrunc N (fun ε =>
        deriv (fun s => deriv (R.lift.rayPoint ε i z) s m) t +
          christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε i z t)
            (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t) m) = 0)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hslope_def : ∀ ε, affineSlope ε i z =
      sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2 * projectedVelocityScale ε i z)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hw0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (hv_an : AnalyticAt ℂ (fun ε => projectedVelocityScale ε i z) 0)
    (hv0 : projectedVelocityScale 0 i z = generationHilbertFrameSign i)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (hslope0 : affineSlope 0 i z = generationHilbertFrameSign i)
    (hpos_jt : ∀ a : Index, jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a) =
      jetTrunc N (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a))
    (hvel_jt : ∀ a : Index, jetTrunc N (fun ε =>
      let t := physicalHitTime ε i z
      fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z t) (deriv (R.lift.rayPoint ε i z) t) a) =
      jetTrunc N (fun ε => projectedVelocityScale ε i z *
        canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a)) :
    let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
    (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, s 0 t = ft2Sign i * t ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t)) ∧
    ∀ τ ∈ Metric.ball (0 : ℂ) ρ_ray, ∀ a : Index,
      jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)) a) =
        jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
          (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε (physicalHitTime ε i z + τ)) a) ∧
      jetTrunc N (fun ε => deriv (fun u => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z + u))) τ a) =
        jetTrunc N (fun ε => deriv (fun u => s ε (physicalHitTime ε i z + u)) τ *
          deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε (physicalHitTime ε i z + τ)) a) := by
  intro s
  let c := P.physicalChart i
  have hc_eq : c = (!i.2, !i.1) := hP.2.2.2.1 i
  have htr := hTr i z hz
  have hbase_lt : ‖ft2RayBase i z‖ < R_hit := by
    have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir i z‖ := by positivity
    linarith
  have hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀ := by
    intro t ht
    apply Metric.ball_subset_ball hRρ.le
    rw [hray0 t ht, c3a_mem_ball_zero, ft2RayPoint]
    rw [c3a_mem_ball_zero] at ht
    calc ‖ft2RayBase i z + t • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by gcongr; linarith
      _ < R_hit := hfit
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 hbase_lt)
  have hoff_flat := c3a_affineOffset_flat jetCalc hρray hTr hDens0 hz hdom hray_in_ρ₀
  have hs0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, s 0 t = ft2Sign i * t := fun t ht => by
    simp only [s, p59PhysicalAffineParam, hslope0, htHit0, hoff_flat t ht,
      hoff_flat 0 (Metric.mem_ball_self hρray), sub_zero]; rfl
  have hs_an : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) := by
    intro t ht
    have htd := htr.2.2.2.2.2.2.2.2.2 t (hdom ht)
    have h0d := htr.2.2.2.2.2.2.2.2.2 0 htr.2.2.1
    have hoff_an_t : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, t) :=
      (htd.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul htd.1)
        (mul_ne_zero h0d.2.2.1 htd.2.2.1)
    have hoff_an_0 : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceReadoutAffineOffset R v.1 i z v.2) (0, 0) :=
      (h0d.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1)
        (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
    have hoff_hit_an := c3a_slice_curve hoff_an_0 htHit_an htHit0
    exact (c3a_fst_comp hslope_an).fun_mul (hoff_an_t.fun_sub (c3a_fst_comp hoff_hit_an))
  refine ⟨fun t ht => ⟨hs0 t ht, hs_an t ht⟩, ?_⟩
  let x_shift : ℂ → ℂ → MPt := fun ε τ => R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)
  let s_shift : ℂ → ℂ → ℂ := fun ε τ => s ε (physicalHitTime ε i z + τ)
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  have hshift_map : ∀ τ : ℂ, AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1, physicalHitTime v.1 i z + v.2)) (0, τ) :=
    fun _ => analyticAt_fst.prod ((c3a_fst_comp htHit_an).fun_add analyticAt_snd)
  have hshift_eq_0 : ∀ τ : ℂ, ((0 : ℂ), physicalHitTime 0 i z + τ) = (0, τ) := fun τ => by simp [htHit0]
  have hy_st_an : ∀ a : Index, AnalyticAt ℂ (fun ε => y_st ε a) 0 := c3a_analyticAt_hitBase hw_an
  have hy0_eq : y_st 0 = ft2RayBase i z := by simp [y_st, hw0, hc_eq, c3a_ft2RayBase_eq_hitBase]
  have hk_st_an : ∀ a : Index, AnalyticAt ℂ (fun ε => k_st ε a) 0 :=
    c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hw_an (by rwa [← hy0_eq] at hbase_lt)
  have hray_an_pi : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, t) :=
    fun t ht => AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) t (hdom ht)).1
  apply c2.2.1 N (Metric.ball (0 : ℂ) ρ_ray) 0 η ρ₀ ρ₀ R_hit T_hit
    R.lift.auxMetric R.lift.rawMetric g_off R.lift.density toNormal γ_hit
    x_shift s_shift y_st k_st (fun ε => affineSlope ε i z) (fun ε => projectedVelocityScale ε i z)
  · exact Metric.isOpen_ball
  · exact (convex_ball (0 : ℂ) ρ_ray).isPreconnected
  · exact Metric.mem_ball_self hρray
  · exact hη
  · exact hRhit.trans hRρ
  · exact hRhit
  · exact hRρ
  · exact hρray.trans hρT
  · exact hg_off_an
  · exact fun y hy => (hg_off_0 y hy).1
  · exact fun ε hε y hy a b => ((hHitFlow ε hε).1.2.2 y hy).2.2.1 a b
  · exact fun ε hε => (hHitFlow ε hε).2.2.2.2.2.2.2.2.1
  · exact hγ_hit_an
  · exact htoNormal_an
  · exact fun ε hε y hy a b => ((hHitFlow ε hε).2.1 y hy a b).symm
  · intro y hy
    have hraw0 : R.lift.rawMetric 0 y = FixedTangent.metric := by
      ext a b
      rw [← (hHitFlow 0 (Metric.mem_ball_self hη)).2.1 y hy a b]
      have hJ : ActualNonlinearMetricPullback.jacobian (toNormal 0) y = 1 := by
        ext p q
        have hev : toNormal 0 =ᶠ[𝓝 y] id :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun u hu => (hg_off_0 u hu).2
        have hd : fderiv ℂ (toNormal 0) y = ContinuousLinearMap.id ℂ MPt :=
          ((hasFDerivAt_id y).congr_of_eventuallyEq hev).fderiv
        simp [ActualNonlinearMetricPullback.jacobian, hd, Pi.single_apply, Matrix.one_apply]
      simp [ActualNonlinearMetricPullback.pullback, hJ, (hg_off_0 y hy).2, (hg_off_0 y hy).1]
    rw [hraw0]; exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  · exact fun y hy a b => hAn.2.2.1 y (Metric.ball_subset_ball (hρ₀r.trans hrPt) hy) a b
  · exact fun y hy => ⟨(hR.2.2.2.1 y (Metric.ball_subset_ball (hρ₀r.trans hrPt) hy)).1,
      by rw [hDens0 y hy]; exact one_ne_zero⟩
  · exact fun y hy a b => (hR.2.2.1.2.2.2.1 y (Metric.ball_subset_ball (hρ₀r.trans hrPt) hy)).2 a b
  · intro τ hτ
    refine ⟨fun a => c3a_comp ((hAn.2.2.2.1 i z (Or.inl hz) τ (hdom hτ)).1 a) (hshift_map τ) (hshift_eq_0 τ),
      c3a_comp (hs_an τ hτ) (hshift_map τ) (hshift_eq_0 τ), ?_, ?_, ?_⟩
    · simpa [x_shift, htHit0] using hray_in_ρ₀ τ hτ
    · have h1 := hray_in_ρ₀ τ hτ; simpa [x_shift, htHit0, (hg_off_0 _ h1).2] using h1
    · simp only [s_shift, htHit0, zero_add, hs0 τ hτ, c3a_mem_ball_zero, norm_mul]
      have hsn : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
      rw [hsn, one_mul]; exact (c3a_mem_ball_zero.1 hτ).trans hρT
  · exact fun a => ⟨hy_st_an a, hk_st_an a⟩
  · rwa [hy0_eq]
  · have hfl0 := (hHitFlow 0 (Metric.mem_ball_self hη)).2.2
    have hk0 : k_st 0 = (F_hit 0 (ft2RayBase i z)).mulVec (nullDir c (-z 2, -z 4)) := by
      dsimp only [k_st, canonDir]
      rw [show hitBase c (chartToPhysical 0 i z) = ft2RayBase i z from hy0_eq, hw0]; rfl
    rw [hk0]
    exact hfl0.2.2.2.2.2.2.2.1 c (ft2RayBase i z) (-z 2, -z 4) hbase_lt (by simpa using hz2) (by simpa using hz4)
  · exact hslope_an
  · rw [hslope0]; exact c3a_ft2Sign_ne_zero i
  · exact hv_an
  · rw [hv0]; exact c3a_ft2Sign_ne_zero i
  · intro τ hτ
    exact c3a_single_chart_shift_ode jetCalc hR hAn hTr hρ₀r hrPt hz hdom hray_in_ρ₀ hgeo
      htHit_an htHit0 hslope_an hτ
  · simp only [s_shift, add_zero, s, p59PhysicalAffineParam, sub_self, mul_zero]; exact c3a_jt_zero jetCalc N
  · intro a; simpa [x_shift, add_zero] using hpos_jt a
  · intro a
    have hx_star_an := c3a_slice_curve (hray_an_pi 0 (Metric.mem_ball_self hρray)) htHit_an htHit0
    have hx_star0 : R.lift.rayPoint 0 i z (physicalHitTime 0 i z) = ft2RayBase i z := by
      rw [htHit0, hray0 0 (Metric.mem_ball_self hρray)]; simp [ft2RayPoint]
    have hev_d : (fun ε => deriv (fun τ => toNormal ε (x_shift ε τ)) 0 a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))
          (deriv (R.lift.rayPoint ε i z) (physicalHitTime ε i z)) a := by
      filter_upwards [(continuousAt_id.prodMk hx_star_an.continuousAt).eventually
          (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
            (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
            ⟨Metric.mem_ball_self hη, by change R.lift.rayPoint 0 i z (physicalHitTime 0 i z) ∈ Metric.ball (0 : MPt) ρ₀; rw [hx_star0]; exact hbase_ρ₀⟩),
        (continuousAt_id.prodMk htHit_an.continuousAt).eventually
          (by change ∀ᶠ q in 𝓝 ((0 : ℂ), physicalHitTime 0 i z), AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) q
              rw [htHit0]; exact (hray_an_pi 0 (Metric.mem_ball_self hρray)).eventually_analyticAt)] with ε hε hrayε
      have htn_d := (c3a_slice_x (htoNormal_an _ hε)).differentiableAt
      have hrayε' : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (ε, physicalHitTime ε i z + 0) := by
        simpa using hrayε
      have hx_d : DifferentiableAt ℂ (x_shift ε) 0 :=
        (c3a_slice_x hrayε').differentiableAt.comp 0 (differentiableAt_id.const_add _)
      have hcomp := c3a_deriv_comp_map (x := x_shift ε) (t := 0) (by simpa [x_shift] using htn_d) hx_d
      simpa [x_shift, c3a_deriv_shift (R.lift.rayPoint ε i z) (physicalHitTime ε i z) 0] using congrFun hcomp a
    rw [c3a_jt_congr jetCalc N hev_d]; exact hvel_jt a
  · have hds0_eq : (fun ε => deriv (s_shift ε) 0) = fun ε =>
        affineSlope ε i z * deriv (sourceReadoutAffineOffset R ε i z) (physicalHitTime ε i z) := funext fun ε => by
      rw [c3a_deriv_shift (s ε) (physicalHitTime ε i z) 0, add_zero]
      simp only [s, p59PhysicalAffineParam, deriv_const_mul_field', deriv_sub_const]
    rw [hds0_eq]
    have h0d := htr.2.2.2.2.2.2.2.2.2 0 htr.2.2.1
    have hoff_0 : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, 0) :=
      (h0d.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1)
        (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
    have hd_off_an := c3a_slice_curve (c3a_jt_param_deriv jetCalc hoff_0) htHit_an htHit0
    have hdens_an := c3a_slice_curve h0d.1 htHit_an htHit0
    have hdens_sq_an : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2) 0 :=
      (hdens_an.fun_mul hdens_an).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
    have hdens0_ne : sourceRayDensity R.lift 0 i z (physicalHitTime 0 i z) ≠ 0 := by simpa [htHit0] using h0d.2.2.1
    have hdens_inv2_an : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε i z (physicalHitTime ε i z))⁻¹ ^ 2) 0 :=
      ((hdens_an.fun_inv hdens0_ne).fun_mul (hdens_an.fun_inv hdens0_ne)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
    have hd_eq : jetTrunc N (fun ε => deriv (sourceReadoutAffineOffset R ε i z) (physicalHitTime ε i z)) =
        jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (physicalHitTime ε i z))⁻¹ ^ 2) := by
      have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ => (sourceRayDensity R.lift p.1 i z p.2)⁻¹ ^ 2) (0, 0) :=
        ((h0d.1.fun_inv h0d.2.2.1).fun_mul (h0d.1.fun_inv h0d.2.2.1)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
      exact c3a_jt_comp_eq_1d jetCalc N
        (fun p => deriv (sourceReadoutAffineOffset R p.1 i z) p.2)
        (fun p => (sourceRayDensity R.lift p.1 i z p.2)⁻¹ ^ 2)
        (fun ε => physicalHitTime ε i z) 0 htHit0
        (c3a_jt_param_deriv jetCalc hoff_0) hR_an htHit_an
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρray) fun u hu =>
          (htr.2.2.2.2.2.2.2.2.2 u (hdom hu)).2.2.2.2.2.1)
    have hprod1 : jetTrunc N (fun ε => sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2) *
        jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (physicalHitTime ε i z))⁻¹ ^ 2) = 1 := by
      rw [← c3a_jt_mul jetCalc N hdens_sq_an hdens_inv2_an, ← c3a_jt_one jetCalc N]
      apply c3a_jt_congr jetCalc N
      filter_upwards [hdens_an.continuousAt.eventually_ne hdens0_ne] with ε hε; field_simp [hε]
    rw [c3a_jt_mul jetCalc N hslope_an hd_off_an, hd_eq, show (fun ε => affineSlope ε i z) = _ from funext hslope_def,
      c3a_jt_mul jetCalc N hdens_sq_an hv_an]
    calc jetTrunc N (fun ε => sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2) *
            jetTrunc N (fun ε => projectedVelocityScale ε i z) *
            jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (physicalHitTime ε i z))⁻¹ ^ 2)
        = (jetTrunc N (fun ε => sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2) *
            jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z (physicalHitTime ε i z))⁻¹ ^ 2)) *
            jetTrunc N (fun ε => projectedVelocityScale ε i z) := by ring
      _ = jetTrunc N (fun ε => projectedVelocityScale ε i z) := by rw [hprod1, one_mul]

private theorem c3a_single_chart_unshift
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P) (hAn : IsAnalyticSourceReadout C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρT : ρ_ray < T_hit)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hHitFlow0 : IsHitFlowData (g_off 0) (F_hit 0) (γ_hit 0) ρ₀ R_hit 5 T_hit)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) (hz2 : ‖z 2‖ < 2) (hz4 : ‖z 4‖ < 2)
    (hray0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t = ft2RayPoint i z t)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit) (hρray : 0 < ρ_ray)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hw0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (hs_props : let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
      (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, s 0 t = ft2Sign i * t ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t)) ∧
      ∀ τ ∈ Metric.ball (0 : ℂ) ρ_ray, ∀ a : Index,
        jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)) a) =
          jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε (physicalHitTime ε i z + τ)) a) ∧
        jetTrunc N (fun ε => deriv (fun u => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z + u))) τ a) =
          jetTrunc N (fun ε => deriv (fun u => s ε (physicalHitTime ε i z + u)) τ *
            deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε (physicalHitTime ε i z + τ)) a)) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
      s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      ∀ a : Index,
        jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
          jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
        jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
          jetTrunc N (fun ε => deriv (s ε) t *
            deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a) := by
  intro t ht
  let c := P.physicalChart i
  let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
  let x_shift : ℂ → ℂ → MPt := fun ε τ => R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)
  let s_shift : ℂ → ℂ → ℂ := fun ε τ => s ε (physicalHitTime ε i z + τ)
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  have hbase_lt : ‖ft2RayBase i z‖ < R_hit := by
    have hnn : 0 ≤ (2 * ρ_ray) * ‖ft2RayDir i z‖ := by positivity
    linarith
  have hray_in_ρ₀ : R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀ := by
    apply Metric.ball_subset_ball hRρ.le
    rw [hray0 t ht, c3a_mem_ball_zero, ft2RayPoint]; rw [c3a_mem_ball_zero] at ht
    calc ‖ft2RayBase i z + t • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by gcongr; linarith
      _ < R_hit := hfit
  have hs0_lt : ‖s 0 t‖ < T_hit := by
    change ‖(fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ) 0 t‖ < T_hit
    rw [(hs_props.1 t ht).1, norm_mul]
    have hsn : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
    rw [hsn, one_mul]; exact (c3a_mem_ball_zero.1 ht).trans hρT
  refine ⟨c3a_mem_ball_zero.2 hs0_lt, (hs_props.1 t ht).2, fun a => ?_⟩
  let τ_fun : ℂ → ℂ := fun ε => t - physicalHitTime ε i z
  have hτ_an : AnalyticAt ℂ τ_fun 0 := analyticAt_const.fun_sub htHit_an
  have hτ0 : τ_fun 0 = t := by simp [τ_fun, htHit0]
  have hy0_eq : y_st 0 = ft2RayBase i z := by simp [y_st, hw0, c, hP.2.2.2.1 i, c3a_ft2RayBase_eq_hitBase]
  have hk0_lt : ‖k_st 0‖ < 5 := by
    have hk0 : k_st 0 = (F_hit 0 (ft2RayBase i z)).mulVec (nullDir c (-z 2, -z 4)) := by
      dsimp only [k_st, canonDir]
      rw [show hitBase c (chartToPhysical 0 i z) = ft2RayBase i z from hy0_eq, hw0]; rfl
    rw [hk0]
    exact hHitFlow0.2.2.2.2.2.2.2.1 c (ft2RayBase i z) (-z 2, -z 4) hbase_lt (by simpa using hz2) (by simpa using hz4)
  have hy0_lt : ‖y_st 0‖ < R_hit := by rw [hy0_eq]; exact hbase_lt
  have hy_an := c3a_analyticAt_hitBase (c := c) hw_an
  have hk_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hw_an hy0_lt
  have hy_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => y_st p.1) (0, t) := c3a_fst_comp (AnalyticAt.pi hy_an)
  have hk_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => k_st p.1) (0, t) := c3a_fst_comp (AnalyticAt.pi hk_an)
  have hsh_map : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1, physicalHitTime v.1 i z + v.2)) (0, t) :=
    analyticAt_fst.prod ((c3a_fst_comp htHit_an).fun_add analyticAt_snd)
  have hsh0 : ((0 : ℂ), physicalHitTime 0 i z + t) = (0, t) := Prod.ext rfl (by simp [htHit0])
  have hray_t_an := AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) t (hdom ht)).1
  have hxs_an : AnalyticAt ℂ (fun p : ℂ × ℂ => x_shift p.1 p.2) (0, t) := c3a_comp hray_t_an hsh_map hsh0
  have htn_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (x_shift p.1 p.2)) (0, t) :=
    c3a_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl hxs_an (by simpa [x_shift, htHit0] using hray_in_ρ₀)
  have hs_sh_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s_shift p.1 p.2) (0, t) :=
    c3a_comp (hs_props.1 t ht).2 hsh_map hsh0
  have hs_sh0_lt : ‖s_shift 0 t‖ < T_hit := by simpa [s_shift, htHit0] using hs0_lt
  have hR1_an : AnalyticAt ℂ (fun p : ℂ × ℂ => γ_hit p.1 (y_st p.1) (k_st p.1) (s_shift p.1 p.2) a) (0, t) :=
    (c3a_proj_an a).comp (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl hy_fst hy0_lt hk_fst hk0_lt hs_sh_an hs_sh0_lt)
  have hpos_t : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
      jetTrunc N (fun ε => γ_hit ε (y_st ε) (k_st ε) (s ε t) a) := by
    have h1 := c3a_jt_comp_eq_1d jetCalc N
      (fun p => toNormal p.1 (x_shift p.1 p.2) a)
      (fun p => γ_hit p.1 (y_st p.1) (k_st p.1) (s_shift p.1 p.2) a)
      τ_fun t hτ0 ((c3a_proj_an a).comp htn_an) hR1_an hτ_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun τ hτ => (hs_props.2 τ hτ a).1)
    simpa [x_shift, s_shift, τ_fun] using h1
  have hL2_an := c3a_analyticAt_deriv_vec jetCalc htn_an a
  have hR2_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      deriv (s_shift p.1) p.2 * deriv (γ_hit p.1 (y_st p.1) (k_st p.1)) (s_shift p.1 p.2) a) (0, t) :=
    (c3a_jt_param_deriv jetCalc hs_sh_an).fun_mul
      (c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl hy_fst hy0_lt hk_fst hk0_lt hs_sh_an hs_sh0_lt a)
  have hvel_t : jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
      jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_st ε) (k_st ε)) (s ε t) a) := by
    have h1 := c3a_jt_comp_eq_1d jetCalc N
      (fun p => deriv (fun u => toNormal p.1 (x_shift p.1 u)) p.2 a)
      (fun p => deriv (s_shift p.1) p.2 * deriv (γ_hit p.1 (y_st p.1) (k_st p.1)) (s_shift p.1 p.2) a)
      τ_fun t hτ0 hL2_an hR2_an hτ_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun τ hτ => (hs_props.2 τ hτ a).2)
    have hL_eq : (fun ε => deriv (fun u => toNormal ε (x_shift ε u)) (τ_fun ε) a) =
        fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a := funext fun ε => by
      simpa [x_shift, τ_fun] using congrFun (c3a_deriv_shift (fun τ => toNormal ε (R.lift.rayPoint ε i z τ))
        (physicalHitTime ε i z) (τ_fun ε)) a
    have hR_eq : (fun ε => deriv (s_shift ε) (τ_fun ε) * deriv (γ_hit ε (y_st ε) (k_st ε)) (s_shift ε (τ_fun ε)) a) =
        fun ε => deriv (s ε) t * deriv (γ_hit ε (y_st ε) (k_st ε)) (s ε t) a := funext fun ε => by
      simp [s_shift, τ_fun, c3a_deriv_shift (s ε) (physicalHitTime ε i z) (τ_fun ε)]
    rwa [hL_eq, hR_eq] at h1
  exact ⟨hpos_t, hvel_t⟩

/-! ### Part 6: Source overlap velocity proportionality & physical hit-transition congruence -/

private theorem c3a_overlap_graph_deriv
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {R : SourceStageReadout} {i j : K5Chart} {x0 : MPt} {q0 : K5Dir}
    (φ : ℂ → P9Pt → P9Pt)
    (hFL_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
      φ u.1 (k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q0))
    (hFR_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
      k5Jet1 (R.lift.graph u.1 j u.2.1) (k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q0))
    (hact_nhds : ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q0), ∀ m : Fin 5,
      jetTrunc N (fun ε => φ ε (k5Jet1 (R.lift.graph ε i p.1) p.2) m) =
      jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε j p.1) (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2) m))
    (v : MPt) :
    ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q0), ∀ m : Fin 5,
      jetTrunc N (fun ε => fderiv ℂ (fun y => φ ε (k5Jet1 (R.lift.graph ε i y) p.2) m) p.1 v) =
      jetTrunc N (fun ε => fderiv ℂ (fun y =>
        k5Jet1 (R.lift.graph ε j y) (k5DirProj (φ ε) (R.lift.graph ε i y) p.2) m) p.1 v) := by
  refine Filter.eventually_all.2 fun m => ?_
  let pack : (Index ⊕ Fin 2 → ℂ) → MPt × K5Dir := fun u => (fun a => u (Sum.inl a), fun s => u (Sum.inr s))
  let unpack : MPt × K5Dir → (Index ⊕ Fin 2 → ℂ) := fun p => Sum.elim p.1 p.2
  have hpack_an : ∀ u, AnalyticAt ℂ pack u := fun _ =>
    (AnalyticAt.pi fun a => c3a_proj_an (Sum.inl a)).prod (AnalyticAt.pi fun s => c3a_proj_an (Sum.inr s))
  have hunpack_cont : Continuous unpack := continuous_pi fun s => by
    cases s
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  let FL : ℂ × (Index ⊕ Fin 2 → ℂ) → ℂ := fun u =>
    φ u.1 (k5Jet1 (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2) m
  let FR : ℂ × (Index ⊕ Fin 2 → ℂ) → ℂ := fun u =>
    k5Jet1 (R.lift.graph u.1 j (pack u.2).1) (k5DirProj (φ u.1) (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2) m
  have hFL : AnalyticAt ℂ FL (0, unpack (x0, q0)) :=
    c3a_comp (hFL_an m) (analyticAt_fst.prod ((hpack_an _).comp analyticAt_snd)) (by simp [pack, unpack])
  have hFR : AnalyticAt ℂ FR (0, unpack (x0, q0)) :=
    c3a_comp (g := fun u : ℂ × MPt × K5Dir =>
        k5Jet1 (R.lift.graph u.1 j u.2.1) (k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) m)
      (hFR_an m) (analyticAt_fst.prod ((hpack_an _).comp analyticAt_snd)) (by simp [pack, unpack])
  have hpu0 : pack (unpack (x0, q0)) = (x0, q0) := by
    ext a <;> rfl
  have hsub0 : ∀ᶠ u in 𝓝 (unpack (x0, q0)), jetTrunc N (fun ε => FL (ε, u) - FR (ε, u)) = 0 := by
    filter_upwards [(hpack_an (unpack (x0, q0))).continuousAt.eventually
        (by change ∀ᶠ p in 𝓝 (pack (unpack (x0, q0))), _; rw [hpu0]; exact hact_nhds),
      (continuousAt_const.prodMk continuousAt_id).eventually hFL.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hFR.eventually_analyticAt] with u hu hFLu hFRu
    dsimp only [id] at hFLu hFRu
    rw [c3a_jt_sub jetCalc N (c3a_slice_eps hFLu) (c3a_slice_eps hFRu), hu m, sub_self]
  have hfd0 := c3a_jt_fderiv_zero jetCalc N (fun u => FL u - FR u) (unpack (x0, q0))
    (hFL.fun_sub hFR) hsub0 (Sum.elim v 0)
  have hline_f : ∀ (ε : ℂ) (p : MPt × K5Dir), HasFDerivAt (fun y : MPt => (ε, unpack (y, p.2)))
      ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.pi fun s => match s with
        | .inl a => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a
        | .inr _ => 0)) p.1 := fun ε p => by
    refine (hasFDerivAt_const ε p.1).prodMk ?_
    rw [hasFDerivAt_pi]; intro s; cases s
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) _).hasFDerivAt
    · exact hasFDerivAt_const _ p.1
  have hv_eq : (ContinuousLinearMap.pi (fun s : Index ⊕ Fin 2 => match s with
      | .inl a => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a
      | .inr _ => (0 : MPt →L[ℂ] ℂ))) v = Sum.elim v 0 := funext fun s => by cases s <;> rfl
  filter_upwards [hunpack_cont.continuousAt.eventually hfd0,
    hunpack_cont.continuousAt.eventually ((continuousAt_const.prodMk continuousAt_id).eventually hFL.eventually_analyticAt),
    hunpack_cont.continuousAt.eventually ((continuousAt_const.prodMk continuousAt_id).eventually hFR.eventually_analyticAt)] with p hp hFLp hFRp
  dsimp only [id] at hFLp hFRp
  have hFLd_eq : (fun ε => fderiv ℂ FL (ε, unpack p) (0, Sum.elim v 0)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun y => φ ε (k5Jet1 (R.lift.graph ε i y) p.2) m) p.1 v := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hFLp.eventually_analyticAt] with ε hε
    have hcomp := HasFDerivAt.comp p.1 hε.differentiableAt.hasFDerivAt (hline_f ε p)
    have hfun : (FL ∘ fun y : MPt => (ε, unpack (y, p.2))) = fun y => φ ε (k5Jet1 (R.lift.graph ε i y) p.2) m :=
      funext fun y => by simp [FL, pack, unpack]
    rw [hfun] at hcomp
    have hval := (congrArg (fun L : MPt →L[ℂ] ℂ => L v) hcomp.fderiv).symm
    simpa [hv_eq] using hval
  have hFRd_eq : (fun ε => fderiv ℂ FR (ε, unpack p) (0, Sum.elim v 0)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun y =>
        k5Jet1 (R.lift.graph ε j y) (k5DirProj (φ ε) (R.lift.graph ε i y) p.2) m) p.1 v := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hFRp.eventually_analyticAt] with ε hε
    have hcomp := HasFDerivAt.comp p.1 hε.differentiableAt.hasFDerivAt (hline_f ε p)
    have hfun : (FR ∘ fun y : MPt => (ε, unpack (y, p.2))) = fun y =>
        k5Jet1 (R.lift.graph ε j y) (k5DirProj (φ ε) (R.lift.graph ε i y) p.2) m :=
      funext fun y => by simp [FR, pack, unpack]
    rw [hfun] at hcomp
    have hval := (congrArg (fun L : MPt →L[ℂ] ℂ => L v) hcomp.fderiv).symm
    simpa [hv_eq] using hval
  have hsub_fd : (fun ε => fderiv ℂ (fun u => FL u - FR u) (ε, unpack p) (0, Sum.elim v 0)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ FL (ε, unpack p) (0, Sum.elim v 0) - fderiv ℂ FR (ε, unpack p) (0, Sum.elim v 0) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hFLp.eventually_analyticAt,
      (continuousAt_id.prodMk continuousAt_const).eventually hFRp.eventually_analyticAt] with ε h1 h2
    have hs := h1.differentiableAt.hasFDerivAt.fun_sub h2.differentiableAt.hasFDerivAt
    exact congrArg (fun L : (ℂ × (Index ⊕ Fin 2 → ℂ)) →L[ℂ] ℂ => L (0, Sum.elim v 0)) hs.fderiv
  rw [c3a_jt_congr jetCalc N hsub_fd] at hp
  have hFLd_an : AnalyticAt ℂ (fun ε => fderiv ℂ FL (ε, unpack p) (0, Sum.elim v 0)) 0 :=
    c3a_comp ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Sum.elim v 0)).analyticAt (fderiv ℂ FL (0, unpack p)))
      (c3a_slice_eps hFLp.fderiv) rfl
  have hFRd_an : AnalyticAt ℂ (fun ε => fderiv ℂ FR (ε, unpack p) (0, Sum.elim v 0)) 0 :=
    c3a_comp ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Sum.elim v 0)).analyticAt (fderiv ℂ FR (0, unpack p)))
      (c3a_slice_eps hFRp.fderiv) rfl
  rw [c3a_jt_sub jetCalc N hFLd_an hFRd_an] at hp
  rw [← c3a_jt_congr jetCalc N hFLd_eq, ← c3a_jt_congr jetCalc N hFRd_eq]
  exact sub_eq_zero.1 hp

private theorem c3a_overlap_covector_nhds
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout} {i j : K5Chart} {z : P9Pt} {x0 : MPt} {q0 : K5Dir}
    (hC : IsFiniteContactStage C) (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hJet0 : k5Jet1 (R.lift.graph 0 i x0) q0 = z) (hz : z ∈ C.overlap i j)
    (φ : ℂ → P9Pt → P9Pt) (c_mul : ℂ → P9Pt → ℂ)
    (hφ_def : φ = fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w)
    (hc_def : c_mul = fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w)
    (hφ_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × P9Pt => φ u.1 u.2 m) (0, z))
    (hc_an : AnalyticAt ℂ (fun u : ℂ × P9Pt => c_mul u.1 u.2) (0, z))
    (hgi_an : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => R.lift.graph u.1 i u.2.1 u.2.2) (0, x0, q0))
    (hgj_an : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => R.lift.graph u.1 j u.2.1 u.2.2)
      (0, x0, k5DirProj (φ 0) (R.lift.graph 0 i x0) q0))
    (hJet_i_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2 m) (0, x0, q0))
    (hQ_j_an : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) (0, x0, q0))
    (hJet_j_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
      k5Jet1 (R.lift.graph u.1 j u.2.1) (k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q0))
    (hact_nhds : ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q0), ∀ m : Fin 5,
      jetTrunc N (fun ε => φ ε (k5Jet1 (R.lift.graph ε i p.1) p.2) m) =
      jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε j p.1) (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2) m))
    (v : MPt) :
    ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q0),
      jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2)) p.1 v) =
      jetTrunc N (fun ε => c_mul ε (k5Jet1 (R.lift.graph ε i p.1) p.2) *
        fderiv ℂ (fun y => R.lift.graph ε i y p.2) p.1 v) := by
  have hJet_i_pi : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2) (0, x0, q0) :=
    AnalyticAt.pi hJet_i_an
  have hφ_comp_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
      φ u.1 (k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q0) := fun m =>
    c3a_comp (hφ_an m) (analyticAt_fst.prod hJet_i_pi) (Prod.ext rfl hJet0)
  have hderiv_all := c3a_overlap_graph_deriv jetCalc φ hφ_comp_an hJet_j_an hact_nhds v
  have hcont_J0 : ContinuousAt (fun p : MPt × K5Dir => k5Jet1 (R.lift.graph 0 i p.1) p.2) (x0, q0) :=
    (c3a_slice_x hJet_i_pi).continuousAt
  have hgj_base_nhds : ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q0),
      AnalyticAt ℂ (fun q : ℂ × MPt × K5Dir => R.lift.graph q.1 j q.2.1 q.2.2)
        (0, p.1, k5DirProj (φ 0) (R.lift.graph 0 i p.1) p.2) :=
    (continuousAt_const.prodMk (continuousAt_fst.prodMk (c3a_slice_x hQ_j_an).continuousAt)).eventually hgj_an.eventually_analyticAt
  filter_upwards [hact_nhds, hderiv_all, hgj_base_nhds,
    (continuousAt_const.prodMk continuousAt_id).eventually hgi_an.eventually_analyticAt,
    (continuousAt_const.prodMk continuousAt_id).eventually hQ_j_an.eventually_analyticAt,
    (continuousAt_const.prodMk continuousAt_id).eventually hJet_i_pi.eventually_analyticAt,
    (continuousAt_const.prodMk continuousAt_id).eventually (AnalyticAt.pi hJet_j_an).eventually_analyticAt,
    (continuousAt_const.prodMk continuousAt_id).eventually (AnalyticAt.pi hφ_comp_an).eventually_analyticAt,
    hcont_J0.eventually ((hC.2.1 i j).1.mem_nhds (by dsimp only; rwa [hJet0])),
    hcont_J0.eventually (show ∀ᶠ w in 𝓝 (k5Jet1 (R.lift.graph 0 i x0) q0), AnalyticAt ℂ (fun u : ℂ × P9Pt => φ u.1 u.2) (0, w) from
      (continuousAt_const.prodMk continuousAt_id).eventually (by rw [hJet0]; exact (AnalyticAt.pi hφ_an).eventually_analyticAt)),
    hcont_J0.eventually (show ∀ᶠ w in 𝓝 (k5Jet1 (R.lift.graph 0 i x0) q0), AnalyticAt ℂ (fun u : ℂ × P9Pt => c_mul u.1 u.2) (0, w) from
      (continuousAt_const.prodMk continuousAt_id).eventually (by rw [hJet0]; exact hc_an.eventually_analyticAt))]
    with p hp_act hp_der hgj_p0 hgi_p hQj_p hJi_p hJj_p hφc_p hJov_p hφw_p hcw_p
  let A_p : ℂ → P9Pt := fun ε => k5Jet1 (R.lift.graph ε i p.1) p.2
  let B_p : ℂ → P9Pt := fun ε => φ ε (A_p ε)
  let C_p : ℂ → P9Pt := fun ε => k5Jet1 (R.lift.graph ε j p.1) (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2)
  let dA_p : ℂ → P9Pt := fun ε => fderiv ℂ (fun y => k5Jet1 (R.lift.graph ε i y) p.2) p.1 v
  let dB_p : ℂ → P9Pt := fun ε => fderiv ℂ (fun y => φ ε (k5Jet1 (R.lift.graph ε i y) p.2)) p.1 v
  let dC_p : ℂ → P9Pt := fun ε => fderiv ℂ (fun y => k5Jet1 (R.lift.graph ε j y) (k5DirProj (φ ε) (R.lift.graph ε i y) p.2)) p.1 v
  have hA_an : ∀ m, AnalyticAt ℂ (fun ε => A_p ε m) 0 := fun m => c3a_slice_eps ((c3a_proj_an m).comp hJi_p)
  have hB_an : ∀ m, AnalyticAt ℂ (fun ε => B_p ε m) 0 := fun m => c3a_slice_eps ((c3a_proj_an m).comp hφc_p)
  have hC_an : ∀ m, AnalyticAt ℂ (fun ε => C_p ε m) 0 := fun m => c3a_slice_eps ((c3a_proj_an m).comp hJj_p)
  have hd_an : ∀ (G : ℂ × MPt × K5Dir → P9Pt), AnalyticAt ℂ G (0, p) → ∀ (m : Fin 5),
      AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => G (ε, y, p.2)) p.1 v m) 0 := fun G hG m => by
    have h1 : AnalyticAt ℂ (fun u : ℂ × MPt => G (u.1, u.2, p.2) m) (0, p.1) :=
      c3a_comp (c3a_proj_comp m hG) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
    refine (c3a_slice_eps (c3a_analyticAt_param_fderiv_vec jetCalc h1 v)).congr ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hG.eventually_analyticAt] with ε hε
    exact c3a_fderiv_apply (c3a_comp hε (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).differentiableAt m
  have hdA_an : ∀ m, AnalyticAt ℂ (fun ε => dA_p ε m) 0 := hd_an _ hJi_p
  have hdB_an : ∀ m, AnalyticAt ℂ (fun ε => dB_p ε m) 0 := hd_an _ hφc_p
  have hdC_an : ∀ m, AnalyticAt ℂ (fun ε => dC_p ε m) 0 := hd_an _ hJj_p
  have hR_leg : (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2)) p.1 v) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => k5Alpha (C_p ε) (dC_p ε) := by
    have hcont_Q : ContinuousAt (fun ε => (ε, p.1, k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2)) 0 :=
      continuousAt_id.prodMk (continuousAt_const.prodMk (c3a_slice_eps hQj_p).continuousAt)
    filter_upwards [hcont_Q.eventually hgj_p0.eventually_analyticAt,
      (continuousAt_id.prodMk continuousAt_const).eventually hQj_p.eventually_analyticAt] with ε hgjε hQjε
    exact (c3a_legendre_contact_identity (c3a_slice_x hgjε)
      (c3a_comp hQjε (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl) v).symm
  have hα_BC : jetTrunc N (fun ε => k5Alpha (C_p ε) (dC_p ε)) = jetTrunc N (fun ε => k5Alpha (B_p ε) (dB_p ε)) := by
    have hd_m : ∀ m : Fin 5, jetTrunc N (fun ε => dB_p ε m) = jetTrunc N (fun ε => dC_p ε m) := fun m => by
      have hL : (fun ε => dB_p ε m) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (fun y => φ ε (k5Jet1 (R.lift.graph ε i y) p.2) m) p.1 v := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hφc_p.eventually_analyticAt] with ε hε
        exact (c3a_fderiv_apply (c3a_comp hε (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).differentiableAt m).symm
      have hR' : (fun ε => dC_p ε m) =ᶠ[𝓝 (0 : ℂ)] fun ε => fderiv ℂ (fun y => k5Jet1 (R.lift.graph ε j y) (k5DirProj (φ ε) (R.lift.graph ε i y) p.2) m) p.1 v := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hJj_p.eventually_analyticAt] with ε hε
        exact (c3a_fderiv_apply (c3a_comp hε (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).differentiableAt m).symm
      rw [c3a_jt_congr jetCalc N hL, c3a_jt_congr jetCalc N hR']; exact hp_der m
    unfold k5Alpha
    rw [c3a_jt_add jetCalc N ((hdC_an 0).fun_add ((hC_an 2).fun_mul (hdC_an 1))) ((hC_an 3).fun_mul (hdC_an 4)),
      c3a_jt_add jetCalc N (hdC_an 0) ((hC_an 2).fun_mul (hdC_an 1)),
      c3a_jt_mul jetCalc N (hC_an 2) (hdC_an 1), c3a_jt_mul jetCalc N (hC_an 3) (hdC_an 4),
      c3a_jt_add jetCalc N ((hdB_an 0).fun_add ((hB_an 2).fun_mul (hdB_an 1))) ((hB_an 3).fun_mul (hdB_an 4)),
      c3a_jt_add jetCalc N (hdB_an 0) ((hB_an 2).fun_mul (hdB_an 1)),
      c3a_jt_mul jetCalc N (hB_an 2) (hdB_an 1), c3a_jt_mul jetCalc N (hB_an 3) (hdB_an 4),
      hp_act 2, hp_act 3, hd_m 0, hd_m 1, hd_m 4]
  have hα_BA : jetTrunc N (fun ε => k5Alpha (B_p ε) (dB_p ε)) =
      jetTrunc N (fun ε => c_mul ε (A_p ε) * k5Alpha (A_p ε) (dA_p ε)) := by
    have hchain : (fun ε => k5Alpha (B_p ε) (dB_p ε)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ m : Fin 5, dA_p ε m * k5Alpha (φ ε (A_p ε)) (fderiv ℂ (φ ε) (A_p ε) (Pi.single m 1)) := by
      filter_upwards [(continuousAt_id.prodMk (AnalyticAt.pi hA_an).continuousAt).eventually hφw_p.eventually_analyticAt,
        (continuousAt_id.prodMk continuousAt_const).eventually hJi_p.eventually_analyticAt] with ε hφε hJε
      have hcomp := HasFDerivAt.comp p.1 (c3a_slice_x hφε).differentiableAt.hasFDerivAt
        (c3a_comp hJε (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).differentiableAt.hasFDerivAt
      have hdB_eq : dB_p ε = fderiv ℂ (φ ε) (A_p ε) (dA_p ε) :=
        congrArg (fun L : MPt →L[ℂ] P9Pt => L v) hcomp.fderiv
      rw [hdB_eq, c3a_fderiv_vec_expand]
      change k5AlphaCLM (φ ε (A_p ε)) (∑ m : Fin 5, dA_p ε m • fderiv ℂ (φ ε) (A_p ε) (Pi.single m 1)) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul]; rfl
    have hsum_R : (fun ε => c_mul ε (A_p ε) * k5Alpha (A_p ε) (dA_p ε)) =
        fun ε => ∑ m : Fin 5, dA_p ε m * (c_mul ε (A_p ε) * k5Alpha (A_p ε) (Pi.single m 1)) := funext fun ε => by
      have hlin : k5Alpha (A_p ε) (dA_p ε) = ∑ m : Fin 5, dA_p ε m * k5Alpha (A_p ε) (Pi.single m 1) := by
        have h1 : dA_p ε = ∑ m : Fin 5, dA_p ε m • (Pi.single m 1 : P9Pt) := funext fun q => by simp [Finset.sum_apply, Pi.single_apply]
        change k5AlphaCLM (A_p ε) (dA_p ε) = _; conv_lhs => rw [h1, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul]; rfl
      rw [hlin, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    have hmul_m : ∀ m : Fin 5,
        AnalyticAt ℂ (fun ε => k5Alpha (φ ε (A_p ε)) (fderiv ℂ (φ ε) (A_p ε) (Pi.single m 1))) 0 ∧
        AnalyticAt ℂ (fun ε => c_mul ε (A_p ε) * k5Alpha (A_p ε) (Pi.single m 1)) 0 ∧
        jetTrunc N (fun ε => k5Alpha (φ ε (A_p ε)) (fderiv ℂ (φ ε) (A_p ε) (Pi.single m 1))) =
          jetTrunc N (fun ε => c_mul ε (A_p ε) * k5Alpha (A_p ε) (Pi.single m 1)) := fun m => by
      have hφm_an : ∀ q : Fin 5, AnalyticAt ℂ (fun u : ℂ × P9Pt => fderiv ℂ (fun w => φ u.1 w q) u.2 (Pi.single m 1)) (0, A_p 0) :=
        fun q => c3a_analyticAt_param_fderiv jetCalc ((c3a_proj_an q).comp hφw_p) m
      have hL_an_w : AnalyticAt ℂ (fun u : ℂ × P9Pt => k5Alpha (φ u.1 u.2) (fderiv ℂ (φ u.1) u.2 (Pi.single m 1))) (0, A_p 0) := by
        refine (((hφm_an 0).fun_add (((c3a_proj_an 2).comp hφw_p).fun_mul (hφm_an 1))).fun_add
          (((c3a_proj_an 3).comp hφw_p).fun_mul (hφm_an 4))).congr ?_
        filter_upwards [hφw_p.eventually_analyticAt] with u hu
        have hd := (c3a_slice_x hu).differentiableAt
        simp [k5Alpha, c3a_fderiv_apply hd]
      have hR_an_w : AnalyticAt ℂ (fun u : ℂ × P9Pt => c_mul u.1 u.2 * k5Alpha u.2 (Pi.single m 1)) (0, A_p 0) :=
        hcw_p.fun_mul ((analyticAt_const.fun_add (((c3a_proj_an 2).comp analyticAt_snd).fun_mul analyticAt_const)).fun_add
          (((c3a_proj_an 3).comp analyticAt_snd).fun_mul analyticAt_const))
      have hA_pi : AnalyticAt ℂ A_p 0 := AnalyticAt.pi hA_an
      refine ⟨c3a_slice_curve hL_an_w hA_pi, c3a_slice_curve hR_an_w hA_pi, ?_⟩
      exact c3a_jt_comp_eq_vec jetCalc N
        (fun u => k5Alpha (φ u.1 u.2) (fderiv ℂ (φ u.1) u.2 (Pi.single m 1)))
        (fun u => c_mul u.1 u.2 * k5Alpha u.2 (Pi.single m 1))
        A_p (A_p 0) rfl hL_an_w hR_an_w hA_an
        (Filter.eventually_of_mem ((hC.2.1 i j).1.mem_nhds hJov_p) fun w hw => by
          simpa only [hφ_def, hc_def] using hMul.1.2.1 i j w hw (Pi.single m 1))
    rw [c3a_jt_congr jetCalc N hchain, hsum_R, c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [c3a_jt_mul jetCalc N (hdA_an m) (hmul_m m).1, c3a_jt_mul jetCalc N (hdA_an m) (hmul_m m).2.1, (hmul_m m).2.2]
    · intro m _; exact (hdA_an m).fun_mul (hmul_m m).2.1
    · intro m _; exact (hdA_an m).fun_mul (hmul_m m).1
  have hL_leg : (fun ε => c_mul ε (A_p ε) * k5Alpha (A_p ε) (dA_p ε)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => c_mul ε (A_p ε) * fderiv ℂ (fun y => R.lift.graph ε i y p.2) p.1 v := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hgi_p.eventually_analyticAt] with ε hgiε
    rw [c3a_legendre_contact_identity (c3a_slice_x hgiε) analyticAt_const v]
  rw [c3a_jt_congr jetCalc N hR_leg, hα_BC, hα_BA, c3a_jt_congr jetCalc N hL_leg]

private theorem c3a_overlap_covector_pair
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ}
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R)
    (hAn : IsAnalyticSourceReadout C R) (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hRdir : R_sm ≤ R.directionRadius)
    (hOv : ∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hHit0 : ∀ i j, ∀ z ∈ C.overlap i j, R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    let φ : ℂ → P9Pt → P9Pt := fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
    let c_mul : ℂ → P9Pt → ℂ := fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w
    ∀ v : MPt,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε j (φ ε z) 0)) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) v) =
      jetTrunc N (fun ε => c_mul ε z * metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
        (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) := by
  intro φ c_mul
  have hzi : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hφ0 : φ 0 z = k5Transition i j z := hMul.2.2 i j z hz
  have hzj_ov : φ 0 z ∈ C.overlap j i := by
    have hpt : (fun q => residue N (C.point i j z q)) = φ 0 z := funext fun q => by
      rw [(hR.2.2.2.2 i j z hz q).2, c3a_residue_jetTrunc]
    rw [← hpt]; exact (hC.2.2.2.2.2.1 i j z hz).1
  have hz_tube : z ∈ k5Tube δ_sm R_sm := (hOv i j hz).1
  have hzj_big : φ 0 z ∈ k5Tube δ_big R_big :=
    c3a_closure_k5Tube_subset hδlt hRlt (subset_closure (by rw [hφ0]; exact (hOv i j hz).2.2))
  have hτ_mem : R.lift.hitTime 0 i j z ∈ Metric.ball (0 : ℂ) ρ_ray := by
    rw [c3a_mem_ball_zero, (hHit0 i j z hz).1]; exact (hHit0 i j z hz).2
  have hτ_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hφ_an : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => φ v.1 v.2 q) (0, z) := fun q => (hR.2.2.2.2 i j z hz q).1
  have hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ ε z q) 0 := fun q => c3a_slice_eps (hφ_an q)
  have hc_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => c_mul v.1 v.2) (0, z) := (hMul.1.1 i j z hz).1
  have hc_z_an : AnalyticAt ℂ (fun ε => c_mul ε z) 0 := c3a_slice_eps hc_an
  have hx_match : ∀ b : Index,
      jetTrunc N (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
        jetTrunc N (fun ε => R.lift.rayPoint ε j (φ ε z) 0 b) := (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
  let x0 : MPt := R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)
  have hx0_eq : x0 = ft2RayBase j (φ 0 z) := funext fun b => by
    simpa [x0, (hBig j (φ 0 z) hzj_big).2.1] using c3a_jt_eval_zero jetCalc N (hx_match b)
  have hx0_rPt : x0 ∈ Metric.ball (0 : MPt) R.pointRadius := by
    rw [hx0_eq, c3a_mem_ball_zero]; exact (hBig j (φ 0 z) hzj_big).2.2.trans (hRρ.trans_le (hρ₀r.trans hrPt))
  have hray_i_an := (hAn.2.2.2.1 i z (Or.inl hzi) _ (hdom i z hzi hτ_mem)).1
  have hdir_i_an := (hAn.2.2.2.1 i z (Or.inl hzi) _ (hdom i z hzi hτ_mem)).2.1
  let q_i : ℂ → K5Dir := fun ε => ![(R.lift.rayDir ε i z (R.lift.hitTime ε i j z)).1,
    (R.lift.rayDir ε i z (R.lift.hitTime ε i j z)).2]
  have hqi_an : ∀ s : Fin 2, AnalyticAt ℂ (fun ε => q_i ε s) 0 := fun s => by
    fin_cases s
    · exact analyticAt_fst.comp (c3a_slice_curve hdir_i_an hτ_an)
    · exact analyticAt_snd.comp (c3a_slice_curve hdir_i_an hτ_an)
  have hgi_an : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, x0, q_i 0) :=
    (hAn.2.2.2.1 i z (Or.inl hzi) _ (hdom i z hzi hτ_mem)).2.2.2.1
  have hJet_i_an : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph v.1 i v.2.1) v.2.2 m) (0, x0, q_i 0) := by
    have hd : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => fderiv ℂ (R.lift.graph v.1 i v.2.1) v.2.2 (Pi.single s 1)) (0, x0, q_i 0) := fun s =>
      c3a_comp (c3a_analyticAt_param_fderiv jetCalc
        (F := fun p : (ℂ × MPt) × K5Dir => R.lift.graph p.1.1 i p.1.2 p.2)
        (c3a_comp hgi_an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl) s)
        ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)) rfl
    intro m; fin_cases m
    · exact hgi_an.fun_sub (((c3a_proj_an (0 : Fin 2)).comp (analyticAt_snd.comp analyticAt_snd)).fun_mul (hd 0))
    · exact hd 0
    · exact (c3a_proj_an (0 : Fin 2)).comp (analyticAt_snd.comp analyticAt_snd)
    · exact (hd 1).fun_neg
    · exact (c3a_proj_an (1 : Fin 2)).comp (analyticAt_snd.comp analyticAt_snd)
  have hinc_i : ∀ m : Fin 5,
      jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε) m) =
        jetTrunc N (fun _ => z m) := fun m => by
    have hcurve : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        (p.1, R.lift.rayPoint p.1 i z p.2, ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2]))
        (0, R.lift.hitTime 0 i j z) :=
      analyticAt_fst.prod ((AnalyticAt.pi hray_i_an).prod
        (AnalyticAt.pi fun s => by fin_cases s; exact analyticAt_fst.comp hdir_i_an; exact analyticAt_snd.comp hdir_i_an))
    exact c3a_jt_comp_eq_1d jetCalc N
      (fun p => k5Jet1 (R.lift.graph p.1 i (R.lift.rayPoint p.1 i z p.2))
        ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2] m)
      (fun _ => z m)
      (fun ε => R.lift.hitTime ε i j z) (R.lift.hitTime 0 i j z) rfl
      (c3a_comp (g := fun v : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph v.1 i v.2.1) v.2.2 m) (hJet_i_an m) hcurve rfl) analyticAt_const hτ_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ_mem) fun t ht =>
        (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.1 t (hdom i z hzi ht) m)
  have hJet0_eq : k5Jet1 (R.lift.graph 0 i x0) (q_i 0) = z := funext fun m => c3a_jt_eval_zero jetCalc N (hinc_i m)
  have hqi0_lt : ‖q_i 0‖ < R.directionRadius := by
    have hqi0 : q_i 0 = ![z 2, z 4] := funext fun s => by
      fin_cases s
      · simpa [k5Jet1] using congrFun hJet0_eq 2
      · simpa [k5Jet1] using congrFun hJet0_eq 4
    rw [hqi0, pi_norm_lt_iff (lt_trans (by norm_num : (0 : ℝ) < 1) hR.2.1)]
    intro s; fin_cases s; exact hz_tube.2.2.2.1.trans_le hRdir; exact hz_tube.2.2.2.2.trans_le hRdir
  have hgj_an := hAn.2.1 i j x0 hx0_rPt (q_i 0) hqi0_lt (by rwa [hJet0_eq])
  have hdirProj0 : k5DirProj (φ 0) (R.lift.graph 0 i x0) (q_i 0) = ![φ 0 z 2, φ 0 z 4] := by simp [k5DirProj, hJet0_eq]
  have hQ_j_an : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) (0, x0, q_i 0) := by
    have hc : ∀ m, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => φ u.1 (k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q_i 0) :=
      fun m => c3a_comp (hφ_an m) (analyticAt_fst.prod (AnalyticAt.pi hJet_i_an)) (by simp [hJet0_eq])
    exact AnalyticAt.pi fun s => by fin_cases s; exact hc 2; exact hc 4
  have hJet_j_an : ∀ m : Fin 5, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
      k5Jet1 (R.lift.graph u.1 j u.2.1) (k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) m) (0, x0, q_i 0) := by
    have hd : ∀ s : Fin 2, AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir =>
        fderiv ℂ (R.lift.graph u.1 j u.2.1) (k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2) (Pi.single s 1)) (0, x0, q_i 0) := fun s =>
      c3a_comp (c3a_analyticAt_param_fderiv jetCalc
        (F := fun p : (ℂ × MPt) × K5Dir => R.lift.graph p.1.1 j p.1.2 p.2)
        (c3a_comp hgj_an ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl) s)
        ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod hQ_j_an) rfl
    have hgjc := c3a_comp hgj_an (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hQ_j_an)) rfl
    intro m; fin_cases m
    · exact hgjc.fun_sub (((c3a_proj_an (0 : Fin 2)).comp hQ_j_an).fun_mul (hd 0))
    · exact hd 0
    · exact (c3a_proj_an (0 : Fin 2)).comp hQ_j_an
    · exact (hd 1).fun_neg
    · exact (c3a_proj_an (1 : Fin 2)).comp hQ_j_an
  have hact_nhds : ∀ᶠ p : MPt × K5Dir in 𝓝 (x0, q_i 0), ∀ m : Fin 5,
      jetTrunc N (fun ε => φ ε (k5Jet1 (R.lift.graph ε i p.1) p.2) m) =
      jetTrunc N (fun ε => k5Jet1 (R.lift.graph ε j p.1) (k5DirProj (φ ε) (R.lift.graph ε i p.1) p.2) m) := by
    filter_upwards [((Metric.isOpen_ball (x := (0 : MPt)) (ε := R.pointRadius)).prod
        (Metric.isOpen_ball (x := (0 : K5Dir)) (ε := R.directionRadius))).mem_nhds
        ⟨hx0_rPt, c3a_mem_ball_zero.2 hqi0_lt⟩,
      (c3a_slice_x (AnalyticAt.pi hJet_i_an)).continuousAt.eventually
        ((hC.2.1 i j).1.mem_nhds (by change k5Jet1 (R.lift.graph 0 i x0) (q_i 0) ∈ C.overlap i j; rw [hJet0_eq]; exact hz))] with p hp hJov m
    exact hR.2.2.1.2.2.1 i j p.1 hp.1 p.2 (c3a_mem_ball_zero.1 hp.2) hJov m
  have haux_an_x0 : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b) (0, x0) :=
    fun a b => hAn.2.2.1 x0 hx0_rPt a b
  have hray_j_an := (hBig j (φ 0 z) hzj_big).1
  have hray_j_re : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => R.lift.rayPoint q.1.1 j q.1.2 q.2) ((0, φ 0 z), 0) :=
    AnalyticAt.pi fun b => c3a_comp (hray_j_an b)
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have hd_ray_j_an : ∀ b, AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (R.lift.rayPoint p.1 j p.2) 0 b) (0, φ 0 z) :=
    fun b => c3a_comp (c3a_analyticAt_deriv_vec jetCalc hray_j_re b) (analyticAt_id.prod analyticAt_const) rfl
  have hd_ray_i_an : ∀ b, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 b) (0, R.lift.hitTime 0 i j z) :=
    fun b => c3a_analyticAt_deriv_vec jetCalc (AnalyticAt.pi hray_i_an) b
  have hpair_eq : ∀ v : MPt,
      jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε j (φ ε z) 0)) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) v) =
      jetTrunc N (fun ε => c_mul ε z * metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
        (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) := by
    intro v
    have hcov_nhds := c3a_overlap_covector_nhds jetCalc hC hMul hJet0_eq hz φ c_mul rfl rfl
      hφ_an hc_an hgi_an hgj_an hJet_i_an hQ_j_an hJet_j_an hact_nhds v
    let pack : (Index ⊕ Fin 2 → ℂ) → MPt × K5Dir := fun u => (fun a => u (Sum.inl a), fun s => u (Sum.inr s))
    have hpack_an : ∀ u, AnalyticAt ℂ pack u := fun _ =>
      (AnalyticAt.pi fun a => c3a_proj_an (Sum.inl a)).prod (AnalyticAt.pi fun s => c3a_proj_an (Sum.inr s))
    have hgi_df : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => fderiv ℂ (fun y => R.lift.graph u.1 i y u.2.2) u.2.1 v) (0, x0, q_i 0) :=
      c3a_comp (c3a_analyticAt_param_fderiv_vec jetCalc (F := fun p : (ℂ × K5Dir) × MPt => R.lift.graph p.1.1 i p.2 p.1.2)
        (c3a_comp hgi_an ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl) v)
        ((analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)).prod (analyticAt_fst.comp analyticAt_snd)) rfl
    have hgj_df : AnalyticAt ℂ (fun u : ℂ × MPt × K5Dir => fderiv ℂ (fun y => R.lift.graph u.1 j y u.2.2) u.2.1 v)
        (0, x0, k5DirProj (φ 0) (R.lift.graph 0 i x0) (q_i 0)) :=
      c3a_comp (c3a_analyticAt_param_fderiv_vec jetCalc (F := fun p : (ℂ × K5Dir) × MPt => R.lift.graph p.1.1 j p.2 p.1.2)
        (c3a_comp hgj_an ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl) v)
        ((analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)).prod (analyticAt_fst.comp analyticAt_snd)) rfl
    let Y_mv : ℂ → Index ⊕ Fin 2 → ℂ := fun ε => Sum.elim (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) (q_i ε)
    have hY_an : ∀ s, AnalyticAt ℂ (fun ε => Y_mv ε s) 0 := fun s => by
      cases s with
      | inl b => exact c3a_slice_curve (hray_i_an b) hτ_an
      | inr t => exact hqi_an t
    have hray_i_pi : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, R.lift.hitTime 0 i j z) :=
      AnalyticAt.pi hray_i_an
    have hxiτ_pi : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) 0 :=
      c3a_slice_curve hray_i_pi hτ_an
    have hqi_pi : AnalyticAt ℂ q_i 0 := AnalyticAt.pi hqi_an
    have hφz_pi : AnalyticAt ℂ (fun ε => φ ε z) 0 := AnalyticAt.pi hφz_an
    have hpack_snd : AnalyticAt ℂ (fun u : ℂ × (Index ⊕ Fin 2 → ℂ) => (u.1, pack u.2)) (0, Y_mv 0) :=
      analyticAt_fst.prod ((hpack_an _).comp analyticAt_snd)
    have hpack_y0 : pack (Y_mv 0) = (x0, q_i 0) := by ext a <;> rfl
    have hpack_0 : ((0 : ℂ), pack (Y_mv 0)) = (0, x0, q_i 0) := Prod.ext rfl hpack_y0
    have hsub_L : AnalyticAt ℂ (fun u : ℂ × (Index ⊕ Fin 2 → ℂ) =>
        fderiv ℂ (fun y => R.lift.graph u.1 j y (k5DirProj (φ u.1) (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2)) (pack u.2).1 v) (0, Y_mv 0) :=
      c3a_comp hgj_df (analyticAt_fst.prod ((analyticAt_fst.comp ((hpack_an _).comp analyticAt_snd)).prod
        (c3a_comp hQ_j_an hpack_snd hpack_0))) (by simp only [Function.comp_apply, hpack_y0])
    have hsub_R : AnalyticAt ℂ (fun u : ℂ × (Index ⊕ Fin 2 → ℂ) =>
        c_mul u.1 (k5Jet1 (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2) *
          fderiv ℂ (fun y => R.lift.graph u.1 i y (pack u.2).2) (pack u.2).1 v) (0, Y_mv 0) :=
      (c3a_comp hc_an (analyticAt_fst.prod (c3a_comp (AnalyticAt.pi hJet_i_an) hpack_snd hpack_0))
        (by rw [hpack_y0, hJet0_eq])).fun_mul
        (c3a_comp hgi_df hpack_snd hpack_0)
    have hsub_eq : jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y
          (k5DirProj (φ ε) (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)))
          (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) =
        jetTrunc N (fun ε => c_mul ε (k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)) *
          fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) :=
      c3a_jt_comp_eq_vec jetCalc N
        (fun u => fderiv ℂ (fun y => R.lift.graph u.1 j y (k5DirProj (φ u.1) (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2)) (pack u.2).1 v)
        (fun u => c_mul u.1 (k5Jet1 (R.lift.graph u.1 i (pack u.2).1) (pack u.2).2) *
          fderiv ℂ (fun y => R.lift.graph u.1 i y (pack u.2).2) (pack u.2).1 v)
        Y_mv (Y_mv 0) rfl hsub_L hsub_R hY_an
        ((hpack_an (Y_mv 0)).continuousAt.eventually
          (by change ∀ᶠ p in 𝓝 (pack (Y_mv 0)), _; rw [hpack_y0]; exact hcov_nhds))
    have hxj0_eq_x0 : R.lift.rayPoint 0 j (φ 0 z) 0 = x0 := by rw [(hBig j (φ 0 z) hzj_big).2.1, hx0_eq]
    have hLHS_congr : jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y ![φ ε z 2, φ ε z 4]) (R.lift.rayPoint ε j (φ ε z) 0) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y
          (k5DirProj (φ ε) (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)))
          (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) :=
      c3a_comp_congr_2 compCong N
        (fun u : ℂ × MPt × K5Dir => fderiv ℂ (fun y => R.lift.graph u.1 j y u.2.2) u.2.1 v)
        (fun ε => R.lift.rayPoint ε j (φ ε z) 0) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))
        (fun ε => ![φ ε z 2, φ ε z 4])
        (fun ε => k5DirProj (φ ε) (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε))
        x0 (k5DirProj (φ 0) (R.lift.graph 0 i x0) (q_i 0))
        hxj0_eq_x0 hdirProj0.symm
        (fun b => c3a_comp (hray_j_an b) (analyticAt_id.prod (hφz_pi.prod analyticAt_const)) rfl)
        (fun b => c3a_slice_curve (hray_i_an b) hτ_an)
        (fun t => by fin_cases t; exact hφz_an 2; exact hφz_an 4)
        (fun t => c3a_comp (g := fun u : ℂ × MPt × K5Dir => k5DirProj (φ u.1) (R.lift.graph u.1 i u.2.1) u.2.2 t)
          (c3a_proj_comp t hQ_j_an) (analyticAt_id.prod (hxiτ_pi.prod hqi_pi)) rfl)
        hgj_df
        (fun b => (hx_match b).symm)
        (fun t => by
          have hφc : ∀ m, jetTrunc N (fun ε => φ ε z m) =
              jetTrunc N (fun ε => φ ε (k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)) m) :=
            fun m => c3a_comp_congr compCong N (fun u : ℂ × P9Pt => φ u.1 u.2 m)
              (fun _ => z) (fun ε => k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)) z rfl
              (fun _ => analyticAt_const)
              (fun q => c3a_comp (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2 q)
                (hJet_i_an q) (analyticAt_id.prod (hxiτ_pi.prod hqi_pi)) rfl)
              (hφ_an m) (fun q => (hinc_i q).symm)
          fin_cases t
          · exact hφc 2
          · exact hφc 4)
    have hRHS_congr : jetTrunc N (fun ε => c_mul ε (k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε)) *
          fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) =
        jetTrunc N (fun ε => c_mul ε z * fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) := by
      have hJ_e : ∀ q, AnalyticAt ℂ (fun ε => k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε) q) 0 :=
        fun q => c3a_comp (g := fun u : ℂ × MPt × K5Dir => k5Jet1 (R.lift.graph u.1 i u.2.1) u.2.2 q)
          (hJet_i_an q) (analyticAt_id.prod (hxiτ_pi.prod hqi_pi)) rfl
      have hc1_an : AnalyticAt ℂ (fun ε => c_mul ε (k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε))) 0 :=
        c3a_slice_curve hc_an (AnalyticAt.pi hJ_e) hJet0_eq
      have hgi_e_an : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) 0 :=
        c3a_comp hgi_df (analyticAt_id.prod (hxiτ_pi.prod hqi_pi)) rfl
      rw [c3a_jt_mul jetCalc N hc1_an hgi_e_an, c3a_jt_mul jetCalc N hc_z_an hgi_e_an,
        c3a_comp_congr compCong N (fun u : ℂ × P9Pt => c_mul u.1 u.2)
          (fun ε => k5Jet1 (R.lift.graph ε i (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))) (q_i ε))
          (fun _ => z) z hJet0_eq hJ_e (fun _ => analyticAt_const) hc_an hinc_i]
    have hcov_eq := hLHS_congr.trans (hsub_eq.trans hRHS_congr)
    have hray_j0_pi : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 j p.2 0) (0, φ 0 z) :=
      AnalyticAt.pi fun b => c3a_comp (hray_j_an b) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
    have hgj_df_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => fderiv ℂ (fun y => R.lift.graph p.1 j y ![p.2 2, p.2 4]) (R.lift.rayPoint p.1 j p.2 0) v) (0, φ 0 z) :=
      c3a_comp hgj_df (analyticAt_fst.prod (hray_j0_pi.prod
        (AnalyticAt.pi fun s => by fin_cases s; exact c3a_proj_comp (2 : Fin 5) analyticAt_snd; exact c3a_proj_comp (4 : Fin 5) analyticAt_snd)))
        (Prod.ext rfl (Prod.ext hxj0_eq_x0 hdirProj0.symm))
    have hmp_j_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0)) (deriv (R.lift.rayPoint p.1 j p.2) 0) v) (0, φ 0 z) :=
      c3a_analyticAt_metricPair
        (fun a b => c3a_comp (haux_an_x0 a b) (analyticAt_fst.prod hray_j0_pi) (by simp [hx0_eq, (hBig j (φ 0 z) hzj_big).2.1]))
        hd_ray_j_an (fun _ => analyticAt_const)
    have hray_j_eq : jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε j (φ ε z) 0)) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε j y ![φ ε z 2, φ ε z 4]) (R.lift.rayPoint ε j (φ ε z) 0) v) := by
      refine c3a_jt_comp_eq_vec jetCalc N
        (fun p => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 j p.2 0)) (deriv (R.lift.rayPoint p.1 j p.2) 0) v)
        (fun p => fderiv ℂ (fun y => R.lift.graph p.1 j y ![p.2 2, p.2 4]) (R.lift.rayPoint p.1 j p.2 0) v)
        (fun ε => φ ε z) (φ 0 z) rfl hmp_j_w hgj_df_w hφz_an ?_
      filter_upwards [(hC.2.1 j i).1.mem_nhds hzj_ov] with w hw
      have h0dom : (0 : ℂ) ∈ R.rayDomain j w := hdom j w ((hC.2.1 j i).2 hw) (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg _) (hHit0 i j z hz).2))
      rw [(hR.2.2.1.2.2.2.2.2 j i w hw).2.2.2.1 0 h0dom v]
      have hAn_w := hAn.2.2.2.1 j w (Or.inl ((hC.2.1 j i).2 hw)) 0 h0dom
      exact c3a_comp_congr_2 compCong N
        (fun u : ℂ × MPt × K5Dir => fderiv ℂ (fun y => R.lift.graph u.1 j y u.2.2) u.2.1 v)
        (fun ε => R.lift.rayPoint ε j w 0) (fun ε => R.lift.rayPoint ε j w 0)
        (fun ε => ![(R.lift.rayDir ε j w 0).1, (R.lift.rayDir ε j w 0).2]) (fun _ => ![w 2, w 4])
        (R.lift.rayPoint 0 j w 0) ![(R.lift.rayDir 0 j w 0).1, (R.lift.rayDir 0 j w 0).2] rfl rfl
        (fun b => c3a_slice_eps (hAn_w.1 b)) (fun b => c3a_slice_eps (hAn_w.1 b))
        (fun t => by fin_cases t; exact analyticAt_fst.comp (c3a_slice_eps hAn_w.2.1); exact analyticAt_snd.comp (c3a_slice_eps hAn_w.2.1))
        (fun _ => analyticAt_const)
        (c3a_comp (c3a_analyticAt_param_fderiv_vec jetCalc (F := fun p : (ℂ × K5Dir) × MPt => R.lift.graph p.1.1 j p.2 p.1.2)
          (c3a_comp hAn_w.2.2.2.1 ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))) rfl) v)
          ((analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)).prod (analyticAt_fst.comp analyticAt_snd)) rfl)
        (fun _ => rfl)
        (fun t => by
          fin_cases t
          · exact (hR.2.2.1.2.2.2.2.2 j i w hw).2.2.1 0 h0dom 2
          · exact (hR.2.2.1.2.2.2.2.2 j i w hw).2.2.1 0 h0dom 4)
    have hmp_i_t : AnalyticAt ℂ (fun p : ℂ × ℂ => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2)) (deriv (R.lift.rayPoint p.1 i z) p.2) v) (0, R.lift.hitTime 0 i j z) :=
      c3a_analyticAt_metricPair (fun a b => c3a_comp (haux_an_x0 a b) (analyticAt_fst.prod hray_i_pi) rfl) hd_ray_i_an (fun _ => analyticAt_const)
    have hgi_i_t : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ (fun y => R.lift.graph p.1 i y ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2]) (R.lift.rayPoint p.1 i z p.2) v) (0, R.lift.hitTime 0 i j z) :=
      c3a_comp hgi_df (analyticAt_fst.prod (hray_i_pi.prod
        (AnalyticAt.pi fun s => by fin_cases s; exact analyticAt_fst.comp hdir_i_an; exact analyticAt_snd.comp hdir_i_an))) rfl
    have hray_i_eq : jetTrunc N (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
          (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) :=
      c3a_jt_comp_eq_1d jetCalc N
        (fun p => metricPair (R.lift.auxMetric p.1 (R.lift.rayPoint p.1 i z p.2)) (deriv (R.lift.rayPoint p.1 i z) p.2) v)
        (fun p => fderiv ℂ (fun y => R.lift.graph p.1 i y ![(R.lift.rayDir p.1 i z p.2).1, (R.lift.rayDir p.1 i z p.2).2]) (R.lift.rayPoint p.1 i z p.2) v)
        (fun ε => R.lift.hitTime ε i j z) (R.lift.hitTime 0 i j z) rfl hmp_i_t hgi_i_t hτ_an
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ_mem) fun t ht => (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.2.1 t (hdom i z hzi ht) v)
    have hL_i_an : AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
        (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) v) 0 :=
      c3a_slice_curve hmp_i_t hτ_an
    have hR_i_an : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => R.lift.graph ε i y (q_i ε)) (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) v) 0 :=
      c3a_comp hgi_df (analyticAt_id.prod (hxiτ_pi.prod hqi_pi)) rfl
    rw [hray_j_eq, hcov_eq, c3a_jt_mul jetCalc N hc_z_an hR_i_an, c3a_jt_mul jetCalc N hc_z_an hL_i_an, hray_i_eq]
  exact hpair_eq

private theorem c3a_overlap_velocity_prop
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ}
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R)
    (hAn : IsAnalyticSourceReadout C R) (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hRdir : R_sm ≤ R.directionRadius)
    (hOv : ∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hHit0 : ∀ i j, ∀ z ∈ C.overlap i j, R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    let φ : ℂ → P9Pt → P9Pt := fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
    let c_mul : ℂ → P9Pt → ℂ := fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w
    ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (φ ε z)) 0 a) =
        jetTrunc N (fun ε => c_mul ε z * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a) := by
  intro φ c_mul
  have hzi : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hφ0 : φ 0 z = k5Transition i j z := hMul.2.2 i j z hz
  have hzj_big : φ 0 z ∈ k5Tube δ_big R_big :=
    c3a_closure_k5Tube_subset hδlt hRlt (subset_closure (by rw [hφ0]; exact (hOv i j hz).2.2))
  have hτ_mem : R.lift.hitTime 0 i j z ∈ Metric.ball (0 : ℂ) ρ_ray := by
    rw [c3a_mem_ball_zero, (hHit0 i j z hz).1]; exact (hHit0 i j z hz).2
  have hτ_an : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ ε z q) 0 := fun q => c3a_slice_eps (hR.2.2.2.2 i j z hz q).1
  have hc_z_an : AnalyticAt ℂ (fun ε => c_mul ε z) 0 := c3a_slice_eps (hMul.1.1 i j z hz).1
  have hx_match : ∀ b : Index,
      jetTrunc N (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
        jetTrunc N (fun ε => R.lift.rayPoint ε j (φ ε z) 0 b) := (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
  let x0 : MPt := R.lift.rayPoint 0 i z (R.lift.hitTime 0 i j z)
  have hx0_eq : x0 = ft2RayBase j (φ 0 z) := funext fun b => by
    simpa [x0, (hBig j (φ 0 z) hzj_big).2.1] using c3a_jt_eval_zero jetCalc N (hx_match b)
  have hx0_rPt : x0 ∈ Metric.ball (0 : MPt) R.pointRadius := by
    rw [hx0_eq, c3a_mem_ball_zero]; exact (hBig j (φ 0 z) hzj_big).2.2.trans (hRρ.trans_le (hρ₀r.trans hrPt))
  have hray_i_an := (hAn.2.2.2.1 i z (Or.inl hzi) _ (hdom i z hzi hτ_mem)).1
  have haux_an_x0 : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 a b) (0, x0) :=
    fun a b => hAn.2.2.1 x0 hx0_rPt a b
  have hray_j_an := (hBig j (φ 0 z) hzj_big).1
  have hray_j_re : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => R.lift.rayPoint q.1.1 j q.1.2 q.2) ((0, φ 0 z), 0) :=
    AnalyticAt.pi fun b => c3a_comp (hray_j_an b)
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have hd_ray_j_an : ∀ b, AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (R.lift.rayPoint p.1 j p.2) 0 b) (0, φ 0 z) :=
    fun b => c3a_comp (c3a_analyticAt_deriv_vec jetCalc hray_j_re b) (analyticAt_id.prod analyticAt_const) rfl
  have hd_ray_i_an : ∀ b, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 b) (0, R.lift.hitTime 0 i j z) :=
    fun b => c3a_analyticAt_deriv_vec jetCalc (AnalyticAt.pi hray_i_an) b
  have hpair_eq := c3a_overlap_covector_pair jetCalc compCong hC hR hAn hMul hRρ hρ₀r hrPt hδlt hRlt hRdir hOv hBig hdom hHit0 hz
  -- Invert `(auxMetric ε (x_0 ε))ᵀ`
  let M : ℂ → Matrix Index Index ℂ := fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z))).transpose
  let Mj : ℂ → Matrix Index Index ℂ := fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε j (φ ε z) 0)).transpose
  let vi : ℂ → MPt := fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)
  let vj : ℂ → MPt := fun ε => deriv (R.lift.rayPoint ε j (φ ε z)) 0
  have hφz_pi : AnalyticAt ℂ (fun ε => φ ε z) 0 := AnalyticAt.pi hφz_an
  have hxiτ_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) c) 0 :=
    fun c => c3a_slice_curve (hray_i_an c) hτ_an
  have hxj0_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φ ε z) 0 c) 0 :=
    fun c => c3a_comp (hray_j_an c) (analyticAt_id.prod (hφz_pi.prod analyticAt_const)) rfl
  have hM_an : ∀ a b, AnalyticAt ℂ (fun ε => M ε a b) 0 := fun a b =>
    c3a_slice_curve (haux_an_x0 b a) (AnalyticAt.pi hxiτ_an)
  have hMj_an : ∀ a b, AnalyticAt ℂ (fun ε => Mj ε a b) 0 := fun a b =>
    c3a_slice_curve (haux_an_x0 b a) (AnalyticAt.pi hxj0_an) (by simp [hx0_eq, (hBig j (φ 0 z) hzj_big).2.1])
  have hxj0_eq_x0 : R.lift.rayPoint 0 j (φ 0 z) 0 = x0 := by rw [(hBig j (φ 0 z) hzj_big).2.1, hx0_eq]
  have hM_eq : ∀ a b, jetTrunc N (fun ε => Mj ε a b) = jetTrunc N (fun ε => M ε a b) := fun a b =>
    c3a_comp_congr compCong N (fun p : ℂ × MPt => R.lift.auxMetric p.1 p.2 b a)
      (fun ε => R.lift.rayPoint ε j (φ ε z) 0) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)) x0 hxj0_eq_x0
      hxj0_an hxiτ_an (haux_an_x0 b a) (fun c => (hx_match c).symm)
  have hM0_det : (M 0).det ≠ 0 := by rw [Matrix.det_transpose]; exact (hR.2.2.1.2.1 x0 hx0_rPt).1
  have hMinv_an := AnalyticMatrixInverse.analyticAt_inverse_component M hM_an hM0_det
  have hvi_an : ∀ b, AnalyticAt ℂ (fun ε => vi ε b) 0 := fun b => c3a_slice_curve (hd_ray_i_an b) hτ_an
  have hvj_an : ∀ b, AnalyticAt ℂ (fun ε => vj ε b) 0 := fun b => c3a_slice_curve (hd_ray_j_an b) hφz_pi
  have hmv_eq : ∀ b : Index, jetTrunc N (fun ε => (M ε).mulVec (vj ε) b) = jetTrunc N (fun ε => c_mul ε z * (M ε).mulVec (vi ε) b) := fun b => by
    have h1 := hpair_eq (Pi.single b 1)
    have hL : (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε j (φ ε z) 0)) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) (Pi.single b 1)) =
        fun ε => (Mj ε).mulVec (vj ε) b := funext fun ε => c3a_metricPair_single _ _ b
    have hR' : (fun ε => c_mul ε z * metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z (R.lift.hitTime ε i j z)))
          (deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z)) (Pi.single b 1)) =
        fun ε => c_mul ε z * (M ε).mulVec (vi ε) b := funext fun ε => by
      dsimp only [M, vi]; rw [c3a_metricPair_single]
    have h1' : jetTrunc N (fun ε => (Mj ε).mulVec (vj ε) b) = jetTrunc N (fun ε => c_mul ε z * (M ε).mulVec (vi ε) b) := by
      rw [← hL, ← hR']; exact h1
    have hMj_eq_M : jetTrunc N (fun ε => (M ε).mulVec (vj ε) b) = jetTrunc N (fun ε => (Mj ε).mulVec (vj ε) b) := by
      simp only [Matrix.mulVec, dotProduct]; rw [c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [c3a_jt_mul jetCalc N (hM_an b k) (hvj_an k), c3a_jt_mul jetCalc N (hMj_an b k) (hvj_an k), hM_eq b k]
      · intro k _; exact (hMj_an b k).fun_mul (hvj_an k)
      · intro k _; exact (hM_an b k).fun_mul (hvj_an k)
    exact hMj_eq_M.trans h1'
  intro a
  have hdet_ev := (AnalyticMatrixInverse.analyticAt_det M hM_an).continuousAt.eventually_ne hM0_det
  have hL_rec : (fun ε => vj ε a) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ b : Index, (M ε)⁻¹ a b * (M ε).mulVec (vj ε) b := by
    filter_upwards [hdet_ev] with ε hε
    have h1 : (M ε)⁻¹.mulVec ((M ε).mulVec (vj ε)) = vj ε := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (M ε) (isUnit_iff_ne_zero.2 hε), Matrix.one_mulVec]
    conv_lhs => rw [← h1]
    rfl
  have hR_rec : (fun ε => c_mul ε z * vi ε a) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ b : Index, (M ε)⁻¹ a b * (c_mul ε z * (M ε).mulVec (vi ε) b) := by
    filter_upwards [hdet_ev] with ε hε
    have h1 : (M ε)⁻¹.mulVec ((M ε).mulVec (vi ε)) = vi ε := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (M ε) (isUnit_iff_ne_zero.2 hε), Matrix.one_mulVec]
    calc c_mul ε z * vi ε a
        = c_mul ε z * ∑ b : Index, (M ε)⁻¹ a b * (M ε).mulVec (vi ε) b := by
          have h2 : vi ε a = ∑ b : Index, (M ε)⁻¹ a b * (M ε).mulVec (vi ε) b := congrFun h1.symm a
          rw [h2]
      _ = ∑ b : Index, (M ε)⁻¹ a b * (c_mul ε z * (M ε).mulVec (vi ε) b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hMvj_an : ∀ b, AnalyticAt ℂ (fun ε => (M ε).mulVec (vj ε) b) 0 := c3a_analyticAt_mulVec hM_an hvj_an
  have hMvi_an : ∀ b, AnalyticAt ℂ (fun ε => (M ε).mulVec (vi ε) b) 0 := c3a_analyticAt_mulVec hM_an hvi_an
  rw [c3a_jt_congr jetCalc N hL_rec, c3a_jt_congr jetCalc N hR_rec, c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [c3a_jt_mul jetCalc N (hMinv_an a b) (hMvj_an b),
      c3a_jt_mul jetCalc N (hMinv_an a b) (hc_z_an.fun_mul (hMvi_an b)), hmv_eq b]
  · intro b _; exact (hMinv_an a b).fun_mul (hc_z_an.fun_mul (hMvi_an b))
  · intro b _; exact (hMinv_an a b).fun_mul (hMvj_an b)

private theorem c3a_overlap_chart_j_zero
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R) (hTr : IsSourceSelectedTractor Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hHitFlow0 : IsHitFlowData (g_off 0) (F_hit 0) (γ_hit 0) ρ₀ R_hit 5 T_hit)
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧ affineOrigin 0 i w = 0)
    (hSingle : ∀ i, ∀ z ∈ C.chart i,
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
                (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a))
    {j : K5Chart} {φz : ℂ → P9Pt} (hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φz ε q) 0)
    (hzj_ch : φz 0 ∈ C.chart j) :
    let c_j := P.physicalChart j
    let y_j : ℂ → MPt := fun ε => hitBase c_j (chartToPhysical ε j (φz ε))
    let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (chartToPhysical ε j (φz ε))
    let u_j0 : ℂ → ℂ := fun ε => affineOrigin ε j (φz ε)
    let α_j : ℂ → ℂ := fun ε => affineSlope ε j (φz ε) * (sourceRayDensity R.lift ε j (φz ε) 0)⁻¹ ^ 2
    AnalyticAt ℂ α_j 0 ∧ α_j 0 ≠ 0 ∧
    ∀ a : Index,
      jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (φz ε) 0) a) =
        jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a) ∧
      jetTrunc N (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε j (φz ε) 0) (deriv (R.lift.rayPoint ε j (φz ε)) 0) a) =
        jetTrunc N (fun ε => α_j ε * deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) := by
  intro c_j y_j k_j u_j0 α_j
  have hzj_tube := hChart j hzj_ch
  have hzj_big := c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hzj_tube)
  have hB0 := hBig j (φz 0) hzj_big
  have hF0 := hFields j (φz 0) hzj_tube
  have hbase_mem : ft2RayBase j (φz 0) ∈ Metric.ball (0 : MPt) R_hit := c3a_mem_ball_zero.2 hB0.2.2
  have hbase_ρ₀ : ft2RayBase j (φz 0) ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le hbase_mem
  have hyj0 : y_j 0 = ft2RayBase j (φz 0) := by simp [y_j, hF0.2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3a_ft2RayBase_eq_hitBase]
  have hkj0_lt : ‖k_j 0‖ < 5 := by
    have h1 : k_j 0 = (F_hit 0 (ft2RayBase j (φz 0))).mulVec (nullDir c_j (-(φz 0) 2, -(φz 0) 4)) := by
      simp [k_j, canonDir, ← hyj0, y_j, hF0.2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact hHitFlow0.2.2.2.2.2.2.2.1 c_j _ (-(φz 0) 2, -(φz 0) 4) hB0.2.2
      (by simpa using hzj_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hzj_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hdens_j : AnalyticAt ℂ (fun p : ℂ × P9Pt => sourceRayDensity R.lift p.1 j p.2 0) (0, φz 0) :=
    c3a_comp (hR.2.2.2.1 _ (Metric.ball_subset_ball (hρ₀r.trans hrPt) hbase_ρ₀)).1
      (analyticAt_fst.prod (AnalyticAt.pi fun b => c3a_comp (hB0.1 b) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl))
      (by simp [hB0.2.1])
  have hd0 : sourceRayDensity R.lift 0 j (φz 0) 0 ≠ 0 := by
    simp only [sourceRayDensity, hB0.2.1, hDens0 _ hbase_ρ₀]; exact one_ne_zero
  have hαj_w_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => affineSlope p.1 j p.2 * (sourceRayDensity R.lift p.1 j p.2 0)⁻¹ ^ 2) (0, φz 0) :=
    hF0.2.2.1.fun_mul (((hdens_j.fun_inv hd0).fun_mul (hdens_j.fun_inv hd0)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm))
  have hαj0_ne : α_j 0 ≠ 0 := by
    simp only [α_j, hF0.2.2.2.2.2.2.1, sourceRayDensity, hB0.2.1, hDens0 _ hbase_ρ₀]
    simpa using c3a_sign_ne_zero j
  refine ⟨c3a_slice_curve hαj_w_an (AnalyticAt.pi hφz_an), hαj0_ne, fun a => ?_⟩
  have hφz_pi : AnalyticAt ℂ φz 0 := AnalyticAt.pi hφz_an
  have hbase_lt_j : ‖hitBase c_j (chartToPhysical 0 j (φz 0))‖ < R_hit := by
    change ‖y_j 0‖ < R_hit; rw [hyj0]; exact hB0.2.2
  have hy_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => hitBase c_j (chartToPhysical p.1 j p.2)) (0, φz 0) :=
    AnalyticAt.pi (c3a_analyticAt_hitBase (c := c_j) hF0.2.1)
  have hk_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (0, φz 0) :=
    AnalyticAt.pi (c3a_analyticAt_canonDir hF_hit_an hη analyticAt_fst rfl hF0.2.1 hbase_lt_j)
  have hray_j_re : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => R.lift.rayPoint q.1.1 j q.1.2 q.2) ((0, φz 0), 0) :=
    AnalyticAt.pi fun b => c3a_comp (hB0.1 b) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  have htn_j_an : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => toNormal q.1.1 (R.lift.rayPoint q.1.1 j q.1.2 q.2)) ((0, φz 0), 0) :=
    c3a_analyticAt_toNormal_comp htoNormal_an hη (analyticAt_fst.comp analyticAt_fst) rfl hray_j_re (by rw [hB0.2.1]; exact hbase_ρ₀)
  have hChj_open : IsOpen (C.chart j) := by rw [← (hC.2.2.1 j).1]; exact (hC.2.1 j j).1
  have hper_w : ∀ w ∈ C.chart j,
      jetTrunc N (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε j w 0) = jetTrunc N (fun ε => affineOrigin ε j w) ∧
      jetTrunc N (fun ε => deriv (p59PhysicalAffineParam R affineSlope physicalHitTime ε j w) 0) =
        jetTrunc N (fun ε => affineSlope ε j w * (sourceRayDensity R.lift ε j w 0)⁻¹ ^ 2) := fun w hw => by
    have htrw := hTr j w hw; have h0d := htrw.2.2.2.2.2.2.2.2.2 0 htrw.2.2.1; have hFw := hFields j w (hChart j hw)
    have hoff_an : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 j w p.2) (0, 0) :=
      (h0d.2.1 0 1).fun_div ((c3a_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1) (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
    have hslo_an := c3a_slice_eps hFw.2.2.1
    have hoffh_an := c3a_slice_curve hoff_an (c3a_slice_eps hFw.1) hFw.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · rw [(hSingle j w hw).1]; unfold p59PhysicalAffineParam
      rw [c3a_jt_mul jetCalc N hslo_an ((c3a_slice_eps hoff_an).fun_sub hoffh_an),
        c3a_jt_sub jetCalc N (c3a_slice_eps hoff_an) hoffh_an, htrw.2.2.2.1, zero_sub,
        c3a_jt_mul jetCalc N hoffh_an.fun_neg hslo_an, c3a_jt_neg jetCalc N hoffh_an]; ring
    · have h1 : (fun ε => deriv (p59PhysicalAffineParam R affineSlope physicalHitTime ε j w) 0) =
          fun ε => affineSlope ε j w * deriv (sourceReadoutAffineOffset R ε j w) 0 := funext fun ε => by
        show deriv (fun t => affineSlope ε j w *
          (sourceReadoutAffineOffset R ε j w t - sourceReadoutAffineOffset R ε j w (physicalHitTime ε j w))) 0 = _
        rw [deriv_const_mul_field']; dsimp only; rw [deriv_sub_const]
      rw [h1, c3a_jt_mul jetCalc N hslo_an (c3a_slice_eps (c3a_jt_param_deriv jetCalc hoff_an)),
        c3a_jt_mul jetCalc N hslo_an (((c3a_slice_eps h0d.1).fun_inv h0d.2.2.1).fun_mul ((c3a_slice_eps h0d.1).fun_inv h0d.2.2.1) |>.congr
          (Filter.Eventually.of_forall fun _ => (sq _).symm)), h0d.2.2.2.2.2.1]
  have hpos_j_0 : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (φz ε) 0) a) =
      jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a) := by
    have hL_p : AnalyticAt ℂ (fun p : ℂ × P9Pt => toNormal p.1 (R.lift.rayPoint p.1 j p.2 0) a) (0, φz 0) :=
      c3a_comp ((c3a_proj_an a).comp htn_j_an) (analyticAt_id.prod analyticAt_const) rfl
    have hR_p : AnalyticAt ℂ (fun p : ℂ × P9Pt => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (affineOrigin p.1 j p.2) a) (0, φz 0) :=
      (c3a_proj_an a).comp (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl hy_w hbase_lt_j hk_w hkj0_lt hF0.2.2.2.1 (by simpa [hF0.2.2.2.2.2.2.2] using hρray.trans hρT))
    refine c3a_jt_comp_eq_vec jetCalc N
      (fun p => toNormal p.1 (R.lift.rayPoint p.1 j p.2 0) a)
      (fun p => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (affineOrigin p.1 j p.2) a)
      φz (φz 0) rfl hL_p hR_p hφz_an ?_
    filter_upwards [hChj_open.mem_nhds hzj_ch] with w hw
    have hw_tube := hChart j hw; have hFw := hFields j w hw_tube
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ_ray := Metric.mem_ball_self hρray
    have hyw0_lt : ‖hitBase c_j (chartToPhysical 0 j w)‖ < R_hit := by
      have : hitBase c_j (chartToPhysical 0 j w) = ft2RayBase j w := by simp [hFw.2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3a_ft2RayBase_eq_hitBase]
      rw [this]; exact (hBig j w (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hw_tube))).2.2
    have hkw0_lt : ‖canonDir (F_hit 0) c_j (chartToPhysical 0 j w)‖ < 5 := by
      have : canonDir (F_hit 0) c_j (chartToPhysical 0 j w) = (F_hit 0 (hitBase c_j (chartToPhysical 0 j w))).mulVec (nullDir c_j (-w 2, -w 4)) := by
        simp [canonDir, hFw.2.2.2.2.2.1, hitDir, generationFlatToPhysical]
      rw [this]; exact hHitFlow0.2.2.2.2.2.2.2.1 c_j _ (-w 2, -w 4) hyw0_lt
        (by simpa using hw_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hw_tube.2.2.2.2.trans (hRlt.trans hR2))
    rw [(((hSingle j w hw).2 0 h0mem).2.2 a).1]
    exact c3a_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j w)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j w)) p.2 a)
      (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε j w 0) (fun ε => affineOrigin ε j w)
      (p59PhysicalAffineParam R affineSlope physicalHitTime 0 j w 0) rfl
      (c3a_slice_eps ((hSingle j w hw).2 0 h0mem).2.1) (c3a_slice_eps hFw.2.2.2.1)
      (c3a_proj_comp a (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3a_fst_comp (AnalyticAt.pi (c3a_analyticAt_hitBase (c := c_j) fun q => c3a_slice_eps (hFw.2.1 q)))) hyw0_lt
        (c3a_fst_comp (AnalyticAt.pi (c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl (fun q => c3a_slice_eps (hFw.2.1 q)) hyw0_lt))) hkw0_lt
        analyticAt_snd (c3a_mem_ball_zero.1 ((hSingle j w hw).2 0 h0mem).1)))
      (hper_w w hw).1
  have hcomp_j : jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (φz ε) τ)) 0 a) =
      jetTrunc N (fun ε => α_j ε * deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) := by
    have hL_d : AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 j p.2 τ)) 0 a) (0, φz 0) :=
      c3a_comp (c3a_analyticAt_deriv_vec jetCalc htn_j_an a) (analyticAt_id.prod analyticAt_const) rfl
    have hR_d : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
        (affineSlope p.1 j p.2 * (sourceRayDensity R.lift p.1 j p.2 0)⁻¹ ^ 2) *
          deriv (γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2))) (affineOrigin p.1 j p.2) a) (0, φz 0) :=
      hαj_w_an.fun_mul (c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl hy_w hbase_lt_j hk_w hkj0_lt hF0.2.2.2.1 (by simpa [hF0.2.2.2.2.2.2.2] using hρray.trans hρT) a)
    refine c3a_jt_comp_eq_vec jetCalc N
      (fun p => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 j p.2 τ)) 0 a)
      (fun p => (affineSlope p.1 j p.2 * (sourceRayDensity R.lift p.1 j p.2 0)⁻¹ ^ 2) *
        deriv (γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2))) (affineOrigin p.1 j p.2) a)
      φz (φz 0) rfl hL_d hR_d hφz_an ?_
    filter_upwards [hChj_open.mem_nhds hzj_ch] with w hw
    have hw_tube := hChart j hw; have hFw := hFields j w hw_tube
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ_ray := Metric.mem_ball_self hρray
    have htrw := hTr j w hw; have h0d := htrw.2.2.2.2.2.2.2.2.2 0 htrw.2.2.1
    have hyw0_lt : ‖hitBase c_j (chartToPhysical 0 j w)‖ < R_hit := by
      have : hitBase c_j (chartToPhysical 0 j w) = ft2RayBase j w := by simp [hFw.2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3a_ft2RayBase_eq_hitBase]
      rw [this]; exact (hBig j w (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hw_tube))).2.2
    have hkw0_lt : ‖canonDir (F_hit 0) c_j (chartToPhysical 0 j w)‖ < 5 := by
      have : canonDir (F_hit 0) c_j (chartToPhysical 0 j w) = (F_hit 0 (hitBase c_j (chartToPhysical 0 j w))).mulVec (nullDir c_j (-w 2, -w 4)) := by
        simp [canonDir, hFw.2.2.2.2.2.1, hitDir, generationFlatToPhysical]
      rw [this]; exact hHitFlow0.2.2.2.2.2.2.2.1 c_j _ (-w 2, -w 4) hyw0_lt
        (by simpa using hw_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hw_tube.2.2.2.2.trans (hRlt.trans hR2))
    have hyw_an := AnalyticAt.pi (c3a_analyticAt_hitBase (c := c_j) fun q => c3a_slice_eps (hFw.2.1 q))
    have hkw_an := AnalyticAt.pi (c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl (fun q => c3a_slice_eps (hFw.2.1 q)) hyw0_lt)
    have hGdγ_an : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j w))
        (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j w))) p.2 a)
        (0, p59PhysicalAffineParam R affineSlope physicalHitTime 0 j w 0) :=
      c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl (c3a_fst_comp hyw_an) hyw0_lt
        (c3a_fst_comp hkw_an) hkw0_lt analyticAt_snd (c3a_mem_ball_zero.1 ((hSingle j w hw).2 0 h0mem).1) a
    have hdγ_eq := c3a_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => deriv (γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j w))
        (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j w))) p.2 a)
      (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε j w 0) (fun ε => affineOrigin ε j w)
      (p59PhysicalAffineParam R affineSlope physicalHitTime 0 j w 0) rfl
      (c3a_slice_eps ((hSingle j w hw).2 0 h0mem).2.1) (c3a_slice_eps hFw.2.2.2.1) hGdγ_an (hper_w w hw).1
    have hd2_an : AnalyticAt ℂ (fun ε => affineSlope ε j w * (sourceRayDensity R.lift ε j w 0)⁻¹ ^ 2) 0 :=
      (c3a_slice_eps hFw.2.2.1).fun_mul (((c3a_slice_eps h0d.1).fun_inv h0d.2.2.1).fun_mul ((c3a_slice_eps h0d.1).fun_inv h0d.2.2.1) |>.congr
        (Filter.Eventually.of_forall fun _ => (sq _).symm))
    rw [(((hSingle j w hw).2 0 h0mem).2.2 a).2,
      c3a_jt_mul jetCalc N (c3a_slice_eps (c3a_jt_param_deriv jetCalc ((hSingle j w hw).2 0 h0mem).2.1))
        (c3a_slice_curve hGdγ_an (c3a_slice_eps ((hSingle j w hw).2 0 h0mem).2.1)),
      c3a_jt_mul jetCalc N hd2_an (c3a_slice_curve hGdγ_an (c3a_slice_eps hFw.2.2.2.1)
        (c3a_jt_eval_zero jetCalc N (hper_w w hw).1).symm),
      (hper_w w hw).2, hdγ_eq]
  have hchain : (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε j (φz ε) 0) (deriv (R.lift.rayPoint ε j (φz ε)) 0) a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε j (φz ε) τ)) 0 a := by
    filter_upwards [((continuousAt_id.prodMk hφz_pi.continuousAt).prodMk continuousAt_const).eventually hray_j_re.eventually_analyticAt,
      (continuousAt_id.prodMk (AnalyticAt.pi fun b => c3a_comp (hB0.1 b) (analyticAt_id.prod (hφz_pi.prod analyticAt_const)) rfl).continuousAt).eventually
        (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
          (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
          ⟨Metric.mem_ball_self hη, by change R.lift.rayPoint 0 j (φz 0) 0 ∈ Metric.ball (0 : MPt) ρ₀; rw [hB0.2.1]; exact hbase_ρ₀⟩)] with ε hε1 hε2
    exact (congrFun (c3a_deriv_comp_map (c3a_slice_x (htoNormal_an _ hε2)).differentiableAt (c3a_slice_x hε1).differentiableAt) a).symm
  exact ⟨hpos_j_0, (c3a_jt_congr jetCalc N hchain).trans hcomp_j⟩

private theorem c3a_overlap_reparam_match
    (flowReparam : T_4_2_flow_reparam)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {η ρ₀ R_hit T_hit : ℝ}
    {g_off : ℂ → MetricField} {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {y_i k_i y_j k_j : ℂ → Point} {u_i1 u_j0 a_rel : ℂ → ℂ}
    (hη : 0 < η) (hT : 0 < T_hit)
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η, IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit)
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => y_i ε a) 0) (hki_an : ∀ a, AnalyticAt ℂ (fun ε => k_i ε a) 0)
    (hyj_an : ∀ a, AnalyticAt ℂ (fun ε => y_j ε a) 0) (hkj_an : ∀ a, AnalyticAt ℂ (fun ε => k_j ε a) 0)
    (hui1_an : AnalyticAt ℂ u_i1 0) (huj0_an : AnalyticAt ℂ u_j0 0) (harel_an : AnalyticAt ℂ a_rel 0)
    (hyi0_lt : ‖y_i 0‖ < R_hit) (hki0_lt : ‖k_i 0‖ < 5) (hui1_0_lt : ‖u_i1 0‖ < T_hit)
    (hyj0_lt : ‖y_j 0‖ < R_hit) (hkj0_lt : ‖k_j 0‖ < 5) (huj0_0 : u_j0 0 = 0)
    (hγ_pos : ∀ a : Index, jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a) =
      jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε) a))
    (hγ_vel : ∀ a : Index, jetTrunc N (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) =
      jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a)) :
    let s_1 : ℂ → ℂ := fun ε => u_i1 ε - a_rel ε * u_j0 ε
    ∀ a : Index,
      jetTrunc N (fun ε => y_j ε a) = jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (s_1 ε) a) ∧
      jetTrunc N (fun ε => k_j ε a) = jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_1 ε) a) := by
  intro s_1
  have hs1_an : AnalyticAt ℂ s_1 0 := hui1_an.fun_sub (harel_an.fun_mul huj0_an)
  have hs1_0 : s_1 0 = u_i1 0 := by simp [s_1, huj0_0]
  have hfl0 := (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.2.2.2.2.1
  have hγi_0 : γ_hit 0 (y_i 0) (k_i 0) (u_i1 0) = y_j 0 := funext fun a => by
    simpa [huj0_0, (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).1] using (c3a_jt_eval_zero jetCalc N (hγ_pos a)).symm
  have hdγi_0 : a_rel 0 • deriv (γ_hit 0 (y_i 0) (k_i 0)) (u_i1 0) = k_j 0 := funext fun a => by
    simpa [huj0_0, (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).2.1] using (c3a_jt_eval_zero jetCalc N (hγ_vel a)).symm
  have hγj_an : AnalyticAt ℂ (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε)) 0 :=
    c3a_comp (hγ_hit_an _ ⟨Metric.mem_ball_self hη, hyj0_lt, hkj0_lt, by simpa [huj0_0] using hT⟩)
      (analyticAt_id.prod ((AnalyticAt.pi hyj_an).prod ((AnalyticAt.pi hkj_an).prod huj0_an))) rfl
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  have hyj_pi : AnalyticAt ℂ y_j 0 := AnalyticAt.pi hyj_an
  have hkj_pi : AnalyticAt ℂ k_j 0 := AnalyticAt.pi hkj_an
  have hγi_an : AnalyticAt ℂ (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε)) 0 :=
    c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hui1_an hui1_0_lt
  have hdγj_an : ∀ a, AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) 0 :=
    c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyj_pi hyj0_lt hkj_pi hkj0_lt huj0_an (by simpa [huj0_0] using hT)
  have hdγi_an : ∀ a, AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) 0 :=
    c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hui1_an hui1_0_lt
  have hreparam_j : ∀ᶠ ε in 𝓝 (0 : ℂ),
      y_j ε = γ_hit ε (γ_hit ε (y_j ε) (k_j ε) (u_j0 ε)) (deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε)) (-u_j0 ε) ∧
      k_j ε = deriv (γ_hit ε (γ_hit ε (y_j ε) (k_j ε) (u_j0 ε)) (deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε))) (-u_j0 ε) := by
    have hγj0_mem : γ_hit 0 (y_j 0) (k_j 0) (u_j0 0) ∈ Metric.ball (0 : Point) R_hit := by
      rw [huj0_0, (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).1]; exact c3a_mem_ball_zero.2 hyj0_lt
    have hdγj0_mem : deriv (γ_hit 0 (y_j 0) (k_j 0)) (u_j0 0) ∈ Metric.ball (0 : Point) 5 := by
      rw [huj0_0, (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).2.1]; exact c3a_mem_ball_zero.2 hkj0_lt
    have huj0_mem : u_j0 0 ∈ Metric.ball (0 : ℂ) T_hit := by rw [huj0_0]; exact Metric.mem_ball_self hT
    filter_upwards [Metric.ball_mem_nhds 0 hη,
      hyj_pi.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := R_hit)).mem_nhds (c3a_mem_ball_zero.2 hyj0_lt)),
      hkj_pi.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := 5)).mem_nhds (c3a_mem_ball_zero.2 hkj0_lt)),
      huj0_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds huj0_mem),
      hγj_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := R_hit)).mem_nhds hγj0_mem),
      (AnalyticAt.pi hdγj_an).continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := 5)).mem_nhds hdγj0_mem)]
      with ε hε hyjε hkjε hujε hγjε hdγjε
    have hfl := hHitFlow ε hε
    have hrep := flowReparam (g_off ε) (γ_hit ε) ρ₀ R_hit 5 T_hit (fun y hy => ⟨(hfl.2.2.2.2.1 y hy).1, (hfl.2.2.2.2.1 y hy).2.2⟩)
      hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 (y_j ε) (k_j ε) (u_j0 ε) 1
      (c3a_mem_ball_zero.1 hyjε) (c3a_mem_ball_zero.1 hkjε) (c3a_mem_ball_zero.1 hujε)
      (c3a_mem_ball_zero.1 hγjε) (by simpa using c3a_mem_ball_zero.1 hdγjε) (-u_j0 ε) (by simpa using c3a_mem_ball_zero.1 hujε) (by simp [hT])
    have h0j := hfl.2.2.2.2.2.2.1.2 (y_j ε) (k_j ε) (c3a_mem_ball_zero.1 hyjε) (c3a_mem_ball_zero.1 hkjε)
    exact ⟨by simpa [h0j.1] using hrep.1.symm, by simpa [h0j.2.1] using hrep.2.symm⟩
  have hreparam_i : ∀ᶠ ε in 𝓝 (0 : ℂ),
      γ_hit ε (γ_hit ε (y_i ε) (k_i ε) (u_i1 ε)) (a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε)) (-u_j0 ε) = γ_hit ε (y_i ε) (k_i ε) (s_1 ε) ∧
      deriv (γ_hit ε (γ_hit ε (y_i ε) (k_i ε) (u_i1 ε)) (a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε))) (-u_j0 ε) =
        a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (s_1 ε) := by
    have huj0_mem : u_j0 0 ∈ Metric.ball (0 : ℂ) T_hit := by rw [huj0_0]; exact Metric.mem_ball_self hT
    have hs1_mem : s_1 0 ∈ Metric.ball (0 : ℂ) T_hit := by rw [hs1_0]; exact c3a_mem_ball_zero.2 hui1_0_lt
    have hγi_mem : γ_hit 0 (y_i 0) (k_i 0) (u_i1 0) ∈ Metric.ball (0 : Point) R_hit := by rw [hγi_0]; exact c3a_mem_ball_zero.2 hyj0_lt
    have hadγi_mem : a_rel 0 • deriv (γ_hit 0 (y_i 0) (k_i 0)) (u_i1 0) ∈ Metric.ball (0 : Point) 5 := by
      rw [hdγi_0]; exact c3a_mem_ball_zero.2 hkj0_lt
    filter_upwards [Metric.ball_mem_nhds 0 hη,
      hyi_pi.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := R_hit)).mem_nhds (c3a_mem_ball_zero.2 hyi0_lt)),
      hki_pi.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := 5)).mem_nhds (c3a_mem_ball_zero.2 hki0_lt)),
      hui1_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds (c3a_mem_ball_zero.2 hui1_0_lt)),
      huj0_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds huj0_mem),
      hs1_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds hs1_mem),
      hγi_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := R_hit)).mem_nhds hγi_mem),
      (harel_an.continuousAt.smul (AnalyticAt.pi hdγi_an).continuousAt).eventually ((Metric.isOpen_ball (x := (0 : Point)) (ε := 5)).mem_nhds hadγi_mem)]
      with ε hε hyiε hkiε huiε hujε hs1ε hγiε hadγε
    have hfl := hHitFlow ε hε
    have hrep := flowReparam (g_off ε) (γ_hit ε) ρ₀ R_hit 5 T_hit (fun y hy => ⟨(hfl.2.2.2.2.1 y hy).1, (hfl.2.2.2.2.1 y hy).2.2⟩)
      hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 (y_i ε) (k_i ε) (u_i1 ε) (a_rel ε)
      (c3a_mem_ball_zero.1 hyiε) (c3a_mem_ball_zero.1 hkiε) (c3a_mem_ball_zero.1 huiε)
      (c3a_mem_ball_zero.1 hγiε) (c3a_mem_ball_zero.1 hadγε) (-u_j0 ε) (by simpa using c3a_mem_ball_zero.1 hujε)
      (by simpa [s_1, mul_neg, sub_eq_add_neg] using c3a_mem_ball_zero.1 hs1ε)
    simpa [s_1, mul_neg, sub_eq_add_neg] using hrep
  intro a
  have hγj0_eq : γ_hit 0 (y_j 0) (k_j 0) (u_j0 0) = y_j 0 := by
    rw [huj0_0]; exact (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).1
  have hdγj0_eq : deriv (γ_hit 0 (y_j 0) (k_j 0)) (u_j0 0) = k_j 0 := by
    rw [huj0_0]; exact (hfl0.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).2.1
  refine ⟨?_, ?_⟩
  · rw [c3a_jt_congr jetCalc N (hreparam_j.mono fun ε hε => congrFun hε.1 a),
      ← c3a_jt_congr jetCalc N (hreparam_i.mono fun ε hε => congrFun hε.1 a)]
    exact c3a_comp_congr_2 compCong N
      (fun p : ℂ × Point × Point => γ_hit p.1 p.2.1 p.2.2 (-u_j0 p.1) a)
      (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε)) (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε))
      (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε)) (fun ε => a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε))
      (y_j 0) (k_j 0) hγj0_eq hdγj0_eq
      (fun b => c3a_proj_comp b hγj_an) (fun b => c3a_proj_comp b hγi_an)
      hdγj_an (fun b => harel_an.fun_mul (hdγi_an b))
      (c3a_proj_comp a (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (analyticAt_fst.comp analyticAt_snd) hyj0_lt
        (analyticAt_snd.comp analyticAt_snd) hkj0_lt
        (c3a_fst_comp huj0_an.fun_neg) (by simpa [huj0_0] using hT)))
      hγ_pos hγ_vel
  · rw [c3a_jt_congr jetCalc N (hreparam_j.mono fun ε hε => congrFun hε.2 a),
      ← c3a_jt_congr jetCalc N (hreparam_i.mono fun ε hε =>
        show deriv (γ_hit ε (γ_hit ε (y_i ε) (k_i ε) (u_i1 ε)) (a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε))) (-u_j0 ε) a =
            a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_1 ε) a from congrFun hε.2 a)]
    exact c3a_comp_congr_2 compCong N
      (fun p : ℂ × Point × Point => deriv (γ_hit p.1 p.2.1 p.2.2) (-u_j0 p.1) a)
      (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε)) (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε))
      (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε)) (fun ε => a_rel ε • deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε))
      (y_j 0) (k_j 0) hγj0_eq hdγj0_eq
      (fun b => c3a_proj_comp b hγj_an) (fun b => c3a_proj_comp b hγi_an)
      hdγj_an (fun b => harel_an.fun_mul (hdγi_an b))
      (c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη (analyticAt_fst (p := ((0 : ℂ), (y_j 0, k_j 0)))) rfl
        (c3a_snd_fst _) hyj0_lt
        (c3a_snd_snd _) hkj0_lt
        (c3a_fst_comp huj0_an.fun_neg) (by simpa [huj0_0] using hT) a)
      hγ_pos hγ_vel

private theorem c3a_overlap_transition_match
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R)
    (hAn : IsAnalyticSourceReadout C R) (hTr : IsSourceSelectedTractor Λ C R)
    (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2) (hRdir : R_sm ≤ R.directionRadius)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hOv : ∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hHit0 : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4))
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (_hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧ affineOrigin 0 i w = 0)
    (hSingle : ∀ i, ∀ z ∈ C.chart i,
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
                (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    let φ : ℂ → P9Pt → P9Pt := fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
    let c_mul : ℂ → P9Pt → ℂ := fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w
    let τ_src : ℂ → ℂ := fun ε => R.lift.hitTime ε i j z
    let c_i := P.physicalChart i
    let c_j := P.physicalChart j
    let w_i : ℂ → P9Pt := fun ε => chartToPhysical ε i z
    let w_j : ℂ → P9Pt := fun ε => chartToPhysical ε j (φ ε z)
    let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε)
    let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
    let y_j : ℂ → MPt := fun ε => hitBase c_j (w_j ε)
    let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (w_j ε)
    let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
    let u_i1 : ℂ → ℂ := fun ε => s_i ε (τ_src ε)
    let u_j0 : ℂ → ℂ := fun ε => affineOrigin ε j (φ ε z)
    let α_j : ℂ → ℂ := fun ε => affineSlope ε j (φ ε z) * (sourceRayDensity R.lift ε j (φ ε z) 0)⁻¹ ^ 2
    let α_i : ℂ → ℂ := fun ε => deriv (s_i ε) (τ_src ε)
    let a_rel : ℂ → ℂ := fun ε => (c_mul ε z * α_i ε) / α_j ε
    AnalyticAt ℂ a_rel 0 ∧
    (∀ a : Index, jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a) =
      jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε) a)) ∧
    (∀ a : Index, jetTrunc N (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) =
      jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a)) := by
  intro φ c_mul τ_src c_i c_j w_i w_j y_i k_i y_j k_j s_i u_i1 u_j0 α_j α_i a_rel
  have hzi : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hz_tube : z ∈ k5Tube δ_sm R_sm := hChart i hzi
  have hzj_ov : φ 0 z ∈ C.overlap j i := by
    have hpt : (fun q => residue N (C.point i j z q)) = φ 0 z := funext fun q => by rw [(hR.2.2.2.2 i j z hz q).2, c3a_residue_jetTrunc]
    rw [← hpt]; exact (hC.2.2.2.2.2.1 i j z hz).1
  have hzj_ch : φ 0 z ∈ C.chart j := (hC.2.1 j i).2 hzj_ov
  have hzj_tube : φ 0 z ∈ k5Tube δ_sm R_sm := hChart j hzj_ch
  have hzj_big : φ 0 z ∈ k5Tube δ_big R_big := c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hzj_tube)
  have hτ_mem : τ_src 0 ∈ Metric.ball (0 : ℂ) ρ_ray := by
    dsimp only [τ_src]; rw [c3a_mem_ball_zero, (hHit0 i j z hz).1]; exact (hHit0 i j z hz).2.trans_le (min_le_left _ _)
  have hτ_an : AnalyticAt ℂ τ_src 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ ε z q) 0 := fun q => c3a_slice_eps (hR.2.2.2.2 i j z hz q).1
  have hc_z_an : AnalyticAt ℂ (fun ε => c_mul ε z) 0 := c3a_slice_eps (hMul.1.1 i j z hz).1
  have hvel_src := c3a_overlap_velocity_prop jetCalc compCong hC hR hAn hMul hRρ hρ₀r hrPt hδlt hRlt hRdir hOv hBig hdom
    (fun i' j' z' hz' => ⟨(hHit0 i' j' z' hz').1, (hHit0 i' j' z' hz').2.trans_le (min_le_left _ _)⟩) hz
  have hx_match : ∀ b : Index, jetTrunc N (fun ε => R.lift.rayPoint ε i z (τ_src ε) b) =
      jetTrunc N (fun ε => R.lift.rayPoint ε j (φ ε z) 0 b) := (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
  have hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0 := fun q => c3a_slice_eps ((hFields i z hz_tube).2.1 q)
  have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c3a_slice_curve ((hFields j (φ 0 z) hzj_tube).2.1 q) (AnalyticAt.pi hφz_an)
  have hyi_an := c3a_analyticAt_hitBase (c := c_i) hwi_an; have hyj_an := c3a_analyticAt_hitBase (c := c_j) hwj_an
  have hyi0 : y_i 0 = ft2RayBase i z := by simp [y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, c_i, hP.2.2.2.1 i, ← c3a_ft2RayBase_eq_hitBase]
  have hyj0 : y_j 0 = ft2RayBase j (φ 0 z) := by simp [y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3a_ft2RayBase_eq_hitBase]
  have hyi0_lt : ‖y_i 0‖ < R_hit := by rw [hyi0]; exact (hBig i z (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube))).2.2
  have hyj0_lt : ‖y_j 0‖ < R_hit := by rw [hyj0]; exact (hBig j (φ 0 z) hzj_big).2.2
  have hki_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwi_an hyi0_lt
  have hkj_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwj_an hyj0_lt
  have hki0_lt : ‖k_i 0‖ < 5 := by
    have h1 : k_i 0 = (F_hit 0 (y_i 0)).mulVec (nullDir c_i (-z 2, -z 4)) := by
      simp [k_i, canonDir, y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).1.2.2.2.2.2.2.2.1 c_i (y_i 0) (-z 2, -z 4) hyi0_lt
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hkj0_lt : ‖k_j 0‖ < 5 := by
    have h1 : k_j 0 = (F_hit 0 (y_j 0)).mulVec (nullDir c_j (-(φ 0 z) 2, -(φ 0 z) 4)) := by
      simp [k_j, canonDir, y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).1.2.2.2.2.2.2.2.1 c_j (y_j 0) (-(φ 0 z) 2, -(φ 0 z) 4) hyj0_lt
      (by simpa using hzj_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hzj_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hui1_an := c3a_slice_curve ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hτ_an
  have huj0_an := c3a_slice_curve (hFields j (φ 0 z) hzj_tube).2.2.2.1 (AnalyticAt.pi hφz_an)
  have huj0_0 : u_j0 0 = 0 := (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.2.2
  have hui1_0_lt : ‖u_i1 0‖ < T_hit := c3a_mem_ball_zero.1 ((hSingle i z hzi).2 (τ_src 0) hτ_mem).1
  -- Chart `j` at 0 and Chart `i` at `τ_src`
  have hchj := c3a_overlap_chart_j_zero jetCalc compCong hP hC hR hTr hη hRρ hρ₀r hrPt hρray hρT hδlt hRlt hR2
    hChart hBig hDens0 htoNormal_an hF_hit_an hγ_hit_an (hHitFlow 0 (Metric.mem_ball_self hη)).1 hFields hSingle hφz_an hzj_ch
  obtain ⟨hαj_an, hαj0_ne, hchj_eq⟩ := hchj
  have hαi_an : AnalyticAt ℂ α_i 0 := c3a_slice_curve (c3a_jt_param_deriv jetCalc ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1) hτ_an
  have harel_an : AnalyticAt ℂ a_rel 0 := (hc_z_an.fun_mul hαi_an).fun_div hαj_an hαj0_ne
  have hray_i_an := (hAn.2.2.2.1 i z (Or.inl hzi) (τ_src 0) (hdom i z hzi hτ_mem)).1
  have hx0_eq : R.lift.rayPoint 0 i z (τ_src 0) = ft2RayBase j (φ 0 z) := funext fun b => by
    simpa [(hBig j (φ 0 z) hzj_big).2.1] using c3a_jt_eval_zero jetCalc N (hx_match b)
  have hx0_ρ₀ : R.lift.rayPoint 0 i z (τ_src 0) ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 (by rw [hx0_eq]; exact (hBig j (φ 0 z) hzj_big).2.2))
  have hφz_pi : AnalyticAt ℂ (fun ε => φ ε z) 0 := AnalyticAt.pi hφz_an
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  have hyj_pi : AnalyticAt ℂ y_j 0 := AnalyticAt.pi hyj_an
  have hkj_pi : AnalyticAt ℂ k_j 0 := AnalyticAt.pi hkj_an
  have hray_i_pi : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2) (0, τ_src 0) := AnalyticAt.pi hray_i_an
  have hxiτ_pi : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (τ_src ε)) 0 := c3a_slice_curve hray_i_pi hτ_an
  have hxj0_an : ∀ b, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φ ε z) 0 b) 0 := fun b =>
    c3a_comp ((hBig j (φ 0 z) hzj_big).1 b) (analyticAt_id.prod (hφz_pi.prod analyticAt_const)) rfl
  have hxj0_pi : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φ ε z) 0) 0 := AnalyticAt.pi hxj0_an
  have hxiτ_an : ∀ b, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (τ_src ε) b) 0 := fun b => (c3a_proj_an b).comp hxiτ_pi
  have htn_i_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 i z p.2)) (0, τ_src 0) :=
    c3a_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl hray_i_pi hx0_ρ₀
  have hpos_i_τ : ∀ a : Index, jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (τ_src ε)) a) =
      jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε) a) := fun a =>
    c3a_jt_comp_eq_1d jetCalc N
      (fun p => toNormal p.1 (R.lift.rayPoint p.1 i z p.2) a)
      (fun p => γ_hit p.1 (y_i p.1) (k_i p.1) (s_i p.1 p.2) a)
      τ_src (τ_src 0) rfl ((c3a_proj_an a).comp htn_i_an)
      ((c3a_proj_an a).comp (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3a_fst_comp hyi_pi) hyi0_lt (c3a_fst_comp hki_pi) hki0_lt ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hui1_0_lt))
      hτ_an (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ_mem) fun t ht => (((hSingle i z hzi).2 t ht).2.2 a).1)
  have hvel_i_τ : ∀ a : Index, jetTrunc N (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε))
        (deriv (R.lift.rayPoint ε i z) (τ_src ε)) a) =
      jetTrunc N (fun ε => α_i ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) := fun a => by
    have hR_d : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (s_i p.1) p.2 * deriv (γ_hit p.1 (y_i p.1) (k_i p.1)) (s_i p.1 p.2) a) (0, τ_src 0) :=
      (c3a_jt_param_deriv jetCalc ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1).fun_mul
        (c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl (c3a_fst_comp hyi_pi) hyi0_lt
          (c3a_fst_comp hki_pi) hki0_lt ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hui1_0_lt a)
    have h1 := c3a_jt_comp_eq_1d jetCalc N
      (fun p => deriv (fun τ => toNormal p.1 (R.lift.rayPoint p.1 i z τ)) p.2 a)
      (fun p => deriv (s_i p.1) p.2 * deriv (γ_hit p.1 (y_i p.1) (k_i p.1)) (s_i p.1 p.2) a)
      τ_src (τ_src 0) rfl (c3a_analyticAt_deriv_vec jetCalc htn_i_an a) hR_d hτ_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ_mem) fun t ht => (((hSingle i z hzi).2 t ht).2.2 a).2)
    have hchain : (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) (deriv (R.lift.rayPoint ε i z) (τ_src ε)) a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) (τ_src ε) a := by
      filter_upwards [(continuousAt_id.prodMk hτ_an.continuousAt).eventually hray_i_pi.eventually_analyticAt,
        (continuousAt_id.prodMk hxiτ_pi.continuousAt).eventually
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hη, hx0_ρ₀⟩)] with ε hε1 hε2
      exact (congrFun (c3a_deriv_comp_map (c3a_slice_x (htoNormal_an _ hε2)).differentiableAt (c3a_slice_x hε1).differentiableAt) a).symm
    exact (c3a_jt_congr jetCalc N hchain).trans h1
  have hbase_j_ρ₀ : ft2RayBase j (φ 0 z) ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 (hBig j (φ 0 z) hzj_big).2.2)
  have hγ_pos_match : ∀ a : Index, jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a) =
      jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε) a) := fun a => by
    rw [← (hchj_eq a).1, ← hpos_i_τ a]
    exact c3a_comp_congr compCong N (fun p : ℂ × MPt => toNormal p.1 p.2 a)
      (fun ε => R.lift.rayPoint ε j (φ ε z) 0) (fun ε => R.lift.rayPoint ε i z (τ_src ε))
      (ft2RayBase j (φ 0 z)) (hBig j (φ 0 z) hzj_big).2.1
      hxj0_an hxiτ_an
      (c3a_proj_comp a (htoNormal_an (0, ft2RayBase j (φ 0 z)) ⟨Metric.mem_ball_self hη, hbase_j_ρ₀⟩))
      (fun b => (hx_match b).symm)
  have hγ_vel_match : ∀ a : Index, jetTrunc N (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) =
      jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) := fun a => by
    have hpush_eq : jetTrunc N (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε j (φ ε z) 0) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) a) =
        jetTrunc N (fun ε => c_mul ε z * fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) (deriv (R.lift.rayPoint ε i z) (τ_src ε)) a) := by
      have hJ_an : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => toNormal p.1 y a) p.2 (Pi.single b 1)) (0, ft2RayBase j (φ 0 z)) :=
        fun b => c3a_analyticAt_param_fderiv jetCalc ((c3a_proj_an a).comp (htoNormal_an (0, ft2RayBase j (φ 0 z)) ⟨Metric.mem_ball_self hη,
          Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 (hBig j (φ 0 z) hzj_big).2.2)⟩)) b
      have hL_ev : (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε j (φ ε z) 0) (deriv (R.lift.rayPoint ε j (φ ε z)) 0) a) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ b : Index, deriv (R.lift.rayPoint ε j (φ ε z)) 0 b * fderiv ℂ (fun y => toNormal ε y a) (R.lift.rayPoint ε j (φ ε z) 0) (Pi.single b 1) := by
        filter_upwards [(continuousAt_id.prodMk hxj0_pi.continuousAt).eventually
            (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
              (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
              ⟨Metric.mem_ball_self hη, by
                change R.lift.rayPoint 0 j (φ 0 z) 0 ∈ Metric.ball (0 : MPt) ρ₀
                rw [(hBig j (φ 0 z) hzj_big).2.1]; exact hbase_j_ρ₀⟩)] with ε hε
        rw [c3a_fderiv_vec_expand]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun b _ =>
          congrArg (_ * ·) (c3a_fderiv_apply (c3a_slice_x (htoNormal_an _ hε)).differentiableAt a).symm
      have hR_ev : (fun ε => c_mul ε z * fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) (deriv (R.lift.rayPoint ε i z) (τ_src ε)) a) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ b : Index, (c_mul ε z * deriv (R.lift.rayPoint ε i z) (τ_src ε) b) * fderiv ℂ (fun y => toNormal ε y a) (R.lift.rayPoint ε i z (τ_src ε)) (Pi.single b 1) := by
        filter_upwards [(continuousAt_id.prodMk hxiτ_pi.continuousAt).eventually
            (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
              (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds ⟨Metric.mem_ball_self hη, hx0_ρ₀⟩)] with ε hε
        rw [c3a_fderiv_vec_expand]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hd_eq : fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) (Pi.single b 1) a =
            fderiv ℂ (fun y => toNormal ε y a) (R.lift.rayPoint ε i z (τ_src ε)) (Pi.single b 1) :=
          (c3a_fderiv_apply (c3a_slice_x (htoNormal_an _ hε)).differentiableAt a).symm
        rw [hd_eq]; ring
      have hray_j_re : AnalyticAt ℂ (fun q : (ℂ × P9Pt) × ℂ => R.lift.rayPoint q.1.1 j q.1.2 q.2) ((0, φ 0 z), 0) :=
        AnalyticAt.pi fun b => c3a_comp ((hBig j (φ 0 z) hzj_big).1 b) ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
      have hvj_an : ∀ b, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε j (φ ε z)) 0 b) 0 := fun b =>
        c3a_comp (c3a_analyticAt_deriv_vec jetCalc hray_j_re b) ((analyticAt_id.prod hφz_pi).prod analyticAt_const) rfl
      have hvi_an : ∀ b, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) (τ_src ε) b) 0 := fun b =>
        c3a_slice_curve (c3a_analyticAt_deriv_vec jetCalc hray_i_pi b) hτ_an
      have hJ1_an : ∀ b, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => toNormal ε y a) (R.lift.rayPoint ε j (φ ε z) 0) (Pi.single b 1)) 0 :=
        fun b => c3a_slice_curve (hJ_an b) hxj0_pi (by simp [(hBig j (φ 0 z) hzj_big).2.1])
      have hJ2_an : ∀ b, AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => toNormal ε y a) (R.lift.rayPoint ε i z (τ_src ε)) (Pi.single b 1)) 0 :=
        fun b => c3a_slice_curve (hJ_an b) hxiτ_pi hx0_eq
      rw [c3a_jt_congr jetCalc N hL_ev, c3a_jt_congr jetCalc N hR_ev, c3a_jt_sum jetCalc N, c3a_jt_sum jetCalc N]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hJeq := c3a_comp_congr compCong N
          (fun p : ℂ × MPt => fderiv ℂ (fun y => toNormal p.1 y a) p.2 (Pi.single b 1))
          (fun ε => R.lift.rayPoint ε j (φ ε z) 0) (fun ε => R.lift.rayPoint ε i z (τ_src ε))
          (ft2RayBase j (φ 0 z)) (hBig j (φ 0 z) hzj_big).2.1
          hxj0_an hxiτ_an (hJ_an b) (fun c => (hx_match c).symm)
        rw [c3a_jt_mul jetCalc N (hvj_an b) (hJ1_an b), c3a_jt_mul jetCalc N (hc_z_an.fun_mul (hvi_an b)) (hJ2_an b), hvel_src b, hJeq]
      · intro b _; exact (hc_z_an.fun_mul (hvi_an b)).fun_mul (hJ2_an b)
      · intro b _; exact (hvj_an b).fun_mul (hJ1_an b)
    have hdγj_an : AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) 0 :=
      c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyj_pi hyj0_lt hkj_pi hkj0_lt huj0_an
        (by change ‖u_j0 0‖ < T_hit; rw [huj0_0, norm_zero]; exact hρray.trans hρT) a
    have hdγi_an : AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) 0 :=
      c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hui1_an hui1_0_lt a
    have hfi_an : AnalyticAt ℂ (fun ε => fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) (deriv (R.lift.rayPoint ε i z) (τ_src ε)) a) 0 :=
      c3a_analyticAt_toNormal_push jetCalc htoNormal_an hη analyticAt_id rfl hxiτ_pi
        hx0_ρ₀ (fun b => c3a_slice_curve (c3a_analyticAt_deriv_vec jetCalc hray_i_pi b) hτ_an) a
    have hmul_eq : jetTrunc N (fun ε => α_j ε * deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) =
        jetTrunc N (fun ε => (c_mul ε z * α_i ε) * deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) := by
      rw [← (hchj_eq a).2, hpush_eq, c3a_jt_mul jetCalc N hc_z_an hfi_an, hvel_i_τ a,
        c3a_jt_mul jetCalc N hαi_an hdγi_an, c3a_jt_mul jetCalc N (hc_z_an.fun_mul hαi_an) hdγi_an,
        c3a_jt_mul jetCalc N hc_z_an hαi_an, mul_assoc]
    have hinv := (c3a_jt_inv_mul jetCalc N hαj_an hαj0_ne).1
    rw [c3a_jt_mul jetCalc N hαj_an hdγj_an, c3a_jt_mul jetCalc N (hc_z_an.fun_mul hαi_an) hdγi_an] at hmul_eq
    rw [c3a_jt_mul jetCalc N harel_an hdγi_an, c3a_jt_div jetCalc N (hc_z_an.fun_mul hαi_an) hαj_an hαj0_ne]
    calc jetTrunc N (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a)
        = (jetTrunc N (fun ε => (α_j ε)⁻¹) * jetTrunc N α_j) * jetTrunc N (fun ε => deriv (γ_hit ε (y_j ε) (k_j ε)) (u_j0 ε) a) := by rw [hinv, one_mul]
      _ = jetTrunc N (fun ε => (α_j ε)⁻¹) * (jetTrunc N (fun ε => c_mul ε z * α_i ε) * jetTrunc N (fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a)) := by rw [mul_assoc, hmul_eq]
      _ = jetTrunc N (fun ε => c_mul ε z * α_i ε) * jetTrunc N (fun ε => (α_j ε)⁻¹) * jetTrunc N (fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (u_i1 ε) a) := by ring
  exact ⟨harel_an, hγ_pos_match, hγ_vel_match⟩

private theorem c3a_overlap_transition_hit_ev
    {P : GenerationPresentation}
    {η ρ₀ R_hit T_hit R_big δ_sm R_sm : ℝ}
    {g_off : ℂ → MetricField}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hη : 0 < η) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    {i j : K5Chart} {z zj0 : P9Pt}
    (hz_tube : z ∈ k5Tube δ_sm R_sm) (hzj_tube : zj0 ∈ k5Tube δ_sm R_sm)
    {w_i w_j w_p : ℂ → P9Pt} {y_p v_p u_p : ℂ → MPt} {τ_phys : ℂ → ℂ}
    (hy_p : ∀ ε, y_p ε = γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
      (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (τ_phys ε))
    (hv_p : ∀ ε, v_p ε = deriv (γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
      (canonDir (F_hit ε) (P.physicalChart i) (w_i ε))) (τ_phys ε))
    (hu_p : ∀ ε, u_p ε = (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε))
    (hw_p : ∀ ε, w_p ε = p59ChartToPhysical (P.physicalChart j) (y_p ε) (u_p ε))
    (hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0)
    (hwi0 : w_i 0 = generationFlatToPhysical z) (hwj0 : w_j 0 = generationFlatToPhysical zj0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (w_i 0)‖ < R_hit)
    (hyj0_lt : ‖hitBase (P.physicalChart j) (w_j 0)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (w_i 0)‖ < 5)
    (hki_pi : AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) 0)
    (hτp_an : AnalyticAt ℂ τ_phys 0) (hτp0_lt : ‖τ_phys 0‖ < T_hit)
    (hτp_eq : ∀ᶠ ε in 𝓝 (0 : ℂ), y_p ε (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0)
    (hyp0 : y_p 0 = hitBase (P.physicalChart j) (w_j 0))
    (hFp_an : ∀ a b, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0)
    (hup_an : ∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0)
    (hup0_hat_ne : u_p 0 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) ≠ 0)
    (hwp0 : w_p 0 = w_j 0) :
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      w_p ε = hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε) := by
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε); let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
  have hwi0_ch : w_i 0 ∈ canonChart R_hit c_i := ⟨hyi0_lt,
    by simp [hwi0, generationFlatToPhysical]; exact hz_tube.2.2.2.1.trans (hRlt.trans hR2),
    by simp [hwi0, generationFlatToPhysical]; exact hz_tube.2.2.2.2.trans (hRlt.trans hR2)⟩
  have hwj0_ch : w_j 0 ∈ canonChart R_hit c_j := ⟨hyj0_lt,
    by simp [hwj0, generationFlatToPhysical]; exact hzj_tube.2.2.2.1.trans (hRlt.trans hR2),
    by simp [hwj0, generationFlatToPhysical]; exact hzj_tube.2.2.2.2.trans (hRlt.trans hR2)⟩
  have hwp_an_pi : AnalyticAt ℂ w_p 0 := AnalyticAt.pi fun q => by
    have hq : (fun ε => w_p ε q) = fun ε => p59ChartToPhysical c_j (y_p ε) (u_p ε) q := funext fun ε => congrFun (hw_p ε) q
    rw [hq]; fin_cases q
    · exact hyp_an _
    · exact hyp_an _
    · exact hyp_an _
    · exact (hup_an _).fun_div (hup_an _) hup0_hat_ne
    · exact (hup_an _).fun_div (hup_an _) hup0_hat_ne
  filter_upwards [Metric.ball_mem_nhds 0 hη, hτp_eq,
    (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_p ε)) hFp_an).continuousAt.eventually_ne
      (by rw [hyp0, hF_hit_0 _ (c3a_mem_ball_zero.2 hyj0_lt), Matrix.det_one]; exact one_ne_zero),
    (AnalyticAt.pi hwi_an).continuousAt.eventually (c3a_canonChart_isOpen.mem_nhds hwi0_ch),
    hwp_an_pi.continuousAt.eventually (c3a_canonChart_isOpen.mem_nhds (by rw [hwp0]; exact hwj0_ch)),
    hki_pi.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (c3a_mem_ball_zero.2 hki0_lt)),
    hτp_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (c3a_mem_ball_zero.2 hτp0_lt)),
    (hup_an (p1Hat c_j.1, p1Hat c_j.2)).continuousAt.eventually_ne hup0_hat_ne]
    with ε hε hBε hdetε hwiε hwpε hkiε hτpε hupne
  have hfl := (hHitFlow ε hε).1; have hht := (hHitFlow ε hε).2
  have hbase_eq : hitBase c_j (w_p ε) = y_p ε := by rw [hw_p ε]; exact c3a_hitBase_p59ChartToPhysical c_j (y_p ε) (u_p ε) hBε
  have hyp_lt : ‖y_p ε‖ < R_hit := by rw [← hbase_eq]; exact hwpε.1
  have hnull_0 : metricPair (g_off ε (y_i ε)) (k_i ε) (k_i ε) = 0 := by
    have horth := (hfl.2.2.2.2.2.1.2 (y_i ε) (c3a_mem_ball_zero.2 hwiε.1)).2.1
    unfold k_i canonDir metricPair
    rw [c3a_metricPair_pullback_mat, horth]
    change metricPair FixedTangent.metric (nullDir c_i (hitDir (w_i ε))) (nullDir c_i (hitDir (w_i ε))) = 0
    rw [c3a_metricPair_flat_chart c_i]; simp [nullDir, p1Spinor]
  have hnull_p : metricPair (g_off ε (y_p ε)) (v_p ε) (v_p ε) = 0 := by
    rw [hy_p ε, hv_p ε]
    exact (hfl.2.2.2.2.2.2.2.2.2.2.2.1 (y_i ε) (k_i ε) (τ_phys ε) hwiε.1 (c3a_mem_ball_zero.1 hkiε) (c3a_mem_ball_zero.1 hτpε)).2.trans hnull_0
  have hu_null_p : metricPair FixedTangent.metric (u_p ε) (u_p ε) = 0 := by
    have h1 : (F_hit ε (y_p ε)).mulVec (u_p ε) = v_p ε := by
      rw [hu_p ε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mulVec]
    have horth := (hfl.2.2.2.2.2.1.2 (y_p ε) (c3a_mem_ball_zero.2 hyp_lt)).2.1
    unfold metricPair; rw [← horth, ← c3a_metricPair_pullback_mat, h1]; exact hnull_p
  have hv_dir : v_p ε = u_p ε (p1Hat c_j.1, p1Hat c_j.2) • canonDir (F_hit ε) c_j (w_p ε) := by
    have h1 : (F_hit ε (y_p ε)).mulVec (u_p ε) = v_p ε := by
      rw [hu_p ε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mulVec]
    conv_lhs => rw [← h1, c3a_null_vec_eq_smul_nullDir c_j (y_p ε) (u_p ε) hu_null_p hupne, Matrix.mulVec_smul]
    simp only [canonDir, hbase_eq]; rw [hw_p ε]
  have hcan : canonHitAt (F_hit ε) (γ_hit ε) T_hit (y_i ε) (k_i ε) c_j (w_p ε) (u_p ε (p1Hat c_j.1, p1Hat c_j.2)) (τ_phys ε) :=
    ⟨c3a_mem_ball_zero.1 hτpε, by rw [← hy_p ε, hbase_eq], by rw [← hv_p ε]; exact hv_dir⟩
  obtain ⟨_, _, _, _, huniq⟩ := hht i j (w_i ε) ⟨hwiε, w_p ε, hwpε, u_p ε (p1Hat c_j.1, p1Hat c_j.2), τ_phys ε, hcan⟩
  exact (huniq (w_p ε) (u_p ε (p1Hat c_j.1, p1Hat c_j.2)) (τ_phys ε) hwpε hcan).1

private theorem c3a_overlap_transition_congr
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {η R_hit : ℝ} {c_j : Bool × Bool}
    {F_hit : ℂ → Point → Matrix Index Index ℂ}
    (hη : 0 < η)
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    {w_j w_p w_hit : ℂ → P9Pt} {y_p v_p : ℂ → MPt} {a_rel : ℂ → ℂ}
    (hw_p : ∀ ε, w_p ε = p59ChartToPhysical c_j (y_p ε) ((F_hit ε (y_p ε))⁻¹.mulVec (v_p ε)))
    (hyj_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase c_j (w_j ε) a) 0)
    (hkj_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) c_j (w_j ε) a) 0)
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0)
    (hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0)
    (harel_an : AnalyticAt ℂ a_rel 0) (harel0_ne : a_rel 0 ≠ 0)
    (hyj0_lt : ‖hitBase c_j (w_j 0)‖ < R_hit)
    (hwp_eq_hit : ∀ᶠ ε in 𝓝 (0 : ℂ), w_p ε = w_hit ε)
    (hy_jp : ∀ a : Index, jetTrunc N (fun ε => hitBase c_j (w_j ε) a) = jetTrunc N (fun ε => y_p ε a))
    (hk_jp : ∀ a : Index, jetTrunc N (fun ε => canonDir (F_hit ε) c_j (w_j ε) a) =
      jetTrunc N (fun ε => a_rel ε * v_p ε a)) :
    ∀ q : Fin 5, jetTrunc N (fun ε => w_j ε q) = jetTrunc N (fun ε => w_hit ε q) := by
  let y_j : ℂ → MPt := fun ε => hitBase c_j (w_j ε)
  let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (w_j ε)
  let u_j : ℂ → MPt := fun ε => (F_hit ε (y_j ε))⁻¹.mulVec (k_j ε)
  let u_p' : ℂ → MPt := fun ε => (F_hit ε (y_p ε))⁻¹.mulVec (a_rel ε • v_p ε)
  have hy0_eq : y_p 0 = y_j 0 := funext fun a => (c3a_jt_eval_zero jetCalc N (hy_jp a)).symm
  have hyj0_ball : y_j 0 ∈ Metric.ball (0 : Point) R_hit := c3a_mem_ball_zero.2 hyj0_lt
  have hF0_eq : F_hit 0 (y_j 0) = 1 := hF_hit_0 (y_j 0) hyj0_ball
  have hF0_det : (F_hit 0 (y_j 0)).det ≠ 0 := by rw [hF0_eq, Matrix.det_one]; exact one_ne_zero
  have hFj_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => F_hit ε (y_j ε) a b) 0 := fun a b =>
    c3a_slice_curve (hF_hit_an a b ((0 : ℂ), y_j 0) ⟨Metric.mem_ball_self hη, hyj0_ball⟩) (AnalyticAt.pi hyj_an) rfl
  have hFp_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0 := fun a b =>
    c3a_slice_curve (hF_hit_an a b ((0 : ℂ), y_j 0) ⟨Metric.mem_ball_self hη, hyj0_ball⟩) (AnalyticAt.pi hyp_an) hy0_eq
  have hFj_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (F_hit ε (y_j ε)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_j ε)) hFj_an).continuousAt.eventually_ne hF0_det
  have hFp_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (F_hit ε (y_p ε)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_p ε)) hFp_an).continuousAt.eventually_ne (by rw [hy0_eq]; exact hF0_det)
  have hBj_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => (F_hit ε (y_j ε))⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => F_hit ε (y_j ε)) hFj_an hF0_det
  have hBp_an : ∀ a b : Index, AnalyticAt ℂ (fun ε => (F_hit ε (y_p ε))⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => F_hit ε (y_p ε)) hFp_an (by rw [hy0_eq]; exact hF0_det)
  have hF_eq : ∀ a b : Index, jetTrunc N (fun ε => F_hit ε (y_j ε) a b) = jetTrunc N (fun ε => F_hit ε (y_p ε) a b) := fun a b =>
    c3a_comp_congr compCong N (fun p : ℂ × MPt => F_hit p.1 p.2 a b) y_j y_p (y_j 0) rfl
      hyj_an hyp_an (hF_hit_an a b ((0 : ℂ), y_j 0) ⟨Metric.mem_ball_self hη, hyj0_ball⟩) hy_jp
  have huj_an : ∀ a : Index, AnalyticAt ℂ (fun ε => u_j ε a) 0 := c3a_analyticAt_mulVec hBj_an hkj_an
  have hup'_an : ∀ a : Index, AnalyticAt ℂ (fun ε => u_p' ε a) 0 :=
    c3a_analyticAt_mulVec hBp_an (fun b => harel_an.fun_mul (hvp_an b))
  have hU0_ne : u_j 0 (p1Hat c_j.1, p1Hat c_j.2) ≠ 0 := by
    have hF0' : F_hit 0 (hitBase c_j (w_j 0)) = 1 := hF0_eq
    simp only [u_j, k_j, canonDir, y_j, hF0', inv_one, Matrix.one_mulVec]
    rcases c_j with ⟨a, b⟩; cases a <;> cases b <;> simp [nullDir, p1Spinor, p1Hat]
  have hu_eq : ∀ a : Index, jetTrunc N (fun ε => u_j ε a) = jetTrunc N (fun ε => u_p' ε a) := by
    intro a
    have h1 : jetTrunc N (fun ε => u_j ε a) = ∑ b : Index, jetTrunc N (fun ε => (F_hit ε (y_j ε))⁻¹ a b) *
        jetTrunc N (fun ε => a_rel ε * v_p ε b) := by
      change jetTrunc N (fun ε => ∑ b : Index, (F_hit ε (y_j ε))⁻¹ a b * k_j ε b) = _
      rw [c3a_jt_sum jetCalc N Finset.univ _ fun b _ => (hBj_an a b).fun_mul (hkj_an b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [c3a_jt_mul jetCalc N (hBj_an a b) (hkj_an b), hk_jp b]
    have h2 : ∀ b : Index, jetTrunc N (fun ε => a_rel ε * v_p ε b) =
        ∑ c : Index, jetTrunc N (fun ε => F_hit ε (y_j ε) b c) * jetTrunc N (fun ε => u_p' ε c) := by
      intro b
      have hev : (fun ε => a_rel ε * v_p ε b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ c : Index, F_hit ε (y_p ε) b c * u_p' ε c := by
        filter_upwards [hFp_det] with ε hdet
        have hm : (F_hit ε (y_p ε)).mulVec (u_p' ε) = a_rel ε • v_p ε := by
          simp only [u_p', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
        exact (congrFun hm b).symm
      rw [c3a_jt_congr jetCalc N hev, c3a_jt_sum jetCalc N Finset.univ _ fun c _ => (hFp_an b c).fun_mul (hup'_an c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [c3a_jt_mul jetCalc N (hFp_an b c) (hup'_an c), hF_eq b c]
    have h3 : ∀ c : Index, (∑ b : Index, jetTrunc N (fun ε => (F_hit ε (y_j ε))⁻¹ a b) *
        jetTrunc N (fun ε => F_hit ε (y_j ε) b c)) = if a = c then (1 : JetAlgebra N) else 0 := by
      intro c
      have hsum : (∑ b : Index, jetTrunc N (fun ε => (F_hit ε (y_j ε))⁻¹ a b) *
          jetTrunc N (fun ε => F_hit ε (y_j ε) b c)) =
          jetTrunc N (fun ε => ((F_hit ε (y_j ε))⁻¹ * F_hit ε (y_j ε)) a c) := by
        change _ = jetTrunc N (fun ε => ∑ b : Index, (F_hit ε (y_j ε))⁻¹ a b * F_hit ε (y_j ε) b c)
        rw [c3a_jt_sum jetCalc N Finset.univ _ fun b _ => (hBj_an a b).fun_mul (hFj_an b c)]
        exact Finset.sum_congr rfl fun b _ => (c3a_jt_mul jetCalc N (hBj_an a b) (hFj_an b c)).symm
      rw [hsum]
      have hev : (fun ε => ((F_hit ε (y_j ε))⁻¹ * F_hit ε (y_j ε)) a c) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => if a = c then (1 : ℂ) else 0 := by
        filter_upwards [hFj_det] with ε hdet
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
      rw [c3a_jt_congr jetCalc N hev]
      split_ifs <;> [exact c3a_jt_one jetCalc N; exact c3a_jt_zero jetCalc N]
    rw [h1]
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, h3]
    simp
  intro q
  rw [← c3a_jt_congr jetCalc N (hwp_eq_hit.mono fun ε hε => congrFun hε q)]
  have hL_ev : (fun ε => w_j ε q) =ᶠ[𝓝 (0 : ℂ)] fun ε => p59ChartToPhysical c_j (y_j ε) (u_j ε) q := by
    filter_upwards [hFj_det] with ε hdet
    have hu : u_j ε = nullDir c_j (hitDir (w_j ε)) := by
      simp only [u_j, k_j, canonDir, y_j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    rw [hu, c3a_p59ChartToPhysical_canonDir]
  have hR_ev : (fun ε => w_p ε q) =ᶠ[𝓝 (0 : ℂ)] fun ε => p59ChartToPhysical c_j (y_p ε) (u_p' ε) q := by
    filter_upwards [harel_an.continuousAt.eventually_ne harel0_ne] with ε haε
    rw [hw_p ε]; simp only [u_p', Matrix.mulVec_smul, c3a_p59ChartToPhysical_smul _ _ _ haε]
  rw [c3a_jt_congr jetCalc N hL_ev, c3a_jt_congr jetCalc N hR_ev]
  have hU0'_ne : u_p' 0 (p1Hat c_j.1, p1Hat c_j.2) ≠ 0 := by
    rw [← c3a_jt_eval_zero jetCalc N (hu_eq (p1Hat c_j.1, p1Hat c_j.2))]; exact hU0_ne
  fin_cases q
  · exact hy_jp (p1Other c_j.1, p1Hat c_j.2)
  · exact hy_jp (p1Hat c_j.1, p1Other c_j.2)
  · exact hy_jp (p1Other c_j.1, p1Other c_j.2)
  · change jetTrunc N (fun ε => u_j ε (p1Other c_j.1, p1Hat c_j.2) / u_j ε (p1Hat c_j.1, p1Hat c_j.2)) =
      jetTrunc N (fun ε => u_p' ε (p1Other c_j.1, p1Hat c_j.2) / u_p' ε (p1Hat c_j.1, p1Hat c_j.2))
    rw [c3a_jt_div jetCalc N (huj_an _) (huj_an _) hU0_ne, c3a_jt_div jetCalc N (hup'_an _) (hup'_an _) hU0'_ne,
      hu_eq _, jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.1 N (huj_an _) (hup'_an _) hU0_ne (hu_eq _)]
  · change jetTrunc N (fun ε => u_j ε (p1Hat c_j.1, p1Other c_j.2) / u_j ε (p1Hat c_j.1, p1Hat c_j.2)) =
      jetTrunc N (fun ε => u_p' ε (p1Hat c_j.1, p1Other c_j.2) / u_p' ε (p1Hat c_j.1, p1Hat c_j.2))
    rw [c3a_jt_div jetCalc N (huj_an _) (huj_an _) hU0_ne, c3a_jt_div jetCalc N (hup'_an _) (hup'_an _) hU0'_ne,
      hu_eq _, jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.1 N (huj_an _) (hup'_an _) hU0_ne (hu_eq _)]

private theorem c3a_overlap_transition_finish
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {P : GenerationPresentation}
    {η ρ₀ R_hit T_hit R_big δ_sm R_sm : ℝ}
    {g_off : ℂ → MetricField}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hη : 0 < η) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    {i j : K5Chart} {z zj0 : P9Pt}
    (hz_tube : z ∈ k5Tube δ_sm R_sm) (hzj_tube : zj0 ∈ k5Tube δ_sm R_sm)
    {w_i w_j : ℂ → P9Pt} {s_1 a_rel : ℂ → ℂ}
    (hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0) (hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0)
    (hwi0 : w_i 0 = generationFlatToPhysical z) (hwj0 : w_j 0 = generationFlatToPhysical zj0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (w_i 0)‖ < R_hit)
    (hyj0_lt : ‖hitBase (P.physicalChart j) (w_j 0)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (w_i 0)‖ < 5)
    (hs1_an : AnalyticAt ℂ s_1 0) (hs1_0_lt : ‖s_1 0‖ < T_hit)
    (harel_an : AnalyticAt ℂ a_rel 0)
    (hy_reparam : ∀ a : Index,
      jetTrunc N (fun ε => hitBase (P.physicalChart j) (w_j ε) a) =
        jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
          (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (s_1 ε) a) ∧
      jetTrunc N (fun ε => canonDir (F_hit ε) (P.physicalChart j) (w_j ε) a) =
        jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
          (canonDir (F_hit ε) (P.physicalChart i) (w_i ε))) (s_1 ε) a)) :
    ∀ q : Fin 5,
      jetTrunc N (fun ε => w_j ε q) =
      jetTrunc N (fun ε => hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε) q) := by
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε); let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
  let y_j : ℂ → MPt := fun ε => hitBase c_j (w_j ε); let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (w_j ε)
  have hyi_an := c3a_analyticAt_hitBase (c := c_i) hwi_an; have hyj_an := c3a_analyticAt_hitBase (c := c_j) hwj_an
  have hki_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwi_an hyi0_lt
  have hkj_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwj_an hyj0_lt
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  let B : ℂ × ℂ → ℂ := fun p => γ_hit p.1 (y_i p.1) (k_i p.1) p.2 (p1Hat c_j.1, p1Hat c_j.2)
  have hB_an : AnalyticAt ℂ B (0, s_1 0) :=
    (c3a_proj_an (p1Hat c_j.1, p1Hat c_j.2)).comp
      (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl (c3a_fst_comp hyi_pi) hyi0_lt
        (c3a_fst_comp hki_pi) hki0_lt analyticAt_snd hs1_0_lt)
  have hB0 : B (0, s_1 0) = 0 := (c3a_jt_eval_zero jetCalc N (hy_reparam (p1Hat c_j.1, p1Hat c_j.2)).1).symm.trans (by simp [c_j, hitBase])
  have hkj0_hat : k_j 0 (p1Hat c_j.1, p1Hat c_j.2) = 1 := by
    dsimp only [k_j, canonDir]; rw [hF_hit_0 (y_j 0) (c3a_mem_ball_zero.2 hyj0_lt), Matrix.one_mulVec]; simp [nullDir, p1Spinor]
  have hB_deriv : deriv (fun τ => B (0, τ)) (s_1 0) ≠ 0 := by
    have h3 : a_rel 0 * deriv (γ_hit 0 (y_i 0) (k_i 0)) (s_1 0) (p1Hat c_j.1, p1Hat c_j.2) = 1 :=
      (c3a_jt_eval_zero jetCalc N (hy_reparam (p1Hat c_j.1, p1Hat c_j.2)).2).symm.trans hkj0_hat
    have hd : DifferentiableAt ℂ (γ_hit 0 (y_i 0) (k_i 0)) (s_1 0) :=
      (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_const rfl analyticAt_const hyi0_lt
        analyticAt_const hki0_lt analyticAt_id hs1_0_lt).differentiableAt
    rw [c3a_deriv_apply hd (p1Hat c_j.1, p1Hat c_j.2)]
    intro h0; rw [h0, mul_zero] at h3; exact zero_ne_one h3
  obtain ⟨τ_phys, hτp_an, hτp0, hτp_eq⟩ := c3a_analyticAt_1d_root compInv hB_an hB0 hB_deriv
  have hs1_eq_τp : jetTrunc N s_1 = jetTrunc N τ_phys := by
    refine c3a_jt_root_unique jetCalc compInv compCong hB_an hs1_an hτp_an hτp0.symm hB_deriv ?_
    rw [c3a_jt_congr jetCalc N hτp_eq, c3a_jt_zero jetCalc N]
    dsimp only [B]; rw [← (hy_reparam (p1Hat c_j.1, p1Hat c_j.2)).1]
    have h0 : (fun ε => y_j ε (p1Hat c_j.1, p1Hat c_j.2)) = fun _ => (0 : ℂ) := funext fun _ => by simp [y_j, hitBase]
    rw [h0, c3a_jt_zero jetCalc N]
  let y_p : ℂ → MPt := fun ε => γ_hit ε (y_i ε) (k_i ε) (τ_phys ε)
  let v_p : ℂ → MPt := fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (τ_phys ε)
  let u_p : ℂ → MPt := fun ε => (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε)
  let w_p : ℂ → P9Pt := fun ε => p59ChartToPhysical c_j (y_p ε) (u_p ε)
  have hyp0 : y_p 0 = y_j 0 := funext fun a => by dsimp only [y_p]; rw [hτp0, ← c3a_jt_eval_zero jetCalc N (hy_reparam a).1]
  have hvp0 : a_rel 0 • v_p 0 = k_j 0 := funext fun a => by
    change a_rel 0 * deriv (γ_hit 0 (y_i 0) (k_i 0)) (τ_phys 0) a = k_j 0 a
    rw [hτp0, ← c3a_jt_eval_zero jetCalc N (hy_reparam a).2]
  have harel0_ne : a_rel 0 ≠ 0 := by
    have h1 : (a_rel 0 • v_p 0) (p1Hat c_j.1, p1Hat c_j.2) = 1 := by rw [hvp0]; exact hkj0_hat
    intro h0; rw [h0, zero_smul] at h1; exact zero_ne_one h1
  have hup0 : u_p 0 = (a_rel 0)⁻¹ • nullDir c_j (hitDir (w_j 0)) := by
    have h1 : F_hit 0 (y_p 0) = 1 := by rw [hyp0]; exact hF_hit_0 _ (c3a_mem_ball_zero.2 hyj0_lt)
    have h2 : v_p 0 = (a_rel 0)⁻¹ • k_j 0 := by rw [← hvp0, smul_smul, inv_mul_cancel₀ harel0_ne, one_smul]
    dsimp only [u_p]; rw [h1, inv_one, Matrix.one_mulVec, h2]
    dsimp only [k_j, canonDir]; rw [hF_hit_0 (y_j 0) (c3a_mem_ball_zero.2 hyj0_lt), Matrix.one_mulVec]
  have hup0_hat_ne : u_p 0 (p1Hat c_j.1, p1Hat c_j.2) ≠ 0 := by rw [hup0]; simp [nullDir, p1Spinor, harel0_ne]
  have hwp0 : w_p 0 = w_j 0 := by
    dsimp only [w_p]; rw [hyp0, hup0, c3a_p59ChartToPhysical_smul _ _ _ (inv_ne_zero harel0_ne), c3a_p59ChartToPhysical_canonDir]
  have hyp_pi : AnalyticAt ℂ y_p 0 :=
    c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hτp_an (by rw [hτp0]; exact hs1_0_lt)
  have hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0 := fun a => (c3a_proj_an a).comp hyp_pi
  have hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0 :=
    c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hτp_an (by rw [hτp0]; exact hs1_0_lt)
  have hFp_an : ∀ a b, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0 := fun a b =>
    c3a_slice_curve (hF_hit_an a b _ ⟨Metric.mem_ball_self hη, c3a_mem_ball_zero.2 hyj0_lt⟩) hyp_pi hyp0
  have hFpinv_an := AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => F_hit ε (y_p ε)) hFp_an
    (by rw [hyp0, hF_hit_0 _ (c3a_mem_ball_zero.2 hyj0_lt), Matrix.det_one]; exact one_ne_zero)
  have hup_an : ∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0 := c3a_analyticAt_mulVec hFpinv_an hvp_an
  have hwp_eq_hit : ∀ᶠ ε in 𝓝 (0 : ℂ), w_p ε = hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε) :=
    c3a_overlap_transition_hit_ev hη hRlt hR2 hF_hit_0 hHitFlow hz_tube hzj_tube
      (w_i := w_i) (w_j := w_j) (w_p := w_p) (y_p := y_p) (v_p := v_p) (u_p := u_p) (τ_phys := τ_phys)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hwi_an hwi0 hwj0 hyi0_lt hyj0_lt hki0_lt hki_pi hτp_an (by rw [hτp0]; exact hs1_0_lt) hτp_eq hyp_an hyp0
      hFp_an hup_an hup0_hat_ne hwp0
  have hy_jp : ∀ a : Index, jetTrunc N (fun ε => y_j ε a) = jetTrunc N (fun ε => y_p ε a) := fun a => by
    rw [(hy_reparam a).1]
    exact c3a_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => γ_hit p.1 (y_i p.1) (k_i p.1) p.2 a) s_1 τ_phys (s_1 0) rfl hs1_an hτp_an
      (c3a_proj_comp a (c3a_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3a_fst_comp hyi_pi) hyi0_lt (c3a_fst_comp hki_pi) hki0_lt analyticAt_snd hs1_0_lt))
      hs1_eq_τp
  have hk_jp : ∀ a : Index, jetTrunc N (fun ε => k_j ε a) = jetTrunc N (fun ε => a_rel ε * v_p ε a) := fun a => by
    rw [(hy_reparam a).2]
    exact c3a_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => a_rel p.1 * deriv (γ_hit p.1 (y_i p.1) (k_i p.1)) p.2 a) s_1 τ_phys (s_1 0) rfl hs1_an hτp_an
      ((c3a_fst_comp harel_an).fun_mul (c3a_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl
        (c3a_fst_comp hyi_pi) hyi0_lt (c3a_fst_comp hki_pi) hki0_lt analyticAt_snd hs1_0_lt a))
      hs1_eq_τp
  exact c3a_overlap_transition_congr jetCalc compCong hη hF_hit_an hF_hit_0 (fun _ => rfl)
    hyj_an hkj_an hyp_an hvp_an harel_an harel0_ne hyj0_lt hwp_eq_hit hy_jp hk_jp

private theorem c3a_overlap_transition
    (flowReparam : T_4_2_flow_reparam)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R)
    (hAn : IsAnalyticSourceReadout C R) (hTr : IsSourceSelectedTractor Λ C R)
    (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρ₀r : ρ₀ ≤ rPt) (hrPt : rPt ≤ R.pointRadius)
    (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2) (hRdir : R_sm ≤ R.directionRadius)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hOv : ∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hHit0 : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4))
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧ affineOrigin 0 i w = 0)
    (hSingle : ∀ i, ∀ z ∈ C.chart i,
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
                (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    ∀ q : Fin 5,
      jetTrunc N (fun ε => match R.lift.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => chartToPhysical ε j (φ i j z) q) =
      jetTrunc N (fun ε => hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (chartToPhysical ε i z) q) := by
  let φ : ℂ → P9Pt → P9Pt := fun ε w => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
  let c_mul : ℂ → P9Pt → ℂ := fun ε w => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j w
  let τ_src : ℂ → ℂ := fun ε => R.lift.hitTime ε i j z
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  have hzi : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hz_tube : z ∈ k5Tube δ_sm R_sm := hChart i hzi
  have hzj_ov : φ 0 z ∈ C.overlap j i := by
    have hpt : (fun q => residue N (C.point i j z q)) = φ 0 z := funext fun q => by rw [(hR.2.2.2.2 i j z hz q).2, c3a_residue_jetTrunc]
    rw [← hpt]; exact (hC.2.2.2.2.2.1 i j z hz).1
  have hzj_ch : φ 0 z ∈ C.chart j := (hC.2.1 j i).2 hzj_ov
  have hzj_tube : φ 0 z ∈ k5Tube δ_sm R_sm := hChart j hzj_ch
  have hzj_big : φ 0 z ∈ k5Tube δ_big R_big := c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hzj_tube)
  have hτ_mem : τ_src 0 ∈ Metric.ball (0 : ℂ) ρ_ray := by
    dsimp only [τ_src]; rw [c3a_mem_ball_zero, (hHit0 i j z hz).1]; exact (hHit0 i j z hz).2.trans_le (min_le_left _ _)
  have hτ_an : AnalyticAt ℂ τ_src 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ ε z q) 0 := fun q => c3a_slice_eps (hR.2.2.2.2 i j z hz q).1
  let w_i : ℂ → P9Pt := fun ε => chartToPhysical ε i z
  let w_j : ℂ → P9Pt := fun ε => chartToPhysical ε j (φ ε z)
  let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε); let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
  let y_j : ℂ → MPt := fun ε => hitBase c_j (w_j ε); let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (w_j ε)
  let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
  let u_i1 : ℂ → ℂ := fun ε => s_i ε (τ_src ε); let u_j0 : ℂ → ℂ := fun ε => affineOrigin ε j (φ ε z)
  have hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0 := fun q => c3a_slice_eps ((hFields i z hz_tube).2.1 q)
  have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c3a_slice_curve ((hFields j (φ 0 z) hzj_tube).2.1 q) (AnalyticAt.pi hφz_an)
  have hyi_an := c3a_analyticAt_hitBase (c := c_i) hwi_an; have hyj_an := c3a_analyticAt_hitBase (c := c_j) hwj_an
  have hyi0 : y_i 0 = ft2RayBase i z := by simp [y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, c_i, hP.2.2.2.1 i, ← c3a_ft2RayBase_eq_hitBase]
  have hyj0 : y_j 0 = ft2RayBase j (φ 0 z) := by simp [y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3a_ft2RayBase_eq_hitBase]
  have hyi0_lt : ‖y_i 0‖ < R_hit := by rw [hyi0]; exact (hBig i z (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube))).2.2
  have hyj0_lt : ‖y_j 0‖ < R_hit := by rw [hyj0]; exact (hBig j (φ 0 z) hzj_big).2.2
  have hki_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwi_an hyi0_lt
  have hkj_an := c3a_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwj_an hyj0_lt
  have hki0_lt : ‖k_i 0‖ < 5 := by
    have h1 : k_i 0 = (F_hit 0 (y_i 0)).mulVec (nullDir c_i (-z 2, -z 4)) := by
      simp [k_i, canonDir, y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).1.2.2.2.2.2.2.2.1 c_i (y_i 0) (-z 2, -z 4) hyi0_lt
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hkj0_lt : ‖k_j 0‖ < 5 := by
    have h1 : k_j 0 = (F_hit 0 (y_j 0)).mulVec (nullDir c_j (-(φ 0 z) 2, -(φ 0 z) 4)) := by
      simp [k_j, canonDir, y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).1.2.2.2.2.2.2.2.1 c_j (y_j 0) (-(φ 0 z) 2, -(φ 0 z) 4) hyj0_lt
      (by simpa using hzj_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hzj_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hui1_an := c3a_slice_curve ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hτ_an
  have huj0_an := c3a_slice_curve (hFields j (φ 0 z) hzj_tube).2.2.2.1 (AnalyticAt.pi hφz_an)
  have huj0_0 : u_j0 0 = 0 := (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.2.2
  have hui1_0_lt : ‖u_i1 0‖ < T_hit := c3a_mem_ball_zero.1 ((hSingle i z hzi).2 (τ_src 0) hτ_mem).1
  let α_j : ℂ → ℂ := fun ε => affineSlope ε j (φ ε z) * (sourceRayDensity R.lift ε j (φ ε z) 0)⁻¹ ^ 2
  let α_i : ℂ → ℂ := fun ε => deriv (s_i ε) (τ_src ε)
  let a_rel : ℂ → ℂ := fun ε => (c_mul ε z * α_i ε) / α_j ε
  obtain ⟨harel_an, hγ_pos_match, hγ_vel_match⟩ :=
    c3a_overlap_transition_match jetCalc compCong hP hC hR hAn hTr hMul hη hRρ hρ₀r hrPt hρray hρT hδlt hRlt hR2 hRdir
      hChart hOv hBig hdom hHit0 hDens0 htoNormal_an hF_hit_an hγ_hit_an hF_hit_0 hHitFlow hFields hSingle hz
  let s_1 : ℂ → ℂ := fun ε => u_i1 ε - a_rel ε * u_j0 ε
  have hs1_an : AnalyticAt ℂ s_1 0 := hui1_an.fun_sub (harel_an.fun_mul huj0_an)
  have hs1_0 : s_1 0 = u_i1 0 := by simp [s_1, huj0_0]
  have hy_reparam : ∀ a : Index,
      jetTrunc N (fun ε => y_j ε a) = jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (s_1 ε) a) ∧
      jetTrunc N (fun ε => k_j ε a) = jetTrunc N (fun ε => a_rel ε * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_1 ε) a) :=
    c3a_overlap_reparam_match flowReparam jetCalc compCong hη (hρray.trans hρT) hγ_hit_an
      (fun ε hε => (hHitFlow ε hε).1) hyi_an hki_an hyj_an hkj_an hui1_an huj0_an harel_an hyi0_lt hki0_lt hui1_0_lt hyj0_lt hkj0_lt huj0_0 hγ_pos_match hγ_vel_match
  exact c3a_overlap_transition_finish jetCalc compInv compCong hη hRlt hR2 hF_hit_an hγ_hit_an hF_hit_0 hHitFlow
    hz_tube hzj_tube hwi_an hwj_an (hFields i z hz_tube).2.2.2.2.2.1 (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1
    hyi0_lt hyj0_lt hki0_lt hs1_an (by rw [hs1_0]; exact hui1_0_lt) harel_an hy_reparam

/-! ### Part 7: Final assembly of `S_5_9_source_to_physical_hit_v1_v1` -/

theorem S_5_9_source_to_physical_hit_v1_v1
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (flowReparam : T_4_2_flow_reparam)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_source_to_physical_hit_v1 := by
  intro N Λ P C R η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm rPt ρ_ray
    g_off toNormal F_hit γ_hit
    hP hC hR hAn hTr hMul
    hη hRhit _ hRρ _ hrPt_le hρ₀r hρray hρT
    hδsm hδlt hRsm hRlt hR2 hRdir hChart hOv hBig hRayGeo hHit0 hDens0
    hg_off_an htoNormal_an hF_hit_an hγ_hit_an hg_off_0 hF_hit_0 _ hHitFlow
  let δ_mid : ℝ := (δ_sm + δ_big) / 2
  let R_mid : ℝ := (R_sm + R_big) / 2
  have hδsm_mid : δ_sm < δ_mid := by dsimp [δ_mid]; linarith
  have hδmid_big : δ_mid < δ_big := by dsimp [δ_mid]; linarith
  have hRsm_mid : R_sm < R_mid := by dsimp [R_mid]; linarith
  have hRmid_big : R_mid < R_big := by dsimp [R_mid]; linarith
  obtain ⟨physicalHitTime, htHit⟩ := c3a_construct_physicalHitTime compInv P R
    η ρ₀ R_hit δ_big R_big δ_mid R_mid ρ_ray toNormal hP hη hRρ hρray hδmid_big hRmid_big
    (fun i w hw => ⟨(hBig i w hw).1, (hBig i w hw).2.1, (hBig i w hw).2.2.1, (hBig i w hw).2.2.2.1⟩)
    htoNormal_an (fun x hx => (hg_off_0 x hx).2)
  let chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt := fun ε i w =>
    let t := physicalHitTime ε i w
    let y := toNormal ε (R.lift.rayPoint ε i w t)
    let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
    p59ChartToPhysical (P.physicalChart i) y ((F_hit ε y)⁻¹.mulVec v)
  let projectedVelocityScale : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
    let t := physicalHitTime ε i w
    let y := toNormal ε (R.lift.rayPoint ε i w t)
    let v := fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i w t) (deriv (R.lift.rayPoint ε i w) t)
    ((F_hit ε y)⁻¹.mulVec v) (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)
  let affineSlope : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
    sourceRayDensity R.lift ε i w (physicalHitTime ε i w) ^ 2 * projectedVelocityScale ε i w
  let affineOrigin : ℂ → K5Chart → P9Pt → ℂ := fun ε i w =>
    -sourceReadoutAffineOffset R ε i w (physicalHitTime ε i w) * affineSlope ε i w
  have hMidProps := fun i w hw => c3a_mid_fields_props jetCalc hP hR hη hRρ hρ₀r hrPt_le hρray hδmid_big hRmid_big
    hBig hDens0 htoNormal_an hF_hit_an hg_off_0 hF_hit_0 (fun i' w' hw' => ⟨(htHit i' w' hw').1, (htHit i' w' hw').2.1⟩) i w hw
  obtain ⟨chartToSource, hSrcInv⟩ := c3a_construct_chartToSource compInv δ_sm δ_mid R_sm R_mid
    hδsm_mid hRsm_mid chartToPhysical (fun i w hw => ⟨(hMidProps i w hw).2.1, (hMidProps i w hw).2.2.2.2.2.2.1⟩)
  have hFund0_zero := c3a_fund_01_zero_on_tube jetCalc hC hTr hδsm hRsm
    (fun i w hw => (hBig i w (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hw))).2.2.2.2 0 1)
    (fun i w hw => by
      have hB := hBig i w (c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hw))
      simp only [sourceRayDensity, hB.2.1]; exact hDens0 _ (Metric.ball_subset_ball hRρ.le (c3a_mem_ball_zero.2 hB.2.2.1)))
  have hSmProps : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => projectedVelocityScale v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      projectedVelocityScale 0 i w = generationHilbertFrameSign i ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧ affineOrigin 0 i w = 0 := fun i w hw => by
    have hM := hMidProps i w (c3a_closure_k5Tube_subset hδsm_mid hRsm_mid (subset_closure hw))
    refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2, ?_⟩
    simp only [affineOrigin, hM.2.2.2.2.2.1, sourceReadoutAffineOffset, generationAffineDisplacement,
      hFund0_zero i w hw, zero_div, neg_zero, zero_mul]
  have hSingle_all : ∀ i, ∀ z ∈ C.chart i,
      affineSlope 0 i z ≠ 0 ∧ projectedVelocityScale 0 i z ≠ 0 ∧
      jetTrunc N (fun ε => affineSlope ε i z) = jetTrunc N (fun ε =>
        sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2 * projectedVelocityScale ε i z) ∧
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), physicalHitTime ε i z ∈ R.rayDomain i z) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), chartToPhysical ε i z ∈ canonChart R_hit (P.physicalChart i)) ∧
      (∀ q : Fin 5, jetTrunc N (fun ε => chartToSource ε i (chartToPhysical ε i z) q) = algebraMap ℂ _ (z q)) ∧
      (∀ a : Index, jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a) =
        jetTrunc N (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a)) ∧
      (∀ a : Index, jetTrunc N (fun ε =>
        let t := physicalHitTime ε i z
        fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z t) (deriv (R.lift.rayPoint ε i z) t) a) =
        jetTrunc N (fun ε => projectedVelocityScale ε i z *
          canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a)) ∧
      (∀ q : Fin 2, jetTrunc N (fun ε =>
        let t := physicalHitTime ε i z
        ((R.lift.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) q) =
        jetTrunc N (fun ε => opticalCauchyJet (R.lift.density ε ∘ R.lift.rayPoint ε i z) (physicalHitTime ε i z) q)) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
                (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a) := fun i z hz => by
    have hz_tube := hChart i hz
    have hz_cl : z ∈ closure (k5Tube δ_mid R_mid) := subset_closure (c3a_closure_k5Tube_subset hδsm_mid hRsm_mid (subset_closure hz_tube))
    have hz_big := c3a_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube)
    have hS := hSmProps i z hz_tube; have hT := htHit i z hz_cl
    have hPV := c3a_single_chart_pos_vel jetCalc hR hAn hη hRρ hρ₀r hrPt_le hρray hDens0 htoNormal_an hF_hit_an hg_off_0 hF_hit_0
      (fun ε hε => ⟨(hHitFlow ε hε).2.1, fun y hy => ((hHitFlow ε hε).2.2.1.2.2.2.2.2.1.2 y hy).2.1⟩)
      hz (hBig i z hz_big).2.2.2.1 (hRayGeo i z hz).1 (hBig i z hz_big).2.2.1 (fun t ht => ((hRayGeo i z hz).2.2 t ht).1)
      (c3a_slice_eps hS.1) hS.2.2.2.2.2.1 ((continuousAt_id.prodMk continuousAt_const).eventually hT.2.2)
      (fun _ => rfl) (fun _ => rfl) (fun q => c3a_slice_eps (hS.2.1 q)) (c3a_slice_eps hS.2.2.1) hS.2.2.2.2.2.2.2.1
    have hCau := c3a_single_chart_cauchy jetCalc hTr hρray hz (hRayGeo i z hz).1 (c3a_slice_eps hS.1) hS.2.2.2.2.2.1
    have hSh := c3a_single_chart_shift_geo c2 jetCalc hP hR hAn hTr hη hRhit hRρ hρ₀r hrPt_le hρray hρT hDens0
      hg_off_an htoNormal_an hF_hit_an hγ_hit_an hg_off_0 (fun ε hε => ⟨(hHitFlow ε hε).1, (hHitFlow ε hε).2.1, (hHitFlow ε hε).2.2.1⟩)
      hz (hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (hz_tube.2.2.2.2.trans (hRlt.trans hR2))
      (hBig i z hz_big).2.2.2.1 (hRayGeo i z hz).1 (hRayGeo i z hz).2.1 (hRayGeo i z hz).2.2
      (c3a_slice_eps hS.1) hS.2.2.2.2.2.1 (fun _ => rfl) (fun q => c3a_slice_eps (hS.2.1 q)) hS.2.2.2.2.2.2.1
      (c3a_slice_eps hS.2.2.1) hS.2.2.2.2.2.2.2.1 (c3a_slice_eps hS.2.2.2.1) hS.2.2.2.2.2.2.2.2.1 hPV.1 hPV.2
    have hUn := c3a_single_chart_unshift jetCalc hP hAn hη hRρ hρT htoNormal_an hF_hit_an hγ_hit_an
      (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1 hz (hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (hz_tube.2.2.2.2.trans (hRlt.trans hR2))
      (hBig i z hz_big).2.2.2.1 (hRayGeo i z hz).1 (hRayGeo i z hz).2.1 hρray (c3a_slice_eps hS.1) hS.2.2.2.2.2.1
      (fun q => c3a_slice_eps (hS.2.1 q)) hS.2.2.2.2.2.2.1 hSh
    refine ⟨by rw [hS.2.2.2.2.2.2.2.2.1]; exact c3a_sign_ne_zero i,
      by rw [hS.2.2.2.2.2.2.2.1]; exact c3a_sign_ne_zero i, rfl, rfl, ?_, ?_, ?_, hPV.1, hPV.2, hCau, hUn⟩
    · filter_upwards [(c3a_slice_eps hS.1).continuousAt.eventually
        ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ_ray)).mem_nhds (by dsimp only; rw [hS.2.2.2.2.2.1]; exact Metric.mem_ball_self hρray))] with ε hε
      exact (hRayGeo i z hz).1 hε
    · have hch0 : chartToPhysical 0 i z ∈ canonChart R_hit (P.physicalChart i) := ⟨
        by rw [hS.2.2.2.2.2.2.1, hP.2.2.2.1 i, ← c3a_ft2RayBase_eq_hitBase]; exact (hBig i z hz_big).2.2.1,
        by simp [hS.2.2.2.2.2.2.1, generationFlatToPhysical]; exact hz_tube.2.2.2.1.trans (hRlt.trans hR2),
        by simp [hS.2.2.2.2.2.2.1, generationFlatToPhysical]; exact hz_tube.2.2.2.2.trans (hRlt.trans hR2)⟩
      exact (AnalyticAt.pi fun q => c3a_slice_eps (hS.2.1 q)).continuousAt.eventually (c3a_canonChart_isOpen.mem_nhds hch0)
    · intro q
      rw [c3a_jt_congr jetCalc N ((hSrcInv i z (subset_closure hz_tube)).mono fun ε hε => congrFun hε q)]
      exact c3a_jt_const jetCalc N (z q)
  refine ⟨physicalHitTime, chartToPhysical, chartToSource, projectedVelocityScale, affineSlope, affineOrigin,
    hSmProps, ?_, hSingle_all⟩
  intro i j z hz q
  exact c3a_overlap_transition flowReparam jetCalc compInv compCong
    hP hC hR hAn hTr hMul hη hRρ hρ₀r hrPt_le hρray hρT hδlt hRlt hR2 hRdir
    hChart hOv (fun i' w hw => ⟨(hBig i' w hw).1, (hBig i' w hw).2.1, (hBig i' w hw).2.2.1⟩)
    (fun i' z' hz' => (hRayGeo i' z' hz').1) hHit0 hDens0 htoNormal_an hF_hit_an hγ_hit_an hF_hit_0
    (fun ε hε => ⟨(hHitFlow ε hε).2.2.1, (hHitFlow ε hε).2.2.2⟩)
    (fun i' w hw => let h := hSmProps i' w hw; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
    (fun i' z' hz' => let h := hSingle_all i' z' hz'; ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩) hz q

end ProjectiveTwistorEinsteinGerms.Cards

end
